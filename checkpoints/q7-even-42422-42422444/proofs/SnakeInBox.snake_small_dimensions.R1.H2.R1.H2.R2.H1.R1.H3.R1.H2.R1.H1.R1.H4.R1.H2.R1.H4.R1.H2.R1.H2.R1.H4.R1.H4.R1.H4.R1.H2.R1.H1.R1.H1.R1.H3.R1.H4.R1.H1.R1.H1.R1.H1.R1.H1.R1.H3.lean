import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35069 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3416479) (lf 127557442535506) (lf 1335435)) (node (lf 16174686381) (lf 7600959370658021179432) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 9395814412) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 134150754304026) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 11879456911) (lf 954852741669879836) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 9371873831031705026614) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 78068681359374) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975676) (lf 91264163069990) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186381) (lf 1080962877555081268) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 1157503178955145228) (lf 1056825) (lf 1056825)) (node (lf 1056861) (lf 9224065672569438814228) (lf 1056861) (lf 1056861)) (node (lf 3195173) (lf 573482) (lf 3195173) (lf 3195173))) (node (node (lf 15637881001) (lf 1117009268907638868) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 17248927854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856700463) (lf 9076870022348193775636) (lf 62129856700463) (lf 62129856700463)) (node (lf 3195219) (lf 1108019656671526962) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10403029131) (lf 783715955024183312) (lf 9224480053213180903534) (lf 10403029131)) (node (lf 64324987412501) (lf 7896017206044386557996) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 9003056020057410568204) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 882795691481841700) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117108525703317) (lf 963862690173468712) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466222637210) (lf 9298276008120105762874) (lf 104466222637210) (lf 104466222637210)) (node (lf 50033349713947) (lf 9529868302) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099197104318) (lf 882796791127900198) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270365) (lf 1144021519950659638) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 141297176854548) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 8781397857995132813332) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 1071984262045827114) (lf 3506477) (lf 3506477))) (node (node (lf 11068316686594672459788) (lf 1144052856904466556) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 112713499443340) (lf 9076437672385918910476) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577380161132323209264) (lf 7453232287984164061210) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3318163) (lf 9224317900536851087428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112709673787531) (lf 878287699444989976) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675319459988) (lf 9371873825534146887724) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098997070630109332) (lf 8781316789903305113614) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 1125990074983792676) (lf 2056315) (lf 2056315))) (node (node (lf 1261056277933719577) (lf 963864889196724268) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967331803290) (lf 1098956382189174798) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3449251) (lf 8781596026274342125606) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613922) (lf 954873083104755784) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5302198343) (lf 17248337958) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 1044916484390141972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 1071964470836232242) (lf 3375425) (lf 3375425))) (node (node (lf 61026049810447) (lf 9372062961325334003728) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491851) (lf 738667307521572876) (lf 131406606491851) (lf 131406606491851)) (node (lf 16577880275) (lf 945840589646479386) (lf 16577880275) (lf 16577880275)) (node (lf 3244399) (lf 1071972167417741382) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9731956875) (lf 954870333587488792) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 9298140893534214635566) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 6125057700878335901710) (lf 14564384979) (lf 14564384979)) (node (lf 140204578791643) (lf 9224281854147646013476) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102814874558603) (lf 963865988708352046) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 9371909876321398472788) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 134149948997646) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 115454224252970) (lf 3375385) (lf 3375385))) (node (node (lf 10920940896786848227366) (lf 954876381639639118) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638143177) (lf 141302814277702) (lf 15638143177) (lf 15638143177)) (node (lf 1117020815994978472) (lf 1125981278890934292) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490121) (lf 1107996566926999602) (lf 3490121) (lf 3490121))) (node (node (lf 1450033) (lf 6641602571436743295004) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 1071933684510441484) (lf 7583965261) (lf 7583965261)) (node (lf 136905641205973) (lf 10335338522) (lf 136905641205973) (lf 136905641205973)) (node (lf 3277175) (lf 1126034055449444422) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 581647) (lf 3359103) (lf 9224444009022999085138) (lf 581647)) (node (lf 8855234388183685070992) (lf 8855364989270316662824) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 185823505580115) (lf 1125976880844423180) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 9224443978236673507354) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14026940557) (lf 1116982328255512604) (lf 14026940557) (lf 14026940557)) (node (lf 9150418326558640242840) (lf 9372026953419035902006) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384921) (lf 945833992576647182) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 1071947978161602598) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103364630364308) (lf 837769597188259894) (lf 103364630364308) (lf 103364630364308)) (node (lf 1564857) (lf 76974471561228) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 7231862348601457147924) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 137447141326890) (lf 3326245) (lf 3326245))) (node (node (lf 1342104577880981547) (lf 1135024764781297750) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535388921925) (lf 1157560360137310318) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 738675004639838234) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342675) (lf 945863679390826564) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13624369291) (lf 900809545336029200) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593222676) (lf 9371756731943835041836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 135249326424076) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554793) (lf 1044925280483098660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116558702772373) (lf 1116985077504344104) (lf 116558702772373) (lf 116558702772373)) (node (lf 137451571470490) (lf 8855365006862502707272) (lf 137451571470490) (lf 137451571470490)) (node (lf 104576584825608357357961242) (lf 1125977980355887118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056893) (lf 8781532975879558823974) (lf 1056893) (lf 1056893))) (node (node (lf 1368227) (lf 954865386523361338) (lf 1368227) (lf 1368227)) (node (lf 178126521434181) (lf 1157559254585868308) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990851) (lf 81368558419988) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 16509747242) (lf 3227955) (lf 3227955))) (node (node (lf 103365905588388) (lf 6862873421732043227152) (lf 103365905588388) (lf 103365905588388)) (node (lf 43435743043599) (lf 666609713483513868) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 9076545766473557393434) (lf 132507192074449) (lf 132507192074449)) (node (lf 3473761) (lf 135253084520516) (lf 3473761) (lf 3473761)))) (node (node (node (lf 95118293082253) (lf 783715955561054232) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508531) (lf 9372062976718496792620) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106587207) (lf 6125012664882062114830) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727731871803) (lf 909817289648947236) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1515673) (lf 1116987276527599660) (lf 1515673) (lf 1515673)) (node (lf 16980091067) (lf 9371927886321861476428) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 111060204470286) (lf 8389369947) (lf 8389369947)) (node (lf 3358983) (lf 8781695105466144456742) (lf 3358983) (lf 3358983))) (node (node (lf 3154452519) (lf 1135017068199903304) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 141300800765994) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 1125981278890770452) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506497) (lf 115454224416818) (lf 3506497) (lf 3506497))) (node (node (lf 131403519221927) (lf 6862891440528599253016) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065200842) (lf 9002749775282748817420) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 68727597867061) (lf 1098962979258777626) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408241) (lf 15570108486) (lf 3408241) (lf 3408241)))) (node (node (node (lf 113811198713999) (lf 1080953530968047640) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639543) (lf 9372062977818008420398) (lf 8120639543) (lf 8120639543)) (node (lf 16577716439) (lf 8560027918612425900046) (lf 16577716439) (lf 16577716439)) (node (lf 9372081034555501002938) (lf 9224317882944665042980) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14698111115) (lf 1144009973803499566) (lf 14698111115) (lf 14698111115)) (node (lf 12819325103) (lf 9372081014206750490710) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 9076870019049658892302) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 135247849472042) (lf 3490073) (lf 3490073))) (node (node (lf 11342766245) (lf 981897979403911246) (lf 11342766245) (lf 11342766245)) (node (lf 58829174317131) (lf 141303753916486) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255299691) (lf 9224281845351552991252) (lf 8255299691) (lf 8255299691)) (node (lf 3244363) (lf 1098993765584617522) (lf 3244363) (lf 3244363))) (node (node (lf 7583703087) (lf 9371765730346996776988) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 909804095509250060) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513108) (lf 1125984577425817626) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3424633) (lf 9224317903835385970762) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 13490135185) (lf 3473791) (lf 134155988795496) (lf 13490135185)) (node (lf 168229171789875) (lf 6641611587432091074604) (lf 168229171789875) (lf 168229171789875)) (node (lf 981902380739748034) (lf 9076707888363561631756) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144050661371822294) (lf 7453232293481722200100) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 9371864826031473524794) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 1098956382188945422) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711701987074490430) (lf 91264163135526) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1564827) (lf 927848737836482614) (lf 1564827) (lf 1564827)) (node (lf 1548465) (lf 909805195020738574) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 8781388850795878055956) (lf 1777873) (lf 1777873)) (node (lf 3522857) (lf 1098989367538040874) (lf 3522857) (lf 3522857))) (node (node (lf 1342130966965370923) (lf 1117012565295038554) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12249052440094493409292) (lf 6124958620587021942796) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140203773485263) (lf 8560027925209495666714) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408215) (lf 1098986069003124804) (lf 3408215) (lf 3408215)))) (node (node (node (lf 42333143965709) (lf 954870333050617872) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996881045) (lf 8043681230626878980140) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 9076897039547911536652) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775325369) (lf 1107975676205809700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1499289) (lf 878300894926897196) (lf 1499289) (lf 1499289)) (node (lf 4094124077) (lf 9298113886230101524552) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 107761669537806) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 1071947978161831974) (lf 2105597) (lf 2105597))) (node (node (lf 160532187643941) (lf 981891933633462330) (lf 160532187643941) (lf 160532187643941)) (node (lf 125908377215173) (lf 1157552657918656538) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1071938082556952596) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 1126030756914511914) (lf 3375413) (lf 3375413))) (node (node (lf 846773498580074636) (lf 8855121781696298680336) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197523471) (lf 7453151215494289850380) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011731804336) (lf 84667093303322) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3162467) (lf 1044946171204288582) (lf 3162467) (lf 3162467)))) (node (node (node (lf 774704907479523466) (lf 837759151089598488) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65425170161703) (lf 9297996778346138517550) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426781003847) (lf 693632412638461966) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306040904549089338) (lf 1071946878650204196) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14563877013) (lf 819750800632234030) (lf 14563877013) (lf 14563877013)) (node (lf 12684992669) (lf 9372062994310682837068) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 115458251046926) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 135251071254566) (lf 3408145) (lf 3408145))) (node (node (lf 100617059377319) (lf 954875284275494988) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593321030) (lf 141303216980010) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136904835899561) (lf 9076680871163843870740) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 134148203790386) (lf 3227973) (lf 3227973))) (node (node (lf 131403384938639) (lf 7895909108658213191704) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065200782) (lf 747674508655378444) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1675407239156768820) (lf 7453367395972985421850) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3506545) (lf 1126027458379579462) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1187857) (lf 774708756574732316) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 9371783757939645825076) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 7231871352502177021966) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 135250937036836) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 918833290969448500) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 9298276037806919712880) (lf 1564855) (lf 1564855)) (node (lf 17114587351) (lf 6051225691885624573972) (lf 17114587351) (lf 17114587351)) (node (lf 3293467) (lf 945863679390810154) (lf 3293467) (lf 3293467))) (node (node (lf 12416524455) (lf 1135020366734786638) (lf 12416524455) (lf 12416524455)) (node (lf 1486246157188972619) (lf 1071967769371164705) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255266859) (lf 9076743921558627172372) (lf 8255266859) (lf 8255266859)) (node (lf 3375437) (lf 1099005860212703282) (lf 3375437) (lf 3375437))) (node (node (lf 7583703081) (lf 9298077833243826683932) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 1098955282677383180) (lf 14027448465) (lf 14027448465)) (node (lf 9298262528114529304756) (lf 115459056353306) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3187075) (lf 130855440597066) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 13423018128) (lf 878285499884830736) (lf 137454926381166) (lf 13423018128)) (node (lf 33538661834789) (lf 7379508371979579588652) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 8781596011980690964492) (lf 1744981) (lf 1744981)) (node (lf 1144050111280234678) (lf 8781397866791225835556) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 46732801187861) (lf 918826693899681832) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 8855419042361449857082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 78070023602190) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 11140481062) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1564815) (lf 1080963977066709046) (lf 1564815) (lf 1564815)) (node (lf 2105521) (lf 1157555955648282638) (lf 2105521) (lf 2105521)) (node (lf 2900074) (lf 7231871355800711905300) (lf 2900074) (lf 2900074)) (node (lf 3260715) (lf 1071972167417741354) (lf 3260715) (lf 3260715))) (node (node (lf 33538124898341) (lf 1144046259834699888) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724033677) (lf 7748272099076415275020) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 9224110711864247484442) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359067) (lf 111063828348996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1207006484530069517) (lf 1080953530431176720) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 846777897163456660) (lf 9298077842039919706156) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134704738771093) (lf 666610814874189838) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854497302812360888) (lf 945846087204618276) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14362787992) (lf 918828892922937388) (lf 14362787992) (lf 14362787992)) (node (lf 4094074909) (lf 9371909869724328706120) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 909805195021041678) (lf 138003407790235) (lf 138003407790235)) (node (lf 3252619) (lf 8781559997477323096102) (lf 3252619) (lf 3252619))) (node (node (lf 125906229469349) (lf 1144016570873266234) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878649893058) (lf 90168611094564) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 882786895388885012) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 107756837699634) (lf 3359035) (lf 3359035))) (node (node (lf 34637770743847) (lf 9371720687753653223440) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 693631311784656908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 1071941381091835930) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 1107996566926999622) (lf 3309923) (lf 3309923)))) (node (node (node (lf 918828892453732493) (lf 918841536568459288) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819292327) (lf 9371846805035894243374) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822162) (lf 8781343811501069385742) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204713140411) (lf 7748542328248197529636) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 155037179789339) (lf 927837191689322542) (lf 155037179789339) (lf 155037179789339)) (node (lf 1564735) (lf 9150666037728258162766) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 127552879132686) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 9224471006431507546150) (lf 3522833) (lf 3522833))) (node (node (lf 100067236438178) (lf 1117004868713644108) (lf 100067236438178) (lf 100067236438178)) (node (lf 128107668906181) (lf 17248583748) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 9932685332) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 1044946171204288562) (lf 3211591) (lf 3211591))) (node (node (lf 1071953480082833550) (lf 9371765728147973521432) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 76970511908876) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576213) (lf 9224254827052323602458) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309941) (lf 16778215494) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10035389090458612408332) (lf 837759151358033948) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 91268994875406) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025498824769596) (lf 9224471005331995918372) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736280076) (lf 954870335466537012) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2089151) (lf 141302814277665) (lf 2089151) (lf 2089151)) (node (lf 2089183) (lf 7748326146669990330388) (lf 2089183) (lf 2089183)) (node (lf 3473693) (lf 1126007667169984554) (lf 3473693) (lf 3473693))) (node (node (lf 12416524453) (lf 981901280086278228) (lf 12416524453) (lf 12416524453)) (node (lf 129207314800843) (lf 17248878696) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 9224416953340374351892) (lf 16846250187) (lf 16846250187)) (node (lf 3539277) (lf 16375513138) (lf 3539277) (lf 3539277))) (node (node (lf 11879702673) (lf 9372026939125384740892) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 107761535320076) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 127553684439066) (lf 69827109511223) (lf 69827109511223)) (node (lf 3309947) (lf 9076870052035007725642) (lf 3309947) (lf 3309947)))))) (node (node (node (node (node (lf 1597579) (lf 3441021) (lf 8781695129655400267858) (lf 1597579)) (node (lf 11879653521) (lf 9371846801737359360040) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 1071933684510670860) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 135250265948186) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14026940559) (lf 954870333855924252) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 9371900852629469298742) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 882783596853936142) (lf 14564384981) (lf 14564384981)) (node (lf 140754468946108) (lf 909818389160345638) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914386137229) (lf 1116991674574110772) (lf 103914386137229) (lf 103914386137229)) (node (lf 1056817) (lf 1157516373094875148) (lf 1056817) (lf 1056817)) (node (lf 729169) (lf 6125057704176870785044) (lf 729169) (lf 729169)) (node (lf 3227941) (lf 130849266253866) (lf 3227941) (lf 3227941))) (node (node (lf 8560118009301034123428) (lf 1135023665269669972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058123378647646346) (lf 17248977012) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438094895) (lf 9076897043945958047764) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227987) (lf 1126034055449444402) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624254603) (lf 810737552788455440) (lf 9224480056511715786868) (lf 13624254603)) (node (lf 64324987297813) (lf 8043591158634331406380) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 9076842996352382992396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950812216) (lf 90164651442212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136316053) (lf 981877088682983464) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451705696443) (lf 9372062984415078187066) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694811) (lf 1071934784022134798) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881518900173848766) (lf 7453367402570055188518) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270361) (lf 900822190994817082) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 1157540562887917588) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 9002758786880050085908) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 1108013059601661994) (lf 3522863) (lf 3522863))) (node (node (lf 97318390243469) (lf 5756068777307456864272) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362968211596) (lf 9224011624975863758860) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577380161132323012656) (lf 7748380193164053757978) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3375457) (lf 127556503011396) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293049483) (lf 756694357796782104) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 9298113870836938735660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 9002677718788222386190) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827377979483) (lf 7748515306650433257508) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10330573028833030774804) (lf 981879287706239020) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107381) (lf 8043735291414593568844) (lf 12685107381) (lf 12685107381)) (node (lf 1126020317460381850) (lf 1107963581578133518) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3482023) (lf 9002956955159259398182) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 963880282359513160) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5839069255) (lf 1157559255793827878) (lf 5839069255) (lf 5839069255)) (node (lf 66528037642281) (lf 9932521492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 1107993268392067122) (lf 3408193) (lf 3408193))) (node (node (lf 61026049777679) (lf 9372080975723843518480) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439694991) (lf 738667309400621068) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846315731) (lf 1044919782925025306) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 1098993765584617542) (lf 3285391) (lf 3285391)))) (node (node (node (lf 96216999387275) (lf 963859940656201752) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655861) (lf 9150666020136072118318) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 738668407033200654) (lf 16577667287) (lf 16577667287)) (node (lf 140204578660539) (lf 8560235096289913225252) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407060603019) (lf 1080959579020197934) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 9372026969911710318676) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 135249460641806) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 409642) (lf 3408153) (lf 3408153))) (node (node (lf 10920940896786848227364) (lf 954876383787122766) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1044953874766045380) (lf 1056838) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117024664621220008) (lf 7748542319452104507412) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539273) (lf 1126010965704917042) (lf 3539273) (lf 3539273))) (node (node (lf 3288719405) (lf 6862963500321660567580) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 1098955282677317644) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 1071941381092065306) (lf 136905641074869) (lf 136905641074869)) (node (lf 3309943) (lf 1126035154961088582) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 581671) (lf 3383707) (lf 9224471030620763357266) (lf 581671)) (node (lf 32439284441139) (lf 9150512894450206359592) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 7748542315054057996300) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 9224480007033692536858) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114910844559501) (lf 1134996726765027356) (lf 114910844559501) (lf 114910844559501)) (node (lf 1531963) (lf 9372062982216054931510) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1044913185855193102) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634747966) (lf 1107976775717437478) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103364630364300) (lf 900819991971561526) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564849) (lf 1157552656979132428) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 738671707447132180) (lf 1827033) (lf 1827033)) (node (lf 3211559) (lf 945866977925742634) (lf 3211559) (lf 3211559))) (node (node (lf 10994736881380318609451) (lf 1144031964036055126) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 51132458688581) (lf 1157562559563251828) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203907735759) (lf 738675005982015514) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391829) (lf 1044942872669372484) (lf 3391829) (lf 3391829)))) (node (node (node (lf 909811796654784651) (lf 918823943845543952) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 101716973625493) (lf 9371765739143089799212) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 137448349712396) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554777) (lf 11006197796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 954862087519273109) (lf 1134999476013858856) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 137451705688218) (lf 9150512912042392404040) (lf 137451705688218) (lf 137451705688218)) (node (lf 104576584825608357357895706) (lf 882783596988366862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056889) (lf 9002893904764476096550) (lf 1056889) (lf 1056889))) (node (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 178126521466949) (lf 141297579278362) (lf 178126521466949) (lf 178126521466949)) (node (lf 1990819) (lf 909808493555695636) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 16778215466) (lf 3277107) (lf 3277107))) (node (node (lf 96768634421388) (lf 7526956208386795044880) (lf 96768634421388) (lf 96768634421388)) (node (lf 61028197556239) (lf 666609714020384780) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192074417) (lf 9224119719063502241818) (lf 132507192074417) (lf 132507192074417)) (node (lf 3490145) (lf 137452107808836) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112710479126669) (lf 878297595049787416) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680295) (lf 9372080991117006307372) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426915254355) (lf 693632410759413774) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827243499579) (lf 945846087204782116) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1777817) (lf 1135001675037114412) (lf 1777817) (lf 1777817)) (node (lf 12685058221) (lf 9150666036628746534988) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 8781559984283183562766) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9076843010646034153510) (lf 3178765) (lf 3178765))) (node (node (lf 3691323431) (lf 927853684363739212) (lf 3691323431) (lf 3691323431)) (node (lf 57729259987013) (lf 141302814277674) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 882786895523250196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 127550328717362) (lf 3522881) (lf 3522881))) (node (node (lf 131403519221903) (lf 7379400274593406222360) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480378728590) (lf 9076536751577721241612) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528305913909) (lf 1107970178647736346) (lf 66528305913909) (lf 66528305913909)) (node (lf 3441009) (lf 1071984262045827142) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11745222795) (lf 1116982327987077144) (lf 11745222795) (lf 11745222795)) (node (lf 3825639449) (lf 9372080992216517935150) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 90169483231246) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372081034554964132026) (lf 127554355527716) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14698373275) (lf 819754099167117364) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 9298239996915272777818) (lf 1564859) (lf 1564859)) (node (lf 17114587355) (lf 9224443971639603740686) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 137447141163050) (lf 3522841) (lf 3522841))) (node (node (lf 128104447402149) (lf 1080977171206242382) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979623499) (lf 1157552661139882058) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960523) (lf 115458653700116) (lf 7449960523) (lf 7449960523)) (node (lf 3260747) (lf 1126015363751493682) (lf 3260747) (lf 3260747))) (node (node (lf 3288702993) (lf 9297996768450533867548) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 945832893065084940) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513076) (lf 111061009776666) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3449251) (lf 127556905664586) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13490266257) (lf 3506559) (lf 137454523727976) (lf 13490266257)) (node (lf 168229171806259) (lf 7527055302971760164908) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089988771796639938) (lf 9224281840953506480140) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1144050661371822262) (lf 7748380198661611896868) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 29139004497941) (lf 819747502097350696) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 8855364999165921312826) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 1107963581577904142) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889967) (lf 909818389160411174) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1826971) (lf 954863187500105782) (lf 1826971) (lf 1826971)) (node (lf 2105533) (lf 945833995731091470) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 9002749779680795328532) (lf 2105561) (lf 2105561)) (node (lf 3162411) (lf 1107996566926999594) (lf 3162411) (lf 3162411))) (node (node (lf 1417261) (lf 1117024659922944112) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 639588115719241740) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 90170288537626) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424599) (lf 1107993268392083524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217707533) (lf 963859940119330832) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 9371846803936382615596) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319253) (lf 9224470992137856385036) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641238745) (lf 1125990074983727140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1761433) (lf 819749701120606252) (lf 1761433) (lf 1761433)) (node (lf 4094124061) (lf 9371900862525073948744) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 8781532962685419290638) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105593) (lf 1107976775717666854) (lf 2105593) (lf 2105593))) (node (node (lf 160532187676709) (lf 1080966176089964602) (lf 160532187676709) (lf 160532187676709)) (node (lf 125908377247941) (lf 17248239642) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1098959680723828756) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 1108019656671526954) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 9371648630159615164432) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 7748299120674179547148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011731607728) (lf 909811792090578970) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3195235) (lf 13556596806) (lf 3195235) (lf 3195235)))) (node (node (node (lf 918820095555379338) (lf 878304192119652376) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11437512784544570728486) (lf 9371783754641110941742) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65427317907527) (lf 7748326143371455447054) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140467) (lf 1098968476817080356) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1269787) (lf 837765199141748782) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9372081008709192351820) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 8781596013080202592270) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 137450094542886) (lf 3440913) (lf 3440913))) (node (node (lf 819750800968704162) (lf 963882481382768716) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12101532535098593321028) (lf 141303619682346) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 128108474212521) (lf 909808493555925012) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 135247849635890) (lf 3293509) (lf 3293509))) (node (node (lf 131404458745999) (lf 8043483061248158040088) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998050958) (lf 91268860657676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675405039931916340) (lf 7748515301152875118618) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539313) (lf 15972810822) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10035389081661512728588) (lf 783715955829489692) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120639513) (lf 9371864822732938641460) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 747675608167006222) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227619388) (lf 137449960325156) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85835946946058649289785356) (lf 927840490224205876) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325175) (lf 9372063014101892137072) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 693635709294297108) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 13153894442) (lf 3375389) (lf 3375389))) (node (node (lf 15637749927) (lf 1144027565989544014) (lf 15637749927) (lf 15637749927)) (node (lf 120410416455883) (lf 1157560357721391178) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 9224317874148572020756) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 1108013059601662002) (lf 3391821) (lf 3391821))) (node (node (lf 7583703057) (lf 9371864809538799108124) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1107962482066341900) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040562678857908) (lf 8781596019677272358938) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3219847) (lf 134153975529546) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 13423149200) (lf 734172510832263184) (lf 135256305746036) (lf 13423149200)) (node (lf 64325524299827) (lf 7527082324569524437036) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9076743917160580661260) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 9002758795676143108132) (lf 2039929) (lf 2039929))) (node (node (lf 1243039680132481045) (lf 927833893154439208) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 94905178124558541550600218) (lf 9150566947541339553850) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978131) (lf 909805195020877838) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204310388927) (lf 1071947978161668134) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1826959) (lf 1116992774085738550) (lf 1826959) (lf 1826959)) (node (lf 1153025970829459632) (lf 1157559254183215118) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1925349) (lf 7453232284685629177876) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 1098993765584617514) (lf 3309867) (lf 3309867))) (node (node (lf 24741897609229) (lf 1135043456478969976) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968260804) (lf 8559928838321111941132) (lf 114362968260804) (lf 114362968260804)) (node (lf 1080995317913600174) (lf 747682203357724698) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3391835) (lf 9224281871739832057924) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1207006484530167821) (lf 1116982327450206224) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1098981675520925860) (lf 9371864818334892130348) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704470204565) (lf 7453151216593801478158) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 1044925280483164196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 927836092177694764) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 9372026963314640552008) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868874) (lf 945833992576876558) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3318163) (lf 9076707902657212792870) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 918844286085726280) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 17248321572) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 81368558485524) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 909834881834975282) (lf 3391803) (lf 3391803))) (node (node (lf 25841409253391) (lf 9371765723749927010320) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 693631313126834188) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 1125984577425588250) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 1126010965704917062) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1171471) (lf 927831143637172248) (lf 1171471) (lf 1171471)) (node (lf 16577454263) (lf 9150512897748741242926) (lf 16577454263) (lf 16577454263)) (node (lf 12618104419557713788998) (lf 9002704740385986658318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139105067229403) (lf 111061680865316) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10537361547) (lf 927848737299611694) (lf 10537361547) (lf 10537361547)) (node (lf 4228341815) (lf 9298239990318203011150) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 8781695092272004923406) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 107756703334442) (lf 3178773) (lf 3178773))) (node (node (lf 1384489) (lf 1135019267223158860) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1157560357318737988) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621449416) (lf 1071938082557181972) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293511) (lf 13556596786) (lf 3293511) (lf 3293511))) (node (node (lf 1071961176731410574) (lf 9371864807339775852568) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 909804095509184524) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028069) (lf 909811792090808346) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342709) (lf 1099009158747635782) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9731956877) (lf 900809546141335580) (lf 9731956877) (lf 9731956877)) (node (lf 16711622839) (lf 9371783759039157452854) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 8781397854696597929998) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 9224480012531250675748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736230924) (lf 963869287243235380) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 2105377) (lf 516145) (lf 516145)) (node (lf 778333) (lf 84672327663636) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 111055641034794) (lf 3490077) (lf 3490077))) (node (node (lf 128105521160357) (lf 1080980469741125716) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416439435) (lf 1157559260223012968) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 130851816718356) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 16778215474) (lf 3359055) (lf 3359055))) (node (node (lf 16174686383) (lf 9372080982320913285148) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 9076680866765797359628) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 8781695098869074690074) (lf 66528440148023) (lf 66528440148023)) (node (lf 3342715) (lf 9224444004624952574026) (lf 3342715) (lf 3342715)))))) (node (node (node (node (node (lf 13020446858) (lf 3473789) (lf 134154512400466) (lf 13020446858)) (node (lf 16174686377) (lf 9371864816135868874792) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 1098955282677547020) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537855774774) (lf 137449289236506) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114910844559503) (lf 963859940924637212) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 9150548930943806783542) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 78070023536654) (lf 14564384969) (lf 14564384969)) (node (lf 140754468896956) (lf 945847186716180518) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 846763051944411276) (lf 1135006073083625524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96718788214909369626001440) (lf 882782501436162060) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 738671705568083988) (lf 1056857) (lf 1056857)) (node (lf 3260709) (lf 134148203790378) (lf 3260709) (lf 3260709))) (node (node (lf 32438747504683) (lf 1080981569252753494) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 17248993398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143666798638) (lf 9224470996535902896148) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3277139) (lf 1126035154961088562) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10403045515) (lf 819744752043212816) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 8855247897879028072492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 130851279847436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 909817289648717860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136348821) (lf 981891932425502760) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261210) (lf 9372080998813587701818) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 1098956382189010958) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 7748515307749944885286) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 918836589504331834) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 1157552657516003348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 81367216242708) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 15972810794) (lf 3162419) (lf 3162419))) (node (node (lf 103915460010125) (lf 6346364587667236257808) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 91269800181786) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408225) (lf 130855037943876) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479093899) (lf 774708756306296856) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 8855419034664868462636) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 9224038647673139658766) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69827377979451) (lf 107763145932836) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1253525) (lf 981891932693938220) (lf 1253525) (lf 1253525)) (node (lf 12685107373) (lf 9298113888429124780108) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1125977980356050958) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 9224317884044176670758) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1080973872671359048) (lf 1368103) (lf 1368103)) (node (lf 5839118407) (lf 141300398063658) (lf 5839118407) (lf 5839118407)) (node (lf 62129453998121) (lf 1071938082557018132) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 1126007667169984562) (lf 3440961) (lf 3440961))) (node (node (lf 91277957943850287122137102) (lf 6346382606463792283672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 7748371178268217606156) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 10335174682) (lf 2007157) (lf 2007157)) (node (lf 3309935) (lf 1108000964973576262) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11745239183) (lf 981874339165716504) (lf 11745239183) (lf 11745239183)) (node (lf 3825655849) (lf 9298239972726016966702) (lf 3825655849) (lf 3825655849)) (node (lf 14967038163) (lf 738668407570071566) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034555501134042) (lf 115459727441956) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 120409073885339) (lf 1116988376039227438) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 137448483930126) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 130849266090026) (lf 3424537) (lf 3424537))) (node (node (lf 97318121824421) (lf 963883580894396494) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 2105414) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 111060607123476) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162443) (lf 14093533234) (lf 3162443) (lf 3162443))) (node (node (lf 3288719401) (lf 9297933718055750565916) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 1125976880844193804) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 1098962979258941466) (lf 139104664461525) (lf 139104664461525)) (node (lf 3375481) (lf 115462277578826) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 144040721170446) (lf 3408255) (lf 9224480037820018114642) (lf 144040721170446)) (node (lf 1378133375436881971) (lf 9372026945722454507560) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 111060070252556) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 747687700915863588) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14027202705) (lf 774711505823563816) (lf 14027202705) (lf 14027202705)) (node (lf 33539064487979) (lf 9372080996614564446262) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 9529802766) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 1125991174495354918) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103364630315148) (lf 918834390481076278) (lf 103364630315148) (lf 103364630315148)) (node (lf 2105535) (lf 17248124940) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 7748371182666264117268) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 13556596778) (lf 3424553) (lf 3424553))) (node (node (lf 1342130966160048171) (lf 1080983768276009050) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 42336231399437) (lf 5460875833932270125068) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 7453223280784909303834) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424597) (lf 13153910852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155085) (lf 927831143100301328) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 8043618180232095678508) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 9076870017950147264524) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456473) (lf 1071946878649974820) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 116560313385109) (lf 783720904101576748) (lf 116560313385109) (lf 116560313385109)) (node (lf 1548349) (lf 9371873840927309676616) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 7453367389375915655182) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 909818389160575014) (lf 1056881) (lf 1056881))) (node (node (lf 29140078370853) (lf 963872585778118714) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 84667093229594) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 945837291111530516) (lf 1597603) (lf 1597603)) (node (lf 3309875) (lf 1099009158747635754) (lf 3309875) (lf 3309875))) (node (node (lf 103365905588364) (lf 7600743184681767469072) (lf 103365905588364) (lf 103365905588364)) (node (lf 61029271330887) (lf 7231790286609372577804) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507191877809) (lf 84665751126042) (lf 132507191877809) (lf 132507191877809)) (node (lf 3514795) (lf 9224480030123436720196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552868493) (lf 810737553325326360) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161715) (lf 9371765740242601426990) (lf 65425170161715) (lf 65425170161715)) (node (lf 52232641470535) (lf 693632411296284686) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306041455445885018) (lf 1044925280483328036) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 14564139161) (lf 1144008874291871788) (lf 14564139161) (lf 14564139161)) (node (lf 12685058205) (lf 9298239989218691383372) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9002920913168100835342) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 130853024677926) (lf 3326221) (lf 3326221))) (node (node (lf 3691372583) (lf 927853686511222860) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874311) (lf 344097) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 107762072190996) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 573490) (lf 3547567) (lf 3547567))) (node (node (lf 105015105872015) (lf 7526974227183351070744) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416656526) (lf 747674506776330252) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727329169461) (lf 1125984577425653786) (lf 68727329169461) (lf 68727329169461)) (node (lf 3457393) (lf 1099005860212703302) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13892968591) (lf 1134996726496591896) (lf 13892968591) (lf 13892968591)) (node (lf 8120639541) (lf 9371765743541136310324) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 8781388847497343172622) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 130852890460196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 981886983818403978) (lf 837768497676632116) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325179) (lf 9372026973210245202010) (lf 17114325179) (lf 17114325179)) (node (lf 1827035) (lf 9224470993237368012814) (lf 1827035) (lf 1827035)) (node (lf 3244315) (lf 107756837699626) (lf 3244315) (lf 3244315))) (node (node (lf 11879653543) (lf 1117005968225271886) (lf 11879653543) (lf 11879653543)) (node (lf 1486246156383649867) (lf 13556596769) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7449960491) (lf 8781596016378737475604) (lf 7449960491) (lf 7449960491)) (node (lf 3293515) (lf 15570108466) (lf 3293515) (lf 3293515))) (node (node (lf 7583703085) (lf 7822338307344378200092) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 9395650572) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618382004) (lf 9076707896060143026202) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3473785) (lf 8781695125257353756746) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 13490266265) (lf 3539327) (lf 9003083092232709718120) (lf 13490266265)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 1089990970819895490) (lf 8560235083095773691916) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1117028513516011702) (lf 8560036937906308562980) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 46731190542357) (lf 837761900606865448) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949019) (lf 9371873833230728282170) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 1125977980355821582) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824415) (lf 945847186716246054) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12819062927) (lf 963870386754863158) (lf 12819062927) (lf 12819062927)) (node (lf 1515697) (lf 1157552657113350158) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 747678904822841364) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 1126010965704917034) (lf 3195179) (lf 3195179))) (node (node (lf 26941055131685) (lf 1135039058432458864) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 639588117598289932) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 8781388854094412939290) (lf 140203773255855) (lf 140203773255855)) (node (lf 3473751) (lf 1126007667170000964) (lf 3473751) (lf 3473751)))) (node (node (node (lf 42334217805837) (lf 981874338628845584) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460757) (lf 8855355984270085161004) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 666610812995141646) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238713) (lf 90164651507748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905049) (lf 837764099630121004) (lf 14429905049) (lf 14429905049)) (node (lf 8389107771) (lf 8043744296414825070664) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 9076680867865308987406) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 7748542329347709157414) (lf 2105585) (lf 2105585))) (node (node (lf 99517413531813) (lf 1116994973108994106) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 1157559254988521498) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1107966880112787476) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 1126034055449444394) (lf 3359031) (lf 3359031))) (node (node (lf 26941189349415) (lf 6641602564839673528336) (lf 26941189349415) (lf 26941189349415)) (node (lf 100948774286038799349235726) (lf 81373255860236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818464106941382832) (lf 945840589646413850) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3228003) (lf 1071967769371164742) (lf 3228003) (lf 3228003)))) (node (node (node (lf 918828891648401546) (lf 900809545872900120) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639143) (lf 7600959373956556062766) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151174) (lf 8559982882616152113166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204713140459) (lf 1107975676206039076) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 50031738724379) (lf 900815593925050414) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 7896161339924160348238) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 9002956941965119864846) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 9076870032243798425638) (lf 3457297) (lf 3457297))) (node (node (lf 95668787273890) (lf 981896879892283468) (lf 95668787273890) (lf 95668787273890)) (node (lf 128107132035269) (lf 141302814277682) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 945837291111759892) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 137447141326898) (lf 3342661) (lf 3342661))) (node (node (lf 855780697969049742) (lf 6641602569237720039448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 8781397853597086302220) (lf 1712209) (lf 1712209)) (node (lf 1675407238955171892) (lf 107762474844186) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3178869) (lf 16375513158) (lf 3178869) (lf 3178869)))) (node (node (node (lf 82209907429036952849072140) (lf 810737553593761820) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 9298113875234985246772) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 7453232281387094294542) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 9003083054849314373668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 927848737702264884) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 9372081028500401651824) (lf 1564847) (lf 1564847)) (node (lf 17114587343) (lf 693635709831168020) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 1071964470836232234) (lf 3391773) (lf 3391773))) (node (node (lf 11879653541) (lf 1144027568137027662) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 1157552661676752978) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846282987) (lf 8781695095570539806740) (lf 16846282987) (lf 16846282987)) (node (lf 3457357) (lf 1126027458379579442) (lf 3457357) (lf 3457357))) (node (node (lf 11879702701) (lf 8043735265026314502172) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1125976880844259340) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 9002956948562189631514) (lf 2023543) (lf 2023543)) (node (lf 3244411) (lf 135253487173706) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 13423149208) (lf 756694357259911184) (lf 137455329034356) (lf 13423149208)) (node (lf 29140480991253) (lf 7600869300864496861228) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 9224317869750525509644) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 9076545771971115532324) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1243039680132513813) (lf 954855490918711336) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393243) (lf 9371927876426256826426) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195851) (lf 945833992576712718) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445881521099734106334) (lf 1098969576328544294) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1827007) (lf 1135007172595253302) (lf 1827007) (lf 1827007)) (node (lf 1614019) (lf 1157515274120101908) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 7748380189865518874644) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 1126015363751493674) (lf 3326251) (lf 3326251))) (node (node (lf 33538124898317) (lf 1144050655733727352) (lf 33538124898317) (lf 33538124898317)) (node (lf 936861435992506508) (lf 78074720927756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144046262788145326) (lf 747682203894595610) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3490139) (lf 115461874925636) (lf 3490139) (lf 3490139)))) (node (node (node (lf 86321394720907) (lf 1134996725959720976) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098981675520925844) (lf 8043708252224643252268) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1098997070630109380) (lf 7748299121773691174926) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302006923448) (lf 11006263332) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1261056276323049492) (lf 954857689941966892) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 4094009373) (lf 9298276015816687157320) (lf 4094009373) (lf 4094009373)) (node (lf 999919527894007962) (lf 9530032142) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 9224281855247157641254) (lf 3350935) (lf 3350935))) (node (node (lf 810742502202319010) (lf 918844288233209928) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1026937276964839618) (lf 141298384584742) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099005867796758692) (lf 909808493555761172) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522875) (lf 945863679390810162) (lf 3522875) (lf 3522875))) (node (node (lf 61026049810471) (lf 9371864802941729341456) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 7748326142271943819276) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 882790193923768346) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 1044950569250865222) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5301739535) (lf 927848735823216664) (lf 5301739535) (lf 5301739535)) (node (lf 16577388711) (lf 9298086850338686091310) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856315822150) (lf 9076491716680959082510) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067163867) (lf 8781559996377811468324) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12550643867) (lf 954858789453594670) (lf 12550643867) (lf 12550643867)) (node (lf 4228341807) (lf 9372062995410194464846) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 9076842997451894620174) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 4698030122) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241189) (lf 1144026466477916236) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 111055641034785) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449384) (lf 1098959680724058132) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424585) (lf 1071967769371164722) (lf 3424585) (lf 3424585))) (node (node (lf 8781505959783715618958) (lf 9372026936926361485336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 945832893065019404) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 945840589646643226) (lf 139104933028053) (lf 139104933028053)) (node (lf 3211639) (lf 1108016358136594502) (lf 3211639) (lf 3211639)))) (node (node (node (lf 97316511015053) (lf 918823944650850332) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 9371846809433940754486) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 9076545759876487626766) (lf 8120901705) (lf 8120901705)) (node (lf 140754468946164) (lf 91262820892710) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 86322065875085) (lf 981883685752750132) (lf 86322065875085) (lf 86322065875085)) (node (lf 499761) (lf 141303619682337) (lf 499761) (lf 499761)) (node (lf 1056863) (lf 9002704743684521541652) (lf 1056863) (lf 1056863)) (node (lf 3522845) (lf 115454224416810) (lf 3522845) (lf 3522845))) (node (node (lf 15637749925) (lf 1080980471888609364) (lf 15637749925) (lf 15637749925)) (node (lf 8634058124478226456770) (lf 1108013059601661985) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826572574799) (lf 134150351650836) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457359) (lf 1099009158747635762) (lf 3457359) (lf 3457359))) (node (node (lf 11879686313) (lf 6641602578033813061672) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 909804095509413900) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 9224416956638909235226) (lf 69826975031351) (lf 69826975031351)) (node (lf 3375485) (lf 9224471026222716846154) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 319503) (lf 3506557) (lf 137453047332946) (lf 319503)) (node (lf 16174686353) (lf 7822347321140702724136) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 1107962482066505740) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672243) (lf 9076870025646728658970) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11879456909) (lf 1080953531236483100) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 9371927874227233570870) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 909805195020812302) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 11140415526) (lf 2089087) (lf 2089087))) (node (node (lf 86321998758028) (lf 1144013272338382900) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564861) (lf 76970511835148) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 738671706104954900) (lf 729121) (lf 729121)) (node (lf 3309861) (lf 135247849635882) (lf 3309861) (lf 3309861))) (node (node (lf 58827831877675) (lf 1117010366271782998) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 17249026170) (lf 1679437) (lf 1679437)) (node (lf 13503584176538449985582) (lf 738675004102967322) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293523) (lf 909834881834991684) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624270987) (lf 837759150552727568) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 9150395803058917769260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 134149814779916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 945846087204552740) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 98966516727957) (lf 1080956280485314600) (lf 98966516727957) (lf 98966516727957)) (node (lf 1126004373065261210) (lf 9371864833728054919240) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104575551798932480008470554) (lf 1107963581577969678) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056895) (lf 107763280150566) (lf 1056895) (lf 1056895))) (node (node (lf 1351843) (lf 927843788759089210) (lf 1351843) (lf 1351843)) (node (lf 178125984563269) (lf 17248190484) (lf 178125984563269) (lf 178125984563269)) (node (lf 1925283) (lf 882786895388819476) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 16375513130) (lf 3195187) (lf 3195187))) (node (node (lf 846773498580074636) (lf 6420151563962208682000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556295) (lf 6124985642184786214924) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161131920359472) (lf 8781397861293667696666) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3440993) (lf 134153572876356) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552835723) (lf 878296495538143256) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 9372026947921477763116) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 6051225688587089690638) (lf 1761367) (lf 1761367)) (node (lf 68727732002875) (lf 9002893903664964468772) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 12416393365) (lf 1080958479508570156) (lf 12416393365) (lf 12416393365)) (node (lf 12685107357) (lf 9371900864724097204300) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 7748542316153569624078) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1117002669690388552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757857351) (lf 17247551530) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 1098959680723894292) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 111055641034802) (lf 3473729) (lf 3473729))) (node (node (lf 97318524477583) (lf 6420169582758764707864) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 90169349013516) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727597867093) (lf 1071941381091901466) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375473) (lf 1126015363751493702) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13892722831) (lf 981891931351760920) (lf 13892722831) (lf 13892722831)) (node (lf 3825655833) (lf 9372026949020989390894) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 7453223274187839537166) (lf 16577650899) (lf 16577650899)) (node (lf 9372081034555501134010) (lf 9002956954059747770404) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12550627467) (lf 1135002774548742190) (lf 12550627467) (lf 12550627467)) (node (lf 12819325111) (lf 9372026971011221946454) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 9003083042754686468110) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 134148203626538) (lf 3473689) (lf 3473689))) (node (node (lf 101716168335525) (lf 963883583041880142) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 135248588226630) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 9076707892761608142868) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 1071972167417741362) (lf 3195211) (lf 3195211))) (node (node (lf 3288719377) (lf 9371720694350722990108) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 76970511974412) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 1107970178647900186) (lf 139104664330421) (lf 139104664330421)) (node (lf 3408249) (lf 9076743951245441122378) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 11342651537) (lf 3441023) (lf 130857453863016) (lf 11342651537)) (node (lf 168228903354419) (lf 9372080988917983051816) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361377491) (lf 8781559983183671934988) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310192311) (lf 747687702794911780) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 936845489248256140) (lf 783718705078321192) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638576115755) (lf 9150485882748046737466) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1071934784022069262) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186097745982) (lf 882796790993535014) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1269903) (lf 927841589735833654) (lf 1269903) (lf 1269903)) (node (lf 1548473) (lf 1157559254048997388) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 90169885884436) (lf 2105567) (lf 2105567)) (node (lf 3506473) (lf 1071967769371164714) (lf 3506473) (lf 3506473))) (node (node (lf 1342130966965354539) (lf 1080983770423492698) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 100344237589254090412032012) (lf 5682236762817187397644) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507191861423) (lf 7748371185964799000602) (lf 132507191861423) (lf 132507191861423)) (node (lf 3359063) (lf 1071964470836248644) (lf 3359063) (lf 3359063)))) (node (node (node (lf 24740957921293) (lf 954852740864573456) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025301) (lf 8855274919476792344620) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 9224443970540092112908) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456441) (lf 1098968476816850980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116560313417877) (lf 810742501865848876) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094124085) (lf 9150539933640156676168) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 8560172033800502018062) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 11140644902) (lf 2105599) (lf 2105599))) (node (node (lf 160531650773029) (lf 981886984287633466) (lf 160531650773029) (lf 160531650773029)) (node (lf 125907840344261) (lf 84671052955674) (lf 125907840344261) (lf 125907840344261)) (node (lf 1089999767986520226) (lf 9932455956) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3326259) (lf 1108016358136594474) (lf 3326259) (lf 3326259))) (node (node (lf 103365704188044) (lf 8043465042451602014224) (lf 103365704188044) (lf 103365704188044)) (node (lf 52232104501263) (lf 666609715362562060) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731804368) (lf 882790193923702810) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3539297) (lf 945866977925742662) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112711552966797) (lf 819744752580083736) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 8043618181331607306286) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 7231817309306648477710) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946297033705294348346) (lf 11006427172) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12416393365) (lf 810743601377476654) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 9372026965513663807564) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9224281842053018107918) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 134151559610406) (lf 3375377) (lf 3375377))) (node (node (lf 1324087980348211239) (lf 954875282128011340) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12101460473106039095364) (lf 2105386) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136904835899593) (lf 9002893894868871446548) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178821) (lf 130849266253874) (lf 3178821) (lf 3178821))) (node (node (lf 131404458746023) (lf 7600761203478323494936) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 7231871351402665394188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675407239156768852) (lf 882790194058133530) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3482023) (lf 1108013059601662022) (lf 3482023) (lf 3482023)))) (node (node (node (lf 927837190414786698) (lf 756694358065217564) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825541145) (lf 9150422829054728552500) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 747675606824828942) (lf 5973401685) (lf 5973401685)) (node (lf 9372076526007534436538) (lf 134151425392676) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1286173) (lf 900818892459933748) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9298276025712291807322) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 9224480000436622770190) (lf 14967038159) (lf 14967038159)) (node (lf 3277083) (lf 909834881834975274) (lf 3277083) (lf 3277083))) (node (node (lf 128104984289447) (lf 1117005970372755534) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246157188956235) (lf 17248632906) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255266891) (lf 9002956945263654748180) (lf 8255266891) (lf 8255266891)) (node (lf 3342667) (lf 1071984262045827122) (lf 3342667) (lf 3342667))) (node (node (lf 3288670225) (lf 8043699236229295472668) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 1071933684510507020) (lf 16174948559) (lf 16174948559)) (node (lf 9150688575524852891828) (lf 9224281848650087874586) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3506553) (lf 9224416983027188301898) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 11275534480) (lf 734170311808974864) (lf 134156391448686) (lf 11275534480)) (node (lf 31339638579237) (lf 6862999537914772619308) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089990970954113218) (lf 115458116829196) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1144050661371592886) (lf 91270471270436) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 46732801155093) (lf 900812295390167080) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924883483) (lf 9371900854828492554298) (lf 67623924883483) (lf 67623924883483)) (node (lf 9150562459341049888920) (lf 882783596854001678) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578824383) (lf 1044926379994791974) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14966546575) (lf 981884785264377910) (lf 14966546575) (lf 14966546575)) (node (lf 2105529) (lf 17248141326) (lf 2105529) (lf 2105529)) (node (lf 140752388292816) (lf 747678905359712276) (lf 140752388292816) (lf 140752388292816)) (node (lf 3244331) (lf 14093533226) (lf 3244331) (lf 3244331))) (node (node (lf 26941055131661) (lf 1144046257687216240) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7453124193896525578252) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374734) (lf 9002749782979330211866) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3539287) (lf 7748542345840383574084) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1206988891270283277) (lf 981891930814890000) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 134702322458773) (lf 9150503889449974857772) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 666610813532012558) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641107641) (lf 909817289648783396) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1761463) (lf 900814494413422636) (lf 1761463) (lf 1761463)) (node (lf 4094074925) (lf 9298122893429356281928) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855771) (lf 9224254820455253835790) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 111061815083046) (lf 3187075) (lf 3187075))) (node (node (lf 125905692598437) (lf 1135009371618508858) (lf 125905692598437) (lf 125905692598437)) (node (lf 954875284611965122) (lf 90164651393057) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16443547845) (lf 1125981278890704916) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 1126035154961088554) (lf 3408183) (lf 3408183))) (node (node (lf 61026184060971) (lf 8043555114444149587984) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 9002677717688710758412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011328954544) (lf 10335109146) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3260771) (lf 1098989367538040902) (lf 3260771) (lf 3260771)))) (node (node (node (lf 918828892453707914) (lf 918823944382414872) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16577405111) (lf 8855337970971087274030) (lf 16577405111) (lf 16577405111)) (node (lf 12617996333166656897094) (lf 84671925010446) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204713140443) (lf 1125990074983956516) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1270064576834273307) (lf 918829992434565166) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9298010295745849426076) (lf 8855401038958056620110) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 9224317870850037137422) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 9224443984833743274022) (lf 3490065) (lf 3490065))) (node (node (lf 100066833784994) (lf 1080976071694614604) (lf 100066833784994) (lf 100066833784994)) (node (lf 14027399365) (lf 2105394) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 1044916484390305812) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 945866977925742642) (lf 3162439) (lf 3162439))) (node (node (lf 1071961176731410598) (lf 7822194189957278826520) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 9076545758776975998988) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028083) (lf 9076680874462378754074) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277173) (lf 16509747270) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10035389090458612408334) (lf 819744752848519196) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639145) (lf 9372026952319524274228) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 7748380186566983991310) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227422780) (lf 9076870031144286797860) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736280084) (lf 954862087988478004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 1827023) (lf 693635711173345300) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 1098986069003108394) (lf 3440925) (lf 3440925))) (node (node (lf 128104984289445) (lf 963886879429279828) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410282221707) (lf 17248698450) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 9003056024455457079316) (lf 16040943819) (lf 16040943819)) (node (lf 3490125) (lf 15972810802) (lf 3490125) (lf 3490125))) (node (node (lf 11879702697) (lf 9298113862040845713436) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 882782497476739084) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 9224317877447106904090) (lf 69827109511255) (lf 69827109511255)) (node (lf 3277179) (lf 137452510462026) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 9597722763) (lf 774708755769425936) (lf 9224471046013926146158) (lf 9597722763)) (node (lf 64324987412517) (lf 7822230229749414133804) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 127552744914956) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 90163309264932) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99516339658901) (lf 954870334661230632) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528610971) (lf 9372026955618059157562) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 1044913185855258638) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099733975230) (lf 1107976775717503014) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122058542629006) (lf 1144014371850010678) (lf 122058542629006) (lf 122058542629006)) (node (lf 1663171) (lf 141297176690708) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 91269397528596) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 15570108458) (lf 3391789) (lf 3391789))) (node (node (lf 90671650296583557193433100) (lf 1144052854756982908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114362968260748) (lf 8781289767206029213708) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144045712696787118) (lf 747682205236772890) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3539291) (lf 9076743947946906239044) (lf 3539291) (lf 3539291)))) (node (node (node (lf 95117487743115) (lf 734172511369134104) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098979476296204436) (lf 8855364991469339918380) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 972894631594852500) (lf 81373390077966) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854496202495295672) (lf 1107975676205875236) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573028833030774804) (lf 954870334929666092) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107757) (lf 9372062992111659581512) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967331868826) (lf 1071934784022298638) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3416479) (lf 115459861659686) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102818) (lf 927851487487967304) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 47834058006599) (lf 1157536166049300518) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 945837291111596052) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 13153894450) (lf 3350935) (lf 3350935))) (node (node (lf 61027123585067) (lf 9372026932528314974224) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 84671790792716) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846348531) (lf 84667093368858) (lf 16846348531) (lf 16846348531)) (node (lf 3211631) (lf 14093533254) (lf 3211631) (lf 3211631)))) (node (node (node (lf 43433863553039) (lf 954852741401444376) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 9371873826633658515502) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 9224065669270903930894) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578857179) (lf 9076707901557701165092) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14698127515) (lf 954870335063883822) (lf 14698127515) (lf 14698127515)) (node (lf 8523341883) (lf 9372081009808703979598) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 130851414065166) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 111055640870954) (lf 3293461) (lf 3293461))) (node (node (lf 10920724719606218145828) (lf 1144026468625399884) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15638077641) (lf 141300800766022) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 1107966880113016852) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457353) (lf 1098989367538040882) (lf 3457353) (lf 3457353))) (node (node (lf 1071961176664227982) (lf 9372080980121890029592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 9395585036) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 1044919782925189146) (lf 139104933028021) (lf 139104933028021)) (node (lf 3252619) (lf 1126030756914511942) (lf 3252619) (lf 3252619)))) (node (node (node (lf 114908697059469) (lf 927831143905607708) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622745) (lf 9371864823832450269238) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 9224119712466432475150) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606975676) (lf 882796790993469478) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186389) (lf 981891933230809140) (lf 103914386186389) (lf 103914386186389)) (node (lf 466993) (lf 141303753916449) (lf 466993) (lf 466993)) (node (lf 761937) (lf 9076491719979493965844) (lf 761937) (lf 761937)) (node (lf 3178789) (lf 127550328717354) (lf 3178789) (lf 3178789))) (node (node (lf 15637815465) (lf 1117009266760155220) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 1157560359734657128) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574767) (lf 9003083046053221351444) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162451) (lf 1126030756914511922) (lf 3162451) (lf 3162451))) (node (node (lf 11879686289) (lf 9371765736944066543656) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 945832893065248780) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684415537923154006) (lf 130852219371546) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3391869) (lf 9224480033421971603530) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p35069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c2e48a6d01461114121853b000a0ce402381aca28727a454186af0d6a2a243598a8b01c229f42a086b1151a247c289831706262de45c185c914da028c22282430a6605f409f49e98d6a1acc07089e922852a0e35886af151a1acc5458a830b8e4516070914313fe2e0a8a1c6af0d6a2a240708a7d0d662a2c53fc54116f127fe35a86b313d314c42ad49bb8a6e0cf22d0c0230009038635786b515121acc54585a10a8627fc8a19145002a004c4ec89bb024612041f480e114fe451c357831906262c3401981ad1455038635786b515121acc54585a10a8627fc00989bb002a27648a29143123e248428a831322920e8c1cf832d065e2c340708a2b005e27a4085914b80520012070c6af0d6a2a243598a8b0a8627fc3588319062606c407081350be5452635786b515120fa43598a8b0902048c8a3c02d150301e436986c10dca03022d0c6af0d662a2c35a8a890d622a343528b7906ba450c2d087cb0d821fa48a28a811506171c23c862695031abc3598a8b228a2de41ae86b51512450c2d087cb0d821c345b28a810902276400a89ff001605828a2c27104e627fc00a89d895032de41ae86af0d6a2a248a185a10f961b043f486e515f61acc54586b1151a1a9428986270b8a17242228a6d0182028c4ec45a18d5e1ad454486a50a2a143c2d385a107c20f6c1f4857b14fe2a044dd83a300f60f428a1c1f103e627fc00989baa28307cc1f48078a27f048c061513d83e60fa42d3513b8fce44e640087fea26f1acc35a855ca133146484c87b0a26b1c1c5c5c7a10ea52d0e2ad8b7a81c31ac43578a8d0d662a2c54185c70d6a2a242a08a7d0a8627fc00a90db015a038259ac6c70dd52c6e07b8b0f8dea1afc37180c295fb0c9c543c5190e9e29ee3f887b0949b443415346c5969e2c340cd8b3a81c31abc189810d13d22c3c59480f1166a1abc48f89210626038408689e9000a2c3c357891f0a2a0c641898a4d004a023c0ab89bb02d200bc0d38a2a81c3034c35786b1151a2bf4352809101c227a426b82c101ee1bec36288070cf1038635886af151a247c4908319061a00140708a4d004a038c53d8a8702b219240ed8b8b0aea19aa526cb430d5e0c64186802516a62c6c0ea81bb149944ce5a78b81037a2d02898c293210944be5a0912d80162d92895c025000944a6111813293d70bac073811e93cb155c31f49e393c60ad415889e493c7278c15f89eaa24f1aac23984db0a11449623986ab04d20b842fd9123860a1894890d0f70e89447e87a80faa23b0c34287811e81c30384002511b8042015288cc57d222f142486090eb0f452026404880b0ff9445616382e70635444e88284bca0570c54184902aa22314d40a0510f83ea06b2886c0210009442e2748516a213122c22045b78d6a16da883c743060940ce28c90330319441620884130b861302881c373073d440618e833aa1ff008402850fd8b7e184287dc47321e943e636387aea1ef1b043f450f58a121bd440087a4a1e71d2407950f1809e042a877c8010f151eae36287ab0a111c8615f8720a1db142c1e5472189a606841c887210eef1eb43bb50eb90162022874c3730979439e73484a11cc1439640087328fbf03643c186ed8fbe1bb2871c2951db54386299833aa1bf0c2c18381aca1bb10ec11d50db83fa0b2c09a81a6a1b316fc29750d7859608ea86ac2cb03fa0c6a3a4c6fb060a1b143a44b3d967a0c6a869c2e7054142de18e90b6a1a31bbc867c7c30e3143361b69051a0a2063a865c7690f0543263d087f8a17f0b0485f46918d4e138c34850c78d26186239cc80b0e7143162ba852e871f0d9c1c750c38d4e139434850c18d4e1a4285fc6a909ae0c1407d8743217b200437a50bb8d5a169485cc3050f9a1f3c3a350b78862105285ac8010f9142ce3c187df0fe942c6284879910161e8a857c5390a5d1e3e405878ea15b1f1c3bdc80b0ef542ae11b81428f671ecc28c50a98d6a1ac43578adf0afe2b6a3adc7a10eb5429e0dd81908d7b1af438e50a58ae6428e1b8905103212d6e1a4834b06722d6a850c575213f1ad435785968ed31f7c3b45087a10e2d5a38bc717025e1ae4381509d88364222384c6bd0e11426e18f83970679426635b86ff02651c4e8388712a12f106c84ac4090656424e823877e8db71fc436d509181e2035a847c5c90b8e4236108908308111e1e3d087868f6f1edc28c508b8b9a422628c84090f6f1edc3c2c7c30f09421e1278b84a10b102c10990838f0e1e843964b5f80162d7a840cb89074e2da283fc24f20c314648308212a0fb03c404e507b849e084a83cc7b70a3141de10f9075a0d241ce099872520e31fc437f506f970641b6834906ba0c21462834c21f04211b2e3f886caa0cf40c43b450658442418e28c821120c31edc82fc7c30e55417681a818ea0b715cc82cc3872099415e8258370a0ab14641d387b920a7413c1b850518e36413e3d0876ca09b412c1b7502f8ada40ba825d0370ed141261d38b648ecf1d643b350478fe21d3a822c2910425410e00f807b00dd41062338610a07f007c00247598fe61d6281ec717031d40ee28c9033032140e63ef8716a06f1ae43dac7b50a3140be81790358a3240ce38b90318fbe1ed2385c7f30e1540be0de8190a05b15b45a7502b82520752814c3e503e215142d2502786320c5c812c1510305) (ReplayFast.packedGroup 6 0x454e35786b50d662bcc371914d13ba09b43588af50b921a943f38623229e45460598ae6a29f1abc35a86b315e617ec0588046a29b09b40908481012602fa587c123161d450e35986b1085e16f42f45137860a03043a286e58fd61b9289ac745060944be35a86af06320c3402d81bb03aa299a890d121060943d609180c300f2439637287eb0da5437657180a514ed42d635a86af132e266481ec005158f007c563473590161cd25a1d0f501f12a261398623018628ce3f78a038f5a1ba24dec0270009257e35a86af03a216623abc2c101f51b0e35a86af0d8615044de46c38d6a1abc4af8aba8d83142403a86b70f511aee37287eb0f4d1ade36186d4889b03a400243ad8d621abc3598af715ca11e41f08afb01221a9428a851316b20c9456083630a7e280c2a98a0f03e209c42d387cb0d821b9406180c513bd068604881370d6a1acc35886af0d4a145428985c503421aec0708215046e2a242988b5915f62cec5bc8b6506c60d2c5598abf15762b04266847907c2150c09886ff0d6e1d5c1d68a2b14650eb60f682bf0cf21ffc40186bf0d821e943e4878d0a12168c21283ad089a0d1a587c0c3150603ea570c6050e4e1f763f987dc95131aec35886b3034204dc2f485b90b7a27fc4ae8b590d5e1454289850f08d629cc5708363064a2a22568c16913752b3e2039083041d2b1e010911c8d77068428a85130d760d8c2988a0392ba44ba4f9c0c501711aee0d086b30d621aec4f98539137617ac0b485b913fd27ce0d086bb08661ad435986af06320c5c4f9851d0a622d645b28b7906962aec55f8a890a86184c501825d030527ce0d086b30d6217ac2dc8a8916b22d941a589f28d7710cc20c8237014600740ad86ba8ea7156c0c146bb842a2d645b28b77167604c437f87070d6e1aec3bf8753080e2a9e1a1832883430c740d04a898a1e144c23586af157229ce5b28b7708a22e12536c49f226128ee89a832893ff2d5c5c28317061a450a4dec547141926ee09385390281257e2a18a028e9f02942f441a1887626ea09bc1370d661abc56886b115a60c5c18981a104762c3c5c141a18e9e056c4de81a08e9f04dc59d81a10d5e257c3598ad10d622b4c3a78ac70b8e2e0c07089bb13fe08545ac834913b60c9a3a7cb57026e2cec0d086af0d662b443588ad3083228ec5ac832b13d21d3c10a85c9043a1adc5c18b270e4a1dfc29885eb086616e42dd8b77170a2e1c20384090bf619241094a3b96ae04dc59d86b30d5e2b443588ad3147629cc2e4821d170610ec5934a3b862e0c4c86e8238940b0d7419c49e98656276e89a8130937b14c489b495d8d6a1acc0b9855c8d8f1b1c36c41a1826e28ac09b86af0d662b4435a8acf14762de42a08543154e281400986c50d6a1abc56789bd07d21ac45698a3b15f60afc0f681370d4a00b402a8a8900f2008c01086d114da1afc3ff8672826f1abc4ae86b315a21ad45678137140a150c0d0813f0a6a2de20d0c6b30d5e2b4435a8acf026e28142a181a116f11ae635c903c83431acc0d0813b0d6a04dc2ae41a18d661abc56886b5159e04dc502854312ba1ac45698a730282172429c853516f504de4f4802d02561abc4af86b315a21ac456986b5159e1a944ed8aa708fa0f942a081a1147604d409b8a730672172415d826d0c4e1f9c35f8733045202445a190678d661ac428985eb01c216f421f49f38d6a1acc2ad8b78834307b415f81a10b4e42d438f49db93d200b409586af0d622b4c35a8acf002626f409281f307d201e436886bf0e3e276c539813514760afc0d049db8d5e00544ed8013137a1acc56886b115a6172435789e912be257418990670122024c4f9910d0211419e35986af15a2120413686b115a60aec092812b21c927a609586b30d5e2b443588ad30d6a2b3c18990670a82150c5538a05002626f44f48125229a04d453982bb229e04344f9826d002a276c240809321cb030c11490e50dc5453e35986af15a209b43588ad305761ad45678543140a1504553809104521ccc35f86e3002a276c24080c2a29b27a435786b315a21ad456790670a822a9c2a18a05002626f44ae831314762c345c1802f0a7227cc855810c93d31abc3598ad10d6a2b3c8338541154e150c5028013137a1ac456983130b92171c5398ac7026a28ec4f489f3014a04328a4c7ed0c4d451e29a86b50d6605ac2ae5143a2862d028a2c24b2175450e12f824f008d419e3598b790a6a1ad40be855c961f17245394ac9950e0caa3d8c7b10a312a4628c906706d92a2e1939135025d2a2635986af15a21ac45698317062617142e485c714e62b1c1218091014a028c4f989db0242135c16080fb090209cc5874a838dea20043714a7d8d861f32536c6410d5e1ac4569850f06260c3415384c1152219245644a2b86320c4c0d449e981de064c01789d980b22c323afc6b50d66157400a855a8be7189c1a985ed8fda15963e7875e81c317cc28e85ec808f1ad435986af0d4a144c5448a8b01c229f41f2847d0a822a0c4f4804713b2048c1398565145607b42d387cb0d821b943ae80c322860d4a2b2c6af0d6a2a243598a8b01c229f42a086b1151a0c6418991450b9229b45bc81a90d6a1acc09d81350ac9450e1918091088924863638710808f27a45c1914313d22a0c07086af0d662a2c3588a8d123e24842898319062e)) (q (ReplayFast.packedGroup 6 0x1acc57b8513062e0c4c121844514f2172c572438b8d621abc3598af70d4a09cc560847d0246030402383e50dd61d343b183510f5e267c4d085150a1e0c3458a838b0a120ebc56f811f22960f2a1c5c0470d621abc56083e50d662bdc23e812304e60304375874d0ec60d4c05d899f1342145418c8019000a023c020802315a60e2c5b549f98a2a0c6404786b50d621abc287830d00460f2c0ea8a6b0b3a44ca3f4c0910ebf111457241dd87a2077435886af15be011c53585810d621abc56f86b514d6167402f8b188e3f1f4437ac7ad0dad17ce0f983e900e906862f9853f0e3e06842e286b10d5e1acc57b86b50d4a0c4c37a8a67021a27ec3af89df04e6120431387e90fd61b4c5238121008e1ac435783190626270c00b81f307d205f44fc475f8be61c7c3af4a678be61c7c35886af14ce1d7c4ef4a67805a17cc29f85c50d621abc3598af7008e1a9409182730902189c3f487eb0da6299c8a089c294cf1acc2f986f50e3e1ad4523c0130ab91886359862093f301e401781b1149526ce2dc86108deb1acc2f9871f0c431ad42ad438f898e0e3a2f9c313034217cc0868109004226fa2f9c5f30d5e1ac43598af7008e145428986210a820d8c56046218d621abc3598af70c42120413989f913f518862f985150a260d8c0d086af0d6226cc4fd85c50d662bdc02386a515820f942a0847d0c42283c0f882710c4e1fa43f587cb0b4d188635786b113be29e44cf89a1001e00144e18621158e1bd2310c6b10d5e008458590db005e292a2f9c6af0d6217143598af7008e1a941918621158217cc1348273151a02c44ef46218d5e1ac44fd86b10d5e1acc57b862113b309c41398a0f002a277a310c9990342171435886af0d662bdc02386a50c42277c2408a470a86283c00989c303e60fa4533862314ee2b4c1968ae5012a2c8c4ec8b2094ef04840188a8094cf011c1f481f30d621abc3598af7090204843f487ef0fd61eb436986e900f2030c018809515a60cb45724a478d621abc3598af70c42277c24089f98242171435286270fde1eb437480c08c432664090871f0b8a1ac435786b315ee011c3528011002a270c50781f307d2150c5ba8b6113b22dfc31085b90fd217a43f5832d0da62b4c018807893b31ac435785130a1e17d4228846b15d126ce35886af13f61c7c0d085c50d662bdc02386a5042a09b483383231366277c2f989d9158117ce1f2854108fa17ca4ecc71f0342419c35886b301c21abc4fd832d0022005456989c3137600c451589d8936706840498b268e3f1ac435985310a6e1abc52341a18d621abc4cf89a10a2a06844d9851b0a3a14dc38f85a1073526ce35886af134206844fc89b3133e40f2523caf7008e1454289836314fe2b024fcc6b10d5e1acc289850f133210ec2f485b908d629cc57449e78b722776298852e937f1ac4357899f134200124dcc539215526ce28a83a2933314dc8a147ff824e00123c5c12304e6120405f8a330c4d1d5e40386fb8f5a1bea3a1c5b90a5d1c7e28a871f0a5d1cce29b852e8e3f14dc1d146f596162cc40788b248d87150c13890b90b4d1afe14b818e867704dc357831906262c340d6833b136600d44dc433b806200cc4f34047862642d435786b5008e27e4086833b0342042c4cb89990a2a0014014839e86772e0c18990b50d5e1ad402389f9021a1ac457a86b315e6171c2e490dc854b048458d422988f2048413980951635067e16084d70cea44ec31140478d5e1ad485a83130632011c0d886c5148d011e0cf80470d7e1e2c35886af0d6a2bd426b90b5132e1acc579851506320c4c11483a306460cb429d8ae30b8e11e4213809513ba00540d6813e845304dc85a8b0d216a1ad43578319062600d43a1419f808e1afc3ff86b10d5e1ad457a82c109ae1acc57986a5033e2b8c2e38678844b14ec19d419f8256011c35f87ff0e661c7c35886af0d6a2bd416084d7216a265c4cc86b315e61a9418c831304521b0c0b486f514ee17241368675044a00141528025033e1d0e0d68a46854b190435786b506260c341528a9f052a0a4c59546c3a16a1ad4357899713321acc579851506321b0c2b18b0b01e2006c598912b011d1bd611480910256011c35f87ff0e3e1ac435786b515ea0b0426b86a5027204d40b48a47033e1bd42e286788deb1ad435789971332144c22283390dea00120cfc6b10d5e1ad457a82c1216a145418c808f137e00bc0f58b03033e44bc58046f5a16a1454013839e845304ac02386bf0e661bd435886af0d6a2bd416084d7024242d44cb89990d662bcc28a83190eae08a453b8743137e023c506c06100091d0e35a86af00e200bc3a18a468453172413682288e8704d400d40478d5e1ad409086b315e61b8c02389dd089b120413980c0808f1f9c35786b30d6a2bcc35280b315ce11cc02389bf22aa003c5068271229e1892023c6af0d661ad457980b315ce453453b9151008e09c42268a0c808f1abc35a914d14ee1d0c09086b10d5e1ad457a82c10d4a454418286af0d6a265c4cc80050d6a1abc28780b1008e0b6c1708a9f14ce01ac4f5444d8d5e1acc35a8af30f4a1b443588af509ae04844cb8999002a2aec1f3912700ee2bb402d844d2239454685a86b50d5e07bc0f58a0d21b6291a8a6c6e30d5e1ad43598af3229a27748a9847322a1455600780110d85) (q (ReplayFast.packedGroup 6 0x1a8e35786a28c7b1acc31e463b8d6618ea31cc6b30c7104fe093813e8283049c0a0413d824e04f20a1c12702851a8635786a08d3f1abc34f469d8d5e1a72341c6b10d0519fe358867e8cfb1ac433e4679863a19e23a2c2d121e11c360b083050e8a1fac3864aed84261cac0c7474b860a142487c874a8e831d041824aeb860a1d343a54ae984260644395d0cf0e552b9e00f807b00a92b960c68149025d2b8e2b785711e192b7e228849f0f830dc4865840a87a7146481887c0879b070c0e08e8083bf0f4c28683cc83b3076418581de95b315ac5b745878ad2161a569c6ff025d2b1e0048b169583128482b476d8ca243243b64abb8ad22e0255cc5150a260cc41b14aab968e2d2c1a58b449553187430147958efa1f3c3ca4a018d6a280455585470a862aa2555c6b50d662b642a28aaa8fc31f0c3f047f78f861fda500c6b50d66280255bd035214d29ee2b590548dff146453d86fe956b128c54e4a998d6a1ac40238aeb0c8a2a620b1c6b50d5e058a556c6b10d5e2ae455a8643156d2a962b486890fe92a7e2b784a506e12a5624c87f58ca240dc3fa4a938946297a52dcadd14b615fc56c4a8d8336063a540c3a514ff06cc2ce4a7980162cf253bc6512166102a535c9a10d6a1abc549857f15291fee12290608e3b1c74328873f0ff5299e2288a5f8f6e102a502c571140929562b8903a941715cc35886af14be2974504c6450c86428a500ca091416150450045878d12161a3dfc7f30f7d1eee3dd85189497421c5a04a478c96192409a4a0fa0922e02502c297207527ee2b98a9093f315cc86649df852e41724ecc4a5170d270e5af8b3e937f0d2c19349a18b061604023499f894a1bae2b7904c82c72954556857f1551030e061835102c61baa3f4c5d90bca14ba3e6c6ad03e215142d347c583fe023a2c2c56b0b0a0db482787c48ebf13ac351471189e211aa374c0cf01591b6616a86828daf0fcc28b45a58d5a169236ac3fb011d1a062f386808d770b0433b46798a662812310c50d073d158e24284ef07da145a2aac5550aae006a281c32507be0e42226c477064a0d3a159c1210566035407b40bf88ea02fa1d7c1250062135407d43ad82420af401780fa87171aa426785cd0cf10cee10f82231a75090e2de8321086610520eec5090d7602fa0d8c02306fd04d60d88135003e26fa0d8c515036207741ce8135004e26fa0eec1350d621abc4cf89a106320c4c56981ad14962c3401a89fb2256042a0d8c1b106ba06c42998620836326fc09a805b0d621abc3598af7008e0c4c00f8025021627ec09081b10a82150c5608a0f0026158c00a89c313be0fa4139848100ee1b543e786e701860254572832d067506c65aa81350d621abc189830d004a0a845988b4b05222a920d0c6d902c71d343b141358d621abc3598af7008e058c2a085431582283c2b180150026277c4e1812304e612041f48a810d5e1ac402386b315ee058c2a08ac10a86283c00989c3002a277c2b18313005a06840b481dd0af606c4048810d13f600bc0498a4b026a29e20d8c04707d21ac435786b315ee277c240827302461a9406186e90f5a1f442d141a1805a011c35786b10d662bdc0b185411582150c5078013138600544ef85150a2614fc1b1899f13420c4c1c581a10362001405480db021506c601686b10d5e0c64189832d036106860d086b10d5e0c5c1898b2904862c7453c821f163d0e2e0d086b10d5e0c5c1898091021a090c4fd809314f1058e35886af0d662bdc1c589d90716158c226835d0a061abc35883ad138604943af87ad0dae01e43f487d30e9a1c443e687cf0fda1ba43598af70d4a058c507801502fa277c24080c30c4e02441d747e9808e1a942d34163805a1ac4357851506320c4c0b1812b074606c60d88ad30066292a3afc6af0d620eb44e1838b089a0d7428185630d662bdc02386a50e1e1f442d2857b03ba05140b98a0f04e205821d6c38b089a0d7435886af0d662bdc28a8319011e004c0088a0f13be09c43f489f90d5e1ac456981a1008e2e0c5ac83ad0ebe2c9a4fcc6af0d621fa456986b315ee120401681a1133e268428984450122001401e803f13f6292c26a82bd161d1fa635886af133e268402080048ec302542688b0e8a07068435886af0d662bdc02385150a260c6428184ff07d20f844e18ad3011e004c008804d009600b450789df149627ec13882bd161e02543f4444d8716158c02386b10d5e1a9428a85130a1e0c6458a836316c227e422685a507d20f6c1f089c315be2b4c0478397079511361c581a116f6158c35886af0d662bdc18b83130f9a1f4c3e7874d0e2211344ef8015141e09c40b1812b018a2c94121822314f111363738af90d621abc359844d15ed158e02386b10d5e07c40f98a0f0026270a1c5c1a10d621abc3598af7008e1a9456083e508fa0e2c4ef80c50ac62dec58a8b61164a1d7c1a987610f5a1f444fc85a5205207cc507800f138527e635886af0a2a143c2bd83b107a22b7a3afc1a10d621abc289832308421d7a2b1c6af0d620e2c4ef80c50d662bdc560847d008e0f940d086b50d4a0c5c189856302e605f40078243138629e40f9826d03ba15ec2d2855b0f9a14cc3e783af2291077628a850f06320c340ee438b8d621abc359899f13421ad405d838b0ac605cc00c89f900090ebe0d086b10d5e) (ReplayFast.packedGroup 6 0x2982901c373097548062b58a90a3ff0a4c2b8907ea3fb191484751fb8fa247e650180c0a3ef1ecc3d48548a3eb06f48195055833641528f9ca7d10211dce24c828b0cd10e463b9839094b3190c82b4a4193421ad435986af14c615f45344a3f93421ad43578a3f0afe290252bc77d1021058e35a86af02c6268452b857d14b147c60cd8ad2a3df0a4c5764afd86962bf224ec4d30d4a190c24e804707c20e443d5847d08f20ca28f6c5950d4547ae13d863ca3d3041c08582cd0159479e163810aa3cb0b440d651e385ea047a8f0c5c3096e10528efc27904bd419e0d99066a3bb0e9c1b651db827e05040c982152321476627a83c8a3af106424c8414a3ab09140ab51d38366091457451d185d60a823fdc7fb02b142be8578142a39f111c8c051cd8a6a14ba8e5c4b7230147260058f38a38f002c5fb51c5801632aa750c0091d41470e16182a0a38316dc1888684a37f0c8488651bd864244aa8ddc2cb03ea0c6a8dcd1950ccd42b61dc90ad0b4946de2dd91b58bce19b28d9c193236305f429a813e829f093c0a751af849e083a2e8c61d0ba146b61fa85b6a357106c69151a9840216ca8d3c0c5015942c685884a882d705ac0aa51a58b36081c03751a3824e0c7489551a184560502116c22d1375467e20c919d893210228cdc3f70f892c5658a871b0e5a2ca28b0c447080d1dbe8b0876ea33306cc0c8475f8cda199c179875ea32f19bc33282c90d0946561678684a32709ec31d518da31a014a35cc6b90e0546460c7872b0421463e148907aa31b0b440d45065852241928c5c499082a10641955189801231828c3c4af0a2d461629b8338a30710bc20951818b86105a8bfc07d00a145f611785ee968b03f43f980a9015e0a7414f8b44a2f715d44ee5179874e2a428bbc3ef0b6545d60fe8054a2e70854070517186e2432e8658408a2df07448b6c17302a945ae2ba873282df07240b78154a2d30b543365167883e101a4eec5bb13b940f6250903ca2cb0d7457c516383f2075a8b0c6bd0319457e139874a8cd719c434386698cd6148c334515d838206328adc3870cf145661d38346a2af43dc40751558efa1e928a9c38708320cf28a8c4870c75453e18e85330a5d4536062801ca297087c107514996361a3a8a1c07b00352c563c3904f09422bd4204838708322c528a0c747217a0aca89ec24502b6055a89dc61d0ba544be86e910493cb279428c512782d2055a88fc7b520f240e482f8b28a23b05a409f511194fa169286ec29d21b944162dd85750cde19b434b867b063543e61168167137543ce3d2856506a143c6110820ea1c314ec0a150dd853e0c6a86ac4950159433e1188142a19b0b5408650c98fce44e433a50bf839205940aa50b582d204f2859c16902a942be10a8210a1570fbc84350a98d0e167a843c2050b6d419e1228158a0ab1ed481c818d03661ec483881552093056c097503d86e2432c3ea503783a20552818c2d30d0940a610e8b4a96ff09145afc15902ae06cc0ad8b5e96f72d2c09982450e06056481c81b303192dd625087d505221e0c8428b6ba0722d861228191036605625afc71703192d5610f8b4ba0e6083a5a2c27f06352cfe097818d167b056c0d9815496630084595c31d00091cce18e85bb0e652ca61488b258422063c10a8b238326050a301c61d0f661f743014b21858a06b258fc41b080d2c7606280a896371eac4094b158a760cf2544c127221927963c3840690171edc3ea47678ece0db2400c1270b7642ba3f9c02101fa03b23f8c4a105220dc410987eb8e5e1dba3ebc4a106e11f56250840a8f9f18142058687093219ba061c47f01851b0e0f886c28f87048488f47bd824243ca0cfc6a9033d1ee63558a888f5b0c84882476188f61d82114c4d104511e8609090be8f171aac3c5444d87be113205fc123017d140e26685028d771aa435d479d8d6627923a6c27d21a9189e35586268c4b1aac312461f8d56187a07cc12101f103de09080f681e7048407940f5824203d207dc12101f51a36353868c8d1f1a9c347468b8d4e1a2a039c12500e5188e35586228ce71aa43394079824a01e203ac12500e9169e35685a6817b048c05e40c18246030233ac6a90ce919de35486768b471ab42d1473d8e9a1cf2391c74d0e451bf63a686fc8e7f1eb43ce472f8e7e1cba366c73f0d991bc63d086f08dbf1e8436f477d8f9e1df23bac7cf0ee91e4e3f587928f1b1fac3c6475d8fd61d723cdc8010f351dce40087728e77200439d400d901600323ccc80b0f311ebe3e187d68ddf1f0c37746dd8f861b723d4c7f30f791e9e3f887d48a331ee428c45098f5e14223d2c7a90a111e8e3d385088e8f1e9428446c98f461422182c74706090036364800c96170c7481f4077824a01da3e6c3e50f991d7e357875e8d031ac434046d98d621b620d8c31f03612c0e093911087170aec1c545f3824a17ca159c4cb05652c06356913c95f30c748704af7934242a219cc31d06710e0618f83808b6b1ad42da45b38d6a16ca2d8c6b50b6116be35a85ae866f0c7419b433d863a0cf2209c32108251046190841095eb15cc1b74af38d5a40a219ac31d066910561908414882f0c8420b437d863e0df21c2c31f07090556094815486ff0c7c1bf4383863e0e0a342c6b10d0918fe359863e82af04a40ab4159825205620a9c12902a5)))) (q (q (ReplayFast.packedGroup 6 0x27641c48afb1416056c28e851b21462e1c38181950b4e1f4437a87771382172409887071716413c24e837093831acc3578319061a29a456e81db00b601a42f989c093b3147428d857f0afa2824509495f9416056c4e18aab02c614d459d853117061bfc0b98a628dff172437f41378d6a1acc358813712be2b344ec8aca92bf147428d857f0afa257c509d0a3170d27662e485c713d10f3e59d86b30d621b14586812f071a1c1c51c8a371716171c195416393862aac50586b50a2a0c6418b89d90a6e14e41cd818314562d3c5c08b3b16b2058c3628b0d16be0e348138137142615fc51a416396f22e0428a850f06320c345738a8f079e076c0b146ff8dfe04c24eccb7917022e0c50589d9138614ec555815b16b22a3c28e86b30d5e47dc30e8b850c22111c28c875b22b22d92547c34b16c9276659d8b81155e1b14290851f221a270c5558519209e2ccc5078371151e2762557c9c315561ec4838904914152ab6250840895572b645c0432f93861454197839a951f1abc358851d0a36199424c89c315b2415a4d0c6af0d62146c28e86670516199424c89c315b226843da4a85a1ee1e8a505c9c317022b6428e851b0a2a143c5b783c9141e2d3c54290a3170e282c90b824514b62d5a542c1b302aa44ca53fcb5705262d3a53cc41b065129de82f820e94e7008407e805694cb064c5694a5d883a2b2252cc1350d6a1ac45328a5c948f03f405745ff8af62aec35986b10d121ecc3dd9079026a1f7439787850bfe102c20385c7148e10645c191730421292e290851f000929063448a76947f070481d4a01805212d41c149c38a42147c287830d000a00a4013811e936700a49084999947e40ca4afc7b5209a40e45238190808f257c5b780470a7e14542898b4f170615cc4cc8b5906c626cc4e1921b16ed270e35986af138628048208b849403270c1908b4f0ae62d9435986b10d5e18744a38abf157a1ecc2978a590eb22e1c1a38575141d26ce28985150a7e26641b1895f17062dbc5a78573008e1acc35886af0a1e111c4d98321138618445c2861d128e2afc55e87b30a5e29643d48b870a9215d4507815b079228024e1cb4f0d660c4c18685c10b862e145c382a316ae18741498a8e9367111c5ac8b830d661ac4357851316ee29cc21e841b0f7618442df8b57155e2acc558872f14fe2e1a4ccc95f17062dbc5a78573008e1acc3578b570f762664397844713662c9c4e18a730c2216fc30b8b87048a296a4e1c5150a1e10c4209833d0f5a14ac8df839e9367111c5a786b30d621abc110820f0422091414582930522185c5c38b3314e612dc3344999969e15cc5b286b50d5e1ecc3ac800900160d1c58b8b41074a283c0e8859c92bf2dbc5b28b4f12be26644d98b5713322ddc18e8573001600245a08b1702522dd48958b3293671acc3578447136629ca4afcb6f169e15cc023853f0d661ac428a851316b20d8c4af85bd2419257e5ac86b30d624834289850f0b7216ec2358a73170e12ec556477388a227921a6c4190651011e35a86af0a2a143c023834d148215d42cc859703660e941e5895f13861acc289850f062e0c343b98a790b8616fc2358a7304be292c5424a7986320c5c189830d214629e23b9c773168d290602385150a1e0f245c0834d16de283c52081b3169e1dce2b986b10d5e1eec28c86bd209e06443b9837094c71ad43598319061a075c8998a628d4b1af40c84585843e41aa023c6b30d5e011c1a685bf0c26489c308434da3322e1a023d199170e47f4358905b09321abc3328b650a82011c2928575069a17dc30e85150a1e0f242b3853f0d6a144c2c28aab16922d445a983a7133211ac56b45858a2a143c1e486b120b61264357866905161eec28c86bd209e481428a8387073e2dbc004836d03220e9c0d9904316310d3628a850f07921504023905b09be11f48cc86b50d621a9457f8b7316d22e24840834d16b62b6c1c384c90b0a1eac17288130d1948ae3f290eb0d1948a60b4801ca44f0d2428a8b65240a0e7c0048b1700f602d400c505ba0b62dba8fec5bb0b7e2e0c30e8b84a0b72d945a7905b24092d0e09082bd006a2d0a53fc6430c8a1acc35891fd04222e0c10a85b90bd5296632186450ade1ad43578a590f761ed41d286bd1342064453f8b80a3332dbc5a79199070e2d94902c349069648128ccc56f0a32413c3dd86bd1522283c2b786b50d5e0db457a83a5148e46642ce520586722d62540c56f0f761ed435e8769240a1ad4357818d15020dc2912c7a70f61488e1498190a14715cc35886af0cca199c24c828b214548861118130a43f066c894521d8ae62ba290dc41b150d1dbe2b9876e95df15cc81d476f8ede0db254dc6b30d622bbc3228a9a87a70f4c2c352198ade2a4290bc319061a055c0eb520da41a17a290ac6b50d5e0c6418681d703aa0f142cb52138c3a17fa908c31f00091c7638e81908e331fdc38c52078836279254cc38d15212986474857d11c5268681c8769032226841b847178e2e063a381c12f0e0e481c3814a4f8d622a642bf8a61149d483e89c874696032c0438f85f2a41b1064543ca87065129862bf8a60a0a7414c38d4a5b85264182520ca410d6a1acc3578a5aa417127c2054a5f893e297a532c57d14c9482630087e120f1481e827903906e24816523818ea0d741ac1074a618c8a) (ReplayFast.packedGroup 6 0x89618e822497071a4c2cb4a418ad229025c0c21d16f341cc1084b77843a08425b9c6290bd52dbe57a857320a12da689f86e522692d96160867496b709f413a815692bf139c4af4b598946102a0d7c017003a0fec3e241ab83560c440d7413d862a0c3c13a81ad02792d5e00e801716a712141fd824096a315ac8ee4b4f8006080c0fb806e969307cc1f485a4968f0c7c2c583ef07912d16294851f0bd217bc167827d047d2d0617a84f90b1a1a8a59dc27309020304872807696670c8418f84ef079614442354b27864212142354b19863a14342858362962f0c7418f839a961b09cc3114aff894610220d1c1a3034a08fa57dc40721260ca257bc2f309e2183c3514681859e1a0256eca8f0b6a0ff400d4adb8aee0f141c04ad984b2056256bc169223a42cc85f8141039e2b2c023416b82d214d40b58141223a055c1778275008d2b3629d814095972af4563c0170daa48a255ccab9158e0eac1d88f46958f3d741d48f4e957f0be427c811e957b09e40ab4abb8d0617c255ccca319320e9c64d4ab585ee2992559c5970b3e2ac60fd85b6955f120c1204aab89ce294a551c38d064d2a8627991e29537127c8b84a9782f204fa54ac17902812a3e1fc85b4950305a45384a7f83a20562538c13f05960502537c2c3028529ae166805694d313d43504a6589ea47b2531c4e909de105a52dc34b06512966228903c94ab12cc8c04a53890a0c5a528c3ab06e1293e27b84f90b3d29360fe82c5047d29262528650947310841944a3787f216ba51ac483145713bc1204a138ae2296a507c6930c21282e2cc859f21560552504c4b3070527fe00f807b15ce014c168810893b7009c2bc83828ff718348c947bf890e18f23a6c4670b82104a05fc093017d1c5616d8263220d1b5e26b803501f21d5c33b46b584da172431146b383da168a358c4f105e6183c34f46af85a61a0a321c485092602e230bc103014d17fe33c84448ac7125431f45178aea1a0a289c5210ab9011e02391ba8a1f011c5a2449d808e44ba1c4c04722090c6e02391868633011c86e4317808e1b5a189c0470ac50c36023910a8557011c3a642a9808e4452120c0470a2d08fe023831a83430a4c14b8cf483170aa418382aa826f0904187823e826b11441a34047826a2cec0238b5703422e048168b4f026e41e43da906120be40e4122821107120854591818a826b011c5ab81a1170240b409a830d0b7641ba023cb57169e04d402386b10d5e0a2c148866909722cca0d0c13521420684023430d808e04d42bc86b10d5e0c4c18686650cce12e41504135808e0c642918135213e06861e2849c826b2e0418c81350b722e1c55d87bb0e5e2e14189830d05460c5c0d08b870d661abc5a78b57052617fc10985fb154504d6189830d054604d21c4c1b302b244ca09acb8714fe2e0c35986af062e2a8c09a81a108022e1c55d80470a26171c2e48715152e29c40148441014a2a54076431783422e1c55d83190d661ac4189830d071216e41518b4f16ae2e0c1498617169e2e1c18c838916ae0a4c0d085b917060c4c18682a308022aec023831f0d66143c18b8643211e2a6c25f908b005229bc3ff823a8c2f2a8435986af20c21eec122872f0c2e084422385cb13c9068618c8b870d6a2ddc2e081a117011ad618c86b50b822dda35ac6b516ee04d418c8b870d661abc18b8313061a16f41518b4f16ae2e0c4ff8293228e2a8c11d85c914e11ad65bc8313061a0a8c18c8b870d661abc5bb85bd169e2d5c5c18b85052618745514319808e0c7c09b86b50d5e0c642bb85990a5e04a490a471596662e1c357850f16ee12fc55a431986322e045a78b8706260c345ab82a3052629ac5a78b8716ae161e1498a5486332e045c38b4f0ae20c4c1868b5705460a4c18c858703661fea2c3c3a5169e2e1c14985710d661abc0c88ae90e2a09143df86130b0e2e1218ccb81008e0c7c09b86b10d5e0c6418681d72266294c4698a510c8614bc1bc8a4e8b430c7c2d047d98f0e1f624ecc29320c5270e39782109383276c19449a180f601424ccc22120d5257e20684bc92bb149c295866501d6199a3bbc07b00311c0e07c86ff8be61b1635b86f88b4f09cc24086250aa7169428aca7d0fd90f3e14b8190808f44b41e78137008e2de21e7c3cf168112765638b64879f257409bc9c3026e2dba197c2450c2504de5a7851b0d5e1ad409b8597074a14742cc81b321462e1c357851b0d6a04dc2cb83a50b3206cc5a783cf065e2ccc28f852122190f3e252829721490cbe28d86b50d5e04dc2cc81b30b2e0e9428e832f21462d3a197c32f170e2d3c3628a81026d0cbe29d832f170e1abc28d86b5026e165c1d29218865f2d641c68b0c826f0cbc5058513026e154c28a853b06c50cbe09b8a0b0aa60cbc28a851306320c5c1898013002a06a41b18ab90a6e0f3c36280592236042411d80ac879f14544e1850f07920c4c18c81a917022b644cc8b4e87132e045c381a18d122e1209bc9c3026e2dba0b1c1a106a104de0b1853513862aac505815b167629945058163141e2e044e185150a1e0c64186813707922bdc52c817303ad04de4e18aab17022d3c505815b02c614d428a8533073614c45c18b59079e257c4ec8b3b026e00b429f85210a3e1acc3578313061a0e2437f8a49030a2a8c4d08a4c8713270c5558b81169e)) (q (ReplayFast.packedGroup 6 0x44f2969d2d304254cb618581a8a65715ac2b98f24a65315ac28c53278eae1aea992c4b907054c8e2b69278a6430b4c333531f8526084a3f1c7870fc54c7617781d48fbf1f7c204531b9a46001c62147498e920eba98cc2951e114c5e30a82f314d14c5625e866ea627081c102801aa62309ec31f530f848a449a93fc51124fd3e667cc853b1cb54c360048c6aa27b1eec835870922794b2e96587baa60f09cc983527796fe40a2808c57324ed3e8e7d185370a664042395c291256a1cac834530b9cb614e47f95309a32e4c1e51980c0a60b2efc5738c56a6070d0419353018ae64bfe250851920ae1e1c95dc3450fa939ae95d8e6aa5fb43dc8cb52fb9d8e14c4767524b8f0e492a97ccf1f0a623c9a735ce6f0a6239aa97bcfeb0a6a396a97ac78d08494bce7f585311fe52ab620d8aaca5e3002c708513da27a4b1a977cbc70a762fe2976ce450a6e39ba709c00b1c254bae29b8bf8a5d31a4c33752e782ba42aa972ce3d0a763cfa971c2231ef14b8636d8724a5bf080c90b52dd802e1b5400e52d5883a4b5296dc41d083635f296cc539178d2ede10f829103362de2490c21d176d0586579816112421f4a96bc21f043a34ca52dc41b14b54b5620d8d32a5a70364968c6f10e594b3e1109272a59b091453f52cb8e124b1a964c4b907094b1e10e8130a58b087469752c383664832960c4ed097d3e8e7d385311f454afe77c8dd905223d1295ec15904ee0552839c29520e54aee29c853520214ae60b49036a56f097489352b58522063a8e9c15723a60552959c27d03054ac612e8156a55f0fb400c500588424012956c1f9047d4aae7e9856d1e014aa620d841d1ab94a9e0c98ae6a54b1a143af52a3890610fa950c10900a14a7e27484c0a53b2a844f9529b81fa02a294cc201040e015294bc38509ce12fa94ac2cb03514a4e11d82cd01514a462448485015200f400c528f96b608fa946c0ef01ad4a2e2418444a5130b0c11d50cb8942432a943c56d0f754a165af824515d94a0e0b9808925030d7c00d460f8a3a146c307866f0cca0b24869527f8736015a93ec2e7047d49ee1ca824099ab48b466a526d85ce49b293cc29116c31eec83086bd16c149de148906ca4eb49c4665856d190d49ce1488210a4e315ac2b98c8e94570e148378a2aa4df443408f526d85d20562935c511088949a63498664a4cf05c40ab526580a60b4402a5263888a104a930c17302ad494e9298c43043a329292fc755065549761228152a4b704c453bca770e09496617b86a0a4af1d5492ac7090e5e4752929c21f044630da928c21f23a9493e83890470f4e04c419485470ba5493625082912119492e383872d23ab04c40ad91d5041d492628e825d0d26431c0ab861308c61544923c2850c7d491621e848f014d033e067801c86e315cc1b85243999249062b98c8ca35f087c8d7523f80460eec1ca8380946b11842094a098966282451a8384a197432c1b7523d86962a1a91dcce50ade332291cc49f0ade422291bc15d0696270291ac447048a186c30a5233852a128c8424cd5987a108466a5231991a15c4672522f83f6075284ac381070a0e1c24c9094a45b106c20e8c42a26b048c89a47678ad61d9a563c169158d44de0919136a22b048c88a45ff891e17fa5a1c4d516851c762b8871c8fe315cc3f840c38246030a361c6ab0d8547d616d91f4a32704948c94a8582462a1284fc3d9213d2b2e0b48aca8e2b0abc38a47b982461ee290ac3eb2429460e2de9182a42307cc90851ed83d247b209ec277027941060939040a45315d486c40bf84d602fa36bc2bf0dad0e3e1eb838e8f3b0a143ce51978902465a2d1c3e90b452d9626b8b64a44f14dc21d9100970715d45c14b0d89022c321bfc02306fd28262bc8a08a18f16fc8634a0f8b7e283a90dc57306d9424e1689092968f13d45a3502d85f240b22b1c2870ac51fee24387faa43314ec19c49b9824e26e290bc3f1011d485628883ed06720cdc29b8440a4230fa403a871f0b45483612e8158a40b11f42a08624a3fb07d40ea479d891a1e72051c27f014608f28fac2af04c60c128f6c5810b4947760fb82ef02a207528ddc315062208e239ac0c104a61cd4370519989d61a828cbc2730c49464e15881eb15d545ce3259172a26f12041399136a30f170c297517385be1a328b8c0230705459e0cd909894cb19b433485bf14c9457e2b691f487a715a41e951478b82119c20b4b85878a2e122d1c1f30b4544d6240915ea2670a4c2b8905ca25f1e6437946c581f21b1403c464989921924255512d8a6218a42ad5123893e413288ac2730902448a885c747227219da883c7ef0c4d432686486268d77135c35d50a1a14218ea882c57b0b6543963d1879308b12a16355827309022a1431250dd8d6e0c12723c45122cd1d9e1d39101067a0d241c3876722b1344e04c832a9a133424689841d1c8d342620d841f1a1142ae0cd812e806f04840928036a147037c08550a18d3e45ec351509f88e213842845093809e043221ac4350481423e12e8a7ea1170b2c11c508185a607d40d3507396b2128c3ef506f87060fac1c250638a7610c419e505b813a414606a8210a09310640575041835622e2816c4f90d3d409e2b685188a47148c20b437f872e0dfa5c4c579232d28d61f585c3230228d420a4b87883a10225c2c5770709) (q (ReplayFast.packedGroup 6 0x26ae058803d25b92166058803d135621644d581b101622d340918125058e26b440c8817135f0aa40358004935b06c40588b4d02460194030884a935706c4058803d05e22d34091812510a60c44163931d134b0aa4047850d023e036c4254853934a06c4058803d05e22d340918853020a08fc4d4c0db0b3a211c0fc89a783ee005a4d2c0b1007a0c54187827725ba216608781059d560412429c0dd23cd212e2ce8847908e214c00242a9934e26940c289a8836302c401e82f105a2414418a813d034d00f60588123024a00f403d801f1032205c002403d85e22d3409182a9009200f4043804b21ce26ac11f8101023e13b427b859d0362216400293e1108a4c744254859824621624d5cb4d0552021c873803d00920bc4091859d13560014423825503a926ae8158853908a212e0c28848908f211c0c2884a8b3b2144429800485530bc45a68123024a2064a0b8017102e269413b91dd134e06144d480dd05522afc08f8005040a13b427b8045004626c42ce89af135a26ac2c0836716e14ab617792ac873b0fdc1ce542183fe069a071c0e30009507e20184a8a8330b34a0c541d85a201240854b6d858e0a823e2c0490f89219e025810a90b32164433885d06ce2db2a0bc01704ee4142970c3fd282d49f61789392a0a30b4411f81fd20a147960fe91e4a3570b5434250e781ba0b1c869505183fe005a7cbc2cd02193b1613a927c9d87107c11092e121e13af60e78ad89d6b106405641af818a06ba755c10b014d396627582409ba741442044dd19ba2374c25084a31f35374e7d084a51f2d37466ec8dd3093e37426c6ce591b32363c24f8d8c9cb3439c25284a31cb1368e76b8da7094a3ae26d0cda11d8a368c2528eb49b433aac251849f1b413aae75e8daa9d4b0dcc2604d1d9a3a3a94755841f1a31347676191ab1a393b0e210841d1d85506e1fe85b4a833027c08447238e462052a0bc207011d50562de84149457120c51552698aea49a2a09c0bb01715046241940f89ce0902a06c5e9059e08e29f9d3f32201502e1fb8018a8130fb4a03c3f10031501613d80b8a80709d405c5401890e18ac9fe50d5a1aa17ba1b7c38d06dd4ffe06580b8a7fb18dc24a80b927f70bc412f53f980123a029fbc5eb0bd218541668275014a08e28bcc56b22f14fd617582a2a7e70cf45558414a7e309d413f80b8a7df23bc479833f11f54fb6167823aa7d72abc88053e982523a1a9f3c4ed01d94f961cb8338a7c73bd40e18e7e9d8306ec0e08ec0a7c304a4002533588364cd29efc1bb03863b924ddc23713754f7683783a2a523120c94851ef8ae247ba99bd32b266d461e18f9186941315e45044acb862a2b2a5b9c53116e51afe2b886bea7b704a48df43cf8ae20f3a8f6c3db23d94c960149324a59300a4964523f8aee48fa9ecc27f04754f5e20c8a46a7ab15cc7d953d383fa0b4c0d653d1858a0a829e7c56d250e1af495a53c581de4f125bac57316e9277618f81290af227729e6c4a11ffd4876148921ca797389411b8d2aa79305f40a052358836087c2e98407246a083a9e3c629141d4f1610a80aea78704a44dec31f13792dce2dc8b72a70f11444f2c56b074e14644f2875b22b20c94548436ba70e0daa9e0c34b1ee5459e2b691669cfb002c73e4fb58ae615b47da53bf80163a1a9dec5731cb54eee0058e0ca497492c5c353b98ad64bfa9dbc34b08a22bea9dac3850cbe165a992c57926494b262bc92c88513060414453b38ada3f4a9d8c41d27394ebe2418614a75b05040a1816703454eae1fa93a9840a16ca9d3c00719894e96675856b199d4e8e2bb87429483114452053a18aee16ca9cfc4a11e294e763d889e5208e2a9a9cdd39b1f7615cc784539b8ae215bc77d503d88a20e9c81e539989463eea3dbc45116b215bc3db464d8d1219321b5c41d0f121d543dd8b8706d60caa38ec6890e394e5e2b787baa72b001c644507d883241f29c9c27704bd4e4617c86a2a71f007400c820303054e3682f856d20f14e2e0038c8ca66f4cdc7865389871a2f4a9c3c21d24a94d462dc935096d70a4c3da8b6b14254b86970809aa70b39642b78e68a6ff4dfc785856f1e394dfe2b885731fd11c4e0cd90ab0e264ad2571d37f15c63caa9c1d381203315bc2b59018a7033fdc2b48ff0a6ff15c42b98ff6a6fb12043dc537b852a3caa8e9c17323a54de61c6819b16dd4dde10f936aa6eb1e3c22e5373800e33429b8c56f093e427275ec4a11d794dbe0ff9294a2434484311536d89e21a829a8c43f26a129de53b92c6a6d749543dd5369852e2a929b3c0cb00394c5e98b8610a6cb15e41c253638b724d429b0c29504254d7e0038c40a6a318a42f7478395fe1e0c9a88788a6bb18a4308535b8d5e17aa947c43f0bdd447654090b302d244740ab814103ea0bbc9475359852636aa9abcb5b008d0bb617686a2a6ab08cc0a153538be217a414087bea6a340e43978b28a69f0a4414a8e32a30f15e48c3534d800e30e29a5c00718a14d260038c989ca7088472953478e4a1e9c89d53458d5644da9a1c2f70b2a29a29a0c25524cd405e7368539202d4cfe635853919c14cf614886a5a0c21eec0a686a4a6770b0c11e4e5da646397299cd279266f15b47f845ed8c4a17b41a85335884234b2999c57324f14cc666c853119c14cbe7e485311fa933de67b913d843a) (ReplayFast.packedGroup 6 0x529e82f87850fee084420485cd0c9d52961779356a947085475a54a18922527e1f6824092e723644b5857f12e552762938001070a25a4a468ab890970004425549b855e0aec49b5499802e0fec00e54978a4216a42af5495837a2342a49c5270b52166aa48c5270b52165aa44c28504f60a1ca44850d16ae02e2a44c28704f602e4a44828704f6523e24380b8a91b245c47e820b125d522e15c80f2a91313cc120548789e611aaa42c8bb067e2302a41c87b110a0cfc43f5481812e024c440547f80d240aaa3ec4f3017151ce094827728e54e4e0949392a8f7172c1368622813f049c04f8238a8f3002c0038cc2a45f48bc2cb546f8a5651baa3bc9c7220151d6295842d082551b6a3693e890b328c4094812710b2075aa39c2f304bd51c648a833f121551be2458485082551b60058f0687c70f8c26980750cee44e43684a3b947604caa35c52d0002014c05080fd222551a609381290002003c14180cb030609040fe946787d60152a32c099012e20faa31c0010a4e0e541c083f100a5425620e80010a4e4252a26d44d115d51864cd89830b962412a06c52b0a42049c09b827f2819517e29083f307ea156aa2ec8a71152150444b545b92da0cfc4a3485390a6047aa2cc2c90545515e49c858311a55156233902ca8a7088471e4e43824e38aa684cd091c86399c2108d0ca8a3162c534544f800e325aa25c4a52895513645e809910e1512e14b892ea58b4b1477153359dc6087c79352e3a66a3bc420f8d26a5ab00d45ef4f71a5aa3bda67eccfd043a3722378c71b0de2035a6bbcd77043a088c7b84d779aee087c6a052db85a608060938201035135366a692db1ad535f66be821d25c535f66a1821f1af935266a4821f1b0951260008127058a50a402981ff0351511e02981aa876f0f5c1b383b6a88b241404c8982a88704a40fa81d6a883066c5e9543f8a56148409485f1015e348a9c6d38d04214e7e9cf8f1ca87b36cc24f8db48eaf1d5c5b2543b85864fd2a1ccf3f071a3d6aa1bcbed05222f7aa1acc2b17da0a4c5ef542fa85e364aa19c00b103150c649b89350b8e24a2a17cbbf033636daa16c2b1226d253e45e8035129d50ae0178031117150a609381aaa5eb136c201846f25ea1e8a9b7c05b00ed2cd626e83d707712916000812700a64dbc02b4a3d824e28f40cd8f0d071a3bca51ece45071a396a518c127237528be13885430c4926de2368123136e024c04a8a23143e289426d848d0d5a14245138b3504e603024dbc46d024626dc26d8a310a121ab41808a2f01aa0a92518c6fd166a0acc89f826b142d26de236850b0246288c5188a4504d61ab4152913f01a61b9c59a86b7213e047c51e805b00ce26dca13c1f300ed509618883150479041621891f280870314053804305a20412a11c02700462e72a0bc16d02e208fa9f9c2d502114ba62df857525d14f261f5835506714e6694f8416a71716f421791f2a5230c3c13e8eaaa4d3120c235430d89ee019c1f8811f23c60c1c184830b05e20bac04789f3061a4a44120523f893e415a3ffcdf705263702186c3f1011e031404883d1079615dc18f926927c200143ff9411015202b43e2830d04762d5c24385c5030648fc29f8847908e16743c58934908f4c7442381850f16232298ec8490f162392934ca2b0706012c054523fa7164fa2910c007190947ce9f98412927b24ec49e852ea30b48fc12045e184ba055c30a8551050a1784246863e970b009c5c2515d874e2a7a873d32b06d92b6e0138ada8d73066c35c90aaa0a70e3457a472b83361caa6edc6f121212dc610f925a96bb41c49104b11883a2bea53bc5bd08251f5e2b587d693f3066c4fc49df8336277a506c5890d4127ae10e8a7693a715cc0c649d1870e2dba4e7c56d22b92736829818c939702a410a841913d127262df9268938f10dc12049c58a6a4f224d7c535135d26a64d4815905ea08fa4d7cb03149a050a4d6c63d0f7e26ae24684129353055c0fb8158934b1224247841293470a5c1498d8890b30c24183823890a70bc405c48098c2a1a7a131c6592059089e131820b044d191627186450d1a202433a4841887e4614220416388fa151c0b18076903320646ed93991f5d206640c8fc7094a377240cc4a1093e37a21dcc367098e1d1c3cd84aa807b02c401e42a9867e0d420d8c33f0771039e0fc81da807f15f42d291f30d1d00f601e81b10242048c05b89d105e220fc09289a31082001407389c503fe00fc04792170daa14341fb89cf1396047c4e6833f005203a45ae836713a5039e0918121007a20fc4208b4d0362001409289a305520fec40c808f062207e44e381851392039c86948198242048c092803d134620fc42081b1000a0bc488680410046047c4e684ed09ee274c4e78367162200245ae42a98246048401e883f10822d340d880b713a2001409289a31396007410191dd138e06144e489eb0a1a13b427b808f13a6273c0208023067e27341b38b5c83630484091803d107e04944d18841141900f6058803d05e22d3409181b104ea0b3411f90e7055207fc4d4810a855302c41668123024a2d3487382f104ea08fc4d39051055106c60588b4d024604940d888590252214c16389a5135620644d749ab934a214c16389ac934b214c1638311036202c401e82f1169a048c09289ab23ba26924d8c0db023d))))) (q (q (q (ReplayFast.packedGroup 6 0x288c19a8aaf04821e7e510848f136e27522a6c241095e165c28d85750ab618cc33e44af8cae1a7c896867c866b287c23b83e5024213743d585090fa21bf45798b49056627f44da800f013103ee02e84d905a60b3c0088a1905aa278409088af0592285c4588311060e12bc513847d01f628a439f85890b1628741ec83350b6e14fc2a68a210d16288c26e85090dfa0acc05980988d17195c34f89e70cf915361ec833f09c243ca19ac2d3059e004450c80fb1452017439f84af144e13641888aaf0482288424789d504e616dc16a82d3059e278409088af0592285c45882ad0b1216342c587e91422287433e82dd213e194c575852f03ca15344fe40fb85a60b3c2578a2700ba0b2450b831105be09042db85b30a7e15ec07d8aaf091e28844ea84e30bee43048ab919681f70c4416982cf066a286c2d9857b0b6e14fc02e82410592285c16f8011143212bc513847d09b20b544f0812101f6288424b84e30bee445c86083e7101e26d487b862504e2003c4fe40fb85a60b3c1648a1705aa2784156848913aa026407d83e18bf21a2a07dc2df232e1f943f390eb217a430c15980fb143a288c01690f4866b017412083e105a60b3c2578a270022286416a89e106220e1c3cf84e314422abc2448a1f013202ac19280b7142a17e46a883350a6616da3cfc2d3059e004450c83df00ba0b2450b82df095e289c23e84d905aa278409086c921d61cfc2bd90c10ec317dc2fc8a210d1702dc50a43e180ba090434384af00ba0b3c1f0873f0d1614c49b185b9155e184239fc3110b651a2e29f85f505a60b241678a1705be1a1c513857b0cfa190487e868b0912203c97e89d48a97118c51044af862216dc02e84d905a60b3c0088a19115e22c42ab89fd095e28a439f854b0c66090239fc05d0e7b18b4120454b85a60b3c16a89e102420c3c15691510c7652dc510846d091a275404c84e3143e09bc3b0913f005a1b9456187a2895f0c441dc8307095e090226cc2cf05a622bc4588311060e1ab435386ab144a28a4513824107720f84257c62d0d3e194c32a852e87c30c442db43b98a9616da02ec2d3059e004450c82d513c20b2450b84af14360f841dc86a700b90f8628582d3059e0c3c23b847d08e2287c5138a2108d252ea1dcc3df07c2136409084ed09f213dc5118a29143a192c1dc44af859e0b4c1648a1705aa27840088a19055a0e1c25783e109b2048427684f909ee13cc5118a29143a288432586a705be0f6484f84710f561cf437e8813053203e4a5a820f00721b2c39244af870e0b3c16982c9142e0b544f083e109b2004450c8121055a0f9c85880f7095e275423f809509da13e427b84f3144628a450e8a210c961a9c16f833f213e1e8c364873d0eba1e6414d834f095615cc56444af85aa0b4c16789e10592285c0088a1907ce048426c84ed09f213cc0588a231452288450a864b0d4e0b7c2388b1b2969004616782d3095e0904008805d89f228a2008c4af048213b415682cf05a60b2450b82d513c200444da84af04820f8488380f90062286c02e802d09b2288c325873f09560d94310473f85a60b241678a1705be0c443cf873f0d8e204ca13868f220a289202ec24109ee017450e5107848242c6379879921d61bf450b89e107c2136409084f3144213b427c84f7144628a450e86a705be192c34683dd0952112c28444af859e0b4c00889b505aa27841648a17055a0c44183846d0922124ca5e8a2713aa09cc257805b161e44fc01680310dce286c35b9427144a16dc1ac83a2895f0a94222c0d328f50cb6508806d1439004616a82d3059e27841648a17055a0c1c00889d5065a11b424894bd144e09cc35582a501a651ec0328013142227f416e81e5226d0cb616782d30022275416a89e105920ab4120801313fa09bc2228091065a0262222ca1713c20f84152847509e628821f0c0d509da288a196c2d3059e0c44a5f801313fa1b54120801113aa0c3c88394c1088a0cb433c8a1b0c7e289c35584810802136416a82d3059e278409082c9142e0c4433e85b70c8212bc5128a2307c2035485854c38f3212a2a60c2cf04de090426c82d505a6278409083110b8a17742178a2707461aac2408a1b06c614fc31387ef0f560f5c1f08a1d144a0f1c2d9510784de090426c82d3059e0c4421f9109065a19e42e285dd143616dc5138a250d56150c24083e12966441aa5fc241059e0b4c45888af00222754016801300f627f4137910d05a60b3c15682d513c20b2450b830728f603e437b86e509e6288423a80c0a97b122c2498098a977177431d54b988ce1102a3dc0d5144613b408f4ac385a60b3c18883d507be0f9450d8a25235a45941d149d787be1d1c85e80f9005a00c404789b4813302644ea8095143d026604c809313ad27d60f3807693df2b0c4fa89ed098a27ba4fac4c7099a27d2561c4d109aa132c5614d4f88f251ea660c40309b6439265dc2150c3610642e580e1064a02646a74a77987232ac20e8421197629dc6604ae7803e2b9c1688052a96f1254143863aa96b17f434641b189c206c2a59c12309021eaaa58d411081a0fd425f84bb01d20e02a57c60922a13b06304848709e23b02a13c3e9284d52b67278f012207066c60050f587d6440a850c3e704d643d2760d0a10f7d31de63b8ec11d0952ae0e181bd192952a616182e9047d) (ReplayFast.packedGroup 6 0x1f64202433585a60b241678a1705be004416a89e1055a0cd41f0868c866b13541ea8121101a204c85e87ab075e11f44da83fb143100fe1ea83f707e60fac4da8a19143a07cc2a084e5007d0cb633e82d300220cb41fb850d05aa0cd425d84c1085e43fc1d0433585a60b3c19688af11620dd43f4432d85a60b3c07d8a270022143445782d513c222c41838a1b09aa19f42ec85e5065a103425d833514520de422ac481016627521bcc40d00221444286846b05a60b241678a1705be0b544f08a1b09aa1ab400883d5024217d422a8379143a139488c445585a60b3c45888af0fd10cd635093a30d3d0cb616982cf144e1ab4008850d07aa22bc1648a1711620ab41838a2105fe28a435088090d3e1d0c2c88593143a284427082dd03d244d405889d485ff11cc356801107aa0b5416982cf13c204841648a1705be17dc2718d51222e15042be8a1907da287207dc6ad0bba19f418780110a2252ec2fa85dd0c7e0f5416a82d3059e278409088af0592285c45886410cae197432d90d91452453c2a782df087a2864200840d144211c4271868d101e204c3c987ab08aa135419f8a1b00bb0fac50e4011859e0b4c45782d513c20b2450b88b1061e0c4400884fb09fe13442658a1f1446017451482df01f6289c24685dd048252ec31f84e90bea14fc50e82ff144a15f4860881114fa16940f8867d13fa19742a890d885ff0ee42d992290cf903ee16982c9059e285c02e8a2905be0b544f080110996288c2688a1f2822288426a8a1b0a0213ec45788b1055a0c4418385f709da0904245848f13aa0bfc51291ad01f614fc320922b232d0bfe1398a19144217dc50b82df0a82481488a87e503e607a487589b514224304032857b03b503ee33e87e9086a4e841cd405d85a60b3c16a89e10022132c51184d51436134450f88af11620c4418384eb1cb2195c245848d091e1a8450c8a2713aa017451291ad0b121a2a02ec30705a60b3c16a89e10996288c27586570d421a7c2fa857b09a2287c27f88af116215042d381e91422164c3f4867c8023017412082d3059e0cd45148011143203ec51283e500ba0b544f082c9055a0c1c17f8487092a28844ea89b70cae1a7c315867c85ff0b4c16784af143e11b419a8a29065a004450c80fb144a0f9402e84d905aa27840908307144e15042a587ab0a121b243f787d10dfa1e642a68a210ca61a8434f857b0bea169417f86248ca70b5416982cf13c20b2450b86410cae288c06a941e8a9b0b5416982cf13c20b2450b82ad060e12244ea809901560acc2a686571445152e16982cf0022286407d8a25144e1504257833514520cb402e82d513c20b2450b82ad060e152c510848913aa0264055854d0cae1e7a2a6c69f1af217d48cb87e71a8242f414a80f68a970b4c1678a19144e150416a89e102420ab4183844709b6138424b8a23143a195c3508595142207a489280b1142912be16982cf066a28a40088a1901f628941f2805d060e2abc246854d091e2884513865713aa1504350869f0af617d42d38a8503d21384508859514390cd616982cf01f6289402e80111432090419a848d144e1504561433580ba090416982cf0022286407d8a2507ca136416a89e1066a289c2a090b0866b11b40908487092a28844ea809909c61e8c37280bc865b0cd416982cf0022286407d8a2507ca017426c82d513c204841648a17055a0c1c2578a270a9628a416f824108da18cc2438495091a19f451080990c82138c3d5850910261bf434780f70afa15fc19684448a970c1c39e86a2895f0cd429f82d3059e004450c80fb144a0f9402e84d905aa278409088af0592285c156830708fa42c451484af0d421a8c51186530caa17d406a8241229e152c1d1802d01f21bdc85e90f70e8e465c26d89d5091228822a5ca171446035418386a10c821a8c23e8121055a0c4450d8b35143a152c4eb89db23b1152e51184db0a9542c602e824105a60b3c56182c9142e0b7c0088a1908fa03ec51283e500ba136416a89e102420ab41838d51144212244ea80992162139450e80b7142a17e488a919703e607a43f389b5142242f4034844501ed42c6139812103b9354627185f70f56204c3f7868d0c3e190458dc5c50cf92b0e16982cf0022286407d8a2507ca017455782411442123c27185f7150a275219ac53f05a60b3c0088a1901f628941f2805d09b20c1c56182411636275425783351452287c557848d1442289c27185f715090cd616782d30022017426c80fb1586090458d89d508da0cd42bd8a19144a0f9416a89e102420b2450b82ad060e12bc51482df1aa218cc243867d1442190427191489aa328a416f857b0a7e286451283e50242289c2ad82730a3642ec2cc81f3136a01a42228228963711b42bd82d3059e286451283e505aa278409082c9142e0c1c24a8489144e28842578a2905be138c2fb911695872b0c02e824095870b4c16482cf142e0b544f08a2301aa004450c80fb144a0f9402e84d902420ab4183846d0a9a287c3cf84950912156c51085310806136c33e86c90c82530a3cfca1f142e278451180d5143228941f289d5136e28842438229144d153616982cf0022286407d8a2507ca017416a89e105920ab41838aaf0f3d0cd62bd853f05a60b3c0088a1901f628941f2805d09b20b544f082c9142e0ab41838a1d0a9a)) (q (ReplayFast.packedGroup 6 0x286c19283fd144a1ab41f88307055a0b2450b82d513c20c0c268850d07aa048403885090f461bf43c680f70566108c06984451446100403084bd097e19741c0407185a60b3c008805d136a0fc450e83fb14320ff451282d513c200fc50f84d10a1a0f5409088af0592285c458830f055a0c1c27284e109ba28a45108a230cae3b0435886a10d3e289c50a857b0bea09a42a082db240a42ec3f381e9217a284407b80650889017601f8011059e0b4c45782d513c20b2450b88b1061e0ab418382df00ba13f40388a1907e60fb41fc8a1b143a289401883af09ca138426e81f30df228a45108a230d6e195c76085f30d62289c02d8a1504d2111416d87bc80e30c1c15682d5059e0b4c1648a17002200fc16f805d13c2287c2688071088a03dc37b86f921ee1dd40558a2501f628741f58a1b0062140a07dc0110a1a0b3c16988af11620c3c18384e509c213745148a211446195c76080b70d3e289c50a85f504d24812055c2ad05aa0b4c16789e1007e287c26882c900220b7c1838a1700e2111407b86f70f1a017418183ef07ea287450d84e509ba0c945148a23084e195c58d4071860e0ab418782d5059e0b4c1648a17002200fc16f805d09fa14341ea89e1024222bc458805b00e2287427284e109ba28a45108a230cae3b0435886a1144e28542bd826905b602ac51283f50b1a286c56d8a11006213040f380d30f7902ae0f98541217501c61f583ef1436289401886ff075d01764f08303143e134428683d5024222c407d80ab00e2289435687c30d921424018877b0dfa286c07b82b307e6034c2228a231432016c059911314420d9402e833f076901c603889e1143e13441ea83f907ea286450d8059064a00c43e18337160903ee18189e1143e13441ea8121065a289435687a50a121adc37e942701f603da196c071143e27841fc83f514320cdc50d8059064a00c45d642df80e20c1c1568a1713c20c0c50f84d107aa048404c832d144a0fe41f783f514320cdc50e8a1b00b20c9417f8031160a0b7c284432d81320c1c1568a170606287c26883d502421ab4196803114360fcc1f58a19143a0bfc36487a50f1e15940598a21067e0d3c20e845685ff138417f432d83e61ab450f84d10a1a0f5409088b105be01e428486d1217a03e406980d5088a288c0598a21222613841de8a1c8607287c23d846f065900fe00882d505a60b3c4f081210592285c156803f144a0fe41fe83f5143226d450d83030a0a11f4238847f144e28844ea85dd0ff61e742b185ff142a27f404882db03de09943a4430385aa0b4c16789e1002200fc51283f5143613541f78a1d07fa26d41fc8a190a1a0f5409082ad060e0cd404883af0df21bf435b83030a12427c27284dd144228a45118657141a52c2181c2d505a60b3c4f08011007e28941fa8a1b07fa26d401883d5060601e219ac2d505a60b3c4f08011007e28941fa8a1b09aa0ff44da803107de28741fc8a190a220f541648a17055a0c1c16f8779066a1d8c191834f071e0cfc5118a21081a210219ac307055a0b3c16982c9142e0b544f0801107aa00fc51283fd136a0fd450d803109aa14441fc8a1905be0fbc50e812124d610fc2ee8a270d56142484f84dd1442103451142df8dfa1b1c07c807301f7016c222403f80220f5416a82d3059e278409082c9142e1ab401f8a23099603ec1f983eb1432287426e82df1442427c238833f0dfa1e8c159875d01220d3c1a883230a8249ac2ee8a2685bf0b4c167803f1446004407d83eb143a13741f98a1907ee26d41648a1705aa278406a84cb0d5a144428683d502420c1c16f82b301220d54513847d0a821eac36487d10f322d242bd857d14521a84320867b066a12a21aac2d305920b3c50b82d513c200fc51182df056602440088511061e1774a5c94ba85bf0b4c167803f1446004407d83eb143a13741f98a1905aa278426586ad0a220f5409088af0592285c458830f060e1bcc85e90eb0e8e11f451394bb1d8217d48b98a2881f70b4c16482cf142e0b544f0803f14460354265801107aa0ab450d80fb09ba28741f889b5006207cc36240fb85a60b3c50d82c9142e0b544f0803f1446035426586ad00220f5409082ad05be289c07d89b500620dd407c90fb144103ee18382cf05a60b2450b82d513c200441ea850d0a221ab401f8a2306aa03ec51480d50996048445788b107f60fc450c8a1d08fa15041b387ab0d922cd43e887990c8247b425386a1142210042c987e908810dd63568121006203e485e84550e8d0d56265812101220acc85e874708e6120419642df85a60b3c07d8a290592285c16a89e1007e288c26586ad002214441ea8121115e22c418783070bba52ec760863f0c0e288416f8091056642f43a3847114320d5420b843c85bf144420b844081f70b4c16482cf142e0b544f0803f1446035426580110a220c3c16f864b09be03ec51385dd297617d4346880d217a1e6c15984a901220cd6200844081f7137c16982c9059e285c32582df05aa278426586ad00220f5409080fb10261eaca598473065b275417fc0b3144103ee3b0868c807f1ab420c80110a220b5416982cf13c20b2450b8671093203ec513832d0c8219ec32b8a2905be00fc50d84d505fe2884206843d0882024419a84e5143a0fc41f689b500b2286419c80310a8214cc6108c150baa) (q (ReplayFast.packedGroup 6 0x442a843d4890252049c843509f87fa5224094812720b615544fe50878aae27f282dc3fd20930fe400d5015867e17b2801c58100be332a7b8c1f903a90346068940c9d93171c8644ec58252049c9c74ec18a4215841fc85129d3706ec0e08ec898df3a6c0948ec118dd3a6e09481bb03823a6a640d3e927be3202760c1bd19451d3e2958521024e0b3411c874f047517de47485f711c9399e49c85f71269394e6d884511b6935e649c88e9030a2332685c935030a239250fca1f043a087c6ae4a1f9ca6342a4ecc12713b2287c093821d13b135d648385f7120535be34286669aa317dc2fd891e933b26742fe891a9a8f032c1204d3f80163f5a18dc31b230134e6052813698434b6c2cc42e782520b9a60ac12907760ef40ec4a6189a2133443e43b987720eba027c04f03550ee61f783b90c521a12072c0e516d9265e238833f07b24dd43644973824e35f468794531cdd160e4b98a610b0616044cb4bf1824e4a225e4c3bf04812eb69e880e528912e9626984d511152d2e0fb801a963729f42d14b118d5a1aac4c94b05a802090257cc2f705d2199a56cc4ed05d603ac08f42ed89e20bb2562c66d09d6199a173c2e704bd011e1748046958709bc8fd87cc9567138489c87469563221ca41887b10e621fc2c085451f951d1e09284710e8d2a462488362951f13a4874454d8bfa1532519d197090228cc89f4a858af212cc1be4a759242088410f8ba494e3170420b46f18d7e0a5c3784a51871a4c0c54841618a8a058250bc50d0aee285a0a8c1f705de05440eb4a4381fa43fa203c407191128e60628018946b14dc9c54a2ba49248a2365c6cb208e00ec19580ef2091287e73382211c7127de3c786e08d2317f434842bb8576290c15b8a7485770afc15d8a1e93e3142c901474787ce1d1a152c2b904d60a924f6c9f713da133c26889f093db27dc4f684d7158927de26684d309aa27da514c29d0ccd289e18f8067079528960328aa0944750cc6d04a21a4da08fa50dc495003928562ee843c8773286c84383b9063a0d8c50a4a1d80064f9a50dca1d1436421c5108ab102a9288624393fc943b286c24a8487280a18e250dc62b2381286612d90c68bbf0b3c2ef4a1787822aca50ac5b7040e006a3dfc60b01710256049809511ed0ee61dc8a150f7e158a50ac3b9024e04a4a448a1193fa16dc1038016941b019400b49fd840a060a3dfc7bf0c5616dc0fd82410a4e293c2d747bfa91204a43df863d27fa18e22edc527156616ba2ebc495050e18f22dad0151aea107c8014517a5c63dc478d43b987720c4434285d70a2e176c91485ae8773175c28b83b9245216d24f0cd3f1a8e106c69c49d99a1a35bc10f8d3e8d230b8c348454d85c643042a6845892432f244908bf08baf16dc18886828a2f27644f086390bae14bc2db85af0622145a4f0c3150b6d276e35384e30bfa445a4ecc5db07720c5431c45df8502177c11d47578eae0dd24ebc381096252823a8c7510ed22d424d4c2410a16143418d85c3135127561c98240936f0d2c51c49b586962c424d4c465082d22c622281050a5626ca217c42f2829204e07e80a6901b009c50447fba44a44ea3ecd1bb01ed1f0e10e905a8f7b0ef41c047ab8a661a2a3cfc5c302091e7623093fe8f3744043c9c51d08251e362b7923e8ef3123c12047758ade0ea491f4763818a02b411a822f13511d8653881ac8e93106c9db47438a3a055c0a08155294a04fa39ec4e709811cee2b889d88e67073c50582f302b11c8e14991908e3f007c8bf47158b860c8486246ff8946129478546fd8a364a92379c51121d90d3e0b9834e8dcb15ac52846d389da478a368c2af04161c5439d829881ef0b0c76240bf81260ae405f8a8301ed1b1e32b90fc8d8b13a41f582408d1f124431d468b89de4faa32ec0231411196e29d911c8cab12349d7465380163c02325c21d23a9181e0048c8c8bff15e4399434f82aa0c741ae867900360fdc9f0806300820d3a0e3c1c702a51796183831103a917862dd8637087245f22ecc5c10826117c12045d5885a28d22c9c21f03362d2a2c8c61d23ed15960cd89d28aa309d412f83070475153e349857517062acc2d691ac8a9b1e4c407454ba912095c30a450985ea2b62281c0c50a01136606280ad01522d6c26c4501803a005c1fd836289ff031420980ad01521194166823b04fa2d5a27ed29301591366166823a8997009492144af86220c5411d40db818a036c05444a99c96087c7e144458a3a12d42228416894f147423385e10e9911f62338fb888af10cc8f04455a3d202a2222c51d0a3612d4014842794561052211c48901511016259841487c3081413b823e875f1a4c2ba859883630f640d841dd8246134404a81dc80bb172c02e41c5a1821c8c0e2437987b642b21bac4d7058203e21aac3070622076a1a9d10f03ea0c1c0ed434f83f2023a19ac00b1bc10cb6242824086070c8418e9245015d0c065a4871f284d0bfe36986b70dca1e9418080c085bf0a1411f40fb8b7a10cc20940ab8242135c90786ba813308142ac8a8e80e30d6457c405d84da189a01fc5dd0c7d004616982cf05aa2784090801107aa00fc50f84d1060601744da83fd07f60fc41fb8a251432287450d86ad064a01c404c82ff001e1e944fe85650a8a0d4a038c2d3059e004402e89b507f6286401f8a1f07ee) (ReplayFast.packedGroup 6 0x20cc40f882d1052058619f94ac810b1714039948904c20c3c18a850d272215ec1ea81270352021441988391076207c23981ed02c2150c40e826384ee13320b0c5530c4d021604282630b8a01cc286939127e215ec093830f062a06a40b0812529122c4413082fb053611cc1588515123224cc46389010bf60abc16d81eb224114560b0826129120a6c23985150bf6188c58d87ec8a2b224c266c28301710a6e588891b132624d414d89028563049c15889191266231c480820b0bf604b471f42b188e6150c313851516910586092948916220f544c2892d118207cc158816111f60a6c48a82fb84ee09e4a4c429b83e6049458d91f482c352244c3826104ea09f448a88a105b6150c85d408580e65224295852127e217aa039c50d272215ec17c81290c82097c0b085a9056e0bec2e2829b157e02e402d83bf010a08fc33d86fb0a7e0f541f980c5099a041c16682c7005a141c1808073130a25ac4a286cf0ef606c2283c833104a20b4413882910460cfc1058f4c899b43642668839103620f441688290d5a048426b8b6509c211c490744cd8602221c4ca896b128a135c5b286a915650a6e286939102c20be42d481290a42149c14d83eb07e6166c2af81f7021e075214dc50d2722058417c85a9056e0004093829b099a08fc1689446899b07d40fe949307da525a14dc0d30a1a4e440b082fb05f216a415b864122360a6c06f80dd093a14349c885a905f6171417c82b70252097c1ea812703c20c4404280b9013e043404880a10a0e049412884cd295a00cc0048b9c8df70d7c1ff4507904a208c4138227855e089a266c2fd118109464868957124a094447842fd918e230c45c88bd0d5a131c97a429b8a1a4e440b082fb0b8a0be4398829a85f7144431d90c68537000402b85a92396034c15b853f0af60f54093864121b2114c14d82fb10fa206c266887085f71d5c5b2942b100a444441c429b81a616a429f857b0a2219040f082fb05fa08fc18c90c705ae141c31d85e313da19d43fe8805100e1ce453e86fb05361f4c1ba942b032e207a3e9c8871692206a15bc52707e20adc032859a8e630004131865701d9114e093883d12b6133446542998066114a113c2db044e082c39887390531141e49b892510f21b5c45a45058a0a141c12647cb920a23c445786d710e91696487896b124e23cc128c6ad049b0b6c36841618252049c0b081f187fa0fe44fe801a82c304a417c825f049a02e455f91cb01a6144431e850d27220f543208b1103e20adc0b08919132620e413485fb08e604941288ab503aa47f44b581f7118e138445385a5128a0fcc4ab8b351686263406f88868b4b11cc19f85470bd90946288863d132604a4293859b11c60fb44a28251114e051c2a38eca84a30fac4ab83ed0a420ce44c985110a1a14ac0948127030651a406281fd1462210494788c7120225ec01985cb1241058615b85110c7a04a412f857b0a4e049c128891b10761f2c2cd88e507d60fb42d2894702c222a40fe818282c307cc0a3826502c11f2e09481d523fa07dc2d283f300351696464883b024e256488d84cd806652b4229cc2908a2305a15bc1290a4e0fc47b8859a84a3144431e812904be14ac2908527024e09442a18541056e17ec229945d030603140fb8a310b3623bc90a928f12e5114e094852707da0fcc2cd81d523fa07dc446911b103a22640198c28856f224c00a890a84a3144431e8b110252097c2bd83d50a42149c0938251104a04945a487cb14fa43dc15b859b07d60fb419c890d1216114c136827111d6224c0c180c51461114e23986270c4a171421e8913099a0c943d284531f150ade2398129024e07542f291fd03ee22cc4498271145e189c2e2823b11d604b473184511c990946239812904d217ec66e8ecb1e4618940dd87ed14fa2d242d2882103c207520f8cb11017215ec0948127122a261c4c2826903e222840c181fd018a005400781e103ee230451889431066238447d8541024a2d2417082b7217107c613489850af60f54293854303e21694128859b11c20fb40a38161128509463e491390fa62afc17c812903aa47f40fc88c11066094449682db23250946320865901ba262435d8884849b144431e812905f2097c28693910af6049c02d83bf010a060c11f82ad21d206cc5a08065021e09344c388a1130a3f3c419424d962222ac48e891b132620ec5be8301024a07c413280010a4e15144a383f307022c6c18282db049a094409493e915de3a4a5bec96d0252000429383010a8a251c1f9838112b22df49f48e9f1d7636a42b983670522064486880d896fb04940f88265024e057471f94270496437248ec3d516fa24747e7896a96fb09c40948825107217ec2a181f116fa3b2c8a28f72923b0f5448e83f3215a3f3c4a250ad83de0cfc0b1491d8002149c1c0891d1f9e255a48ec12509c211cc28683d50c820edc8768657097a100487285fb123242b448e50e588e6439422c84d30f1e26543f28a2ea1db26347e7c543060122ae58883d50c82224c454889b114e207423985fb09c204947e783f3113242b445583b70cae228a1dbc3b7098e45527e7c89728ba0cfc7e750e9877e0004293806f07fa166a042c3bf0002072c042806ea1b326144198989169222143e4913916c9431e2d48521218b0d7c2ad50b183ee075a856c4d30d5a)))) (q (q (ReplayFast.packedGroup 6 0x52b401982bf181a0ea42f940f38a4e00041c08627006a015c094812701e652b41f1c00b17a503ce29380010702189c02b8641103e22ec0798663181a0d9c4614035a85600d440f42b18c8201cc229852b0c2a01e4055800100ae056ca4485110a420ffc2af83e30a9618fc16084d70b8a19d440188050eba29f41ba8083157e034c8e5914d056221044a7844d12ae133445c444d8dae521422644cd806a1f3449d43758eae034c0418abe8157056c1f983f7003501e600080790cc614ac03986152912114c34985f505f2190405583eb07e60fdc266806f157e034c18c837500a211e60fe801a86eb049c0d5854b03da04841f186a909ae0dd446088bb116e1126270899687c7049c0d5847912e10dd6017932706e902ae295841707aa0004093944900ae154c1f1882b12ae254c4ad887d12aa4104356942b09b652b460b844901550f8e00080570aa6149c837852b082e141c33981df00b601b433b8871111607ac01982bf07c519dea158677118e232c0f982c107c519de09481eb057a30945ef8bd307c606f447346738002015c2a9852720de0ffc00a889b10de228c1b3942b1819005600a80b88aa70fec1f88163001e02e2283c83d103620d440f8035181a1b5c154c4a1182d01e629580730c2a114c34982f90252000429386410cda01e41fd83ed07e6275c029862701e62074858855281e7049c0d582a910e221fca56803301e50aa609381ab28560aa4465850712e10aa609381ab02520aa402d81d9157e034c36b88bb00be22b2313c1270002014c0d5882b129621f4820942b0a0f52b4079cc0d074e309203cc52b0a4e19b422980730d260004093864100f20fac1f88053035603cc02d806d0a0e189c415892510fa235c820942b030a2f7a313c1270002014c0d585530c4e21c44f1888b006617ca313c127035650ac15488cb126e50dca1742a9824e06aca158ba5058217cc45a9437055117ce0f583e28aa7049c0d58821104e206c40f818525a9141e03c80730d2614ac293866d021e03ca154c8c710e250ac38140f3957e12e40ef407980e6114c2fa807907ee02e400788a71142226444d889710de1ab42708ba50242265a03cc2f900e61a4c266800100de2afc069800105f201cc3498453099a01bc55f91cb017214ac30a94890a220f5409481270c82006c0628507047e060c156853f0c5204dc22082d70aa606ac01680f30dee1be43ae86b700f220cc416882908e20aa203cc07903e6079c47140f381e60dd4a224553903621fc443887300be1604180450780365224288800103c205fc0fe8a310c7e014428385c5024a169423c86a90a961d5c26b8b65005e44e446088b709c21d1a2a5c12710e2520ca5644cd8252075c0ec944303ee1c7c0b14479824e262446581611291114e039852b08a6427c30a44538162021217dc52b0a950ac629585210a4e22dc49e887b0dae25220d3c20520b5058e09388a1111a226c0b08896810b0ff41fc801880eb04a40fd81d680e70be4286939100e60a6c03a83f905f6416a03ac2f90a1a4e4414d8073062a04a4293807500b6189a03ac073291201d41878315024e02140d488c8810b01cca44807513260ac417c850d27220a6c2bd808512b2058c1f98b49128e0bec579945c810b00cc908407585620494039948916220be4286939105360c3c18a83d50002049c03a87d114fa1bd42a983870ce6016c1df8677010a11cc8e591810cae06a402a810b174a1aca042c073056201d43e886f50aa619cc02d86770a1a4e441df838714fa522458882f90536021418783150a220f540008479034e00b402a85f3032613320d3c387024a049c0d3868508a6134c359c7a509c222ec4b580330be519de1878315024e26142f9802d0066069c4604479824e11cc2408479130a218c4bb85f3088200b401880330142069c438467385f214349c8829b00e60c5409485270c4f07542cd83ed0b470bec00d40c7818e02e413a80ac8aa701d4158807305f214349c8829b061e0c5409381630aa606a445c45538fa21bd43e3877b0af60f5429383eb07e6166c815805b0b460bec2a988a08b4707bc03b41638f9244e43e886f505620be4286939105360214039830f07aa149c32081eb02c60fac2cd936f2055154e44d81b1112d145606e866c82c7064c00080550d0a256c15f86bb0cee21f426490a312a901d6158850d272215ec03a85a3130901d615882f90a1a4e4414d8073061e0c542bd812700ea058c0d488c711722d241f98541116d058e2bd83d503d61acc1ea852712ae0fac1f9859b12d62514815833f00b6058c45382fb8506006203ac2b100e60be428693910536021418783150af60f5409480010c820e1c28a819303d600cc17d8055100a1adc03a85a317be2f4c02d81bb03aa238a28ac5a3099b0c3c18a81270352231a17dc3870002049c0c9803300aa1a142d18bdf178e26540cc84d30ced0ac603982f90a1a4e4414d8085061e0c540938641056206a440f42b1a91220ec41c830f0af60f54158868510790ac609382bf0d661f2489c86730d7617242e3881b104634e4417429b87fa0ada042c073061e000404283ef07ea0fe45a0820100aa01bc55f91cb03da0a64460895312ca2384019805f17390a6614c88b7117622b4a42805f19790a6629085270a56049ca568299127a0cfc4a541ed824e) (ReplayFast.packedGroup 6 0xc1c99642b187e60fac00a850d0a5a14ac00085270bba0de4037811f10a60c1c1758109056219ba1bcc0150bba114c33994890a22143429585210252149c17a81d7009e0c442af810923a218fc07d9314805f0afc1f980150ce600bc027801a805f005433982bf07d60fcc33b8127035607b4286800100de0de4017854b0bba042c183811e86f3160c46688c1118e22ec45b88ad09c607cca42805f06f119de00d804f07ff160c61242bf802a114c33994890a2214ac09383ff0c3218f431d867703561acc01a8c25024e06ac01a82bf295a14ac30c85a5025230a45e98bdf17da093ca4a45a58252000429381d90be6016c1c08c0d074e20b4580896a857f14ac30c88cd1182231c45985fd185a16942be85f3117500d615f803511711ace29585270bba042c33d82c70ccd19de28685210002049c02a805305a217740d4830b03fa07d408f855f07da01ba2eec52b0a4e037c06e866e87ff114c17880150ce61434296852b02520004293867707020ffc037810f03ae0c4486986670cde1a142ee911287ff19dc1ff80150ce604a40ec858306be403a33bc0b1255d17ce09485f28ce704a429385990b2e0efc17a83ed07e22d2c0ea4453802a14ac30884530aa605840948d3f1da117ce03681d88b4b2334463857f1159154e09482f123bd05860b0899d130d145610e93ee8a0f04a417a916288a714ac00a8611293201cc05c41619aa2262c2fc891480e70bc49c9404f82520bd4858401580e61a4c22980150c16013c55f80b105f60584a4c43a184e628ca0b0c5210252049c0a8816107f6080c3a9416180024abc037404f821e013a045c12710c621540b08844809f013c039801505f202c417d9051009e02ac16a82f900e60bec11f91cb002a182c288852b0a42049c1d0808b223603f41cc868504724a3a1d0c04f01560b5403980150162037c069860b08a61a4c2fa8641021a0244293800120de077c58886850b8a11e41f99227074111e601e847910c621ac42d88650a0e215a23cd37d130e25b423c8958899b0bf45a684cd12b21e2c42b44cd899a218c435885b10ca141e2398b34899b1e2c4c3896d08f3264423a8b34889b24d43c5885085fb0004423404f80e6005430584530a424314027424d800e2f4a0f5c0010899013e0f5804f002a093417e444d8cae196407642fd8a420d5c19c42a990e222bc049884483d70aa40278073002a182c349851102520004093864103d60fb41f98257016252640a8818300de0c440fe8abf01a6472c17e843d09fa12bc342837592e61f2a17ec52b0a420bf4053928e85fb149c00083810252049c10a8a31015210643138035183e2f4c5e38bf9246e300201ac2bf006a21c216dccc919620e345ce41eb809e07ac00a42a9809e00540008053049b0fcc0f5c0b1003101e60588ec4809f114c2908073002a182c1fd855b0162526413b8ec4802b000403c86570cb200540768abf01060be400080790cae196400a80ed157e14ac20b812700e618542ef948908a61a4c320804f03d6510c169806f047e0fb423c41eb8a4e0004837820b01e60fac43f882d12d6249c487896911e604840f586ad01aa0932105c8c7116621c445a881f115e230c35681f305b6048406a86d081e7000402880ed024e50bc15f8c0d05520286a1b892e809f0be400080790cae196400a80ed157e149c837852b024e01cc30a85df2912114c349851107aa04a41d2806f03ae510c0fb83110e3e0284057801b06be0fcc1ab863f0b8a013ca5680f304160afe17e802f057d0bf640d803310f9082e5ed83a717c103ce093942f025201fc0798c0d074e002c5ea40f381e228f443e407f9a1e066c5da404f918221c4a26812105f90056293800100f2195c837852b024e01cc30a85df0cb25224229869305f204a432082d5047e078403f81d9157e077c069949d020e1ab400a81ff0142112455c804f01e6082c0928251166a0d9c80188e108de2372105c8250416209a079c8fb104623c447b846f024a2cd2027c127009d0056320845300f21964093852b00e618542ef948905f20b5411f81e10a4e000432b906f0d2601fc0ef8abf01a6105c09481d90172527407982030892028400a80c506ea23ec9f788f708063efa224c82d024a16921bac521220204a40ec8ab90892082c48a8825121623441ba8912889314848808827125a234c491892906eb017c19f8a76820f077c4b58919126624041058ab881e7522417c82d5047e0234104407f80f2043c03f40a18bba1a1203fc0b9018a4fca03cc52b00e61854a44869305f2149c03c80ab157e02e4079807f16da19b203fc50d0a5a000429380a107ee0fc403f83810562041a050c50d0a5a04a4000837500aa042c08383110142075c88983bd00dd0dd6286852d025200041f5806f03ae0c440858109072a0ac6050911281e702ac55f80730d260be4286852b0002149ca2182d1047e07fc9e8810900de0ef4336874528d650a2055c52b0a4e037c28a40798a5601cc30a948908a61a4c2fa82f90a22148400081270c8201e40ad80ab01e6510c0d5802d00a60fec1f8855f156218fc09085c506ea26244ca895b12e225243568ba5089103ce03c80f307da0fc415842bf806a20aa158c15b003503ce32080730d26114c03c80ab0002015c293812707020ac41fd862701e6206c438887f1116)) (q (ReplayFast.packedGroup 6 0x81c4c8839b1076100c266805f16251bee2e285f5002a0afc120846d0a56148430f83a10fca218c42d878f09c2116422e833f10aa122c2f4885f0d8e100c43246f7824e12bc2d946d791ca0e8442446d1838607049f444798d7604a433b802f05f202e412f860b002a0afc1208521024e11e409b86d109f911e633b80b9025200bc17c825f0c162c4435d85f52592034c00a82bf0a56148409386410b8a1b5c2f481eb0d8e196416a823901221fcc1cf84788daf04a417c825f0c16090429086d189161b4235dc1290cee00bc17c80b904be182c9648015057e0904295852100021aec2f78435087217ac33d848b073607ac866823f25321b4235dc1290cee00bc17c80b904be1a4c0ec860b0bea4b248e58015057e090423681270d76122c05686d70dee1be44b088dd12f62ae42c0852d043e088468846f98252076437c896d10b623642e580970a5a34cc0e08c428df3049c55c89d9143e1be4296841f043e344237cc12707620e9c9298c668def2c4447d8903109a23dc479890104e6048c27083db03ba21d406f88fd0deb131466046d78132005c1b0820728351aee33b80b9025200bc17c825f0c16148435d86d18ab63b1235dc677017204a401782f904be005434993a9003919de00a82bf048200bc33b90fd092a18b42488ec4812b0ac404a884c8cef005415f8241005e19ce9ff85e182524fea15fc52b0a4e13b427c82bf0cca0bac16481130541033609485270b2e07642c1935f1a4100be2f0802f002a033431fc11304811786017830f002a474415f80cd04810ae647b885f11020ac415c894f161d16d609493e91a3a24a445e818511b90af653a8baa8453240c42688af11ee21d415e82288a5b049c6bf8f7d043a39d2289c1290a2e347414c88431152223c04b85cb037a35fa14cc1291a3a049c684815d06c235da0f8c48b0252049c44888cf11ee342428b8d1d02ba06f41b085b481cb06ec66a8cae818f144c0948127018e22744bf88dd12f6150c6bb8e151c5206ec63440c78252049c68485171a3a35dc929815d0376223a03cc3c5259100be0728079005e031a0b1c91b122e24343558b35121d01e618780150a4201e42ee86bb0d0a47442f082bf0481031e00a94890a420c540b185b70ac20394187852b09f2090424580c701561a14a0185ee818f0c3c063810882c70394187801502c61a1403c80ab09f2042412080b905f6031c24594730039058e01794032912144c072852b0a4217ac2f7801d002a122c1b18241087613e435d40e5861e522400a852b0a4200bc05c827503e213dc120816303e202e413a802f062a005432080e50532162c8bb429989ee090400e848b061e1a1423680a7024e0c540d4948904c225cc457890310ea224448288f712020af42a1852c81cb00540f884f7048202e413a802f291214ac29080e483e302e413a802f061e522400a852b0a4207c48e882990bde0afc2a5c08b04810afe295852709da13e43374299861e07c48e880b9005e0c54a4480150a561484293868500f22b1455f824105f61d7c14c82be8a5b13447644453a9120984440898312fe135c2e490c8857f149c506859a85635194a40885e83e302e412b80152912044c120802f062a0c2429081290a4e043c0ea81f10d46166c14cc5b706c215820f8c015291202e4089824104ea00bc187852b0a42058e03c868501cb17bc045c48b003900be13b80b8802b00bc1fe83f9003200bc0d383f50a420fe419c83fd07de0054288850d0a5604a4000808b02c6039496d868500aa0c1c16a81ed006a07c42d481d700de02c408f8619239618ec21e829902c2250c4a98977064a2fea0f8c129024e07c2072c163011600bc1fc83fd07ea0fbc00a852b0002149c09386670cca00fc1758bf101ca2eb4a488053006a02c42b18c010c3205849f78bf31796087c6184163811600bc1f783fd002a04a40938163007e52440f84163811600bc0d383fd07ea005400092db0cf6058c02a86b282c70fd41fe8201006a000402a852707de14ac094823f05e20bd430c859f00de16c482d855702c22f5c0038ba0811700bc1fc83fd07ea0fbc00a852b025200040938315061e522413c8283035218440b08ec100aa058c03c86850d6600d45e58bd702ba308a03cc30f061214ac29386670cca03ac150403f8a56149c33382eb056100be00a85110a1a148409384530ce600bc1fd83f707e2141c19c8583007e177c03c855f001e020c0448853239617740538a1527a6152c04580951af5022e045885a80f30054229802f07f65224288852b0c7a01e430c403f802a00bc29585270cce19940418ad8805f0054229867329121444295802f0a7e18f430c82f1016200fc15883ed1d8900fe15f80150a22114ca44802f0a7e18fc295863d0c320bc40588673025200fc33d823f0a5a043c99281d903be19da296c0150a1a14b429580010a4e047c8e8866f0f7a444a35dc5dd27e519de28680010b0601bc08f94990bba07f4028803518490afe00a851108a65224017853f0a5618f430c80b107e63b12158c52b0252000429386670cca03ac56c91d100de0c440eb402f857e0fcc1f58387002a114c33994890a4200040178395056201440c983790d76510c2af858300de19da35dc52b0a4e29340fe866705a608fa33bc12919b63fb47908fcb07523a6c3b74379824e) (q (ReplayFast.packedGroup 6 0x121412083f306260004093839100aa0de494a86d7023d0e4612680150166149c000831309e6121412083f307020fe42958521024e09bc2cb82f904da04dc1c885e912be470c8db4391824e0054279848504820fcc126852700020c4c1c080b307f209bc2cb82f904da04dc5c1852b0bce195c20a948684db0054295852708aa09b44af91b7232a19b2137c0150166149c000831309e6121412083f3070214ac093826f00de04640f88859095e1154136895f236909be00a80b3062613cc093811f157e0c1c184803f0476042c11c85e70151093600a80b300020c4c279848504820fcc1fc8129024e0444087826f01222d5c1af827d0556060c02a84af03ee171422b94870bea093419d937d108a215c01988168677149c2cd833b11c90936094824d173909be087811101a60054059852700020c4c279848504820fcc1c083f907aa14ac2908129024e190409b8a310b8a075494a859b00aa3e5c01a83ad12ba17a42d7826f0d4609cc24085f508ce188c95186270fce0c8c5d28390875b149c2cd81eb07fd0cee09381ab12da23244c98959107600cc2c08c24857f03f452242b1824e178c2ef80ab01510256158809510e90a6630486a284df21b43ab883e83e304a403ec2f503ad00be05b80158252005401782bf048201f424a849101720bc41ac825e80fb00bc03e8a0f0bc2005415f809fa7fe090203ec015057e0904236802f0a56049c32086730bea01f42008a552302104c4d2946f085651d4214848d026e184436383c90cc6026404f89871206516c090ca1f02423d4204fc127026e027c4c488fb125a1ad415a85c90fce44e433a84d30736254a04fc273024e04dc04f81f127de03044fb845a83e3049c2e4894912e20cfc50f8121867638d204fcb0d0fca1f9c3c7913908b611649f784fb09c2526c33a89708133049c09b886310d6213442a886d10b6172419f8a1f1ea101f601782bf002a090433985f5013e11b4295867705f22afc1dc861501620264048812103e2122c21c826f053201f44a3426f813e19dc17c852b005e0afc00a82410ce60ee430a80b1013209b409081f10872122c0488abf0bea11b4293866d097a0d941378299899a0e82137c09100b6261c4a3826f227e1b84373877b0d6e0a642f9806711ca20ec1f389f48533251c4b6945b07b213841da426f8a4204a4093826b04de240c45484af0e7109b615082c70586029a03ec12700fa4fb4053407d81220b54052823f0216240c0f0807d005a428441d41f1812214ac01782bf002a090433983b90c2a02c42fa846d0a42049c27e85c50bd2195c3dc899112fe13144c384db080607c2090c0910a5600bc15f8015048219cc1dc8615016217d42368521024e218c090848b09fa217c2e285e90cae219426d8403098a07c622c842521de1e42090c2f90162148400e8ec502fe156c39f823e813319dc04f852b005e0afc00a82410ce60ee430a80b1157e17d4236812103e2218c435826d0132215400c8ec500ce14fc42d83d920290266435821500b614ac290848b10be17bc6a785cb0fda14b435b829902a2026442488690b02216c0339427102d0a66245885f042a148429585ef10860d6c14c41f1842a027c295802f057e00541208673077218540588abf00b617d4236852104d607c424b85ef075a0d841ad8017018202042838a0315ba144c3f7897b12fe28bc44e43ad813209ac2368129024e004c1b080c103061b8c3738a03062207f485e86b70fde042415883ad1a9e25eca13882e875b25fc444883b119213441d641f18a56090433983b90c2a02c4290848b003a3b140bf8730824319dc295802f057e005412086730772185405885f508da07c4316848b0242240c42682730182280c3f78625099b14fc7624121802a0afc120848b0a5600bc33983b90c2a02c42fa846d0a42049c11c87d9026e28c442c82ad059a17143a28561099a0484361894711522b0c4c946c3a60e2c32090c86b1092215441f884310d2214409083e505ba1b0a3a2c5210252049c39cc1830e6316cc2ad461fa60e187a316c6fb11ed07c633b809f0a5600bc15f8015048219cc1dc861501621484094812708321bec2f7849703e20544467836103060c440fe835b23a222bc28b818511d907c601782bf002a0904339867707721bec29586150162125c29085ef06b6005c28381f0877312543df43598c5a3b1204fc015057e09040658001013e0afc087801506b20f2c25c80ed053a0f440888241005e04a405c825f141e27241dc8491255a006237dc52b0a42049c09b82390cf617a204fc015057e0904017852b0a4202ac37b86fb092a123c04f871f8bde1a12381c1250e051bee06e80df06b2043c37d47038246205a37dc2bf005e00541e892e90bc202e21acc10f06b11bde16a80aa8daf00040ff81f500dd1aee33d8a2888f3000429381cb23490d6600a82bf0482032c33b82f9002a00bc09480b904be1a4c35d8479099a14fc1ac8091146216ca2d7c99b0eae2222266c0150b5d0d6600a802f057e19dc09482f90172097c2fa86930c161aec23c86f703b2090436b86fb130e0d6424b945b0872356c1e68c3886b319dc05c8129005e0be412f860b0c82005415f92c90bea1a4c35d84790dee1bec4b6898703b21b5c2e291cb01a609042958521091617a44bf8a370b6646a4363865906b2) (ReplayFast.packedGroup 6 0x204079810712ba0be40f8801509e602cc29585270cda144423186a30b36081c5ab82b30631041e0b1803f05f2005405980f309e6041c1fe820716ae09b4159c1810b6d09364f0841f08423cf2113c41d0ee5041e079816303d61bdc040803f05f207c400a86590a4e00041c284f30b364e4414c85f508c609041fd82b3021a1a1404685c50122020400a80b301e6034c017864104da08bc083822726fa09342a08854844f246c49a822712050ace00a84f302c60be401f808103e2149c2cd939108c60ac6044824082c7149c000838501e600fc00a84f30a5619bc0b18241011200fc04082eb03e20ff42c185270b3e0054059828b0bba13cc094812706764cdc612808d06322d5c0ad827d014e033415494ad00164fa435c8e1882c700fc04085270a5619bc17581f1002a02cc279851102c609be047820316ad07c60948f7082c703cc2ee80150a4e14ac33782eb0166120c054848509e6148428893eb08c6121c2368001070a034c01781290c82167c0cf805702c62d5c96d82ab0b0602546a28d81049e34820cfc511073503ce040801509e614ac293811f157e0bac3374081802a09bc24484850eee049c0d5801504de120c29584870a4202042f484f305621184242851127d6122401f80670002149c093819f061e13f409b81f1012a0b5c07982b90cc60e141ce807f208222dc45e88c910e232ec457419f802a09bc241852b090e148404085e909e61184242851127d61224236802f0252190415980a9041603cc1bc88451166232c45e88c910e222bc13385c91a3a093c0cf4379802a09bc241848509e6148428893eb08c214ac24380810bd2122415980a9041603cc04a82b9024e01fa15cc1271a0a145c96b88f6856702ac08540f38a5614842f480a9041603ca040c01509e609bc15882f908c200fc24285210a224fac244848305660ae419d8379010208fa1bcc2d5059e19ec05480f3812a03ca19dc12705a6508215cc2b3002a09bc244848709060ae437d810f08a9058e427812302c50ae6159803f00ce149c00082b10cae0e1432c801509e609bc17c8461090a148428893eb0912121c2418065005e14ac05685ef03e2523404a81eb08c61a8c2cd92db1d8a16d429f833b049e246c42788eb1226172c3c542b3807e0054137848509e6148428893eb00ce149c00082b10cae0e141ce865908c21224243848308da0194017852b024e0c3c130942116ae09f405685ef03e216d404a81eb13de03cc15c948d08c6145c42580bd0dc642f4159824f067733fc6b384a11ae10ace43b82b312110ac601f8067002a09bc24284f30a421224243848300ca04a4293859f16ae01ec158855b0b063b14187827d0dd2043404a82bf9a42002c6ad42b1807e020413780670a4e01942cf85110b6503ce07989e1117909be01f801509e6020c120426d800208fc18c86f701d900fe00a80b3007d09462438609290d0936226878b109e089c426403f807e0062105c52b0a42049c05485e9026d03ce0938bab1a0e066c69240a1849e4c2201fc03f021e0444069824d002a02cc12880a7056209b42938001062613cc242824107e60e041fc852b0a42049c32081ab006a02842cd8c250b0607ac35185eb0f96119c37c8a7508822ae44b040a1802a13cc01f810f022202cc09481d503ee2d5a01fc251007e0ac400a84f3090a09041fc824d0166149c000831307e60e04017852b024e190413791d10cda19bc55f805b00de420401a820b285e303407980a108ce4e442bd837884df13cc094812706220c3c1374251807e0ac4295852704a2042c8f3916884a30054059824d056200fc279848504820fe4136831307e600bc32080d3021e1bdc06e80ab021a1a1412182511706521a128cb110e06149c00083810252076419d949d020e0afc1288449166a1204427884d0a0a21420f8d1e9015a1bdc086403f856209b412680150166149c000831309e6121412083f3070214ac290803f0cae17ac0f880df12be47a20f8c127035600d405381f1012a2ed20f8c40d221100fe158826d049a0054279848504820fe4189802f0a56148429386130b2e00fc0f883110d0a17bc206948686f30de4908882d06ce20aa1bcc96b06ce255a15fc1e903e62082158c001002a13cc242824107e6015402982d1005a09b412680b30e060fe4189802f0a56148429381270c820de40d481e10dae07d408f859b01a603f42ee80df01ba02ac3518251089240c4233928f293a0c8c26e8367098e0e3c25587990ee109b62938001002a0c4c279848504820fcc1fc812704da014c02a82d106f206a436b81f5023e166c14c85dc84db522400a852700020c4c279848504820fcc1c083f90a5604a409381ab04da0c441588597007e1a143598035184a160c0ec810f23a219bc25e84670c7a14fc15f85a529590afe45d88c70afa2332158d489002a13cc24282410c120d7c31e426d824e522400a80b309e604a413741f1824e06ac00a84f3090a09041f983f90626149c2cb81f1007e160c61280350bba0b54085424d802a02cc2798129024e0934a44826d146209be242824116ae0d7c0c1426d80020054279848504820fcc189824d29120fe429382bf00aa02cc1c082b104de09b434b85968563049c2ef9489002a257415894ae857f049c1bc81ab252a422c36b82bf023d0936126801509e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d145ef8b9d0e4a41c439780fb25de2fe410f85330262307c0ad815d250e2f4c81b8c248e8b0024600473f81f641a41098bc7048a0f8c8938bd281f71cfc07d8c268c9742cc0b486d48b971bdc10f856487c7002c60040fb81f630021a3c0c50da903ee96c85c50aca14741a583e3182e0d1c223841301f610645da83290eaa1c24397800b0c962f4a1a3c5c507c6305c2b2834b25b20d1c2e5841908660ca40058bb50eaa2f4c397864b8c962fb22e5c74500162f4c1a392d90262056c0ab83e3182e14742098531064611841b4c0b50a010d1e2e2856506961c0438390710eb22e2c3d88347137e00241b485cb284630323a2c21525b22fb410e91a717690f8e1f185c50aca4b641a58bed0e8a111c2288c29256209740ad89f3176a107410e89c08e8b17142b2834b0a42147c4da8afb176a106400280c5015a142411a8685282e1b5239fd2eb184d1b5600e801700c607e436a45cb870e146c1d28369070230322c4c5c10826105c190853113ce114c2e58629085616248628e588e6b114454941c782da071a398c3a909991c7e0148a088df7175428146f9802a48a237bcc1f0deb14d45e346e388364e7236bc57326d5159637a86f725f64be437192f31cd63e8c290851f207e1b5c1c6932f0aca2e2c82783270682486a2b2c7070e3642ac59e85648dc71b8c97d86f780164cba371c6e30deb4cc4004932e8dcf00a49f046e3804e1b8628f93e08daf309c2988c1e85430ba41aa82a08d8f1224a0746c5890e1b0e1fb940e8d6f11c44ed46b584fa52a2359c04d23351a5e2108d548d0b505c0aa467780a2014c0c989d08ceb10c4219853c8ce7187490443c387860902331c3c1048119661418abc8c9b19147b584a51ead191625084a31ec518b612789ea8c4f0a544e14609873a006a2f9c5710ae63e6a2f3d2550fb517762ee92ec8bc712645c242238446459a2efc70520be1c1c36f841f1ba60272008c4b92592004453245dd8a723e9a2e6c5612756156a05ec5cd017a31c22e6d3e30376070475445cb8c52114c30a82f32331171e2f585f1091a47aa2dcc4f710a516d62d5855c8b5f122c72c45a589de0f2a2c0c1f503f24a8223dc22f0dd1071617281c483bb11ec0ee42ff82460bfa237c46f0de915361338734856b0ad4322452d88724352289c53126a10ade22182b6819b077c066424d8b8a0932152c0930549143e271854c8a0f15bc89145058ade2a6a14cc4190531113622687aa89f715a432644db89624612269c31f2745134695c8ad6899b15bc56f44cb93e21b12255c4f7144d11ae1fa839a88b700a426544538b724d72202c5c30809113629993c8889313a4752444189160c5a212c4f92721108e2dd928e87ff15dc9da43b58c5216e429885e9059e4d8a1d6c61509e2184a1cec1ab03fa46321c8d2870d7a273a1c7c52100323b14034858f0ab50de6133827312350dd613a825e86773234635819b17390b6e27784f10b3d07ae3688129024e07aa040c08119be07fc16d819b19190b6e16d88b885d739b472d83a71c9d0afe4578845012e22f214cc29928c2171c48142bb8906108a0b1c16300310ade093813705723492158c6a90d56266a14cc5cd28c109be00d905b056d09b61f7859e84a3002c6ae4069825201a40ec41ff82521b445c881bd172507ae71681bb1c31067e0cd8f24820f031408640f5801616d2079c68515f102f605e8cb2810304a4093808118d9033655c805d11b102f60de8c82815715cc4e6408198c606f4630405d98de320201fc0c5021100be1e38bc8802b049c02e81ab01e600fc00a84f3010201740b183f707f64b84055852b0a42190405e80d3096e037c059802f03d60944136402f807e020400a80ab01e6017405e84f302c614441fd84b7022207c4970846b170602cc06f83f70a420ce4017852b024e25742c186130bbe285405380951af502f6293800109e6058c1fb838125c2049c08f8abf12be02cc183830923d2115411c80950199017601f801509e60ac401680f30156020401f801509e6148400085270a2211b4241848709121214880810701a6037c054811108c607c40cf805703fe2d5c155809504de07ac35189ed0b3616dc29f805d017a215c435883f109a217c65d885480bb1b8c50190bd0fde03d443a888900ba2202137c03f010207c407981290a4e25742cf92db0b060afa0cfc107002a120c2908485220203cc964819e820f00542428489090e14440798081007e13cc2908527144a047c55f859f06120c2c3988ec481e702040558ad9007e0054279852b0002149c1f8824102c603cc512811f157e0c3423083070cce042454783d11842015a079c01509e600fc04083f1048202ac25c86f2815702ac00a84f3007e020408383f102c60904293804b22e21bca055c01509e600fc040810707e2058c04380ab048212245ab8487090603cc2958521000203b4164831904fa1c7a055c01509e600fc040810707e2058c120848301e6143c29584150912121c23683130a421a2c00085270c82257433680ab0bd20be418c820b08c6025435183cb0b160e0c0268d4d128225ec15d88f712fe1504229416384821224137410781e6034c01f801509e614ac29085270c82041c055895d0cda0be4059816304820fec1fb83fd05360a64a24826d8ab62d5c762827d014e17ac1ba4163807e) (ReplayFast.packedGroup 6 0x5400085270fce1fbc03481b3066201741b983810b36167c1fa84eb04821f1c25f437380d20cc402e87ef0fce005400084e9089212fc3e387a486631fbc3f380150a5613b425f85d9078626941b987ef002a13b425f85d90a56104c19884c88bb30dcc29587ef002a01a40d984ed097e104c3f38527031600041c0806f0ffa11041fb8923124e24b4120833f28ea10ac3e5437380d206cc3f787e7002a000427384bf0f160dcc2ec806f08c21b0a2ecc7e70fde1e2c1b98069002a139c25f86c5081a06cc29585210a4e049c02e859b0b3e0fd4363940f0bb21a7c1838309100e08ec11c85e90db20aea403c069015a042404a8806857f0afc0d981851096206e494809711d9201e0948d251a2e06ec61b478b8fce1fbc00a84e7097e01a440380010a4e0e0439f83bb00b91b1627380010a4e121c12086c50f4a1cfc02e46c589ce121c12081b30002149c1b986c507ea01bc2cd805c80d31fbc3f380150316000429381270ffa01a4273878b0702206c243927b1039206e3fe801503161fbc03480010fce149c3c583811556248c2738127126a207ca07927b07ea517c0d58933116a150440d8e3a903f1fbc034801509ce118425f478b802a062c3fe87ef00d2139c25f840d125214ac29091f302521124189892512460c948e48e8e80d300540c587fd11a61fbc3f3852b00d21e2c2748c15097e26ac120478b802a062c3fe892d124e0d143c5481d835622d471e881b9dc61f260cd8bec8f1720741a480010fce149c1c083870fde01a43fe87c9002a062c29081271b7e3b741e7871b17161e1c193881b1e72426c3c5481d8ffa00540c5892700021f9c2938381125a1fbc03487c90a56248c19f8dbf1dba0f3c38d8b8b0f0e206c20992c090370e1c20c848d15fe0cac7a48f3907261aa23c5d4ad0b1f06ac45a4069802a062c3fe892d11a61fbc3f3852b0a420004293893500d213ac9a192590b1a12fc1c089271266104c22089230ab60cfc2a08f4a80d300540c587fd125a234c3f787e70a561844733858f09d2305425f824108261e2ca3789a51e86248c03493c11ea5163e4968927068a3d4a034c5210ab6163c03480188b9b14842e6480788c20902402c8d711ba0c9446a433187da0cc2401c8d911c20cfc46a47ef802a062c3f787fd125d1fbe3e487e7084e1fbc40181b3140a3712401c7fd0fce109c3f7852700020e143e48015031604a4469880309463a540de81bb1ece0f1464e48038ffa00540c588d30fce109c3f781291b3a06ec0de8c4d0a92371a3fec0150f791fbe3e48dad09463b82213c52b0002149c21384168fdb005494f47e78f9200540c587e50fce3d1c3f6892f094a36fa3f6c0150de11f9e3f287c9002a062c09487e70fda512c0058e928fdb04a473e47e78252002c6ce47e5802a1f6627684c08fa7005433e47d18a424404529833c8f9b002c37847cb824e04dc00a818b0de2048447640cd8a4e167c06647c9802a3dea3e3c52b134a118442947bd8f7a1efc9bd8db68f7f0a4c1488e048f7b3b8c7bd82971b891ebea5390788f5b18449888618835307d40eb83070351198e1fc82408bb317042ec84ad0829148e2918a0086fb15dc1be83bb0cc51eae16486828f530a5410843c3877a0f0a3c9c4310f260cf20e1c7a90386070474147a998ea06f464347a58aee0e041c183bb0d511c5600a87148f3710c43cd47998482121c24687ac8f2301948f1478b88521aa2378c6f11dba4c646d846f18de21e2c14b8f548de336fc1498de88c93509416581ac81e303c4378441188621042264c06700310b068708a97267503e61f9836281ab0b0426480d50c9244bc07c478b852a0a447844771982e066c732476f83fa2c823afc31327c91d5e0878dce8eab0d5c04180188ea74a34057474786ae09023a2c9d5150a527c19c462d82ba18b239fc0270f791c060d9916c8deb1a7c0ea859e8d5312b41204697a57e1a5c14b82931b791a5e8718dae8c9702d436a441f9a9a192c7ce841f1f4d192e20e900482cf4d5c8fe416582ca059c11f423382ca059c29c93ad046608fa323c19b0e121af459f463b80f62b9a2efc63b296e523a2e8c6ad0d521aac57845cb8b7619ec2f545b183ee40920fdc1fb0b1a16c216fc1fd05bd15265c2810f25810d0e7c692a90d2e3f0a198c48b0481018e0318bec830f080c00c40fb963e1f8c55440638a42147c37b8063176a061c191853325de0014198815b01f6088409887050f5e1c1c3c387010fba1ea48388c1f0b960d0c61484a71802305c00492cb0bbe116c5df4343851603ec28e851b0c3a17443d885490ce2191c6158c010cce0d0c3439212866303ec0ab82450e8e43c20c3c063176a1bdc07d85c50a3a061c29e86e102d2192c0ab80bb019602d41228ec324c6305a0c3c0fb00c62ed411086f70b961bd49308245205241ac0c38bde80c71bdc07d85c50a42147c00280c500c6192c29e916d02e61b52031c0c50dee4d0407d85c5064614cc29d92ef183e13f410f84190662018c122825d041e4d1c61440638a3e14840028a3902b2018c3a28b9c80c3031451c801d040601840c1830904fa26c405345cb8e7e1d145ce8bdf0e8e172c37bc3e317a5172e39f872520e21cbc3a986f70b9604c40ad815702aa40dc12281b3184a15b45744753864603ec2e2853f250e14f495c8c248e8f)) (q (ReplayFast.packedGroup 6 0x15ec02d800107f20fd44918381124a1f9449784c7076e1adc23f81091259013e00a818b00de054434e8939009e24b403a8e670bfa52242f0890880eb01bc00a81510d3a013c03b818b124e24b4018811900ea0d147ee40759272515c2be8075126501be0378151823600c2037c5f5009e14ac06886190c2202c4037879102a2005a037c015031600c403b80d11272013c496892709c2016c00088d300de515c17290c110221df40d8892307f6124412040d1802a0be43504077809e0054295807701a2186417c8a6881a313dc00a818b009e24b403b890904d224e42fe84e30d4e0804068803100b65284491847105be0f0c12087ed03da0f541f883ef07d624bc4698827126624940d4812503e6131c36042df809e125405c426989ea1a72100c01505b20b8c534893881a300540c58077126a0804428804f125a24242fd826908e600c4034806d00ce234c413812505be07b40f382b90786034447641ed809e00540c5852b0fda4e6426481ed125d034624780d085bf04a40938e1d1cee06f471842b98d56087c10c91208403013ca0940778062019c17880b100ee4e4c00b4077802a062c027892d000202c42ce8475006201b446982f114d224e417284e300ce209c0f384f700b614ac2fa93172942248c1f380770d9e0bfc875878f0d1a1164200849b097e24ba07ac4c9286624ba027c4f3002a062c07a88d3009e02cc5ab41a9924a04a40938033035222d207ac0b701e9066611c85ee81eb00540c580f5021302cc42840f5802a062c48482e1036600c4034852b024e02ec091826728fa04649b689390d4e028412080f5021213041278147125e225426f81ed08ce184c3618d8d037a06d4860881515d60ab40cc82df116907b600a81ed28da06f481084a51c0d07b678981bd1ff102860348015031611b423184610906121c24284bf0fa224d4491892f0bf215340f680a11bae3eb42518f9e83db379c7f184a31f890286133834b0141042600a818b127206cc018812901ea13044978da328ae15fc49383ef126503d600085270e7e0ef41fb806e81ab15c455b405f87ca15042d340318062017c2dc803100be13bc5ab805f09de00c407a811f06160c24183831306e62afc0f6836500d200540c5852b0a4204a40938183003214fc22683f1061a485c1208239021200b43e38483090e17bc04a84bf0ab619fc15c948d040235e417e84df28c20a64a1880d5110103d602f83130062501c02f84ef06260dcc01882410f8e118c07a8277003903d60f685270002017c2778015097e0e0c120848709061484189868b031614ac094812704be0c1c1ca86b310ce0aec11c85ef01ea1f2a1cac03100310dce0f6805f0252076417a83c1023d07b6018805f03da16942dc41ed8062502402f403180be149c27b8abf23c600c41e581df07de1662018cabf0a56017c27b80b3016218648f1803106e607b46a3801502520004293906f077612640038da71b5607ac6d486d10e390dce01893e9001636c20f6c03100be01a400a818b0252317c624829311a606f462c83c1077607b41208427125e12242478c53125a100c49441eb80d20054094935927d100c602f837300620f2c1f78527157e478c2cc81de80630dcc03480310522017c00a818b0a56148409481eb08022694213824108920fbc1f68c1507760ce449289331246234c05e8325125210344968471157e0e542bf893883d70dcc03480310522017c00a818b097e07ac497824108da1224247892d1252100c1e8857b072b01a40188291002a062c55f80b10a1e24e2018c06900be00540c593e900620e543f685d9125e0a540038c94872b00c40f58d4706e713dc02f41ff9912002477e41ed89d207b20f5c0150002149c28684bf20dd00c602f8069002a062c29585210252049c4d2837304820fbc1f683eb06721b1424c84c1182a0eec3638933124624944698031017a0c9449481ff03d6318a0ffc21d043e0e540ff8d3108663cb20ffc5690afe1fd2018c05f077630541f583f1002a062c413892511da234ca0c887928c600c40ff8be08d8f4fa42c7c0150f990e5600a8d3708663cd21b9c52b14c5017e3fe8373002a062c0008527024e249c3f38381070a1b4c46986c70fde07b41ca805f0b1d1fbe3f380010a4e13b41c241ed802a14ac25f89a50481017e0c980010a4e0e04093839507ee0fcc02f81ec8d8f049c363839507ee06ac41388b500bf017c19d46d38002149c3f386d307091f9e00a818b0fca24bc1b986c50d862afc49c89270a5602cc058892d0c32242440c85fd0fde1f9c9e6900c8fdf31741d48dec8fcf512c2518fe68d8b14ac059841686e700540c581290a4e0dcc55f878b0b3e1b1449388d328ae1f944978da30fce3cc478784a51b711f9e00a818b03763164665944b19d51e2e094852703b21bfe17a922e8d8b2afc1b985270dfe167c36246ff80d200543c593e90fce0a5478a8c9529561bfa3f3cdb318961b4437f478b80d200540948291052637bc6d58c5f037a1bfe1d588d88d8b01a400a86c505220a4c704450f8a1e2422362c069002a36e414a8f308d8700542ec943d1b75176637f8015273d132600a84c300d2062c0948da127d224bc148935886e700540008527070a4b042938001070a0e04256837304820c5ca0543738a4e00041c284ad0f8d0cc6a38890e80d3) (q (ReplayFast.packedGroup 6 0xc4089824107e2006400d82830a42004c018811304820fbc2ad83f100320fac059852b0162185408880151012058400d94690252049c034818303fa00d46144069802604a409381831d8a0c44a348106802700c41f6863f062600c406980150a5600042368493091651bc321810f0222039403b82772726004c2fa86110e0651440638075130e21ac4bf8123099603ac06f805314c201a444490db017e240a03ac0310626124c08780770de611b4245864304ee004c08893930bea0054295861128a2031c072946f0a4204a40008127024a01d426580eb00a60d840c181fd146201a401a85ef11ee025415e41259622122c24980310002149c06e80df0706424c034897b1252237442f88bd03d20b74a164069a8de122c249846d002a14ac2908129024e0d841ad8183062228c42f7867f0a2e0a640348066818f2c443818031024e024405484fd01be171409187b910c621a4432885f018e205a091cb11130e25fc4c989911076031e1f4846e80ef00c418984930222190c24580150a561484094812700ee09d412f804f047208ec05486d927ed01de18986430062124c087811101ca51bc24580d3002a14ac29080ad0bde01dc02f80dd05460b9c162861128a20d6c063822881cb00542958129268640ac308825e80ef1484245852b0bde00c418984930222190c122810f002a01dca2886110bc20c3c33f8097812e0394084c29928c217244bf40e58a56184429085ef015a03d408480d501ca17dc47041098a56184429085ef015a24b473388511036360a07ac1271a663b9c10e8e2e81cb04a40c280e51d3a06ec65240e5802a049c1498e792052361206ac0151f02408c1498f32812f23ec47688f7119e35d4483890505320b7426782b480ef1484245852b0bde124c0568031021e51bc2368b110aba01dc1ad80c7119e23dc09481271a12347428b815d01c901de44a889d114e210c447889103d2048c13582dd055e025c5b4407587da00c400a81290002049c07693f500be0c4427b818306c20902037c29301a901a615f884b11ba025c467406790961ee4032cd0b1191017e00a8309061e0a8a027c2cf059a082a018c04f0b1e00c2027c03100d24fa414881ea806300c400a852b009e01bc02f80670d321a6c03290e90482118c1dc880880cb01bc02780670d361a6400a818b00be24242bd803100b601a429580010a4e16542c681cb12661ab403a8809291208fc15683b9021201941208827024a01dc07a889504ca0c1412581470a8a248c1f983810fca105c2644147802a062c027803100ce16344998065104e016c2bd830081eb04a409381830a7e0c0203bc015031600c40328827009e019c2c689330af62c6a03ac015031601bc033804f0b2a1a64000852728aa12fc94b80f480cf00540c5805f121201bc2fa804f0af600c429580010a4e24e430c86130d4e01d4171948911a6072c0e9823f055a0194059806d104e167449385972186421c44a870304ce20540f78aea80bf00540c58067126a02dc02f406780de00540c5860b00ee24e202fc05f00de013c00a818b0a56186c30880672686162c46981e91265019e00a818b124e01bc027852b0c361844496847300be17d42bd803100b6095c0338923021207840948527024e234c2cd81e5112a15640c14109809e00c400a818b0b1a019449981f3104d017e03785f5009e15ec00a818b0002049c08489390d62182c49689350162167412b805f0b2a1634493893307b6169c29f85430b62225202fc27302461aac239806f009e1a6c34c85f50af600c402d80150316234c874824100be249c23c84e1047e0ab4033892328de122c25f8549125224bc26484030d8611640dc8aeb0f2d019e270833f03621e5422e405f82461aac03785f5009e15ec018801503160f142c580670fda24cc413892f07d2017c2378923091624a2084c06f0a561a1c03b80a1816e184203bc03100de183408d8687009e00c400a852b0002149c03b84170826130424683c307021aa41fa859680ef00c40278015031604a425f892f170a288a03ac68700de17d4027857b006200540c5852703660b94874859f0b320f141e387ed048224bc26f90c1101e43dc03a94a1210e286a03ac0150316013c01883c50fda24bc1e3824100de17d42958521000224d4308831309124fac22f89230b3a374440c834b232d01be027803100d200540c5852b0a4e049c816893900de234c52790e90b3e0b9412083c500ce11b43f68827125e04940f38075121202dc2f0892d27320984a4482751b1a24d473382b911d901d600a818b205a24e4027852700de167c01883c50fda24bc26f88d300ce209c0f38125149e43a4120846d05ca1664353857b00d204a40938075049e091c0a390c1112a203c40a9087040a43dc57589350c4a188c29f821b030609f44764075802a062c8168939009e149c037859f00620f143f6892f09be234c033882703ce43a4527857b00b6071426485f90f3224d2037c015031600c4036892700ca209c1ee805b000201bc2a985e100e61674a448895126a07bc59d406f802a062c018806d124e40b449c804f0af6016c484815100de0904321892300ea24b43488a57036101d600a818b205a24e41718001016602842ce406f802a062c816893905c600c4036892700ca209c1ee812509ca013c29385970d4e) (ReplayFast.packedGroup 6 0x444058810f006614ac09480c50192005430c803503aa013c11f800102c2175c84f835f0b06017c0038cbf1946093c198405f825231ec0048eb08003004c01981290002049c02f858307f2416c1fe83f513fa499433c80650da2001c4018eb280cb049c0d580010026149c1c08cc30102200a02fc12900bd00d629586190066004c0948527034e165c0ec8583006a175c0b0805f83623b5201ac033011a05fc9404015802600cc2868031002a14ac094852710121a8484f829b0b3617940ea91fd03ee09bc1f9911b021a00d2019c0310066032c31f404f802600c400a81290a4e044c08886f4806700c401994890226090424880e4806700cc032805f04ae00c40898241016e125c295801505e21844350810f002604a4293812706c2013c508859a809f07c48ee8016806701940188113016e017c12b85f5048211b4009804f00660ac4093848b00ce04dc3a785c5007a3b1429f80770c3e218c42d885510da01cc41f40778562004c4b68889130e251c4cd807389c2135c4cb406780ca00c408782f100ce07c400c40678026019405b852b002a0bc4018811300be184435085270b3600740098065016e013c01985210a5617ac04c805f04ae17d40188113048211b408782f101a604a409383e1040a27f400c853f011e00b40808067024209aca4180c101262a0ca45406780264fbc479890311de09cc1ec85ec80bf00c4089824100ca02dc08782450066004c00a902d00e617843c5805f04ea022c04b4065809e00cc0098031002a14ac29081290002149c0938113021e02e4120848308c617a481681370f1603ac2cf807701be03741c280cd012a019406a810900ce3b64a55901e812b04a498d4077824e148429585e9026e03ac04a8251287d019e0338127026e093c14980f511d5019e09493e905263a72032c81b10a10176273832c809f00c402780ff006600542958521024e017481684f905f2090423193f705f608fc27e848b030e005402e902d09f20904231852b024e00cc027852127ee0bec04584fc80bb00c4083804f01fa044c087805d0142031c18a92dc80bb0904018804f01fa02e43218162809f0054053804f048250ec018800127cd013e05480a7012204a409382bb087210b421b804f0aa24ffa027c127095e122c2858419042a004c01880150a56148409480010a4e17d4308865505e603dc13a86a101da08ec86b84bb021e17941c0859b070e16dc29f856102b6013c72189e91de5013e42583a100c900ce00a8033017e017427c82410d3e04940a8804f014e1a04054404f802a1a0c00a80010026149c05f805d09f2048c018812501da00cc120869f0d4201dc0a8804f0916043c3e9809f09760e0435783870b8a1a0420c85f508da14840948127062217942cd85b70a7e15840ad80670352341484a8e2683534b144f4404f806602fc02e84f90482005434f81510a56148423182fb009e17bc33e404f824e013c11c41518a5612240a3c0b10c29049600a86d880ef005405f81230062000403b86d901d901de018810f00ee0b3c18880150026149c35780bf00ba13e435080310066090434f80df0bea11b4091852b0a4204a409381d508c6166c30a80b10cfa16dc05385c50bde14fc2d7843500ce349c7768edb0a2a3882033c06710960aa430f8d0a813f14aca37845f134a10ac24b405d817e048c0198013006214ac0a3861302a2027c27987d104821214244810f0f1601740928cb500123e4a092c52b0066051c30980130a4e027c2798241091200c405f8151090a043c3c5859f0246017409281a90363001c67441a98a5600cc0a38613013e13cc0a880130482121401880bf0912043c3c5812300ba04942c181a9100a06f4a3641a98026149c04f84f3048200c40198485021e1e2c2cf85cd0bb504960948eb3001231f202ec0130a4e167c00a8129021201740d48125049e4fa41498ed70da231fa0d4c013002a243c427891b123e244c48583d906f21aac27281dd0db221da04fc1470062044c04f4151828e00c40a881130ef202e20a3c0bf006600c4050827704f2051c089854a82a313cc55740a18a5604a4050825e828f00542958521061e09d42f7867e824b24d42fc893882470054a2c410991d223942fc88d0820f044401840bf802a0c1c3414077802a1a0a019c01500661a0a034c3a7153100ce3e980310252000416a82c901da13b45824013817e01a403b80330026522412080e5890e02e41ac85e0817f01dc019940680ef004c27b94a0806702cc01940758c120152019c013092a00cc27b82408067031400984950062005429585210002049c1f583f10672006c03a86d9073a446c7cb810d058e01dc01989730be210fc06f84168067208c457803311e101de00a8127178e2fb4a1a8bb5043a23b203ac00107d60fc40298127035600d601a81290ded01a60898030802701dc03a80bf040e01a42888013003a0acc0348013003a01d405f82070062005429585210252049c0c1838f0a7e04440879451047e1bcc96f810127ca031c05c879d09060aec02780950bde0adc33e80e501d70a6408488f681cb04a498e8c430376348a063c52b016e184403940bf8026006403bc0cb00d101d6009807526ce01a203ac5210026156c034850b0a2200c400a852701960064762947f04ee02e4087846307a240b42cc40698026)))) (q (q (ReplayFast.packedGroup 6 0xb96101806505fe071c17281078ae6041a172c00b038e0c740a8820300ca0bfc139c2e51e05071e00582ff05f6080c0328f01060a09cc0e390111f21071e14884a1038e3f52139c5bb0af615cc14884a120fe09cc7eb84470d2618a41979084860b0a448178fd285ff002c17ec2031f650bee0058f4c85e7114440542e7871a425a172c56b020f041c8ad90ca85bf126453d42bf8f760afc835414b843a4b2c0a5906a8293066c2b987bb23e21af40a489d2857f1c240a58130857b031440942b9948e467c3f9429b8aea16fc349932105350ade0038ca0856b0e9c3eb426d8aea1a4c13683ae85670e3492f42b183064b72157c311095e3aaa020c67906ba0102154c3ef07950a6e34985bf0aea35ba137c4a1249a1024841826e8533002c0f7406180c20012139cfd3278e3f5a137cedd1e0a46bc7834269887a02b2133c007199109960058f4884a31064201875284532b6c1e2854e843712cc5c2420d89e22e22101c00b0405082e0658852840f087c14890748407061c0f74201800e32aa0f7c007197907ae199837c811f106404741b9a09e0dc20d0c21f22cd034620e80dc8133026462940bf8366497204cc1611779025624c90b680cb019404a81e71bd636dc2b9831d1b263714958815b04ba47c489e8bbf013233ea050c31d036206e2032ce0303ce37ac05080d1012a07ac0f780bf040e0d3c10587b50f7640e439780650402080c10681a08403034405f834f041601943dd872f0f6a40e4100820d1c0108061008de880cb37346e48dbf03c201943988dc7048a29fc6264207880236246cc8d97134636343d741ef83d602840f38deb01a20254103821b0f6a1eec81c872f045206840f7820d040507be0f78dc88453086c3dd872f0f6a40e411480c11bee08346fa4229818237020f7c7b50f76068481c87090e5e07bc106c21f0526488c833820c83df33d46df921f1772042c0f7421b9b1236646cb8d8f13460d3c6c887b30f7640ec3ee872f036605540ac815b048a16448788aa9069233c4223879a840f361c6da8dad227a030467941eb8142079c6f580d1012a07ac10380150a321e1c0d0920b08a233dc6df420b9bbe37f46e184510e6203f45368c55259a37ea103c1eb014237ac0688095040e1eec397801501ee37043ff8b7719f1081e07b8db483d702840f38deb1b16361c6c48d9903d6127c228873101fa44c462392cd1b2907ae04a80f71b1d0686680913d1b9902fe20080d11ca6297c6dd40a1812a079c6f581a11c06364c6e280a119f608740f540a1817e364c0508537036210ec6ff8de108a21d9a101ccfd26d508069a080c50ee6106427e41eb817e4daa0d0c09503ce37ac6f88a351b8a02fc0508d92818310c426c40a1a6ee380204acdd503d63784060809503ce37ac06880a101a207b48478dfe81434ec412e920d014206cc0628d0119e6068481d41f18ad607b20f5cde1012a03040f38deb03e2019c0f586930aea02fc50593b119f607ce12e929c83d702fc0f681ea83e3423c6f580bf03da37fa04ac0c11bc2364c6ea8deb03ce07c404a8e0b1bd6127c2b7851920ae1e1c1a2920a812b11440728dcd13ca00247048c5f14fe0344122877326d6025420c8215234e34020f8c1e71bd6380c05f84510a321d6c3c393870ee6481c2058419093204d46ff8dc51c0207c46fc413586962bf41b3813483e316ec298816f26d608542f785f10c6a19ec510838883db0e9c4f2939d0806415a06fc751137d0236233808c818337c46ea8deb01be03440f687bb0d7a37e40688db71bc22bf43de8009070e0e34060818e83df002462641ed83da079c6f58e051b6e4e5c35e80d11b8a1c0491141ed9be2037e6ea80df1bd507ae0048c5881bf170c05f83211bc2033406f41e98ade1db41b841e7866a36920f0c3a70f19077627587ac838f087c20d908c838b08741074001800217fa0dec001165506e60008a2a836300048b541ab800249ba0d4c00109a5038e00080e2834f00044d94187800226f20b1c001230d0586000903e82a300048bd4129800246fa093c001237904960008b3082470004895411380021fa2086c0012219042e0008b0a800b00040024109800214ba042c467010a105a047d059067901860478060820f10648b2406193e613cc03040fd874e133207bd1830e7a10ba07ac0c5015a106491c40e58ade0392075c29320fd03962288a5e81bf00045df903f0012315a06ec38d159103561c689be81a315bc2b98dba819b0e34063d04d23ae2b22060c193260902fe2b98db680ef106403b40a1954202e204fc53922390266000800513e6007c284846924dd025e20d8772802b000429b831d018a001421d833d163a02b416680148083010451c4095843a1074567408f9472453410182770305023600085c1064209742538a710c3214bc27586610981022e00091cc810b0004190858913ce1984229408188221e6c276804e80ef08548d34073886213fa033c25d24c10196228860280bf00042d0404f86b61d1a01ac693141e12343d6403380022c2c0e3941727c208fc0a9827f0da900c6247848b00310056022810a8027021c0b68016800300cc0008085002600540948031021e076401a858319be001c7664035806614340684015800200cc00980310252149c2cb859b05ee043c0ea81f72931000600980b30062) (ReplayFast.packedGroup 6 0x4bfc03244ff9bd613fc3228f611eba3d8c14b8a4089ff0a4428c91d30f0e13fc7fc8fff1ace0874313928689ff11445ac8ffb1ad213fc10e810b22ce304a1a2c10f2786030453f824500ca14841dc83451c7e1cd472043458fe20d145ba45219c6e398472f851788a248ca28ad3811a5644f476f450f9ac644f47ab44ff9fde3ffc7cd8d6909f711444da41b9893e4c7c536872d068a06e227ac07b002d0f3e38083ce81e3066c07844f183361afa277d13d1dc113ae03f8d2e89cb4aa420444e3a27a35cc5098d2c89c3030472744df8ce213ea26cc4a514f5135e190816089a7127c375915321110f962518295148103060608e6c811b0c8404640c1818238aa1e8cd05133238ba046c12301190bae19084c681834c3406082eb07ca0c840b083a707a22f1a0f4c689094a07a2060c0c11c8913360628467228e12b442942a7858e0a9a264c419093250521f2ce6d07ca399223cc56b0ee50f9606083e503e23912073c0c524c205cc8b6825901ce005a1f2ce2b05d70bac1f28e3700ca002c23c43e587ca0c7c00484c718c90f96004805f030e311c19d93ce85d700240d3810f18cd05b690692b102da142408781da81b710c406d40c19cda030471e41e9852e07a2060ce2b05d6132406084cd00ca0f9408584d287cb133c1f2800b1a050f9600583e4899f10c4062845487cb28d41f28e1a899b132417580c1024e134a060d30d0ada049c51a8065099a030468744cd946a419473742eb899a0bac70944cd85d64eec26684ce89a7002c8c444cd89920c7426683a70ada2b02267c2eb09924bc2175ce2b1cca132499b831d1cb60bac2678e71261a483409181b31b260a4425090a4899f396c18e8a59099b0194004812318d50f0e01383c326c9041629b85bd0209132e18e84c687cb0f9494344c9830e4c32214c31f0dcd0c6e214831a898f009c00244c18016393a25fd2d7036234da06ec41b01b9125e0cd8496895f0a442b9845e89574ccc032449ba0d6528c543442b818a10aa24bcb7f0b2512560c9905f215d02be11b80ae8913001c01a8c6a88ff066c1c8447d8526417223cce111cba389223aceb5065111ce1d5920088e3161c0a68a1288df06ec1e7445fa0f21bbc06c43798ae638aa158c2af05620de496e40138a12004c11f445d852e1ae20ebc31503ad0f461c689fa81c316f421989ad01c108861e8821d044111662b985711ec5114e1dc8e24889b1a24524417582ea04fa224c573270110e679a914b1c6510de25287f4886b0e344cf442f894a2a92215d0b302d21b5400243d39f560f4c7d44427859a08f2206c9eb1acd100e96b936a8803284c66743ef8ad20fba1fec21d0f510fbe1498a3e87d315c482a43e58e5e4b3a1f0c57116d50f762b8819b16be09148f743db843a346a110c2211c350f46681821f1a4504f609e89f2877b0a5425292d2815f0eec057413d827a4fea1ddc14123ca050a115c22b16050ee62b78e7287430d941d043b78ace159408443a18ade4e920e4c23f03921a121cac21f0ff50e3e2b9856f1dd50b0629d82c0870310a43a2424d864609320f5c42903d50df6188858086f30a0c9484367896a148a1a6c3ed0b490bfe0fb86b485db0fc42554035825600d2172c51d0df909ce2529368838f066c0314185806a393a042c38d15f901863f187d4806b002c0308035010a3bfa030c00b010a080c01a8fb1001600d417f808505320614030803505f60bfc0428299040601948088fbd064205847e680c5086611520c2c1271f79018601a82fb010a0bb46ab4035801600d41018efb030a170c01a8367010a0a6410181c70baa26a41908161028a2ff497380c5024e0184383875508aa0d245c5834d1f0d071e1018d52830b00d417f820306f100d6005829904e606140ae82fb006a071c19081611e0e0314093824f08aa496c219821f1e09071e1b38d58806b09cc0c2832106ce021414c8d2902c2170c3a68467086210cc7768035038d09ce0c282fb053215cc0a7827300160c840b08149180d09ce101829905f605741b381850ae6002c190874d08ce472c03282910e2e066c139816108660b92139c161175d053e0ae814e830b002c17f8fbe829f41fc3d987bb0e1609cc0c2814e86cf057417d829904060874963862d0e0e1b7c1be83670702002c23e91cb071e01921c0c37d06ce0bfc1018f0a86cf0bec0ae92c70e0a417c316821d05fe080c1bc800b08fa472c1b3437d85f618b40ae829904060df41c0800b072a01948e584671e0d0e5696387070dbe08741c7c3211e0e05843a6907d17b10e0617682fa86fb0bec17f82ed00163bf21bcc00b1f5d0dce2b3810886cf49cc0324359819603e219fc16118010cce0b08be6865b128414892d2811f1284047908885ff002c17f8f010ae61eec139910305f615cc0a58d590ae61eec13981930532080c03d832d14860cc62508064865f05748f8432d8ae641343dd8387254e09ca186c00b1f65033e0c080ce849b2784126841d1ed10c1601281bc85db08742b982be810b0a64087808485cb2f9c8088c04810b002c04241078cca0bb4336408585fa3d341018065020e3efc2e18f01052215cc808907f1fae02147ea42738e121af4572426f8ae603320e3cf0317b215ac066410785f6080c03281c705fe0b94083800b0a660c7413986f91e0a459410f841904dd)) (q (ReplayFast.packedGroup 6 0x94e9e18253021e019478684a114f63c92129d3c3266e043c03292ff2671094614891d2842f114430241e1a77a03f6087927900c903c625883c2815711443e7406b8156043c03593c300ca03c428784c3031603f4128816103c2085c1294251a06e056c53f824504a20a5c77083bd1e150a5e22e8c1684a33c7460e87131ed503f60c5850f098603f40b081e104a2094e7708f0b052a129449842518986085e14b893116d619320f0cf1d24f23daa07ec21701fa3bf47d78bff0de220649bc40fd842e03f40f08bdd1e3201a4785421781fa085c7788ee1052a41b400a8f1a842f3efc0f0c9df181613fc60c40fd9f8e3c7460e90091fd23dac39583a70522402c4fc838d002a3e82055c10f00d64f0c03284c309de36349c28a7f048a39a471382971c72062c4988aed02c21dc2035c10f2786130c03580ab14fe062c03282450a2a03f49cd88190de224c40b081e1042e3bec76e8bd904261fac1b74217842e09445f340fd8a2a4f0c08780ab00ca40dc0ad8a7f048a062c26180fd211e128c129816112620a5c14a8ee901ca3b7a129c25301ca112439682e326c23ba2171c56f0372149c5f9425384a63b7c28b8f1284a715c414b87350d72304207ed3c3021e01947fb8ae325fd02ae08793c3098601ac0c580ab01fa206403286f1126207840b082531df610d45ec4253842e2f9c9918c02842f0f749bc8f4683c33eec784937902c2302207ec06b01564f0c9c1810f0316130c07882e300ca03f412984a303c23b9410b8f0e83c307849ce909d08323c4412ec25d0ec5094e25182971262058412982f325fe303a179c52707ba3d72129c1e116d60fa45f440fd8e6a03f478981ed1e5d03f625182971262058439a80fd25fe3fe41298c1085c701ac9e19383021e01941a282e303da49e47b142e3a5fe3fea055c10f0155094e0cd93ce837b0a4c54640ab818238d46c58e512646388a035c0ab021e03c428a93c30986148403581d114fe019412281bd04a63b7476f838f241a0bcc774425389460a5496941bda786019481b815b14fe09142b8829704a206f412986b917cd094e2b88527211e1cd45f941bd852e128c0c58be91e76066c0de8a2d21b6010a128c29709464b4a035c0f1021e14549e1818b01564e0c21c806500d63b9476e81e11dbd01ae14a9383098609441f2821700d63bb210bc5f5052a128c0a284490e5a1fe410882130ca2193c10b82e304a61cdc89c838b0fbd0f96777906d002a3c42128c29509464e0c1f282511e06148c7834251852a11243968211042a09441798f2e84a30a5425183a722ba1f04282876b0dde09421f2cefb1e1e0f94789443988720192035c1bd00d6483207ec2970946116407e8f531e9e2f9c2268719151903f62938bef01fa2fca293c297151a112438d44599e8e3d845208f5c88730a5c251845e815703c408793c301563be47848dbb1e2a3bac250834514fe423c1228f3708a2102c3c4872f002a10e2055c10f0a2a4f0c29080ab14fe40dc032824502b6423c29384591eaa3d8c1798f848a4f0a4410987250e5241c481c85270ae642ac609452785222a3460992ff181114860c584c3003e042c00286971ba224c2055c0650a4e14843268f551ec62fd47bf819b074e4b0c0554521a7060a4428c904f0a42066c942452780ca4e0c2938f551ec63e1481e8f7e8a4f01949c192788a4330bc60982b51811145628a908f09c1145608785150316148470f8e311c46361c22880c1259a48ca290c10f0a2a268c9e184c31b1a149c53f8065048a1484727852b037238fa295c45116ea38f2290c5211c91149e0608e511caa148e344902d153914567208e571b32030453f93c31c6639845ba845104ba39ea287d3c326fd13be0608e4a871f0e3c22c8ede881b19645ad8171003a1ba4245850087fb0ff4153d2d1212107a610e924a81e34f0c078939b021e019440c86f108bd03c69e1810f03d2019407882a71c4e3c2c6968f1d1dc20ff4396904f22ba423c78c42a7a78603c40878065081a4dfc27782a689ff412c8ae44efa6fe143c25284e3852e117a153cd73227a3daa078c10f278607a403280f1054e423c1a284a30a2a138c53d8d3089c7112439683fd26523b92224d04f0f0e4aec54f43459e2a4ee479840f183d2423c9e1810f03d2062c1538065098611241a284a3052e24c497f80f116d634f2078c4a301e2058489e8be8868b4bfc7b1913d1ad10a9e84780c083d34f0c1a2937f03d2389c2778d2c83d34f0c087834500ca4dfc261840d0a1e07a453f903702b6138c14b84a5054e13fc8f88bb289ff129412280f114262faa271c24509c63daa0f4c4ff052e1294153852303d235c40788c1a8a4735b40788c18854f058400f807b126219dc93682a689ff40246b98f6b052208749c641e9874e07a2206d3c3021e130c0608d8d1a1a29fc1228d8f1cd20a5c0c58e3912624c7c0b0872d1bb62f121a2c10f27860d1420680650a4629fc29384ff1a6a3cdc2b7913d1dd1149e7898f1515c61cd2291c52320320bcc79781e11e6d148e7898f1527021cd227fc4510faa1e2439782450f6e34dc0e28eea881b0d1408780c11b0e38c47198a7f08a209149198e1e868b4f0c087834509fe29fc81b8065048a056c980840d08b23d8439a8f62881b0a44109872d0f0e10342288b5913d635a227fc44909fe) (q (ReplayFast.packedGroup 6 0x16fc2f3923480233c0400881b101fa03fc60140fd836211fc7e940119e020004008806501fa301410f86d717f903fea56839081fb066c07e821f27aa2dea07ec19b1f6e067c2b98fdb24ee2dec5af8d5d042a4d0412c80c5039203fc0534011863a034c01593e0800332f47278f010002004407e865d1f7d03f618f857913ba16ec08491031f7e12cc2028675022619b41458b811ab100460008f0101fa017c008817324c245b412281311412192c52a413180be3f0c2c98bfe8023004429e81628023017c2bc8fc309522ffc0cd847f0b2641dc098824505160a4493381591bba3af400881c881fb0004780831f27c200a402f80fd033a06dc7e181891bb906de38a84b303d6101207ec56d264606da000cf010af20c7c0df85bb13ba017c00080fd02121ccc0f981a71bc107ce881829116f2018c10a821d017e35643c3840d018a072405680a706221064163919d071103f678081d10af203f46f041e18bd6171c246863d050a054c184831503b5074614893b3147e3f4a0dfc05f1e020c7c9f080291bc23f540c4c291295a41da05fc19b0e0e1c6c39690ab0312084c0ad80be836f2eec24b8de4833f11fc602419d9fb6378c5db8c0282e315b466f4131834e081c6f940fd89724c9401493dc81ef10747e040e1843e171401680c5055e4b740ad81710262496c27e8707048a10643c3916113e5035611a8616802703149a08012819b07cc906409589324162046c061001a02169e1808c80d3423c006c00d1e9a003477180610642058400680f703c215cc03490370e2a056c71e91f100c501a60f080610642058400680f7018202142b98068810b15cc3dd8709146a170c3e48f771ef244a453d80951a8501a65f68f7700d23cfa006c08501ee07841b28061064200340e88a7f206e15d438a92bd048a056c0b0916d05c6019406689eb01c234a492d8215043e035478240e18ae603f206ac0e1141503369998e22801b021403081e106ca0c8402d8161024e01940668f010642058402d81450ae60a4483c87bb2076418482f86bd05c208440c78a8d043206545848b07180e09240068740819b05147118e5516722cdc7288bc30ae60a4481d9061279e00340df81b7049206743a0408580c203dc2e181e1064203540e88a7f206e1c54122815b02c245b4171808513d603342b9806324b6085410f83b7033e3bcc1a5838d1516088c29e419f83624cd2066c715010a27ac1b2806501fa41ac10f821522da1eec38485c3025e067c1118ef7019a2f8a111d2bd0aea282c07084ea833f190426784be81fb0a440e38aec810b0de48b6836500ca49e47148bc101fa021471040fd8362133c1e840d581ee0784030832102c2049c07e932b06ca019406082230f76146438486bd1716094c7908be101aa3bd451a84cf1e5a34c40cf912884a70a445468c248447170c8b6834f24c206cc122921d17c2033477a40fd86ca01840938065064203042e1856b14f641e428c84990dba417c3ad9181082a111c241841922b20d2407e82230f860bcc041c9a9010628e2111ca35216e100a07ec56b24f103de0f0836501fa0e3c030832101ee38d476e8f551ea60ccc8f8815b044640dc7a7422384e6049c6df40f783c20d9407e838f00c20c8419680f7206e056c0b082531dc503de196829703c20d9407e838f00c20c84171806502c21eec28c86bd1716413c1de80f7071645747ba8f4501aa2fd207bc36501ee088a1deceeb22ba3b92111c36500ca088c7bf84f117dd088e1b2806522ba2fd47c19167099e088c6a4438b9ede2fbc06a8f40865b03f471e429783c203f403082971c6a45bc1b28edd071e0c847a792870c8e0cca14bd16f03c20d9407e838f052e0b8c03284a50f7629ec35e83cf1dc90a5e03080fd03c20d941c783211efe05841a78bf500d23d1207ec0fd052e29fc12281e106ca0b8c0328ae326f6418207ec1e10ae60d9407e42df85be090a179cd2700d205845d4429783c20d941718065065a0a5c7838f091e061bc42174297865a01840f08365052e0b8c032838b0642058480c8519209e0d9407b83bd05e50e2e80c87b50ed20e2c1ded15d1e490e2e9bb8f34868b0c842de853102110cb60f0836505c6019480c927885e740647988be500d23be214bc1e107720d942708a7f048a0a5c171c12700c10a5e032934f20c1078614b8f5b05e640dc0ad8a7f048a0b8c5b8829703c23892179c2e3052e0bcc7ad821f00c20c847f88f0d22ce0e2a171c2e3052e3fca179c0c11c910b8e196834505c60bcc7ad434585c60bcc0308321068a074453f90370aea054495e824502b6282c4f5925b042a3594070c2430cae03821a2c2e305e64cdc17182f31e1a01843da903906420d140328291151a0e2e0b08c0c868b1eec1908457227a191c0b08bb0865b0b8c72d82f3901a0182171d3c31eb64f0c5718f0d16d63fda14bc2eb00c301847b280611e2e4f0c14b857301f90ace0878064852f4f0c0308fe480d7191c159406180c24f0c7a68f5b00d63b8a129d1f117d901ae2b992ff021e3712030c0612786043c032806b14fe09147d9832d1e0101ae03293371f663c04250829108bd01869e1806b04a6423c53f82450aea07440878065052e4c048b68a0b0d0e3ca422880610c090a5e087806514fe09142ba81d122da282c3438f0d05223fd4109845115c1) (ReplayFast.packedGroup 6 0x6cc03389d31919019e6678c8707d22e5a010c065247649e46464013802600040cf80110142017c19d805f246215dc3dd913d00421c242de8345025e056c37d80768043069c109401380be067c19d842903e500060ca8001033e004400981a100421c54921806727b6478419d8419191a2d7c1228b55247a1592033c19f002200840328c8d248649e2010c05f09661c7c19d8c8d18ae0a4483b8b7919c208741218c3e802700440cf80a100264f6c38f91e1083232c493a8cc9191a01ac5ce40138022067c000801300ca49d493c81d10042323c16f8c86804349e40f54013800202840cf8011196205c42bc84b30b86295402f801324c245b457b82a10cdd004e2bc85c314aa10140b184b30642004c010860f038e2d7a010c1070226084a009c405083248f46454011833e328405f81a1033e000400881b70026019c214923b227a49841228021019a10040dc91d319de0a2c53387bb0932191c3f98ba2819b321c64a80e51925008661a8c3b03723112009c429247644f40108013019a1eec9b58647042a2dac9ce93d7174503360d88c8b247a106412e4013a476004c61a4021885248ec89e80cd0f764dac323821500420af4009cb6b1889004600080a1033e068405f801308523344921801100ce4984122816f227a15d461f80e701c216ec3dd907926d6418432387850fc2085414582b901562e82073cc930ee6299c9bb84190932324423d849c8023490c2ba81bf081a039c07f86930b7e199c0089195235614f418186f8802315d400880fc81ff03343dd907926d6191c3c2821505720082073c29f024900863d9875917362e5c0108ba0819b1ecc3ac8c871916324c010c13514cd004e05f81a1033e0004009842919a20864073816d043208d43dd93b1044641e43c280cd26d6191c10a8021041a07b45cb40218042043452382b9149614a43d581e080ef311461a81311719004e05f81a1033e0004214807719a6331c2b583a7153229ec5cc8499227a30f43f9829d0025039e89e80e7044501de000819f034202fc214927500ee44f49b580ff044501de93a87bb0e120cec9d8939d026601dc1114235a4ea323c0f68c86844749d461d81ed1881033693a937719ce07b466640bf833e32840cf8001017e03340dbccd707c23222066c1b7019a01920dbc05f019a312c5c783e918bd0336918913d24f206dc0668c34836f3254649845120e502fe0d0819f000202fc03281b7198e4ccc64441b78002067c0d080bf00ca490c0db40bf98ae017c11189dd067632341488b7919b22e7410a821d069602fc61f8b8b018a11d2111c05f06763234148907719c108661d093a50ad2332a106cc8f19d604c45cf41b7a5fe33220d8cc8b1922087c92b8a5a834302840cf8cb0814302840cac19f1941036e2598a55041a0e02050c19f014206540d893db063a4f841b2924301b506560508a350142067c0d08194836306540cf80a1063a06c40db93db034e4f845cb8ccd190e087c0cd845b213106de050819f032a06840d8c1b1199106861099243036e48c206dca3506761ec4838813301b6494a0cac1a1033e028451a81948343067c050821927b6069c51a8b97190e332c0d08ccc8433028451a819f02e2084e9bb8c5b03a34ddc93c8c9082e305c464641b18a6e16f40e840a18142067c1099241227a4ddc9b5821504462dac67081b104323112111cc91186a0866062843b0159084e00080a1033e084c938907920be1ec4838853724a23382109c213074e337a109d2710f6a1da48738387067a065421d81bfa27a30fa0cad27101c34ddc67040a18142067c0d38cc88143067c050805f199102860cf8cd1033e084c62b833b00020284070829124f241dc91881b119c1038600a80e08143028414881bf16f102865c98c35043a065492a8c950f1206c40508c911c8e324a109c19f042503865c980e11921084e19d81f398ae337c9e78c8c83d744f461a41e98d961d920e8c31f038b15dc08441bd8ae206f20dfc21d187d067e0048000833b4a6c9ec8a46800300047a640d98dde03620cac4a3052a0ff20c4c3211e0a038e121843301c62c720b9c431216e147419e4159872e12d422283670ebe0dfa000c0011e020f847ec41318ae240d40de40d9852a128c06c40ff842a0af2000c0011e9903f62068733039100462dd86ba8003393c65e80ff01fa00440008f011f660564098806482b315cc12840ff81fa0044780800102b203fc930824522da06cc90e8065021a06241a7857324c209148b681b3243a019417792831f1a05cc38d872d031a07140c98d59073629ca0c4d16d24c20bbc94181db010e07d458b911a82b303f429f8f0100020d3c9308245007a3ecc2b991d3051e0a340a28f8d1faa2d8c20d821f16aa495492d81950fb61c3413885d281fb00440008f0101fa03fc2558131a7b63efa07fc0011f6503f60008f0100223ecc07f813102b201942ba857301fa3e34399851902e71e1c9a081c90622040424e8499081207a46ac8419163903f62b98f8d1f923f5410f841b072a493c7eb87250efe03f20acc4a1095d04c67c681d100ca3f4c1c8847303260dac1c38a731ab103fe7808001002204c47d980ff036240447ea413183a203fa092c29d039103fe092806480233c0400080111802066c9ea8b7b043a08547d98f8d00d610648d38d5881fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0878cc8837306e4008800b1f8d06e60d880dd019a06e4008901d0ae600443da87bb20721cbc0df818f0326050c10a82111ef506fe0088f7b051615cc20d8011211212643f987be837300440aa41b1819a06dc78b801115c606c478641b780223caa0d8c49f213a3c9a0d4d3f50fe505b611881a5028504fe0058f9481bb004406e8ae3027e05b402380630a6a06a428c8b8b154640041a58fbe8353141c00885191716002c195841b1fc105b67f2812b0a322e2c985812b14f24bdc1a58fb2827f005400880dd027e2b8c0b68f9d002200547d5849f0256005483c85dd25ca05ce14994a682db04ac7cc413f9de63c5c78680470a0e3caa039c38d00e5037609f800b1ea2002c09f80cd1e923d1c5f38011071e037209fc0cd0022002c0b981a9027e11c4805413f80223edc09f838d03620a4c24f816d16de12543b541b180223f820d4c0cd001605cc0d48011035b11c47e341a98022106c0d4857301ba48e460441a980224e6c0bd911f0343043c6f5417b800e32e20b9cf051dfa004420d8efb02e648e45f2417380220b9c24f8f08827f11c461940cd802a002c79c800b002a3e4409f80151f12005400885f302c60a4c06680151f0d058e00a80111f2904fe00a8eec81072e2c827811280230044041880d053104f600581248107020c0058011002a031c190800702c232f2063c1251f663e3402385c3018d044e1c6918b20a5020e04187150021020e329800b020a00447da85c30642001c28c8b8b022632647a3833315460d242ea8082822700447da911f1bc2049c0f74109824632fa07ec321024632e207dc007030e3272039c6cb0f61004600882fa80bb001c8e24047871a018a013c1a3027d004e0c381a700410046013805d0b7614e44dc89bb046e07f40058047024a4aac0d4852d002206b41878012808f017429c800b1e02447c02381ee80bb009c00a814500ba002c03981251fae3efc1278f8d1f923f5407d844700be04f2078c187244101ce005802700ba1eec39780731f7e3f5c127907f05163f247ea87b10f4e106c30e909d0ce6173c24c866a80e700547768f930402463c3ab405d804e0a64005805d024a08a4955405d80e6002c14c8f0100ba147c0b040738532061c00a800b1e021ec482382991f1a3efc7d980731802147c1c6933d0656106c0918de480e73c0402ed11f008f043c6f04027804e05f44dd402781fa14d400a80f10aea0a64023831f004e2b6c1e28b850212197c1ff859f0b5616a40e983a3047e068c867404781e2002c02381251fae093c039906a808f049407e85350b7e1a4c089828b00ba011c1d785ab06323c0486986130aae476a089c6930b7e15d48dc829b0285011e07e853505d2044c17f8047027d03c614c800b01e2061c0b18fb50a6a447c0878de282c746cc8af4105802a3e32078c00b05323bf47828f0301e2061c77d40f1802a3bb42b5909d0942043c6d84073842a2712027c1a718a1005600a8035009e1e7c29d84c0809f013c00581850029013e0058073009e0c74263934880e7013c00580f100e615cc76e407380e603c4027853b00160c740918f49011e36fa078c04f00163d1a039c2b7009f0a6400a80f100e6013a078c299063a048c29d800b024a041488f80f11be1041629d8104824b4f547804105863a3bf477d808f010103c618281248103048c6d840738a1603c2027c53b009d017618382310225005618e8015008b058414c4021a23e4d2a00ac021002a10c4112906307e60e7c01080150a76418c0b18465034100560108105086200541ab91010a3a01ca00ac0210102041400a8173081e01ca00ac021002a0174218831d000a011458e405d886205ec1cf817300ba0cda0bdc39f0f2500560bd814500be00520d0c43103421e6c208835b0d5106861ab8393066d05ee010843122c904be0048ca08083002c6044021825e008200ac041034e0052020c187034e031415840218406194c0208ae300420c740bd900102ba47c40038c1702c233420bdc02115c6010418e817b1fd60cbc0038c0d02c233220bdcae30042010418e817b065e001c005819f867e32f20bdc31d20263f243c683a9000a336401281611bf2149c60f40719e9a32f40378fd8808301041ae86790c4201c41fb8a3880830c74020800482e30024780412f84062b8c0b8817b0a760c7409741259f6637840928f4c832b002c7ec416d893e2bd2097c123025e3c5c7b2911f1be104be18e81230a7604bc2698f0c825f14ec097816d1eb505ee9b9812f04cd05c6571831d200e3fdc7958f7b024a001c702812319c9008605f831d098e39cc01080bf063a048c6c6831d017e048c03284e31c5505be0a18acd07761dbc076416da23e37aa027c163009e48620b1c393009e51da0aac00b1f7504be29d84d2824b14ec58a411381fa26ba083cac7000103fe5658000811b0234000400d801a000207ec17b0455039e095800080c301840004033863a00ca070c53905c902fe05f8c6a80cf106403340cd893e1eba05fc0070002385a050d4ad22bd01c64e38071048101de3ce87a480d713b425d4001833e000463540678522035c9e2821080474ef471540218772114c2b88e60802718f42e54011804615e426d8383070a0f0493d4001833e32840cf80110002004c01093db067648ec3da87bb20721c24097815b02aa) (ReplayFast.packedGroup 6 0xc746f08d591fa60a44003803b0df21bb47eb8729231d010609e80388077300465e8fd30bc6424201cc00b0072447c6f040398026002c00391a31979008601080378ae20652010c00b004211c488f8de88043001c010800b00d50086182801380160044023801317ee352c010856d0ae63e3c7c3831f0df23e4c0038cab00f22e146e7849905220a9c8c740218026008488f8dce8043001c0878caa8027002c00980210ae62ff4003818717290086003911f172a043c5dd4013808e004c19085c306e6170c0038037007632fc8138b8b209e00e4010403b824e0bac003933d064203348138b8b209e035a01bc0070b8600dc3da851900421da45c580398e3e044c07e4037824e086c2e1933d1bd61ed428c87691716044a009c007006e0264009801101b61a94148828f051a06841c68039042a1eec28c89fb209a2b2483586bd171613742628247029a0c9c4e983d908ee065c0878b2d165e1d2a01cc0110286064c8af8ac901ee356a01bc047006e001c0208124806f001c0df8291006e061c027403785220a2c00880db01ba034412787b320d61f7410a80710286064c0d087bb0d9a00dc28c904f17160e344fd8aa320a62b2401d803907ce137423b84c51a26450206ed2e909321464827878720a63ebc5c38d5281a33f146af80d11f71036e003937302f6034461c40998ada3ed40c38cbe808f011c005847101d215cc003933d198a049c6f4404781b6471c06d800b00222ffc6048baf0526001c20e8b95038e061c5dd8bfd004a011c591809881b7036c00584711f29036e00880db001611c4074838d01b903a67dd8187274d03762b9847114ba358206dc00b0359036651a85c301b61012066c1091bc5027601484b502de19247cb82c101d90206210923c80e31a9c3558b67049e1802023c2150422423439684990dbe027407780ed058604541514041830e32f2008c01100160412008c047008200441908161056d00460238041002201c40058f5517ce36fc0038c9905d610d47a34071808e010409382b6808f010419080110102011c0b0800b00e1011e00880cd01b22b8c28e80810082002c7d98519008e2e2c8278113181201bc4cf8b95024e2eea06cc01100820334005939b010203740208011223e03a409386f101b103a60038011198a03ac66140dd864200148a380e901b90206040800b00820c840b092208103033402083210022002c7848bd91df60e344cf8081244103763ec9146819b017c02080cd002a051422285350a3a061c19080c5000a1bec266813902f2029c755830704be27cc23289b0819b002c06e8011030e069c06640dd801603c206cd07f1bcd035e6d88deb02262eea066c0210ae24e9a045c3210b82022a04ac5c108ce1862039c3a920ad01ae2388cc480cf0ea41d58f8e8087142c27381dc8083010c02080fb0082010c0088067030e001c2388cd680cf01040c393950087019c11b89b900820c7c00280290085019e00880150ca6019c0358571027d01ae00a806700d601040c3944e80d7019c3298041063e004400a8187000a00a434b9079207606ec65b80d9189d019e32980670ae200440ca40678082194c0338187063e0044002802920f21eec3c286bd00d6106c0038ca915fe3132035cf83194a11bc6e440678082061c18f8011002a017c00280c50052019c903844710a6142c21e845480cf41e40038ced01b2316a020c0731eca0254039801100ce26e40208ae30a7205b40c9911f0f761af40c7806b0ffd025678b80738022019c4dc804115c614e40b6819301ae1eec35e818f0f7a01ae03581a8808301041328067002201049bf89b9032601cc23e80cc80e70044020937f012a019c4dc8193046e00545ee80731de10336008804126fe025403389b9032608dc00a8fa100e63072020c09501ae019c4dc81930082127c06e8099019a002c5f340cd8ae626e40c98237019903760208067012a035c4dc8193002a02648e4404180ce025406b801101ba01042b989b9032608dc03940dd8016058a06bc09500ce06dc11b80f4819b0dbc1c681e8813315cc23e4095812a019c4dc8193013215c4003913319361eec35e86bf034102660338539012a00447b18007199e043c6f58ae3223d02560058efa80cf06c400880dd019a2b8c033813b0a3e00b400a80910f76025435e81551eca41e43fb86ef0a3e0a4c0378a130b0e02641258247036a129406b87a10c9d05567b58df70522429c0b08cd68277147c7ab8fe900de05846634067836200440668ae301ba0554033851b002204ac00a9079012a1fdc09d849f0f1a0e943de903b205e194484e81b32152405a09dd0790f0a40745568e0480cf06c40aa8011019a2b8c06e802d0256005483c87bb0f6a1fdc35e8769012a374434b818f06e241340c883d7036a1c8432780671e8902560e8823102760252033d07920be1bbc6e88dd900ce42220aac1b10022033428f80dd02aa3ff47af806f02c233320aac011019a2b8c83c878501ba06c40dc80150836055457f8deb03a208c40d48f5b093205ca0e8ca471026123c21e41b98a3e004400a8f3b1f3601bc0b08cac819b06e40668f64837306c40dc82930ae206fe83c87bb20be1af459240958352025453940cd819a06c40dc81bf26e211c47bc41c78ae21e0a0dfcff3019a06c40dc841b0ae214643c38aff1bd6)) (q (ReplayFast.packedGroup 6 0x1402026c0b50176013404481170642051418e85290a3e0c3c16582d303064d6c2f894011522140c420414d822e1f340b840bb8642051418e8003017608fc0c19265002e0d6400d40bb8a52095c06481770c2a0eb400b817b023d02d608b8321063a14a428f8311062a021c05a814d03fa005c00d80c5047202ec55d414d816a021c18a8311029a045c0d0819702fe065400d41a1864214a428f831f0a16032c23180310c5612ec42985ef035208e20cbc0870006015402880b5062a0c4408b8321063a14a428f80f90032031411c843f0db217c205ac087029a045c18e85290006149418f819703fa05fc10280550736143428883eb07e6491c2cd80190d42184c05a8610832f0c440438017062a031411d8173863a0c8422180bf02e60c74190800b0685065618e8003063e082402a83f90735053618e8003063e065404381f503ee006c0a68054832b0c840a281d4831f0c74001808703ea006c07c805482f70c54190831d04fa2d1440992a282ef0c7414282870c6218bc2804175850a0a1c27a41739afa23e20b8c31f0642130c0c5816fa86624c20b6c18b063e0c8426184a112620564378416591fe229409688c482c709e413b84f482b3008c97f415586420c7c0ef8c7711b505361f9839a827f34547418e811cfe3a2409f8e8a828b147c88e80608283008c819409b9d7a026a09fc41d08f104ee01187b081ff008c28c40fd8046052a079c193216903be0088c7901de05ac0118c99002231e40518ca7002628d464b8ca90b7a14e464f907906961fdc54384191502505420980e109324d4c26f8ca281df008c009801118f2028c51a85bd0a7203bc62e8c5f189e31440798c5520f20d2c3fb8a8708322a04a0a841301c212649a984df18b103ce008816b18f103be01180130a7203bc88f8c9481df008c0088c790a720a5483c905f0422085408a40a3894e447204eca351162056404e4081804627148d8821503261c8a02cc0230101004e08b8013000231e2009c013022e31e2009c0132239013e190879f146a0014077850d009e04a41cc921907f601640d280a30a124eb2051c23d0612047a02cd0e1152e109c02c404f81de143451a879f0e2a00ac25b804f21c20b0454b823d084a0b3c334404fa1be03f432486a3009e19a2009c53b014605a409485350256008c2e187bb0e5e323437d80131941028e85985390a36170c07f835506a603cc0ed816503f21b8485a801701464784202802a81ff05a485f85390a76170c0ab80ff25ba04ec092c9a5016a498a08bc011091104560b4814082130a4414a8f1481df26a4230811481c342fc75e823f04aa3af40b281568177122c21f406980d20002055c27f05060502012c025101a000204dc53921f208cc013409388c2082a023c0091d2100ee090822101dd00de09b806109ea005c05f87c5006a347447c8861110608840498d16804700ec0088037040600d4011403d92fa0c044184037806e194c01d4037806e00ee08b812500764f0c91881710012011a01dc567024a0c7c08b813f00020384400857b01ce0d940b4816b223a196c85990bf0e86055c39981090dc2091401e805f034e03fc36a813b047e02ec2b180b514aa283c22180cb013642d416882d3058a19b4333849906ee0dec34381fb007609044f685d107aa107c0a2840901561e043bf8fd71f1a1f7482386050c020ca4225844f0f461b243ae877b06a20ecc2a38a06828b3d940ff90451be102ae20487810fba02ac10b8fa881571dfc82380ab001248b2055c329154e0d0456a409b8ace085416182cf0cda126401d820f1eca4b9412684090efe1b6c823809b065234ec1a58d4080771cb43c3803b1f7e13947c6403b8e5a1e1c39387dd0ace00ec05584092036106c7d4403b971635ac004803a81c3045c09f8001024a04f4000816900520514859815706aa0a8495880e0828b4474000413f824a4f0c08b413d8dc24472092c117011a4cdc09292b90012490a09dd0b3039e05a495c81c9046242d40d181ae822f3a1c2b981131d6d04562e1831b0825044e757818701ed042634a8a16820b018470640d98016036207ed031232a438207dc0111c9a00d47e840f7801231e207ac52d0a0503c623882fa81df3a3c74a8d171d3e13ec74b40739d7e4cdc28c904f00e631ec6398c75056a3122039c12b00e60cc475b40eb98f200247574073a66e14648278eb700e61b9475840e9873a015206ec5191716294206dc4c3022e12ea06cc0110309035e64e8c99044e325a068c0450a72068c9aa8038819b0c7c29c81c480fb043c1be807c818f2b24264904c808b05e411640258a760362008c025008a017c0084045804a001c0c38ca0803f0b3400f40258ca60c3401280c70a3e0112063c2fb0ae6001c88f800b1bc2043c65e401f803e268204cc2930ae606fa03cc53502ee16d42d5868f0abd01c6005934c80d7002c9d3404fa1c21dbc56640478ae23f62020c2e9007308fc0d18174804b004417d402182fa1d848d8401180160044780401398ae30fc967933e8023080c008813d0071004600980070a3e004409192428023004c29d8011004a008201dccd9196226dc99f4039a67a0cd2012c4710a76147428c800b1716413c7d980c71812044c7ca40218a3e018c003800b000a009406d8caa8027002c00880130042010401c81a70ada) (q (ReplayFast.packedGroup 6 0x1f603680a5015a0c840a2818304ee035a01bc02f006201b405280ad0642051429281d5014e142c37a80cb00fa02fc18e801d1522190c1ba8036815b00bc018831d0006149418f80ad0b364a642d6839a815b01d40fb80cb031d029603e802f0062147c0018525014a021c0bf85ab0b6a006c2cd849106be18fc1be40a580da00bc0188321028a1494052859b05ee0752052c06d006216342d480a50196029e2928a4f0481029601885a900da163403e804d0642051418e8525063e0be45278abf01a6029406b80b9047e1c44934810108da121c0a5839b1a3a04dc4a888f910c2220c26a82a4814b01b481682f900fa02fc190814504be09ec13a80b704c600da03ec06d005e00c429280c5016a01d42cd85ab05f20314190814500fa00741b087110172097c13a8813157d01f619081450302033c11f871102060aea00cc0190ab2005a03ac321028a0bdc0ea8087134d01b61908145005e00c4292803d8dfe167a017c0310a4a01b403a80a7005e2ccc052402f80ea029c03e80cb005e00c201dc321063a03d40a58d1d026e23e401e853f0075029e03a806d006201341908145005a029c02d807b078e0efc06180ad08c60902061c31f0af60c845a386930986368441b80bda422263a056c07b063a14a429285990c321844058855515221dda053c07500da00c42928053014b293c01fc003063e0f2c42983f107d600fa029c003063e11a41a683cb07e20fac00c803f80a6499401f407d89ee01c4599885280eb0bb4087806d0062149418f8075149e0f2a03ac00307d60fb403a4073863a0c7c235406d86420514001831f05ea0bb403684f723fa519c1e5403180e600c418f81df09ee0f241f5810f13fd01ce0268321028a00c418f807d00e631e203ec321028a000c03e904280630314018409183be01ce0ec804b11b60024033c3cd1d6101260e18eb8806301341908145063e02b4039808700f631e4018801d02b6060c29f80490097012c75683ab1d61012e1d883a91d71012605f8049063e077c63c8091127e2174025838707be0c944b1806711ea09ac00480c280cf000c052929500ad012e4a6804b1396029a024c1d9063e077c63c831d1d4602f403388da80630c7c039807b009a0c840a28c79017e022418e834900920e6c01840498326012405380a9042a1064084403180e602240188087015a000c02b8103047e047412040db86420c7c0964073806202b41908145063a000c00c801700e6060c07c917480e7005c00180e900320d7c58b4031815a0c840a2831f0a22142c1e480730062006400b929b090a0d840c18b4f10a501ce0268321028a0c7c03d80bf01b6122c94d807281b70c840a28087015a036c288851f0e72007206dc321028a1244246801d003213f40438633030502b606d80ad04fa09d4321801c815b036c2858321028a02b40b6830902c9036e1908145015a05b406d814c82db410c0b18777062602e206dc321063a0a0406d8268829b02fc0268321028a0c7c0a6801d04fa204c039414d861205340c0827d16320596409811e829b0c5418e851f002e140404485b30ab904b62618da102c9042651d8ea081cb0f6c74940598642051418e8d1d026e110c47c814d044235dc0908e8f1d3a016468b40db863a0a14143863501b50366190831d01b1036e31b850081b334742218978806f0074190831d0a3e00dc221848b084500de00b8089009a0c840a2831d0a52147c2f78d1d006e23e444f812d117d035e0648315061201341908145063a02e4a4384f3090e120c08f8b5725362d140c0827d1a3a00ec47c404d809a0bea056c30903ad013606c804d06420c7c06d810f00ca062c056816d021205ba056c00b06423efa038c321028a13d43bb811b164e02e413193fa80bb0c840a280c509ea1ddc0678485290d0136026811700ba001c190831f1936326464e8ca901ca329a02ec007009a51e4011805d0642013483c878500e203140a2831f049e41fc835849b042a0d2440980ad003a019420c80cf0522111c203405d863a0172038c071000e329c0118321063a035c61b407180e202fa0a5c5290a3e02ec0cc40f586420c7421f40b58642051406280b5019e13cc1908145164e49a400c80ad010e4aca067d27d13e502d6062831d0a060074285848509164a6c429404d8642051418e8529009a0c1c184830b04b602d411d823913e6118c17c86130c52060c28140b5809a096c05a8321028a0134184830b019e060c18e85290a3e03d40a540cf809a0c1c08b80cf0d062dca067c04d04b602d60b98321063a14a406280ad0caa10f2026c0b5019e4a5402680b502e2052a0a6c25701920532067c04d016a033c0a5414786420c74001831f16e6144c16a927e819f14a40b88147047e095c0bb822f019e0eb408f819d088229ca0a3c31d00060c7c0818051028e015a0b8c0c50c2e08fc12b814d82ee0a22026c04d029a05c40a54071804601c20a5c02305f602fc038c14b00e105c618e831f148629cc0a3c089073502ee294851f0bde0b3c2f4404d809a02ec0a38469023d051e294814710a6142c27c87ac828f14a42b181468177064c05a81170642000c18f80bb047e0b441628a1d097603b205dc31d0a52095c06481770c2a118c280815b00462b4c05f404d816a0c74294804d047e095c06481770c2a0eb4231811f02f6) (ReplayFast.packedGroup 6 0x3464024808100c901ee064812b011a002c05d812b011a002c0658ecf1d6e02dc03d40cb80361c2410f8133001e002c095808d004d023e095808d00fa023a064c12b011a002c51a810b1d9e087c00d8709004e04ca063c16b0119030e00d80430d7a08540798036813302647ec40ab80a2369204dc0090025020619080e2808f011c0b58321008e05440088ed300223a1c0408e98808f0044063809f0136135c077804700224fe429c8011001202aa04dc09f0166026c00893890b7a030c0258ec6813728d406380110192135c077809b1d41032629c8011146a134475340c78a7204a42688011024e03aa061ce8104de2f4205fc00f179902f69df8f008177003c5e74097849e025a035c00f00d50136250804c817300749c440b7801e4e2205ac415082e10b49454039871a2e2c8278aa3068200e204ec4450139008629a80208127142c0494079862a01e2037c06f05f5016e02d82fa8007000c0d540a381460002035c11700d501a607080688167004475b40b186420512017c291005d02b60528e7e815701446cf40a996ba04ea053c0111d5d016610f8058814b28d47674097843a010a048c1930281023e75491671cfd022607f904f0eb629ec5a88499070e0ce41a491cf22b1021e20d80448047008c21b407d8046037203dc023018d01d6011905c80e7008c39140718046023a036c023012d019e011927880bb008c5b0405b8046053a02cc023057d015e011813480ab008c9d8405380464e72028c023223d0136011909c8097008c57e404980464ad2022c0231591010e011906a8083008c836403f804641e201ec0230f6900ee0118b288073008c1b6403780460632018c02320c100be0118190804f5104743401f8046161200ec0030219006e01187ba8033008c37140178012135c63c400f82c2000e28f831d0642051400b812b0022000c184826102f202ac8d08a97008a2a5427a84431a3a0a040b388df10c2227c4c081e50902057c8fc870e8007147c00b80110642051418e8003003200740688027034600e4017801b02fa050c15682310bca0b3431c84431a3a014446f892b117e260400782dd03c64d14430401d8032149400b80110642051418e831f05b2046463c8111023a0bd417882f9003a27cc01f859f0096055446d89751222259c09f85fd03823b5200ecc790642149418f8b330166521c2cf846d090e012c4b78975122221742fc854c8033006408c801b802e147c0d18039003e050a00cc01700220c840a2831f18f2006400d81df03b2012c0aa88db0092019c3ba8e8d03823b5a00dc019002e0c84294851f063e006c01880d1004e00bc0be801d008612ea018c5290a4a0c7c12d869b0c32167c2cc82db055100be00b851f034629bc01c401d8036006400b80110642051428f8003063e007406881a30072050c11882cd00b90076294852504b61a6c30c859f0222014a00dc0170642051428f801c803314a4292801b0d260064018802f0cdd006600d8693002e147c292831f003209b42cf92e913920f2c16482db143200e200dc0170642051400d40318a3e005c19081450bca0102017c51f002e0c840a2801b003200762f282f50071006e18f8011012231e200cc525063e1a4c136859f09d20f2a00bc321028a1494018802f0076016c01e80370062005c34c80190112351a00cc0370036095c01b8031003605dc00c801d002e1a642948b530c29006e00c801d002e021c01880370d321a6c001823f0036035408186170152435c2208056803700dc018869b002e021c11f8019003a022434c831d0006006c09b805908820ed454880ba803700dc018869b002e021c11f8019003a0224292802f00aa166c349803b00b602fc0268321028a0c74001831f003601cc02b82d30b6e0d845b980f51a3a23e44b181210752039200dc101283a036a00cc017010e02240188525005e01542cd80370d321a4c34d804d0642051418e8003063e00640c08557047e12ec1cd801b00b201b4080941d1b42051c06c406d864214a428f8003063e015c9ad8a4d00bb03640768da080b3422c535401b8006040c30b82ab00ad00660188525005e01542cd80370d3600ec02d80bf06420514026852913fa09dc142827d0c2a2afc0bd881300b1005e0188525005e01542cd80370642051418e852900360fe402e8019002e0d8c54889fd090a09dc30a401b8062149401780550b3600dc34d8321028a0c74001831f2626168c00d823f030649942d4839a80bb00c4292802f00aa166c01b86990926198a02ac031006e1a6434d803b00b60c840a2800303aa07dc0fa8075010e006c02a8493062d00ee01b802f006201341908145063e00b463c807b2086043c02e869300764b046d0883680bb00c40179043039601ec19081450a4a165c02e8163016213d400c818280bb1494018802f0b2e01ec01b8321028a14a430c8613016605d42aa89fd09e900ee18f857b06421a4c2c692c11b4202f201bc031005e00dc82181d303961494038811b0196032411f863b0076165c1fa8240807700dc018802f208601c406480cb00f60174058811b021e016c2bd804d064205142c6902d0076177c12081d3039608fc33d863b06420c74294851f063e0fcc25e843f22860e2417f85f0806f01b417c807d00da0294056802f00620c840a2852503aa166c01b80892091)))) (q (q (ReplayFast.packedGroup 6 0x106401280211869009600f80050006002402a801925723c9c0b489bb15a2000c002801f002a30d4698818703e24f2a011c16925623ca2010c00719c1007e0008015003e389c778853b00223a147708115042a000c5408169008600241228c8902a60734019401f9de6000400a801f0a76005c082401f8006007c008802100f603da010c07b003e00440c383051d6e01c46cd401f8002000c00a800b8016041200ac003000204ac030800b0029005e0058002802b005475b8003063e00242638020802b00540008ebe802b0d9409580030012056415980208007005c00180151c9d000e00f8f010006052401140038006005c078806a8007000c00b4023800200540308bd117b22f0c01a808e802b0054053401f85fa005a00dc00100c2449c12290b30366030a00bceaf002b000403090b3224e06cc1228f011e9a00040618060802700047b240078a7202ba002c0011e2d000e003800f19090006001829900020014757400d81563a62002c00101ee000e00180110982001400080bc800b0014001800f07c500160028003006a00040068fab1fb2006c09381e6801b04c417d4005800628d400a8d7d001e0bec008800501fa01fa002c2fb006a0014039901c800b016417d400380023a64000800d06ca003c0018e17004e3a1c0938065000a081c052400d80020122001c00f0006049c002400380060c8429d8123000202ac743400580023abc5e98ea700363692001ce9900030104006816b000a003400080030e2a14ec2e18013027a42cc0b486d502ae1bec0924005801a0c840b0800100061c5429d85c3002605a409481570126140c09285008007003400980030cb644740b4851d02ae105c05a83688007007c0068001064200140018023002e4ae401540238006000400690bf257203140834003801a004c33e8129031600340008069034a008c00190b480470694118810305ad007e25a84ad00024f0c75e811e802f00341908a89000242fc009812309a2196c0b481070a3a04940ab4003801a4474001800d0272055a001c00d002650940008259003e147429d8139024a005c81b800325b9007e88e800c802f142c2329262802700042de80cd008d00060098029018e0002009c0130082004c000816b0019004e7808fd30642004c0168eaf000e067a009ceaf00220282000c0171e02005c0008a351e9a3f540098eaf002201647274013802e3d3400083210082003429d80511bc202740918fb300460262000c001002e3d32000c0171e02005c00983210002058407f8f8d18020f847ec85c3101a020c7d94013802e3abc00b8011030a004400080170026007c02d8084803f0044783801f1c45004e09386f10062091408c811b0d420252000c017004a012c780803d2072004c08b81c1005e3abc2e1832100023e346f0871f15123ecc1378c008097005c7e94025802e00947818fdf197e0f840378eb0804b005c7808fd907de32f2011c025000214ec020804e802f008c04d80290082008c02e804b002e018c65881c107620f4a031c0290046196c0004023804601ec0144023802e3cfc00b804b005202340118291024e375202ec05d00163b3202ecf7700960174046853b064201440048cdf024637fa02ec0171f49012e02580c100ba002429d801106423c947438c8d02464f0c6db8f0d09b20224795405d802e3bca025c0171e3e012c095808c8097012c00580ac80973bcc743815d002a02a46974023a61e00c2010c0e718f1005e0108321002e2f7c0b08606802f008402580170642008c5f68161025d008e025802106420104011816100c64472011c3210012337c0098ce3173a339402f8a8905261a24664802318ad005e008801717a5012e04680298016020474c402180960234025802100363db46e28f7700ba00a409e405d864650e406f8f5a8097002c0108e9880930bac75b402180360124025864100ba00440108da480bb030401e9039037a4efa025c0490036012c0f3404980360234024804b1b6e381403e85c304de37aa025c04b024e026a025c0ff001200e467282eb1fed012607f803900923c3400482eb19190126149873b00ea0854079402180223b4c743804900223a1c0108ec70096284c1c3838d048a3adc01480768043004474382931d0e00b401080748037017400d807900163b4c2e1807d04de3ada02ec0790116170c02e829100fa025a02ec08b00fa017404585c300f2025e1378f5a80bb017403c408b80f2006c06987bd00ba3dea03ec80d013501e600d8f2b0012004c406807d1e19006e21a801a8043064c01391b11c2d006e00d82fb1eb63a6400493c31941006e04b801b07c200440168eb7009215dc05180b7011601e401040b780223b1c0258009070e2b6c63c40a38a720142024c0111d9a01241f78c788037025c046800b0036385a04bcf0d012e02349df409780223a1c00493c31919007e01f905f049e41ec04b801f0de20624694405b81e23f8c02d80fa811f03c460440859c1e395c8ff8e5480830214051401b85260104767801b0e761af40048215043a06f463c800f174e10cc8d34081809203da03dc65b0119012603d800b1d4e002c190804901823a1c29d8123015501ee19081610016061c75b80ff00722f5405b91788093061c005812b011a3adc064803d2072032c767807b00fa023c73f821d0336) (ReplayFast.packedGroup 3 0x4f82006c0071e7e006c0024007800e002c0088ea6800f002c0038005007e417c01e9039002202cc007800d0032005c01d40198022069c6d240178a723b3c00c8002801b004474c40078016003c00380111a3e015400140078016003c008800d003a02e404380451d9e1064003400d8016003c00880171d9e14e400280110019005e0058011009a3692007c00100223afa005c001002e018470b40058002000c00a800b00220014001801f001e3adc07f8009007202fc63c400f800a0044089400582d60084007805f01fe008c002800308a21e1c3ad801f0012102c6458057190d00860018005003e0064004805300aa)) (q (ReplayFast.packedGroup 2 0x27c00280010006006c12680531ec9003e002801b001e0c7c02f842a801f4adc002816b002642cc0d9800f003a005c00c80911371006601f878500322ab47bc40199b92372c0368002802f00147ac8f61007a40e401b819313723d7c3a480028027003c00e8013000200140338df0801f42cc0b480b1068e) (q (ReplayFast.packedGroup 1 0xc14000800b000a01ec00380b302b2002c002807b00223692000c00100160044002807b1d7d001e0058011000a01ec07584cb000b001c005800d001e) (ReplayFast.packedGroup 0 0x54001800b000a01ec008800918f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35069 : (runProg 6 (evenMask 217) (s35069,get4 s35069 0) p35069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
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
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h73 h75 h79 h85 h89 h99 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have good : Claims4 f s35069 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R (R Z7818 u54 54) u118 118),(R u65 Z29 65)⟩,⟨(R u96 Z1242 96),Z5374,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R (R (R Z7004 u54 54) u99 99) u118 118),Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7480 u54 54) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z385 68),Z4162,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1452 96),Z5686,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3207 u110 110),(R (R Z7569 u85 85) u99 99),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z705,Z4454,Z705,Z705⟩,⟨(R u32 Z1638 32),Z6032,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2463 48),Z7201,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3489,(R (R (R (R Z7655 u54 54) u85 85) u99 99) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1035 68),Z4664,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1920,(R (R Z6676 u54 54) u118 118),Z1920,Z1920⟩,⟨Z2797,Z7288,Z2797,Z2797⟩,⟨Z3699,(R Z7730 u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,Z7851,(R u65 Z225 65)⟩,⟨Z1317,Z5437,Z1317,Z1317⟩,⟨Z2156,Z7024,Z2156,Z2156⟩,⟨Z3074,(R Z7502 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z498,Z4290,Z498,Z498⟩,⟨(R (R Z1513 u85 85) u89 89),Z5750,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2313,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2313,Z2313⟩,⟨Z3261,(R Z7588 u99 99),Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4512,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6200 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z7223,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3533,(R Z7674 u85 85),Z3533,Z3533⟩⟩,⟨⟨(R Z1121 u54 54),Z4732,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6899,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2862 u54 54),Z7415,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3756,Z7753,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z277,Z4052,Z277,Z277⟩,⟨(R Z1358 u89 89),Z5487,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2185 u110 110),Z7049,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3105,(R Z7521 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4346,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1535 32),Z5788,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u110 110),(R Z7142 u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u66 66),Z4562,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u3 Z1772 3),(R (R Z6432 u54 54) u118 118),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2645,(R Z7242 u89 89),Z2645,Z2645⟩,⟨Z3614,(R Z7693 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1164,Z4902,Z1164,Z1164⟩,⟨Z2017,(R Z6947 u85 85),Z2017,Z2017⟩,⟨(R u113 Z2933 113),(R Z7437 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3821,(R Z7778 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4096,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1413,Z5579,Z1413,Z1413⟩,⟨(R u75 Z2219 75),Z7082,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3145,Z7545,Z3145,Z3145⟩⟩,⟨⟨Z652,Z4398,Z652,Z652⟩,⟨(R u32 Z1577 32),Z5842,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),(R (R Z7164 u54 54) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,(R (R Z7636 u85 85) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R Z1014 u4 4),Z4622,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1864 68),(R Z6580 u99 99),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2678 u115 115),(R Z7264 u99 99),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3658,(R Z7710 u89 89),Z3658,Z3658⟩⟩,⟨⟨Z1201,Z5089,Z1201,Z1201⟩,⟨(R u48 Z2044 48),(R Z6978 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2986,(R (R (R Z7456 u54 54) u99 99) u118 118),Z2986,Z2986⟩,⟨Z3855,(R Z7795 u99 99),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3880,Z7829,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1250,Z5393,Z1250,Z1250⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7008 u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z7485,Z3031,Z3031⟩⟩,⟨⟨(R u68 Z392 68),Z4178,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1463,Z5704,Z1463,Z1463⟩,⟨(R u112 Z2275 112),(R Z7111 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,(R Z7574 u85 85),Z3222,Z3222⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4470,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u96 Z1644 96),(R Z6067 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z7205,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,(R (R Z7659 u85 85) u99 99),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4686,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1925,Z6696,Z1925,Z1925⟩,⟨Z2815,(R Z7400 u89 89),Z2815,Z2815⟩,⟨Z3706,(R Z7734 u99 99),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1333,Z5442,Z1333,Z1333⟩,⟨Z2164,(R (R Z7029 u54 54) u118 118),Z2164,Z2164⟩,⟨Z3080,(R Z7506 u85 85),Z3080,Z3080⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4302,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5764,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2318,(R Z7127 u89 89),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7593,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4526,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6224,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2518 113),(R (R Z7229 u85 85) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3557,(R (R (R Z7680 u54 54) u85 85) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4740,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1990,(R Z6905 u85 85),Z1990,Z1990⟩,⟨Z2872,Z7421,Z2872,Z2872⟩,⟨Z3761,(R (R Z7761 u54 54) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z287,Z4066,Z287,Z287⟩,⟨Z1364,Z5507,Z1364,Z1364⟩,⟨Z2191,Z7069,Z2191,Z2191⟩,⟨Z3115,(R Z7531 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4358,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1549 96),Z5810,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R (R Z7147 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3340,Z7619,Z3340,Z3340⟩⟩,⟨⟨(R u3 Z942 3),Z4582,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1818,(R Z6464 u85 85),Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7247 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3618,(R (R Z7698 u89 89) u99 99),Z3618,Z3618⟩⟩,⟨⟨Z1181,Z4910,Z1181,Z1181⟩,⟨(R Z2024 u99 99),Z6956,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2959,(R Z7441 u89 89),Z2959,Z2959⟩,⟨Z3827,(R (R (R Z7782 u54 54) u99 99) u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z336,Z4106,Z336,Z336⟩,⟨(R u32 Z1420 32),Z5585,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2234 75),Z7089,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3154,Z7551,Z3154,Z3154⟩⟩,⟨⟨(R u79 Z659 79),Z4418,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 Z1600 96),Z5862,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z7168,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R (R Z7641 u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u68 Z1018 68),Z4630,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1874,(R Z6596 u99 99),Z1874,Z1874⟩,⟨(R u49 Z2692 49),Z7271,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3665,(R Z7715 u89 89),Z3665,Z3665⟩⟩,⟨⟨(R u32 Z1210 32),Z5137,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z6984 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2993,(R Z7460 u99 99),Z2993,Z2993⟩,⟨Z3860,Z7802,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3884,(R (R Z7834 u54 54) u118 118),(R u68 Z185 68)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5418,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u73 73),Z7014,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3046 u115 115),Z7493,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨Z1483,Z5724,Z1483,Z1483⟩,⟨(R u112 Z2285 112),(R Z7115 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3236,(R (R Z7579 u89 89) u99 99),Z3236,Z3236⟩⟩,⟨⟨(R u79 (R u75 Z762 75) 79),Z4484,(R u79 (R u75 Z762 75) 79),(R u79 (R u75 Z762 75) 79)⟩,⟨(R u96 Z1649 96),Z6137,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),Z7211,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,(R Z7664 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4698,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1950 u54 54),Z6888,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2827,Z7405,Z2827,Z2827⟩,⟨Z3718,(R Z7738 u99 99),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z262,Z4024,Z262,Z262⟩,⟨Z1350,Z5468,Z1350,Z1350⟩,⟨Z2171,Z7034,Z2171,Z2171⟩,⟨Z3088,(R Z7510 u85 85),Z3088,Z3088⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4320,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u32 Z1521 32),Z5772,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R (R Z7132 u54 54) u118 118),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7601 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4536,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1752,Z6328,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R Z7234 u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3563,(R Z7684 u85 85),Z3563,Z3563⟩⟩,⟨⟨(R Z1147 u118 118),Z4747,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1996,Z6909,Z1996,Z1996⟩,⟨(R Z2888 u118 118),(R (R Z7425 u85 85) u99 99),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3765,(R Z7770 u99 99),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4078,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1378,Z5540,Z1378,Z1378⟩,⟨Z2203,(R Z7073 u99 99),Z2203,Z2203⟩,⟨(R Z3131 u57 57),(R Z7535 u99 99),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u68 Z606 68),Z4374,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1559 96),Z5815,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R Z7153 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3393,(R (R Z7625 u54 54) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z967,Z4596,Z967,Z967⟩,⟨(R Z1843 u4 4),(R Z6480 u85 85),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2669,Z7255,Z2669,Z2669⟩,⟨Z3635,(R (R Z7702 u89 89) u99 99),Z3635,Z3635⟩⟩,⟨⟨Z1193,Z4915,Z1193,Z1193⟩,⟨(R Z2028 u99 99),(R Z6962 u99 99),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7445,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3831,(R Z7786 u99 99),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z353,Z4130,Z353,Z353⟩,⟨(R u32 Z1431 32),Z5607,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z7097,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,(R (R Z7559 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z676,Z4434,Z676,Z676⟩,⟨(R u96 (R u79 Z1604 79) 96),Z5869,(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R u112 Z2433 112),Z7188,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3447,(R Z7645 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u68 Z1023 68),Z4642,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6613,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2699 49),Z7276,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3671,(R Z7720 u89 89),Z3671,Z3671⟩⟩,⟨⟨(R u32 Z1219 32),Z5163,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6989 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2997,(R (R Z7469 u54 54) u118 118),Z2997,Z2997⟩,⟨Z3866,(R (R Z7808 u54 54) u118 118),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3976,(R (R Z7845 u54 54) u118 118),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1312,Z5433,Z1312,Z1312⟩,⟨Z2136,Z7018,Z2136,Z2136⟩,⟨(R Z3051 u115 115),Z7497,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z478,Z4278,Z478,Z478⟩,⟨Z1489,Z5743,Z1489,Z1489⟩,⟨Z2295,(R (R Z7119 u89 89) u99 99),Z2295,Z2295⟩,⟨Z3254,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3254,Z3254⟩⟩,⟨⟨(R u79 (R u75 Z767 75) 79),Z4498,(R u79 (R u75 Z767 75) 79),(R u79 (R u75 Z767 75) 79)⟩,⟨(R u96 Z1656 96),Z6156,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7217,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3522,(R Z7669 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z1100,Z4720,Z1100,Z1100⟩,⟨Z1963,Z6894,Z1963,Z1963⟩,⟨(R Z2835 u115 115),Z7410,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3733,(R (R Z7743 u54 54) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4034,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1354 u89 89),Z5479,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2178,(R Z7044 u99 99),Z2178,Z2178⟩,⟨Z3100,(R Z7515 u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4334,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5778,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,(R Z7137 u99 99),Z2341,Z2341⟩,⟨Z3322,Z7608,Z3322,Z3322⟩⟩,⟨⟨Z924,Z4550,Z924,Z924⟩,⟨(R Z1761 u66 66),(R Z6367 u99 99),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2557 113),(R Z7238 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,(R (R Z7688 u89 89) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z1159,Z4812,Z1159,Z1159⟩,⟨Z2002,(R Z6935 u89 89),Z2002,Z2002⟩,⟨(R u113 Z2921 113),(R Z7430 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3773,(R Z7774 u99 99),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4088,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u75 Z1403 75),Z5550,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2212 u11 11),Z7078,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3135,Z7539,Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z4390,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,⟨Z1572,Z5832,Z1572,Z1572⟩,⟨Z2401,(R (R Z7158 u54 54) u118 118),Z2401,Z2401⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4610,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1858,(R (R Z6552 u54 54) u118 118),Z1858,Z1858⟩,⟨Z2673,(R (R (R Z7260 u54 54) u99 99) u118 118),Z2673,Z2673⟩,⟨Z3644,(R Z7706 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R Z1197 u85 85),Z5001,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),(R (R Z6973 u85 85) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2978,Z7452,Z2978,Z2978⟩,⟨Z3848,(R (R (R Z7790 u54 54) u99 99) u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4146,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R (R Z7102 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3184 u54 54),Z7565,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z695,Z4444,Z695,Z695⟩,⟨(R u96 (R u79 Z1608 79) 96),Z5930,(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7195,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3455,(R Z7651 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z1029 68),Z4656,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1911,(R (R Z6656 u54 54) u118 118),Z1911,Z1911⟩,⟨(R u113 Z2724 113),Z7282,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3679,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3679,Z3679⟩⟩,⟨⟨(R u96 Z1235 96),Z5189,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R (R Z6996 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R (R Z7474 u54 54) u118 118),Z3006,Z3006⟩,⟨Z3871,Z7813,Z3871,Z3871⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3876,Z7819,(R u65 Z30 65)⟩,⟨(R u96 Z1244 96),Z5381,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,(R Z7005 u99 99),Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7481 u54 54) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z386 68),Z4164,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1456 96),Z5692,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z7108 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7570 u85 85),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z714,Z4458,Z714,Z714⟩,⟨(R u32 Z1640 32),Z6052,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2465 48),Z7202,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3491,(R (R Z7656 u85 85) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z1037,Z4666,Z1037,Z1037⟩,⟨Z1922,(R (R Z6680 u54 54) u118 118),Z1922,Z1922⟩,⟨Z2807,Z7290,Z2807,Z2807⟩,⟨Z3701,(R Z7731 u89 89),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3998,Z7852,(R u65 Z227 65)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨Z2158,Z7025,Z2158,Z2158⟩,⟨Z3075,(R (R Z7503 u85 85) u99 99),Z3075,Z3075⟩⟩,⟨⟨Z501,Z4294,Z501,Z501⟩,⟨(R (R Z1514 u85 85) u89 89),Z5751,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2314,(R Z7124 u89 89),Z2314,Z2314⟩,⟨Z3262,Z7589,Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4514,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z7224,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,(R Z7676 u85 85),Z3543,Z3543⟩⟩,⟨⟨Z1133,Z4733,Z1133,Z1133⟩,⟨(R (R Z1976 u110 110) u118 118),Z6900,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2864 u54 54),Z7416,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3758,(R (R Z7754 u54 54) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z281,Z4058,Z281,Z281⟩,⟨Z1359,Z5492,Z1359,Z1359⟩,⟨(R Z2187 u110 110),Z7050,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3108,Z7524,Z3108,Z3108⟩⟩,⟨⟨(R Z591 u4 4),Z4350,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1546 96),Z5797,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u110 110),(R Z7143 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩,⟨⟨(R Z934 u66 66),Z4566,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u3 Z1774 3),Z6440,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2646,(R (R (R Z7243 u54 54) u89 89) u118 118),Z2646,Z2646⟩,⟨Z3615,(R Z7695 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1167,Z4903,Z1167,Z1167⟩,⟨Z2018,(R Z6950 u99 99),Z2018,Z2018⟩,⟨(R u113 Z2936 113),(R Z7438 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3823,(R Z7779 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z329,Z4098,Z329,Z329⟩,⟨(R u32 Z1414 32),Z5581,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2225 75),(R Z7083 u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3147,Z7546,Z3147,Z3147⟩⟩,⟨⟨Z653,Z4406,Z653,Z653⟩,⟨(R u32 Z1579 32),Z5849,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R (R Z7165 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R Z1015 u4 4),Z4624,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1865 u99 99),(R (R (R Z6583 u54 54) u99 99) u118 118),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2679 u115 115),Z7265,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3660,(R Z7711 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1203 32),Z5091,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R Z6979 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R Z7457 u99 99),Z2988,Z2988⟩,⟨Z3856,(R Z7796 u99 99),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3881,Z7831,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1255,Z5394,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7009,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7488,Z3032,Z3032⟩⟩,⟨⟨Z395,Z4182,Z395,Z395⟩,⟨Z1466,Z5706,Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R Z7112 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3233,(R Z7576 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4474,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u96 Z1645 96),Z6080,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R Z7206 u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3500,(R Z7660 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R Z1064 u17 17),Z4690,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1929,Z6708,Z1929,Z1929⟩,⟨Z2821,(R Z7402 u99 99),Z2821,Z2821⟩,⟨Z3708,(R Z7735 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4014,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1347,Z5453,Z1347,Z1347⟩,⟨Z2165,(R (R Z7030 u54 54) u118 118),Z2165,Z2165⟩,⟨Z3081,(R (R (R Z7507 u54 54) u85 85) u118 118),Z3081,Z3081⟩⟩,⟨⟨(R Z508 u73 73),Z4306,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5765,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2319,(R Z7128 u99 99),Z2319,Z2319⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7594,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z883,Z4528,Z883,Z883⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6304 u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2519 113),(R Z7230 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,(R (R (R Z7681 u54 54) u85 85) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4742,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1993,(R Z6906 u89 89),Z1993,Z1993⟩,⟨Z2873,Z7422,Z2873,Z2873⟩,⟨Z3762,(R (R Z7762 u54 54) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z288,Z4068,Z288,Z288⟩,⟨Z1371,Z5508,Z1371,Z1371⟩,⟨Z2192,(R Z7070 u85 85),Z2192,Z2192⟩,⟨Z3121,(R Z7532 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4362,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1556 96),Z5811,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z7148,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7621,Z3372,Z3372⟩⟩,⟨⟨(R u3 Z944 3),Z4590,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1821,(R Z6472 u85 85),Z1821,Z1821⟩,⟨Z2665,(R Z7248 u99 99),Z2665,Z2665⟩,⟨Z3619,(R (R Z7699 u89 89) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z1184,Z4911,Z1184,Z1184⟩,⟨(R Z2025 u99 99),Z6957,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2962,(R Z7442 u89 89),Z2962,Z2962⟩,⟨Z3828,(R Z7783 u99 99),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4110,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1425 32),Z5586,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2236 u99 99),(R (R Z7090 u54 54) u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3155,(R (R Z7552 u54 54) u118 118),Z3155,Z3155⟩⟩,⟨⟨(R u79 Z660 79),Z4422,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R u79 Z1601 79) 96),Z5864,(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨(R u112 Z2430 112),Z7169,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R (R Z7642 u85 85) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1019,Z4634,Z1019,Z1019⟩,⟨Z1879,Z6608,Z1879,Z1879⟩,⟨(R u49 Z2693 49),(R (R Z7273 u54 54) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3666,(R Z7717 u89 89),Z3666,Z3666⟩⟩,⟨⟨(R u32 Z1215 32),Z5146,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R Z6985 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2994,(R (R Z7463 u54 54) u118 118),Z2994,Z2994⟩,⟨Z3861,(R (R Z7803 u54 54) u118 118),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3885,(R (R Z7836 u54 54) u118 118),(R u68 Z186 68)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5422,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u73 73),Z7015,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3047 u115 115),Z7494,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z471,Z4266,Z471,Z471⟩,⟨Z1484,Z5728,Z1484,Z1484⟩,⟨(R u112 Z2286 112),(R Z7116 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3248,(R Z7580 u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u79 (R u75 Z763 75) 79),Z4486,(R u79 (R u75 Z763 75) 79),(R u79 (R u75 Z763 75) 79)⟩,⟨(R u96 Z1651 96),Z6143,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),Z7212,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3517,(R Z7665 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z1095,Z4710,Z1095,Z1095⟩,⟨Z1951,(R Z6889 u85 85),Z1951,Z1951⟩,⟨Z2828,(R (R Z7406 u54 54) u118 118),Z2828,Z2828⟩,⟨Z3719,(R Z7739 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z263,Z4026,Z263,Z263⟩,⟨Z1351,Z5472,Z1351,Z1351⟩,⟨Z2172,Z7035,Z2172,Z2172⟩,⟨Z3092,(R Z7511 u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4322,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R u32 Z1522 32),Z5773,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2338,Z7133,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7603 u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4538,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1755,(R (R Z6332 u54 54) u118 118),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7235 u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3564,(R Z7685 u85 85),Z3564,Z3564⟩⟩,⟨⟨Z1148,Z4767,Z1148,Z1148⟩,⟨Z1998,Z6910,Z1998,Z1998⟩,⟨(R Z2890 u118 118),(R Z7426 u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3767,(R (R (R Z7771 u54 54) u99 99) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4080,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1385 u11 11),Z5541,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2206,Z7075,Z2206,Z2206⟩,⟨Z3132,(R Z7536 u99 99),Z3132,Z3132⟩⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5816,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z7154,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R (R Z7626 u54 54) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z984 u115 115),Z4598,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1844 u4 4),(R Z6484 u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2670,(R Z7257 u99 99),Z2670,Z2670⟩,⟨Z3639,(R (R Z7703 u89 89) u99 99),Z3639,Z3639⟩⟩,⟨⟨Z1194,Z4916,Z1194,Z1194⟩,⟨(R Z2029 u99 99),(R (R Z6966 u54 54) u118 118),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7446,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3832,(R (R (R Z7787 u54 54) u99 99) u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4134,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1432 32),Z5624,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R Z7098 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3180 u54 54),(R (R Z7560 u54 54) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z692,Z4438,Z692,Z692⟩,⟨(R u96 Z1605 96),Z5870,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z7190 u85 85),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3451,(R (R (R Z7647 u54 54) u85 85) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1025 68),Z4646,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1899,Z6624,Z1899,Z1899⟩,⟨(R u49 Z2700 49),Z7277,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3672,(R Z7721 u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1221 32),Z5164,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6990 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2998,Z7470,Z2998,Z2998⟩,⟨Z3868,(R (R Z7809 u54 54) u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3978,(R (R Z7846 u54 54) u118 118),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1314,Z5434,Z1314,Z1314⟩,⟨Z2144,Z7020,Z2144,Z2144⟩,⟨Z3052,Z7498,Z3052,Z3052⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4282,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1490,Z5744,Z1490,Z1490⟩,⟨Z2301,(R Z7120 u89 89),Z2301,Z2301⟩,⟨Z3255,(R Z7584 u89 89),Z3255,Z3255⟩⟩,⟨⟨(R u79 (R u75 Z768 75) 79),Z4502,(R u79 (R u75 Z768 75) 79),(R u79 (R u75 Z768 75) 79)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6160,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u113 Z2507 113),Z7219,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,(R Z7670 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z1101,Z4722,Z1101,Z1101⟩,⟨(R (R Z1971 u110 110) u118 118),Z6895,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2836 u115 115),(R Z7411 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3735,Z7747,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4038,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1355 u89 89),Z5480,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2182,Z7045,Z2182,Z2182⟩,⟨Z3101,(R Z7516 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z565,Z4338,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5785,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2342 u110 110),(R Z7138 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3326,Z7610,Z3326,Z3326⟩⟩,⟨⟨Z927,Z4554,Z927,Z927⟩,⟨(R Z1762 u66 66),(R (R Z6384 u54 54) u118 118),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2558 113),(R (R Z7239 u89 89) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,(R Z7689 u89 89),Z3591,Z3591⟩⟩,⟨⟨Z1160,Z4848,Z1160,Z1160⟩,⟨Z2006,(R Z6937 u99 99),Z2006,Z2006⟩,⟨(R u113 Z2924 113),(R Z7433 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3774,(R Z7775 u99 99),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z300,Z4090,Z300,Z300⟩,⟨(R u75 Z1405 75),Z5563,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2213 u11 11),Z7079,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3137,(R (R Z7541 u54 54) u118 118),Z3137,Z3137⟩⟩,⟨⟨(R u79 Z646 79),Z4392,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1573 32),Z5833,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z7159,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3412,(R (R Z7633 u85 85) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z989,Z4614,Z989,Z989⟩,⟨(R u68 Z1859 68),Z6564,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2675 u115 115),(R Z7261 u99 99),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3649,(R (R (R Z7707 u54 54) u89 89) u118 118),Z3649,Z3649⟩⟩,⟨⟨(R Z1198 u85 85),Z5028,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),(R Z6974 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2983,(R Z7453 u99 99),Z2983,Z2983⟩,⟨Z3849,(R Z7791 u99 99),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u68 Z380 68),Z4150,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1446 96),Z5662,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z7103,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3191,Z7566,Z3191,Z3191⟩⟩,⟨⟨Z697,Z4446,Z697,Z697⟩,⟨(R u32 Z1629 32),(R (R Z5934 u54 54) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),(R (R Z7197 u54 54) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,(R (R Z7652 u85 85) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z1030,Z4658,Z1030,Z1030⟩,⟨Z1912,Z6664,Z1912,Z1912⟩,⟨Z2787,(R (R Z7283 u54 54) u118 118),Z2787,Z2787⟩,⟨Z3680,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u96 Z1236 96),Z5192,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6999,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,Z7475,Z3009,Z3009⟩,⟨Z3872,Z7814,Z3872,Z3872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3877,(R (R Z7824 u54 54) u118 118),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u96 Z1245 96),Z5389,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7006 u99 99),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7482 u54 54) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z389,Z4166,Z389,Z389⟩,⟨(R u96 Z1457 96),Z5695,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R (R Z7109 u85 85) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7571 u85 85),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R Z718 u80 80),Z4462,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u32 Z1642 32),Z6063,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R Z7203 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3493,(R (R Z7657 u85 85) u99 99),Z3493,Z3493⟩⟩,⟨⟨Z1044,Z4678,Z1044,Z1044⟩,⟨Z1923,(R (R Z6684 u54 54) u118 118),Z1923,Z1923⟩,⟨(R Z2810 u51 51),Z7291,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3703,(R Z7732 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4002,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1329,Z5439,Z1329,Z1329⟩,⟨Z2159,(R (R Z7027 u54 54) u118 118),Z2159,Z2159⟩,⟨Z3077,(R Z7504 u85 85),Z3077,Z3077⟩⟩,⟨⟨Z504,Z4296,Z504,Z504⟩,⟨(R Z1515 u89 89),Z5752,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2315,(R Z7125 u89 89),Z2315,Z2315⟩,⟨Z3264,Z7590,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4518,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,Z6212,Z1723,Z1723⟩,⟨(R u113 Z2516 113),(R (R Z7227 u85 85) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,(R (R (R Z7678 u54 54) u85 85) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z1138,Z4736,Z1138,Z1138⟩,⟨Z1977,Z6903,Z1977,Z1977⟩,⟨Z2865,(R (R Z7418 u54 54) u118 118),Z2865,Z2865⟩,⟨Z3759,(R (R Z7759 u54 54) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z282,Z4062,Z282,Z282⟩,⟨Z1360,Z5499,Z1360,Z1360⟩,⟨(R Z2188 u110 110),Z7052,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3109,(R (R Z7526 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4352,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1547 96),Z5800,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z7144 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z7617,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4574,Z936,Z936⟩,⟨(R u3 Z1783 3),(R Z6456 u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2647,(R Z7244 u89 89),Z2647,Z2647⟩,⟨Z3616,(R Z7696 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z1173,Z4906,Z1173,Z1173⟩,⟨Z2019,Z6952,Z2019,Z2019⟩,⟨Z2946,(R (R (R Z7439 u54 54) u89 89) u118 118),Z2946,Z2946⟩,⟨Z3824,(R Z7780 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4102,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1418 32),Z5582,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2228 75),(R Z7084 u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3152,(R (R Z7547 u54 54) u118 118),Z3152,Z3152⟩⟩,⟨⟨Z654,Z4410,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5852,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R (R Z7166 u54 54) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,(R (R Z7639 u85 85) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z1016,Z4626,Z1016,Z1016⟩,⟨Z1871,(R (R (R Z6584 u54 54) u99 99) u118 118),Z1871,Z1871⟩,⟨Z2680,(R (R Z7267 u54 54) u118 118),Z2680,Z2680⟩,⟨Z3661,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u32 Z1206 32),Z5100,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R Z6981 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2989,(R Z7458 u99 99),Z2989,Z2989⟩,⟨Z3858,(R (R Z7798 u54 54) u118 118),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z3882,Z7832,(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5414,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,(R (R Z7011 u54 54) u118 118),Z2110,Z2110⟩,⟨Z3035,(R Z7489 u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u68 Z398 68),Z4254,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1471,Z5707,Z1471,Z1471⟩,⟨(R u112 Z2280 112),(R (R (R Z7113 u54 54) u85 85) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R Z7577 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4478,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u96 Z1647 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z7208,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,(R (R (R Z7662 u54 54) u85 85) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4694,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1931,Z6884,Z1931,Z1931⟩,⟨Z2822,Z7403,Z2822,Z2822⟩,⟨Z3710,(R (R (R Z7736 u54 54) u99 99) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,⟨Z1348,Z5459,Z1348,Z1348⟩,⟨Z2166,Z7032,Z2166,Z2166⟩,⟨Z3086,(R Z7508 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4314,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1519,Z5767,Z1519,Z1519⟩,⟨Z2332,Z7129,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7597 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨Z1749,(R Z6313 u99 99),Z1749,Z1749⟩,⟨(R u113 Z2520 113),(R Z7231 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3560,(R Z7682 u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4743,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1994,Z6907,Z1994,Z1994⟩,⟨Z2876,(R (R Z7423 u85 85) u89 89),Z2876,Z2876⟩,⟨Z3763,Z7768,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z289,Z4070,Z289,Z289⟩,⟨Z1373,Z5531,Z1373,Z1373⟩,⟨Z2200,(R Z7071 u89 89),Z2200,Z2200⟩,⟨(R Z3126 u57 57),(R Z7533 u99 99),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u75 Z601 75),Z4366,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1557 96),Z5812,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z7149,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3380,(R (R Z7623 u54 54) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u3 Z953 3),Z4592,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1824,(R (R (R Z6473 u54 54) u85 85) u118 118),Z1824,Z1824⟩,⟨Z2667,(R (R Z7252 u54 54) u118 118),Z2667,Z2667⟩,⟨Z3620,(R (R (R (R Z7700 u54 54) u89 89) u99 99) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z1191,Z4912,Z1191,Z1191⟩,⟨(R Z2026 u99 99),(R Z6959 u85 85),(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2965,(R Z7443 u89 89),Z2965,Z2965⟩,⟨Z3829,(R Z7784 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4114,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1426 32),Z5597,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z7091,Z2242,Z2242⟩,⟨Z3156,(R (R Z7557 u54 54) u118 118),Z3156,Z3156⟩⟩,⟨⟨(R Z669 u73 73),Z4426,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1602 96),Z5865,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 (R u79 Z2431 79) 112),Z7171,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3445,(R (R Z7643 u85 85) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u68 Z1021 68),Z4638,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6609 u54 54) u118 118),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2694 49),Z7274,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3668,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u32 Z1216 32),Z5158,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2995,Z7466,Z2995,Z2995⟩,⟨Z3862,Z7804,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3886,Z7837,(R u68 Z187 68)⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨(R Z2134 u73 73),Z7016,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3049 u115 115),Z7495,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z472,Z4270,Z472,Z472⟩,⟨Z1485,Z5731,Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R Z7117 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3251,(R Z7581 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u79 Z764 79),Z4490,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u96 Z1652 96),Z6148,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R Z7215 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,(R Z7666 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z1096,Z4714,Z1096,Z1096⟩,⟨Z1954,(R Z6892 u99 99),Z1954,Z1954⟩,⟨Z2833,Z7407,Z2833,Z2833⟩,⟨Z3721,(R Z7740 u99 99),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z267,Z4030,Z267,Z267⟩,⟨Z1352,Z5477,Z1352,Z1352⟩,⟨Z2176,(R Z7041 u85 85),Z2176,Z2176⟩,⟨Z3093,(R (R Z7513 u89 89) u99 99),Z3093,Z3093⟩⟩,⟨⟨(R u75 Z548 75),Z4326,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1523 32),Z5774,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2339,Z7135,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7605,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z920,Z4542,Z920,Z920⟩,⟨Z1759,Z6340,Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R Z7236 u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,(R Z7686 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z1149,Z4800,Z1149,Z1149⟩,⟨Z1999,(R (R Z6912 u54 54) u118 118),Z1999,Z1999⟩,⟨Z2891,(R Z7427 u85 85),Z2891,Z2891⟩,⟨Z3769,(R Z7772 u99 99),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u75 Z1394 75),Z5543,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2210,Z7076,Z2210,Z2210⟩,⟨Z3133,(R Z7537 u99 99),Z3133,Z3133⟩⟩,⟨⟨Z628,Z4382,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5817,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z7155,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z7628,Z3395,Z3395⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4602,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1856,(R Z6512 u89 89),Z1856,Z1856⟩,⟨Z2671,(R Z7258 u99 99),Z2671,Z2671⟩,⟨Z3641,(R (R Z7704 u89 89) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R Z1195 u85 85),Z4953,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2030,Z6967,Z2030,Z2030⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7448 u54 54) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3842,(R (R (R Z7788 u54 54) u99 99) u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z377,Z4138,Z377,Z377⟩,⟨(R u96 Z1440 96),Z5636,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z7099,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,Z7561,Z3181,Z3181⟩⟩,⟨⟨Z693,Z4440,Z693,Z693⟩,⟨(R u96 (R u79 Z1606 79) 96),Z5871,(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u112 Z2435 112),(R Z7191 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,(R Z7648 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u68 Z1027 68),Z4648,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1905,Z6632,Z1905,Z1905⟩,⟨(R u113 Z2718 113),Z7279,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3675,(R Z7722 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u96 Z1229 96),Z5173,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6991 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,Z7471,Z2999,Z2999⟩,⟨Z3869,(R (R Z7810 u54 54) u118 118),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3986,(R (R Z7847 u54 54) u118 118),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1315,Z5435,Z1315,Z1315⟩,⟨Z2145,Z7021,Z2145,Z2145⟩,⟨Z3054,Z7499,Z3054,Z3054⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4286,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1502,Z5746,Z1502,Z1502⟩,⟨Z2309,(R Z7121 u89 89),Z2309,Z2309⟩,⟨Z3258,(R Z7585 u89 89),Z3258,Z3258⟩⟩,⟨⟨(R u79 (R u75 Z769 75) 79),Z4506,(R u79 (R u75 Z769 75) 79),(R u79 (R u75 Z769 75) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6180,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z7220,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,(R Z7672 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z1103,Z4726,Z1103,Z1103⟩,⟨(R Z1972 u110 110),(R (R Z6896 u54 54) u118 118),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2838 u115 115),(R Z7412 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3739,(R (R Z7749 u54 54) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,⟨(R Z1356 u89 89),Z5483,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2183 u110 110),Z7046,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3103,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3103,Z3103⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4342,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1533 32),Z5786,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u110 110),(R (R (R Z7140 u54 54) u99 99) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3328,Z7611,Z3328,Z3328⟩⟩,⟨⟨(R Z930 u66 66),Z4556,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1763 u66 66),(R Z6404 u85 85),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2574 u118 118),(R Z7240 u89 89),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3596,(R Z7690 u89 89),Z3596,Z3596⟩⟩,⟨⟨Z1161,Z4875,Z1161,Z1161⟩,⟨Z2007,Z6939,Z2007,Z2007⟩,⟨(R u113 Z2927 113),(R Z7434 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3794,(R Z7776 u99 99),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4092,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u75 Z1406 75),Z5564,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2214 u11 11),Z7080,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3139,Z7542,Z3139,Z3139⟩⟩,⟨⟨(R u79 Z647 79),Z4394,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1574 32),Z5836,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),Z7161,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3417,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z993,Z4618,Z993,Z993⟩,⟨(R u68 Z1860 68),(R Z6569 u99 99),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2676 u115 115),(R Z7262 u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3654,(R Z7708 u89 89),Z3654,Z3654⟩⟩,⟨⟨Z1199,Z5053,Z1199,Z1199⟩,⟨(R u48 Z2039 48),(R Z6975 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,(R Z7454 u99 99),Z2984,Z2984⟩,⟨Z3852,(R Z7792 u99 99),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z382,Z4154,Z382,Z382⟩,⟨(R u96 Z1450 96),Z5671,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z7105,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7567 u85 85) u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z702,Z4450,Z702,Z702⟩,⟨(R u32 Z1633 32),Z5942,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2459 48),Z7199,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3458,(R (R Z7653 u85 85) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z1031 68),Z4660,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1918,Z6665,Z1918,Z1918⟩,⟨Z2795,(R (R Z7284 u54 54) u118 118),Z2795,Z2795⟩,⟨Z3684,(R Z7727 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R u96 Z1238 96),Z5314,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z7001 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z7478,Z3018,Z3018⟩,⟨Z3873,Z7816,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3878,(R (R Z7826 u54 54) u118 118),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1247 96),Z5390,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7007 u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3026,Z7484,Z3026,Z3026⟩⟩,⟨⟨(R u68 Z391 68),Z4174,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1458 96),Z5701,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R Z7110 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R (R Z7573 u54 54) u85 85) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4466,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u96 Z1643 96),(R Z6065 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),(R Z7204 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3495,(R (R Z7658 u85 85) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z1051,Z4682,Z1051,Z1051⟩,⟨Z1924,(R (R Z6688 u54 54) u118 118),Z1924,Z1924⟩,⟨(R Z2813 u51 51),(R Z7399 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3704,(R Z7733 u99 99),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4006,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5440,Z1330,Z1330⟩,⟨Z2162,(R (R Z7028 u54 54) u118 118),Z2162,Z2162⟩,⟨Z3078,(R Z7505 u85 85),Z3078,Z3078⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4298,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),Z5760,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2317,(R Z7126 u89 89),Z2317,Z2317⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7592 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4522,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6216 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2517 113),(R Z7228 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3555,(R (R (R Z7679 u54 54) u85 85) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R Z1142 u85 85),Z4737,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1989,Z6904,Z1989,Z1989⟩,⟨(R Z2866 u54 54),Z7419,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3760,(R (R Z7760 u54 54) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z283,Z4064,Z283,Z283⟩,⟨Z1362,Z5505,Z1362,Z1362⟩,⟨Z2189,Z7068,Z2189,Z2189⟩,⟨Z3114,Z7528,Z3114,Z3114⟩⟩,⟨⟨(R u75 Z594 75),Z4354,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1548 96),Z5801,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z7145,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R (R Z7618 u54 54) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4578,Z941,Z941⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6460 u85 85) u99 99),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2648,(R Z7245 u89 89),Z2648,Z2648⟩,⟨Z3617,(R (R Z7697 u89 89) u99 99),Z3617,Z3617⟩⟩,⟨⟨Z1180,Z4907,Z1180,Z1180⟩,⟨Z2023,(R (R Z6954 u54 54) u118 118),Z2023,Z2023⟩,⟨Z2958,(R Z7440 u89 89),Z2958,Z2958⟩,⟨Z3826,(R Z7781 u99 99),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4104,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1419 32),Z5583,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2231 75),Z7087,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3153,Z7549,Z3153,Z3153⟩⟩,⟨⟨(R u79 Z658 79),Z4414,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1599 96),Z5859,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z7167,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,(R (R Z7640 u85 85) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1017,Z4628,Z1017,Z1017⟩,⟨Z1873,(R Z6595 u99 99),Z1873,Z1873⟩,⟨Z2681,Z7270,Z2681,Z2681⟩,⟨Z3663,(R Z7714 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R u32 Z1209 32),Z5101,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R (R Z6983 u89 89) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R Z7459 u99 99),Z2991,Z2991⟩,⟨Z3859,Z7801,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3883,(R (R Z7833 u54 54) u118 118),(R u68 Z184 68)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5417,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2121,Z7012,Z2121,Z2121⟩,⟨Z3044,(R Z7492 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z403 u80 80),Z4258,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1477,Z5714,Z1477,Z1477⟩,⟨(R u112 Z2281 112),(R Z7114 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3235,(R Z7578 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u79 (R u75 Z761 75) 79),Z4482,(R u79 (R u75 Z761 75) 79),(R u79 (R u75 Z761 75) 79)⟩,⟨(R u96 Z1648 96),Z6092,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R (R Z7210 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3514,(R Z7663 u85 85),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4696,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1946,Z6886,Z1946,Z1946⟩,⟨Z2823,Z7404,Z2823,Z2823⟩,⟨Z3716,(R Z7737 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z261,Z4022,Z261,Z261⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,⟨Z2170,Z7033,Z2170,Z2170⟩,⟨Z3087,(R Z7509 u85 85),Z3087,Z3087⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4318,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1520 32),Z5771,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z7131,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7600 u54 54) u99 99) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4534,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1750,(R Z6315 u99 99),Z1750,Z1750⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R (R Z7233 u54 54) u85 85) u118 118),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3561,(R Z7683 u85 85),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4746,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1995,(R Z6908 u99 99),Z1995,Z1995⟩,⟨(R Z2887 u118 118),(R Z7424 u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3764,(R Z7769 u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z293,Z4074,Z293,Z293⟩,⟨Z1375,Z5537,Z1375,Z1375⟩,⟨Z2201,Z7072,Z2201,Z2201⟩,⟨(R Z3130 u57 57),(R (R (R Z7534 u54 54) u99 99) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4370,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1558 96),Z5813,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z7151,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3392,(R (R Z7624 u54 54) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4594,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1840 u4 4),(R (R (R Z6476 u54 54) u85 85) u118 118),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2668,Z7254,Z2668,Z2668⟩,⟨Z3632,(R (R Z7701 u89 89) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z1192,Z4913,Z1192,Z1192⟩,⟨Z2027,Z6961,Z2027,Z2027⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7444 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3830,(R Z7785 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4126,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1430 32),Z5605,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R Z7096 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3157,(R (R Z7558 u54 54) u118 118),Z3157,Z3157⟩⟩,⟨⟨Z671,Z4430,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5866,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),Z7172,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3446,(R Z7644 u85 85),Z3446,Z3446⟩⟩,⟨⟨Z1022,Z4640,Z1022,Z1022⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6612 u54 54) u118 118),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),Z7275,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3670,(R Z7719 u89 89),Z3670,Z3670⟩⟩,⟨⟨(R u32 Z1218 32),Z5160,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6988 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2996,Z7467,Z2996,Z2996⟩,⟨Z3863,Z7807,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3974,(R (R Z7843 u54 54) u118 118),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1309,Z5432,Z1309,Z1309⟩,⟨(R Z2135 u73 73),(R (R Z7017 u54 54) u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3050 u115 115),(R (R Z7496 u54 54) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z475,Z4274,Z475,Z475⟩,⟨Z1486,Z5737,Z1486,Z1486⟩,⟨Z2292,(R Z7118 u89 89),Z2292,Z2292⟩,⟨Z3252,(R Z7582 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R u79 Z765 79),Z4494,(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R u96 Z1654 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 (R (R Z2487 u80 80) u110 110) 112),(R Z7216 u89 89),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u112 (R (R Z2487 u80 80) u110 110) 112)⟩,⟨Z3521,(R (R (R Z7668 u54 54) u85 85) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z1098,Z4718,Z1098,Z1098⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,⟨(R Z2834 u115 115),Z7408,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3724,Z7741,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4032,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1353,Z5478,Z1353,Z1353⟩,⟨Z2177,(R Z7042 u89 89),Z2177,Z2177⟩,⟨Z3094,(R Z7514 u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4330,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u32 Z1530 32),Z5777,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2340,Z7136,Z2340,Z2340⟩,⟨Z3318,(R (R Z7607 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z922,Z4546,Z922,Z922⟩,⟨(R Z1760 u66 66),(R Z6365 u99 99),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2556 113),(R Z7237 u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3574,(R Z7687 u85 85),Z3574,Z3574⟩⟩,⟨⟨Z1152,Z4808,Z1152,Z1152⟩,⟨Z2001,Z6914,Z2001,Z2001⟩,⟨(R Z2892 u118 118),(R (R (R Z7429 u54 54) u85 85) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3771,(R Z7773 u99 99),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4086,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u75 Z1396 75),Z5547,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2211 u11 11),(R (R Z7077 u54 54) u118 118),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3134,(R Z7538 u99 99),Z3134,Z3134⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4386,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1570,Z5824,Z1570,Z1570⟩,⟨(R u48 Z2364 48),Z7157,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,Z7629,Z3397,Z3397⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4606,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u68 Z1857 68),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,(R Z7259 u99 99),Z2672,Z2672⟩,⟨Z3642,(R Z7705 u89 89),Z3642,Z3642⟩⟩,⟨⟨(R Z1196 u85 85),Z4959,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2032 48),Z6969,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2973,Z7451,Z2973,Z2973⟩,⟨Z3847,(R (R (R Z7789 u54 54) u99 99) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4142,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1444 96),Z5649,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z7100,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3182 u54 54),Z7562,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z694,Z4442,Z694,Z694⟩,⟨(R u96 Z1607 96),Z5872,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z7193 u99 99),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3454,(R Z7649 u85 85),Z3454,Z3454⟩⟩,⟨⟨Z1028,Z4650,Z1028,Z1028⟩,⟨Z1906,(R (R Z6636 u54 54) u118 118),Z1906,Z1906⟩,⟨(R u113 Z2719 113),Z7280,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3677,(R (R (R Z7723 u54 54) u89 89) u118 118),Z3677,Z3677⟩⟩,⟨⟨(R u96 Z1232 96),Z5176,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6992 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z7473,Z3005,Z3005⟩,⟨Z3870,(R (R Z7811 u54 54) u118 118),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3990,Z7850,(R u65 Z221 65)⟩,⟨Z1316,Z5436,Z1316,Z1316⟩,⟨Z2146,(R (R Z7022 u54 54) u118 118),Z2146,Z2146⟩,⟨Z3073,(R (R Z7501 u85 85) u89 89),Z3073,Z3073⟩⟩,⟨⟨Z497,Z4288,Z497,Z497⟩,⟨Z1508,Z5749,Z1508,Z1508⟩,⟨Z2312,(R Z7122 u89 89),Z2312,Z2312⟩,⟨Z3260,(R Z7586 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4510,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6192 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7222 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,(R (R (R Z7673 u54 54) u85 85) u118 118),Z3528,Z3528⟩⟩,⟨⟨Z1116,Z4730,Z1116,Z1116⟩,⟨(R (R Z1974 u110 110) u118 118),Z6897,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2839 u115 115),(R Z7414 u99 99),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3741,Z7752,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z276,Z4050,Z276,Z276⟩,⟨(R Z1357 u89 89),Z5484,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2184 u110 110),(R (R Z7048 u54 54) u118 118),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3104,(R Z7520 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R Z588 u11 11),Z4344,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1534 32),Z5787,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u110 110),(R Z7141 u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3331,(R (R Z7613 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z932 u66 66),Z4560,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1770,Z6420,Z1770,Z1770⟩,⟨Z2628,(R Z7241 u89 89),Z2628,Z2628⟩,⟨Z3613,(R (R (R Z7692 u54 54) u89 89) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z1163,Z4900,Z1163,Z1163⟩,⟨Z2013,(R (R Z6941 u54 54) u118 118),Z2013,Z2013⟩,⟨(R u113 Z2930 113),(R (R Z7435 u89 89) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3820,(R (R (R Z7777 u54 54) u99 99) u118 118),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z310,Z4094,Z310,Z310⟩,⟨(R Z1408 u89 89),Z5565,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2218,Z7081,Z2218,Z2218⟩,⟨Z3143,Z7544,Z3143,Z3143⟩⟩,⟨⟨(R u79 Z648 79),Z4396,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1576 32),Z5837,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),(R (R Z7163 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3418,(R (R Z7635 u85 85) u89 89),Z3418,Z3418⟩⟩,⟨⟨(R Z1010 u4 4),Z4620,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1863 68),(R Z6572 u99 99),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2677 u115 115),(R Z7263 u99 99),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3656,(R Z7709 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R Z1200 u85 85),Z5056,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2041 48),(R (R (R Z6977 u54 54) u85 85) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2985,(R Z7455 u99 99),Z2985,Z2985⟩,⟨Z3854,(R Z7793 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z383,Z4158,Z383,Z383⟩,⟨(R u96 Z1451 96),Z5679,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z7106,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3206 u118 118),(R Z7568 u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z703,Z4452,Z703,Z703⟩,⟨(R u32 Z1636 32),Z5946,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),Z7200,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3488,(R (R Z7654 u85 85) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1034 68),Z4662,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1919,Z6668,Z1919,Z1919⟩,⟨Z2796,Z7287,Z2796,Z2796⟩,⟨Z3697,(R Z7729 u89 89),Z3697,Z3697⟩⟩,⟨⟨(R u96 Z1241 96),Z5362,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2079,(R Z7002 u99 99),Z2079,Z2079⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7479 u54 54) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3874,Z7817,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35069 ok35069)
