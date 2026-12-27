import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33092 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3539273) (lf 548875) (lf 548875)) (node (lf 1523884) (lf 7379535382582227583000) (lf 1523884) (lf 1523884)) (node (lf 121509793849485) (lf 1157532865769537548) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314407980) (lf 9076545759876487626766) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12617949348) (lf 6862972508620426952734) (lf 12617949348) (lf 12617949348)) (node (lf 16242131156) (lf 1157532867514368038) (lf 16242131156) (lf 16242131156)) (node (lf 140204444672243) (lf 7231871359099246788634) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10330573028833030774792) (lf 1134992876326379548) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 8043618180232095678508) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 9224011622776840503304) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 909835989533900868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 1080973869248479299) (lf 1319065) (lf 1319065)) (node (lf 12027664488512367419458) (lf 9372080998813587701818) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1777825) (lf 8707556834106585333772) (lf 1777825) (lf 1777825)) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 8855148809891132719132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 1157532865903755278) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135039063399170220) (lf 1126010967047487502) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 96217938927759) (lf 684626312694005776) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639449) (lf 9150422816960100646942) (lf 3825639449) (lf 3825639449)) (node (lf 16577667287) (lf 1157552660737228868) (lf 16577667287) (lf 16577667287)) (node (lf 9372058511608756486326) (lf 8707908122574102265882) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738707979) (lf 927833887450095656) (lf 50031738707979) (lf 50031738707979)) (node (lf 516157) (lf 8043618184630142189620) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 909817293809418248) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 1126010970805583942) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682362613892) (lf 1117012562409111619) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453701) (lf 9298113889528636407886) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070777794724) (lf 909834886264160268) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3309929) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288703017) (lf 7379508363183486566428) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 141298250317844) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132188991568) (lf 1107975676205760532) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 82209907429036952849072136) (lf 1116971880478695440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254890043) (lf 9150368779262130241576) (lf 8254890043) (lf 8254890043)) (node (lf 5973385289) (lf 127556906131560) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 9076680879959936892964) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 810743594935025710) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 9150422830154240180278) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 8707754990291166740488) (lf 6375989279) (lf 6375989279)) (lf 3318163)) (node (node (lf 1384489) (lf 6862945479326081286160) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 141302814277665) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 9224416948942327840780) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359023))) (node (node (node (lf 24740957921293) (lf 3178869) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873589) (lf 9371783744745506291740) (lf 3959873589) (lf 3959873589)) (node (lf 14027448521) (lf 111061009440794) (lf 14027448521) (lf 14027448521)) (node (lf 8389599285) (lf 1126008766681628692) (lf 8389599285) (lf 8389599285))) (node (node (lf 1243039680132513813) (lf 1116976278525206552) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107757) (lf 7822320299542938452008) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 6124949611188743929864) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067229403) (lf 7305793449980110340134) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 52231030431771) (lf 963869282075697204) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857246274) (lf 8855337977568157040698) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 761937) (lf 8559928838321111941132) (lf 761937) (lf 761937)) (lf 3211535)) (node (node (lf 128105521160359) (lf 5829873772398985314328) (lf 128105521160359) (lf 128105521160359)) (node (lf 119860593524939) (lf 111061480046600) (lf 119860593524939) (lf 119860593524939)) (node (lf 9150634525732254580904) (lf 7305604285601620901902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178821)))) (node (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865974057410572) (lf 9372080980121890029592) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323533) (lf 141300801306636) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 8560172033800502018062) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228309031) (lf 7379508364282998194206) (lf 4228309031) (lf 4228309031)) (node (lf 6241820693) (lf 141300801519654) (lf 6241820693) (lf 6241820693)) (node (lf 140204444672215) (lf 9224119719063502241818) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14564139161) (lf 837756396606275614) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 891787497707831304) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513899808129212) (lf 9224263857341322543172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 160531650773029) (lf 1117004865827602499) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757849154) (lf 9298113886230101524552) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876611) (lf 909817294077853708) (lf 876611) (lf 876611)) (lf 3293467))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 1450159) (lf 6641584557038233780252) (lf 1450159) (lf 1450159)) (node (lf 12322848423588720590862) (lf 111060204920846) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114734767) (lf 9224480000436622770190) (lf 17114734767) (lf 17114734767))) (node (node (lf 783713206245908614) (lf 774698305241579536) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639157) (lf 8043681222930297585694) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 111063962533921) (lf 16577667287) (lf 16577667287)) (node (lf 8121147449) (lf 9224480007033692536858) (lf 8121147449) (lf 8121147449))) (node (node (lf 102815008792731) (lf 1116985074618228776) (lf 102815008792731) (lf 102815008792731)) (node (lf 499769) (lf 7822347327737772490804) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 7231871349203642138632) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 9224434995226674561094) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348211239) (lf 1135043453861691459) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259986953) (lf 9298122900026426048596) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9224254819355742208012) (lf 15638257831) (lf 15638257831)) (lf 3260711))) (node (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703081) (lf 6863008536317934354460) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 108862456250388) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 1044926379994693652) (lf 16175177961) (lf 16175177961))) (node (node (lf 97316511015049) (lf 756688304778575896) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107355) (lf 8043591156435308150824) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 135253487526006) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 8707755005684329529380) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127537679366701088780) (lf 954858784151855150) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1450145) (lf 9371846809433940754486) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 1107996568135319560) (lf 17114587355) (lf 17114587355)) (lf 3449251)) (node (node (lf 57727112241189) (lf 7379472327789397770256) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1157502079175065608) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 738668406630416398) (lf 132506789404873) (lf 132506789404873)) (lf 3277107))) (node (node (node (lf 9887652997286160605194) (lf 3309941) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 20535787574) (lf 8043708243428550230044) (lf 20535787574) (lf 20535787574)) (node (lf 16174948557) (lf 1062938033081122842) (lf 16174948557) (lf 16174948557)) (node (lf 204517485248564) (lf 137452510461972) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 12282224775) (lf 774704902311346204) (lf 12282224775) (lf 12282224775)) (node (lf 12685107357) (lf 9150512894450206359592) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154291458074) (lf 8559919828922833928200) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 1144052860663513306) (lf 9224254833649393369126) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12819095707) (lf 1135006070465912884) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 8043699252721969889338) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 882782497342128140) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440913)) (node (node (lf 128105521160357) (lf 9297861658262689251352) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1157554855733985288) (lf 1679437) (lf 1679437)) (node (lf 199019792793707) (lf 7231862345302922264590) (lf 199019792793707) (lf 199019792793707)) (lf 3293509)))) (node (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 6641539521041959993372) (lf 15906250925) (lf 15906250925)) (node (lf 130306960629901) (lf 88520215658510) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 909835985910022158) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43431850270731) (lf 3473789) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416639143) (lf 9371765731446508404766) (lf 12416639143) (lf 12416639143)) (node (lf 120960776315076) (lf 1125991177113255974) (lf 120960776315076) (lf 120960776315076)) (node (lf 140204310421719) (lf 9076680874462378754074) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 32437673631771) (lf 963857187447791646) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 8043618181331607306286) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1125974681820758024) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 8707908145663846449220) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552453) (lf 1117005965339246659) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 9298239987019668127816) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 9224110704167666089996) (lf 1990887) (lf 1990887)) (lf 3359007))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433767) (lf 6862963500321660567580) (lf 1433767) (lf 1433767)) (node (lf 14027448519) (lf 1062938032275816462) (lf 14027448519) (lf 14027448519)) (node (lf 15503843503) (lf 1062934181702746132) (lf 15503843503) (lf 15503843503))) (node (node (lf 927837191354310790) (lf 837748700024881168) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622761) (lf 8043744273325080887326) (lf 12416622761) (lf 12416622761)) (node (lf 16577650887) (lf 1044943976006484038) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 8560036937906308562980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119857371906203) (lf 900814488306475052) (lf 119857371906203) (lf 119857371906203)) (node (lf 96718788214909369626001440) (lf 9150539922645040398388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 9224119709167897591816) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1126027463748436072) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 5829873768000938803216) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135164195684672269221896) (lf 9298276037806919712880) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 9076689873965052117004) (lf 16577781959) (lf 16577781959)) (lf 3457321))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702673) (lf 7527109337371195686940) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 141303082745876) (lf 5436465169) (lf 5436465169)) (node (lf 16175145137) (lf 111063828299796) (lf 16175145137) (lf 16175145137))) (node (node (lf 7674638256168252850312) (lf 819738699561877528) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845856923) (lf 8855256902879259574312) (lf 16845856923) (lf 16845856923)) (node (lf 16711885015) (lf 1157554862176436328) (lf 16711885015) (lf 16711885015)) (node (lf 67627146502203) (lf 1062960573740580900) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 846764701413228684) (lf 1135002771931029550) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 565315) (lf 9150566945342316298294) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 9076861008551869251592) (lf 14967038111) (lf 14967038111)) (lf 3178761)) (node (node (lf 57727112224777) (lf 9371765723749927010320) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 725164211529007112) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 111060204027918) (lf 128108474212521) (lf 128108474212521)) (lf 3350935))) (node (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 434213) (lf 9298140883638609985564) (lf 434213) (lf 434213)) (node (lf 16174948497) (lf 891802896977936420) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 1126035154961088532) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117658348617862) (lf 900805692213452828) (lf 117658348617862) (lf 117658348617862)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 6051171642093026263048) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144052310303523002) (lf 9224263840848648126502) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8191210140627843104910) (lf 1135007169977540662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 9150548933142830039098) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 1107962482066096140) (lf 2105567) (lf 2105567)) (lf 3178773)) (node (node (lf 8560118009301034123428) (lf 8043492068447412797464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114897932) (lf 88520081440780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 8707601871202370748430) (lf 68726792478797) (lf 68726792478797)) (lf 3227975)))) (node (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 12684992653) (lf 7600770212876601507868) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132620) (lf 738678859104550926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 9224263827654508593166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974287311014) (lf 7822257243650597011486) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12618104422856315822150) (lf 891820487016497220) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372063017957968363702) (lf 1044946174559977498) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738724379) (lf 783718698635870248) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 9150485876150976970798) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 909811796251197448) (lf 8389369885) (lf 8389369885)) (node (lf 17114783967) (lf 9224480030123436720196) (lf 17114783967) (lf 17114783967))) (node (node (lf 125905692565637) (lf 1144030862041055299) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 9372081006510169096264) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445)) (lf 3178789))) (node (node (node (lf 92918464454791) (lf 3342691) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745419407) (lf 6862972507520915324956) (lf 11745419407) (lf 11745419407)) (node (lf 14966972619) (lf 1125988427059118094) (lf 14966972619) (lf 14966972619)) (node (lf 131956832059566) (lf 891802890870751252) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 44531361898505) (lf 954842291477438480) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 9371927861033094037534) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1157560357452955718) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 7305793448880598712356) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1286173) (lf 1080958476085649452) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 9372026952319524274228) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 8707745983091911983112) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 9224480049914646020200) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981531660455) (lf 6862900443329807499280) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 88519813898248) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 1107996568403755020) (lf 66528037642313) (lf 66528037642313)) (lf 3440941))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 8043618171436002656284) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157516374034399258) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 111063962533908) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 927825091357073432) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124061) (lf 8043618178033072422952) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 1126029660020228204) (lf 14564368537) (lf 14564368537)) (node (lf 13946306040904549089338) (lf 9076843009546522525732) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 990895282853224588) (lf 900818886352986164) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11953868503918762827842) (lf 9298276005921082507318) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 778333) (lf 6124958620587021942796) (lf 778333) (lf 778333)) (lf 3178765)) (node (node (lf 101716168335525) (lf 8043681215233716191248) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 882794046778015752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 1125977980355641358) (lf 136904835670185) (lf 136904835670185)) (lf 3473729))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 103366442524836) (lf 7379454321087469649950) (lf 103366442524836) (lf 103366442524836)) (node (lf 16309248215) (lf 1157560355171254308) (lf 16309248215) (lf 16309248215)) (node (lf 1684415537923154006) (lf 909817295017377818) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1253401) (lf 963856087936163868) (lf 1253401) (lf 1253401)) (node (lf 9298010295745849426076) (lf 7822230229749414133804) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245001371) (lf 909805199181332488) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389615677) (lf 1126010968658100262) (lf 8389615677) (lf 8389615677))) (node (node (lf 270361) (lf 1116994970222878778) (lf 270361) (lf 270361)) (node (lf 1026937276696404100) (lf 9371927876426256826426) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105565) (lf 7231817308207136849932) (lf 2105565) (lf 2105565)) (lf 3326229)) (node (node (lf 8560118009301034107016) (lf 7379508360984463310872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849541) (lf 1157515273583230988) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 7305658328797149446158) (lf 68727060930605) (lf 68727060930605)) (lf 3375433))))) (node (node (node (node (node (lf 17314627594) (lf 3375437) (lf 17314627594) (lf 17314627594)) (node (lf 1523886) (lf 8043618169236979400728) (lf 1523886) (lf 1523886)) (node (lf 130305886871693) (lf 891801246301208588) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429734148749316948012) (lf 9224119712466432475150) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 918820095555379332) (lf 3244411) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103366442524836) (lf 7379481342685233922078) (lf 103366442524836) (lf 103366442524836)) (node (lf 16242131158) (lf 891803996489564198) (lf 16242131158) (lf 16242131158)) (node (lf 136905775538391) (lf 7305658335394219212826) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107194376) (lf 1144000075715338268) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 738665108095533064) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 8560181070686570725444) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319057) (lf 1117002666804314179) (lf 1319057) (lf 1319057)) (node (lf 12027664488512367419458) (lf 8855365006862502707272) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 6125057699778824273932) (lf 2105553) (lf 2105553)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9150296715071022415900) (lf 1433647) (lf 1433647)) (node (lf 1504253957957607494) (lf 891801246435426318) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 1135037413527748780) (lf 9076842997451894620174) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113811198713999) (lf 702640711203520528) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 9297996769550045495326) (lf 3825541145) (lf 3825541145)) (node (lf 1777879) (lf 1157554859760517188) (lf 1777879) (lf 1777879)) (node (lf 2039929) (lf 9224416956638909235226) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845128286218) (lf 954855485616971816) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516153) (lf 9150485879449511854132) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 8707601867903835865096) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 8707908146763358076998) (lf 1056889) (lf 1056889))) (node (node (lf 1026919682631049348) (lf 1135026961187029059) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 9150666037728258162766) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908967) (lf 8560172032700990390284) (lf 1908967) (lf 1908967)) (lf 3326245))) (node (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288702993) (lf 8043591149838238384156) (lf 3288702993) (lf 3288702993)) (node (lf 13893165199) (lf 91270269943828) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 882796790993436692) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849055752) (lf 1134986279256612880) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624059232283) (lf 7379508369780556333096) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 141302815080552) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 9224254832549881741348) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069837) (lf 819750794189783086) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 9297996782744185028662) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 9224263824355973709832) (lf 8523603999) (lf 8523603999)) (lf 3326211)) (node (node (lf 26940786663461) (lf 7379454313390888255504) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 141303082745889) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 9076861010750892507148) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162419))) (node (node (node (lf 42333143965709) (lf 3195253) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171806260) (lf 7527172387765978988572) (lf 168229171806260) (lf 168229171806260)) (node (lf 16174948559) (lf 111061480194074) (lf 16174948559) (lf 16174948559)) (node (lf 8120868917) (lf 127556905664532) (lf 8120868917) (lf 8120868917))) (node (node (lf 14429708441) (lf 1134990677303123992) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 8043681228427855724584) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (node (lf 139105067229371) (lf 909834888008990758) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10551960982613844549658) (lf 981883680853614644) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111747322053) (lf 9150485882748046737466) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 8707502790911056789516) (lf 729169) (lf 729169)) (lf 3244303)) (node (node (lf 128104447402121) (lf 6862891440528599253016) (lf 128104447402121) (lf 128104447402121)) (node (lf 13826097355) (lf 141300801273864) (lf 13826097355) (lf 13826097355)) (node (lf 9150666052579047833768) (lf 909811796653850638) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195205)))) (node (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 6198817663272125448220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 1157552656979132428) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 8707745986390446866446) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 7986470967) (lf 8043591150937750011934) (lf 7986470967) (lf 7986470967)) (node (lf 5704818709) (lf 1157552658723962918) (lf 5704818709) (lf 5704818709)) (node (lf 140204444672183) (lf 7305793443383040573466) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454280) (lf 900806791725080606) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341855) (lf 9298276000423524368428) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 111059801374728) (lf 8389369947) (lf 8389369947)) (node (lf 1153060608667254972) (lf 1062960575888064580) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 160532187643941) (lf 1135019264605519939) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 8855419050058031251528) (lf 118211393167559) (lf 118211393167559)) (node (lf 23757406274) (lf 8560027917512914272268) (lf 23757406274) (lf 23757406274)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 6862945485923151052828) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 141300801323022) (lf 114912858300615) (lf 114912858300615)) (node (lf 16174932143) (lf 747682203089190932) (lf 16174932143) (lf 16174932143))) (node (node (lf 927828394321764486) (lf 783705504496336912) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 111063963279430) (lf 14967038151) (lf 14967038151)) (node (lf 8121032793) (lf 7231871364596804927524) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073885339) (lf 1134999473396146216) (lf 120409073885339) (lf 120409073885339)) (node (lf 499761) (lf 9150512901047276126260) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 909818393321062408) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 9224480031222948347974) (lf 2105593) (lf 2105593))) (node (node (lf 161631296618535) (lf 1144050653250650179) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729796874309) (lf 9372081013107238862932) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023655) (lf 909835985775804428) (lf 2023655) (lf 2023655)) (lf 3309863))) (node (node (node (lf 110512261243017) (lf 3260781) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703057) (lf 8043600157037493141532) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 13557309460) (lf 5436465229) (lf 5436465229)) (node (lf 16175177937) (lf 1062940778772611092) (lf 16175177937) (lf 16175177937))) (node (node (lf 6493974569610265067656) (lf 774702703288090648) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16845873339) (lf 9150395800859894513704) (lf 16845873339) (lf 16845873339)) (node (lf 103972048106303450790821912) (lf 141303754604662) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69827243630683) (lf 9076689887159191650340) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 85837127663781805736230924) (lf 963865983540813870) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 9371864823832450269238) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 1126010966644834312) (lf 14967070879) (lf 14967070879)) (lf 3482023)) (node (node (lf 57727649128487) (lf 7379508356586416799760) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906181) (lf 725157614459142152) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 747675606019375118) (lf 128108608430249) (lf 128108608430249)) (lf 3309875))) (node (node (node (lf 9887797112474236461066) (lf 3342709) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1482805) (lf 8043735265026314502172) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157560354500165658) (lf 14027432081) (lf 14027432081)) (node (lf 204517216518196) (lf 1062977062656868372) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 14429708423) (lf 783712101566103580) (lf 14429708423) (lf 14429708423)) (node (lf 16980091067) (lf 8855419032465845207080) (lf 16980091067) (lf 16980091067)) (node (lf 14832853195) (lf 8707493781512778776584) (lf 14832853195) (lf 14832853195)) (node (lf 1144052860663513274) (lf 909835987520634918) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14966579355) (lf 1144013269854871604) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 8043708259921224646714) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827037) (lf 891789696731086860) (lf 1827037) (lf 1827037)) (lf 3457297)) (node (node (lf 128104447385737) (lf 9371648634557661675544) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1157560353292206088) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613)) (lf 3342661)))) (node (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 6862900449926877265948) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132676) (lf 141296773791758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 8560181040999756775438) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577405111) (lf 7379535385880762466334) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 1157562554328760358) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 909835986715328538) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 50029859676187) (lf 1116979577060089886) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 9297996778346138517550) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 6051225685288554807304) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893577273406) (lf 9076843027138708570180) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 125905692598437) (lf 1135020364117164099) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151111) (lf 9372026963314640552008) (lf 118211393151111) (lf 118211393151111)) (node (lf 16242229476) (lf 7231871351402665394188) (lf 16242229476) (lf 16242229476)) (lf 3408159))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564847) (lf 7379472334386467536924) (lf 1564847) (lf 1564847)) (node (lf 114912858267791) (lf 1062927586042937358) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114456239) (lf 1125984577425457172) (lf 17114456239) (lf 17114456239))) (node (node (lf 1187857) (lf 900799095143686160) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 8855419026968287068190) (lf 12416622745) (lf 12416622745)) (node (lf 1761479) (lf 1157552660871446598) (lf 1761479) (lf 1761479)) (node (lf 1153058410315186392) (lf 8707610890496253411364) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 981886983952629915) (lf 918828887084392492) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 9298113875234985246772) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 7305793433487435923464) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 1108015264262176876) (lf 3195139) (lf 3195139))) (node (node (lf 96218610196615) (lf 6862891436130552741904) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877768) (lf 9372063014101892137072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 9224263826554996965388) (lf 16577781927) (lf 16577781927)) (lf 3506473))) (node (node (node (lf 7379454317793297612932) (lf 3375473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686383) (lf 7600896313666168111132) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 137449758998548) (lf 5436448841) (lf 5436448841)) (node (lf 16174948529) (lf 1044942872669356052) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 837753098071392280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126004373065261210) (lf 9150404808059149271080) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 1157560359734657128) (lf 14564384921) (lf 14564384921)) (node (lf 13946306041455445885018) (lf 1107996570014367780) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 990879889489084556) (lf 1144009971319988270) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 581699) (lf 9298140897932261146678) (lf 581699) (lf 581699)) (node (lf 17114587343) (lf 9224434961141814099976) (lf 17114587343) (lf 17114587343)) (lf 3211529)) (node (node (lf 89464347826477860678582280) (lf 8043618164838932889616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 738678858701897736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 1044913185855012878) (lf 136905372803273) (lf 136905372803273)) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 434197) (lf 9371927859933582409756) (lf 434197) (lf 434197)) (node (lf 14698602709) (lf 111061681578020) (lf 14698602709) (lf 14698602709)) (node (lf 69827109511223) (lf 6125057707475405668378) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117659959279768) (lf 918820090991370268) (lf 117659959279768) (lf 117659959279768)) (node (lf 12684992669) (lf 9298275998224501112872) (lf 12684992669) (lf 12684992669)) (node (lf 14967070923) (lf 6124958618387998687240) (lf 14967070923) (lf 14967070923)) (node (lf 2072701) (lf 1044946175365283878) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 918836583665786938) (lf 1318945) (lf 1318945)) (node (lf 1026937276964864197) (lf 8855419042361449857082) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826977) (lf 1125976880844013580) (lf 1826977) (lf 1826977)) (lf 3195157)) (node (node (lf 8560081976655523119240) (lf 6641584554839210524696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082885) (lf 141296639574028) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 9076536752677232869390) (lf 68726792478765) (lf 68726792478765)) (lf 3260743)))) (node (node (node (node (lf 11208302727) (lf 3211609) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 7822131141761518780444) (lf 15906349229) (lf 15906349229)) (node (lf 8707854107422429315212) (lf 747686058359308302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366860) (lf 1044946173754671118) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9961593097067841052682) (lf 3473791) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1515577) (lf 7896044219945569435678) (lf 1515577) (lf 1515577)) (node (lf 1540282755513507910) (lf 1157533969039278148) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 9372063017957968232630) (lf 1062960573069492250) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 32437673615371) (lf 810740296400142376) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819226783) (lf 9150666020136072118318) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 8707556831907562078216) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 1044946177512767558) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 810742502202318980) (lf 1080981565829988419) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575462789254) (lf 9372062994310682837068) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933)) (lf 3195173))) (node (node (node (lf 110510650499207) (lf 3178857) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819226767) (lf 7379481341585722294300) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 1157562552718147598) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084542638) (lf 111061680554004) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 26939175837705) (lf 963849490866397200) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622809) (lf 9372080983420424912926) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 1126008766681628705) (lf 5973401673) (lf 5973401673)) (node (lf 1153058409375531192) (lf 909834887874773028) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 15944730714125) (lf 1116987273641484332) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 9372080995515052818484) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 9076680864566774104072) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 9224480052113669275756) (lf 3260675) (lf 3260675))) (node (node (lf 1035923583082487942) (lf 7379409277394614468624) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 88520082333708) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 1126010966913269772) (lf 66528037642281) (lf 66528037642281)) (lf 3457325))) (node (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 11879653521) (lf 8855274910680699322396) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 882794047985975322) (lf 5436416017) (lf 5436416017)) (node (lf 2023667) (lf 1044943972181000212) (lf 2023667) (lf 2023667))) (node (node (lf 46732801187861) (lf 954846689523949592) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107771) (lf 8855274917277769089064) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 1157562559697469558) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140467) (lf 9224416962136467374116) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1302559) (lf 918833285130903604) (lf 1302559) (lf 1302559)) (node (lf 11953868503918762827842) (lf 9372062982216054931510) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 778329) (lf 7231763265011608305676) (lf 778329) (lf 778329)) (lf 3244301)) (node (node (lf 92919941079177) (lf 9371846788543219826704) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 1157532865501102088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 6051225688587089690638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506497))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 103366442524836) (lf 8043537107742221467678) (lf 103366442524836) (lf 103366442524836)) (node (lf 133055538446548) (lf 1125990077601628196) (lf 133055538446548) (lf 133055538446548)) (node (lf 1684415537923153974) (lf 8707601877799440515098) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 48929945329673) (lf 981870486714081308) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228341815) (lf 9150395803058917769260) (lf 4228341815) (lf 4228341815)) (node (lf 16846119115) (lf 8559928836122088685576) (lf 16846119115) (lf 16846119115)) (node (lf 68727732019293) (lf 8707908129171172032550) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270353) (lf 1135009369000796218) (lf 270353) (lf 270353)) (node (lf 1026937276964839556) (lf 9150666026733141884986) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810593) (lf 7305604284502109274124) (lf 1810593) (lf 1810593)) (lf 3375385)) (node (node (lf 12550791341) (lf 9297969744653746339864) (lf 12550791341) (lf 12550791341)) (node (lf 130305886871749) (lf 747686058225090572) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 909818393723715598) (lf 62129722466349) (lf 62129722466349)) (lf 3424585))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 7822320290746845429784) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1157533965281181708) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845393964) (lf 7305793436785970806798) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 918828891648401540) (lf 3277179) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 8043564129339985739806) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1157533967026012198) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 909818394529021978) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416393353) (lf 783713201077731358) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 9150539918246993887276) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 747672307484491784) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910140) (lf 8707755023276515573828) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1351717) (lf 1135017065582231619) (lf 1351717) (lf 1351717)) (node (lf 1468216364308684866) (lf 9150512912042392404040) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1712289) (lf 7231862344203410636812) (lf 1712289) (lf 1712289)) (lf 3522841))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (node (lf 1360121175547961358) (lf 9297870667660967264284) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12322848423588720590862) (lf 1157533965415399438) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175128751) (lf 9076861011850404134926) (lf 16175128751) (lf 16175128751))) (node (node (lf 96217938911367) (lf 711647910458277904) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639529) (lf 9371783745845017919518) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1107993271278157892) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147497) (lf 9076861018447473901594) (lf 8121147497) (lf 8121147497))) (node (node (lf 10404369013426366930954) (lf 963862685005930536) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516145) (lf 7822338320538517733428) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 9076536749378697986056) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 9224416980828165046342) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 1117024657037197379) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9298276019115222040654) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375)) (lf 3162407))) (node (node (node (lf 92919001391241) (lf 3359083) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703085) (lf 9150395794262824747036) (lf 7583703085) (lf 7583703085)) (node (lf 14966972559) (lf 141298384551956) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161131920359472) (lf 891803990382395412) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 79724190736521) (lf 702645109250031640) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450011) (lf 7527082322370501181480) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 129755929387116) (lf 8120901705) (lf 8120901705)) (node (lf 68727732002907) (lf 909835987386417188) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 51129237020685) (lf 918829986596020270) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515681) (lf 8855337975369133785142) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 1044946173352017928) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 31338833174565) (lf 8043537100045640073232) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 137449759055994) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 9224434963340837355532) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195187))) (node (node (node (lf 42334217707533) (lf 3228021) (lf 42334217707533) (lf 42334217707533)) (node (lf 20535754804) (lf 8043681221830785957916) (lf 20535754804) (lf 20535754804)) (node (lf 14027448465) (lf 111061010227226) (lf 14027448465) (lf 14027448465)) (node (lf 8389304373) (lf 129755928952852) (lf 8389304373) (lf 8389304373))) (node (node (lf 12282175623) (lf 1143997876692082712) (lf 12282175623) (lf 12282175623)) (node (lf 12685107381) (lf 9371846801737359360040) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 7305541231908302716936) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067032763) (lf 8560172046994641551398) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10551960982613844549646) (lf 1080962874132160564) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125907840344261) (lf 9298059835337991585850) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056857) (lf 738667307118788620) (lf 1056857) (lf 1056857)) (lf 3293455)) (node (node (lf 97318121808009) (lf 7379400274593406222360) (lf 97318121808009) (lf 97318121808009)) (node (lf 14631403723) (lf 1044923633363648520) (lf 14631403723) (lf 14631403723)) (node (lf 9150666052578913616040) (lf 8707556835206096961550) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227973)))) (node (node (node (node (lf 13221568645) (lf 3440975) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 6346391615862070296604) (lf 11879686309) (lf 11879686309)) (node (lf 121509793800333) (lf 1157554856002420748) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 9076680867865308987406) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 17043571204107) (lf 3416479) (lf 17043571204107) (lf 17043571204107)) (node (lf 7986405415) (lf 6863008537417445982238) (lf 7986405415) (lf 7986405415)) (node (lf 14564368581) (lf 1157554857747251238) (lf 14564368581) (lf 14564368581)) (node (lf 136905775440055) (lf 909834887203684378) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269787) (lf 927828389891956766) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9372080991117006307372) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1044909887320129544) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 1107996572161851460) (lf 2089087) (lf 2089087))) (node (node (lf 160532187676709) (lf 963883575726948419) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007486189767) (lf 9298140907827865796680) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 8707601870102859120652) (lf 1892581) (lf 1892581)) (lf 3473693))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 7379454319987958022172) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 1157552657113350158) (lf 14027448523) (lf 14027448523)) (node (lf 17114652879) (lf 891797393312530452) (lf 17114652879) (lf 17114652879))) (node (node (lf 927837190414786694) (lf 810727102260609040) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639129) (lf 8043708244528061857822) (lf 12416639129) (lf 12416639129)) (node (lf 16577716439) (lf 111063963017286) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445145505848) (lf 7305658340891777351716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073901723) (lf 810742495423397932) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 9298086853637220974644) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 8560036922513145774088) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 1062977068965134440) (lf 2105585) (lf 2105585))) (node (node (lf 161631833489447) (lf 1144052852273938499) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 9150666044325327929434) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892551) (lf 8560181039900245147660) (lf 1892551) (lf 1892551)) (lf 3326247))) (node (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702701) (lf 9371765730346996776988) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 17248632852) (lf 5436465225) (lf 5436465225)) (node (lf 16175177905) (lf 1125991174495322132) (lf 16175177905) (lf 16175177905))) (node (node (lf 7674566190327676371080) (lf 783709902542848024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325083) (lf 9297969753449839362088) (lf 12819325083) (lf 12819325083)) (node (lf 14564384981) (lf 137452510781562) (lf 14564384981) (lf 14564384981)) (node (lf 69827243630651) (lf 9224263839749136498724) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 121506572230797) (lf 981880382318731310) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9371873831031705026614) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 8707908112678497615880) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 57727112241161) (lf 9150395787665754980368) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 88519813005320) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803301) (lf 882783596853755918) (lf 136905372803301) (lf 136905372803301)) (lf 3326259))) (node (node (node (lf 9887797121270329483274) (lf 3162487) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4094074917) (lf 8855419025868775440412) (lf 4094074917) (lf 4094074917)) (node (lf 16174948553) (lf 1125988427864424474) (lf 16174948553) (lf 16174948553)) (node (lf 204517484953652) (lf 1126027458379579412) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 14429905031) (lf 810733699330375708) (lf 14429905031) (lf 14429905031)) (node (lf 12685058221) (lf 9150566937645734903848) (lf 12685058221) (lf 12685058221)) (node (lf 16846135515) (lf 9076428662987640897544) (lf 16846135515) (lf 16846135515)) (node (lf 1144052860663316666) (lf 8560181054193896308774) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12819095695) (lf 837769590745808950) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 8043735281518988918842) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 111060069810188) (lf 1827033) (lf 1827033)) (lf 3490065)) (node (node (lf 128105521160329) (lf 6862900447727854010392) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504260) (lf 1125988426656464904) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930667) (lf 909817294212071438) (lf 68727060930667) (lf 68727060930667)) (lf 3162439)))) (node (node (node (node (lf 882795696314450053) (lf 3424599) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11611185293) (lf 7379409283991684235292) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 725164211931660302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 8707754993589701623822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 7527109338470707314718) (lf 12819292327) (lf 12819292327)) (node (lf 65426915254343) (lf 891820483057057825) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 8707755000186771390490) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437539397643) (lf 1134993975838007326) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819292335) (lf 9371783754641110941742) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 6125012661583527231496) (lf 8389369933) (lf 8389369933)) (node (lf 14093889002893308837950) (lf 9224416979728653418564) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 99517145063557) (lf 1117009263874179139) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575865450695) (lf 9298276015816687157320) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906709733) (lf 7305658327697637818380) (lf 15906709733) (lf 15906709733)) (lf 3440927))) (node (node (node (lf 1188989886728896521) (lf 3260771) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1433743) (lf 8043555121041219354652) (lf 1433743) (lf 1433743)) (node (lf 14027448463) (lf 1107974028549603342) (lf 14027448463) (lf 14027448463)) (node (lf 139654084739278) (lf 747687700647411732) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 9346855575561) (lf 918813493921603600) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 9150566932148176764958) (lf 16711622837) (lf 16711622837)) (node (lf 2023639) (lf 1062958374515998790) (lf 2023639) (lf 2023639)) (node (lf 1153058410315186360) (lf 9076545771971115532324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 119859250954395) (lf 927836086473351212) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564849) (lf 9150548929844295155764) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 909834885995724808) (lf 6376087631) (lf 6376087631)) (node (lf 3219847) (lf 1126029662771691628) (lf 3219847) (lf 3219847))) (node (node (lf 127005338443943) (lf 7379400270195359711248) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485861384) (lf 9372081028500401651824) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044946173620453388) (lf 15503777959) (lf 15503777959)) (lf 3522857))) (node (node (node (lf 7379454317793767399558) (lf 3408241) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686313) (lf 7822257242551085383708) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 738678859909857306) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 1062957271447273492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29139004497941) (lf 900803493190197272) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124085) (lf 9371765736944066543656) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 1157562558757945448) (lf 14564368585) (lf 14564368585)) (node (lf 13946306041455445884986) (lf 1126010968523882532) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 990895282853224602) (lf 819754092724666420) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 9224479997138087886856) (lf 14966972575) (lf 14966972575)) (lf 3293449)) (node (node (lf 89464347826477860678565896) (lf 7527172381168909221904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7969930299079227113608) (lf 747686057956655112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 1062927584632930318) (lf 136905372803241) (lf 136905372803241)) (lf 3408193))) (node (node (node (lf 112710479126669) (lf 3342711) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661720085) (lf 9372080982320913285148) (lf 33538661720085) (lf 33538661720085)) (node (lf 16309215445) (lf 141300801503268) (lf 16309215445) (lf 16309215445)) (node (lf 66528440148023) (lf 7231862351899992031258) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117659959230598) (lf 927827290380328988) (lf 117659959230598) (lf 117659959230598)) (node (lf 16980091053) (lf 9372062974519473537064) (lf 16980091053) (lf 16980091053)) (node (lf 16846151899) (lf 7231763262812585050120) (lf 16846151899) (lf 16846151899)) (node (lf 8389615725) (lf 1062960573874798630) (lf 8389615725) (lf 8389615725))) (node (node (lf 270367) (lf 954865381221621818) (lf 270367) (lf 270367)) (node (lf 954875284611965060) (lf 9150566947541339553850) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810649) (lf 6051225687487578062860) (lf 1810649) (lf 1810649)) (lf 3277077)) (node (node (lf 8560118005452542083208) (lf 7379454317788934766616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323595) (lf 725164211797442572) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564993069) (lf 9224110705267177717774) (lf 59930564993069) (lf 59930564993069)) (lf 3293511)))) (node (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 7895918118056491204636) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898083468) (lf 1157516373229092878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399366828) (lf 1062960572264185870) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9961593105864873598986) (lf 3506559) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655833) (lf 8043618172535514284062) (lf 3825655833) (lf 3825655833)) (node (lf 1540295950055702615) (lf 141300801765444) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 9150697582724241866934) (lf 1107996569343279130) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029859659787) (lf 900812289283219496) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325167) (lf 7822239241346715402292) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 6125057697579801018376) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 1062960576022282310) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631073957) (lf 1117010363385823299) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035945575865442438) (lf 9372081008709192351820) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676901) (lf 9224119711366920847372) (lf 15906676901) (lf 15906676901)) (lf 3227941))) (node (node (node (lf 84122371432581) (lf 3211625) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719377) (lf 8043564128240474112028) (lf 3288719377) (lf 3288719377)) (node (lf 13893197967) (lf 88521021014036) (lf 13893197967) (lf 13893197967)) (node (lf 139653413453998) (lf 1044925280483049492) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 82209907356971112272592904) (lf 981863889644314640) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1126008769299300422) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 8560172045895129923620) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 1135001672419401772) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548465) (lf 7379535399074901999670) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 9224254817156718952456) (lf 8523604055) (lf 8523604055)) (lf 3285391)) (node (node (lf 1035927981128999046) (lf 8043492064049366286352) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 88520216551438) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 8707908114877520871436) (lf 62129453998121) (lf 62129453998121)) (lf 3506477))) (node (node (node (lf 1812062219) (lf 3506545) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 9150422815860589019164) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 891801247240732698) (lf 7583965201) (lf 7583965201)) (node (lf 2056435) (lf 1062958370958917652) (lf 2056435) (lf 2056435))) (node (node (lf 1243039678521868309) (lf 981868287690825752) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094074909) (lf 9150422822457658785832) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 630578715964833800) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140443) (lf 9076861023945032040484) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 34636696870927) (lf 927840484519862324) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459208065542299714) (lf 9372080996614564446262) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 778321) (lf 7305550241306580729868) (lf 778321) (lf 778321)) (lf 3293453)) (node (node (lf 128104447402149) (lf 9298077826646756917264) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 891801246032773128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 6125012664882062114830) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522881))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 12617973941) (lf 6862963501421172195358) (lf 12617973941) (lf 12617973941)) (node (lf 14631485652) (lf 1157562554194542628) (lf 14631485652) (lf 14631485652)) (node (lf 1684412239320891446) (lf 9076536759274302636058) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330428900450345582600) (lf 1080949679992627228) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4228341807) (lf 9297969755648862617644) (lf 4228341807) (lf 4228341807)) (node (lf 14698504347) (lf 8707502788712033533960) (lf 14698504347) (lf 14698504347)) (node (lf 8389501021) (lf 9224416963235979001894) (lf 8389501021) (lf 8389501021))) (node (node (lf 1319071) (lf 927851479636181059) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 909811796519632908) (lf 1777873) (lf 1777873)) (lf 3408153)) (node (node (lf 12483674284) (lf 7379517368183718068248) (lf 12483674284) (lf 12483674284)) (node (lf 112713566560397) (lf 1157516373094875148) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 8560036925811680657422) (lf 68726792233005) (lf 68726792233005)) (lf 3457353))))) (node (node (node (node (node (lf 1097860) (lf 3457357) (lf 1097860) (lf 1097860)) (node (lf 59926403915789) (lf 9298059816646293913624) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 111061480079372) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 909834886398377998) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828892453732493) (lf 3342715) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655847) (lf 6862999530218191224862) (lf 3825655847) (lf 3825655847)) (node (lf 6241820741) (lf 111061815795750) (lf 6241820741) (lf 6241820741)) (node (lf 140204444672231) (lf 8707610884998695272474) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14563877001) (lf 810734798842003486) (lf 14563877001) (lf 14563877001)) (node (lf 4228243487) (lf 9298113870836938735660) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 882780298318872584) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606779068) (lf 9076689904751377694788) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 29140078370853) (lf 1080976068271767619) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762355195970) (lf 8855392028460266979400) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9445732885817342951584) (lf 7305649320498383061004) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244315))) (node (node (node (lf 1630343) (lf 3473761) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 9371657643955939688476) (lf 11879702695) (lf 11879702695)) (node (lf 1504246261309030414) (lf 111061480095758) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 17114734799) (lf 9224434964440348983310) (lf 17114734799) (lf 17114734799))) (node (node (lf 113811198828687) (lf 756683906732064784) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639513) (lf 7600959365160463040542) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 1126007669787672644) (lf 14564384967) (lf 14564384967)) (node (lf 8121147481) (lf 9224434971037418749978) (lf 8121147481) (lf 8121147481))) (node (node (lf 10404369013426501148682) (lf 1080956277062393896) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1056831) (lf 9371864822732938641460) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 9224110701968642834440) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 9076861042636729712710) (lf 2105599) (lf 2105599))) (node (node (lf 30239724216359) (lf 1135039055815114819) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 9372081009808703979598) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 9076680866765797359628) (lf 15638257863) (lf 15638257863)) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670225) (lf 9297969746852769595420) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 107762944606228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 111061814788116) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059469) (lf 711652308504789016) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254873627) (lf 7822230227550390878248) (lf 8254873627) (lf 8254873627)) (node (lf 5973286937) (lf 141303083516012) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002875) (lf 8560181053094384680996) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 85835946946058649289785356) (lf 927837185984978990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 9150485880549023481910) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 1062960571861532680) (lf 14967070927) (lf 14967070927)) (lf 3416479)) (node (node (lf 22542605918217) (lf 9297915697060171284496) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 725156514947497992) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 9224479999337111142412) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227955))) (node (node (node (lf 42334217805837) (lf 3277173) (lf 42334217805837) (lf 42334217805837)) (node (lf 20535787572) (lf 8043699236229295472668) (lf 20535787572) (lf 20535787572)) (node (lf 14027432137) (lf 1157552657918656538) (lf 14027432137) (lf 14027432137)) (node (lf 204517485248596) (lf 135253487173652) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 14429905049) (lf 711654507528044572) (lf 14429905049) (lf 14429905049)) (node (lf 12685107373) (lf 8855364989270316662824) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 909804099669688328) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578660539) (lf 8707745999584586399782) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10671579279) (lf 1116991671687995444) (lf 10671579279) (lf 10671579279)) (node (lf 112713432342661) (lf 9371846811632964010042) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056849) (lf 747674506507747340) (lf 1056849) (lf 1056849)) (lf 3375377)) (node (node (lf 101716168319113) (lf 8043483061248158040088) (lf 101716168319113) (lf 101716168319113)) (node (lf 14631420107) (lf 1157552656710696968) (lf 14631420107) (lf 14631420107)) (node (lf 8255283307) (lf 6125057700878335901710) (lf 8255283307) (lf 8255283307)) (lf 3260741)))) (node (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 11879686285) (lf 6420178592157042720796) (lf 11879686285) (lf 11879686285)) (node (lf 130305886822541) (lf 1125988426924900364) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 9224254820455253835790) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 25839664226315) (lf 3441021) (lf 25839664226315) (lf 25839664226315)) (node (lf 11437512784544570728486) (lf 8043600158137004769310) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14832804037) (lf 1157560355305472038) (lf 14832804037) (lf 14832804037)) (node (lf 136905775308983) (lf 8560172040397571784730) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 17044376608779) (lf 954849988058832926) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325103) (lf 7379508373079091216430) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1062924286098046984) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893577470046) (lf 1126010970671366212) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 99517413531813) (lf 1080977167783411779) (lf 99517413531813) (lf 99517413531813)) (node (lf 113812943986823) (lf 9371927884122838220872) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 9076536751577721241612) (lf 1990885) (lf 1990885)) (lf 3490077))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 8043537106642709839900) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 1062927584633036814) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114652847) (lf 111061009383444) (lf 17114652847) (lf 17114652847))) (node (node (lf 927837191354318991) (lf 819734301515366416) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622839) (lf 8043735266125826129950) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 141300801781830) (lf 1827031) (lf 1827031)) (node (lf 136905775456473) (lf 909818395200110628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102265185861787) (lf 837764093187670060) (lf 102265185861787) (lf 102265185861787)) (node (lf 1056817) (lf 8855392017465150701620) (lf 1056817) (lf 1056817)) (node (lf 9298154428528259072156) (lf 8707610875103090622472) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162371) (lf 1108013065238921320) (lf 3162371) (lf 3162371))) (node (node (lf 161631833538599) (lf 7379382255796850196496) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877828) (lf 9372081016405773746266) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892519) (lf 8707754992490189996044) (lf 1892519) (lf 1892519)) (lf 3424553))) (node (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702697) (lf 7379535384781250838556) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 141302814277652) (lf 7583965263) (lf 7583965263)) (node (lf 16175145169) (lf 891820483057057812) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252850316) (lf 810731500307120152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845889723) (lf 7379517376979811090472) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 141304023040122) (lf 14564384969) (lf 14564384969)) (node (lf 69827243499579) (lf 1044946175231066148) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 121508719730829) (lf 1116988373153112110) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445588753034933305504) (lf 9371900852629469298742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 9224416946743304585224) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 26940786647049) (lf 7379517363785671557136) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 141296371138568) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 891790796242714638) (lf 132506789388489) (lf 132506789388489)) (lf 3359031))) (node (node (node (lf 9887797121271134789642) (lf 3211639) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3557072917) (lf 9150566931048665137180) (lf 3557072917) (lf 3557072917)) (node (lf 14027399313) (lf 882795697723179044) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1108015258624950292) (lf 2023543) (lf 2023543))) (node (node (lf 100066162573446) (lf 837755297094647836) (lf 100066162573446) (lf 100066162573446)) (node (lf 12685058205) (lf 9298239969427482083368) (lf 12685058205) (lf 12685058205)) (node (lf 14832853147) (lf 9224002615577585745928) (lf 14832853147) (lf 14832853147)) (node (lf 1135045111048782010) (lf 8707755006783841157158) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14966579343) (lf 1116992771199623222) (lf 14966579343) (lf 14966579343)) (node (lf 117111747289221) (lf 8043744288718243676218) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 1062926485121302540) (lf 1827025) (lf 1827025)) (lf 3522833)) (node (node (lf 6789194545579406164104) (lf 7379409281792660979736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249124504285802504204) (lf 725157614727577612) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129722712141) (lf 8560027918612425900046) (lf 62129722712141) (lf 62129722712141)) (lf 3211591)))) (node (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 7526983236581629083676) (lf 15906218149) (lf 15906218149)) (node (lf 8707800064226900869260) (lf 1157509776159227918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 9076689875064563744782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863553039) (lf 3359103) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577388711) (lf 7600896314765679738910) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907527) (lf 891820489163980868) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968363734) (lf 9224263834251578359834) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50029725442059) (lf 774711499381112872) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292319) (lf 8855337970971087274030) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 7231817306008113594376) (lf 6241755165) (lf 6241755165)) (node (lf 17114816759) (lf 9076861041537218084932) (lf 17114816759) (lf 17114816759))) (node (node (lf 125906229502117) (lf 1135023662652096579) (lf 125906229502117) (lf 125906229502117)) (node (lf 963883583378350214) (lf 9372062992111659581512) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638241477) (lf 909818393589497868) (lf 15638241477) (lf 15638241477)) (lf 3490079))) (node (node (node (lf 1188989886728962057) (lf 3309923) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819226791) (lf 9297933718055750565916) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1157560353694859278) (lf 13893198023) (lf 13893198023)) (node (lf 139654084739246) (lf 882795691481792532) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 26939175854089) (lf 927820693310562320) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 9298140884738121613342) (lf 12416524441) (lf 12416524441)) (node (lf 16577650887) (lf 1107994370789785670) (lf 16577650887) (lf 16577650887)) (node (lf 1153058410315055288) (lf 9224119724561060380708) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119859250970779) (lf 954857684640227372) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564833) (lf 9150666023434607001652) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 8560172030501967134728) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 1126035160329830518) (lf 3227907) (lf 3227907))) (node (node (lf 127005875314855) (lf 8043483056850111528976) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 9372081032898448162936) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1062960572129968140) (lf 1908841) (lf 1908841)) (lf 3391789))) (node (node (node (lf 7379454317793767399556) (lf 3441009) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686289) (lf 7896044218846057807900) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 747686059164614682) (lf 5436448785) (lf 5436448785)) (node (lf 9445818463007429755056) (lf 1126007667169984532) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46731190542357) (lf 918817891968114712) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 7379535391378320605224) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1157560360003092588) (lf 16711885013) (lf 16711885013)) (node (lf 13946297033705294348346) (lf 8707908128071660404772) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 8117414157133615939724) (lf 837768491234181172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 9372026953419035902006) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 6051171644292049518604) (lf 17114587295) (lf 17114587295)) (lf 3326217)) (node (node (lf 97318121824421) (lf 7822320286348798918672) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 1157516372826439688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 1107963581577723918) (lf 132506789159081) (lf 132506789159081)) (lf 3440961))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557072917) (lf 6862945487022662680606) (lf 3557072917) (lf 3557072917)) (node (lf 16309248213) (lf 1157552658589745188) (lf 16309248213) (lf 16309248213)) (node (lf 69826975031351) (lf 7305649328194964455450) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117659959279750) (lf 954848888547205148) (lf 117659959279750) (lf 117659959279750)) (node (lf 16980091037) (lf 9372080988917983051816) (lf 16980091037) (lf 16980091037)) (node (lf 14967070875) (lf 7305550239107557474312) (lf 14967070875) (lf 14967070875)) (node (lf 8389615709) (lf 1107996570148585510) (lf 8389615709) (lf 8389615709))) (node (node (lf 270365) (lf 981886979388497978) (lf 270365) (lf 270365)) (node (lf 1026932878649892996) (lf 9298140900131284402234) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1810641) (lf 6125012663782550487052) (lf 1810641) (lf 1810641)) (lf 3293461)) (node (node (lf 8560118009301034123400) (lf 7379481339386699038744) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 738678858970333196) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 7231871352502177021966) (lf 68727060930637) (lf 68727060930637)) (lf 3342663)))) (node (node (node (node (lf 1171591) (lf 3318163) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 8043492070646436053020) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 882794047180668942) (lf 1695823) (lf 1695823)) (node (lf 1080994217999302828) (lf 1107996568537972750) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 96216999387271) (lf 3539327) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639543) (lf 8855274911780210950174) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 1044942876494856260) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957162926262) (lf 1126010967852793882) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738740763) (lf 918826688061136936) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 9371765743541136310324) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 7231862342004387381256) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 1107996572296069190) (lf 1056895) (lf 1056895))) (node (node (lf 1026915284316102788) (lf 1135024762163740739) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 9150539936938691559502) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 7305793435686459179020) (lf 15369543845) (lf 15369543845)) (lf 3260709))) (node (node (node (lf 110510650499205) (lf 3260777) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703087) (lf 6862999529118679597084) (lf 7583703087) (lf 7583703087)) (node (lf 14966972615) (lf 90170758299668) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 1062939679260966932) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 1080943082922860560) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124059) (lf 8855220874082240544808) (lf 4094124059) (lf 4094124059)) (node (lf 5973401625) (lf 1157562556476244038) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979499) (lf 8707745998485074772004) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 51129237069845) (lf 1144008871808360492) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 8043618185729653817398) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 909835985507368968) (lf 8523604047) (lf 8523604047)) (lf 3293443)) (node (node (lf 1035927981531652230) (lf 6641584550441164013584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 10805583892) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 9076842996352382992396) (lf 66527500509225) (lf 66527500509225)) (lf 3522861))) (node (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 9297996768450533867548) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 1157533966220705818) (lf 14027448525) (lf 14027448525)) (node (lf 8389599317) (lf 1107994367903711252) (lf 8389599317) (lf 8389599317))) (node (node (lf 1243039680132481045) (lf 1080947480969371672) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094009373) (lf 7600959370658021179432) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 5682227753418909384712) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140411) (lf 9224480012531250675748) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52228882915343) (lf 954862082686738484) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463588810818) (lf 8043681238323460374586) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 761945) (lf 909805199449767948) (lf 761945) (lf 761945)) (lf 3326221)) (node (node (lf 128104984289447) (lf 9372080975723843518480) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410416455883) (lf 1157533965012746248) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855486620552901755048) (lf 7231817309306648477710) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349513892) (lf 8043555122140730982430) (lf 12349513892) (lf 12349513892)) (node (lf 16242098388) (lf 882796797234806822) (lf 16242098388) (lf 16242098388)) (node (lf 1684415537855774774) (lf 9224110711864247484442) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10330573028833030774804) (lf 1116978477548462108) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341791) (lf 9371765739143089799212) (lf 4228341791) (lf 4228341791)) (node (lf 16846119067) (lf 9076437670186895654920) (lf 16846119067) (lf 16846119067)) (node (lf 8389500989) (lf 9224434977634488516646) (lf 8389500989) (lf 8389500989))) (node (node (lf 1319069) (lf 963880277192015939) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 9372062984415078187066) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 8559982881516640485388) (lf 2105561) (lf 2105561)) (lf 3424537)) (node (node (lf 1425580) (lf 9371765728147973521432) (lf 1425580) (lf 1425580)) (node (lf 130306960629963) (lf 882794047046451212) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788193594314408012) (lf 8707610878401625505806) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p33092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a42526c727169e2d2c3a6802b0b060d341a580d3149a2742819c74d005615fc2c183d5004e0d341a3810b096603d2818c36309212d3e393857f0af240c48198b4ea07b1d3401587270e562d6c2bf834d068e132481e50338e521c9c5ae872b0cbe2d6a5f4c231037d1d3681f87270e562d6c3968b570e522d741a58347208e16dc2dd8ad50e9a2fa40fc85f915fe063c819474d8e4e1cb45ab872b16b6411c2dd8ad50e522d7438e9049009601244ff89d102f211748258b4b0bee293402f80c30eda1d3442e8642949b1c9c3968b570e522d742fb903f181a018c526504b8e4e1cb45ab872b16b6411c2dd8ad50092274402589ff2096412481f85830af2414c818841c949b407c52650538e4e1cb45ab845d0e562d6c264817900be4146061904f8ed21d243bf8100a08f40bc8239044a087017c03b89d102f6410a826cf5b0fd9412e15282a715aa012c4ff50498492092c56a804913a1411e81f87270e5a2d5c3948b5d06c62d2c2fb8be9079e3342822c57f0af21242821c45d018540fe393872b16b61ca45ae857f0af240fc2cd865f169f12445a7504184961174323488b911a222a81fc7290e4e1cac5ad8b5d068e0d043308b1f1f1a0a0a81ec10b13fd40ee2c1834d069601dc06950398f421fa640f87e8a06f2d3458f503586c60f4a819c661163d40c61b1902f8e521c9c5ae872b16b640b632f8b4ea0571d3c3c24b4d831e09e2548cb4d0a822a42814c35d204f162c3f0902590fe20ba811c59d0c3940862bf834d068e0064085501f8af20d341a08158a03b0d0419c873505a5404e32e9012a03716ac31a50198b5a0e7280bc1670261405601a87a50ea321fc3a84f8b9f1606ba809c7290e4e404637484ff0e693e9e3d68fa7070d403e259839ca01b009c1ce500b84ee0632804c72d0e52186a803c7270aa6161a802c5d50d75400e12a818f03dd28de80182db05ae28da801ca3105c2297a7fdc4671ff53f967f2814aa0031c9c31b4fff867215c40b8415582fe05527fec5690e223f644104ff982fe14847fc4ffb86c60f527fcc5470b0d3fc623085471fe23fa42c383df1fef13541bd46578e5a11b432b4ff5836607ba600cbff18020d3a7f9c72d0cad3fc628d851d06f530fe6208c3f069d3fbe1ef84468fab1f541984fe988c23fa42c34fed88fa11fc32e85029fd716a40df4fdb9fb60cc27f4c3b9088d1a7e1c780068d371a6c2c8869e9fcf1d3c41648778e9221da7f2c5690f1622344114fe3911a1eda7f0c17f0a5601fc0ab48298e9a20a42b44fdd85c23f727efc56d088d3f7628a85fd04160fc43de8809905620227edc7d31fb3226444b478790e21e1a7ebc59706f131f62ec86ba97f30954176818f17ef2fe45fb834e98f731ec63e834e9fab063c7e9c2ed04f53f462ca85929f9f13542338fcd86c60f72621cc43188a0d3a7e5c5ab0b253f2638b85ab0d411c5638f853f0e293f1e38f87149f8b22343c54fc38e4a19147e0c33110b2216c3ec4fbf911a21527dec87111053eee10a808090272264409480b9132202a423c87f108d3ee67c581aa9f6f20c42c54fb58b561a727d9c5830af20064003800d1f63002420e4add86960d04009801104412b6e39487271f621b1c36686d1175d2b5e396872b15ba2b5c2dc8ada9f07196c7c14fb18e521c9c5c0cfb116f21b163628b809f631b2c35f8b769f5f1f241c24fad903e1fd27d5cf6f0f491cde39b87868e8b1d143d64fa98f5a0e247d3c7450fed1cd639a86590b563e0a3b0c8810ec11cd619c87270e5a1cd42c68637046a06941a382990ae20ce41a681710e521c9c2c786e90e5a163431a8fa58b0615c427d84471f4712cc7d0c02701ed1cd639687290e4e1cd431a863b0b22088c37486eb057a3e0414684fb19952fae0e081cd03922fac63c8f9f8016067a7c0cf81035d1cd639487270e6a3e7632e86e89ef30a347bc8f729e7f0d4c396872b0bb617741cf81c1070a06ac3e4c7f5103e1eaa39ac4fb0e691cf63e4873d0e771cec0014735883e069419c834705321ca4393865d0dd60af42c985ad0b463cfc39a8cae9eff003400347a79efe1fba39acccb1ee60a343e287350f4e1fbc0d6838519862d56396872b0b7a16fc5aa4f9b86c21cc63f087310e5f1cbc0014f998fc221fc3e147a38e8a1e8a7cbc72d0e523e227cac01107fa0dea7c9c05b1ea13e3639687291f193d4e0018f5303191dc643f87709f2307040cf412580b604ec0924f8f8032001a7c6c2170c393e2e2c587a7110220c27c4c3fb0c353e1e1468f678b163d9c1344f858022001a7c1c72b0e4e12d434b4f818f4e3dfe39a87c504d13df609d80e09ef7098c7bcc1af1e861f127bbc7c51eeb1cd43d381ac9ee70a341344835906a162a7b8c7c31edf21fc3cc4f6d9ed63d9c2c54f6b84e2099a3acc87f0eb13da6139858b04ce3d9e41a8f6590a21f2239bc8710e6d3d8e01d80d09ec3031400b80ac9ebf31d40e48cc29ebb1cdc0014f5b90fe1f827acc72b0e4e12c434b4f499e921e9a3a0c58b106e1cfe3a0873f00053d5e00f80069eab000c7a9c79910fe1cba7a8c13b00dd3d3e00b80069e9b0e247a5c7ef1e931cd4399c73300053d1e4188f4591021fba39cc739106720cc2c54f4391021e9a7a0c72d0e4e08c431b4f3f86a632ba59bc72d0e5616fc2de8b369e7b116412485bd0c89) (ReplayFast.packedGroup 6 0x1d402f8af714122c3453a82a505be404406b8bde898b01142108b390e521c9c38e834d0b0615fc2b8834b07a61314322845d089e11544ef8ba7173a033c1fe8446898b0114210802b0e521c9c3958bb7068e0d0442c885f10b61f7c3da84c51412012c57b82a503aa06145e0cc4f050609dc59d44c58f022f0439487270e562edc15384c90201108659c87290e4e09241258af70092277a022c02b0e521c9c3958bb716721c745cc8459098a10845048c05189e302c1da87ff105621743228f3d04962bdc02289de98171ca4393857f0af20d542458bde980b1cac39685e503d6168c5f3c5db0b2e1902210c7290e4e1cac5db8b99098a2ce422c802b0e5a05e415381010f0a1f7c40083b506aa10842f28abb83d6190639487270e562edc2bf8579068e0d041418491090f2cec3318baa88431ca4393872b176e1c741538b99098a00ac0bc81010f0620ac59c84590f0a1f7c40083b3105a21741a685830ae20ce461684870ad22f9c2108abb174e05c422384fd07ca19042f58fb297cf30b439487270b0615c42a0853902be2e9c5d78c6709fa111a243cb390e521c9c5cc845900561cac5db84c502f20a9c08087850fbe20041da83550afe15e42438bde8ffb00643fe4bdf89222eaa3fec02716721ca4393872b176e2f7c5cc85b917ce1ff46614be797be30123fec7270e52160c1a5834d01a2277c59c872b176e2f7c5cc85b9000a30b45f390570ffa02d42cf837707fa302a602c72d0e563fd42f24bdf8e5a1ca439385830afe15c47b189df20d2107c1c7844700320f6c2d1900104463d8c396872b0b0615fc1a5834707b60f542cb85dd036607bc612906b17be3cfc5eb80b517f92f7e5ef80b5180941ae002821507fa0212612cc251e7e3072834c7270e5a160c2bf8019004e0f6c833c5a30c69419642e906390561db27b1c34d0b060d2c7b150618496117405f505f8012001a82ec2a5054e2bdc0258a08a0b716942c950598b96164a82bcb390e521c9c2c1857f06960d1c0fc83db15ee2f0e5e18b98964f12cc0784b098e5a1ca45848b26a0ab2ce439487270bf2018453a4b79801a0ef41bb478f90561e3a539c5a707b92986396872b0b4e1772513cb7914e6298408f8a26a0970d9c0034b79a0962a940898b78a0a710dc1f1504f86c610727e0cfc10c8d412e08c811115713036645828d19a52c263108b09181941262cf8378a08f05e428c80d515e11ec642d87b0a02305e480847d7866204043eb877f90f21dfa821c583069a0d2c05180d097671f5c1984b39868e0d0413e872d0e4e2ce439487270e5a2ed43958661176540fe2cb85daa07b09f40d1503b8e5a1c9c2d686369feb1cb4395872706960d1c2d185db0b323fd431b50378e4e18d2819c1790206030c668c77f10f21da23e7c8990f9d328643e8c9b90561e0a5e1c5bd19a12e4e39687270b5e08e431b4af185c6052a3fecbc30ffa326c1d48ca095cb1cb43938ae50b722bc2572c72d0e4e2b945c9502f8f222082816c5690ed71dfc43c88248e971d2c3b5479191321e42808c1030f16052a7dfc7c510df22044374bdb858e3d9a5e1c7fd075a2f0a584c72d0e521c9c5848bdb17692bc62df8af095cb16ec5724cd180622f9a5edc5fb16192c26396872716112f0e1d38cb2961317dc2fe8b08973700940034b5d879e0dda5adc36116af40e40c5474f8e9e1dba1c0c381169f3d1c2c547b79f7e1eda593c7270e562e6c3948b9d068e0d04330827d164d2d263948727051a404466d4b1f8b46177257fd02706c120be417858a95ab40e40c4478b8f1622343be4a918e962162526c34706820a0a4ffc009044117962f2858d0bc51ff65ef8bdb074a2f9a3a4c85b0ff91d1e0078006848b002c7a740a18e5a1cac39487270e3a15fc2bc8b5d16ae2d6c0508b4908b213142dc902f15222bfc12285f90c8e215c3a487fb0e8e274656a83b48e8f1d1c02f8727149a27fc0508b490b060d341a5802b005e034c4e847478e4e1cb45ab80a1169211643958b5b0b721ca45ae8a9115fe17e438e82450c8e21543a387b70cc22c7c17083470682082c5a5c18505052a46393872d16ae1cac5ad80a1169216e481f872916ba0d1c1a08661163e2a445a585f719a20a0c396872b032e063c2f24ad586aa1242548c7270e562d6c52689ff054e05e40508b49098a1cb45ab8a9115aa01dc4e8824b209e410a56aca910e4e1cac5ad872916ba198458f8a4d13fe0a9c3968b5701422d242dc84c508b240fc2c1857906960d0420e822106aa06140c783b515aa200412481d515bb1d3c3da4a918e4e29344ff80a1169200ac017903b13a1293681f8a4d205e15fc2bc849120422b740034a4da05e1c9c3968b570e562d6c0508b490b7240fc3948b5d0afe15e41a6834706822bfc2fc8cd10cc22c7c24882830216165c006874d83d6067a050c7270e562d6c3948b5d205a160c3a6802b0afe02841ed85b720660d54393872d16ae2d3c5a584550e522d742fb85150e562d6c38e83470682293402f83f1100a1d1c42a8647048a092457f8ad50cc240da050d03306d60d5481f87270e5a2d5c3948b5d169e2d2c2fb8bc308aa14543a6802b0e562d6c38e834b068e0eec0138cd10b762b540fc81f70b6a06fc526805f07e240f44028747104615a40508215010902863938583069a0d2c06880a30142)) (q (ReplayFast.packedGroup 6 0x1cac56f4b178e562c6c56b4aed86960d1c0f881f715d7002c7c74ae38b0615fc1e983db158300347c74abf8e562b8a55ecabf162e2b042dc8abc95c72bac57685b915c53096079902101ed00f62d7803c982f0d4c1c24c13831a1e662c590250f3100f62d6803c96a70af460b4b4396862f2439480a116861b0c5a9403d8b221ca4393803d0dd60b4439a8c131839305e13382731889304e39385910e521bac16887350e5a1c9c11a863b087a32225fcc013033d2eb62f3858a97170d4c7d481ae96f70d4c7d781ae91071b2c2c547398e72220a01ec5ab00792bae396872b17162eb42df8aea957f1cb43958abe96c30b1c6334b1b8b762d8a58cccdb191e1e0c63547ad851a1e0e1638f80807b0ce43c18341046a080c1698339068e0a6401e47838b5630741a38339053230dc1468b190b4630ac61685910b0615fc60584fd09260f942408783035a070481a8ad08f071eb43e88875186e1e0c33e4b1998760d0419c82d3182e080c1638af584463e02572cae517f12bbe572872d0e562bbc3618ad716f616fc5b04aef8e5a1cac3948aee95cb1cac3938b3915ca2bd42de8b96962f16ec2de8b18957f2c6c55f85bf162d302e2c88b4789fa120a01ec167003e00f43fe4b4582ce04da574c3531e992b46396872b15a22d545a285bb168d2b9e6458c0d1f012b46396872b15a22b4c2dc8ace807b001c1a6857f068e03bc01e810a95bf2b9c57485b915bd2bd6395872715ca2bd2602c01f02ce02c25fcc34706720a6460680a097e70a347c548399072162a5f3c00b000d2e46249838895df2ec457785bf17212f7e00b8f7e979f32341468cd696871ca40508b3f0d822d0a5e4c6cf0d9201125e1c5e71f712cc604a809715091e167a3838480af15e42bf8491068e0d04141872b189a330c6658c9d18ea09dc24586a51661015602b800500a910860bb80d70546040a1d9c103076610843c24bc1805e090c0309032976f0bcc0ac43d984ae033a1ebc3d70afa0f625d5c2f70e112e9e22f8fee973b119c28e85868c8b1c943224b9988de033a5aec23f0c852cee2928706961b1ca415a86b682b305fc0ac4b0985c61c0257bc65920b52aee006859716b929d62cd837694c3166c1bd4a4d8ad615bc20c4a09899e153423085868ffb007c05447b58ad240bc0b2476b89820d5c1d8473782ee0b7c030814a8247000c39b81228c830a9c26485690ed603fa022c7290e4e15fc022857909221902022c0450e521c9c3958bb7069a160c2bf857906960d1c1a0800d0022004c0ac80d30506042c53a89df1676282406a8bcf0cc600bc5d5836b1731011602280068edb3e9c0d64045803e0112320cbab0e561db45db4073845e080a023c72d0e56169c1dd903e808b011c02287b500e60eec32040738f6a011c02287290e4e1cac5db8b390afe15e41a5834706820a0c3fe8b3b0b762bdc0fc83bd009601cc2488a0901b22eaa3dac0470e521c9c3958bb716722e642dc87b50ffb31dc3948727068e0d045e047b58e560114023872d0b4e2f9a3c1cc2d0d4a30da3b7c59d1f19121e15281d4808f01143948727069a160c1a583470682011c4ef80d1019e002c3c1876f0b3e0ddc03b903c808f011c00584868f070ef43b7c7290e4e1cac5db857f0af212445d5876d868e0d043b64047808e003c243476d8cc61db22b1c5b10cb63d62243c7fd000d011e3938729069a0d1c2bf810b141206140228b390af20d040ac856314ea035c06a8bab167612442cf804700c2018c5868b9d031e0d8c57b8a611785011e1aa87290e4e1cac5db8b39068e0ce45e48487005a2e6457b836317f22c22022c7290e4e0d342c1857f0af20d2c1a38341008a03444ef8047021605645048a750ac603543b6c27d1675158e5f98bcf016a304a023c7fd008e001a262c3fd0105121e264845d049605ec2dc802f01860ed43b784218fbe2002023c011001e1902022c7290e4e1cac5db8b39005601142dc85bb17322bdc210804b009228244ef8179054e132422e90510e4e1ca459c872b176e01142dc8b990b762bdc02489df009628242c1857f0b6e0f4c210802b069a15e41a0805f008e121c0ac8a7500c20354586818f1675121e02f8b3908ba1ca4393872b176e282426482a702f21c74081878310562174321901f14ea41540318b0d173a063c1b18486808f017c59c87270e521cac5db80450b722e642dd8af70096282402380738e521c9c1a38341050631041388b3a808f1ca4393834d0af20d1c1a08159050629d406a8b3a808b1ca4393872b176e011482e8045084213141e785630e4e1ca402389df02f600ac039882b0eda030c5d3885f0fbe1ed45268abb15ed2e9e59c871d0c8929360e0805f0e5a1cac39487270b0615e41a5834103aa06142d185dd0b2a10741108b9d00ca2c32039c045098a0f3c2b1842116721c7442e8644808f011426283cf084200ac39487270e562edc1a685830696033c024804700be2bdc50482a502f213245d3904517562f7c586807314ea035c42c810305ba1e0c59d882b149a1ecc0c281d497bf1c9c3948b9d16721cb410285fb0c42328c6058c50974f1ca4393872b176e132402f857f0af201dc03a8b0d14ea0b7c5ef885981ae144c808456380561ca4393872b176e2ce41a685830afe15e41a585630ac2117422a89df173a033c024804700ee) (ReplayFast.packedGroup 6 0x3d62576c4d51ff52b9e158900295cb003c7dd4ae385623f52069c18301a503360c180cc8197060c06540d183060342067c183019d054e0bf815282a305fc0a8415782fe055a085c18102151c2e394870a8d771cac35d46b98e561ae235bc72b0d6d1ad639586b48d671cac359417182fa05c238dc7270e351c2639487088e0f1ca438347058e521c12381c7290e052b7e81d834c95a70bcc7f04ad18b5e3d023d7c8790f5d1f7619885691fce1f723e9c7d306612afe19887df0fb9225e0b380aa910716b42218023073920c631f86368feb088c101476d86a61db23e0c8990f811fc67a2879a8fdf08840ff47e1850a09a23c2c2bd0ec708141004735801a0f6a339c21d0401178e1178021037d0e161688202869b0d341acc03d1f050d361a685830e4e00f439686350ae218dc11a8447083e3d0439585e3183a32141a9835909fa0f9439a85db0b260e7c1c287f110e21d8c3c2865d0ce6324a3c2c22303f604dc09a815b00fe2ff402c809c8e6b16642ca88968ce70d4c01e872d0e56176c39a839f0f090d6601e87270e5a18dc11a8f410bc63214647834d0b0618d42b88447083e1ca464584fd07ca0fa433983591f3a324a339c3e506a60e241c2849307520e942418bd71902163c339435986a61fb43f7887f11021f8441883590e6a07ec441435999160d4c2c78abf0902320424283a506b11cd639687290c3a2eb464645e3869a160c393803d0e5a18d42b88637046a111c111841f1e820d1c19c82990e6a178c3fa803d1e7e16642ca84fd112e0f922f1c5830e4e00f439686350ae218dc11a8447069a1cd47a08339068e0a6411185e30feb32e465f828d09fa2d0c15e8f808bc7160c393803d0e5a18d42b88637046a111c1a685e30b1e1fd42498b468feb0d4c01e87270e5a18dc1118635083e3d045c5838915a230343fa8b488bc70d042bc85e30b061c9c01e872d0c6a15c431b8235088e0d3427e83e503f6314409a45e38b061c9c01e872d0c6a15c431b8235088e0d3439a84fd07ca3d0419c83470532088c20f87290c3a178c66d8cd5051a1a945bd8b5515a5178e39687290c3a00f41a987270c6e088c7a085e315be2c6c6694adf86720d1c14c872b0e520a34050867116a21b045ac4ad38e560d2c1a38ad31f6607da39ac7290e4e0b4461686ec8ce73e5c7d945e386a600f4393872d0c6e088c31a841f1e822e2c1c48c0d15a21fd21a6c03d1f0619cc1a6803d0e4e1cb431b82351ffe18d420f8f410e560d1c19c82990e6a30746428c5906a601742f185db073e1eb67a583848bc7017464285990b2e178c5748493003203da39ac673007a1c9c3968637044618d420f87351e7e163c56f47358e6a1eb256fc03d1e8219cc2c985990b2e178c1a5901d04020d042ca822115b700247c74673807a3e0c3394ad7807a1cac39386990d2e0a142498b8a8ce7160c393803d0e5a18d42b88637046a111c20f8f41068e0ce414c8ad7191e322c339865d18b21cac394872706820ce41698c93058e1a945bf8b4116fa19dc3608b7108f22dd2339c03d0e521c9c2c98c4518b2322c642872b0e4e160c2bf834106720b4c6498abf058e0f4c64083a5167a2d9c3398b6295af00f4393872d0c6e088c39a8ad70f5b32e465f87ad18bd2b5e01e8f410e4e1cb431b82230e6a2b5c1a98635083e08d419c834705320d347ff8adf19b62c643fa8adb07111fd601e87270e5a18dc1118f410fde1fd4440881f10621eac2c581ab0bce07245e7876f18f12b7e01e87270e5a18dc11a8f4106720d1c14c834d1ffe2b4456dc49318492b5e5738cd495a300f4393872d0c6e088c31a841f051a2e2a3b2c81f0ec9178e01e872d0e56160c2bf834b068e07bc1ea85e2912f0d2c1a388971f6607ba55fc35319161cb4395872906960d1c2cf859b03e2323435286f50bce2ec4579858b0b7a1e1244bc03d0e5a1cac2c1857f0bc617742ca85971f660f52441cadb0b1500f62d785a315da00f238ec01d17cd1c561a685830696034400480ce807b16bc01e463180363dfa01ec341067200f431885a30e2a322c55f8c89189e2e4464982d318b22bbc1638ad70b7a2c5a38ac339007a16b42d585a30c62088c38e834720262b7c6698cb919b60a645718ae511062d4c56881fb0512332c57787151722225c6358899058e214c56b8f3d162d2d4e1a9901319b6163439687290c3a2c6e5f58bc319ad2b7e809803d0b56168c318822315be33546618b9115cf2d845734adf867216ac1a3829916362afe2d685a315c52af6352867c91071cb456f88830b7e16ec5c148838e5a1cac5d185bd170900f62d6803d16a6168c2d58cd315c62af201ecb53007a16ac647403d96a6080c80e803d0b46404c045872d0e4e160c2b88347067216ac31d8cd31972336c14c841f088e0d4c62084fd09260e2457187ef15ca2b4444081a71062220c55f4b9189fa0f9a5a9c5a30b5a080c01e808b0e5a1c9c2c1857106820ce431d841f088e30ec6428353189e0b4c5a98b9118152d4e10187ef11021f145a94c5180fe0562627c5910e521c9c622c4fb0dd131062c883410672120c60584fb05a530ee3378339068e0a6415e901d1816124c5718b1b19660d4c1c487ef11021f147b94c3786a60e2433e87f310e72144439488590a22212616c5010e692c6e1468ad0957b1cac55e4adf8e5a))) (q (q (ReplayFast.packedGroup 6 0x2d9459b8aca972f07240d54b8f83b6067a02bc047073e00f4396872b0b2a176a023cb8f00ae011c1a64b9584ee062a5c7d0850e5a1ca42c1857900ae165430e90690c35015e02b908519852d963b7834b068e2d9202bc35900ad2d9e1028b4896c707240c48b239f5606aa34fc745108505d63e68f6a80af421434f8175199e16dc01e865d20e2015a56fc485179d1a7e8428ccb0e5a1cac39483470682166c30d86a5069a1dbc13d8c7504e22c8c1b3869e8aff0a14132417596c616dc842872d0e52160c2bc834d0afe19cc34f8adf082a186c2c79083071605d256fc59b06ce402234fc69f02e915fe1a6908515be1cb439485830afe15e40fd86210c3a0d941ee8415003a417a5b2cad103e12d8e5b2908515be1cb439587290e4e327466583510d4a2e545cb86c30d7e2d8c2c581fb0fd241f43104b65869a166c56f872d0e522d9c30e81fb16c92d9e2cd8adf007a1cb439485930c3a07ec5b3847708f20de45c6c00507352d965e487290e4e2d925b3c7290e4e2d7c5c786c317192d965b386c116c94216840834ca0bb417432146798d4a19e2841c57f0af2124423f5081807a1cb439384370c6941fe7d68c16a0fb0fa41ae507b910a1b6283cc05d0e7d41de00e839aa0eb08740ff5073a04e0d7a838c59d0b2541be00e8006a0db1fa41ae4b7f80b22dfa5a8c05916a141ae0c48f759eea1e6a834c21d082941867db88270b8d4176548889aa0af076c828505588060f8a828c01b037541261d28cbea08b413460b4cbf982e32fc3f65041874a40a281fc17b1042206c3a5877f01820cb4081503d8aea15b426c84d31fd940ee28d8502a06f004c1bb5035805206fa18dc31b02e140be02582b70215308626a84cd0729307e60f8c210b0d409632e84ff0901170e35285c2a0430944069501f89a6042a80ec88b0fa9404e14281bca0230a340d6500f89264016242847ea007168c2c9500189fe334a7ffc55502e13fee176824d069d3fd62d683989fdf1a942e34fe7851a06a27f2c28d04c93f8635286689fb711a47f94fbb8b523eea7eac46307313eee0ee81ba9f673f6c3894faf856207da12ec0130b3e195c12e8259033d3ea623583d89f4f0a640774f9d89260e227cbc58d07313e4619a81f898f30f3c63c4f8d89662bcc1cd84611f193e3e3f483609f1b0e6c66983c119b53e2e2188c849f071bc437482eb0e153d8e28383609eb30abc35b43bf88620efc1cc4f4d95aa0d7224ac3a506b90e8e1d18495070d3d1e11181ae9e83124c1c34f3f839a06b279ec59707760dda66dc4ed09ea161a66bc01106ed3356423882e99a719742414cbf9eb60d72148c5a9052132e6398835c8523078414881bc99670e7c1b9422b8e1a19fa0efc5a90456077c0dd4ca38d6e1792649c6b70bb9323e0068050991b1d7c3f54c8b854e1f72642c3b7073132062d383bb073131f60e3818898f300347eb4c7788be0dda62cc5a718b131ae3cb833098cf0a340d74c5f901e208262cc3bb073531465a78386989f12141bd4c458b2e00447eb8377099a148c2c34c4189a21ada61dc5970b2530b61388264984b071c7dc4c1d874a0e1a606c8990e25302e1d4838697af004c2cf82051f222f5a5fec28517d707040de4bd787d217ec1bb839f0b892f3e352866a978709cc3354bc18e7e1f2c1324bb782ce1ff25d8c27304c921c62cf8870975b11ac0684bab8db6164a5d3c52d05ee05625d1c66b173320943e14b85881a0dea5c1c26b03352dfe05a806c96fb0e9c1c34b7b88c609747f948318e1a20c25b8c1d103112d8611c81ba96bb0bd43854b5984de2d1a5aac22316a718fc31c4b51816a3d743ad806c969309c45a3c26516133dc40c64af19522190a44cc829113922362cf837a910318fc31a487f8b3e004c1bd4879804e1d1a438c0130345219e39988619e8a0e1a42dc027000d21663218851952220821d9c4c7076521260bb8fe4908b116c5e0464182f2190241ec4c310b11086261842090771c945ae476b88a61daa415c7211611207e0bb8af090331cac80247df8e5631f21b0c35106c11ab639186ac828f05dc0a3414982ee05220a5c17702951c4638f87108e271c7c389470f8e3e1c3a05ec17b01790d6e1a8835a86bf0d441af435d86a20d721c1c35307050e1e1a98386818705ec06140bf82f602fa323c7250c8d040e0bc810281ff05e407f40fd82f203f2080c17902011c0639087008c871c9432147bf8fbe1efa3ffc82b10311f4641587fe8f2f20ac3cb40038fa2000a3e6c7d10f991de63e887788ebf1f443af47578fa21d5a3c4c81f0f111dde40f87768ebb207c3ae4755903e1d52407c85b101d201e42d88068f77216c3dd481590f220523fdc8790ff5201644688048bd322642f4481d9132207241bc85110cd1dd64288774905b21c4424475b90e21d6a265c8810995209e440883c8ea722043a9482590fe2182411c87f107517a642285e88b1720dc2c54569905a15a2410c8270ad1206e41285688fb7208c2b447d9904215a2265c81b09950cc63ed83308e871f6419840038e86000a0bac72d007a40da0b1c17502c503060bd80c087130d4c1c4416582ea059203cc079176d2d0e2a38ba696771ca459d4b418e522eaa1ecc18307b12cf60c18b98898b00442624b1b8026412258cc17b20c12c5e392904095e7009c8074aef807a) (ReplayFast.packedGroup 6 0x187a87cd0f903fd446629491188147094405180cea24b11a480d51238a921b9c38d5121863a0c4c101511f89b6135c58d50ad862a42b288ec63322371c2c37650fb8026167c87d511999ae4374384431986321c6a88bc3130e3543b687683e2a22b18d4889c63d04a7094c7f951118a8a0d3c26784cd1635443e504854d163613341a750ed8026167c87650cb8a8a432a886c2170b3a188a2a8c551063543e611982011793003c10a8bc921de43e40d1510b8dea19b2884c2d1220f18cc37651058c921872881c00521f708040ff819f034643d417290faa203187487fc62b03fd43e617290f8a1fb16b431c50fb861e43e61278280a1ef14ac0ac50f583460ac40cf50f38016079c0cf475f8c061d7c42750f1875a0d72877c215001e2f2415881a2a1db40dc21e8ad707c943ae00581db21c943a601085af047206fa873c523069d43960cf82ed0341438e25b80f4a1c300a41ce50df8426080286ec2eb0401106e1728200882f106c2bb8416a1b70ba410050d9874e0d7281ac5b52069421684285c6a05f137481750bd845e00842d790bd00e5435e27d8cd2a1ab080c17381fea1a708c40ff50d185e60802867c5af0c794336275834ea197133c57750c9846206ea863c2310709431621f839ca1870abc35d50c18596080285fc21d0ce6021c174812b02a942e62da8029217142f60dd90bb83fe0c3415590b4a17306ec1558203061a42de10181ff216b09541738280a16708bc01090b18b5e06ea857c48b06bd42b61868202a15708340ff50a98042428a853c1830302006c00581db009942960c1817d214708bc0544caf8b6232ba850c3e906c1427e1cf8054911b004c178860d1676223284ec61d0c3e0bc4847c5290e0d42167d68840a10308c41015059899a410e2a6834e9ffb16ac38b869696f718dc31e8b7b03753fee17981549ff3034c7f8c25103fd1a361578f590d761a143468fd09fd31a3c7ac4fa5896a196c23f47df85721f7a7c6cfe304113d7e2a783190d2a1c6a66dc3fb07c5335e17a86190e1128ce26f82bb02152726519806300ce2722519ca3300ca26d2667c25f01a51a7e0e685c70d3e06b2665c4cf09ba03d2663c5d120b132be0138ac7896e0e723c5c78b01fd28a626f86ba93e727cc56380d7145132762cc819c99130f2c2f04c7589f60f92626c6591f95311611890749857103c66b4c0983fe0c3c1004bfd8b46192431c4bf38a3a148c2404be38b2a10445cec6490c3d2e4e20083e2807b00f47fd4b57807a3e3258ac03d18892c4e01e8cda95df00f45ce4a09807a282256bc03d1fe12b4601e8ff88b0f00f47f4434f807a161a140c03d069d09fe140833b04fd2b3610881fe95931cc41af4ac59eca3daa53fc3e9069b107c1f1403d807a0d3253ec2bd0405291e30085ff040a423a506c341156d27ee59989fb01ae291a4b6c11314bd1cb602c873e8e572c4c58a86c116211ca63f488688e4f2d5c1af403da10200f238ac41f182d19f61a887408b071e8c5ca45798832004420945718a860c2c7fe456394ce2aac0888b68872713fc0984359941a29fc08c8a7c86970b441004347857a099a19cc74b0f190286413886f0b8e2ff433e4047839a06aa022cf5518f900f65688045007a011c3b78cce808f0d3464483470672158c6658299051a02840238cc70bce00f439687290e4e18dc11181af1f023d0c36189711f6d0d065bb811114e101162c79085008a332c5779085008a332c3968727007a18dc1118635083e163c2c18571088e32bc5c98ad71911011656890850e4e00f439687290b1e01143758ccf0cde011c66385e70c6e088c1a3833919120a6414680a1035e3d0c7db89710d8625b2022c359008e42146638ccf0bce01142cf85970dea2b44842872d0e4e00f431b82230e520d2c1a38c8903e23d7c4958fb8808b42143968727007a18dc0228235185501168428c9d0b0615e40238413199e331c3968727007a18dc394834b068e0d0419c808b072601141f58c0915a207ec6448715010a021c004800f05a631345f181ef18ea09e4095826f038e2b243608acc8e2b1cb4393803d0c6e160c31a90850ae2111c38a8fa48727160c393803d0e5a18d484285710116111c64e8351008e331c66785e70c6e088c2c7872b15a2322456283930d2e2fcc66543938e4e00f439686350726001a562d08515a2160c64e83510af2011c2098ccf057a2b146048059208541be2598482a08742146448047198e179c842858f007a1cac393873f1f0e1f2c6658269050a1a62562d08515a232241a58347068200240078c4d17c607bc63a8279038e09bc5624fa5a0de410a1acc2d10e4e1ca42c786e90ae21cb401e86370c6a0d1c19c8ad1046a0d640b882991f49426e7b7818aa13319843cc818a90ef21dc40d5097805206f284ac83521273d9413250918fd20d7a56acad506bd423e1f4908d84020f9415e84e30dad2ce611181fe808b2ce42fb8044a11700940dd50838712420c3f650898036001a843c4fd07c9420e7ad8360954b1b04552506987fa0f8a804c6ff0fb933562498382870319c41c04cc380520e6a5e4c215001e067a387c6a50e1d2e3e185871296cb19bc3884b3785c21f72565c00b171d1dbe32e859284f72094333405799aa1812023d08506b2332c3b78c7500ae330c023872b068e0d0413d86a504e2)) (q (ReplayFast.packedGroup 6 0x2794016833f068a003c1a48337187e272c623800502fa052453c808f83de27bc0c1817d011e02448518c108123060c0be817f00ba024461e8c4b154e2354097408f830605f40548a83011e30420a4cc47067e0d141a48337187e060c0be817f0b0a15ec4f7808d021e304461e8149015602a4097878d0f7627d47a6820505be090c04383df082617ac10449f5830605fc1f481fb010d27be1a8818302fe1cbc65c8f6f07d22b3c0c449e5832a1e9c4e58c47030205fc4f2817d13de27d40878111140200144fb8351030607ec04383e9197127de0c0817d13de060c05489f7140b024c60849f9830615ec20190be93eb0cfc0ca8345001e0d2419b87a7187e00245e689cb000a27d40c0817d13de311c1a88345067e0d2419b835f0fc63d6c3a9872f006e02340e38c11214a310a4fac17d02fe06543d38c3d026213fc0078345067e15ec0c082830e0e27e43328a0691ab07ec1ef80868f4f065400489cb000a16042b9818302fa16142bd81810f4e27bc46a808d13ea2b848518c1e93eb06040be87a713de05fc4f289cb032a2354087800f000a27d462a8a05026127d63d38195001e27d41af87eb0ef209bc06f49f5830205fc4f28345067e2a2246ac005001e00244fa818102fe279446a8a4101b62b22520c345067e06045204b0f8e5e3dbc0c1817f197206341f48acf840a021a4fac18111aa2f6463789f5057a1cfc3e5872f0ea200dc0e081c703a231fc64f85a9037a0a141378262940b06040bf89e5068a05f419f80f108e62814544c0db148309e44fc49f5830205f44f7817f13ca04bc500811118b51e9e0ca8009001e00143d389f504de06040be80ef050a0d1419f827912b22f024fac005030205f44fa89cb032a00245ec80ef005a003c3d385810ae60d140c1833f0b0a15ec570827904de2a24561808d036202a460f49f5800a065400780090f4e05f40c08a41005a27d406b80d506be1f8c7a180ef050a2b3c5e38b0f035e2f52587c18302fa2c3c1a2817d067e023413c8a88978f060c0be8223011e02a45e549f5800a0654007800913e92c3e8518bca959f0d440c1817f00061cbc65c87eb1ede0fa41af808701b208140c64a418f4e45a44fac17f0f4e0d1419f827904de29023d3c345030605f40bf834903022f4c01680ef0f4e285451681ef036202a44fa8a3a8f4f06040be8bd301de00b41a28183069203543d38ac3151207bc0d880a9161e27d60498c188f4f0d1419f8278832b272c1a2818302fa05fc19f8349066e2ffc3d389f5137628548b68a7917e203548b48a89032a2fda4fac7a713962ffc1a88345030605f40bf833f06920cdc5f889f5057a45ac09789b522c62fd48b68bc70236002c5fd872e93eb2fc43d389cb17fe060c0bf89f5136a459406b916f21221f2a4fac9f5159d2fee8b88bf693eb1e9c8b68bf113962ffc1a28183067e0d2419b818117f62f1c853805517ee45a44fa81b118012fee5f887a713962ffc1a8916322ca45bc5fd87caa2e33d6c7b7835f01b2062a8b7c0d504c545b60c18181038200b402a8bc68f4f06040bf89e502fa27bc8b59165000a03c424984b318061e9c1c3516b82fa05fc15e8111025e2fd25fdc73f011a2fec5f7516981ae03543934bfb800a4292567cbfb0306060402a8bc722ca273c002817d01e20d1419b89fd896a0a624e7c18303022b3c4fe802d139d4596002817d0302459a5fdcbfb000a05f40c0916522cf0a140775165838200140be818101e2124c259876d1805458e01589cb17fe0d140c1817f069206044da89e5005a28b44fa822318020a140d881ef17f606540d48bf114821eac06c9090980306040be800501dd27d60bf817d142a060c4da8005015227d24e5c005068a060c0be817f06920604009800d00222f1c4e589b5142a27940168a2d01de07bc0d887fd13eb458c51d49cb801a00445e389cb038230024e5c00d00222fc40098005068a060c0be833f069206044fa80d501de09e44e58a89158607bc0d887fd161e458e0498bee93eb00340088bc7002600141a2818302fa0d240c088d5135e27d44f781ef006e1d4c399808d21462fba600c011002630048b18bf1066e0d241a2833f17ee060413c826f13f1458e5f8834503060cfc06a802d04f2272a600cbf1068a0cfc0c08c0095c30d140bf833f06920cdc0c08ae1002600445fb81ef17e22f1c5fd81c7145a30064fa80d504f22b0a570c005068a05f40bf833f06920cdc0c08c0118fe2f640078c6f03de311c0e38a2d14f227d408780d718b62b84098847301e145861d683a517b9028e23280a2a2bf0ac415481bca2870eb4352835f2286171a8aec00f043e068a8adc12f0a4205628acc3c5003a0e628abc595200545561d28c16a2a7092c22e864499a30a9c264810119a203028a8c093060e05928a7c4570a1e206a8a6c2ab049e06c40fb514b86a23c028a4c31102e212bc2a58482a28f1354266839aa28b0bc459d51438fd221027eac6571faa3fca8a0c43d07c544fe26886b2a27b1d4401a513b804a0a540df513988de034289bc5a9037944d60ed800b003616642d48fbb03422b2c899c1bd062a0aa401e51318b3e0682897c215040144b61ee839aa25711940694cbf874e32fa5bdc5af16f508b61008203042608341168280a1f3085487c512988c618ac0ff820d042e3fca893c2170b3a) (q (ReplayFast.packedGroup 6 0x2f62bd833f0d7a1c240c1817d02e605fc2c283490302289c38f8c6f18b62a744e98b7714b2280c2a185190702092c123823d16e62b643958ff30baa175c3158b7516be2dac264802f08b60254410903f0e9604ec05e438182fe29642bd833f0d7a1c245bb851905c605f454e854306160604501818313a61c7c0b9858506923fd41988abf113e3f1c3378ffb16e63fcc1c08b750ba62d7c22d84c70fb90e060bf8a590af60cfc35e870916ee146435f817d153a150c0c08a030306274c4bb871f02e619c42648b6f1052116c22886f516be0e045b5838b19693fee0b98abf10be0604501818313a616041a2845d22a61f742db84c90d722dd27fac17d153a150c0c08a030306274c38f858102e60a8c15382a115b22dd45908f4d16e6117460085b70bb219145af885d098e20a27a6c585069217547f94cc981821d2c3a14cc5853a31ae635816498df05f40bf86cf0d86283262dc17d02fe1b044b6c96d154531461268220988f14847fd4c4397e244b261fc353074a3142612c2b3183f13640854c158a42055a603c07f21ed300615a86ba97ff095c0694bfb80ba000a5fbc3fb07c92fd680c90cb1fe92fc61cd846107392f2e80582770b162f1e2f9866c977f19643784b8587ca117c1f34b2787ea421a587c00d06e92c2628e841895c3209c3cd488d843e16748ae840f0c3e22343114acf877a41da2abc5570e352b2628e8b1b08ce4442553c01117092a261fe83e094e715b42b7839d14e60e5a541c26f14f306343c2826694830af41004a3b8b3a440a516c3b906f1281e22f865d17e619746699059090128162468fd69403196c27984b1069e308423f49f98eea1e7a4fbc0091e9d27d61a88afe93df336c2a383e493cb169461d49db8b4e0eec2cb85de93b3081c0c449d7857a0ce24e5c18302fa42a24ddc9bb00b201745fa49bb97de016c60a49b58e2e406a4d7c1af04d223561118a7c910f16bc1188638910316b41ca47938bce162a36cc345066e0a620bac39f03821782047c5850af630ec2c98595083901f603e817511021e4c02c86d9011d220603e817500ba016c36c8bee8f2b16040c185850302013402a800d07a51b660c1817d046a10f4057408f89fa305203ec17509f605fc0c1807d00120204102808f15ca1b6402e8c1918720b1c0ca826f18211b660ba833f09f613f419b82d30406088c0bf818300fa0024040820515ca315436c818d04de30f236cc88702ea13f40c1817f00fa002404183e903021e6c3d08f430fd20d741cf804f00aa006c0e081ab18ad01f644386d9011e05d44fc818302fe2b942b98337000213ec03e805d183230c45e58c390bce10dc2d683e307d21e54258871b0c7a088c1188c2518351e562d6818302fe40641ca800500520e7c0408c1b040a1e5203ec17509fa13ec44386d913f231a403e843718ae060c0bf8ae518da179c5e88c55067e0cdc1f183e9110208141698200910316b42b983370f2a31f41cf879d072a20b425886030e36220203ec175110e1b6482990d3005201f40034887811e05d40c1817f098a16042b985850af6307c02e84fd18b51b6604788870b0205d40c1817f098a16141ea89f900be13ec36c805d18622f2c61c83a711a91b6627e84fb0b02060c0bf84c50b0a0f5402f8c6918da1b6446ac5e7011a020c04083e9040a0d743f2882d0dea1812443c175184601743d3c4fd18b9023e0ba8235011d1e560e38f4c8f2713f45fa46d989fa31741d38bd0867309bc0cacb0904cd05d60ba8195030605fc613805900ba301c6318ae518e60ce46438231206a07fc142820516b2312a19cc17d02fe04bc15e833902fa05fc1c98ccd0306179c662821d029200140404175832a15cc0c1817d02fe16140c08447184e016402e8c0718c60e4c666812f057a05d464383390bce331483a821d044602047c0800522cd0ce60be818100023e1c7b38cc9050a0ce20bac2bd030605fc5728c7309c616bc62282310c7a331438685e70db205d44434339896a03ca0cac235030605f43fe416384de099a0a4c17d03022c9a0a3c2350405043e2d580918cb6164a02bc6f500ad023e0c1817d02fe02a4057800507be020a046c581030605fc2bd8181139602344da89af011e035c24889d6811f060c0be808d137606044d7817f136a0654004800f139600141a2833f06920cdc5e68bbf188e30fc047809108e6275c28984c301de051c19c810f02c630f42a1812f0292276a087c183116605f44dd8181135e05fc4da8173021e27bc58782a3039e0b7407f86958efe2eca19cc7930f2a3f143bf814b065203fa0a4c6952245051e19083230f16052a048c18302fa26ec0bf89b5026227640898c3c811f05f40c080f0811b0654004800f139600141a2833f06920cdc3d38bcd188e30fc4f2802d029202442b0850d0a261c9c56a82dd0486023c4f7808d021e02fc19c8146811f2f34016833f068a0d2419b8c3f188e05f453c808f155102460028195001e00243d389e502922f34016833f068a0d2419b8c3f1396311c0be817f11aa02440988aa9187a045c4f748d5800a065400780090f4e27940a48bcd005a272c623833f068a0d2419b8c3f02fa05fc048813113de043c61e4149979a00b41a2817d02fe0d240c08a2d03de05240d880ee829305fc0be8a15030602a45028a3a8123065400487a7179a) (ReplayFast.packedGroup 6 0x2174405874f0c8a10a406085b70b720df401583db149d06a60c1817f02c2044c4d988ef023a0e0405e817d064a0c2c0ae8307060a289c51c8a490c521a2c52d89f108ba3344016873f14561eac0d881a919221c5c36c416182fa05fc1618a9d02c22dcc1a0830b060e289c3148b10868305fc1618a5902fa2a740b08b7311320d0417185190302280c29f8b7509920a9c5d9818313a602f40b98641144e150c389889d113e20a455f8451047a2dae5b5862b162119060c189d302fa2a740b986290c4e2c445b5823d0a8211443ee45718a862e3a0b0c1810586280c29f8b75176605fc52c818313a605f454e8173067e15ec82980ff8496132415382e30ae205840af833120c6326c07f457185c6146422e824b09920a9c3ee856902ba1d3c58c813b0c8114fe5d982c30302280c0bf8a590306274c0be8a9d017a16041a28173067e15ec29f82a3053a2b6459f8f4d0d162dcc513845d0e161adc3ef83410cde2d7c28c84c70ae12ece161817d153a05fc19f857b0e42414a29fc2c320ee416429f8181140605fc52c818313a605f454e80bd0b020d140b9833f0af60d2419887d51766418c55a888b0f5e2d7c81f8ad9005a1c2c35d83410b6e174c28c882b03aa2dcc0c2845d0bf2030c580805f044140fe161907720b214fc81f507782fa2a740bf830b060a289c3458b3ea0b305fc1618a5902fa2a7419f857b05c6414e3858340a07f0604501817f14b2060c4e9858102e60cc455a87df16bd2ad664d9063098e3fea29fc18313a6091c1258ad91e9a2dca161c0bd030605f40b9817f0e560b0c08882d9137a14fc2ad8565097e131c2648ab115522ad45de8cc9144e3ec47e38abf048e092c53d901b15653f1e2c0817d05461f7c53d4fb18b020d1444f8f598e2219bc35b4cc98b020d1434486b6977b05f40bf82fb06022a3c3d8c68b144d14fe0be82c30222060c4de82d90e5602f41a2817302fe0cfc29f8a7b005a091c1518f59144e2ef4559872508ba1a5417d8a8f0d162ad42dd87b12066030c06a876915161ebc5a584868f630a8c123802d02fa05fc19f834900be018409d8359020608843c081850f62121a34ac2a3048e00b4198869520c63f1a5dec18302fa26f40b986270c522ab40578a8508a22cc417e8bbd19913d6639582a3030605f408889bd048e00b416c81730e3e0c0434a8abf066204ec44f906301861574389453f82fa0b0c0888183137a1cac05e817302fe0cfc2bd8fb10a7e0c8c14e82a7151e2ad47a68ab308ba1a2c5138ccd0cde1a3c558853d0e222274414870b10ed33362c08f588d1716043458f588a7f0b0c088817d017a05fc29f82fd05f60c045428a8f144e06c431986d90e2e0f9c6664899867e15ec385453f858604447d8818302fa26f405e817302fe0cfc2bd903f047a092c5428ab3203618ac3148aa9155a289c88d845b0a7e1c243898877113140fe16181111f62060c0be89bd05b21cac2c0817317660cc43bf90631ff62aa481f87df156940fe161811102fa1cac0c189bd02e63ec416c8bb30efe0cc48318ffb1552406c5598abf112a0cfc2bd870b0586044405e817d02fe21dc55b882b0cc217e45458ae306b1406e2c283490bae3fca7fdc02f08b63fd60818fc78276030a7d8c17d0e4a1c8c5598f4d156929c61ee85d18ba2172c3b742c382fe0cfc2bd82c30e1629c234ac02d048e1a540814a6f80560f6a161c17f058629bc0bf8345067e198413e8a4293ff196437742c38de61cac2c0834505861bb435d80bd19b205fc0c189b702fa3f1c53685f70bf2158c51a89ff17da00bc0168a650bb228ba4ffc1830b0a15ec0c0801913fe17641e78fb1009927fe0c1833f0692060402a804f03d627fa7e3c17f030626dc0c08f4d0ba628bc35fc055005a2fb2161c581068a1afc35b40bd8ae60cdc35e80bd0e360b0c35fc68b0d121afa37cc81b102a127235fc17d030203ca193c17d02fe1afa161c0bd0af60cfc35e870902fa05fc16183270d7f047c08c86c914490c9e35e8573066e1c6c337818302fe27c419386bf12ee044c4d9845d08a2296c3138a528d7f0e0426482a70af60cfc35e870912da1c8427384e5030605cc0bf858506921afc2db8ff30df21f744f181131366092c52d49e3830605f44dc824b153d0c9e2bd833f0d7a1c244b683810ae60cdc38d866f13c60c9a4f8c17d02fe2a840898a5c92db05f40bf896c93c7060c0bf897702260c1c4d98a3908ba18a452d4977830605f44dc845d08a22a7c3138a96870305f40bf818113c6044c4f64327864a0c9c27384e502fa05cc0bf85850692132435f88290b6e21747f986f50c862a7c0898a5a85871af42bd833f0e12060c0be81730b0a0d240c083811fe62dbc1618a9d13a62ddc5018b7516e61c8417182a70992092c22e89770e9e40ac55f815d01ff2c6409d80fe8587060c0be817305860b143958111156a2adc4de89f115652dbe0c1817302fe060452c8a7114de26dc4f38a6d05860b144f8c721054e092c22e8abf12ef217c37a864287031af42b98337017a1c6c337857b067e1c242db82c7070121ee5378111156921de0888519156d1cae0be817f030227c408889e68d7f1c8c15384c910ee1ab21c0c18302fa05cc0bf8181153a274c5bb8a5914062dd43908519054e1324356887b10fa2a448a98b730c4e2dac2a084511051))))) (q (q (q (ReplayFast.packedGroup 6 0x317435f86c517021b1c3668bae8d8b1b4436586c48d9305f40bf81330b56318c05e820107ca185c04846bf86a6060c0c08fb71f723d140e081c7182e427c5e846418c92168c31b453f8cb612c424144c3887a0f9a243c24b0c850e0e125845d10b10d062648c8a8587100c1f241a98462414205ec17d02fe04cc05e8c6307ca0fa4100820504060f9c0be817f026602f46348633086e0d0462e81a918d9015e2f380568353179c1a9805682c30d1419f827c822f045c36486c31571045e5528a9c817b16041a2818302fa05cc0bf833f0af6060405e8161022e047c08c89e1136206a45108725049611741618383144e0d0418087090e26289444d8fd90a162a443ec8645099216dc35d8a228707058408b811f02320b0c0bf817d0352288409080bd060a05fc0c1817d1362117439288e702e60cfc2bd873f0e16289428582db0b161f6c2f6888b0e010c160bf817d0302278425f84c9143a332451142c382fe058408b8119023e05f419f857b05860b6c3858a248587045c0b0811f023205f40bf8537144e14d450c8633141e0bf40c089e10a6628746648a23054e060c4d881a91442117412588e7024202f40b98fc30b7228541c5853f197a3d2c1c141a982c2045c08c811f02fa05fc0d485370a6a289c3138a188353058408b811f02320b0c0d4817d02fe16141a48ff31132289428587210b6e060c4d8818113c202f42c0834502e620a440d87b30ff60c1450a802f076a0d542438a231e9a1adc02a89ff17d9121e0be817f0b0215ec32f849114350c160be817f0b0a0d247f98899144a16dc0c189b1030227841a2833f0c82406c5118a0b0cc200b4123848716962842161c17d030205fc4f084c7099228543208a228353045c0be8161023e04640bf8899144a0b6c3908183136206044f080bd02e61574228845b14322854313862b0c82289c5078a23060208f41538fb2822f058405e818302fa05cc0bf833f0af60e040d48a1313720b0c18289f1054e045c2ae845d08a22a7c54b86270c561c2c5138a8112da0c2411e82e31f65045e0b08381060a27c426482a7058605f40bf81a9142614340c189b9017a05cc08b8a270a6e20a42b4889d0e9e40ac2618713064a3fec3778a93005a406c53b44c382c20e0418289f1099205cc0be817f0352284c28682c3022e289c29b882910ba22740c189b9017a2a7c3879152822f0b0c0b08381060a27c4264817d02fe06a4509850d02e61b642b4902b0e9e0a9c0c189b9022e2a5c261862911322a044b6823d012e197c7fd80bf15321afc54944c382fa06a408b8a97058605841c0830513e213240bf8a130a1a05cc36c856920561d3c3ec880b054e060c4dc85810b0a278c2618ffb0dde2a4c01583db06fa108a08bc2c302c20e0418289f1099205f40bf81a9142614340b986d90ad240ac3a7882910ba0a9c08b8183137224242c083450b0a0d243138633153e278c26186451ff616ec5498a770dde00ac1ed81f70e7e40d43e587e08ddf40ac3a78ff48db305840be81a90a6a2a5c31982028d5305f41c58437152616e4660453f867e15ec32e870b0ddd130e2db81a913c605f454f816107020c144f8817f142614340c189b9017a168c44c915312da217442a9063111620ac32f86610bee17e454c8a87152a14fc1ac4305858605f40d4816102fe1aa426183050a6614dc54d8cc9144d0b0e0be81a9067e15ec39082c2898705f40d48161070216041a284c3098e2a6454986bf0d7619044f1817d153e1aa40c189b90b6e176453b802d0186418c42e86448d7f05f40c189b902fe284c2c2857b00be018c8278a948c8316141a486408d5305f40c189b90b0a0d2422e845b153e2a4c320c5d31fe50c160b0817d02fe06a4509850d030626e41c081730b0a0d2441487db0ad2224c3d98fc50e9e40ac1828a9f1fe63d342e98a771526091c1518ffa860b05840be817f0352284c286818313720e0405e8581068a0cfc2c2857b0c7e092c38586bb0d6e25b42db85a5105617dc2fc8a9506b20c1454c853f150e0a848238ffb00be413c549453f82fa060c4dc8345067e14fc02f80c3005a0a0c0c78a768a7f0cfc2c2857b0692088420e8599031e0d8c2ef430582fa060c4dc817f14260cfc1a480d70cca207c543805f044206140c78a77005a0a8c0ea42c38e162a8a0d4c18302fe058408989b3060a296c22e824b02fa0b0c513871f035214e41c080bd0b020d140b9833f0af61c4c44d889d152219142db83410e1225b4285882909921aec4f84341867e15ec88d430582fa05fc1618a270e3e06a40c18161022626cc29c8381017a16141a481811fe62264389896d0dda227444f850b19b20c144f88f4d0ba61afc5154305830605fc4d98173054e132441486ff08a22afc529823d0c5628e2161c1a9030605fc0b08113136614e405e8581068a05f40b982c314b618a431388991472294c057830512da08f40498451186230e43908717186a1adc4f886a70d524022161c16102fa0604161834113e21a2c66480f28683060c0bf8113136628e422e87250a720e040b984c9060a1f643c89150858706a40b0818302fe044c4d9845d0e4a14e41c081730c66294c04a8305058627c46648a57097e1ed2161c4c905850c160bf833f0af6142c3858a5e8587060c0bf89b308ba092c392858102e6161441487d90ad2) (ReplayFast.packedGroup 6 0x292c34587b3054e1d0c3a5880f018200ac0178a6515da0df421241418dee207a09ec17f017e296440f82db0e42045c0be8a1f05fe06044f38183136e04cc0b9813d0d86289c0888a69012a1504662834114961a2c3d941118d7a15cc19b817d02fe04cc40f80bf14b21b0c513871b017a16041a2811116de1aec3409156827b05fc05f8a5905b61c840be8a1f05fe06044f38133017a17ac2c0834502e61c0444488951fb22afc14e82a714961ecc3458a270a863d6208bc17f017e29640be8a1f05fe06044f38183136e04cc05e85eb0b0205cc2b3856108ae1174228856310f629a4308860d103e28dc0888701112a2afc151829d054e28bc52587b30baa430a088c13302fa05fc36180d58c4e289a05fc133017a17ac0be80d50e56044408b813d017e0c8c1628bbd0f6613240a0881f10ee20ac447877f020204cc06a811102fa060c4de872b022e04f405f8323017a17ac162814110ee207c4158893156a2aa44488a9105fa2a1417d8a8f005600b453d914d0b6e175c58b887a828304cc06a872b0222045c09e80bf02fa05fc1808a2705fa2a1417d8a8f030626f416c80bd0bd618a443d845d02820d6430c8aab00c6145c0b0820b90ba20241f74161830605f44de814b88ba121a0a0c45d00c208243de8fe320c621540618647005600b42db914d14f504f60c1817d0266035408889bd017a05fc392872110f62adc306860f1556021c0318bba822f060c0be813301aa04444de823d04962a1443d8629030605f409980d5022226f4125887b017a05fc12183590c222aac031860f103e1bb408b8673181d02fe0be813301aa044416c872b02e605fc19f857b017e156c25f84c9098e2ac43d98aa919923f1c5138abf1f621af43838c6e817f05f409980d502221cac05e85eb02fe02fc14e82a705422a3c3d98a8b0d16289c07f881f10ee31bc415889311123f6409e853d15621a3c666413d830605f409980d5022226f40b9882908ba1c4443d866f0d7103fe2c0833f0af62c345df8706817f060c0be813301aa04444de82d90e5602f42f5858102e605fc2c28743157e1f5419887bb100e2a4444a8fc519362ad455480ff0d2a02fc09e87dd10ee145c09f85130ac6040c557860d00560d8c43d83dd0b6e227209ec13301aa04440be8183137a0b6405e85eb0ab2190c43d813d103e1c0408b86270c522cc4556413d830605f409980d5022226f416c872b017a17ac0bf860f0c1a0d64555806104161cdc8b483f0817f05cc06a82d90faa03fc3a18a910e96060c0be8133022226f405e85eb02fe02fc030806306b2158c308848710f503fe0c1817d0266035408889bd05b202f42f5817f08ae11742b1887b0c220d640308f8c81ab060450180bd0b02035414e82a70f221a343d940d58302280c07f80d502c22c8207fc18313a605045808243027a0604501813302e603fc2b2855f09921cdc3d9878f20ee0cc207fc33f0af603fc5bb87070306274c0a08b0100c2090c0c08a03026616040be817f0b0a21145af814b0ac2145c28990330ac62db4015802d06c629c456c414b8306274c0c08a0302822c043c5873681ff03fc3d9865f16da1984590818114060a9c0a5818313a605045808061048604f409980bd0bd616041a2833f0af60a0c248818506c6082c5af8ab50f7903fe0c189d302822c0412180ff16e61c8409e8181140604cc2c0834502e61aec83b88190ba62b645af82a3156a0cc20a5c18313a60504580824301fe2dcc0308181140616041a2817f16d2021c0a587b30d7620642e9916d15b1052e0c189d308ae05045808061048616041a2833f0af6198432f8b2116da0a0c248818506aa3f720a0c18313a616041a2833f0282207c0a5824704962b645b988190f6619845a68b208297050440f818313a605f454e80bd01fe2dcc3088b6908ae018c0a5874b017e024c04a8b6a8297060c4e980bd0282207c07f8b730c222da4031818114060d1419f878d208e1b2459040ff8a321c8409e818313a60604501817d153a04cc05e85eb0b020d140b9817f01fe11743d986bb20ee16dc58b885d10be2a448318abf10b20a7456c87910fbe1a2c5af8a27098e150c4104141827a060c4e98181140602f4307861916e62da4031851702821e340a582dd01aa2c8216ec0bd068a0cfc36441418306274c22e824b017a17ac578413d8266060c4e98181140602f4194832b05be050416e813d05c62c045908b770c1e2dcc44f802d15c62b6244fc18313a611740c08a03017a17ac2c080c32066418c264885d0f66191c2db8c00913b092c22e8fc0913705fc0c189b714b204cc05e8243049628d4307887a90a311744288b1691331f6c40283ee90f705f40bf8a6d02222aca42cc02d0546030c0a08abe8d7316041a286b90c9202f23d9c1330f662dd240fc13302fa05fc50647e186021c423dacf7d0ee21cba3d9c17d02fe21ea3c8c13302fa05fc59f8a8d02262922387c8250cd91afe0be8181000a03c2050c6a50141184e3098baa826702f435f813307ce080c10083e50c32441a37fc5950c92455c32086db0c3504ce0be817f0266318a36cc717177d1b2e2d18c3a8d93085c14146bf82fa05fc099908118ae05f40bf81330d7e318a362c21704011afe0be817f02661b246368573066e1c6c05e83e7040608041f2841f0446085c30c843718aa)) (q (ReplayFast.packedGroup 6 0x17ac0b9833f0af620a4449882b12da1c1c32e86f082070cfc2bd86bd0e0e316a07ec0b702fa05fc509850d030626e405f813307020a9c2648723017a17ac0b980fd020616dc3248851153d040e0be817f1426060c4dc858102e6161407f8a9f0c4e25dc3148a970fb215a4540880b0e9e40ac377809708523fec015837d07b62a4a07fc5eb02e60e0a07ec17d026602dc1c080bf017a17ac2ae85350a662a5c54d80fd0c4e2a7c0be817f1426060c4dc82a7099216042c286a9090e217442f8ab50dde29bc54940fd82fa15742f585b701fa191c3248a9e81fb05f429a8a9709ce05fc509850d030626e41c082a70bd60cfc2bd885d10aa2ad44458a931056172c4b687070c2618cc37f40bf816e04cc05e85eb0b020d140c1817d02e605fc0c080bf0226143408c89b913da2a8407f87df0d76206454985b701fa2a7c4f184c70e4a2c5c42e8ab510520a7429b87b10f2103fe05b8133017e044c0be811914ee04cc05b80bf023206040be811313da060c4dc802d048e2a8405e85eb0b020d1435b86bb0b4a03f407f80c300be018c54a808f0d0a1a0c07940ff82fa060c4dc83450b021aec07e85b7030227b401682470af61da4831877f0ff62174210864715322a7c2e98a93098e274207ec45d08b62a7c2e98a92817f02dc09980bd0bd616041a2818302fe044435d80bf01fe0e044d980fd0206117422d8a5b0ba6293a081c18302fe26cc515802d048e040c06040fd830605fc4d98a2b005a091c151817d14260d142c086bb0b6e17ac0b9833f02ba192452d8725162e227442e885f19362b7407e81d5030a09d41418a3e8207060c0bf89b3145600b4123817d142614e41a285810d7616dc0b9857b03021da4831874f0ff621743238a5b0ba601545278bb9098e0ed42b483550a0e124452a40ff868a160405b86bb0b6e03fc3378133017a05f40bf811f0236282c08186491441040e0be818102fe04cc05b811f13c2060c4d8802d048e0a8c4738121017a17ac0b9872508ba2c5c429885d10be3f648318add0186075439d8f5d0eea1d6c0818305144e1b3c3f0410399360a8c41481030a12141c7be818700dd02fe09980b702220d142c086bb0b6e02f42f580bf0fbe04f40c1817d02e605fc1c089b311de284c52d8a4f023a14e4392845d162e131c017885d0fa220a41da85090a0e3e6a09ec3450b0202dc35d85b7026602f42f5818302fa05cc0bf81810242047c4d888e713c2288450a872508ba2c5c263802f10ba2a443e883b500061fac08d88210a123d8a08dc0b7026605f40bf85370a66289c6648a1c822305f40bf89f1023e288a07fc581068a1ada05fc581068a05fc05f881914b902fe05b81330b020d140be817f023e206451140b7826616041a2818302fe02fc52c89b701fe091c1258a2f10f602dc40c87b2816f02f405f80ff026605fc52c8183136e092c43d80b7065a06044f384c9020202fc07f889b103e05fc0c189b7048628d405e813314b2092c43d861114ce145422b832b065e05f450f85eb02e61df43bf888b10361c042a0811114d1045e0af902d020102de0bf8183136e091c517823d147a090c51a818113ce0d141a4802b005e02ec05b8a650bae07e40fb821f04722fba07fc17f017e296409982bf02fa05fc09980bf027a03fc50f8183136e024c51e809514d218cc513871f0236057c52c82ff0302279c2c0834502e6045c0b287b302821f4c7ec8f5882cb132415387d6822f046c0bf80bf02fa287c0c189b701fe024c51e813302be04f452c82ff0302279c05e834502e60d24015802d005e28bc53281170f661c8c15387d31fb205843898a270db618bc663907103f1046e09e833f0af6046a07fc13d067e15ec07f811b8d7a1c1a07fc17f017e2964099817d143e046c0c089e7030626dc47d80ff005600b4517873f0f42059416b82d5146a06245218ae7031e01cc60c4165830205fc05f89e7027a060c4db80ff005a28bc0178a65022e1ecc153872314b205f450f802b05fe02f42c0834502e616141a483310f2e05840b286db198e0f6c0fb81f90b6a41c20b2c17f017e29640be8a1f05fe04cc513854302c9058619f857b0e0d045e2c087de81ff16041a280ff05b205fc0c180bf136e045c0c08cd113cd03fe0bf8183017e26dc08b80c120c606044f380ff19a21eca07fc13d02fe02fc52c817d143e0bfc05e817302820a8419882d705aa28d4521861501fe1a040b042a182fe02fc52c8133017a05f4392871f178a21ec51386db0c0e05863438592828306040bf80bf13ce0a741508a4b14861a2c07f413d822e05fc05f8a59026605f450f811b05fe060c4db881f027a156428a85110ac629ac0a08161144e1bb416282e301821d9c16e8fd916c90b8e0c0817f13ce060c4db88fb005e299465c8363194d0b760bf80bf14b2207c16d872102fa287c17f818113ce16041a2817320c60cc415382d98d6e1eca162c0bf02fe05f450f8183136e02545348093147a04cc0b08a27027a050408b8a59017a17ac315857120ba21ea0b0c17f02fa02fc50f8183136e058453482c5012618cc51e42c5817e05fc40f813d02fa156452c82db0e42287c17f818113ce05cc6628a4b0d161ecc1538c6a82c305fc05f881f027a1444535817d026614542b1855914b20b6c3908117143e0bfc0c089e7030626dc0b98095198a) (ReplayFast.packedGroup 6 0x13ec63a82c308023e0a1c1c43720a90d662c6843709620e541f18b9307ce119c1ac420f841e08a40ff438186c229fc1c443598b5628021a0c35119710cc62d38b56848705e41d9412184860482197c17b229d0cb61878bc886570d445ad413d8b4604f2194c35300050c9e1fd89ee864b2ffc7fc4323a17240d2190c5971911089e11390aa817b132405e41f580422d820f9c1f5068607ca18fc3cb14090c2e10b8a3a861342f487443078cb23f22182c6591ff90c0611890ce85ff16b41df4133804a04ca08dc59d02350bf61798c0685c7135c6004149804e052216ec5b521c10b662d3915885af0c7c2ab42d58b6a330a162c35322950afe85391348547136c3ef42a1857628a2148c4d11fd10a3e2388cce84eb166c61542478626448a11ec52919ad087e2cf903683ab009414840798a4e01e20c3c52d168105ce1f483e282cb0eb41af416188ca033a0aec36107d20f946f641418b6a164a09ec6490bb904ce2d98297037d047e28f8706823b0bac37187068237003c10f819e822f08fc322411188ca03440678009000e022400e8b4281ff040414787cf0ef503f623083e281873f4438540bf86d2120205ec2a70d5902de0be817f017a17ac09980b70186046408f8111144e03f405f85590aba14d450c80ff144a0b6c3808891152205fc0c1817d1362189c2438a2081ff05f40bf81330222289c05b80c3023e046405e80fd017e14d450c862d02c21b6c2c98615040103f619f857b0d7a1c1c19340bf82fa05fc0998111144e02fc05b80c30232060408f89e10992060c4d88723017a17ac0b9811706420bf4507811b01fa28943808893105211743148a2081fb02f405f8723026602dc0618119023e05f40c0817f13c2132408b83210222289c17e8a0f023603fc3df8325030626c42f5817301fa285c090811d06b104860328208823705f40bf833f0af6142c2848a25142e18bc3098706822f05f40bf8133017e02dc06181190302047c4f084c9030626c439180bd0bd6045c42f811b06b20b5c12180ff0ac2142c2848a25142e18343218a2081ff22542f5817d02e605fc2b4870101fe289208dc17f030605f44d88173023615a422b845d142e1844510411b82fa05fc0904117817e04cc05b80c3023205f40c0817f023e2784153818313621c8c05e817302360d6408b81218a1614245128619142d045e099817f02fa02dc061811f02e602fc3918119030626c40c089e1054e046c1ac84c9017a17ac08b8a25023b183c1c18a2082370b5c1218abe822f02fc09980b7018604640be818102fe047c4f082a70992060c4d88723017a17ac0b982db0e022afc449824b048620a4510835908ae184450b4111817e04cc05b80c3023205f40c0817f023e278415384c9030626c439180bd0bd605cc367853706020444512850b05b61c04449889510522afc22b845d0486285c510861106b104460618301016e14dc36780bf026604640be818102fe047c4f082a7030626c439180bd02e604442848a170c1a1864510835904960b5c7d94111817a04cc05b80c30232047c07f83010a6e1b3c05f817d030205fc4f084c90e4605cc60640ff82fe060c0be89b108ae117450b860d144103f630c82008187060c0bf80b7026603f408989b307020cfc2bd80ff0a161424283896d14aa1c1c061802d022228aa061c0bd026602dc07e811302fe060c4d980c314b6117412580bf07020a9c26485eb02022bc43c0411182fe29440c189b3005e04442e88a4e8223060c0bf89b30b021614015802f1f9a293a07fc18302fe02dc09980fd022626cc0618a5b0a7202fc1c084c90e4603fc05e41038e7e03563e582668187060c0bf80b7026603f408989b30a7202fc1c082a709921c8c05e85eb02fa05cc08d80d51456040c2b4882110521d3c4038893022e28c412180c314a21834088896d146e1b043ee8a27060e18a451c411782fe0d1419f860f12da19845a68a3e8187060c0bf89b30b021614121806501860fc4015802f06aa293c2eb83dc8223046c2f5817f0c22183451b870112d9040e05b813301fa044c0bf8183136602fc1c082a70e4602f40be845708a2294452986111462189c1218a270616040c08840d5817a04cc05b81130236060c0bf89b30a7202fc1c082a709921c8c0be8173022e115c2288a5114a618344b6811d0d82035208ec11302fe060c4d98173070214e408d811708ae2944306896d0c2228dc01685eb0e02223c3bf8100823705fc285850912da18345284117805a091c08b85690e9e0302088c18302fe26cc2f581730ac2115c52886110c1a28dc4b68abf112a1c0207ec0bf026602dc1c082a7017a16040c1817d02fe15ec4dc8a1301fa29dc016811b144e0444081845708ba2a5454f86110c1a0d6437682df00c2303c41e840f09222a6208dc17d01fa29dc05f80b7026602f44bb838102fa060c4dc802d048e05fc509850d054e132439185eb02e61bbc42f85690a6a2a5c08d8627153d046e2dd8b1681fb05f40c189b9026602f40bf80fd13c6090c11e83591502184454a84570c52044207ec0b702fa05fc509850d030626e405f813307020a9c39180bd0bd605cc07e8a270206044422b845d08a22a5454f8a970c221834315835912da2a0416f870106124072088c133016e05f40bf8a27020614dc509850d017e0e042648723017a))) (q (q (ReplayFast.packedGroup 6 0x1204371832b164a309c1a7864f165e38742fd8b591ba105762c68dc91be209cc0ae82850ddb00945f4415d86a2099484a87cb0bce1fa46fa8ded09f60572371c4fb07661a341a78b3318621bd461c46db84a20342364c51b09211ae624f83c105a91abe250834e8d53062c34ad0930f3d1a3e32784670bc91a3628f870286570d541f48bf30656104c0e0857d0c9e119c651468b8b1a080c0ff81bb037e078485690b4864708c419146138fd61e8c3e686128d0f18ac31046859ede3d6c412818b06be16fc3354683973219b2340c20521a5199e17587048c8b1c5c34c462f8f421f2c309c18b0382404c132460d97d6062a2eec43707ce2fd41f145d5846204ca2e7c2b90d75159685f83e48a870e9c1af450d804e0f04105c4a70735072e3d0818a8257146c29183e48223044428681cb0222082c7088dfb096604aa243c67320ea0ed615e8af48707135c359412b8b1a009c1cd8dd1073e09dc39385430392386a088c20b06aa163c2c683b302221214095843707062e4c1f385a10ac6121c1ca85450769121e2c684868ac7122c60843b5869e127c23f412b8916373a088c20b039604ac1a8858f0baa0ed4249856315b6120c67b8111038e15922b1c58d086e4032243c3c10b9e0d3c2a48634876b1754243858d0ac60ed421b8af2876b308c56d8cf7038e450c70985950b96142a088c4eb09fa13ec2858403041e19cc10e83b502aa04422b1c351107227d43d183e907c610dc56d8cf7038e158a243c3b30b1a30d470b843707062e4c1f38e2509e613ec1a784871c5117561d983550b1a306c6fc843707062e4c1f385a10baa124c1ca83c109e60d3a2eacdff183613cc27d834f1c06121e381849f18421bd45d4420b839604ac10584870a1915861d381c7051a1db2299c7571085125e2c7847e890f12142458c110766163c23f84810a8a128c86643b3885a0fdc1f14359892611fa105c20b06b216542998e230baa0fc21c0d04506bd0d6610584870ac20d641c08adb19fa0e8e1d381c706be2b543f182051e8607fc11181aa87430d7c826838687030e0424983a30fd20e821d1c5e706a21e844348bcb21ae37621c0c5e706a20e043d0886917960e843f18f450712107c1f384fb1bb10e861b0827107650d661a888350b1627d441b8fad0fd20e041d1835f092e0e8413883590cda30cc6178515113115861a88e250bba179c7148c7507d20d843f587e70fd215846eb45dd86b2175613b8dd68ba3071c63e81ab098f081459c420b9c02131c6ff85951bfa0e941af87e7106e082c5e744c786a237ec26385e71c0631d41f483610fd61f9c3f48dcb0ac31e8c41b8bca898f0d64105c2771b95072e0958de71be6072c263820b0a6719cc83a8289857a088c7bc420b9bda37c46f58351086e0f8c1f383e906c21fa427d858b0bce37d20e5c533098e37cc2ca8def0d4a379c6f685951bde0e942f582890fda3d6c411882506b6171c2e08667039611543218515041514ce6f98df1098e37b41a885610a65172e27d8c75140e0f9a2b0c58f0926435c2418df509c6179c37a8835106e221433386710da514ce1a883810b16179c6fa84fb18ea0f9c1f4841f21050e067d687e9070104ae09585330ac237b22b8c48b1ba515a628d834e8acf1a8c182456590721e8c2b1cb951b9d15862ca8673057a37ec70d81c904e2062c2afcf6f0f863daa1e2c01d078a0e6a2aec265038e426c3e14559896e155e013839a8a870e7c1e28727038e33e22a0c22320e914ce0958ded090e14362458dd0890f387422dc271077f0d641d983610fd61f9c3d18837178e06321d9c5f50be2063416cc2d90cd90d661a88835107227d441b87a30cda17f40c642d9906e1e7a0e1ce210bce3872095c1c30b1e0ecc1df8355025616840958359090e09c422d82d886b3142c1ac8c390bce30c2285ce190bce385222dc48b18220d646e742d988b610dc1f182d907d20d8419587e7038e20dc67e910b1a01116e70c8e150dea116a243cc1b06b237e21f8c1c9074a1c9a144c59520aa37bc20f91548387163c24381c307660a241f845078e8a3d9c273c8d5035d0a26095848b051237642f38dd4851309c41a888390f4606341028201057a3db20e2cf6f1eca29e20e1c58f07660fc41aa812b0b4209c427383e307d20d844fa832b0fc61fac3f381c3038a3d0c3d18837031a19b410287210be60b840ff8c2f0412088c7f181af05121f52273c27106a2163c2c6841f085a10e427385070c66080c0ff82bd040a06343cd879f1e8a3d9441b838904c619ac24982850d461a72283c58f0b1a141c1f283e906c21f8c3f38f45106e0e2433584930d461a5a283c58f0b1a142c2f38c310a0d142e2c7858d1872141e275834f09421abc34b44e7883e163c2c688351072162c41b87a31f5a19ac0c58389182e1a8c0e08493073e1a5c31385e487e30d442c783b3025637d46f886f50bce20d441b83f1098f122c6e443f187e219b2243c58f1bce0ecc243848b1b950ece38b83b2890f09c40958e031bfe1bd42f3845b8cda21a4432886b0fd220b47de87a306c2291c2fd818c8257083c0954457850a1c343504429874e071c393412b880619cc83a82c3043a0ed4088830f02560b4a10cc21921811086200834e87e309cc6e443bf9bd630641ac43b5867a0b9c174811187ca0f8c08880868767) (ReplayFast.packedGroup 6 0x21fa252c5b1094929de2d78be8827b165409e450d8b4e14321e2c5a7078915662d885588613272c1844a7190d22f2a2b2c4030ac929be2f38e7e94db08c48584a6b88720f9a534c2290501299e7af8b7a94cb08548694a5f8b1a08d421e81ff0c720f8c12c8fda886f10dc80c4737801e1cda2f1c0210bc507f615e81fc94bb29fc1ae4a118b32284252dc5a903c6181a039c0210b5201ca52cc1eb00160682512c265168e1f2c10287e91449295e1398e5894ab085c100861f0c3a0ffc08e422f8c92176a0facfad0699078610e862282e70d440b94073a14a08bc03981f503fe0b3c0f090b4935f26bc3fb4a53874a07243b64a518d461782527c1dd226d292e266869c8e431c7c39086d4949309ac070489586a22252515ca2b0ce60b0c28f811c945708745154a118b522842391c5e70e45291e18682d283bf0ca40ef4a438a9228fe3249066947b086c51dc2c9040128e6146881e946f08141dac3b5040128d632485de9463086c10082eb0c3928be2458bce9457100c3114a2986a221da513c1c9098d139e2738f72898f131c7b982bd0402080c102822303123eac7f344c78f8a1f0c7a18f6f098e3f9a50acf87142a20e2512d0a10c45288e7cc8bb08f5f085c86941d38f5e074a510c21d17c5287e28f861a943b09f410b81a294370ffc27883e494331fa40b24a178e8a1e8c3ee46958d2a2e523ffc71b06011ab63ff86ac83b7429c0ed4a158e8a139a0edd0eb20ae076c56581bd0342093418a915f0501284e0ee90c894233eec0ee81a12266067a01ed15f0079283e64390f91b2d2836294841c8e6f43e410a873694170a344444a07873e41f2420c8410b8128163e18825179d280e2c7858d096e1a72384c3510e11040e1398351020525de1a88976940308541da912e82a30ba40a8457f84e64252208c2730afd1026204841093ff122c7be4433888210cc1a749f98a020b0a093c12704d127c628083e48fbb07243ee44c7898e06224f7c05b1abd01be02d83eb027601bc1b049ed86a20fac02c8f9a84730bd437541bf888608e485989ed037e02b24f6c443047242cc0568049073120ae3f4882a876b0ed40ff44a5894a0f0c1cd49e398be108a32bc2cf0405194e4da87810ca6195a410c8071041278610282bd0329274e379866c93a31f2c1348101857a420205ec0bd1942040208ac7790f9a000c070811504cd26f64e8859d1379274679685991da126f62ca8ece93733a6c2ca8e98936f0d4c820414f8d46053a1a3c347225d26ce2f38e68936326c42ce859f1b4926c66c2859b1b1926be3a287cd135d25de2458f9a92db122c342406f991a01ba484c3eb068123ee0e48b950f361e7c7a18f65172e23547b5482990521f7a44fc41f1f3922767b78b94913738fc2cf8e54913301646ed47b580b609dc3da489580b6000a449c2072015223e1f58afe9117054417490d08e73179c39c872280a7013459e805291131eac3e589ae82e705cc3d6487d84b23fca43dcf7104cd12561f5849490ef016c39f47618382432204dc7610135049e09387890f95219627d83e690530e947d687e91051217e7ba8b9490b307dc0cd45078a0e20e2415c2711055158e138856290ab09bc24583be90a314041f347ff8ffe21f2422cf75031520f61d283408f770fa43dd434d87d20d3460b482b8f421f2c53c4829982e29fc24a481f84de158a40dc5e717b51ef663a84fb07d21ef240cc2470e2e0b4a407c35320f11f862f387408fbf07243d087ab0fbb06242638b968faf1f2c3d08a828fab1f340e08b8304cd06fe12d81be8fa31c5c31b47cf8b1a44523dfc0f901bd178e852858d045e178c0fa90bb00e507e682290d8837f06ec0df82ab03f1044602f81108f7b0f9c3ddc41f20911c2641a882f1ede3d9454142f385ea1c2203fc08501060bcc03f47b384e6037a3d8c2c70bce3db23cbc1c10d511e461e68b0e83971cfc0e5478f81be27e45ca478d874e42ba3c5c3a7182d1e062c68717222626d23bfc3e91f1d1df611a81fe8ef71cc40b24767887a41a20b9c41f02e60d02290cdff0bce380a03fc15500fe14841f24081810202142958154882310441a747578a8e40ea3a5c4b307351d0e0408bad01111cde0bf818301011cae0c580370eaa1e8220dc2ed08351c8e37a86d68e270634302882d0f391c461d286ff86a241ca322c7f1182d158e1328b470f8a08147a18f4703fd053e2c7858d0c89044613f81110ac6053a37bcfbf157918be2c6862e8ac731142b1468b874e0d02210c3f70841158e1aa85a10ac60094118868a829f0444622814e8de3163c2c686f68ddf0ba40aa46e58dca1bc20a7c58f06aa053c08885a10d721bba37bc49f228e11fa378c2eb0e0d1bbe25982948ddb093c0fc46e387ce2e1482146c98aee15f4248464f8e2e1ba2303c01b03790cae2c7858d0c6a181c37441df8fd60d7a0aec6a121861a5a0a7c111188a053c0ae82710b1e077c012847f09b203d414283bf1baa1a045ac429588fe1b2424141df84e20d540ef829505f304ac24842958b1e11ec27584f30dc5053e251814e83bf0efc70e414f896a0d542d0858d02ba1bb413883510b1e0a1401281d5095e0a540ef832b0af62fcc140814f0c9e11cc29283e5077e37545ac9095040a070c16582f88c9f15dc24084eb09da111c7af8300865709c41aa858f0922)) (q (ReplayFast.packedGroup 6 0xd7c63f8c9f1e7e2f620d8c5850b0204bc0a4804507a602340278ae315ce01f43e7408f8b0a16040978149008a0f4c046804f15c62b9c03e808e809f060c0c0804e811f05f40c089bb01e102360c1817d166242a40be8181000a03bc1428ae70d7e124c0978149008a01f41a9808d09fa023c5718866811f0d4c047408d829215cc2c2844702fa060400280ef15ce1afc23c8b31008a04bc0468ae30f2a002c00481b10e7a07fa046cb310b5e05242b98585088e2b9c35f84790b0204bc02283d30af6023402f841504f21cf40c8823121151cf619f8349044216bc2c9860b110d09e60c1817f1392298c4ea8061160501165738045166205f40c0800501de0a1403e8a7b13a1023e005873c808b001c54e89fd15ce04bc0a4817d0302009400f8af501e6124c25a847308f2168c0bf8573066e1c6c03e83530692455c2c9859904f21ccc5748f43083e0f8c31e83e9011e088c3a1804510c12bd6012812f0b020d1419b80ed0532196c14a4a9d953a27f61a2818302fa0cdc0c080191562013407881e313f92a762d1800715ce13ec54e865d004a164c2cc827895cf0cdc19f80b713e60b4c32e8481153b04bc2c0857b092121866528c6718fd1a561a2818302fa0cdc0c0801f21523e9a097c34502fa0cdc0c0812f00322ac400680f1096a422414c40bf816e0cfc19b82d30cba02fc2c9450390c21f120d0c26f0d2904be09781490b020d140be8585066e06041ed81a10a0611cc23b80f301e200944f282988a0702dc19f81a1025e0d8c1cf833707ca27cc1698cd309260e1c3f98f650a06312a4f9c17d02fe04c20d0c17d02fe0cfc19b89f30341287609882d293e73e942c081490b0a04bc1ed859702fa06044f9802501e211e41c949f3868a05f419b8181053203cc23c90029377124c3e7c35310cd140e139817d03022ec41338285057a2a7407941a1816e04c4240865d05a504be1a9817d030204bc4dd81a10a0603cc0778ab1003e1f3c05b82bd143a309c6318c7300ba2c5a3e7c473163609e61a4834503de0cfc13c817f0302321c6258c7317c22bd40e389f28a07068409789bb0b0215cc1a2857b066e0a6425a865b09062a4428141a1825e26ec598817d03021f3c25a865b01e6120c07880190341272e1fd8a7483430a140d0859f13962c943e541a1867e0d1413e807d050a196c1a9834913ca07dc0d0873d8e7a272a3e7c12f13762cc41a2817d067e15ec19b8181053203cc3e780b717ee2ccc169859f0cba1c2c57347cf8ae6161419b847309f63f5c1bc83750e36166c1ef87ce966705fc0c184c5067e15ec1a48337016e2fdc169822107ce19740ff86331f052cc61a2817d066e060400286bf165f27f407749bb82fa0cfc19b8181004a2a940038285002600444dd89cb0f962c9405b82d307ca19741b78480964b0d4c03e873e9397099413482bd016e13ec4e5826f18a60b1c61e49cb868a0cfc1a4833718f60b1c62a49bb86a6272c4dd873f0f960994625826f18e50e4e2d48c3a825f05f40bf813109fa0e4c0a48573068a060c2c28337030204bc00286bf01de12d47af829921522c8e2238300825f05f40bf813109fa04bc1c981490ae616141a4833703023d5c0038447004a2c8c2c685970b363fcc31c87cf03f61c6c25a80f3050a0ed46434b2382fa05fc0988345000e009419b818106f211dc23980f31f960a6250ec345030605fc19f85850af6004c2cf821f15ca287420c4b21838e072a58bc73d1ed529f653e82669623004c0034b0d850a3cfc580c7a91eca2ec257fc149096a32da57ac27318952b8e57a8ae3192d1a7e352869e95eb2b8c64f83a917b1013e00c804e953b11cc05b481986a632aa3f0d00b091640e41b040458fc201f41028819153a0d440224a9d8d1631c240cc07d06a2081457a8bd28fc31f845ea8b9110311f8603e8a9d0a020d0403e8351074e32d43f08cbc953b01f454e88198462206254ec68b1905206619f858506920cdc101881915392bd67a9827717992bc61468b488c9f19643274ae787ce164c316c62d0dd12b8e8b08be5074e32c256ec7eb0fce1fa43e688370b16099c363866c95b3009c8714ad582ca1ca45e74a598b322962565c39f0bc12b261d283a0957f135c23f483f906e20fa55cc4d309b211fa55bc25b01a51d362cc874c862f0c5c07a42f185e21c1a55ac171003e03d236fc6df0e352ace36f82d69563006407749eb88be105420b85290c3927a62d79050833f16740cf49e78b1a186a360c59f033d01d623580750a56106212fc47104bd079610681e5033d076e2da81da85df0bbc0ac40e581ca001a0bbc17902ee279c4f486c113d51936326909c846f08dc89d4aaf852e2ab601281bc9557146c2a4834e9553071c591818a94d308cc5344aa5804a03ba551c01322612a8677a8ee307d6365a546c12b15192a7e2d586388bbb009c2ee4a9d8c7a18ec2d18ff29537149c0aa4a9982b204d212fc25f019d1d463a881c722e200da54bc4db0d6508be2ca822e952b16543248a938c3e186c17a8b3a95230c146268307055e165c35d4a8f8b220f9424084830a462a3626686e29517146c2668545069d2a1e1bc837b21961202542c547069d2a0e1bc8377099a439a540c46f17fd06fe2d681be94f70d4c39f47ad86a61eb2198c027066128ae2c78a2a83b7006c0ed4a799592) (q (ReplayFast.packedGroup 6 0x3f925d6c40f15751f462d587d09757196c240847f09d612841a74ba989fa0ff41f983f9091a0d3c0988555172104c609b813105d243da5ccc3eb21b12e4e3529060967f2cfc0d54b8f8b6a425a12dc25b01952e0e1468f3e907f1a947f0883f0b8d2e0687a8b7b937607fa322c3a90c8a2dc25bbc1cd1e7e171c1428b658d462d925bac2070e252dce1d68b6896df1a945b6c3ad03a2062c5b5cae10b8d2da6146869e96cb163c2c684b50d392d86249900506bd2d7e075813696b7409427f834b05a201e409a44a7894e0f0c2ab4a5d9f5a1fa452e8c169683163c27e8b4109052cf62598b3c96af19ac412882e88f711ec2414b4d8bce30fa5a5c4b509663c7a533c23114ce29da5a0c58f09fa23442404b3f812e00d259ec58f0906009c23d4b3b89f6120259cc547000a2d0c1ba837b08c2163c223847f09d615ea599c2512271291e1728a46966311bc01d80d0953b133c1c58a9c965f0adc0f74b25803a2de41de8f96964709440674b0385a60c3c0ff47058ed61c1218ec31d0e352a2e2478aff08fa15dc2b5838b16062a9c1bd8481000a00342c8865d0cb60f9422382350aee0e2c2b5844715160a3c0698637162b0cd438d4a8b951602a2589c05b1ad92c46146885e9607123c57a4aff86e62bd62c784808e6b0dec39a83728f0f0c343c34aef85d60a02574d15320ca0302573c2b9050129ce167828088830f542208a728ed70bd486e46e18a9605c2197c32f0ff61daa36fc52308ce0d3a1a4c46b06911b0626f82bb0d6d190e22a864288bb0c4c36f40c188ba0302061c0c30dc2047a18ac2e5061e0a0201ec013005216d40dd909715461b0418a803c95c7336c2cd8bf70ae6272a56bc48d069d2aae42883850a024422552cf9510c22a221c7c38f153b11841ed4a8f87c615cc1f24a8d87fa1a5244cc05b11312a2e0b68167014e2a1e10190d505a52a1683d8834946b168c2ca8a34950716b45794a7989b629a6230834e94c7059c0774a1d9c6a073471e4a1183923412218c431069d0c5e207837a84970c5c0b840c184960302504c5b505ba2fc42a3834e8867151c28d848d08660d3c2b98c7693fb164423f430181e203dc26c830093e7007c0b380f08e97009c3a543318b4e009c579906f09660cc428685470eae2fc4277834e93ab0a347bd49d188be0f1c1bb475788fe1d5c24149cf8cba3f422c3c59706ee101c2c349c9874a0d6a022c04508fd1f263e48388808b0114543403d808a00f24ddc04514d124260228a8291a3011454646e3808a1b8a443c045151d219e0228aaa90c3011454545dd808a1772204c045081120660228a10864701141914433808a10ca2e5c0450b9510860228420845b0114116430b808a0c2a3ffc04521951e9e0228a788f2b011485b4787808a42d23a6c04522211cf60229102865b011419646bf808a443a357c04521f51a5602290ec866301141984587808a2c522c2c045162516060228aee8af701145044573808a2b5a2b4c045200d13160228586869f01141a74281808a0a0223dc0450b1a0e742a38bf108fe1bc42b443d989ae0a8435d829301e90f4e022865b07ce2e1424184390d5d0e361f983e2869301dc5ff4345808a16c428d84b117e22a141ce433f819e0f647f8433781e20c06156810a84f3011400683bd09660e5c1cd858d0b2208ac1bc906f17e6117c2468a84845716341c68376836f167c5fc41b18b360de20cfc65d08f5060e005874c8303047430e417f89262ba203ec22300f905f6315861e829304ec451412f883e2e4205fc0d7119d02de02c8908811f085c0cf408d883e335203ec3531e9206aa027c7f310e62af2026c1250f0e3d72022c07d003204bc8408045029206040be807d003203c425a869518462ac4142812f0ae60cfc2c28337057a02dc08682d304d219743e58777009a13ec1238b22809b0434022814900fa006409790a718e21204242804d00123124601826f1ef9013603e8019025e06040be8ab1029216040c1858513fa013c02683d3036e02fa03ec045029205f40c0807d004a2a9414b80f1011a0a14249808f016f317404585730b0a0cdc4f987a709fe111c3ff408f996e017405b8269011e1f2c39f83511622325a05bc08b0ae6161415e82c7016e32f427d8819088e2fec18088750455023e086818302fe09a43e587890e7e0d4440c8c971666131462484e3024a300a046c18302fa42a4611407d829201145ee8345066e320c046807d0532196c04787c51e863cfc65881ad038e3f2c2cc8c70811f05240228c83011a2ec4624407d811e01140a4812f003e308c641808d17ba060413c807d189206c45d8427982fa05fc0c080b702620af462e805d04d206c63e287cb1e8606b401988d10e7d023e0a48045190602345ee817d02fe0cfc19b8181011e06c4079834904f2197423c8a1d016d0d262c083450b0a0d241ed81f7139d09e62c083450b0a0d242d18c3b0b260f542cc81ef139d06c60228149025e320c0468345066e03b414c90d70cb632f424184e30f4e0b1c13487c50f8e3d0c7de8f3f1962455c3918cb4825f0d140be833703022cbc078408f82920114655408d808a05f40c08285051a2bfc0794045868a16142c0812f029201141e9808d009e023c0128ae315ce01f41a9817d066e06040d8849301e60a1414c8fa5090a1cfc00187ab0fd6) (ReplayFast.packedGroup 6 0x301c56e416583a633ac0c98d9b032e31cc0b289b0832f074c67581931b36065c15e8271038e062c3cd81fd1e8636942cb8dbd0fea2e5a0c9c209004a06940c982710c5e1cfc6db8c6f00ba0a9a0c9c1a5032631ba120c7631691074e00c8f7f03a508261a9820883a709040e983a30b41074e6b782410b1a16dc63881e314b62abc1428dc317621f0c7b781d2848300646cd81fd1efe36920cbc1970f863dbc12089b11b4a09c42cb818b1b7a07440e48ceb0c62366a120c1970f960d4439f8db71682360402e81fd18dd065e12082668327064c02e82a71b6d064e4d88c731b1a064c6cd83a319d60eb41a881968747002c84442e1967a361a0fec20903fa33ac0c98c730ac60d542c78285051a2d146e184b5052907f60c98c730b1e07f4242847f1f4a124c2b08dc283fb064c1d18c728327064c6d783a503fa0e1c3f68f5b157e35ba0fec1931b5e0e942c7849308fe120c28d81fc854f2d046c041fd890a0d543648381083a107c1f18db6832f35bc39890ae83270d542db85a102ca1c7467541658b1e07341d681930f561e947d687e9104605942e384850d4a11fc5e98dc3096236ba0c9c3550b6e16840c9819704823cfc1428047039a40446e182a703fa36ba0c9cf3f050a07342db90111b86064c153cad90542280a0c9c241008e0eb40e6802b06aa16dc2d08daf07ae2b0c0c981fd83fa3eb43f48bd283fb088c3e581fd04cd09061398d6e84132cf46d741d398ee16542cb8da5091609bc0c68205172a090410081ff057a088c7b586830f961f0c17087770fd2209410487b306be3de433587b9054e00cc0e94c7798ee31cc1388dbd0b36368c3e18f6f031a08143e583511b6a07fc5a08d7f20f231ea63bcc7304e2099c63b8db498f708d46b04c779682172c6bf82c71b8126d6258847a8c17163411a81ff0c1618e2195c4370e2e26d4250832b0c961612639c58f0b1a31c46de90711b1531c62cc85951b1931be6cd85e31ac517465a28294811b0fa424283e3011a11fa1adc7a10f5617421a6cfad0fd20d341ad4c6d8022101c1ba4aef89a6306a187c30f15dd2a062358c1a8163007c058404980922a0203bc0771f51186617a861918a12ef6159810a86ff14ec1bf84bb17792c2e54f8246960f16545ce455f8abe31523c0c5970f0215f45484b05970a0f941ff834e887710ec1a74afd873e1c52273c28d09cd082e1dc820a95f710e41a74af995f22bec582866516152bee3318661160d2be657e8afb0cbe2be2635c40d06e91e5e142879698cf0724633487b84de21ec5ca4c6987fe1b8a633cf551729318e3e282648f331e645ca4a15851a285262fc1c91eee30b22aec28d0ab931761a1833b0442316e581820098af13ac1a74c5584e21102629c651163d312e1bf84bb076104862fd812095db151c36f851d07be3fb2128c24d04a2020214ec6df06c62bb4011829c9413146c8a38a0893930e944e4900f070d11060e8818a853b15bc22040c38a3e030a07fc29d01fd312632d8fb482ab003c0aa477b86a21dea61acc3510e1311e26a9030941300a450441bf804206fa5f6c5a317d92d1600c8b449677197459d41db8016076a622c59b1f1109e600e8278987b16b47c5422f8b4608ba0f2c00b03c91e1e1558786977f196c5df4bb98a3a2ee236fc4d50dbd1b9628f86e4846f16bc11b44a5803a1292538c7a114e130e61858006986b004c2cf8a61228a188a619d015035527462d389d09863081c63e4c2f8b5a155a615c54d0a9e18f2613c4630c79308e5d38622865f130419740bd851a02f2610c27104e638e250ec58519a5191e2a58311025a05c2124c2490c8d284600b80b08c1f28443078a1c983714742a2834e98332ffc69b81c91a511a0e341826697bb2f743a6c4f7069d1afe34a83f307f21d3435f83e6982326ec1014c0f804e2fc2563c0230b622b1a4a6c4fb07c122f64a688bd08d62c8a606c3fb0b363fdc4e54c0784e609c46b24c038cb6120a0fac351074a26dc0fa858a865b1674339832d20e930061d4907f17c50d2611a81ff069202b240cc025103127461dd89d08c1f071c0e88e4886af143c229835707d9096612c860f1fe52ffe68f8ebd039a3aaa5fcc35306a23ae2508cd0d1422340a5faceab1d620e947564bef84e220bc412866897db133c268822e97d716645e4458384ee2f3c0e4858310d52fa67be866d0ef221aa2c3c0110b0d2f961f9834e957f0e9485744b78392211221bc3051f962afc1834433995e12dc2d8865b177e3e9459e906f086610da5f1c3530b150e36215838c88f7163c23d4abf8b2a163c1488abf21852f8613f896697bb120c2408bdb89562f66247834e809b016c02640838106311c0424bd581c204e409a4bd38b1e2d861d28b6118392f4621783e293a3165c1cd839913a2165c5d74437804e451c621843706612f3628d834e968b128c08380f482b3405c5a282e902b12f2e0e08aa2886310fc2184155842a07fc003834b0432020404f82510e8603442bb8154979319748014bc78afa3f7a5e2c54b0635026e02c80b501361cca5dfc005109316c4258848308fe144e1ce8bf10a8e146c8a3834e85bf144c03082df109105e629d84bf02f211341bf8bbd8fb22eee409849a9773151c22f834e9767093c1a183350f292ebe2a689089497135c525411586a20452502c273140a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe45f2435783922c42197c5a7139d034e0698ab7051e0d0c64940dd89660372170c6a517c103f609d8e4681cf35b46c48db51b2e160c6dc407980f2308a030c0e700c2018c49940e791e6019447440dd8bd60d441a980dd01ce325464c80fd0aee112459383f51d162f4470283e307ca31d4230846308ca11e42398f09217e367c17082c70996452419788b5114a22e445988a30a2e057c260882106ad0cbe1a98351193202d427488f311ee239c478815f065d13a61a983510515132e4b988b100c623ba07ec0dd094618bc63480fc851704ec72740fd81ba128c31783e481cf128c1fd80e70c5e0f842a68a8b069d039e1fd859b01ce11cc46840e781fa0dca06ec35106a63c042cd80dd0996112420284251a7e039c0e7837306f621fc23083c708de40bc00280111d8a038c78d80ab1b56074470880b5114d073e1a98d3f01f232a465683511e0212142398c25183e396451980e305360adc5a58aa30f6609cc76287750eee258c4aa891b120e259c4ad879f10d20a2c0e785390d4e14248058b370cd9132e1a883531e02128c265848f0231132e06e835306a23c042cd84a309961cd443f8c791d8a34fc08581d516963bac610855c89970d441a98f010946102c08c40dd86a6037472c41139332036406b896b05de240a06ec4af06a20d4c780859b09460374265834f0ec6102c39a837306f631e40898005096a13a47af8a3e89d303bc16b8a3e89970d441a98f010b361014212837310fe34fc1cf83c71d8a3c6c0e8827708822d2c225c6a516d503761a984af01ba0d44780859b09461214247847308ea0d3c2248405084a34fc07d8b4b096a112c1e38655043e3b141c9861f0c3609dc77582050de60b6463e444b86a632a465684a30bd60d4478d86a50d6626844c4850907da2024402885d0fb614dc29a89ab132218cc313894f10762692212c4050792003453a42498dee2ec206ec3531cb20d441a98f01094603742058405023312bc1a740dd8fea1a8c1a883531e02166c2f588d701ba236c1b9837b10fe143c1cf800d1d8a34fc08988d908960fb4404885d02323c6c0e885c70a6600da08cc5b70bb2174c464824911bd044e2bd8a9d151611e48ab40dd91ae1fd43518353195232b41a88f010946123c06e88d90af6153446a8a7504ea0d3c43788c481bb112c2f5835106a6124c242848f08e611d446e85090a6a0fb44018805101620743ed842509d2022c086811301ba23143b9815309960e7c13a4113821a044c08c88c72292234a3fac353195232b41a88f010bd623843fa848f08e6237440388d71122235441588d891ab0d441a98f01094615ec2a68275069e36ac23280631141224646b847311ba123c25185eb118a20ac46c857b0a9a29d413a834f10df01e45d384630c4120ae284835106a614d422583ed100a1f6c3538b4a900f23843fa835306a23c042cd836f080a0d8c25789088feb0d4c1a88f0111b6197c33188e3119e1fd4294840f05e236ac5d39025118a04ec74947f590fe09fa3f8c6a511fd1ee610b88708ec7197424784ed09011cc6245870f105d1ca632e834f0b0a12bc2414701a0de12cc2c8900c8783169c5f883c1073508262d9853f0962082423f46b789fa221a349c5ad1faa2c5488a451b98322ffc28d81d11dc919363268fae86331a4c18c46858b321cda28ac04716aa1452330c3e70c5f13cc62b460b98360f9a303c3ff07ea0d3a2b1c3512051158624589f48a37071c5ff4515839a17121e0c3c1069d140e35881ed0279075e0eb81d90501125e26c80f487df1adc36084d101e90f761ee8b291656197c59643dd87de0f745cf43ef8cc619945d243dd8cc22e821d5c25515cd0d6602184dd07b90b860ab82f70436188216dc12b09aa0d3a01fc03f06490a9e02e8d58841300a4504404f809e30720e9c4410fe2302a0d4c729145d064e60b85c5083e2d4a0b2c43d0c15040614089bb159902860b2859b0142165463b819304e2040435481c91b2607042c681d10352338a080c193014209c40b2859518ee166c0808d930392062c0cbc79b0f3e3d0c7b28f6b11aa06aa080c2850142064c0b2859518ee166c08082710b1a31540c58ce30382181a080c79f1eca04047b540a1832605942ca8c7704e2065c05081d10392074c61687c50f8621bc342896d090a359c2c7847f09262af466e8d6b1ae2006c4da41d3850a065c0b2859518ee064c05081c90b1a07040e881d3167a36520e9c1bd171e006c67240a182ca165463b8193032e02841d5827103161e7c7b28f6b106e1e843f4835103a6122c59e8d6a83a70d84335866d05b6426436385150e02224440383ee814309c42c78727090a0d6413886a903161e6c3d087e90e4e12140e990af06a202842f18d5d0e7e01746d58b411af50286242858f08fe16342588029014235c20e9cb3d1f4a36541468db0832f064c13881650b2a31dc1d28197157e0d7c24281d3041207246b341d3832605942ca8c77074a065c1af84850b1e074c1ac85031859074e0c981650b2a31dc1d2819706be121455f8271050a074c104c18b0f363d1424b81fd892630720e9c58d038207440de801b19b9065e415819382ca165463b858d0b1e41c44d88351032e0e940e987e31e8a307460b8493083e362423f8865090a064a0e9cabf1ac9065e0b2858d0b1e41c417041939b22) (ReplayFast.packedGroup 6 0x3b1478e8dab1e3e42cc1038af11dd506d62a684a3069d06ce1a98589040a21f42ec8f251e46396c76386f50fb903b60ac80ed036615340da81dd894613020dac0ed036615340da824f02b20774267857b0c5e2a2a127c4cd17b10776076821f06ea0dcc58780050b2e07cc076859703b906d60d9815901da189c06e846108be087c0da8aff06e631b458784fd0b2e317437681ee836b06cc22f815908e60f920d9c62701ba0564076842b099e13341f381b520d2165c27e8b1b07c60dc40038c5d03de093c0d981f083df1e540ff90d5066a08820dac15901da10ac2be84cf099a0f9c23c84fd1636189c06e84e9154a00342c981ef03e606d462e8f910f2907be076842b099a05642be84cf07ce13a423c84fd154a003458d862701ba0e4c62e81ef066a093c3ca442b81da056421583f30c1510ae1f18158871b17dc49c425b893e12ac260825b0956127c260842b07162f6c3178afe84b70e3431783e083bb03743138a6681db14b41a88353096a3c1c0768bf903223b84840835106a612d478380ed17f2064477090d306a20d4c25a8f0701da2fe40c88ee1004a1e1c53b41918382131a076c35106a612d478381dd1dc2161c0c88215000e367c0768019003e34cc702825b051a02d4457458784020a240ff41dd8c4e037401281dd14cd160e1a7812b175514b62ee815885db448438d4159858a128c0ac42b18b06243a0acc2b10c4e03741a984b3003e3c8478e82ed08e6123c3818e590dea3e146d581591d26054c3d342ed8562007c17685771f0a0d4c06e84b31e3a189c79086790e061bd447189971cb2035c06c890105de25a2176c3530fe212cc69f86271e422d2c25782b101ba161c1a78f57002639641a98f1d038236ac76289d90f3e20dc3ce882d0f361d4c10385890dea09dc3028fe107d23c6c2cb8373073e00d4296825504420bd4176452d80c214b449e47f197be0ac233cc4d3056e0b143f8810b096a12cc25786788fe30adc269810b096a0d4c16284b31b561fc40258c790ed50ac615882c4900f0d4c4f142b189660ac2402c8e3005e26122e9c5d311710ac625a81c106a63c7c40282b118f23c6c1c8876b227e1a941cf804b132a238441f80d91cb10e461a980dd1e3a189c37a8f20856320141a983911b56384406e8f1d0c4e3c8469f825b016a0ac437a88c2856322e431380dd06a6061c4518e5901b6035c45688a10562407a402c353072236ac70880dd1e3a189c79084b5091e1c0c37a87f11a7e096c3fac0b511851fc61a980dd1e3a189c79086f5091e1c0c374876b0b2e1fc2374c3531e3e0f3c54b86e88fe300341a980dd1e3a189c79086f51cb216243b5837703d60fa476282070fbb09dc38942ed85da25a23edc65b00891e9e09d8900872312d41c84587869e1a9c37b859707b50e462c38391058a12cc25784a30cf30d4c78f80dd1e3a189c79086f50f4e0d3c24786f70cf231e454b851f0dd31ba478d47a7880e0f2455d876a8cf3123c57a86a6858b12cc162439186a20d4c69f8d35093e12ac1c886f70cf20d3c203821e8cf312ac33c81f300523e1237bc011091e31aa2c3c58709661bda1c8c3911f091bde015862701ba0d4c7908f1d1e3e3c6c3b584cf07b615dc89f87030ded1dae1a98f1b1e3e037478e83511e02189c790913f0dea1a944d4868d0e0614942948afe8def1bd4374c6a51351161e1a8835309663c0400885970d4e1ba425785868dd30d441a98f01063e0f1c08c46a7891e2a9a33cc3bb0b0d194e01485b52191189e259827a8bb317644d289830b7a24a22ecc5d9123a16e449345d98b7e16ec4c045d39182197c46145839226197c48a4537876e0de41b980050a6d157e15a8c408a6f117c64244ed95f213b429b86a51e663b4c1038db88a6f3cb476782071b6913b64ca89670cca26a213dc27b0cba14dc276855f0dd214a463a455f8a6e1974276835106a63c0424784808a6f197413d80dd1f060d4c27d83511e0211cc3d38ec509fe197429c80450b2e3c6c29b820504020af4138855f04ce34fc3e287c321123d0c7b787dd1dd514de27d835306a23c0432e847301ba13fc3d38539008a165c78d8ec504f614dc78f913f0d4a265449d8b5d0dd626a415e8665032914de27d83530a6e36ac1a88f010cba11cc06e84ff0f4e14e4022859709421614636857b0ca514de27d835306a23c0423984ff0f4e0d4c762805f0a6e3a4a29cc3531d8a3a4c1a88f01002236ac29bce5902a609dc09d827f11d913a61bd87ff06f109ee38b870d01ba0d441a984930b963c0478f827b0b1a165c2cf8f1b227e3b1433c886d1ede209472c83531e361a9478e8277172a402c2208fe1038207242fc8d3f1dd6269400d8629037509ee1a987170b963c7c38684931cb209ec2748bc91e3513a681284850d4a19e44368825178509ee1a985cb0cba0d447808e590e2e3c7c06e8f1d0a9e1c342498e9309d21214266848f069e14dc1a98f1f06a23c04008840706ee11b41e38f1b0d661a9433c8989134a21b42fb827a8a6f36ac0a9813b0d963c6c35987f089d3172c1a98e930cba0d447808e5901ba3c7438b8481008a13b412387a700223b146d58153040e09dc09d88ed11d20bb4274453586a63a4c72c8dab02a604ec47345338982123c4a68a6906ed143e3b5870a8a1325d44bd865f12f113a662882028983)) (q (ReplayFast.packedGroup 6 0x2e40af890b122600bc46384d907ce138c1638127050a19d418c869b1e0d057e1a8835302be025424d897d1322205c3a483af0b6e16e4129898e85df17741a8804906a6090c0a190551e0a08f4702811310ca3c2464c8c95116622dc226837f0df644644614143847a090c02483510bba0d4c7028113018234cc4328f0917223a2c64c8c950446367c05a88b3116e11341bf84e5028622f44518c1515a6436a172c0c100920d4c1a885dd1a6608f4121844908d211ac1fb81131b3e02d445988b7072212ec1d7853b17761fe2060c2430182119c17280c108ce090c17740c1847a090c06083d305df0d441a980490cc221947848b911d160b1c0c382851689061e111835106a63e041b240c186a20d4c024823d04860f4c4328f0917223a2c64c8c95005611242b7846908d60ecc1fa8d9f1e0a113c0c3855b084620443a782ef0976260445980c10116025418d890a85df266c45d82ef0181061e1a88353030e25fc1d887f91016109c177c08b0636044a0c3c35106a614ec40384230df6050c40687fb05de26140c388f0889f0d441a9898d12fa263c45b84bb07621fe440088130e9e0304045831b121a057c24d43d3803a0e5a1ccc3530a761262177c44d18950b961e186608093177402442b1891a18ba089c8bb131a0254488404987f20fcc1fd83fd048608f41f4835317222194172815307ce4464279862f0972123402482bd0402080c17782b10632044c4d6899909ba199458d83d312d50c665d5831c85630d4c17780010b121c7c158890111ee1b0c2888cbb1e523a5c6d983190ebe3d42158c35305de0e6415886c3083609f44cb82b301ae238a177ce61058e38b2158c35307321b0c4cb80db12d1012624688651722012449b892f127a2c0c20d866512590126246886517220bbc0fd82e705a60ccc19a831104fa088458d911f15460f3402480af05610f4e62e8fd285df25d44bd866512ae09fc88f850885630f4c17785d3056202541ee42e5840a090c4328b9107f60ff41a986af0402446458182e908360b946d78d6b1b66361c13786f512d10b961a982e51cba3a54764813b04de23b2172c353040e3b3473b82e51c710c6647a88f9089e14ec40342ef86a6386470a8d5d1bc20b9609d86f51201090e21c85dd07be08f41a8835305ca0c6420183ff0c0e435c601847d1e0e121436f84d71c9e09cc24f813105ae090c09c8135057a099c3e18825179e08bc781424384e60384121877705de1f2c4b389610cea2ec224fc35106a6393c7838f091b3e3a2c0a9813b058e090c88b88ee863317741a882e506a63c141ef845f047a435c601848308fa3c2478385230e060d3c37a84d7133e26a433a867112e20c644d644198a561bba172c3df047a0b9426043d386a635ac6848dcf016a174a1cccdb302763a5a089c11311c90e4645f88b30b7223021b8c00518b10c864d5899d0cee25ba172c48d08f9090e47c89030ce223fa11ec5dd06420d441a9823d0e1a03b406e839105ca168c78183710aea15f426784d1083a090c2ec437186a60c841a88f0301da221c3ff8c1b08d244fc2ec42e587320c841a8835301da03742ba857d099a133c268841d041e0b942ec85e51e050b96190835106a6189c784837105ca03b406e83e90b1218fc7ed86030bc2212c2c78b41110a120474584e3058e1c8a1ccc32106a20d4c11e870d07223c1c1b882e501da0fa42c483990c7e11a43018c1b109e0f9c3e6862b0406422c15e8f731dc10e66190835106a608f438683911e0e189c06e91191e120dc431a863707be088c1188ee1051a1bd47c086cf13450e46256865b09422fcc1e9858307be449211ec32101da189c1a88353047a153c1c8863f0bba448438d86890d2212845f983d30b061ffc34785d91e050e462ee83910c4e037488c43918c4e0c841a883531e123d7c1b882e501da037437a893d1256269c4b8846910fa18a42d189510372069c770423d8c4e0b9449f823d135a0dc4190835106a6177437a8f0886e30d4406e832106a6177478242e58bba128c313837101ba081410087ff0a8a0c841a8835309fa3c140768c1b084211a46cf82071d722c0c1a8835306760b9464e8f030d7617621b8c32106a20d4c06e8f050c4e3c2410280ed07ce2e1488c81ff0a9a128c210834f1b3e028c1038eb906a20d4c5f9858f033a3e7c37a8bbd07aa34cc40288c286cb08c4770432187e60fe40d9857b0ffe0f9a152c1b30ffe0a941fc857b07cd0a960d984cf09660f6c1b1836506ce1f6c31380dd07224464374425b8dea24aa121c20f1fb506ce0d98523099a04620d9c3e90c4e03741a98b1b036a06cc1218fd7000a00442bc8c811b56396429585291d8a3c8478e82070dea0dc2121c1b3036a0374121825b1612293424085910b1e0e64002890884b7090c00883790b1e120424f8c1a848706cc121801106f2163c240876b0942306a121c0dd08322fcc32d876a836706d41f3862f09a22bbc27e83fd07f20c8412d8b1b07d203b431380dd02a606cc1a9824303fe094c2ec8ec71b5a081c791424386a624d448b8937126224ec46588e9089a0a942df803301ae090a190c3210c5e1b8a190c4d101da168c19043718b1224044cb80db0e2506d62a68b1b01da03741a981b507f21bdc5f9865b09660dc2215ce65040e35b205fc27711da02fc4af4371888e) (ReplayFast.packedGroup 6 0x2ac233836307721d3423e40e5815611f423f84f70b22163c29b834f0af228b203ac4b3004301d40768021009200041a9826b04e22a8c762402180020d4c03a86271e420124018802101ba3c7437a8e59017e1214240858f0e0a25a413f80130e6e001c0758130817f19b43418869057a1ddc5ea407580020d4c0248031004202ac23e8c0309063964242836f06da0d8c78f859104e601d478e840f0172099c3e18f6f104a19ac5e786a31e3617840e08b9518723b1205cc2bd147a2a6203ac00106a600c40108e5904e611f424290011e421bd434182bd04020bf409a402180020d4c01884ff1e4201241f48589004203743ff84731e3a06cc58d86f5080e3b146d5827116e9008603a803109fe00845a18353000232b46548049017e11fc32d8f1f012a0b5c0728e5904e602e205fc00106a600c427f8f2109ee00845a18cad009212141b180931cb2101420382731e3a1a346d580bf0dea21a44c2899f13261ddc3d980e1028a05e203ac00106a603a403a865b08fe39645d882730f86209405f40e9809200041a980dd0ffe11cc78e81b31636101c7628dab040e2d6472c407580020d4c78f803109fe00845a18cad1952012403a82d701ca39645d882730f86209405f80b881cb00c40008353009213dc1b38581063e136c78d80070d4a03a419040bf80020d4c01884ff1e4213dc05f804880eb00041a98049006213fc79084f700422d0c6568ca91cb22ec413987c3104a01d405c80bf890a024c33684050dea3c7205ccb1b04fe25744b0895912be1134244837e80eb01240008353073e16041e583cd09ba3c6c69f80f10d3e01d204ac353050a0a3407b8075804a3baa018c00106a602e472c800106a602e4018804900ea0d8c74980bf1e420b1c13982670f961f1c3c48fbd012a138c23e4095809200041a981250e4602546d540bf809201d41b180310133197423f4075806200041a980b91d26396403a847d090a02646698f20813309cc024800106a60b1c13387cb0eee3df43418dab0dea02562078f1c80eb012401880bf01720004072854b09ea00041a98f2100422d0c28e8e931c2232b465480491cb202642078f1d0d1a1bd44c2899f13262454226809506fe230c09f80751201026600083531cb23a4c0108e111b56054c29a813b11ea025404c88a3164623aa072c51d01263fb205fc0b900020d4c02484071b5611ac22f856f0aee3a4c0108e111cb2054c09d88f51146025404b8535063623aa018c00106a602e402480dd01da02fc0d9857708d600c469f8019191d02fe00083530172189c79080dd1e3a0084708804908ce133c15283cf1a7e1bd408c840d0a5236ac06687f481730124259802701722bcc1cb859106c611fa05cc4b3185e0d8c576847c80930d4400083531e02012405c845f185e02ac20a887910b63aec072807b1ca2311c13f8bb909ba02fa072c0ab188e11f205cc11301720d44000804906a63c040138af301e203dc1cb85a706b20392089c04900020d441a98f01004e2bcc38083970b22152c36f847e81730d44000804906a63c04233888080930004162402180020d441a980490042110c78040218092117c010859701720dbc1b18093175e15547a7801f060102e6024845f022602e40da4113809211140108c790002117c089857507960c7c2bc8fed045e28cc4f94021809200041a9802108863c6a010c04908be0a94000835311061114049847f0cb62f7c78f8d3f0d4a008458d8c211d8a09fc0e8896712360ae435a402180020e7c1b38021000d044e024845f088a024c5dc847c8127148c56b4077802630e2038c585033d00861a98017004211fc69f8eeb0cb62da478f4049812601dc00f8071190209e4024839d1f9e27f2038c11300ee024c05c800106a632b465480ab00e21124202840708d63c746d581271d263fb42428e5902a604ec13988f511f223c45f486fd06fd049e00f889681571474291847c80e3007c1a7848d1fda30140b380710155044e000801f0ad605bc0558071016102e600f904a812701dc00f8093209606ca049c01f096601dc07680dd00020d4c2bb846708d6323c0188d3e80ef00041a883531e0212cc1a8800106a63c040118049073a16442338bf308fe105426a89f7053900c61a986271e4203b478e87030dea230c4c28031125501c6235809f000e01c420a800d20410126011839680030004121823d10ca2e44024835106a602e4089820321aa07fc169807722420c3404989471296254c4828943115619dc04a8e0d195e3812049c23d0486012400080b902260d445c8886504064354169830d03fe01dc1a98127116e24340498fa11c09049e02480010172044c1a881ff00ee0d4c09385dd1c09049e04c80971149044e05c80010486080c060c64707cd02e60008243016200041218865172205b45434001846a08f412180c100920d442ee8353172200041f38bc51d16219478482c708ce0f5426e8187050a03ca000c243000213cc1f34001818202e41218b91063600042108142800300041218b910636030405c804906a217741a98e051a66137c1778113005e25f404a890a8227231c04a88d8817311ac36d400184862e4418d804906a217741a98e0501820b9436d823d048601241a885dd06a638145c8831b05ca198425c80c11a6621947848e8b0002044c0a1905505de))) (q (q (ReplayFast.packedGroup 6 0x17f44c341cf8002073a115c00106a20d4c7848f050dea05e40e7c98b0bf6269a0ddc011011106ce0898001210e0d4c10281b10d2a06cc7648f291d2a397413b900b0f3e3d940dac2c704cd06ce00083e509d60d4c13f8c21034d06c608987050002421c011835106a63c247458f050dea25440fd82c712f5057e2cd8c4517ee057c30f41a78bd600044ad89650bee143c4b4419f88c215a20c3c42f087505e6000893d071a24ca0b7c61f0c36057e17a811e80eb01240068b79164a0ef400e80510456163c232807506e9019e03088b51146019c4544159800a004c62c81f2822f12bc00f816f060100de15883e480470d44011803706a63c0411184b306a20d4c78085ad022e051659e8592822f0d4408b90011e1e0d4c78085ad040607fc10283231dc60af42c4865b1e1a3dcc57887c30f8e3aec4238fbd042e3c2c37a813f8daa20c4300411786a20d4c78085ad0406435408b8133967a1dba08bc2d306220d441a98f01061a3e8a01bc023022600048438223006e080c86a806505a60c345a24037822600048438223022e00dc8a083e504064354032864705a6136418680f2822f00dc2ee8001210e044c8a0822307c60f942a3842d09d6080c86a864705a60cd418680d11f4a03cc07b8a33000a020c24f40378002128c03240238002008c01b81172282088c843813f000a0f8c1f280650a8e04cc06e859b06e613740a1c24b01e104ce0008113026504fe057837506f616342c7848108fe13cc267857b069e11b431c4133a2820f8c1f28b39000e43540ff8203210e21fc0088221024f0cd4169412580222b8a08bc001091a0192089c00118e903665478376812f025c03240af89d62a2c1f04097891a1e42032c3e307ca10b431740378046088c0008353006e003455d8f1b00ca123424780971d8a167c10f80af03822a8c87282e301b21dbc79082f102263c7412e86f5134e16ec4d440d986a616ac2d78f1f1dd61a940d380d912dd02be000821f073e0d4c55d8f1b015e16ac2d78f1f1dd61a942e388430e8a4042057c001043e0f241a7859f06a61dbc79081131e3a02bc38186f5095a1ba2089c59f0ede0004069c217186902be1a98f1d07920d3c0008abb1e421c0c37a86e91256196c38c85cf0d2d025e1a980651cb2123c246848500022aec78d8277015e025c5ca879f106e2f3c336866b1e3e1a8c32d85ab0d2e0c1438c8f21069e1bd42128f1c812f0d4c0e08096815f0d4c06e862701da3c7479087030dea24ac04bc1c913d23baa032c3530002003455d8f1b10fe2c3c1bd8a611d8a0f341e4858d0b1e3c74240847f0b0a03b4790868d20a21bd477581c9125500de01183530446000469f8037043e3b140328f1b03a2025c57f83730b1e166c23f8f1d0c4e03b4790868d04b5025e0e88353090a396413b8b950f3e20dc5e7866b1e3e2d2c351865b0b561a740998285096e3baa032c3530002087c762859706e60ddc5e48e59090a00447908a951b563c7413b86f505b2224a01bc02306a634fc089822300020e7c04b85970b460f1c01b80af10fe11fc1bd8ec504fe09c432d801112b63c7c0698dab115a019405a8b4915e2384414290e91dd502be04b85971792000454a802306a63c7404b83c71a7e044c247834f0a620dac111839f006e168c2cb8f210e061bd44cf80af211624ac77581c7034e3b144b88aa321ca0366154827c815f00044c585b706a60a8c2eb89a9134e12f422a81170936205442b403786a634fc01b84af049d00de1a980dd1e3a03b42d18597000221fc1bd8ec51cb2001400881bb1b563bac0e38c3112461e6c3cf87531eca080c01b82bd01b2099a04bc02306a634fc089822300020f6c78d857708921184237846d0c76025c06e862701da3d7c78e80af10fe3b140e88927123e17dc2fd892b05e6245a057c3530c4e3c8406e8f1d01da34fc00081cf0e061bd4461892b005a238a04bc22300460d4c69f811307b6118423680970b2218e204bc35308da088c230863b08de112478d8001024a3c7c54b86a5131226944608991047e025c2138e11101602bc42982d70906190c36e85f713510496236846104462a7a089c3530002123443f8ec502260e7c26783cb09b63c6c0e88c5504e21e6c3548827050a171c3528c491e3d044e246800106e6163c2cb847f09421daa038cb790b1a2b3a011c0230446044c038858d0b1e0da423f838b0c71046608c834e80e3088c089802300020edc1de804900e2123c1a7843f21f9046601383010aaa152c3804071800212cc024807106f611fc0028bbf0b22039416b8636822700040248b3d06e60ddc00285ad187a2f6c1cd40eb82b20b540f94075891e2f6c50e8bdd0eae0e52024c48d07720dcc1ba80050de1008e2ee80310092008c2218883187a2b1c06e862709561a4a024c0310b5a009c02484ab218901262d68027187a01241de820b069e123c03a847d09de0394370824b0666042a072c33701ed01d661e85ad00920374313838b09621a4a024c20b0002087c1cd80dd095612c45ed8fd510fa0d3c57f833d06861bdc359851f050613b2018c0010b2e0eec2d3837306ee00146408c59228e03b44ed846317b500862cf873680030084018804900ea03a401080310092000405580e5091a03ac5ee85910aad03ae010845f11010396074847f01ca06c42c88b8c81d3) (ReplayFast.packedGroup 6 0xb40d787a91eca09941a88061000209cc728402d86a201841a980011e0212cc1a88061000200b41468f0c805b00b41a8806106a600042ac8f00805b0d44030835300023c042d884331f4a32bc29f8c0f0786151c5e6400180a200c41a9806100663964246848f090a00bc78f8001005a3c7406e859b00ea087c1bb82751d8a001400680791b56019c102818d0f421e7c0248777106e3a4c06f8bcf200203e478d8a9301e219540b5834e80cf000430f828f00cd01d6018806106a600b478e859b00a200cc72c848f000201d404a86230e0e0bdc8a282eb147a23b43398e93027636aa04ac03100c20d4c000802d1e3a01d40698ec50066123c246859b152611b41a78051040a08740c6879f00923d9474984f701723daa03ac03100c20d4c0168f1d01ba00cc246800100ea449c3258a1c80eb01840188353005a3c7406e90011d2601242cd876f00a200cc0178f1f00023b140c682050c3e17241c182e11e350126018806106a600b478e859b00a200cc72c848500021e843cf8777106e3df43368dab0de60782016c05100620d4c0308033090a00bc78f8001005a3c8432e807500921e7c41b8bcf01323c6c2cb8c3b012a0dda04cc03104f64004019848f00c214e2024c03100c20d4c03a8ec500a200b4790827b200200cc0c68049040a430454d409580ea0184018835300a200cc2478485005e3c7c3cf8837179e3c6c2e4827f034d01d6030803106a601440168f2104f6400474985eb0066396424784850002087c2cf87370ede36ac0a98be902761bcc0ab85c902910146018835300c2295a016c033091e17ac35e8703004600c41a980610dea254472c8485005e0004336896910d221ac3bb87a301be038409c80491d8a004c10f86e91a7e014449e818f049a24ac003802d003e2cc44614051800200c403083530066121437a866d10d61e8c72c88690eee038409c80491d8a087c4318827091e17ac35e8703131608145eb81cf036e175c78d404980620d4c0308e59000206344498205037636aa019c051006201841a9800110fe3b140178f1f04e200cc0e080ed0d5209fc4b080950cee0b5c4b5403380c20d4c018800110fe3b14138827f1236012477581c70066003469f4051806209ec04c4049806201841a9800110fe3b1413880490d022d1a024c285004a29da019c03100c200041a9887f06f63b142cb81c91e3500be030835300623964018806106a600bc06e8f1d0c4e3c8437a827300660b1c7498049090a11cc05f404980c200c41a9802f0c4e3c8413980dd1e3a1bd432d800110fe120413f868d12d100ce018835300c209cc06e8f1d0c4e3c8437a80010d06121443f827f12d2199c4ab402f805e196c601847f091e12341a788670a9600cc024869b054203ca024c06100620d4c32d847f091a300c0178867006605742d98eeb1cb2008c1428b01035d00ce030803106a6300c017865b08fe1234247834f09ee3a4c50e8f2110ce008c2d286a1050a0a5c3c18eea805f196c23f802f090a00c41a98061000239640118597078e16941bb821f00223b146d58277009207045ca879b0f3e3d0c41b81ab0cd63bac3518032809309dc03083530bc2177c35186550cd63c7443587a3112500be2428449006201841a98f1b005e11841e48d3f009201441718aa31d8a30840e8891a80a300c41a98061000239643378cad1952008c0198eeb039a011c48f8929124a24843d587a50d5614ec1cc87771ede204c5ca87d91d8a145c5248aa2809301841a98f1b0afa396401185cf00663bac02387a91eca104462440338cb616cc14b869c805f00c403083531e3612142be80011cb2196c011821f1d8a09dc019802f03822e543cd879f1e863d945cb8eeb0b66104434e402f806201841a98001043e3b1401185d908e200bc07c80df0ee61dd47a1879f172e11047758d3f001a006c028402f80c20d4c02a8d3f03a2229c48e802f119100ce03083531e36121433786a30b9e1aec15082e3055e19ac467896112b2246c4aa886b097e00cc0e487cd04ce0bec07f4031800201240188431150500c601880718966220a018c0eb0002123c2bb806100e201d40248a83151613bc5688031178a036e259802701c9035e08582ad1f4500c6000887f00c201c403a8049004600c448c894911d6183c06d80d712822ef446640eb8ca601c6000806101da01c40af811901d607cc01482dd08f6220c21f84c5091e05641bd411980020124076821f10fe0edc24780710231058621f901882b30c8c0ac415f86e23cf20abc00111e623f42fb890080cf0004033414984ba087a030c5dd00c1044e32d8bab09e61202031c42d15f50186089802300020d4c1f1806100c61a540af827f184218ac4a0406380c200041f284eb210e0f8c011835106a60524372910d17f205e4310861b040a086c108821d03f616546cf8157128a23ac781806316c622ac77085e302c105e600083e321fe00040a4908706a20d4c745806107ca13ac011821b043a07ec6cf8157051623aa0a4c001210e0d441a98e8b02263c2403083e509d60f8c10182010ce6028c10d8d9f02ae0b1c265406180020f941f1806108c618bc31581ff10fa06c42cb83cb05620dca030c1130e0a00041f284eb210e0f8c1a981b303fe080411586ef0376028c0bc8e951b5e3974030814882f300040bc81cf0bf2)) (q (ReplayFast.packedGroup 6 0x92c039903a81bb3a74742828d1d1a346401e8e931c5e288c3c640c18b32416a048c3a916d1018600090270f19013e2a5830080370374027865b1cf2012c01e8e9308fe12140488e991c5e09bc00d8e8d001a01848448e8480c3012c73c804f01ba196c23f848501223a64717826f039212dc030828501f2006407a401b87e20e94742835f0b66006c3094091809e196c0488e2f0096013c2d285b70cb611fc73c8355052a292c14280c081bb00f47498d1901ba3a641d48e7903a2013c32d866f00963184632847f090a38bc1378b9500c2074c3cd87a10f3e03ec7a287530eee20dc60b803501c214ec22886f90a3219b206ec04f0b4a346432d8e79009600f4749847f090a38bc1378091074e10a43938e8503822aba048c9e51d19013e0488e8d009e18c473c8e9d04e200f47498d1901ba3a640e884410752112a06ec04f0b5239e4025802503aa38bc06e82850ec2068206ec02501ea40f408540919d3a013c73c804b007a3a4c1aa809101ba3a641d282710232070407582851c5e288c55f40eb80362d140de85910529037673c85b70122013c52d82851c5e0306138848b10aa2ec44dc8e9b0f86289441289d281233a7473c8d1904e202445b78e988123013c2d48e791a3209c401e8e93074e012c0488285018209c401e8e93074e150c37f83bf0fd61f9c74d87cd106e273c131866d0d8e3a7a048c025037a03d40e080f90e55013e74e8e7902ae3a12025c4b501d6124c74e81490096013c746801310320242027ce9d009603ac0488493007a3a4c06e82bf009e3a6206ec493007a3a4c0c78d1880970244249803d1d2639e40258e9901ba3a3413881d30c62346206ec03d1d26012c0b28e98809712d473c80dd012216a4075804b03c60a4413880ff01da164c32e81a71d3d03b63188e8d0b6e03b207fc0012129012e0008e7901ba02440758d190522012c74683930cba3a7c717857f0342179c0e0813d1d35012e1388e9d007a3a4c025809081db03fc4dc40dd812216a406e81c11559037607581a11c5d012e2d485b701d6124c06e8b7d009619743f98e9f1eca21cc13186cd0cfd03ae04880eb0746000407582850122124c01e8e931a3203b474c8c0b07521fb47a28f5b10463edc0a08e9d0cb616cc2c990710b3e3a6c7468b4d21b23a7c2f7814f0b8105061428fef038200942d781bc81db0a140128a4e81d703ac74680ed1d3200f474984931cf209c40e98d190c620242076c0eb1d1a02443188285095e128c0ea80251fd6042c07790e9063503ae73c803d1d2603ac74c83a501da3a741388e2f035242ba08ccfef15c2062a076c03d1d260a1404884930b6630743f68f6f01da346400d81bd03820502076c27103a503ae73c82850122124c01e8e930b52296c68c8271050a2df43f680251ede1832025c00100950376000803d1d260e9c5be87ed1e8a3dbc7ad8fb7031a0d742fa80ec8123124c74280911d3204640ba8e8d01ba39e42cf80eb021e3a7206ec1c901b905d60488e99007a3a4c0b2c493074a30743f68f5b215e38ba0a0cb951c5d04660bc8e8481233a140488e8d026e168c08c41378cb6279208cc00102f2165c09b8e9b17923a7c2f38118826f05e40a08e790f7200f474981790b2e124c135855f02ca318a048ce85026e168c2cc809102f21664249803d1d262f2474f818f1a3229640f5855f02ea069e09e85e71d35063e1d380c1074105e614684b51d3905967a2816482eb00045f18fb71f5a05967a1838702ea06b20afc00116ad04de2d1813682af0a340a0c81f1c5d04de0a08e9d1cf2196c09b41419cf23a140a0848508ea116c8ab8e9a828339e4146803d1d2609c442281c10b6e124c717827f0916215458e83a113720a445654137a2ae3a6c07fc8551c5d03b64dc85928183122c717404b969e2df201ec00101da3a640258e8d026e16d401484b305aa0b74567847b073e03fc73c803d038205045c980c11d3905062da80290416050432e8e9f0bce3a6c218840b01a503fe68c8c5503a21e6c4138fef01fd04de2d680ed00963a3474284b31d322b3c68c81370b3e055c0488e9c82af0a345c187a91eca2ec4717413781da3a6474284b3026e39e2025c0ed06aa012c0ab85b5005212cc16a847b03b6310c2ba856d09aa3fb20abc0ed1d0a12cc2d6815682b3121450241579d32009c0ab8e9d1f4a144c29f41579c5e054e2458a0482933a64075c2491c5d012e0768e991cf2012c2da85b11d0a3a740e480ea809703b474c8e79096609c40a4802905aa030474e86a516da34640df823702c205c4078804b2191052674284b3026f0724138818b0f362cf42ab8827073e171c2c986a50cb63a72076c0ed1cf204dc7468013004e274209bc0ed026e39e209cc217076904de25985a7201a155c1cf850d0b32220c2188de301561cdc6be80b71d36085c5ce41198afe38ba076c4b3078a03b407fc4331d3903b61e28d1904e21574742802902c2220c35c83c5046e05c406d40eb851a037642f8e2e8183196c10440bf8b361e0205cc16514bd02661d280b6812b124c2428ac880f3107c28a407589162b52033c3e5170a2832030c26f0f1d01460608200809312cc23e403380023ee2018d15b026d00be3e481ac805b196c24088d11805008e3a0800186a2000403080231dc60d44030835300020c8c78040238046) (q (ReplayFast.packedGroup 6 0xf0e01485a71425026e0ad809a877f1d640e743bd891a14ca1c9c059072505262c78148877709dc4b64251867a09421dcc58f14a900ee004803a807f11bc01f43b58cb6212213ec5a504f902be1fc80ae874717ac050429f8a46311a00ec185003902f614f80bc868b196c21b40e9804e12cc13c820b01d2036c2aa8344873b18e418e8634868b13142778a8a866f12d47d280f5090a1efa0abc157021d0cce13780d48663166c7e541e394f61f2a0e5c6510441046600187eb03c604640e5401d803a08d40a381ff065f0af4102832b84e20652186c0591b410c066dc8adb1a910a8e2cb8bc8812b400404a9024852b12d472f401d8b9600740ea801a85231dbc2d18e628473196438b82390745098e41281b083ab13fc8008b5b05a22d7c003401d8b960a4400e81d504c6071c70d83a9052a016c50b87df0fee210c3aa8c0b182e171c2e280350a761aac352832b16310a561ce8e1a84c70a442e58dd103aa071c148865d0b96098c703885f051a279470f426383aa007414885cb074e1d440e783970b9628e419b8e1e83ab0a442e581d51ba233e470d8019052a098a0eac2910b96374467c801903aa0a5682f839683ab09bc079831b1c3e16947d289cf090a075470e401d8522172c00e8e110056043432e802720de12cc27a847f02860c0460f83330dc1007614885cb19f20a442e58e11003a3dfc14885cb0cba0d1470f8dd11c0e09bc14686a90392386c19788551c390a46186829500ba172c1da81d305460cc40e38290876b017407982a30f420cc40e38b9508663962198cd4504c6342a186c2950b960cc402e80f30f42074c7a1875303b61fdc32e91570b4630ec1868d35076a3942186c30d1a1621546a34331852a172c02e80f30f4219741988e59076a34fa1dbc5a70edd0ed60e38b9487631c5c2d58c270fa10c863a287cd09cd0a562e5805d052a0ed4151c1d31e860a8c0e4901104c6399a151ce6306423cba14ac05d0032417c14a84b501e61e840df8f650cba455c151826f031a3f946dc82071e650a8e21582a2852b1974086848309ea1b2c1d88294876b006425a8fa507b20c121d8cab902850ebe2d68132868b007429f84b1094a0d1423f403b843a103c13a803b010902fe6268a91178e02fa1d5c9bb0cae0a021d1c7170cb21b64375851f0e1504660e0811887432ccc042439d84c637421b9c59b06e50e6e1cf8034873328d41d5822e872f01744f74393816a0ea40e68391a27a073a03dcf5700f6405a1c6c21905a244741c2438b86ba0d841cf848509c10e0e0e3906a8693007c1a4437f80b20afa1bbc5dd1d150dd64f8838506961864555437180b2000a1a4c43d06924502123c2470c6d0dbe1398e4086d72b6c69143698bba361a1b3c39f016d0d9602d805d1aad0d8e1d38a5c86a702d46194351874e1a2c53f87ac866f044457b432b893a20543b44171866605c2190c26f06370a3412643198ace171a15fc0f30f9609c415f8f6a861f153c7c1430d838e1e2c1d38b3e85ff03cc3eb42918b560a4217ec10702850506138814085f700441fe906907ca165c2b9837685ef2c2c31d42f380ba0baa178c3fb00290bbe02d82eb81e6282a172c05b05c10b8e146827104990b8607987de852f0a5c0d942dd98aa07441d48b6a85b30a3411541c5836209bc0e281b285ab03cc12542c584920afe3c281e2855f0c3c88242ad84ee05e2152c205031d0a8e13881e285431e5c53b429d81e61f2a14bc1c503610a467a18f450e2e06b40d5828504460c1c44f863c851f31543d181bc82bb15240ae40d581e60352145c4851f490a0e7ad81b084fb196c7e8427b86be000c3f54265840e078a000c0010e61098e0008c66839700040e5425f80021e6212ec00117dd0136000804c84b700043d8425580021ce204dc0010135094e0008b92849f0004542424d80022f02125c0010f2509260008b168487000456e423f800221da11ec0010e5908de0008506845700042bf42098002206a0f1c0011ea5078600087b483b700045fd40578002015a0eac00114e1074e0008732839f000439741bf80021cea0dec001107106ce00088348363000441741a9800220ca0d3c0010b1506860008fb680070004001418f80022d420bcc0011825048e000812282eb00047b4416584461f420abc6590655053e25a8306817b132405e4149881e1a9c10e8673023a188a0a0c001164104de2cd85928233081407dca35140e2c1a07cc25f00a903ce000873e81db121402440eb80022852070c0ef0aa203d206ec00100ae1bd41f48c4f0cd903063cf82231eca29f2039c6850616192410b82ff224e408c294841480970004447403d8b3e043a00dc01b15d601cc2ea80730036346401e8e2f1d0a012c0608e99161a3e942468c0301ba2a8c43882550b9e07dc34d8333056e152455a80f281bb3e941718c48818304dc039403d807a3a1203ac65b018100f674680731f4a121401e8e93074e196c00d835f0fc63d0c41380c11d322ddc7e5407380362bac03980751d0a006c0098b9a80eb000474e828d003601cc009859f1c5e09cc5d88bc10f8a3d0c0039011003e07046f18aa321ca016413e90ef1af901ce74e8e8d01ba01cc74c8d191c5e09cc03a40738002346401e8e931c5e01cc32e8e9f04e61e342458adc80e70754012804b08fe120c1808c1f0a96) (ReplayFast.packedGroup 6 0xa746c442eb97fa190421c82ec848f11f41e884d7045d076e12681db05aa091c2c9829d0745091e16a86b704130d9417541db851a455c76784871b120dc4213416180ba091a09fc24d03b616441048ec11d860a340b08ebf0dea06840d48f43105a3ef40d7822303fe080c10282bd027d082612681a701d63b4c1d08adb04110e860a58d2482c3076c12680eb1da628ac0b04209847a363a0c0c6490b1e19cc10e8a210301076e12681db1d823b0c14683a11d7e082473a83d91d750e8675d82d5071e0f6473a438f9b0a016412341db849a0e3c2d18593037a03ac7698b4103b639f21c7c0eb1da607d476c424d804a3adc75583a10bce3acc757802505aa0e3c71a809b12ee0d4412683e91a3a0a145a280648857455c7588003084d0e860128eab1d5e0e8456d814b1a390e8601283a0825f04bc739442980b6377a213c7eb0fee2d82212ced50bce3b4207cc5e10d8203e21dec05d00b235e2187c48f09f6435c18783bc884733ac2f38cee882b192c1a744139c1e179c70544119a02179c67e44019aaa179c6a8438d9b7231346dd41f9874e2e44843841f07d207e21bac38d13f20dd21c6c37513e2100442885010719099602c826485bb1a9416e440d873e0e62012c02508190b1602e82c4881b08c48698a7714da1e1c101440787fa421a201c05905fd0e4602c8390862f00442cd8316872302d41c843f980b201746bd43f78b963b121fac1d50b96006a1f0cf4108fd078e14281e304d1093e0d98f65058e09a422b824e87ab016c53d40a7814e04c21e9c04d1c710f160df877513fd06ee353840f043a19cc37781ba8787119c58443c188ca0c921dbc4fd00590d961b288991ae90e861c7802282c305846c7412798a20884093820284eb00442078275043a0e8483a43b584aa1e1402b43af85de36221cac05b00050e3e6f380591b050d9e1d2836686fb0e9c1b3c1a11e8a0e1c80786fe80f701ec27e81670262421a03dc4fd00f6421a1acc4b518050cbe1fd8c748647123450e42d585aa19ca0dfc05b037d0c763038064806f0fec2cd800d084a00dc1bd430182561cd2171cadb1a4d01e61d4807885ab4154201907505860874150c6e50d0d09e627e8b91210e107c5d483e1071107de0d38fad0fd2272203cc079182d06de30383e282a7001466d8c0d071e272a0a5c3a714ba069a0a2c3a90f9d04860e883ad16e243c401a85c502421edc0a54087857a021a076c2731c8d036e5d1826681af179c79840cd83ee0672061ced31d9e2dcc690400184ee0002013c071004d02de5fe831d147d026e13982788093122c02540278bba009a014c5e7046d009e0248027028a387a013c0d7009200a47038b3d075e0c8c6fd828d004e169c3a5839f0e6e357c04d80c30385026e0d387e906ba0fac09c8e1c804f01241d780291c36009c0e181b71505009e02483231bf60a34013802903423d0c79f8be719f1012606b804880e7016416a4049816e054c02480290b321cdc039871d019a169c2868af30e96107c218839f01da179c1248d470136036a123c2c705c503b60de81a703b61fa400d835f09de03b2066c5a71b763cd41b3874a809301240a98029016e1c74787843300e63c34785828d054101260a98029016e0f0c38e85990b4e34ac77c84b30a1a303c57987371b2e033405a8431018602ac77a8aa10dea277434685250091054e01480b70b320eda05bc145016e0df45a583af1e6e2cf47868029150630bc39b839f1b7206dc0a98f3282c30164011415384960fac83640b780520ebc0b08301048e12cc59e8a83185e1cdc1cf81b7049202dc2f38f2d02a6399205bc0b71e69091e2d68029075e0584180828d0cde06f40d887451eb606bc11184b3150630bc1cf835f090a0124894824704050c0614680291e1e2a0c0db8f0b0543179c1158e50853b08f450542499b76179c6db42418bce3c2a0b0c029075e0c8c7718ef909662cf45418c2f0e6e0e7c0db8aa11dea41b412541338d9a19ea014c5dd01ae17740148e071bda0c8c17a8e21096630bc1cf8dd104e20f4a014c5dd0b5a00a475d84b3185e04cc1cf8ed507aa38ea0a6c285010f0a741344029896630bc1cf8027076a0c8c2ee80291dee3c3413882bf00b20c040e387270916399a014c5ad0966009c0b08029181e0c8c1d785dd000e092412080c307820e542778015041e05340688135065e021a120c027000e16b42598c0f185e0d6462180f101ea451c14280490c8e0902124c4b3185e0e7c01383b50b5a2a0c2ee905f094e0f1421884ef0092121429380e7026a016415e82a08053177400d805d00520b1c12442a185420b8c7b587cb0fd242bc72342e3853a3dca150c2e31dc500a62ee801b00ba00a42ee83af1df2009c13883b506363cda014c02905410fc613781b487c3124c23e43d98d6e2d042c943d584e60f4e857848b04850bd66fd801d1bd909e61388e34828b16c432d81448417002c61c40d78b5a12cc013816101ad06de2ce9129042e0cb44f5912682e30c6c808814384d62f2a085c64d036d03a650c81a681872bcc28684b30b2a192421880ab160e2a5430d82f50186012206bcaf30e96009c2598279041603a40a180d702e2042a1cac0ab0826119c22f8394879f42740e0863f0b850a8613882a114d90f2e1f4910c8793088c1e3c21703fd098e33a82630cd1))))) (q (q (q (ReplayFast.packedGroup 6 0xca67ab8e20861f004c2cf834501b90a2e1c8828b1b710ac6011831b021e0a4a0e9c10f1b85061e0d98f65068d057e2c7873681bf197402240c7863e03ca05ec59f061d02be13980bc81073e542468407015e0ff40c38a890562031c04140bd891606c4115815f0dfe01843b883a5017a037a03cc32903a61fdc4218f4300f10e8e6e181bf1d49042e2ce821702161ee21d0ce330bce38c21cec1bd112a006a0fac1a703ea0d8c68642d78b3e21c41e78f9e81cb28fc05b82d70a9e15b407243919b6e0d646dd438f9b660d646d743719d520d64752436f9d463a841acc6f50bce1c3c0d841bf86b206fa1a9c00b1b3e3c24702823d04960d4a023cd9f1a663c24781823f0f56092c02383c91e090db6245866c865f0dec1bc83cd0981025600d80951cc50c3e32e832f061e2cea1b5c3fb0d290d961b283e686d30a0c5cc436589f202da1acc7751ef90cf619e82e710b10d4e61c8f0482bb0d647d2815d20750d16102873c8483090478743319b52179c6d2422f937608ba193c21314750c7e1cb801a82bb15b42a2815c816302c41e087fc845f08bc0ff4319837a1f540194307804e3d5c70842f5877a10a46ad42ed8cb20bb2179c167003e03ba176c3a50b561c5c1768285060e1a6424986a3210a3072176c1ad0eda1e94249882306310b8e3e883b110f90226204808882e3074c7a18170859308d40ff8659189a27943e883b10b3621f2161c1cd07520d4a15cc1c10721035e06b8f2c854b17843608054852b2ff42a9864085273cdc2f38f3284f33c742f38f2080f316ac03c424f904e3d0c7a28f211e6201e46a5424d840a037211bc9bb170208be101820d059a0a020ddc59b037505fe013829482cb1d9c17d40bf8b460e72001c025000605940018dc91bda37d40bf82d5004e37ac05f8de9091609cc121835f157e1e341b0839f1bde33c41f48a3504fa0bac0f68b07041308cc10d8100817f000c01380bf1bd5060644a842682ff000c0128de71be2179c37a81bd036620dc6e48273064219b41458df282cb172c17a413f8bce012a097c3e90549044e1498698805b00b4017c4390c92165409e8a3509b629e43038a1f160900b61f38a43016d000e016802707ee000c016802f004e3b340898ecb076e030c73b8ec9058e38e42f381748227009c012802d1d5a00bc766828d004e38e4444823d1b0e0b5476485e70455030e32d8330805f00b40138ec4805b00bc2e5802f000600b404dc65b0b56164c04d81130afa0fcc032409b891a0db4032402d804a030c017802d1d6a3acc75b8e350136092c37a85e704563eb40ba8263058e04bc1c4402d818600bc001813f1dba3b7c12585e7047a06f46c787cd080e00b20abc31f07e613043178a6a827f00bc1468a0b1f5a030c001823705e609e410440c3805e000c09280bf87f6421c1b280be805b00b473e40bf87f6166c1f18327063a107c2468cb30f5900be0018027004a04fc757802f0cb616ac4f28ecf0186109425a80be818706f40d087451e8a209c03c80c2805f3abc769802f1da61094075413f800600942cd810f1d5e3b4c146848705d900b615c8ede805309cc0da4003804e0094001813f00523b2c01383b71cee172c76682c70cb616ac01684e3096a055c76485e7049d055e01684e3004e0edc73b82d507a60da2014c0271d5a0a3401481571d9100a601385cb00523b320abc02702ae0bcc73b415789fa0b0c14e8368827f009c76280038006172c001813f189a009475783f500ba055c2d0805d189a074c7a184b502c9055e0ab841f02fe0d120b2c307060a0a142e68165035d04fe01280031da63abc017c1d505e6006a001c025005e000c09f8425076e0824016805d09d606041178eb701e60d444448d27050a3e945a28490845f00bc001813f084a06041db820900ba179c25a80251d66196c07983511112348c14285d083033b0c2f38ebe827f00bc2d5865b027e3b0c75d83b71cea00b427184b5049d04fe017813f0cb616ac2c98b4106fa069c011880f06ca2b6c689413f805e196c1be80c39a42069c11e8adb1b11000e01780031d863aec1db82d51cea00b46c282c709c6013471b4003804a00bc32d8fcb0b5617ac00183b705aa0d9401680a1085613cc18e823d0afa222408982851495000e012802f0cb63f2c2f58eaf0186028402c8003084e26f2061c5eb20ea088c4de842715b61d140238d20805f093409f802f1d823b0c14685e71d7e3aec06191570b2a19241758181044608cc1c781af1cea1eac50d8a3d17223eb4383841f182e103430e40c39d7a0b541c78e7509fa2e4421c831d094611f40ac8e36805f04fc12680c3005e3b7c2f38edc805f08bc146842505e608245a084fd1722421c5c2841f07d232fc171841d015614ac2498135186e2e2c01782c90d46088c0e08c530fdd0b8e1b585e705c508be117842505e6076c104422f9dae179c76d420994de39ea061c0c31dbe3b4c10491571456363c1178e7d047a1f2c15cc36f036908be17582330c92165450d8a3d1722421c383841f08720fa430e831d197e0e641e88d2484133b6416a83a51b1e01640b941db97221eec84340c3849a076c2c7828d018619240c082ed05d6088c11981af0f5629741cf822f146a0ae451881008187093406182d504122e44843841f07d2412414e8d8a8187030c00c905f05db) (ReplayFast.packedGroup 6 0x38cc02d8171021e39c204cc013017a35ca04ac021015e025472c82450b3216742cf80211ca235b47328e630132374204ac0211cb202bc005802101ca394406e810f1cce35b41f580eb13662f247318095162620f2072cac1015d037e7ab8dd4815f008472c8021015e16642ce859f1ca235b46858e651cc60da404881cd13660bb473340dd98723992057c0211cb202bc39e80df004203747328d0b021e399c0488e630c922c1c5e489eb01c9037606f802101b9037e35780af842e00840578e651cb203767288d6d1a16043c1b48e671366024414840af842e081401080af1cca043c5e480211366004c01081a103623d0c4128e671cd240440a180dc819b39ac048810f1cdd02be010810f1cb2008473180211a16024473340858676106c19e4031842a07fc11a820f0e6e44bc0578737042a44bc007874305d2029a010c03100421cdc10a912f010a02be01c80a79682172c58140398e8e44bc10a800f08360ba40cd803915c902160108031042a07fc11a820f076644bc39b800f01a21d0c0428b41083100c601085dd0061029615b819c80e7172c10b859d01b60c740668575172228f438391290c3900c6010803100fa01ca040c4fd210e029c5c8407d8b32400c32483b880e700c4039848b004201d45f5807d04e60e3c0258f27051a08ac5d887cb02be08f4285404b809627b40af850a80fb008403a8beb091609cc057807d0102057c2458273037e02941f4908707460a746f240a584e6122c1b0897704860164713408187d604fc4f683610fd60c840af8e2880fb2fac03a85990b460294505832114ba0d8c435839f084619ac0f58a5080e700c4010807517d6011c03e80731e2e282c11e815f1c1501ce04080731e32092c11f807b1d21020650580eb047a057c209407d86620b646d340478026055c34a4031808e00840188081042e080415e848b04e601f2040c5cb091609cc04081bf06de0edc84383e906c21fac12183211e7102066de83591b8100c6010808106d6085c6d181ff040209cc11182bd0062275402d8f13076e3a3a040c0210b9602046d18f111e2a057c125823d1c11020635f86950d5e0fa406b82050102012475080571d4502066de80571b81011e023848b0042057c06f8273140a02042e5848b071e04544f6813f1c31045679381bf076e3a5206fc48b06aa00840d287bd157e0e941c0841f17220f8c1f384eb019a1c1420e86c908d2119c13980af0486077c5c38b890bda3a9c02d8dc4819b167410b8c3903fe316c00582290676106c066407984720802024c05b077e3e4a023c021008e1214024827300f2367c0af8e0500b200c408a40798026167c1bc839f0d5e081434a83e906d602f406d815f021e0cbc03c80df141603ac5b4815881bf3cac02b8f2680f336c45b48ce48093011c242802101be057c08a859d187204e4087800b051a012403c80591c1904562e5811480cf0f9c033862c82bf09141a44115822a3e940398a0b01d608f420940739c1a3c640398f16822b0cc4115828d1f4a369a06fc0db0b3e004c34a86af017a0dac197810f1eae0fa410280df022a282c075809102b308f42084115822a015c6a883931c49045671483931aa9037e06f80eb0122108a06fc1d300ae371a06dc4f314d5011e06f8a05004209cc06d8f07076e043c1bb80b90b960d4c02340df804209cc50280db15d6037a06dc36b01b5037e1a48079037e037c1c98d17076e34ea06fcddf076e383203cc34919c6369c1db82f500f1036e2cf80130d7e1a5405e810f014a06fc1b880d789fa2ea423e40a583a60d646e34081842e020204fc0271b55020610082bd00fb1a0c13386f30f961dfc8864049842e00c4135819d038201f40ff4031842e290406a40218062057c10a800f04e6008400380491402075410c8285225e30240ff8081057a088c128809f04ce0a048a487c51e8606ac0e0819b05662ac40aa404984e60cb40c38a0104820a141468737225e122c14982bd16ca036a018c03103aa006c02480a504e6016c0df831b090a122c7d28f0c814b197413980271b56368424580a50b3236d408a8426814b1af45e4838d140a36d2024c03103aa006c32e82730b3e004c03b8049037e12141bc837b07861202024c0130b3e1af45e4838d1b6a056406f40318062006c15880a50092016c13981bf01aa122c1638f0e809309cc6d08dbb09160b1c34182430091029613980a504820f1412440a584e608ac0de828d0ef21f3414589ff036a3c3a018c273056200c410b830b040207fc15e822304ce27547c087cb0f860a143bb87e9104a0ca41b6848b00931bcc1e5836080630ac41398027030a00c479a8f0b1e3a122c057824306be1e3455f839f1a8e035c4de800b14b2168c0f585e1064e0ad411b40318562009c024858d0b3200c412082490bce09e406b848b092a27b43f181c3048a093a018c2b104e608ac0d38175051a0af41458201040608f410981990062001c18380a5015e381a024c2b10092090412485e709160fac08783611e6e0c843f54049856209cc11581bd034e0a141468779051608f4187800500920ca619b8f0c861f0c1c0578f571c0d0ac6139859f002630e4158830f1b6e01647ab8e1c861f09cc2cf801318720ac418782490bce0164194430f84e6167c0098c39000e0ac411581b3051a20dc1458059061e)) (q (ReplayFast.packedGroup 6 0x2642d180bf0aee2fcc055833f0b1e03140218041054902fe031841d08d202fa04cc00f000602644148ea31b820bbc79c40c5802e003c06d831d18ba019488c81a504fe0314317858107be2a042348055017e07c411481ee818b005c00785dd003e000c05480870926222c13783e711a2107c4fd83890fda1fdc7b78321031a17cc79d40b38032128c17e40b195822b6c06d801f172213f4843842d02620cfc0b480b1063a28f40808b450946041c155847d053e0152058c4fd04fe421c0988b91085a107c00f800304de177400b8705083a04ac29580ab026a124c07182bd13f6099c0ca87c50be63d141c48f288153003c00f801700063764054837f1ae502a600b8adb1a21023e138811880f334f44148d4e809b1904189810103da04f4358817e803f1df4102823521aa051c038808f002e007c02682cd176e30140b38257083e0a0403c822101622b0408289f314c6124c7af82850c8200940548e4716b23aba054c0a91d8a26bc1c440a996b2398c72c8a531ca101e602f80c500f1013611a90d5028e023c00b82d302da013403c805f016101360a38017046a4354169831300e60cd400f877d040a0af404780c504421904054801b02e201346c440a9811e0094723801b1cc638ec1728d6c811f005c1a4807b028e08d486a814302da0b4a043cdb31d2e0bbc7954079802e352c67385e720ea351a029c9b31cc9013609d805b039e048c3ac815b00d202cc05440178b96005a019c003015e0afa00bc079010e013400b800f019237ec019912f001e002c0f38dfb0686365c02c808f15460acc00c8052811f003c00581e7011e3b8c55089771c8d00ce00782bd05a2006c02e80331dc6040c723403383ce00cc55140c9810e005c0078d2a80f3005c03c90df182101e600b82cb00f208345bd4087802e089c04380790459021e00b804d03b216bc8698231218e06e410a8203050a0c7c0434079859629ca026c309002e003c1228d2a802f005c03c801d1a4200740018235070a006c0a382bd0efa032410e8e3b1b12044c02687d10762138c12c864e82270ebc76940c9803a000c11a838500361df41718ed3051a222411f89f71b11025615f800280f3009475781d5003601be723826f058a05646fd4017804a005c6958017003a348200bc2a30342168c01280170cb21c5c0378003003a37ec04a8079057a0b2c16889bb0036009c358805d1dd6078c34c409580de080c3e886510e2e168c31e83b105960b3c14080270d62111c615830480df1c5c32c85a3046a43543e8865107561ac40894017804a068400b8eaf1dc63bd442a8e46802f068456d84170b46007400180170efa08d40a3820521aa0e1404a82cf0442006c1a18bb30192194414c80a90c6e2acc37383ef02a217941e8819f0a5e12147688d891d7601bc71d41a18b46273a0cdc4fd063a2fb412341998fd203ea0c3c65d064611fa0c0d105211e2c1a0bfc2950e3619020bbc2c104da099a0b8c26f02b3051c4f0877c82af30e477a4155887213e41f34143887a284209fc5e71dd104460888df68273037c15f411586ce3bca07cc37f1b2d03ae0e28e4681cb39141b18d0481bf364c02c8df6819b365402c8df8817b0bfc72540af815e377402c8d76815f016c15340a794520fac103884d0c09026600e8f1505ea0b8204bcd7b047a378204acbfd039618e2042c0f90bbd01f61fe809680e708ec18887fc80cf09dc1ac40398072393a025c229055d00e66b48e531b9a0b0c683403384d60352010c1670161003e0138033042a069401082010e6e029c39b8599042a080400780390109008619680211cca085489781ff057a088c56d8215001e008418c8155136500ce019802100ce167472e859f1c9e35ac04a85cb0095019e01985990b3a163c04a8021030a019c44d80a11cd62d040c08e3080cf2bac01980950042167c2cc807d03ea179c2e580ae806700840198095034a019c72e821700e609f40ff82010512397a033c021006635ac04a85eb0132393c02584fb0cba019c3b7404b87d600842f58e610096179c1da848501d6138c0bf847c8133004c34a86af017a0fa410280571cc101f66b48d071ca60e4c1a48dcc80672bac04a8033019a025404c802100ea01f472a8d0f01be39ba066c021034a01cc0668d0e81bb01f40394033812a026406e8115040a00cc2e580948067008407283e907c60f9420f84e30066395c1f58d7281cb008402b8d7301ca01d47388021141608f40af8dd8822b079400581ff040243cc18a81a281cb395c6b98e6d092a41243f5841f1722225471940dd812a026401080dd07d20f8c1f2841f09c600cc63a80ae8067092c2f386f504aa3eb40d481b103420af460b8389105a3ef44128f430406080425d86d30446081429e81af00661804146828704c216f424e86ad0cd1037604a85cb01b9037e1b18a0a81bb008404c85eb0e0a02bc12585e70dea015c1da8fad0352068410284e3105a3ef47a181ff040242341f38b850bfe088c15e841d083e18cc39281af00661b5428285750a56305c1c4828d038214f425d8459033a1be45de8176815f17ac72b8d731a22052c5cc81f9074222543f5409981321a5400980db01270fcc049832e81331abc102869507d20dac00980210132343c6b7818f01bd026634a86af040a0fa435f802100ae026400980bd01ae) (ReplayFast.packedGroup 6 0x198c2f7884080a70064005801f1dea0024026805f00b201bc00d834b040a03cc0c7886907d22a842f8805310fe09ac242866c80df002402680b500b2006477a81cf0eb202142fa806e810b01640e78759016a03f4034406f81fa01aa029c05f07d22a8410f8aa3073e0ae2026c00b003e006400480251dea37ec11a877d00e20e1410a8eeb0036365c02d81cf1eb62e64771803b80263d5a01bc14d0371007e00581d500360064012806f1d5d00660058017801e007400b8285051a053c76940178cba0074007800300e23b140a382bd0012222413487e90f8a3d0c79f8ecf0d963aec3c68e3a801700940058009001e10940298017044609bc5544017804a002c007842500a607fc101820513ad002e77c85e71de900260048017001600dc0128d4b1df23cd4007801f0006070c029826f04ca006201bc01700160024029800b001200942f38ef5001e007c00180170386351c17f805900332b6c1244009806e082c00f8003004a002c00c8009009a365c339821d057a391c137887b04ce07043e587c30fd2001c01d8ee301f60eec779404d8032009400580370416007c6fd804d0005002600c8025001600dc105801f1bf6000c00480f8809b100c7234043840208241014019811e002c0078043003628f400f8003006e005c0428059009a021c142801920ea080c04a82cd02010066043828d050a005c0058037001e007c0018043003628f40428059009a088c4dd80950ce6087400480991e5e00640828ab101ea05ac09484a90111026633982bd172e2b143d4409580b236d404f87df00322b040828fad01ea07f41864087802e002c01b800f003e000c021801b147a021402c804d090e317c6da404d8b2a01344dd85030302081410e8af11b710216005800f0086006c51e801f006e005c0428e1b010e01360268202810f002c007801f010a386c00b8e210086006c51e8037044626ec28181ed1c3e04f414683211ef21a8c43a8132810b003c00f800b006e009c7088043003628f400181c918be1f7c50b8285051a3eb44218e1f00322b042d58e07074a30740c984931376041407a40438016003c00f8037011e2b6c1cb4037801600dc007801f000633e41bf800b006e003c00f800319ce19cc13a821d057a34d4685887b02c607040e487cb03323512020c5ab04fa196c0ae4037804a34ac005c0250016010401b8adb008501e672585e71c99015674485e71d0d00de16a800a805b3bc42f38eee801700940058041005a0d246708cf300b2341417f80dd000500b6005820b003e000c02080370272002c10580030082005c0168027057e02bc0668b91210e015420f83e92092366202ac05903b637f2005c041002e0094005801f000601542f38e0306fe367202ac00b003e000c02080251b3637fc02c80bc8017010406d80250086009c0af800b00aa366c6ff8eef1dce01640b9839f074a3bec2cc85a300ea07ac0424055802e036c01280410bce3674021800b1dd2057c02a8e028017002c2cf80930d2901564f6848b1c99010e00b8d2f0bce34c2020c00f003e01042f380550006010c03c82ff103e0a3404380a103a5021e02c805b1c4a0edc6f24079801e0154021801f0082179c0018dd506fe35ba021cadb00850156007801f000601543ef8079008600dc2ee88fb047a373c4148dcc80ab021c007801f05aa010c0d280db063a15f419f8b45094602cc08390ad05320aac27e805505b611f2043c087012a18ac1f18609021d0256043800f002e010c0168079003e0b54020809507c60f9431980a302de026404dc2a104010266007801f000609c410286150656063436386cd0f422ed44ef823d15d1025604a82010c2e043a04ac3e9006e003c00182bd1ed61f2c3f4823d1c1215c41b0408783fe081410182bd001e007c1958002805b00b4281808704064354026402d85d6021c0f6802c810f08cc2ca81010436012c1004079801e007c2ee8043006e0b54020807901b60c7404a8017013236fc04380b281330a34007801f0bba010c01b82d5008201e406d831d012a15d42f380a10006005c25180b3033628f427e8da30e0e11f41388485144902560078003012a20a46d383571ad102560078003144e36c2043c2eb046628f41b2810103da00ba03cc5e705aa0284087406580c60f8a021c00f003e000c02185dd0082179c00b80651a8220a469c809b1a1e0d5c2004065801e036c00f800300861f7c7d682d5063a0194414807919b62bf41fd848d06e50196007804305aa007c00185dd010e1f7a021c0410bce003c00f809500be0ecc10780d1013202a403280410bce003c00f8cfd00be000c15f805d1a360edc843804307d2343c1468a370fc102a6510856481330b546a64095801e007c0018017012a104467d859501b6043c05b8cff032200ba04ac08f0082179c007801f0006005c02e805919d2108c66f80a1021e28f40218181051a2d9a047c00f003e0252043cce5047a33da03cc0f319ea016467140658082179c007801f002e108c17d8d38808733b416a8d508083003c00b801f000617740208d430152010c03c8d3d1a0221546a9808f05aa01646774043802e003c020801f000602a404d8d5500860d5c6a74043803e005c680800302ca100c6774041803202a4007801f0bba005c06d8adb1582001c05880b300ca0c7417c8fa5010e))) (q (q (ReplayFast.packedGroup 6 0x34c0054037891a002c3b187290cba04dc2cd80270066001c00485af0b46043c32589e70c3e1bcc01b8ef31dd63bdc72381d1075209dc41f40378016192c2cd810f0ade00dc0018435028e08d422e863a806f085c0054033800e00240078033006e007400180270592168c7698ec501223b3a01bc00b0b362a4c246848f004e00cc2c8800b001200ac2d1864b07b60d3c53a84af000a013c24140338012003c005859b0b261974247848d152600cc0a4835b000e006400580090056192c1a78117018d00ce00580090056000c08b8414805f001c00c800b001200ac13a831e804301cc1694007800e0a14004802b06920084001802f146e00e2003c00900560d240058007000a2b8c16a80210006177400c802f06b600b417a8363012e0fe45148d5c805f008400c800b001200ac1a482d5004a00ca016c1410011001e010800b001200ac1a482d50bba0064003802d0406010c0708109056e0aec09e80150b360fec66d842d0602018a016c00b005a0844003800900560d2416a80210bba009401a842d006e0f9432380ef01ee2cbc2698861005e0f6c1b98014806f002c004802b05e100d60fd83e307ce184417b402d800e0084005800900560b540ff805f00290086004802b0692172c00c800b0b3a0c2c10b81ff040208cc01680211ffe0142010c0ef01ee008480f402d8016085c2ce80090056291c0ce82ab00964532010c2b30149006601b802100320dd2010c06f004200b4102804d032e0622010c02d040a0024026806f03121e843ae879b0ea6002c10e8037004a17ac2ee802100aa36742f48ef100b202d45bf806910060d8c01a84530a2e0fb2010c037005a08140048025009a0084005821d00de06243d085dd0eba02141b1806507d20fec03c8df71b2601640364065801200b4102804d00de06243d0803700560094010800b043a1e6c2ee808506c6286c0aa8065147a01fc10182cd020204247a283e307ca107c09686450712305c249839f01e20e640a98ee4810b37e411e8d9480ff00940108037005a0814026800b043a01bc0c487a10bba01fc03c859b19b60fec5fb862b02dd01fe119802d03f6002c51e82050012013403781890f361d4c10e8021005608440658019004a01fc0f9839b073101fe4e086d10d8e271408f89c680f3002403c83631bf202d46ca40799bee02d46c940658c0e0192037c02d001608740108009009a00dc00c8025040a07440e381c10bba05540378dfd1dda3664843800b001200ac1f483fb16fe146c3ad83a70fca0d72037c00b0b2a192451a8b1f005e136c0db4055805a0814004804d03121e6c7a187a1006e17740108025001638647018363035a383c1428cdb07f62fdc571842d09e200140318ccb06e6218424b40398706002201bc009007200b4102800b043a01340e38c7d0f363d0c0d5822304060af401b83391ad900de005802d042228f401c8009009a071c1028c7d0f363d0c0d5822304060b34140829b043a00ac01b80cb0f3e3d941ad875520d600640128055006a0e7c1cc81f30012071c13f8271137d0156181801d001205ec05d80b5044a1f047108c2902ee1f4a026c019009900e600c8039009b00840014039804a00846fd802d0016087407c4021805a002c10e8009005608d4010402d805a0064026803903fe017c11a8343001200ac00582d5019617740018201057a009402a83d700de09bc13382ff10f61f2c06683630a3501be01581f31b96359c721860f1c9202d41d689c280ab0d2c0058a3d00a900e60ff834b009a017c2ee823500160b5400c8003044628f40048aa906b609bc136803900ab16540c040398012071c0d587a510463dbc01580550071017e005859b07f605f466d40558fd21d5400585eb00120d8c0908e5a809b00640ff823504460154004804d0005015600c81ff04020af411a8003004a002c004802b00aa365c13a8ee31c8e09bc133887b0f9607040e887e901f63bca02ac1ff04020af411a8019004a37ec00180590666391a026c271155100b60ff800b147a26ea00cc019001628f411740198032076415581e9056e0134179800b001e0c2c07a84931bf600b40138eea809b006415582b700160bcc1858217143603bc07a80510946018a01bcc0522562eda00cc00b0b3a0c2c10b83c7069608040ce82bd04d60aa4159909d14c603bc00c87af001616740078dfb01aa0164507402d801616740078009141e3bcc02c81448033002c10b862b00a1002e00585cb001600dc00c802500aa05542ee802d0012421c0fc804d00a7077406b4019804a006401b800b001200ac2ee8349005a148402e8351009b00dc09f8ee6803300240058025009a179c01b80191d6600ac1a4852100ba02f200cc009006e002c012804d0bce00ac1a48521030a1a54357812f003101360868037001600240158349004a3bfc701805d00f201346ce81cf00a602d409d87590006081c0344053806e002c004802b0692380c54686950d5e04bc6ce4037801200dc0e38271155203040c5404d86920ecc10783fd0022034403f4037801e002c004802b003f0d2400140199d662a346cd400b8016007c026808b0032431c2d7823114ca0c7c10190d5057a0b3c0eb803680330024026800b003e006477a80531b2e085439b912f0d0a0d2c2cf82bd1de6006c77183ad00ba1dec1a080d501e6) (ReplayFast.packedGroup 6 0xb400283ff040204740104005804a004401e85cb000e00fc102802d07d200ac021802717ea09c4002402d808a0f92002c2050096164c32d8033110a080415e803903fe00643f482d50b961df406d831d045215d42be84b9019e0474880862307ce2e441f484e308ee11e462d835d006e0014016833b08360ba432f86b507ba27345228b350a76113416f404b840207fc44386e50c4a1872022c3e3013607fa021c0251682165416a80b9004500fe0128011009600f601280dc8077001407280188037055402940078002006c0038d9c80372b6c698801b00763ba45468eb6807700ec56d8d308077010c0228ef0800f0134003401b80363932010c5952209006e01d8efd00360084774403b83a200ea00dc001007e165c01e801b1d120e546ce403f8002011c27e86bf009200fc726404d80b2016c004807b1d11012e755803f1c8501262618002808717740004041804a1774024800f0b32163c0218eed00822bac6964043809616742ee8049001e010c77780171c89010e2c783a50032010c7d6808d0699012e2e585dd0092003c2cc8ef11dfa00643f48abf1c9901262cf800f1d02172c77482c7005e390a023c0d7210d00160028560808b00140a54043800a07da020c00506f900fe00281c48077001412f4039800a1c8201bc00513e900ce00281b2805f00140ba402d800a1b5a010c0050e11004600283fb210e00448a080208023166c00880830249006e17d80110105003606d800d1eae024c06c400180720014000803b0036196c77b865d1df200dc77a80331de600bc0d8821710460b5c0168ee2800300140138eeb0036196c77b865d1df200dc77a80011d5e00cc446811b1de63b8c0e083a504a50006002803b004e3bac00d865b1dee197477c80371dea00041388ee303622eb418b882515be3bca01dc039004e3bac00d803b1dc6197477c80371dea00cc085401b807e3b8c00d803980723aba01fc005004e3bac01f8eaf022a00ce0198ee30037004c00d8156806700142cc8e4700823bd40198ef903aa0e745074041804e3bac01d8217030500fe01380011dd5002e138800a8003001472382ad1c8e122c01f8361000a08141f4848b0e223bcc00088550de63bd42ca8622807f0014141403d800a06f201dc0051a56018472340379c8e00ce002801b1dc6009c775848b006609ac13b8eaf00c21bfc69583a514b23bca019c01b1dc6122c1ac40178916005a00dc005006600dc77b865b00363be4009859f1c8e09cc1ac8485008900de01c8eaf0b3e00da01cc00501d500de0138eeb00363be401b848501da0d6201bc00517c63eb437a801306f20dec1cf83e900ae08140d1826b070e098c07f401b800a006c01b8737006500de002859f006703ac757401b9b2e075400d805b000d00be0028d9700b2002401d8ee3048a34ac0138eeb01d230fc4db848509260fa4550847d0d8a1b94886402d800a19f2015c0050ac5008e0578006804302bc011401d800a06c200cc005034d005e1398358802b09c40028296801700140bc40098012107c0028dfb004e37e40d3800b00062bac6798363180237dc0238dfc801337ec5c880050012380c6ee82c70029002e0048e03002e37fc005825b1bb9002e0028dfb168213f435b800b1c02002470180171bfe06c44128847210e05541f482710dea015c2ff835904ba3f84103863f090a1a8c6fe8d5908fa176c2678420802f00146fd80091c0609c40de87cd036a377427e908717ee0fa46fb85611b9500560ba8dca801700140138df9001633cc32d8fa5002a0df46fb4015890a00247018dcb04e600541ac8dfe802b001413e80771bfa0a3c001400b802a37dc00b800300ea002a00bc0050032169400a8df7002e37fc0c2865b0012380c00e8ddd0b261bd408880a71ab100761db8dfa803300540058df6802f09f4005cdfd004e37e432d800a802b030c006803d0006196c6ff80150b2e37f46e580050012380c0d98837037a1e8c0d38fad0dea009c6fc8277172a0d6433484850b7e0f8200ac65b0012380c0228dcb090a019a004c0250012172c6fd400b800a0d9a004c00f003a000a003c023000b001c0058019000a005c0208015003600247348dd102c2399a004c005001200540078003038e22740028009002a003c00181c7000e006400d800b0f4a073c0d58541072d001600a8027004a001400380190012006c7718e471dd637ec1d3805d091609ea00ac00500160024015877d1eae085c10e8014802f001c00b400580160014205840500421ca4251818680430024015800b000a103c2028019064a0084017800f0016001420780070032000c18f802c805f00940058005081e0fa40038d971c8e00bc0038019003500be02d8009009204ec0e782050eb21df403580b51bf50016013800b0b3600146268025000e0024017801d00663bcc77b82dd1dd500ce005859b17920012017c0050016166c019837b0022313443f8025000e006400d8eaf000e044a002c007003200cc43f801b0016166c1bd801106e600fc010802f004a000c0028e4701e61f2c1f88ef88043051c3be82e700410016004800b0b3600cc1bd801106e600fc0038019003600141cf835b1f5a00b402d802f046a01c405687151b5500ce01980070072009475780370032006c242800b0b36043c0dd8e47152a07840734039806e)) (q (ReplayFast.packedGroup 3 0x3eb43f480110712124c055847d00c6121426c84d707163b9c0338e42802300942e58007004e00147778e45002e3b82005caeb001300240188015003d002601285cb000e009c0028011003200cc00e88371ede00840048d771c56002c4498e8104e639cc02086af00260932004c025000a00442e58007003200843b2802709fa421c5c8813107d2107c0ad803b00ae08140ff82230102002400d80df013900867d680271dde34bc743836317223b9c20f8f9d008d00460128027003200cc7b280111ace0f547224011804a172c014800680173a0c1b18d14800b0014005803d00061df421e8035028d00160029157040a) (q (ReplayFast.packedGroup 2 0x51c11a807b087a0d2417380351ec2049a000c0250002002c00480250b96001c002800d1682004c5ef807d004500360088009001a002c01285cb000e0014009c0331eca004c72580291d0d004e0098e2b04b638d2009c01700523a02008c009001a002c01285cb000e001427e9087172201241f4841f0032) (ReplayFast.packedGroup 1 0x2003c0038015000a000a003c0150002003c0018147057a003c0178e3a800b00042e5800f0efa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33092 : (runProg 6 (evenMask 217) (s33092,get4 s33092 0) p33092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h58 h69 h74 h75 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u75 (R u65 Z447 65) 75) 105)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s33092 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3660,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5002,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,Z6064,Z1959,Z1959⟩,⟨(R Z2756 u50 50),Z7105,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z294 u69 69),Z3868,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5224,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),Z6412,(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,⟨Z3026,Z7413,Z3026,Z3026⟩⟩,⟨⟨(R Z590 u11 11),Z4183,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1576 32),Z5459,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,Z6747,Z2341,Z2341⟩,⟨Z3182,(R Z7733 u37 37),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4575,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1786 u51 51),Z5752,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2483 112),Z6941,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,Z5069,Z1147,Z1147⟩,⟨Z1995,Z6132,Z1995,Z1995⟩,⟨(R Z2784 u117 117),(R Z7151 u37 37),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,⟨(R u32 Z1425 32),Z5265,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2218 105),Z6548,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3051,Z7474,Z3051,Z3051⟩⟩,⟨⟨Z638,Z4283,Z638,Z638⟩,⟨(R u32 Z1627 32),Z5603,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),(R Z6798 u37 37),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7775 u37 37),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z4699,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1819,Z5821,Z1819,Z1819⟩,⟨(R Z2574 u122 122),(R Z6993 u37 37),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3495⟩⟩,⟨⟨⟨Z181,Z3799,Z181,Z181⟩,⟨(R u32 Z1212 32),Z5117,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,(R Z6180 u74 74),Z2021,Z2021⟩,⟨(R Z2861 u55 55),(R Z7213 u74 74),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z378,Z4039,Z378,Z378⟩,⟨(R u25 Z1473 25),Z5337,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2253 48),(R Z6606 u37 37),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,Z7529,Z3108,Z3108⟩⟩,⟨⟨Z679,Z4371,Z679,Z679⟩,⟨(R u96 Z1651 96),Z5660,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z6851,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3326⟩,⟨⟨Z989,Z4788,Z989,Z989⟩,⟨Z1852,Z5930,Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),Z7026,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3536⟩⟩,⟨⟨⟨Z261,Z3842,Z261,Z261⟩,⟨(R u25 Z1255 25),Z5147,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2061 112),(R Z6317 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u58 Z2959 58),(R Z7264 u74 74),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4111,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),Z5375,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,Z6718,Z2292,Z2292⟩,⟨Z3137,Z7588,Z3137,Z3137⟩⟩,⟨⟨Z740,Z4447,Z740,Z740⟩,⟨(R (R Z1737 u2 2) u50 50),Z5713,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2462 48),Z6895,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3384⟩,⟨⟨Z1024,Z4904,Z1024,Z1024⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5998 u37 37),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2678,Z7073,Z2678,Z2678⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1119 u21 21),Z5056,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1966,(R Z6072 u37 37),Z1966,Z1966⟩,⟨Z2772,Z7131,Z2772,Z2772⟩⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u25 Z1371 25),Z5237,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u58 Z2155 58),(R Z6420 u37 37),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3031,Z7422,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z601 75),Z4211,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1581 32),Z5505,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z6755 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3208,Z7740,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4611,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5772,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R Z6951 u37 37),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5075,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z2002 u55 55),(R Z6139 u37 37),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2822 119),Z7172,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3991,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1440 96),Z5272,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2225 75),(R Z6569 u37 37),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u58 Z3056 58),Z7488,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z647,Z4303,Z647,Z647⟩,⟨(R u32 Z1632 32),Z5625,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),Z6808,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7790,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4723,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1828,Z5841,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7000,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3503⟩⟩,⟨⟨⟨Z186,Z3813,Z186,Z186⟩,⟨(R u32 Z1219 32),Z5127,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,(R Z6198 u74 74),Z2030,Z2030⟩,⟨(R u119 Z2867 119),(R Z7221 u74 74),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z385,Z4059,Z385,Z385⟩,⟨(R u85 Z1500 85),Z5347,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2261 48),(R Z6622 u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z7534,Z3115,Z3115⟩⟩,⟨⟨Z693,Z4395,Z693,Z693⟩,⟨(R u96 Z1655 96),Z5671,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R Z6861 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3333⟩,⟨⟨Z993,Z4803,Z993,Z993⟩,⟨Z1857,Z5956,Z1857,Z1857⟩,⟨Z2660,(R Z7039 u74 74),Z2660,Z2660⟩,Z3559⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3848,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5167,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2070 112),Z6330,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),(R (R Z7271 u37 37) u74 74),(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨(R u75 Z555 75),Z4131,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1548 96),Z5394,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2317 u37 37) u41 41),Z6725,(R (R Z2317 u37 37) u41 41),(R (R Z2317 u37 37) u41 41)⟩,⟨(R Z3152 u117 117),Z7596,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u75 Z762 75),Z4463,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1752,Z5720,Z1752,Z1752⟩,⟨(R u48 Z2471 48),(R Z6907 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3394⟩,⟨⟨Z1030,Z4919,Z1030,Z1030⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),Z7085,(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1125 85),Z5060,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1970,(R Z6102 u74 74),Z1970,Z1970⟩,⟨Z2776,(R Z7137 u37 37),Z2776,Z2776⟩⟩,⟨⟨Z304,Z3877,Z304,Z304⟩,⟨(R u75 Z1394 75),Z5257,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6446,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3037,Z7451,Z3037,Z3037⟩⟩,⟨⟨Z621,Z4231,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5537,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z6763 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,Z7754,Z3234,Z3234⟩⟩,⟨⟨Z921,Z4639,Z921,Z921⟩,⟨Z1800,Z5784,Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6958,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩⟩,⟨⟨⟨Z160,Z3767,Z160,Z160⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5091,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2009 119),Z6150,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2832 119),(R Z7197 u74 74),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4007,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1450 96),Z5298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2229 105),Z6578,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3087,Z7495,Z3087,Z3087⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4331,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z5635,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,Z6817,Z2401,Z2401⟩,⟨Z3318,(R Z7807 u37 37),Z3318,Z3318⟩⟩,⟨⟨Z967,Z4751,Z967,Z967⟩,⟨Z1840,Z5869,Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z7007,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3512⟩⟩,⟨⟨⟨Z190,Z3823,Z190,Z190⟩,⟨(R u96 Z1235 96),Z5139,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),(R Z6216 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2873 119),(R (R Z7249 u37 37) u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z404,Z4075,Z404,Z404⟩,⟨(R u85 Z1512 85),Z5359,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2274 112),Z6656,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3125,(R Z7541 u37 37),Z3125,Z3125⟩⟩,⟨⟨(R Z718 u74 74),Z4415,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5699,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2434 112),Z6876,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3351⟩,⟨⟨Z1005,Z4848,Z1005,Z1005⟩,⟨Z1864,Z5970,Z1864,Z1864⟩,⟨Z2670,(R (R Z7045 u37 37) u74 74),Z2670,Z2670⟩,Z3613⟩⟩,⟨⟨⟨Z286,Z3854,Z286,Z286⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5185,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨(R u112 Z2076 112),Z6366,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z7292 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4151,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,Z6734,Z2330,Z2330⟩,⟨(R Z3157 u117 117),Z7604,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z774,Z4507,Z774,Z774⟩,⟨Z1757,Z5740,Z1757,Z1757⟩,⟨(R u112 Z2475 112),(R Z6915 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3412⟩,⟨⟨Z1037,Z4932,Z1037,Z1037⟩,⟨Z1950,(R Z6034 u74 74),Z1950,Z1950⟩,⟨Z2742,Z7090,Z2742,Z2742⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3722,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u85 Z1129 85),Z5065,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨Z2780,Z7144,Z2780,Z2780⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨(R Z1408 u89 89),Z5261,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2210 u41 41),Z6535,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3047,(R Z7462 u37 37),Z3047,Z3047⟩⟩,⟨⟨Z628,Z4259,Z628,Z628⟩,⟨(R u96 Z1605 96),Z5548,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z6785 u37 37),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3254 119),Z7768,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z928,Z4671,Z928,Z928⟩,⟨(R Z1814 u97 97),Z5788,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2552 113),Z6965,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3488⟩⟩,⟨⟨⟨Z173,Z3774,Z173,Z173⟩,⟨(R u119 Z1193 119),Z5104,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2017 119),Z6166,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7206 u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z360,Z4023,Z360,Z360⟩,⟨(R u96 Z1457 96),Z5306,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6596,Z2242,Z2242⟩,⟨Z3103,Z7522,Z3103,Z3103⟩⟩,⟨⟨Z671,Z4355,Z671,Z671⟩,⟨(R u96 Z1647 96),Z5649,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z6843,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,Z7842,Z3322,Z3322⟩⟩,⟨⟨(R Z984 u81 81),Z4773,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z5875,Z1846,Z1846⟩,⟨Z2645,(R Z7014 u37 37),Z2645,Z2645⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1242 96),Z5143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6300,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),(R (R Z7257 u37 37) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z4091,Z475,Z475⟩,⟨(R u32 Z1522 32),Z5368,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z6686,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3131 u57 57),Z7555,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4431,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1733 u50 50),Z5705,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2456 48),Z6888,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3372⟩,⟨⟨Z1017,Z4863,Z1017,Z1017⟩,⟨Z1868,Z5990,Z1868,Z1868⟩,⟨Z2674,(R Z7052 u74 74),Z2674,Z2674⟩,Z3617⟩⟩,⟨⟨⟨Z290,Z3861,Z290,Z290⟩,⟨(R (R Z1354 u74 74) u89 89),Z5198,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2121 105),Z6396,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7403 u37 37),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,⟨Z1570,Z5436,Z1570,Z1570⟩,⟨Z2336,(R Z6740 u37 37),Z2336,Z2336⟩,⟨(R u58 Z3165 58),(R Z7611 u37 37),(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4543,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1762 u97 97),Z5746,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2479 112),Z6936,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3420⟩,⟨⟨Z1041,Z4981,Z1041,Z1041⟩,⟨Z1955,Z6048,Z1955,Z1955⟩,⟨Z2749,Z7098,Z2749,Z2749⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3671,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5007,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1960,Z6066,Z1960,Z1960⟩,⟨(R Z2757 u50 50),Z7106,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z295 u69 69),Z3869,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1359 u74 74) u122 122),Z5225,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z6414,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,⟨Z3028,Z7414,Z3028,Z3028⟩⟩,⟨⟨Z591,Z4187,Z591,Z591⟩,⟨(R u32 Z1577 32),Z5464,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,(R Z6750 u74 74),Z2345,Z2345⟩,⟨(R Z3205 u122 122),Z7735,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4579,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1787 u3 3),Z5764,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2484 112),Z6946,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5070,Z1148,Z1148⟩,⟨(R (R Z1998 u37 37) u55 55),Z6134,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R Z2785 u117 117),Z7161,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z336,Z3979,Z336,Z336⟩,⟨(R u32 Z1430 32),Z5266,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6552,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3052,Z7478,Z3052,Z3052⟩⟩,⟨⟨(R Z639 u9 9),Z4287,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1628 32),Z5614,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6801,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7782,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),Z4703,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1820,Z5832,Z1820,Z1820⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6995,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3496⟩⟩,⟨⟨⟨Z182,Z3800,Z182,Z182⟩,⟨(R u32 Z1215 32),Z5122,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2022 119),(R Z6182 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2864 u55 55),(R Z7217 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z379,Z4043,Z379,Z379⟩,⟨Z1476,Z5342,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R Z6608 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,Z7530,Z3109,Z3109⟩⟩,⟨⟨Z680,Z4375,Z680,Z680⟩,⟨(R u96 Z1652 96),Z5661,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z6855,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3327⟩,⟨⟨Z990,Z4789,Z990,Z990⟩,⟨Z1853,Z5934,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),Z7029,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3553⟩⟩,⟨⟨⟨Z262,Z3843,Z262,Z262⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5148,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2064 112),(R Z6318 u37 37),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u58 Z2962 58),(R (R Z7266 u37 37) u74 74),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨(R u75 Z545 75),Z4115,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5377,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,Z6721,Z2295,Z2295⟩,⟨Z3138,(R Z7589 u37 37),Z3138,Z3138⟩⟩,⟨⟨(R Z747 u11 11),Z4451,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1749,Z5714,Z1749,Z1749⟩,⟨(R u48 Z2465 48),Z6896,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3385⟩,⟨⟨Z1025,Z4910,Z1025,Z1025⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6000 u37 37),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2679,(R Z7074 u37 37),Z2679,Z2679⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5057,Z1121,Z1121⟩,⟨Z1967,Z6080,Z1967,Z1967⟩,⟨Z2773,Z7132,Z2773,Z2773⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u25 Z1373 25),Z5242,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u58 Z2156 58),Z6428,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3032,Z7444,Z3032,Z3032⟩⟩,⟨⟨(R Z617 u74 74),Z4215,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),Z5506,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R (R Z6756 u37 37) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3210 u122 122),(R Z7743 u37 37),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4615,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5779,Z1796,Z1796⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6953,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u119 Z1181 119),Z5077,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2004,(R Z6140 u37 37),Z2004,Z2004⟩,⟨(R u119 Z2823 119),(R Z7189 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3995,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2226 105),(R Z6570 u37 37),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u58 Z3066 58),Z7491,(R u58 Z3066 58),(R u58 Z3066 58)⟩⟩,⟨⟨Z654,Z4307,Z654,Z654⟩,⟨(R u32 Z1633 32),Z5629,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z6810 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7796,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4727,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1830,Z5852,Z1830,Z1830⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7001 u37 37),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3505⟩⟩,⟨⟨⟨Z187,Z3814,Z187,Z187⟩,⟨(R u32 Z1221 32),Z5133,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),(R (R Z6202 u37 37) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2869 119),(R Z7222 u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z400,Z4063,Z400,Z400⟩,⟨(R u85 Z1501 85),Z5349,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2266,(R Z6624 u37 37),Z2266,Z2266⟩,⟨Z3119,Z7537,Z3119,Z3119⟩⟩,⟨⟨Z697,Z4399,Z697,Z697⟩,⟨(R u96 Z1656 96),Z5679,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R Z6862 u37 37),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3335⟩,⟨⟨Z996,Z4828,Z996,Z996⟩,⟨Z1858,Z5958,Z1858,Z1858⟩,⟨Z2664,(R Z7040 u74 74),Z2664,Z2664⟩,Z3560⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3849,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1307,Z5173,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6344,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R Z7278 u74 74),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨(R u75 Z556 75),Z4135,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1549 96),Z5408,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2326 105),Z6726,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R Z3153 u117 117),(R Z7597 u37 37),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u75 Z763 75),Z4467,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1753,Z5727,Z1753,Z1753⟩,⟨(R u112 Z2472 112),(R Z6908 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3395⟩,⟨⟨Z1031,Z4920,Z1031,Z1031⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨Z2734,Z7086,Z2734,Z2734⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1126 85),Z5062,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1971,(R Z6104 u74 74),Z1971,Z1971⟩,⟨Z2777,Z7139,Z2777,Z2777⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨(R u75 Z1396 75),Z5258,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,⟨Z3038,(R Z7453 u37 37),Z3038,Z3038⟩⟩,⟨⟨Z622,Z4243,Z622,Z622⟩,⟨(R u96 Z1602 96),Z5540,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z6779,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3235 u55 55),Z7757,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z922,Z4643,Z922,Z922⟩,⟨Z1809,Z5785,Z1809,Z1809⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6961,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3462⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5092,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2010,Z6151,Z2010,Z2010⟩,⟨(R u119 Z2833 119),(R Z7201 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z353,Z4011,Z353,Z353⟩,⟨(R u96 Z1451 96),Z5303,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6580,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨(R Z3099 u122 122),Z7496,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4335,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1644 96),Z5636,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z6839,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,(R Z7810 u37 37),Z3319,Z3319⟩⟩,⟨⟨Z968,Z4757,Z968,Z968⟩,⟨Z1843,Z5870,Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z7008,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3514⟩⟩,⟨⟨⟨Z191,Z3826,Z191,Z191⟩,⟨(R u96 Z1236 96),Z5140,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R Z6230 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2876 119),(R Z7251 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z405,Z4079,Z405,Z405⟩,⟨(R Z1515 u89 89),Z5360,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),Z6668,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3126 u57 57),(R Z7544 u37 37),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4419,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2435 112),Z6877,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3352⟩,⟨⟨Z1014,Z4854,Z1014,Z1014⟩,⟨Z1865,Z5974,Z1865,Z1865⟩,⟨Z2671,(R Z7047 u74 74),Z2671,Z2671⟩,Z3614⟩⟩,⟨⟨⟨Z287,Z3855,Z287,Z287⟩,⟨(R u58 (R u25 Z1317 25) 58),Z5186,(R u58 (R u25 Z1317 25) 58),(R u58 (R u25 Z1317 25) 58)⟩,⟨(R u105 Z2110 105),(R Z6370 u37 37),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3006,Z7398,Z3006,Z3006⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4155,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1559 96),Z5415,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2332 105),Z6735,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3158,(R Z7606 u37 37),Z3158,Z3158⟩⟩,⟨⟨Z777,Z4519,Z777,Z777⟩,⟨(R Z1759 u97 97),Z5743,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2476 112),(R Z6916 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3413⟩,⟨⟨Z1038,Z4939,Z1038,Z1038⟩,⟨Z1951,(R Z6036 u74 74),Z1951,Z1951⟩,⟨Z2743,Z7093,Z2743,Z2743⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3726,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1130 85),Z5066,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨(R Z2781 u117 117),(R Z7146 u37 37),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R Z322 u3 3),Z3884,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨(R (R Z2211 u11 11) u41 41),Z6536,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3048,(R Z7463 u37 37),Z3048,Z3048⟩⟩,⟨⟨Z632,Z4263,Z632,Z632⟩,⟨(R u96 Z1606 96),Z5581,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z6788,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,(R Z7770 u37 37),Z3260,Z3260⟩⟩,⟨⟨(R Z930 u81 81),Z4679,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1815 u97 97),Z5815,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2554 113),Z6966,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩⟩,⟨⟨⟨Z174,Z3793,Z174,Z174⟩,⟨(R u119 Z1194 119),Z5105,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2018,Z6168,Z2018,Z2018⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7207 u37 37) u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z365,Z4027,Z365,Z365⟩,⟨(R u96 Z1458 96),Z5312,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z6597,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3104 u122 122),(R Z7523 u37 37),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z676,Z4359,Z676,Z676⟩,⟨(R u96 Z1648 96),Z5652,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z6846,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7848,Z3323,Z3323⟩⟩,⟨⟨(R Z985 u81 81),Z4774,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1847,Z5879,Z1847,Z1847⟩,⟨Z2646,(R Z7015 u37 37),Z2646,Z2646⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1244 96),Z5144,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6310,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z7259 u74 74),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,⟨(R u32 Z1523 32),Z5369,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z6712,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3132,Z7556,Z3132,Z3132⟩⟩,⟨⟨Z724,Z4435,Z724,Z724⟩,⟨(R Z1734 u2 2),Z5706,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2457 48),Z6891,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3375⟩,⟨⟨Z1018,Z4867,Z1018,Z1018⟩,⟨Z1869,Z5992,Z1869,Z1869⟩,⟨Z2675,Z7068,Z2675,Z2675⟩,Z3618⟩⟩,⟨⟨⟨Z291,Z3862,Z291,Z291⟩,⟨(R (R Z1355 u89 89) u122 122),Z5203,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6398,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7406,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z580,Z4171,Z580,Z580⟩,⟨(R u32 Z1573 32),Z5440,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2338 105),Z6742,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3166,Z7618,Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4547,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1763 u97 97),Z5747,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2480 112),Z6937,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3432⟩,⟨⟨(R u85 Z1070 85),Z4989,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1956,Z6050,Z1956,Z1956⟩,⟨Z2750,(R Z7099 u37 37),Z2750,Z2750⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5014,Z1095,Z1095⟩,⟨Z1962,Z6068,Z1962,Z1962⟩,⟨(R Z2759 u50 50),Z7128,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z296 u69 69),Z3870,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z3029,(R Z7415 u37 37),Z3029,Z3029⟩⟩,⟨⟨(R u75 Z599 75),Z4199,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1578 32),Z5491,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R Z6751 u74 74),Z2348,Z2348⟩,⟨(R Z3206 u122 122),Z7736,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z883,Z4583,Z883,Z883⟩,⟨(R (R Z1788 u3 3) u51 51),Z5765,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),Z6949,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3760,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5071,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1999 u37 37),Z6136,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u119 Z2820 119),Z7165,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z343,Z3983,Z343,Z343⟩,⟨(R u32 Z1431 32),Z5267,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,Z6562,Z2223,Z2223⟩,⟨(R u58 Z3054 58),Z7481,(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨(R Z643 u9 9),Z4291,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1629 32),Z5618,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6804,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7786,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z936,Z4711,Z936,Z936⟩,⟨Z1821,Z5835,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6996,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩⟩,⟨⟨⟨Z184,Z3801,Z184,Z184⟩,⟨(R u32 Z1216 32),Z5124,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2023 119),(R Z6184 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2865 u55 55),(R Z7218 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z380,Z4051,Z380,Z380⟩,⟨Z1482,Z5343,Z1482,Z1482⟩,⟨(R u48 Z2259 48),(R Z6610 u37 37),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3113,(R Z7531 u37 37),Z3113,Z3113⟩⟩,⟨⟨Z689,Z4387,Z689,Z689⟩,⟨(R u96 Z1653 96),Z5668,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R Z6857 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3328⟩,⟨⟨Z991,Z4794,Z991,Z991⟩,⟨Z1854,Z5951,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),Z7030,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3555⟩⟩,⟨⟨⟨Z263,Z3845,Z263,Z263⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5152,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6319 u37 37),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u58 Z2965 58),(R (R Z7267 u37 37) u74 74),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨(R u75 Z546 75),Z4119,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1546 96),Z5381,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,Z6722,Z2305,Z2305⟩,⟨Z3141,Z7591,Z3141,Z3141⟩⟩,⟨⟨(R Z749 u11 11),Z4455,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1750,Z5715,Z1750,Z1750⟩,⟨(R u48 Z2466 48),(R Z6903 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3388⟩,⟨⟨Z1027,Z4911,Z1027,Z1027⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6006,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2680,Z7077,Z2680,Z2680⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1122 85),Z5058,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨Z2774,Z7135,Z2774,Z2774⟩⟩,⟨⟨Z302,Z3875,Z302,Z302⟩,⟨(R u25 Z1375 25),Z5247,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u105 Z2164 105),Z6432,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3034,(R Z7445 u37 37),Z3034,Z3034⟩⟩,⟨⟨Z618,Z4223,Z618,Z618⟩,⟨(R u96 Z1599 96),Z5508,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R Z6758 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,(R Z7746 u37 37),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4627,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z5781,Z1797,Z1797⟩,⟨(R u113 Z2506 113),Z6954,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3455⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨(R u85 Z1185 85),Z5078,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2006 119),Z6148,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2830 119),(R Z7193 u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3999,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1445 96),Z5287,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2227 105),(R Z6571 u37 37),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3077,Z7492,Z3077,Z3077⟩⟩,⟨⟨Z660,Z4319,Z660,Z660⟩,⟨(R u32 Z1636 32),Z5630,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z6812,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7803 u37 37),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4731,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5863,Z1834,Z1834⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7003,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3506⟩⟩,⟨⟨⟨Z188,Z3816,Z188,Z188⟩,⟨(R u96 Z1229 96),Z5137,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),(R (R Z6204 u37 37) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2870 119),(R Z7226 u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z401,Z4067,Z401,Z401⟩,⟨(R u85 Z1506 85),Z5350,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2269 112),(R Z6626 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3120,Z7538,Z3120,Z3120⟩⟩,⟨⟨Z706,Z4403,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5686,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z6869,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3337⟩,⟨⟨Z999,Z4835,Z999,Z999⟩,⟨Z1859,(R Z5962 u74 74),Z1859,Z1859⟩,⟨Z2665,(R Z7043 u74 74),Z2665,Z2665⟩,Z3561⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3850,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u25 Z1312 25),Z5183,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2073 112),Z6346,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z7282 u74 74),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨(R u75 Z558 75),Z4139,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1556 96),Z5409,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2327 105),Z6729,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R Z3155 u117 117),Z7599,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 Z767 75),Z4471,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R u112 Z2473 112),(R (R Z6909 u37 37) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3397⟩,⟨⟨Z1035,Z4926,Z1035,Z1035⟩,⟨(R Z1945 u37 37),Z6026,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2736,(R Z7087 u37 37),Z2736,Z2736⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3719,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1127 85),Z5063,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1972,Z6110,Z1972,Z1972⟩,⟨Z2778,Z7140,Z2778,Z2778⟩⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,⟨(R u75 Z1403 75),Z5259,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2197,Z6533,Z2197,Z2197⟩,⟨Z3044,Z7456,Z3044,Z3044⟩⟩,⟨⟨Z626,Z4247,Z626,Z626⟩,⟨(R u96 Z1603 96),Z5541,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z6780,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3236 u55 55),Z7758,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z923,Z4663,Z923,Z923⟩,⟨(R Z1812 u97 97),Z5786,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2549 113),Z6962,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3771,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5097,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2013 119),Z6162,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7202 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z354,Z4015,Z354,Z354⟩,⟨(R u96 Z1452 96),Z5304,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6582,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨(R Z3100 u122 122),Z7499,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4339,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z5640,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R Z6840 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3320,(R Z7811 u37 37),Z3320,Z3320⟩⟩,⟨⟨Z969,Z4758,Z969,Z969⟩,⟨Z1844,Z5871,Z1844,Z1844⟩,⟨(R u113 Z2617 113),(R Z7010 u37 37),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3515⟩⟩,⟨⟨⟨Z192,Z3827,Z192,Z192⟩,⟨(R u96 Z1238 96),Z5141,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z6294,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,(R Z7252 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,⟨(R u32 Z1520 32),Z5362,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z6672,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3127 u57 57),(R Z7545 u37 37),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4423,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6883,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3357⟩,⟨⟨Z1015,Z4859,Z1015,Z1015⟩,⟨Z1866,Z5978,Z1866,Z1866⟩,⟨Z2672,(R Z7048 u74 74),Z2672,Z2672⟩,Z3615⟩⟩,⟨⟨⟨Z288,Z3857,Z288,Z288⟩,⟨Z1324,Z5192,Z1324,Z1324⟩,⟨(R u105 Z2112 105),(R Z6372 u37 37),(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z3009,Z7401,Z3009,Z3009⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4159,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1560 96),Z5416,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2333 105),Z6738,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R u58 Z3163 58),(R Z7607 u37 37),(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4527,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1760 u97 97),Z5744,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2477 112),Z6932,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3417⟩,⟨⟨Z1039,Z4942,Z1039,Z1039⟩,⟨Z1953,Z6042,Z1953,Z1953⟩,⟨Z2744,Z7094,Z2744,Z2744⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1131 85),Z5067,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,⟨(R Z2782 u117 117),(R Z7147 u37 37),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z326 u3 3),Z3885,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1419 32),Z5263,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z6540 u37 37),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3049,(R Z7466 u37 37),Z3049,Z3049⟩⟩,⟨⟨Z633,Z4275,Z633,Z633⟩,⟨(R u96 Z1607 96),Z5591,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z6793,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,(R Z7771 u37 37),Z3264,Z3264⟩⟩,⟨⟨(R Z931 u81 81),Z4683,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1817 u97 97),Z5816,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2555 113),Z6970,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩,⟨⟨⟨Z178,Z3794,Z178,Z178⟩,⟨(R u32 Z1209 32),Z5110,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2019 119),(R Z6174 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7209 u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z375,Z4031,Z375,Z375⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z6598,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z7525,Z3105,Z3105⟩⟩,⟨⟨Z677,Z4363,Z677,Z677⟩,⟨(R u96 Z1649 96),Z5653,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6847,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3324⟩,⟨⟨(R Z986 u81 81),Z4779,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1848,Z5883,Z1848,Z1848⟩,⟨Z2647,Z7022,Z2647,Z2647⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3831,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1245 96),Z5145,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6314,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 (R u105 Z2936 105) 113),(R Z7260 u74 74),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4103,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5370,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R Z6714 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3134,Z7559,Z3134,Z3134⟩⟩,⟨⟨Z738,Z4439,Z738,Z738⟩,⟨(R (R Z1735 u2 2) u50 50),Z5707,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2458 48),Z6892,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3378⟩,⟨⟨Z1019,Z4874,Z1019,Z1019⟩,⟨Z1870,Z5994,Z1870,Z1870⟩,⟨Z2676,Z7069,Z2676,Z2676⟩,Z3619⟩⟩,⟨⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5211,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z6400,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7409,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z586 u11 11),Z4175,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1574 32),Z5441,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2339 105),Z6743,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u58 Z3175 58),Z7622,(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4559,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z6938 u37 37),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3433⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4992,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1957,Z6052,Z1957,Z1957⟩,⟨Z2754,Z7101,Z2754,Z2754⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3675,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z1963,(R Z6070 u37 37),Z1963,Z1963⟩,⟨Z2771,(R Z7129 u37 37),Z2771,Z2771⟩⟩,⟨⟨(R Z297 u69 69),Z3872,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 Z1362 25),Z5236,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u58 Z2153 58),(R Z6418 u37 37),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3030,Z7418,Z3030,Z3030⟩⟩,⟨⟨(R u75 Z600 75),Z4203,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1580 32),Z5492,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R Z6754 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3207 u122 122),Z7739,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z894,Z4607,Z894,Z894⟩,⟨(R (R Z1789 u3 3) u51 51),Z5770,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z6950,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3761,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1175 85),Z5072,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2000 u37 37) u55 55),(R Z6138 u37 37),(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨(R u119 Z2821 119),Z7166,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z346,Z3987,Z346,Z346⟩,⟨(R u32 Z1432 32),Z5269,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2224 75),Z6566,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u58 Z3055 58),Z7482,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨(R Z644 u9 9),Z4299,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1631 32),Z5624,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6805,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7789,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z941,Z4715,Z941,Z941⟩,⟨Z1822,Z5837,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6999,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩⟩,⟨⟨⟨Z185,Z3810,Z185,Z185⟩,⟨(R u32 Z1218 32),Z5125,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R Z6194 u74 74),Z2025,Z2025⟩,⟨Z2866,(R (R Z7219 u37 37) u74 74),Z2866,Z2866⟩⟩,⟨⟨Z383,Z4055,Z383,Z383⟩,⟨(R u25 Z1485 25),Z5345,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2260 48),(R Z6612 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3114,Z7533,Z3114,Z3114⟩⟩,⟨⟨Z692,Z4391,Z692,Z692⟩,⟨(R u96 Z1654 96),Z5669,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),(R Z6858 u37 37),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3331⟩,⟨⟨Z992,Z4797,Z992,Z992⟩,⟨Z1856,Z5954,Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),Z7036,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3557⟩⟩,⟨⟨⟨Z267,Z3847,Z267,Z267⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5160,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2067 112),Z6328,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R (R Z7270 u37 37) u74 74),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨(R u75 Z548 75),Z4123,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1547 96),Z5393,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,(R Z6723 u37 37),Z2311,Z2311⟩,⟨Z3147,Z7592,Z3147,Z3147⟩⟩,⟨⟨(R u75 Z761 75),Z4459,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1751,Z5716,Z1751,Z1751⟩,⟨(R u48 Z2468 48),(R Z6904 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3392⟩,⟨⟨Z1029,Z4916,Z1029,Z1029⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6008,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2686 49),Z7082,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1124 85),Z5059,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1969,Z6098,Z1969,Z1969⟩,⟨Z2775,Z7136,Z2775,Z2775⟩⟩,⟨⟨Z303,Z3876,Z303,Z303⟩,⟨(R Z1385 u11 11),Z5253,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u105 Z2167 105),Z6444,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3035,Z7447,Z3035,Z3035⟩⟩,⟨⟨Z620,Z4227,Z620,Z620⟩,⟨(R u96 Z1600 96),Z5511,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R Z6759 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3232 u55 55),(R Z7747 u37 37),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z920,Z4635,Z920,Z920⟩,⟨Z1798,Z5782,Z1798,Z1798⟩,⟨(R u113 Z2508 113),Z6957,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3456⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨(R u85 Z1186 85),Z5083,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2007,Z6149,Z2007,Z2007⟩,⟨(R u119 Z2831 119),(R (R Z7194 u37 37) u74 74),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z350 u69 69),Z4003,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1446 96),Z5293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 (R u75 Z2228 75) 105),(R Z6572 u37 37),(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3086,(R Z7493 u37 37),Z3086,Z3086⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4327,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1640 32),Z5634,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2399,Z6813,Z2399,Z2399⟩,⟨Z3317,(R Z7806 u37 37),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4741,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z5868,Z1839,Z1839⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7004,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3510⟩⟩,⟨⟨⟨Z189,Z3817,Z189,Z189⟩,⟨(R u96 Z1232 96),Z5138,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z6212 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2872 119),(R Z7248 u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,⟨(R u85 Z1507 85),Z5353,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2273 112),(R Z6628 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3121,(R Z7540 u37 37),Z3121,Z3121⟩⟩,⟨⟨Z717,Z4411,Z717,Z717⟩,⟨(R u96 Z1658 96),Z5692,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z6873,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3339⟩,⟨⟨Z1001,Z4839,Z1001,Z1001⟩,⟨Z1860,(R Z5964 u74 74),Z1860,Z1860⟩,⟨Z2666,(R Z7044 u74 74),Z2666,Z2666⟩,Z3572⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3852,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u25 Z1315 25),Z5184,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u112 Z2074 112),Z6362,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R Z7285 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4147,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5413,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2328 105),Z6730,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R Z3156 u117 117),Z7600,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u75 Z768 75),Z4503,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨(R u112 Z2474 112),(R Z6912 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3399⟩,⟨⟨Z1036,Z4927,Z1036,Z1036⟩,⟨(R Z1948 u37 37),Z6030,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2737,Z7089,Z2737,Z2737⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1128 85),Z5064,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1973,Z6112,Z1973,Z1973⟩,⟨Z2779,Z7143,Z2779,Z2779⟩⟩,⟨⟨Z310,Z3880,Z310,Z310⟩,⟨(R u75 Z1406 75),Z5260,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2206,Z6534,Z2206,Z2206⟩,⟨Z3046,Z7460,Z3046,Z3046⟩⟩,⟨⟨Z627,Z4255,Z627,Z627⟩,⟨(R u96 Z1604 96),Z5547,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z6783,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3248 119),Z7761,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z927,Z4667,Z927,Z927⟩,⟨(R Z1813 u97 97),Z5787,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2551 113),(R Z6963 u37 37),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3773,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u119 Z1192 119),Z5100,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2015 119),Z6164,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7205 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z359,Z4019,Z359,Z359⟩,⟨(R u96 Z1456 96),Z5305,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2235 75),Z6594,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3101 u122 122),Z7500,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4343,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5647,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z6842,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,(R Z7817 u37 37),Z3321,Z3321⟩⟩,⟨⟨Z971,Z4763,Z971,Z971⟩,⟨Z1845,Z5872,Z1845,Z1845⟩,⟨Z2628,(R Z7011 u37 37),Z2628,Z2628⟩,Z3528⟩⟩,⟨⟨⟨Z193,Z3828,Z193,Z193⟩,⟨(R u96 Z1241 96),Z5142,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6298,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2892,(R Z7256 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,⟨(R u32 Z1521 32),Z5363,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z6684,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3130 u57 57),Z7552,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z721,Z4427,Z721,Z721⟩,⟨Z1723,Z5704,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6887,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3359⟩,⟨⟨Z1016,Z4861,Z1016,Z1016⟩,⟨Z1867,Z5980,Z1867,Z1867⟩,⟨Z2673,(R Z7051 u74 74),Z2673,Z2673⟩,Z3616⟩⟩,⟨⟨⟨Z289,Z3860,Z289,Z289⟩,⟨(R u58 Z1327 58),Z5197,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u105 Z2115 105),Z6380,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z3018,Z7402,Z3018,Z3018⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4163,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1561 96),Z5417,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2334 105),Z6739,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R u58 Z3164 58),(R Z7610 u37 37),(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4535,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1761 u97 97),Z5745,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2478 112),Z6933,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3418⟩,⟨⟨Z1040,Z4969,Z1040,Z1040⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨Z2748,Z7097,Z2748,Z2748⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3756,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1140,Z5068,Z1140,Z1140⟩,⟨Z1977,Z6130,Z1977,Z1977⟩,⟨(R Z2783 u117 117),(R Z7150 u37 37),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,⟨(R u32 Z1420 32),Z5264,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2217 105),Z6546,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3050,(R Z7467 u37 37),Z3050,Z3050⟩⟩,⟨⟨Z634,Z4279,Z634,Z634⟩,⟨(R u96 Z1608 96),Z5597,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6796,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7774 u37 37),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z932 u81 81),Z4687,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,Z5820,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6992,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3493⟩⟩,⟨⟨⟨Z180,Z3797,Z180,Z180⟩,⟨(R u32 Z1210 32),Z5116,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2020 119),(R Z6178 u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,(R Z7210 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z377,Z4035,Z377,Z377⟩,⟨(R u25 Z1472 25),Z5336,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2249 48),Z6600,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3107,Z7526,Z3107,Z3107⟩⟩,⟨⟨Z678,Z4367,Z678,Z678⟩,⟨(R u96 Z1650 96),Z5658,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R Z6848 u37 37),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3325⟩,⟨⟨(R Z988 u81 81),Z4786,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1850,(R Z5887 u74 74),Z1850,Z1850⟩,⟨Z2648,Z7025,Z2648,Z2648⟩,Z3534⟩⟩,⟨⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R u96 Z1247 96),Z5146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z6316,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u58 Z2958 58),(R Z7263 u74 74),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4107,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z5374,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z6716,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3135,Z7566,Z3135,Z3135⟩⟩,⟨⟨Z739,Z4443,Z739,Z739⟩,⟨(R (R Z1736 u2 2) u50 50),Z5712,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6893 u37 37),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3380⟩,⟨⟨Z1022,Z4903,Z1022,Z1022⟩,⟨Z1899,Z5996,Z1899,Z1899⟩,⟨Z2677,Z7072,Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5217,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),Z6410,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7410,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z588 u11 11),Z4179,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1575 32),Z5453,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2340 105),Z6746,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u58 Z3176 58),Z7626,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4567,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5751,Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z6940,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3434⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5001,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1958,Z6062,Z1958,Z1958⟩,⟨(R Z2755 u50 50),Z7102,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33092 ok33092)
