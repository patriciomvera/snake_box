import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32131 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 756694358199435294) (lf 1204363) (lf 1204363)) (node (lf 129754989961356) (lf 7896026211044618059816) (lf 129754989961356) (lf 129754989961356)) (node (lf 113813078204559) (lf 9529868302) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980533467) (lf 1098989367672602698) (lf 16980533467) (lf 16980533467))) (node (node (lf 96216999387275) (lf 963869287243235380) (lf 96216999387275) (lf 96216999387275)) (node (lf 12349530278) (lf 134148203487252) (lf 12349530278) (lf 12349530278)) (node (lf 47834326425623) (lf 1099008059235991572) (lf 47834326425623) (lf 47834326425623)) (lf 3408169)) (node (node (lf 1253401) (lf 5756068777307456864272) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 6124949611188743929864) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1098962979258777626) (lf 6375989279) (lf 6375989279)) (lf 3424597)) (node (node (lf 52231030431771) (lf 8043555121041219354652) (lf 52231030431771) (lf 52231030431771)) (node (lf 119310502125705) (lf 747674506507747340) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974385) (lf 1062940778772643878) (lf 1974385) (lf 1974385)) (lf 878296495001272336))) (node (node (node (lf 22541666230281) (lf 1080953531370700830) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 8043618185729653817398) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 10066509844) (lf 14027448521) (lf 14027448521)) (lf 1056889)) (node (node (lf 82209907429036952849072140) (lf 900822190994817082) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 1318954) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 10067296278) (lf 5973401673) (lf 5973401673)) (lf 3162419)) (node (node (lf 1269787) (lf 6420178585559972954128) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 74770146295816) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 13556596778) (lf 1712289) (lf 1712289)) (lf 3228003)) (node (node (lf 1319065) (lf 9297996768450533867548) (lf 1319065) (lf 1319065)) (node (lf 50033081294923) (lf 7748326142271943819276) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007283) (lf 7453376409769309945894) (lf 2007283) (lf 2007283)) (lf 734172511369134104))) (node (node (node (lf 10403045515) (lf 783720904101576748) (lf 10403045515) (lf 10403045515)) (node (lf 11879653521) (lf 8855365006862502707272) (lf 11879653521) (lf 11879653521)) (node (lf 133605092925651) (lf 14093533204) (lf 133605092925651) (lf 133605092925651)) (lf 3440913)) (node (node (lf 14161207443) (lf 1080973872671359048) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 15570313320) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 945838390623223830) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 120409073885339) (lf 7895909108658213191704) (lf 120409073885339) (lf 120409073885339)) (node (lf 954875284611965122) (lf 115457848393736) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136905372803241) (lf 115461874925636) (lf 136905372803241) (lf 136905372803241)) (lf 3539313)) (node (node (lf 89464347826477860678582280) (lf 7822194193255813709854) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 747674507313201164) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664330421) (lf 1044926380934758438) (lf 139104664330421) (lf 139104664330421)) (lf 954852741401444376))) (node (node (node (lf 112711552966797) (lf 837765199141748782) (lf 112711552966797) (lf 112711552966797)) (node (lf 16376103093) (lf 945844441829752844) (lf 16376103093) (lf 16376103093)) (node (lf 102762974726248130400632852) (lf 129749620178964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293467)) (node (node (lf 1252030385236410391) (lf 1135020368882270286) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107741) (lf 1098986069003108385) (lf 8389107741) (lf 8389107741)) (node (lf 120410617757850) (lf 10335174682) (lf 120410617757850) (lf 120410617757850)) (lf 3342667)) (node (node (lf 85835946946058649289785356) (lf 6346391615862070296604) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166964805) (lf 1098953083654062088) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314407980) (lf 127557442535506) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375485)) (node (node (lf 58827831894059) (lf 7600896314765679738910) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062962225558880396) (lf 8707809035685718540300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528440295481) (lf 891820483057057842) (lf 66528440295481) (lf 66528440295481)) (lf 878304192388087836)))) (node (node (node (node (lf 1597587) (lf 810737553727979550) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 9297969755648862617644) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 115458251046926) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 113811198713999) (lf 1135006073083625524) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 891795194289332246) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 693636809342795798) (lf 65426780905495) (lf 65426780905495)) (lf 3195179)) (node (node (lf 84628054252200188107210772) (lf 6420151563962208682000) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 7453115184498247565320) (lf 516145) (lf 516145)) (node (lf 1056863) (lf 11140481062) (lf 1056863) (lf 1056863)) (lf 3490139)) (node (node (lf 87421577519247) (lf 6862999529118679597084) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107668906181) (lf 909804095509004300) (lf 128107668906181) (lf 128107668906181)) (node (lf 13577380161132188991536) (lf 891803990382493734) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 819744752043212816))) (node (node (node (lf 92919001391241) (lf 810740302842593320) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 7600959380553625829434) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 1098960780235292692) (lf 16174948557) (lf 16174948557)) (lf 3350935)) (node (node (lf 97316511015053) (lf 963872585778118714) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 1056818) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 7305658333195195957270) (lf 8120901717) (lf 8120901717)) (lf 3326259)) (node (node (lf 50031738740763) (lf 7822131135164449013776) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442483872) (lf 675614714251886600) (lf 103366442483872) (lf 103366442483872)) (node (lf 1990819) (lf 16375513130) (lf 1990819) (lf 1990819)) (lf 3178857)) (node (node (lf 30239724216359) (lf 9298077833243826683932) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 91268860657676) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 9002902911963730853926) (lf 68727597867093) (lf 68727597867093)) (lf 756694357796782104))) (node (node (node (lf 1946296333) (lf 900814494413422636) (lf 1946296333) (lf 1946296333)) (node (lf 32439284441139) (lf 88520216551438) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 966676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211543)) (node (node (lf 29139004497941) (lf 927853684363739212) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107355) (lf 966689) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 8560172038198548529174) (lf 1794139) (lf 1794139)) (lf 3227975)) (node (node (lf 120407194820747) (lf 6641539518842936737816) (lf 120407194820747) (lf 120407194820747)) (node (lf 1630279) (lf 9127772168) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 13154304068) (lf 136355549880488) (lf 136355549880488)) (lf 3277175)) (node (node (lf 101716168335497) (lf 7379481342685233922078) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 8560036924712169029644) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135041812513849524) (lf 108856349179946) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1080953530968047640))) (node (node (node (lf 918828892453707914) (lf 954858789453594670) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424767508531) (lf 9530515470) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771141) (lf 111055640870932) (lf 134704738771141) (lf 134704738771141)) (lf 3473693)) (node (node (lf 100615582834835) (lf 1117009266760155220) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091067) (lf 1044943976006484038) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 115459056353306) (lf 6241869853) (lf 6241869853)) (lf 3359055)) (node (node (lf 85837127663781805736230924) (lf 7379409283991684235292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091565) (lf 129757942218856) (lf 139104396091565) (lf 139104396091565)) (lf 3473789)) (node (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 882783596853755918) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905641238745) (lf 945864778902454322) (lf 136905641238745) (lf 136905641238745)) (lf 927831143905607708)))) (node (node (node (node (lf 565257) (lf 900809546275553310) (lf 565257) (lf 565257)) (node (lf 11142112670088899641358) (lf 8043618181331607306286) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465169) (lf 9530425358) (lf 5436465169) (lf 5436465169)) (lf 14020102025498824769596)) (node (node (lf 783713206245908618) (lf 927841589735833654) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639543) (lf 882794047985975322) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 10066739222) (lf 119311441748119) (lf 119311441748119)) (lf 3326251)) (node (node (lf 119307280507017) (lf 6420169578360718196752) (lf 119307280507017) (lf 119307280507017)) (node (lf 499745) (lf 78074452492296) (lf 499745) (lf 499745)) (node (lf 761889) (lf 115459861659686) (lf 761889) (lf 761889)) (lf 3408225)) (node (node (lf 87971601760398) (lf 8043600157037493141532) (lf 87971601760398) (lf 87971601760398)) (node (lf 128107668906121) (lf 1098955282677137420) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177961) (lf 1098969576328544294) (lf 16175177961) (lf 16175177961)) (lf 918823943845543952))) (node (node (node (lf 92369178460297) (lf 918826693899681832) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703057) (lf 8043699252721969889338) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 1062934181702746132) (lf 16174948497) (lf 16174948497)) (lf 3482023)) (node (node (lf 97316510998665) (lf 1116994973108994106) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 13288128545) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 747680009434742806) (lf 8120901657) (lf 8120901657)) (lf 3506491)) (node (node (lf 87421711769747) (lf 8043618164838932889616) (lf 87421711769747) (lf 87421711769747)) (node (lf 1728707) (lf 6125012661583527231496) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 13556596786) (lf 66528037642281) (lf 66528037642281)) (lf 3244397)) (node (node (lf 100617059377319) (lf 8855419025868775440412) (lf 100617059377319) (lf 100617059377319)) (node (lf 981896882577490058) (lf 108861046964236) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1675407239156768852) (lf 8707773021182350671910) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 878297595049787416))) (node (node (node (lf 42334217707533) (lf 954870334929666092) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 882794046778015752) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 891803990382395412) (lf 1744981) (lf 1744981)) (lf 3375385)) (node (node (lf 46732801155093) (lf 1080976071694614604) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 107762944606250) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 8560181045397803286550) (lf 52232909905947) (lf 52232909905947)) (lf 3424585)) (node (node (lf 8043618172539944263826) (lf 8043492068447412797464) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 179226167279687) (lf 7305658325498614562824) (lf 179226167279687) (lf 179226167279687)) (node (lf 7315742763) (lf 129755660517446) (lf 7315742763) (lf 7315742763)) (lf 3408249)) (node (node (lf 128105521160329) (lf 6862999530218191224862) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 1044912086343565324) (lf 130305886871693) (lf 130305886871693)) (node (lf 205616728432694) (lf 909834881834975274) (lf 205616728432694) (lf 205616728432694)) (lf 734173611149213724))) (node (node (node (lf 43432789811215) (lf 1116988376039227438) (lf 43432789811215) (lf 43432789811215)) (node (lf 30239992635415) (lf 88520216461326) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714497220) (lf 945863679390810132) (lf 134154714497220) (lf 134154714497220)) (lf 3473695)) (node (node (lf 100615985488019) (lf 1080981569252753494) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 1098993765584617505) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 10335731738) (lf 8389369933) (lf 8389369933)) (lf 3539279)) (node (node (lf 846764701413228684) (lf 7895918118056491204636) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99135754527527676485861384) (lf 8707908112678497615880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 138554573168812) (lf 15838658668) (lf 138554573168812) (lf 138554573168812)) (lf 734170311808974864)) (node (node (lf 59926403964941) (lf 8043681222930297585694) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322848423588720623630) (lf 82472901722126) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136905574121688) (lf 115456640434226) (lf 136905574121688) (lf 136905574121688)) (lf 963859940924637212)))) (node (node (node (node (lf 1170973287853948936) (lf 954870333990141982) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 11745419407) (lf 9297996781644673400884) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 7453376396575170412558) (lf 7583965257) (lf 7583965257)) (lf 16980549821)) (node (node (lf 927837191354310794) (lf 981884785264377910) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825541145) (lf 11140382753) (lf 3825541145) (lf 3825541145)) (node (lf 118761685926038) (lf 115458787917846) (lf 118761685926038) (lf 118761685926038)) (lf 3522861)) (node (node (lf 972865490711134344) (lf 7822122127965194256400) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 401441) (lf 8559928836122088685576) (lf 401441) (lf 401441)) (node (lf 663585) (lf 11141038118) (lf 663585) (lf 663585)) (lf 3514795)) (node (node (lf 270361) (lf 7822257242551085383708) (lf 270361) (lf 270361)) (node (lf 8560262138234951729288) (lf 7748308127873434304524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16174948529) (lf 7748515307749944885286) (lf 16174948529) (lf 16174948529)) (lf 981874338628845584))) (node (node (node (lf 900812294652559497) (lf 981877088682983464) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686383) (lf 9150566947541339553850) (lf 16174686383) (lf 16174686383)) (node (lf 185823237144659) (lf 409620) (lf 185823237144659) (lf 185823237144659)) (lf 3244303)) (node (node (lf 7674638256168252850316) (lf 927851485340483656) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064487963) (lf 14093533217) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 945838390623158294) (lf 14564384921) (lf 14564384921)) (lf 3440961)) (node (node (lf 102814874558611) (lf 6862891440528599253016) (lf 102814874558611) (lf 102814874558611)) (node (lf 5704851525) (lf 9127215112) (lf 5704851525) (lf 5704851525)) (node (lf 1621361844068098088) (lf 16375513138) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3441009)) (node (node (lf 1384489) (lf 6420241643651337650206) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 129751768203276) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664576181) (lf 8707809049979369701414) (lf 139104664576181) (lf 139104664576181)) (lf 878304192119652376))) (node (node (node (lf 112709673787531) (lf 1116987276527599660) (lf 112709673787531) (lf 112709673787531)) (node (lf 12617973941) (lf 1098966828892192776) (lf 12617973941) (lf 12617973941)) (node (lf 64327135158341) (lf 1098969576328445972) (lf 64327135158341) (lf 64327135158341)) (lf 3490073)) (node (node (lf 30238650343447) (lf 963883580894396494) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 891820489163980868) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955624935450) (lf 945838393039405078) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195211)) (node (node (lf 15944730714125) (lf 7379535382582227583000) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263121064130) (lf 8707610875103090622472) (lf 113263121064130) (lf 113263121064130)) (node (lf 68727060930605) (lf 127556905664586) (lf 68727060930605) (lf 68727060930605)) (lf 3506553)) (node (node (lf 1044936279962468488) (lf 7379517371482252951582) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886822541) (lf 945832893065084940) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440393833) (lf 945866977925742634) (lf 66528440393833) (lf 66528440393833)) (lf 783715955829489692))) (node (node (node (lf 1216014782356914191) (lf 900818892459933748) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 65425170161703) (lf 107756703195156) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254343) (lf 1098987168514752532) (lf 65426915254343) (lf 65426915254343)) (lf 3227943)) (node (node (lf 963857191877664914) (lf 1080983768276009050) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341815) (lf 134151224082548) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 8707610884998695272474) (lf 6376087631) (lf 6376087631)) (lf 3277139)) (node (node (lf 34636696870935) (lf 9297870667660967264284) (lf 34636696870935) (lf 34636696870935)) (node (lf 110514274869385) (lf 639588116256112652) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974447) (lf 891803990382428198) (lf 1974447) (lf 1974447)) (lf 734173610343907344)) (node (node (lf 130304812884109) (lf 8043735266125826129950) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448519) (lf 7748308128972945932302) (lf 14027448519) (lf 14027448519)) (node (lf 1121530463204868280) (lf 8560181070686570725444) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1080953531236483100))))) (node (node (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025420) (lf 8043618178033072422952) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13893197967) (lf 107761669537806) (lf 13893197967) (lf 13893197967)) (node (lf 1990875) (lf 1098993765719113810) (lf 1990875) (lf 1990875))) (node (node (lf 113809185431691) (lf 981883685752750132) (lf 113809185431691) (lf 113809185431691)) (node (lf 12349530262) (lf 10805493780) (lf 12349530262) (lf 12349530262)) (node (lf 65426781003799) (lf 134148338384916) (lf 65426781003799) (lf 65426781003799)) (lf 3424553)) (node (node (lf 13745439023113) (lf 5829855753602429288464) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 630578717441228808) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 84670314594330) (lf 778333) (lf 778333)) (lf 3359063)) (node (node (lf 86441664369572614550798358) (lf 9297933718055750565916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595147913) (lf 76968632680460) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722695761) (lf 1098969576328478758) (lf 62129722695761) (lf 62129722695761)) (lf 783715955024183312))) (node (node (node (lf 40133852274697) (lf 1116982328389730334) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 7896107283534492270646) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 747680004065902612) (lf 16174948559) (lf 16174948559)) (lf 1056881)) (node (node (lf 82209907429036952849072136) (lf 918836589504331834) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 1056810) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 747680004334469142) (lf 8120901719) (lf 8120901719)) (lf 3195187)) (node (node (lf 32437673631771) (lf 6862900443329807499280) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 882780298318872584) (lf 1515697) (lf 1515697)) (node (lf 14497218720) (lf 14093533226) (lf 14497218720) (lf 14497218720)) (lf 3260771)) (node (node (lf 1319057) (lf 8043681221830785957916) (lf 1319057) (lf 1319057)) (node (lf 1486246156383649867) (lf 8559982881516640485388) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16443662547) (lf 7748524314949199642662) (lf 16443662547) (lf 16443662547)) (lf 878287699444989976))) (node (node (node (lf 13624270987) (lf 810742501865848876) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 8043735291414593568844) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 15570108436) (lf 133605361377491) (lf 133605361377491)) (lf 3457297)) (node (node (lf 14161240211) (lf 1117002669690388552) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 15838576673) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564270233) (lf 1098960780235522070) (lf 14564270233) (lf 14564270233)) (lf 3178821)) (node (node (lf 102815008776339) (lf 8043483061248158040088) (lf 102815008776339) (lf 102815008776339)) (node (lf 112163609419970) (lf 127552476479496) (lf 112163609419970) (lf 112163609419970)) (node (lf 132506789159081) (lf 127556503011396) (lf 132506789159081) (lf 132506789159081)) (lf 3178869)) (node (node (lf 10920940896786848227336) (lf 7895981169550786134046) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 59928551661581) (lf 7231871351402665394188) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135043461982863572) (lf 1062940779444273190) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 963859940656201752))) (node (node (node (lf 774704907479523466) (lf 900815593925050414) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134153036562613) (lf 1098966829160628236) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400518164) (lf 134148203560980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3375389)) (node (node (lf 1252047977422454807) (lf 963886879429279828) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107381) (lf 1098986072023400516) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 107762474844186) (lf 6241869909) (lf 6241869909)) (lf 3391821)) (node (node (lf 85837127537679366701088780) (lf 6420178592157042720796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 1044909887320375304) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749316948012) (lf 129756465823826) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3391869)) (node (node (lf 1342130966160048171) (lf 7822257243650597011486) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1062963875027648652) (lf 9003074034455920082956) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 113643749955258445950812216) (lf 909834881834975282) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 900809546141335580)))) (node (node (node (node (lf 106663500726410) (lf 819744752982736926) (lf 106663500726410) (lf 106663500726410)) (node (lf 34637770743847) (lf 8043618180232095678508) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465229) (lf 127552879132686) (lf 5436465229) (lf 5436465229)) (lf 68727329366077)) (node (node (lf 96217938911371) (lf 837769597188259894) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 10335035418) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 693636813906198550) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3244331)) (node (node (lf 84628054252200188107210760) (lf 6862873421732043227152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516129) (lf 8559919828922833928200) (lf 516129) (lf 516129)) (node (lf 778273) (lf 107763280150566) (lf 778273) (lf 778273)) (lf 3539291)) (node (node (lf 720663361889681550) (lf 7822230220953321111580) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 119310502109321) (lf 945832893064839180) (lf 119310502109321) (lf 119310502109321)) (node (lf 13577380161132188794928) (lf 909818389160411174) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 837759150552727568))) (node (node (node (lf 110511187435657) (lf 819747502097350696) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 7822320309438543102010) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 82471291109396) (lf 14027432081) (lf 14027432081)) (lf 3375365)) (node (node (lf 114908697059469) (lf 981886984287633466) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 13153894433) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 7453232285785140805654) (lf 5973385241) (lf 5973385241)) (lf 3391797)) (node (node (lf 1270046982769180699) (lf 7895918111459421437968) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1614019) (lf 7305586267904576503816) (lf 1614019) (lf 1614019)) (node (lf 16241934498) (lf 966698) (lf 16241934498) (lf 16241934498)) (lf 3211625)) (node (node (lf 161631296618535) (lf 8043708243428550230044) (lf 161631296618535) (lf 161631296618535)) (node (lf 981897982156300482) (lf 9395585036) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68727597867061) (lf 891803993603883046) (lf 68727597867061) (lf 68727597867061)) (lf 774708756306296856))) (node (node (node (lf 3020038157) (lf 918828892922937388) (lf 3020038157) (lf 3020038157)) (node (lf 168228903354419) (lf 134151224172660) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929188018558074372242) (lf 91262283989012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3277079)) (node (node (lf 46731190542357) (lf 954875282128011340) (lf 46731190542357) (lf 46731190542357)) (node (lf 12617998490) (lf 1319030) (lf 12617998490) (lf 12617998490)) (node (lf 51133398278219) (lf 9002893895968383074326) (lf 51133398278219) (lf 51133398278219)) (lf 3260743)) (node (node (lf 120409073901723) (lf 6862900447727854010392) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 747672307753074696) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033337000) (lf 111063962566726) (lf 131957033337000) (lf 131957033337000)) (lf 3309943)) (node (node (lf 128105521160359) (lf 7527055295275178770462) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 8707610877302113878028) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135043461982617780) (lf 115454224252970) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 1116982327987077144))) (node (node (node (lf 918828892453732493) (lf 954870335063883822) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424767508519) (lf 891790796242821134) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070630109380) (lf 115454224252948) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3490077)) (node (node (lf 100615985504407) (lf 1135023665269669972) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 1098987171535028294) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 127553684439066) (lf 6241820749) (lf 6241820749)) (lf 3440975)) (node (node (lf 103914386186381) (lf 7526983236581629083676) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729796874309) (lf 8560181037701221892104) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057627309) (lf 134155988795496) (lf 132507057627309) (lf 132507057627309)) (lf 3506557)) (node (node (lf 26941055131661) (lf 9150422816960100646942) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523106831) (lf 945833992576466958) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641238713) (lf 1044943972181000242) (lf 136905641238713) (lf 136905641238713)) (lf 927848736091652124)))) (node (node (node (node (lf 172045) (lf 918823944785068062) (lf 172045) (lf 172045)) (node (lf 97318524477583) (lf 7896026217641687826484) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 891790796242894862) (lf 5436448841) (lf 5436448841)) (lf 14020102025498287898684)) (node (node (lf 927828394321764490) (lf 954863187500105782) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639465) (lf 891797393312587802) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 107762206408726) (lf 119311441649815) (lf 119311441649815)) (lf 3391789)) (node (node (lf 119309428007063) (lf 6862891436130552741904) (lf 119309428007063) (lf 119309428007063)) (node (lf 466993) (lf 6124958618387998687240) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 127554489745446) (lf 1056857) (lf 1056857)) (lf 3440993)) (node (node (lf 1318945) (lf 7379535384781250838556) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769540) (lf 76973732954124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177937) (lf 91267384360998) (lf 16175177937) (lf 16175177937)) (lf 927831143100301328))) (node (node (node (lf 109961364504713) (lf 927833893154439208) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702701) (lf 8043708259921224646714) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 84670314397716) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3514795)) (node (node (lf 114908697043081) (lf 1135009371618508858) (lf 114908697043081) (lf 114908697043081)) (node (lf 9150418326558640242840) (lf 13288874054) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384981) (lf 82466727870486) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 87421711769739) (lf 5829873772398985314328) (lf 87421711769739) (lf 87421711769739)) (node (lf 1613893) (lf 8559982879317617229832) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 14093533234) (lf 62129453998121) (lf 62129453998121)) (lf 3285391)) (node (node (lf 95668787273890) (lf 9150566931048665137180) (lf 95668787273890) (lf 95668787273890)) (node (lf 981897982089117834) (lf 111060070252556) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1675407239156768820) (lf 9002920926362240368678) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 810737553325326360))) (node (node (node (lf 42334217805837) (lf 963864889196724268) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 891801246032773128) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369477) (lf 909818389160312852) (lf 48933972369477) (lf 48933972369477)) (lf 3408153)) (node (node (lf 46732801187861) (lf 1117004868713644108) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 115459526115370) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 9002902903167637831702) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 8043618172539944263818) (lf 8855148807692109463576) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 179226167328839) (lf 7453232278088559411208) (lf 179226167328839) (lf 179226167328839)) (node (lf 7181262891) (lf 134153707094086) (lf 7181262891) (lf 7181262891)) (lf 3424633)) (node (node (lf 828759099802173576) (lf 7822230222052832739358) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130306155323589) (lf 1062926485121482764) (lf 130306155323589) (lf 130306155323589)) (node (lf 1684412239320891446) (lf 945863679390810154) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 878288799225069596))) (node (node (node (lf 43433863553039) (lf 1135002774548742190) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258023) (lf 88521021014036) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154915848388) (lf 1044942872669356052) (lf 134154915848388) (lf 134154915848388)) (lf 3490079)) (node (node (lf 118208171532435) (lf 1117010366271782998) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 1098993768604794962) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 747682203894595610) (lf 6241755165) (lf 6241755165)) (lf 3162451)) (node (node (lf 103364831715468) (lf 8043492070646436053020) (lf 103364831715468) (lf 103364831715468)) (node (lf 114912455614661) (lf 639588114242846732) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957301805228) (lf 16375529588) (lf 131957301805228) (lf 131957301805228)) (lf 878285499884830736)) (node (node (lf 90673421238059478307651596) (lf 8043699237328807100446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322848423588720590862) (lf 675618012249899022) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905574121656) (lf 1062977062656868402) (lf 136905574121656) (lf 136905574121656)) (lf 963877533110681628)))) (node (node (node (node (lf 1122313) (lf 963859941058854942) (lf 1122313) (lf 1122313)) (node (lf 96768768655502) (lf 7896161325630509187124) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436416017) (lf 8707754993589701623822) (lf 5436416017) (lf 5436416017)) (lf 16980484285)) (node (node (lf 1187857) (lf 1080963977066709046) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 11141390374) (lf 8120639529) (lf 8120639529)) (node (lf 118761685827734) (lf 127553416003606) (lf 118761685827734) (lf 118761685827734)) (lf 3359023)) (node (node (lf 972878685320454294) (lf 7895909104260166680592) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 96718788214909369626001440) (lf 9126969352) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 409642) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539297)) (node (node (lf 270353) (lf 8043618171436002656284) (lf 270353) (lf 270353)) (node (lf 8560262142083443769480) (lf 675616917838544908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057856721) (lf 8707745999584586399782) (lf 132507057856721) (lf 132507057856721)) (lf 1080953530431176720))) (node (node (node (lf 9597722763) (lf 1080956280485314600) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9298140900131284402234) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 13153894420) (lf 185823505580115) (lf 185823505580115)) (lf 3260687)) (node (node (lf 7674638256168252850312) (lf 954873083104755784) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064422427) (lf 14093918290) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368585) (lf 82471291273238) (lf 14564368585) (lf 14564368585)) (lf 3473729)) (node (node (lf 120407060603027) (lf 7379400274593406222360) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704884293) (lf 107761266884616) (lf 5704884293) (lf 5704884293)) (node (lf 1621357445551554600) (lf 966706) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457393)) (node (node (lf 31338833174537) (lf 6862963501421172195358) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 134149814779916) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028053) (lf 9002956955159259398182) (lf 139104933028053) (lf 139104933028053)) (lf 900809545872900120))) (node (node (node (lf 95118293082253) (lf 1135001675037114412) (lf 95118293082253) (lf 95118293082253)) (node (lf 134153036562613) (lf 76974471151628) (lf 134153036562613) (lf 134153036562613)) (node (lf 46734814781461) (lf 91267384262676) (lf 46734814781461) (lf 46734814781461)) (lf 3522841)) (node (node (lf 47830836387863) (lf 1080977171206242382) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 945863679390810145) (lf 8389107765) (lf 8389107765)) (node (lf 14698569931) (lf 1098960780370280470) (lf 14698569931) (lf 14698569931)) (lf 3244363)) (node (node (lf 33537051025429) (lf 8043618169236979400728) (lf 33537051025429) (lf 33537051025429)) (node (lf 117661167575234) (lf 9002758780282980319240) (lf 117661167575234) (lf 117661167575234)) (node (lf 62129722466349) (lf 129755928952906) (lf 62129722466349) (lf 62129722466349)) (lf 3539321)) (node (node (lf 8560118009301034123400) (lf 8043600158137004769310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1062963875027697860) (lf 1062926485121548300) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528440393817) (lf 1098993765584617514) (lf 66528440393817) (lf 66528440393817)) (lf 810737553593761820))) (node (node (node (lf 1216014783430656015) (lf 918833290969448500) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65424633159703) (lf 107762944606228) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 111058593857556) (lf 65426915254295) (lf 65426915254295)) (lf 3260711)) (node (node (lf 963870386017198226) (lf 1117024659922944112) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341807) (lf 630578715964833800) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 747682208457998362) (lf 6376087583) (lf 6376087583)) (lf 3293523)) (node (node (lf 52228882915351) (lf 6862945485923151052828) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107132035271) (lf 8707502790911056789516) (lf 128107132035271) (lf 128107132035271)) (node (lf 16174932143) (lf 909818389160345638) (lf 16174932143) (lf 16174932143)) (lf 878288798419763216)) (node (node (lf 103365905588364) (lf 8855419026968287068190) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858267791) (lf 84671925010446) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072819) (lf 1098986069137719364) (lf 2072819) (lf 2072819)) (lf 1116982328255512604))))) (node (node (node (node (node (lf 1597579) (lf 878296495940796446) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 6862999537914772619308) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 108861181181966) (lf 13893165199) (lf 13893165199)) (node (lf 1794235) (lf 1062977063327989864) (lf 1794235) (lf 1794235))) (node (node (lf 96217938927759) (lf 1080962877555081268) (lf 96217938927759) (lf 96217938927759)) (node (lf 101167352037526) (lf 747680010172940310) (lf 101167352037526) (lf 101167352037526)) (node (lf 65427317907527) (lf 84672461881366) (lf 65427317907527) (lf 65427317907527)) (lf 3506473)) (node (node (lf 84626873552489231146975240) (lf 6198790635077291409424) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516157) (lf 630578717978099720) (lf 516157) (lf 516157)) (node (lf 778329) (lf 7453376403172240179226) (lf 778329) (lf 778329)) (lf 3424599)) (node (node (lf 86441664369572614550798350) (lf 6862972507520915324956) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035269) (lf 76969169551372) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722695729) (lf 91267384295462) (lf 62129722695729) (lf 62129722695729)) (lf 878297594512916496))) (node (node (node (lf 40134926016521) (lf 774711505823563816) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 7896161326730020814902) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 882787994900283412) (lf 14027448465) (lf 14027448465)) (lf 3219847)) (node (node (lf 82209907429036952849055752) (lf 927843788759089210) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 409633) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 747680004871340054) (lf 5973401625) (lf 5973401625)) (lf 3277107)) (node (node (lf 50029859676187) (lf 7379409277394614468624) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 891787497707831304) (lf 1515681) (lf 1515681)) (node (lf 2900074) (lf 15570108458) (lf 2900074) (lf 2900074)) (lf 3309923)) (node (node (lf 1368227) (lf 7822338307344378200092) (lf 1368227) (lf 1368227)) (node (lf 1486246157188956235) (lf 9002704739286475030540) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1990867) (lf 8560181054193896308774) (lf 1990867) (lf 1990867)) (lf 734173610880778264))) (node (node (node (lf 13624369291) (lf 819749701120606252) (lf 13624369291) (lf 13624369291)) (node (lf 16174686353) (lf 9298113888429124780108) (lf 16174686353) (lf 16174686353)) (node (lf 133605361344659) (lf 15838576660) (lf 133605361344659) (lf 133605361344659)) (lf 3490065)) (node (node (lf 115459056910483) (lf 1135017068199903304) (lf 115459056910483) (lf 115459056910483)) (node (lf 11584834534455804051482) (lf 16375513121) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711884953) (lf 7305793441184017317910) (lf 16711884953) (lf 16711884953)) (lf 3162439)) (node (node (lf 120407194820755) (lf 6346391613663047041048) (lf 120407194820755) (lf 120407194820755)) (node (lf 116561655931074) (lf 129751499767816) (lf 116561655931074) (lf 116561655931074)) (node (lf 136904835670185) (lf 129755526299716) (lf 136904835670185) (lf 136904835670185)) (lf 3211639)) (node (node (lf 97318121824393) (lf 8043555122140730982430) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114947084) (lf 7453232280287582666764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135043461982863540) (lf 1098969576463302694) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 963877532842246168))) (node (node (node (lf 918820095555379338) (lf 918829992434565166) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1499191) (lf 9529729038) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 7919190036) (lf 119311307530437) (lf 119311307530437)) (lf 3391773)) (node (node (lf 1252047979033067543) (lf 981901277938794580) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107373) (lf 909835981346619425) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 108861986488346) (lf 6241869901) (lf 6241869901)) (lf 3457357)) (node (node (lf 85837127663781805736280084) (lf 6641539521041959993372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 74774709944328) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845393964) (lf 134154512400466) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3416479)) (node (node (lf 1342130966965354539) (lf 7896044219945569435678) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1695823) (lf 1062926485793112076) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445145505848) (lf 945863679390810162) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900827138327379996)))) (node (node (node (node (lf 106505) (lf 837759151492251678) (lf 106505) (lf 106505)) (node (lf 25841409253391) (lf 7527172396562072010796) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465225) (lf 129751902421006) (lf 5436465225) (lf 5436465225)) (lf 14020102025498824900700)) (node (node (lf 113810124955787) (lf 900819991971561526) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655849) (lf 10805788698) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 91269531746326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260715)) (node (node (lf 84628054252200188107194376) (lf 9297843639466133225488) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499769) (lf 8707493781512778776584) (lf 499769) (lf 499769)) (node (lf 761945) (lf 108862791794726) (lf 761945) (lf 761945)) (lf 3318163)) (node (node (lf 87971601793174) (lf 8043591149838238384156) (lf 87971601793174) (lf 87971601793174)) (node (lf 128106595131529) (lf 1044912086343385100) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161131920359472) (lf 945847186716246054) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 878304191582781456))) (node (node (node (lf 110512261177481) (lf 837761900606865448) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 8043681238323460374586) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 10334978068) (lf 16174948553) (lf 16174948553)) (lf 3416479)) (node (node (lf 114908697059465) (lf 981891933633462330) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 13154656324) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 7748380190965030502422) (lf 8120901705) (lf 8120901705)) (lf 3359035)) (node (node (lf 1270064576834273307) (lf 8043492064049366286352) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1630403) (lf 675614718815289352) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 13153894450) (lf 1908841) (lf 1908841)) (lf 3309929)) (node (node (lf 161631833489447) (lf 8043735265026314502172) (lf 161631833489447) (lf 161631833489447)) (node (lf 8043708269824413548682) (lf 9395650572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528305913909) (lf 7748542329347709157414) (lf 66528305913909) (lf 66528305913909)) (lf 878296495538143256))) (node (node (node (lf 24740957921293) (lf 927836092177694764) (lf 24740957921293) (lf 24740957921293)) (node (lf 168229171789875) (lf 630578723279699976) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206032956583854226) (lf 91262820859924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3293463)) (node (node (lf 3556974613) (lf 963882481382768716) (lf 3556974613) (lf 3556974613)) (node (lf 1548349) (lf 91262820859937) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 882787998256103446) (lf 51133398212635) (lf 51133398212635)) (lf 3293511)) (node (node (lf 6862900449933387776138) (lf 7526983234382605828120) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1468220762757857351) (lf 747672308289945608) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136355079848104) (lf 115462009143366) (lf 136355079848104) (lf 136355079848104)) (lf 3342711)) (node (node (lf 128104447402121) (lf 8043564129339985739806) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 76969169731596) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528440148023) (lf 127550328553514) (lf 66528440148023) (lf 66528440148023)) (lf 1134996726496591896))) (node (node (node (lf 1171471) (lf 963865988708352046) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 1062938032275816462) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551708356) (lf 134148203626516) (lf 118761551708356) (lf 118761551708356)) (lf 3359007)) (node (node (lf 118208171548823) (lf 1135023667417153620) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 108859570569249) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 129752707727386) (lf 8389369941) (lf 8389369941)) (lf 3457359)) (node (node (lf 87971467575436) (lf 7600770212876601507868) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259970569) (lf 9002920909869565952008) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 15570223208) (lf 139104127393965) (lf 139104127393965)) (lf 3539325)) (node (node (lf 59926672416811) (lf 9297996769550045495326) (lf 59926672416811) (lf 59926672416811)) (node (lf 43435743043599) (lf 1098956382188765198) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641107641) (lf 1062958370958917682) (lf 136905641107641) (lf 136905641107641)) (lf 954852741669879836)))) (node (node (node (node (lf 565261) (lf 927831144039825438) (lf 565261) (lf 565261)) (node (lf 11879702695) (lf 7379535397975390371892) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 8560172033800502018062) (lf 7583965261) (lf 7583965261)) (lf 114852675792886373586534460)) (node (node (lf 927837190414786698) (lf 963870386754863158) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639449) (lf 945844442769276954) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 108861718052886) (lf 118211661586583) (lf 118211661586583)) (lf 3457325)) (node (node (lf 119309428007049) (lf 7379400270195359711248) (lf 119309428007049) (lf 119309428007049)) (node (lf 466977) (lf 7231763262812585050120) (lf 466977) (lf 466977)) (node (lf 729121) (lf 129753513033766) (lf 729121) (lf 729121)) (lf 3473761)) (node (node (lf 270367) (lf 7527109337371195686940) (lf 270367) (lf 270367)) (node (lf 7969930299079227113608) (lf 82472767504396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177905) (lf 7305793449980110340134) (lf 16175177905) (lf 16175177905)) (lf 954852740864573456))) (node (node (node (lf 109962438246537) (lf 954855490918711336) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702697) (lf 8043735281518988918842) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 11140382740) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 114910844559497) (lf 918844286085726280) (lf 114910844559497) (lf 114910844559497)) (node (lf 1531963) (lf 13288611910) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 882787994900447254) (lf 14564384969) (lf 14564384969)) (lf 3375425)) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 91268592222216) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 15570108466) (lf 66527500509225) (lf 66527500509225)) (lf 3375473)) (node (node (lf 100066833784994) (lf 9298140883638609985564) (lf 100066833784994) (lf 100066833784994)) (node (lf 1679437) (lf 115458116829196) (lf 1679437) (lf 1679437)) (node (lf 1675405039931916340) (lf 909818392113397798) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 819744752580083736))) (node (node (node (lf 86321394720907) (lf 981879287706239020) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363716799950966136882) (lf 945844441561317384) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48933972369429) (lf 945847186716147732) (lf 48933972369429) (lf 48933972369429)) (lf 3424537)) (node (node (lf 5704687637) (lf 1135019267223158860) (lf 5704687637) (lf 5704687637)) (node (lf 8389107771) (lf 108856349179937) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 891795197510860822) (lf 50033349713947) (lf 50033349713947)) (lf 3490121)) (node (node (lf 8043618171440365453450) (lf 7822176175558769311768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 7748380183268449107976) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 13288521798) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 1044936280432255142) (lf 8043591150937750011934) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912724033677) (lf 1098955282677317644) (lf 114912724033677) (lf 114912724033677)) (node (lf 205616661053494) (lf 1098986069003108394) (lf 205616661053494) (lf 205616661053494)) (lf 756694358065217564))) (node (node (node (lf 43433863667727) (lf 819754099167117364) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 270356) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 1062957271447273492) (lf 1761367) (lf 1761367)) (lf 3522847)) (node (node (lf 118209782210711) (lf 1135024764781297750) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 127551268519969) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 7231871359099246788634) (lf 8389369885) (lf 8389369885)) (lf 3195219)) (node (node (lf 1302559) (lf 8855148809891132719132) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 78074720927756) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554371571884) (lf 91262820892710) (lf 138554371571884) (lf 138554371571884)) (lf 734172510832263184)) (node (node (lf 11068532865974057410572) (lf 8043708244528061857822) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448523) (lf 675618012786769934) (lf 14027448523) (lf 14027448523)) (node (lf 136905573990584) (lf 127551268519986) (lf 136905573990584) (lf 136905573990584)) (lf 981874339434151964)))) (node (node (node (node (lf 1677860873) (lf 981874339568369694) (lf 1677860873) (lf 1677860873)) (node (lf 1450033) (lf 9150539922645040398388) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 891790799464349710) (lf 7583965201) (lf 7583965201)) (lf 139104597409980)) (node (node (lf 9346855575561) (lf 1116992774085738550) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 11141128230) (lf 8120639513) (lf 8120639513)) (node (lf 118211594469526) (lf 129752439291926) (lf 118211594469526) (lf 118211594469526)) (lf 3457327)) (node (node (lf 7969822190145161576584) (lf 8043483056850111528976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 747672307484491784) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 13153894442) (lf 1777873) (lf 1777873)) (lf 3162467)) (node (node (lf 1319071) (lf 8855274910680699322396) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443753096) (lf 84671790792716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057660081) (lf 9002893904764476096550) (lf 132507057660081) (lf 132507057660081)) (lf 1116982327450206224))) (node (node (node (lf 10403029131) (lf 1116985077504344104) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 8855355999663247949896) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596499) (lf 13288128532) (lf 185823505596499) (lf 185823505596499)) (lf 3375377)) (node (node (lf 7674638256168252833928) (lf 963880282359513160) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576115755) (lf 15570108449) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 882787994900512790) (lf 16711885013) (lf 16711885013)) (lf 3506497)) (node (node (lf 102814874558603) (lf 7526974227183351070744) (lf 102814874558603) (lf 102814874558603)) (node (lf 1459212463857270853) (lf 108860778528776) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361843598065704) (lf 108864805060676) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3482023)) (node (node (lf 57727112241161) (lf 7379472335485979164702) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 9396207628) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104933028021) (lf 945847189132427302) (lf 139104933028021) (lf 139104933028021)) (lf 918823944382414872))) (node (node (node (lf 112710479126669) (lf 810743601377476654) (lf 112710479126669) (lf 112710479126669)) (node (lf 134153036562613) (lf 9395511308) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158293) (lf 107756703268884) (lf 64327135158293) (lf 64327135158293)) (lf 3244315)) (node (node (lf 47832447000599) (lf 1117005968225271886) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 945863684692525124) (lf 4094009373) (lf 4094009373)) (node (lf 14698569883) (lf 91269800181786) (lf 14698569883) (lf 14698569883)) (lf 3260747)) (node (node (lf 51129237069845) (lf 9298122867041077215256) (lf 51129237069845) (lf 51129237069845)) (node (lf 117661570228418) (lf 747672312853348360) (lf 117661570228418) (lf 117661570228418)) (node (lf 68726792233005) (lf 134153975529546) (lf 68726792233005) (lf 68726792233005)) (lf 3187075)) (node (node (lf 1044936280432255112) (lf 7379535385880762466334) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 936861435992506508) (lf 76973733199884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528440393785) (lf 127551268519978) (lf 66528440393785) (lf 66528440393785)) (lf 819744752848519196))) (node (node (node (lf 1216014783430770703) (lf 927840490224205876) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 101717107859607) (lf 115454224113684) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907539) (lf 1062964968028782612) (lf 65427317907539) (lf 65427317907539)) (lf 3309863)) (node (node (lf 963870386419859607) (lf 1135039058432458864) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341791) (lf 5534653800828964536328) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 891797393312661530) (lf 6376054863) (lf 6376054863)) (lf 3342675)) (node (node (lf 34636696870927) (lf 8043537106642709839900) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455614601) (lf 639588120819515404) (lf 114912455614601) (lf 114912455614601)) (node (lf 1695919) (lf 945847186716180518) (lf 1695919) (lf 1695919)) (lf 756694357259911184)) (node (node (lf 129754989985965) (lf 9150566932148176764958) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027448463) (lf 91268994875406) (lf 14027448463) (lf 14027448463)) (node (lf 2072795) (lf 1044943973120802886) (lf 2072795) (lf 2072795)) (lf 1134996726765027356))))) (node (node (node (node (node (lf 1335443) (lf 783715955963707422) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 7822230229749414133804) (lf 26941189349415) (lf 26941189349415)) (node (lf 936862535504150670) (lf 111060204470286) (lf 936862535504150670) (lf 936862535504150670)) (lf 138554707230906)) (node (node (lf 113810124972175) (lf 1116991674574110772) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282282134) (lf 882787994900373526) (lf 12282282134) (lf 12282282134)) (node (lf 65427317907479) (lf 6125012669280108625942) (lf 65427317907479) (lf 65427317907479)) (lf 3522857)) (node (node (lf 84628054144109948558278664) (lf 6346364587667236257808) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516153) (lf 7231754255613330292744) (lf 516153) (lf 516153)) (node (lf 778321) (lf 11140415526) (lf 778321) (lf 778321)) (lf 3391835)) (node (node (lf 86441664369572614550765582) (lf 8043564128240474112028) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455598217) (lf 882782497342128140) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577380161132188991568) (lf 882796790993535014) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 810737552788455440))) (node (node (node (lf 40134926082057) (lf 783718705078321192) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 9150548930943806783542) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 945838390622994452) (lf 14027432137) (lf 14027432137)) (lf 3252619)) (node (node (lf 79724190736521) (lf 954865386523361338) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 1318962) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 7231871356900223533078) (lf 5973385289) (lf 5973385289)) (lf 3309875)) (node (node (lf 50031738724379) (lf 7526983229984559317008) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 82472499068936) (lf 1450145) (lf 1450145)) (node (lf 1990851) (lf 15838576682) (lf 1990851) (lf 1990851)) (lf 3342691)) (node (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 1486246157188972619) (lf 693631316348059660) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2007157) (lf 8707755006783841157158) (lf 2007157) (lf 2007157)) (lf 878288798956634136))) (node (node (node (lf 1155085) (lf 837764099630121004) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 88520082333708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929206034056162730178) (lf 16375513108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3522833)) (node (node (lf 1946361877) (lf 1135017070347386952) (lf 1946361877) (lf 1946361877)) (node (lf 11584834534455803985946) (lf 16375881844) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9150562459341049888920) (lf 7748515298953851863062) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3211591)) (node (node (lf 102815008776331) (lf 6420178589958019465240) (lf 102815008776331) (lf 102815008776331)) (node (lf 116561924366530) (lf 134149546344456) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880520) (lf 134153572876356) (lf 136355549880520) (lf 136355549880520)) (lf 3252619)) (node (node (lf 128104984289447) (lf 6862972508620426952734) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114897932) (lf 7748380185467472363532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117027414004367540) (lf 107756703334442) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 981874339165716504))) (node (node (node (lf 918828891648401546) (lf 927837191689322542) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772796951) (lf 10805690382) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319301) (lf 107756703334420) (lf 134704470319301) (lf 134704470319301)) (lf 3440925)) (node (node (lf 1252047979033116695) (lf 1080980469741125716) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107357) (lf 945864784204152902) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 111061009776666) (lf 8389369947) (lf 8389369947)) (lf 3490125)) (node (node (lf 85837127663781805736280076) (lf 6862900449926877265948) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874311) (lf 7748515291257270468616) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091597) (lf 14093828178) (lf 139104396091597) (lf 139104396091597)) (lf 3441021)) (node (node (lf 1342130966965370923) (lf 8043618172535514284062) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523139655) (lf 9529622542) (lf 44535523139655) (lf 44535523139655)) (node (lf 113643749955257345633878072) (lf 1044942872669356082) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 918823944650850332)))) (node (node (node (node (lf 172041) (lf 878304192522305566) (lf 172041) (lf 172041)) (node (lf 11142112670088899674126) (lf 9298113870836938735660) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 7583965263) (lf 134149948997646) (lf 7583965263) (lf 7583965263)) (lf 14020102025498824900668)) (node (node (lf 113811198828687) (lf 918834390481076278) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655833) (lf 10335821850) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 10066673686) (lf 119311441748167) (lf 119311441748167)) (lf 3309867)) (node (node (lf 101715094462601) (lf 5829873768000938803216) (lf 101715094462601) (lf 101715094462601)) (node (lf 499761) (lf 630578722541502472) (lf 499761) (lf 499761)) (node (lf 761937) (lf 111061815083046) (lf 761937) (lf 761937)) (lf 3375457)) (node (node (lf 87971601793166) (lf 6863008536317934354460) (lf 87971601793166) (lf 87971601793166)) (node (lf 128107132035209) (lf 1062926485121302540) (lf 128107132035209) (lf 128107132035209)) (node (lf 111225898279994892218925104) (lf 1044926379994791974) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 900809545336029200))) (node (node (node (lf 110512261243017) (lf 900812295390167080) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 9150485882748046737466) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 747682203089190932) (lf 14027399313) (lf 14027399313)) (lf 3449251)) (node (node (lf 114910844559503) (lf 1080966176089964602) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 13154394180) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 8707610882799672016918) (lf 5973286937) (lf 5973286937)) (lf 3391803)) (node (node (lf 1270064576834289691) (lf 7379535378184181071888) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1663171) (lf 84671522357256) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 13288128562) (lf 66528037642313) (lf 66528037642313)) (lf 3342697)) (node (node (lf 161631833538599) (lf 9298113862040845713436) (lf 161631833538599) (lf 161631833538599)) (node (lf 927853687049044106) (lf 107761535320076) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 68727329169461) (lf 8560199068592405823526) (lf 68727329169461) (lf 68727329169461)) (lf 783715955561054232))) (node (node (node (lf 42333143965709) (lf 954857689941966892) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171806259) (lf 10805641224) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206034056095482002) (lf 882796790993436692) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3326231)) (node (node (lf 5704458261) (lf 981896879892283468) (lf 5704458261) (lf 5704458261)) (node (lf 4094124085) (lf 891803990382395425) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 7748524306153106620438) (lf 52232909905995) (lf 52232909905995)) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 7600770210677578252312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 179225630408775) (lf 7231871349203642138632) (lf 179225630408775) (lf 179225630408775)) (node (lf 7315742795) (lf 127556637229126) (lf 7315742795) (lf 7315742795)) (lf 3375481)) (node (node (lf 128104984289417) (lf 9297942726354516951070) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713566560397) (lf 945832893065019404) (lf 112713566560397) (lf 112713566560397)) (node (lf 205616728432726) (lf 7919255594) (lf 205616728432726) (lf 205616728432726)) (lf 1135014318682636312))) (node (node (node (lf 25840603766799) (lf 1080959579020197934) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161715) (lf 1098966829294845966) (lf 65425170161715) (lf 65425170161715)) (node (lf 134154915848402) (lf 891820483057057812) (lf 134154915848402) (lf 134154915848402)) (lf 3440927)) (node (node (lf 118209782161559) (lf 981902377450422358) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 1044946175029739594) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 134150754304026) (lf 6241820701) (lf 6241820701)) (lf 3490127)) (node (node (lf 103364831715482) (lf 7822131141761518780444) (lf 103364831715482) (lf 103364831715482)) (node (lf 99135754527527676485877768) (lf 909801899438981128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 138554573168844) (lf 134156257230956) (lf 138554573168844) (lf 138554573168844)) (lf 3383707)) (node (node (lf 59927477723179) (lf 7896107270340352737310) (lf 59927477723179) (lf 59927477723179)) (node (lf 52232104534031) (lf 5682272792713718054926) (lf 52232104534031) (lf 52232104534031)) (node (lf 136904835801273) (lf 108859570569266) (lf 136904835801273) (lf 136904835801273)) (lf 954870333855924252)))) (node (node (node (node (lf 565269) (lf 954852741804097566) (lf 565269) (lf 565269)) (node (lf 11879702671) (lf 8043618184630142189620) (lf 11879702671) (lf 11879702671)) (node (lf 5436448785) (lf 9002893891570336563214) (lf 5436448785) (lf 5436448785)) (lf 16980549869)) (node (node (lf 927837191354318991) (lf 963877534855512118) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639541) (lf 1098966830100152346) (lf 8120639541) (lf 8120639541)) (node (lf 118761685926086) (lf 111060741341206) (lf 118761685926086) (lf 118761685926086)) (lf 3506477)) (node (node (lf 828750302635278472) (lf 7600761199080276983824) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1056825) (lf 7305550239107557474312) (lf 1056825) (lf 1056825)) (node (lf 1056849) (lf 134151559610406) (lf 1056849) (lf 1056849)) (lf 3490145)) (node (node (lf 270365) (lf 7600896313666168111132) (lf 270365) (lf 270365)) (node (lf 8560226109437932765320) (lf 7305586270103599759372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145169) (lf 7453367402570055188518) (lf 16175145169) (lf 16175145169)) (lf 963859940119330832))) (node (node (node (lf 109962438312073) (lf 963862690173468712) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702673) (lf 8855419042361449857082) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 344084) (lf 50033618231379) (lf 50033618231379)) (lf 3211535)) (node (node (lf 7674566190327676371080) (lf 918844288233209928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33539064487979) (lf 13556596769) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885015) (lf 891795194289405974) (lf 16711885015) (lf 16711885015)) (lf 3408193)) (node (node (lf 120407194837147) (lf 6420169582758764707864) (lf 120407194837147) (lf 120407194837147)) (node (lf 5167980613) (lf 9127149576) (lf 5167980613) (lf 5167980613)) (node (lf 1621361844068098120) (lf 15838576690) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408241)) (node (node (lf 100067236438178) (lf 8043537107742221467678) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928820162635) (lf 127552744914956) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104664576213) (lf 8560235097389424853030) (lf 139104664576213) (lf 139104664576213)) (lf 837759151089598488))) (node (node (node (lf 95117487743115) (lf 1080958479508570156) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950966136852) (lf 1044923633363648520) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51132995625029) (lf 1062940778772611092) (lf 51132995625029) (lf 51132995625029)) (lf 3473689)) (node (node (lf 1237015) (lf 954876381639639118) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 891820483057057825) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955625000986) (lf 9002956946363166375958) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3539273)) (node (node (lf 8043618172539877081226) (lf 7822230218754297856024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 963883583378350274) (lf 8560036922513145774088) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68727060930637) (lf 115462277578826) (lf 68727060930637) (lf 68727060930637)) (lf 3473785)) (node (node (lf 1044931881915957384) (lf 6863008537417445982238) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323533) (lf 76973733134348) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 945864778902454314) (lf 2039929) (lf 2039929)) (lf 774708756574732316))) (node (node (node (lf 1215997190170869775) (lf 837768497676632116) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 34638307581975) (lf 1318932) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254355) (lf 1098986069003108372) (lf 65426915254355) (lf 65426915254355)) (lf 3211559)) (node (node (lf 819742003801809042) (lf 1135024766928781398) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9298010295745849426076) (lf 129753177571436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087639) (lf 7748380193164053757978) (lf 6376087639) (lf 6376087639)) (lf 3227987)) (node (node (lf 17044242358287) (lf 9150296715071022415900) (lf 17044242358287) (lf 17044242358287)) (node (lf 128106595147973) (lf 6124958620587021942796) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974479) (lf 882796790993469478) (lf 1974479) (lf 1974479)) (lf 878287698908119056)) (node (node (lf 130304007577741) (lf 7896161313535881281566) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 7305586271203111387150) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904768684216) (lf 134148338384946) (lf 136904768684216) (lf 136904768684216)) (lf 981891931620196380)))) (node (node (node (node (lf 2751602697) (lf 981891931754414110) (lf 2751602697) (lf 2751602697)) (node (lf 3288719405) (lf 9298113875234985246772) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 1044913186795225102) (lf 14027448525) (lf 14027448525)) (lf 1056893)) (node (node (lf 82209907356971112272592904) (lf 1135007172595253302) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639157) (lf 344097) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 134150485868566) (lf 1777753) (lf 1777753)) (lf 3522863)) (node (node (lf 972878685320454280) (lf 6346391609265000529936) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 74769609424904) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 13288128554) (lf 1777825) (lf 1777825)) (lf 3195235)) (node (node (lf 1319069) (lf 9150422815860589019164) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 6125012663782550487052) (lf 1663051) (lf 1663051)) (node (lf 1085497268139327664) (lf 882796794349125670) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1134996725959720976))) (node (node (node (lf 13624254603) (lf 1134999476013858856) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 9298077857433082495048) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 13556596756) (lf 120410953392339) (lf 120410953392339)) (lf 3408145)) (node (node (lf 10403111059) (lf 981894680869027912) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 15570575464) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 891795194289471510) (lf 14564368537) (lf 14564368537)) (lf 3522881)) (node (node (lf 120407060603019) (lf 7600761203478323494936) (lf 120407060603019) (lf 120407060603019)) (node (lf 117111747322053) (lf 111059801817096) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803273) (lf 111063828348996) (lf 136905372803273) (lf 136905372803273)) (lf 3506545)) (node (node (lf 10920724719606218145800) (lf 7527046288075924013086) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132458688525) (lf 747674506776330252) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905641074869) (lf 8707908129171172032550) (lf 136905641074869) (lf 136905641074869)) (lf 927831143637172248))) (node (node (node (lf 112711552868493) (lf 819750800632234030) (lf 112711552868493) (lf 112711552868493)) (node (lf 16376070325) (lf 10805673996) (lf 16376070325) (lf 16376070325)) (node (lf 64327135043605) (lf 115454224187412) (lf 64327135043605) (lf 64327135043605)) (lf 3277083)) (node (node (lf 47832447049751) (lf 1135020366734786638) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 1044942876494856260) (lf 8389107757) (lf 8389107757)) (node (lf 14698504347) (lf 10335109146) (lf 14698504347) (lf 14698504347)) (lf 3293515)) (node (node (lf 33537051025421) (lf 6198817663272125448220) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 1044909887320309768) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408012) (lf 13556957258) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3219847)) (node (node (lf 32438747504683) (lf 7527109338470707314718) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027697804) (lf 8707745985290935238668) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528440295513) (lf 134148338384938) (lf 66528440295513) (lf 66528440295513)) (lf 837759151358033948))) (node (node (node (lf 87420906365067) (lf 954862087988478004) (lf 87420906365067) (lf 87420906365067)) (node (lf 101167352037526) (lf 115459526115348) (lf 101167352037526) (lf 101167352037526)) (node (lf 65426781003847) (lf 115456640434196) (lf 65426781003847) (lf 65426781003847)) (lf 3326247)) (node (node (lf 963870386419851410) (lf 1135043456478969976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309039) (lf 76974940848136) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 891797393312727066) (lf 6376054815) (lf 6376054815)) (lf 3391829)) (node (node (lf 52228882915343) (lf 6862963500321660567580) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107668906183) (lf 9395404812) (lf 128107668906183) (lf 128107668906183)) (node (lf 16107815086) (lf 1044926379994726438) (lf 16107815086) (lf 16107815086)) (lf 774708755769425936)) (node (node (lf 129754184654988) (lf 9298140884738121613342) (lf 129754184654988) (lf 129754184654988)) (node (lf 13893198023) (lf 9529802766) (lf 13893198023) (lf 13893198023)) (node (lf 2072763) (lf 1098987168649347142) (lf 2072763) (lf 2072763)) (lf 1135014318951071772))))))
set_option maxRecDepth 524288 in
private def p32131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c39986770d4a092c0d782070d7206b27bdc4051eb91ae655e8ac105260c6c35c87550d06070c7bcc00f18853d760208f5c9eef03041414e1589aa38527bac0f105053dce21f85c29ee3386c3514f6f8bb2174a7b6c3531ed7174c36587498e661d227b4c4c908793d9e05f818901fd3d961328e329ec711fc726ce4d08793d8672381ac9ebf09c47194f5d831202627adce69035d3d661398e668e4f1c9c2924f578aa6383270ec20d1c1d28fe0388073139928f62928e1d069d283651f8a0d0ab228f27aac19701960a640864f53804608a40268f068b6f16dc2954f518c4608bc299858e873310c412280ba872f0e5c28e83989e9f109c291458d8c4616327a6c1a101da06427a5c42f01713d26112858a82e7067c0b94f4785c2184a7a2c0ef05463ce27a1c4b51d513cee19a8413078d3b560ca840b00ea3b1e28d8ed5030d1ade16d861f043e157476386b71e753d0631084a90a3519d60cb82d3024e059231ac18309ae18d433a4f3f832e0b7402681689e7b0c8418f842b00ba02f279dc61f09da16bc30a4643853a12c428d864302110eb601f83ac9e7312e408d4f37879e00fc03246478c8e1b0436b4f3581863c32799c0cb09de3bda798c29b03853cbe39f86458e321912796c231083a028277cc4f51df23c9430a4f2b834a14aa794c199053a12c40848eff0bcd3c9e27a82e10c2a0594792c76b0cd71c6433546b79db21ada079c0f300153c8e196852a9e430cb420083b29e3f0cfc1f14f1d8a620a6c78dce770b1d3c661bc80349e2f0de40194f15832e043433281649e2716ac14b82569e23066427a80c91df13bde0cc8ef69e1f02fc786c03d00153c2e18d810b0d7219563aa86549e1303c400547638d720c6a316c5e309ea0b843a8862d0ec61842762cec506353c1e0cc810d014a3c1632a87550c813c0e75181669e030a742f1810d1dff1d6432cc7190cb13bf6021800a9df703bc08e4ef985c205a276ec5ab1db93b56336870e8e17146c321c6550eaa1c4a318c6310c8518d631a870a8cdb1dbc33647019daa1c0277bc10d0cca05a277ac6a31de71d7c3a24ef18872390c1254eef871a0d0a776c6350c8d3bae70e85249dd3095c35586529dcf09b473c471d8e3a1492706c5251c1a0e8a332c6650eca194a39dc6310e753b962d382629dc71d5c369c73d0da51a1e31a86869dc302fc0054edf846210742c74edd85b6185276dc2e109ea179c30a87511db31d943b14ed78b4a14aa76ac7550ecd196e31a865a9da7030c0054ed18082055a733ce47035d19fe33f8e6706a13b3e13886249d9b12547614ecb818601040054147828e063a764c5410bf13b1e17f828b0635260e76382d505a2260a763c97f05be2682762c62f0d713b0e196835c9d573a8c0b443958842002c755832b072904f618e816e827304f409c800a8dff00f403344638a361bfc2314ec1833e148a75fc19f05ce0ca2759ceb309c138261918e089d7b16842954153897611ba0a8c153000205421d4c32b08423ab429183a909760d1a75dc42d0b3d3ae613a827b17813ade19f83dc9d6b1adc18d4e0f8a4a383c0f14ead88423ab42914eb38b4a112a758c32b06893abe0d281d2836f06940db4ead86ea101a755c32d00153aa621085229d4f0bb412c4ea5807a018a720c6350e351d4e0d8827e8c933904324462f8c5e1d4a751c51b0cca1d943884e8d9d1a0582349c7650d251c5e0cf806102e11bfe38887650dfd18ce31987170a353a866aa8e9f8902359a74ec2df1d3905be0cf816e9d3b13c42ae81f5078e1a5c373c7190dcd3a6e1d484e09d331d7c32446ab8eca1aaa74bc4c10bed19763a3865c9d2b15142fc4e9394be0ca2748c2eb04b53a3e175823b0651045e0d081169d1b19ac18d86330d793a2e21e8e5f9cbe1922744c65f0d1b1ccc3464e878aa6078a630c5530a9e318208ec1a102393a162a88d5a831706740c54e83865614aa740ce5f0ced39fe36d86f69cfb18e43644e61890239841a846398e8e18e233cc76f0d59189e31c86270cf206aa1abc32d06ad39ee3b286649cf3188c2c68e7786361cec39e86ba9ceb187c31185609ce700141ae47038ede1c0a738c76f0dd139be72381aa9cdb1c7c292464b8e66192a366c70d0d991a4610681e68c5318a4348468f8aa60e9c34781e69cd718a433f4e698cfe0d4c733c6290d9d18de3af86369cbb0fb472e46258c4a06ba732c6c706a5398e23f83531cc310f4363c6c71cbf1d7c37a4e5d8a9e385236dc7470db5396e19783cf068d39660ac812c9caf09cc23f8e449cab160c29b4e53849a390c21d4e518e1a1bea726ce4d0a49393e292843b1c9b1c8c37cc7330df1392e1bb85469c930b0c7194e478a4a19dc3af871e9c8b10f41278e438df61c343534e418ebe1a8a71fc2731c671494719824e8c4b19dc31286a3049d38f6139824e9c771c8c2924e399c66149271bc54f1c51383670686da9c6b094c292824d1c671c8c718c7330d4938be70881e49c5b0ed47144e159c2a0e9a347c68f1c571c3436f4e29874a385670a86da9c4f0d4c70d86d88d871d743614e258076388e05380949c4309ec0d64e1f8076002a70ec71f1c371d7c3634e198a4a383c0f34e178e8e1a2a70ac6271c271c842924e118a4a383e3458e0d8e8e1c82705c75f0ced38260d2821a9c0f106411785330b19) (ReplayFast.packedGroup 6 0x39fc38f4f55843206ca34dc1e30746158c102869a9ea711741298ef09ea3135476e82c30dee391470b826503ce08140db4f4b86be0f941ac4f49802e310a36ec32d1d860f941d186dd1c62092c7a4825318853d260d28ebd1ad53d1e01e832b00153d1664d8eef176d3d061958ebc9e77176479cce6d1de6174a799c45908713cb613285d29e533d743748205056a079a34ec69d0d753c9e2ec845d0b6916c62ec85b10aae14da22ac39f086a115278ec3e507453c4e72884389dc301047704f0187460d7c77cc3b50685192606a80cf049619240724eef865a3c3a76fc4d505860e9c12786a90dc13b7626a843c9db70fb41a94eb78b163ab639d87128c6b065431a4eab845e3c72747c1971d553a360cb8e8c8ecb106c7a9462d8c3e18b2321c1990c851d7e0cb8ef88ebb187c76d47558c423c023a9c4ab1e651d1e0cb8f268e8712ac7aa473d8c463d22399c6211e511cc616d8f128e5713ac79d47198c3e3d1a386c6211db91c261538e8e8d830a843a945e78c42179a2f2c6210bc9059e0cb816682cb065c0b24161832e05820b1c19702c505a60cb8168813f066c04f45e38c42178a307c61f0c1d02960cd80a48143066c05045898c4616222c3c6230b0d163e311858e821b066408641078332041a084c199021104160cc81048217066408546118c3e184230ac61f0c29183630f860c8c27187c309458b8c46162a34fc6c10d3d1a6636086988ddf1c6438446d58e321bba359c7190da919ce38c86728d531acc354464f8d66193a330c70d0cc11936386864c8ddb1cf437646e58e7a1b9234ec73d0d391a5639e86948e0b1d5438246d18eaa1b42383c7650e0d1b8e3b286e28d5f1d94357465f8e66197a394c7470e611c963af872a8e371d743a147158eba1ca2292c7250a49146e38d851a8e271c5428d47118e26146a387c7110a351af6387851a86371af418d46bb8d760c6a72ac32b1c3d060e0ca8182830b06540c240a38336028a0c3c195030d390620c8f509c0f068c7a54a9d83423ce21d6c32f07592a660cd8f2c8ceb13a433a476f8c463b7a0a3c19d028d1d162138eb68e430a9c74840bd834602f205bc1a3016d02ee0d180ba86870cac1a140b9834602e20b6c19f02d905c60cf8170875f0cbc1d74191833a06420c6c19d03190d1e195834688970cc4225444986621122223c331088d1c7e2a983a48e2f188c703434186560d021adc32d06b50d661968358889b0cc4226444f8662113a1d5c32f07550ece19783b2823f068408f41198342046208dc1a1023506ce0d281b287630cbc1d841b5834a06d20c7c19d031d0e660d183988df70cac77746df83423d1235fc2f10e2d1a0e3aa86828d1b093c34681e48d6b182430346ad8ac60e8c34dc58107ca15fa345c31b0a36390435f4455953a344c6888a991a123454292871f0e4a1c843af870d0e8e1d1436f86fb0d161a6c0f381e3056a0adc15e82c303da337435a8439087a138c26785d504ea09a4646831b0d5a1afc5fe86c10e3630d422a8f8b0a351ad654d8eac8d371494392870d0df61b7c38f875f0e8a1cac54c8a9d1eb209bc1348f8903da07bc18d86b50d7e1dbc360869b0e36084472a8439087a138c26785cf1e823e2e1f483b707453e2613a8c8d04d209bc29287210e8e1cc434587250e1a1bec36f871f0ebe1d143958a99153a079415a82b7058633743568bfd04120c6c35f86c10e361db472a8439087a138c26785cf0bb23d0430883b70ac9395654c8a9d08ea11f423f84770b9a34341968ec306b60f941af83a71caa132c28d46ad8d5a3da43744f598a4a1c9438686df0e3e1d7c3a28a9b0baa3ab623a847f0d5a34341968ec306b60f941d183b91d5a342a356c47508fe3dfc6864677803234c47ac820d04e6355c60385250e3e1d7c3a285d508ea11fc7bf8d4a8033006469b8d330cee2a9455485250e4a1c8438687470dbe1bec34581e303ce07b40f78e6704f209ac18d86b50d7e1dbc36086ad0e360b1426a843d08760e9423e847709d60edc28d4f6786360b1433c86b48cef08341028c010a4a1c9438686fb0cee10f426a8ce11f0e099413d8c91017e06247b38f5d01ee12e420284969f0f149438f8f858ebe1d142ea4f8399c23d746484f7d8d6a0c6a33bc47508fe3dfc6974019803219da35cc31b0d821afa33bc2731ac619dc73346a5849e079c346c68d0d4919de1068c0d040a09cc2928e3f0e3e1c9415a82c30ebe1c3467687450dbe1bec33b84c90dd2327424185d48cef10f41d3848307ca3d7464e401984e61ae4292871f0ebe19dc00c8e3f058633a40d782b50a4a1c9438686df0e3e1d7c3a28677041a30247be84c90dd232642ea847509123dfc6a64f7d841a30240208205074a0e9c1e083e5176a06b40de8e2316810066292871f0ebe19dc1398e3f00321c8e0ef81ae8ac300ec0538066803338fc15a82730a4a1c8c39986a50496149439087470d16078c10687310e3e1d7c3a28677003213242ea85d108ea11fc2ec81ad0a62158430486070a4e16846a98f7d181d3e067688f7f865a3df2768cc9519ca1ba605f81891da10d761ae8c950c573d746724019841a1494392870d0df61b7c38f875f0cee10f421d83a5074e11f423f840b07820ee41f986e90ede18ac0d681bd01aa00627bec40506b91ae613985251c7e1c7c39182b7057a)) (q (ReplayFast.packedGroup 6 0x38341f28f5c9c1f38447c143b7841a081423a847f1fa62ec469e8c05007638341db83e51c462cf200fc01f04f6120c7c3462b87ca05d404c401f803e383c106820508fe39b42928e1b1de639441a98edd07ca3e0a00fc01f1c1e08141068f7b1a7a325460283b91c1a3d641f2862a9ef7083410285251c2638ac7288e170e523b7434d83b91926300c7bd8ce2803f11d423b847d1f020d6c7618fd307060f941068e0d03c62cec34486371c1601ec00f81aa9f03384c70b8f809fa73b0c708c3e5080a3834601435d88aa3ef41ae8fd31c223f6613d8f869c2307bc0f68e1106ba3f647b3ce6d0a4a384c70d8e0b1de6394470b83531dba0f941f68f83040a06bc0f3827304f209ac5548aa51ecd3f6669782731a5e1c8e7368e331c161c8a7e9c4551f7a38441ae8fd29f0717541398f829e273c4c3a54fd39cda14947098ef31c56394470b87291dba07940f1869b056a08341da8fcf1f423f4a7c1cf8318013f4e6028f691da138461bb8fbf06b23e241f283f9080a3f4c1068e1103ce078c0f78fd59cda149431b8e0b1c5601f40d783a7060209cc13d84cf058a060c33986b09fa7299c7e3435d865611d423f8477090611f47df8fd31c223f541a183b508fe120c23a8e6d0a4a382c71583a30e3e0f9426a835d03be34bc13981ae9faf08340d74fd59f7e3e062928e131c561ca47c04fd388ea3efc23f838d076e2cf21aec69103ce3014102835c876f11fc0078c3c83770ef41db8fd1035e06b410581bb0d153f4613c826b0d153e065588ab503ca078c34d82b5041a0ef41db8c050d7a39c41f983a7099213547c04fcf84f617527e6c6ed0e253efe1bb835a9f7b3efc7de8d0d1f9a342c73685251c36394421c833906a13f367de8fbf1a1a3f2e775836b1d6211447d14fc99dd60d427decfbf08aa3ef41ac83e51c1a3f246854e0d877238327e4cfbd06b23e661f28f990a493f1e7588fc58966148a7e1c4b70be93e667158e5107460ed47cc83409f831abc75a4fbf88aa11fc686847506b63ef61c183771f772cd47dcc0111a15115621a8555073e19dc22a4fb786be11447584fb599c6005c6164fb38ba614d40d64fb186be3e647584faf83e20f042b28fad89920e927d5c43d07420d4a35ac36906a115960f28565056a1ad27d4c43b076a11441a34fa784ca06e40da4ed58586093c09781e704de3b522dac5d90b693e967c78f1c9f473c4c2924e2787da389c1d14fa186860d1c1af845106a23e7e36384389f3b09d47a94f9b831202427ccc45108713e5e0db81b305420a0a7cac73b0b193e4626a8e289f1f0b241944f1d8b42181c30c83289ceb0f9470647518496034421c46dd84a6092a2f0c42b0175177e2fd852a8b0b0bd40b945838ea23b6430843e98b6a1c6c350436b86be0d421b3c2510b8d0ade23f8483192909a636e871d0e36384c70b85251ca239b477987250c6e386c0d282b71dba09a41f481ed03de3e3c102821903ce175413282f9036a06e42e785d90bbe17841b58cef17f633947a083671cb90dae2f085df036a06e40f781f103da161421e83678c42133c26583670b0614ec1b1836b15621a2a2c1c6210b050d9e69e8aab18061a2c1f6836706991616195858487d30adc7c942698dba149472882b71dba1c7438d8e131c2e38ac7368ef30e4a18dc0d28f9103da07bc7c782050432079c1348bfb15162a3c73a85d90bbe17846778f4119c60ee41d183a507de0fa4265868b05f2175273ac5d304ca06d40dc853d0a720d7c2ad8f1d06b109a60f8832d0b0a09a455ecd2d057b005c61c426983de07b415e843d099e132c13445b388b2117461d4269843217541328269036a06e42d946ad9a8e116c62345b3840a15f42e783590c42177c1af853b0b07160c3458195033601dc5324585834a3d042c280bf087216cc69c845d187116ce2d985d908ba174c13a8c208b67327c62382750c9116160d28f47157a17642e98265036a2eb40dc82490a7215642d942b79c261ca470b85251c5639b477981a508fe120c15b8c950b0a07c45d886ad040a079c6b58ce5058634ba6b5c0bf1e8e2b0669e801718791ab67368ef30a4a38ac7098e170e5211fc15b858503de07b45588ab51c7638c40d281b704ca34bc2e8824b1c6617642f082bd1aa63ad47a086ab1a7a005c12b4585834a078c10281b704ca17442ec8d531e8234f41dc86ac856f11f423b84751c261ca470b85251c5639b4779872506b63b0c1af83e5074e0e8c26a84cb07820ee41db82b70ab614ec0dc857d03650ade19681a503ca078c73a820505f606dc0d9826503720a842e8853b0bb217842c282b719de3d0467142b7834a0adc6968f411a710ade15b8283017e2af4555868a957b3d047868bba8dbb14947158e510dba33ac26a8edd074e11d423f83e51d86353a36ecd35034a149472886dd1a9e11fc21e84cb099e10e47158e6d1de62b0455e8f9303da07bc6b58d430772114c1d183e70baa18cc1378269063535ae7a08d6b08ba310a7c9ce6d1c263bcc70b8f9183c608147c7c5d51e8b09940db46dd9a6a06942928e510dba07c46218f450872116c22e8d431e8235aa7a2c4831e891b760d28e131c2e39b477981e3040a06dc13285d508ea120c36e83c11e893e3676e83a71f1711d41f28ec29f1313541ac835b07ca11d473fc3a71cfe3b727acc4d51dba) (ReplayFast.packedGroup 6 0x18d61a18273076a1c8c34d44cf8b4a0cc41af863506a20f9423a844b08ca0cfc267852b0a46000c216842f0afe019c032823305e207f271ac27b1c9111de1ca801908ed12561618e3488ef384c70b86db0e522afc5d884771566125223bce6d1c1611dc6a78ab31a5e09cc0d681bd167a0e2c1c385229c2309cc6974477956611da33bc01f0cee350255fc1f107821a6a33bc3950032007c6a686771cda384c36d835f068634cc1da827307460d2c7c246778a4a1b3400f8351069e12241f283ed193230246998e6d1c1609cc0d782051eba392467443958032343422a801f1a22384c36d8e170b4a1ca47d78ba9072a2a6c24aceb1068611941ea8522872b1494366835f092a344c1ca847506a10e561af871d0e3639b43928e130db6007c68885a5072a132426e871f19ba19dc22580c1191a342413a8e488cef114423385b11a2d18d61af834d074e11d433b4495953611de1c483850a4500667a580191c1a39b477983e51d8611d400b86b11871006600c8f4a877b119c7584019803239b4779801f08ee0ef47668ec3192611d47e743bd9cda382c70986db1c2e18e41f28e1107460e9c1068691077a06bc03e827904f604a427d863488ef384c36d8e170e5216947d78e6d1c160cb42aa863708ee0e8c1d283e509920d64766837506e60de424a8ed5157e0cfc295800708993b565ca8aff04f606f40d64abf899e148a29dc00f188d125655f852288ef384c36d86371cda382c31c83b508ee14ec1ac835b07ca125476a820d1cde06bc03d81b9037a09ec04d8f19164d3b561ac840514ce3b5229dce130db618dc1da84771cda3bcc392835f06f23e4c76184750b9e17647cc855b0a7606f419e8b469f3339b477987251c26385c0f182050afe16042ea81a90a753e4e1f28355074e19de264839488ef2afc76a837908fa310a00cc01f1a8215541cf8e130db600641d183e506b20ddc33b4019876a11dc2aa80189e973d2c22a4f91966a003c61a4f4b803e344454d8f4b1a26384c36d8e6d0e4a3e447c983a307ca3e1c1ac4f9395360ed42ad8ed506be14dc2ec833d1a2d3e4600f8d111536384c36d8e170e521a6c1da8ed51f0f0dd41b985229dab3b541a04f4b86ee3ac476ac35908ca0fe42914e7587da39741a984c908ea09a270ac54b0a8e2a3e15785f48def0ed41a3456383a217d2267c3270642067c0d181fd00d50e562d283310729132e2bb854688ef0ddc1a1439584d2001c295433d88ce0d1a134c5a5089d007e23b83951c2a3d6400f81a504d214b47068e130a4a3e4c36d87291ca207b41d284cf099610e42298459067a2a2c5478cef1d7a0cb467283e70e1e1c4c76c873b0b1a158a19ece1508ee149470986db074a132400f8269072a394400b833d0872116461e8e271f5a29dc6238be71f4a08640e581b2867b06941968017067a1164361cebd188d0cf621c86f70de61b6c36183a31e960cf255acc3b0dc3003c59d447788ee0e5470a801f0dc234f47138c03043206dc1328f868dc311dc00f83951c2a3d6467182690dc22ad45d74e1588ee0ee470a8d3d0a4a394436683951f5538de0b5814c9c2b007c23b83b907822ebc1ca82690dc2338c7a88d2c8dc310d461d86e1001e3dec59d46e1865a06947874395872a11fc23b801f04d2385415b8f911a7a005467280bf1f5a34f45598bb1007a1b841d284c900222cf40e681b504fa0ca47c7816b02a91b866728bb1007a3eb45598d3d0aaa0e7c370862900222cf40e681b3036a081413e81e3065207a40b580691d4a02cc1ed4e15872a11d473a8ec29ad734b40088b38872b007c23b847f077234f423a835b1d860f942418c9307822ebc134838306fe0e5470a8ce2872b069401e80bf07292ad60f88f9288fb003c5a1447788ee007c1348d6b03e23e647e5847c8cbb003c5a3447d834a3ef45d88d2f1ea23e746724477803e09a46b581f11f320cac0d2847f08ee120c23e82b7156a2ec47878d2f19ca135471b84d5076a0ef41a3845108761bdc37e865d1c2e1b6c3548ed5074d3e661bb8fbf06b211d47cc4d6b803e35ac7c94f9d86563c3c64a8f9d18793ef67a08d529ad7007c13481a508ea11fc7df82b71a5e14947098e2b1c2e1ca40f2869b05860f046728d6b17613eb610a81c7838e06ca7c1cec1029d3e0622e84389ef707341c1835b006e12e424c4e7f89aa39fa7b3c38d1d613be613d80e68ac7158c2af81ef0c213b461bc8eb09ccf0a743454e0f86e60d62358c2730ba918de1bb835907ca3be41d144559a160ede00b8c3486bb09ec0d741839d32039a00fc4551f7a0d741db801f04f6399a00fce0f076e007c0f781ed0a4a384c7158e511c2e3b740f382b5030618dc7b38d3d180a0ee47d68ed08c6f14947288edd1cda382c7088359070606bc139827904d60b1433c86370ce7005c0088b1a8c6f2abc5558f7c830714947288edd1cda3bcc70586371faa06bc1f7827304f209ac16286b10d5e19cc0c180770b9e066c3108eb49c1f0edc00f81ef08fe11d42928e131c56385c0f382b51c1e3f4c69e8c0507720e9426484d51da1383e7368e0b08fe11d40d782731c1e0f947618d2e9c1f149471583a709aa3f521dbc01f03e20edc7ec8e0e9c4719cc18d4e0f803e07c41db81ef03da3d9c00f81f1076e08341028e6d0a4a3bcc7288edd1c1e34f464a8c0519ca))) (q (q (ReplayFast.packedGroup 6 0x47a840c13702e141fe07a818ca0fb00dc05d507b855616fc2fc5079847a02f283bc4690a4541d61e683b0a0e70d6c2108ec2a0e30bac12c506f85e608cc0fd506d8762107c1d9506b8b42185c303506986f20d6a833c1ff1095419620f85a504d23f14226506386ee152a830c325033a068414080f6a0bf068c0cf8321064e3dd47e8505d8906391282dc1a3033a100404950598caa1d8a82bc2e10c21294e1b6836314a502262128088a0ab0a9c14f81b484030e0c1ac41ff83fe0c7c1005053806e00c425a842f0a454146118841d0b193c1614e84b102163c14051504f86620cb4826c4b5092d412e0378303030d076e15082350362076a824c4bb09660d6a823c04308020eba31bcebb0c6e167a822ced90d01410e20183aea083120421c503f8b56330a044c237011202e21a2c4c1097a0d1281ec2390b3d3aa61a3834309763aa26f5c359206e3b0a6f3c219036d1cb66f583651bcd14f62ec872d0a7940ee26d8268a07307340d95037896a3d3a81ac0f5032140ce11d82e506511cb6366872ca063136c1d845618076029c2b08065205f0bc40b7502d8ab24072815c4b70bed3a561578e94a05303242528108a04f0be41458eb4a04b13d4811ced90c25408627a80530aba059c7928612a03f03ac08d501d8456162a80dc097012a03d4020818ca03315440f15017879a0eba80ac4c50562047a809c24501791cbe0de853d0e5e06b2808c4b5098603ea807c4c50235403675e861c8b7316e4295500b87121532804c4db0b4a0ec4000844ca00f0f641a150058b22151c2de8570a00716442bf500180d2019411e80ba997b16442b942619982116465e425f84c20c7412f4fff82223fc27fecfdf13fd3fee09289a09ff320fc41d855910493fde13284751ea53fd64d389f3024628c24ddc0c309ba053a00cc54f003125864b089c5024e26ea7f9c43f09c13fc605380329fdf120c7d14fed82ce2a647f5c6310cd13e9e3928ef30a7a3e9c2e94fe9853a12c42f28fe78b1a3f9639d87569fc7163479780a29fc305bc0324fdf9476048c4da46478c8e0dba7eec4d508753f6e0ba820501313f6601f800a9fab00fc1e783ae9fa7008c7834fd183fa018a305c60b0d1528f61f68a3c9f9f11fc7d14fcb84ea3ce2781c19705ba014c7814fbf8e361c727adc2731eb51a962a986a48e5f39ac3974fbd8aa638627d7cf9f06a53eb61b18a3c9f5717642e74f9d81e206327ccced90e1d3e4e3b78f2f153117462e887491c7538e671c824a9f1b0294009810c9eeb00fc1e883ae9ee30a942fb4f658b4a1374061844c8a73176429c4f5986be152a7a5c23701793d161028f449dab08140ef8ed49e6b11fc1a94f29802e308a78ccf7104953c0676c8eb49df3081413286a49c5f07c47174ed59eca06da765c4dd018609a273ac2e30595397613a824e9c6b0cc479a4e1186623b2a5e1c18d01311b5636a831a94c329841944abf8b4217043034abb84e6092a557c4290b3d2aae22c8c5895530f041dc8bc294d312fc08d46db9c26149436d86cd072929963a4867a8e5311fc7e5472399ea005c617436b9eb23b741da86f50686386c1b5469b89063be233bc47f06a118de21183588287050c005463589aa384c29286db1ca23e322d8c57f0acb091404a455f8b4a0694198852a899b1334267c011001e30ea266cb3b002e2c6a00fc3f91c1d006600f85a506623cac00c4495839a00da1f3c2a50be909ae1fc837b06b1007e00c801f04d60e9e6a082bb802e3102135c1a5003e0cac7a08d651c26149470b86db0e521b3455f8bb50576358431b8d4d04d60f941f68c090432395401d81b3036e02640e58f74857717647368ef30e4a384c36d8e170c72069415d82050432079c0f18c090b9e11d41d38d4d09120fb472e8c9900fa3c3c0948ce8874f3b0c1ad83e506be0e8c2ad8536872b0fb413542bb836e09942e8426b9e020d3a0ddc2c31c7900661ca81bb1c1a00641f683e70576169470986db07720e9426484f907ca149436687291c2e15940f681ef04d61c8c15e426b874e09e41358273092a030c266449584e609ec1358279074e13241dc826908ea0d441b18495099e3ca464844cf84e609ac13c84cd95522a9467084cd0d1512565348a650d1639e4273855e80330aec1ca8e130db606ec1dc83a5099200647088e6d1de612540618ce51c9234ba24ac26908ef11d42ea42bb83760e5470987290db6385c00c801f1a9a2afc5da85250d9a0e9c70683ed18120f9c55c8abb1c261b6c1dc83a5099213e41f287291c2e39b434d82bb03da07bc13d8fd1193213347948ce8874f0d8423c835085770fb460483e51c1606bc1028e25040f00445a041bb872a006433b84771a7a06ec06180c119c6324c71a8d2c837706ec1398d2c837714943668e751806384c70b86db0e522afc5d78aab155e39b470581af1f0a08141038475090a11e413484c909ba1c7c1d38ce307ca389459d81bb057607bc0f24477872a11dc73684cf000e030c0608f41092a09ec2448f84892b308464f8c85092a3242267ce131c2e1b6c3948abf0e3a1c6c73687250a4a1b3426785b10c6a2eb22d8ca5f0b4a0d7c1a88475089609a4228846508ce13242918bbb0e3e0e142d88bb6899f149436685551c261b6c2678e6d1d620d0c23283b507aa0e94264826908ea3e141398aa70a45) (ReplayFast.packedGroup 6 0x27724c2c19d012e182c0c0909b0bba4284258819f12ce13a40c986410a360a740d189851245268630581812136177485084b1033a067c04b896709d2064c320851b053a068c4918577130b428c00e87e18cb63bb4854464183021774850819d012e203440784f709a613e44f289e10aee27a432087e10fef06741aa83ff13ba14bc57747e18a3e0c8424b849b0b4a030430385b7089919062968097033a060484d85dd214212c414e819f12ce13a4406880f0fea3fec17085830b4e16ac0be89d08c17067404b880d101e0c8430f900d13d917760ce8097101a203c4da45db833a068c491819f12ce1484023804f1e3e277a101c521064e14fc2cf417d864a0c84131409782fa068c0cf8181024a244c3f087df09f6147c192819d0326080c4ce85790aee1fd44c28997012e19047fd822300de1044536861f1d7a29c42fa8a6f2142176c2ee860a8407067c0c081250fc21f7c28f8325040626843fb90a09343068c0cf812512262614037841d0462188c27d909b032612c4320851b1dda007405142038302068c0cf812512261f843ef84fb213615f44cb80710c82080c4da90a0840712c41014641833e1f843ef832109ce138c4d089990b6f16dc30e42038346067c489841d0462188c28f81930a4218cc35e851b0e7e39c4776858d07e6028c296852f0692006c1cd899282fb068c0cf8181024a244c3f087df21360c240be817906060c044c2898f0af21d8c4ce90a1083a00747824181833a19044f38181146e080c4c6c3030e8715e45084203833e19044cd819d13ce22b44558181146e1fd47ef82e109ea06844ad8203147212c414e874313192756519857b142126360d18931033a279c0c985790aee284451982230a02104434545838b06179a3fac321201906060d0864112b6080c51c8743033e266c0d18931033a279c0c9832102f63f7c30e88ab115a3af20bdc23109620a7417087f5030205fc0bd831b0c8a196484c47f585c213d420e823109620a74345851b02fa05e47768a9902b2190a101c7430c8222ac45681a112b6080c1478a488e87190445588ad033a279c0cf83210c3e40347ef42038c823b944c687f50342256c0cf899b034624c40ce89e70a3e0c940c98321064e0c6c75a86450cb227f476c8a2d147e280c0108743146a275430e85f91fbe14fc27a8719146e10742ac80a51416011c1014a3f8c823b944c687f5034624c48488a3f083a28da772c8ab115a06744f3830114931d8c510498d833e19044cd819d13ce0c8416c82e1142e26347ef4a3f8342256c0cf899b034624c40ce89e70a3e064c18d8eb50cb23b644fe8a2d1d2a275451a84ef0956032c345817b021127f632c8645095e42aa4eac5a70b763f7c27a86108feb068c498822d0462280c8488a368c83067484987f50246207c40e8641096227f44dac51f064a1fde75e85f48e43067440e881f05f21d8c4ed4641833a1fd4091881d034624b440f82d321260c940c983210e4226dc010822d053226d44fd8623083a1fdc17c89db0ec627f42988a3f1e0e0294064864113aa18bc77285e6947f06740cf8321064e011c026820312c11fde14c822d00420c6c3fb8645214d26d60d1819d125a064c2bb857913ea025c4e68411147e0bec524908e8e4306743fa8123103a207c8498721051e0a744ed876313f926362de861c8ec7147c75e83e68e431fd4091819d0e420bec17c89cd13b606c419282808e431fd409181a3033a24b43908223046227342bc89fa8e431fd409189b50346067449682d32126147c0c986b90ec60c6c3b686550c8a42ac4f8898d13aa1c844fe8e950b4e16f484a861113fd1c863fa8123033a26344ea9093034624b40c989b505a61d8c32a831b0c8a42ac4f890ad13f61ae43b683210e4218742e090af13f126360c987f5024626d416987630caa424c064898d021942be065801d02191c863fa82d3024606740cf909513fe1c6430885ab0ab2169c4ea872112c142b629083270a86167a855c023083642a608690a782b202924dac19d0c4618844fd909113f926363fa819d0246424c0d1801d12591fde010822d20b204323fac321033e26344da861d0b421fdc3fa852a95ef011c05249b380360e6a4c6c19d033e25cc17e81a3123a424c16a90a713662bdc296898d044608c44c3857913612636258829d0c3e067c192819306421ae43ad85e70b4e16ac12e898c95ef0a7430f819f034624740c98521064e167c4d88231083a1ae418d86450cb239e43b690a90c1e176457b50a9833e0c9c290859f136214bc4d181a3123a1074258829d0c3e06744b981930aae3fd4854851b02fe05ec54c8013021142a628f819f0a4213b44d6833f07b60f8c1c9803f07fe0eca853c6090a3e0c942fa85a10c0d429638887050919428e0d1819d124608c44f450a1833a067c4f58125133d3fee0ce819f1ff5427e0d1819d1246427620e841113d215dc4f0509b833a067c0d08939024a252a84cca9902b2042284bc9b3024627f284ac12309ea27fa849c19d033e06844a881231285424629083270a82167a847c0a3211b18c435d4e2381b20a3c71181869ff73fec4f6508b879e3f541d8904707520d0a7e8c47f1f011ab61938321033e068c7e845b38b661ab2844cced02ee3032843c19703360654487802b12d142160cc81950902038a841c2a9097e)) (q (ReplayFast.packedGroup 6 0x3fd44d8856b0ace27444c186130eda1ae414c828f053a25f44c889a10a823dc201cc151012e15540ce80392126048c0ae815f02b60c1c39089a1096205ec4e890950e321d9c32a81db018e04320edc1510072048c0ce81a3125a424c0ae815f02b60c1c04b855502f642544e887190ed627f44f887690e760bec4e682f913b6006c01089b703b614b42a1876f136105ee0a880392126048c0ae815f02b61c844d084b1033a067c17d89cd05f2276c16081a3125a0b4c04b8555032615e44d8841d02f625842b689f3009e13cc186873f0c8a1b9c31980a1078a0fbc2be89f4861b068c0ce892d02fb1074305417b883a01340f986970d26191439b80a50b1e006c010852d03b626da0afc1a3033a054401c8123125a025c0cf86230c3e26c44ff85670ad227cc035804f148d05760d1819d02a200e4091892d044608c44e685791361056e0ce81510072048c40e881f2126056c25889b51341056e0ce81510072048c40e881f2126056c147829d02fa276a0adc1a3033a054401c8123125a0b4c84980970aaa147c0c9819f0a421aec35c8eb506361a5439d876d0cb227f44f8815b02be1a2c84a84f302ba13bc7fa810d13f2159c00d833f13620e742968a1082bf054401c82d3012e1554281858b1362057c30989d082bf068c0ce81510072048c49682d3012e15540cf856912c201340fa415b834606740a88039024624b416980970aaa067c20b841d1fea26c42b3902513a100e604b906b0342256c01c89a10c42068c498819d13ce22ac45681510326056c51b817b0bbe28ea0adc19d13ce263401c89a10c4214340af815b034624c404b85550326067c28986b9061a1db4505804d14c601ac2b389d109ea1852289c1a31262088c3a140398a1a057c0ad81a3126206844ad80970aaa147c19281931dca275c52585f90a5a284451b8ec90a7e280c01c802114b114360d0895b115622b4147829d131e05f63b189a082bf06844ad851f0b4e057c147829d131e0f9c4d0415f8b4e06844ad817d034624c40af8a0b0452056c0d0895b03261774289850d09623cfc4d0866b1dca0c6a2eec5a7034624c40af8a0b0342256c45588ad02a2147c0ce819f0eca28b42ee84f309de3fd451a833f1dae11aa2eec1a3126206844ad815f14161d94516804d0452169c0ad819d13ce054428f81931e7e3bdc333866b0042195450181091d2a05e44d086210635057e2d381a31262147c192832102be2744186822d0462280c51b8ec9134216ac2ee430d82be27440d18931033a279c04b830d146e15ac5188417009e19a431880a100de01c44ea4669834624c404b815f13a20c3451b856b1462013c0d0895b064a0c843348f110bbb097450b430d8c3e056c0d189310342256c0ce89e7115622b40a880970aaa147c192819302f626842fc8ee50a5a1dbc3a086b9051e1d8c4c7415f82b6068c49881a112b6025c2b4856d146e28c402784f302be19a40b4817d82fa032450b415f834624c420e8231012e15542ee415b82a2025c186830f05ba057c16c815b05c2282c50b8a3b0ad228dc51081a3126210740d0895b012e155428f80a51e0e191425584b10e7e28d44d0858f0a5a41ea510c1a31262068400e895a942308c420e8f1a93f7067c0d1891d1336054404b8229046226042b489b093c71074756876e93af41ac04b49b1833a067c4d8812313f526860a889a1147127460a8819d033e3ff24d0c19d033e425a4c7c151033a067c51089d7024a263a4c2c03f076105460ce819f02a22a324b7c5d91f4d259623f8fa08bf7164429585fb0add1fd620183b28c83094c539460b8462162a2eec73b0b15176e79281668b7308c420e8eb68b6f12c47334505807e0f441d843559fd6029204bc19f033a054404b8a8c84070a543a9418188fe3d6a04bc355033e060404b812903460674093890f040625d420e86230fa61f440c983210a0a16e4828873f0b6e18ca2dcc181012e04a40938355033e067410189750a5a067c0ce87d3034224cc3e8851f064a0c842fb8977053a16e42ed85b789ce138c4bc85b712dd176e282819f03460674487841d0462188c0d0893303261c4438986550c623e322dcc19f0346067448781a1003a24ca282c19f033a1f4c0d089330fa212c44da897686ab067c0c08097024e04a40ce87d30fa20c841aa82d5059e25e44b285b90c390d5604b81810252049c0ce819f09f225b42be896305f6068449987d30fa213dc4b889b512ee0a7428281a3121e080c4ba841d0462188c28f81930a4239e418d852d0a5e191432c896906aa0e6c00d8f8c8407060404b8127025206740cf820309f2176a101c181012e04a4093860b0bba06740cf87d30fa21484193859f0fea25e416a84e70c3e14b40d1890f034224cc28f8325032618cc388876b0da218442d3820312d2008c1b883330c8217d44bb46418b4e06740cf851f0b5211cc4b742038b4e06740cf87d30fa21fd44bc83250642080c4bb85ab04c62592305c19d0342067c49984af096225a410189768bbb025c0ce81810252049c0cf81a3121e10442edc57712d9025e0d1819d012e248c84e860b0302426c2ee90a1096206740cf809712ce13a40c986410a36196c77686330eb20a7440681a31246203c2908327134227844c2859f0af214b43fa89c70bce3fec11180730b5242ac05089e30bb6) (ReplayFast.packedGroup 6 0xac4807431388b20c3633b830788fe3e7a182c00b006602fc160c2ad02350a6621280b884c7005c5f341f38b2215220edc421068505fe20e80a11e5e182a0bdc48906a1057e119821a82b708942c64151859e0a2c35d4097846a06c410d404b86460c7c12c4039853a179200ec19d033e025c2aa81510072007409381290096140c28384f912da056c4bc82d50c261da439d819f0346067448785770c1625d20adc19d033e054401c801d0252049c3e887d30bbd012e0ce819f02a2056c01c801d024e068409489330962068c4878621012e15540c9815f060a0bec4b1817f009625e4309876b0c6610742bc89748097025c0ad862102a200e400e8127025206740d0819f126612c40af830502fe076c34c82c10612068c48785550326012c389873b04c625ac0f9817b12c107ce02881f284c7012c2aa819d033e098a0bfc19d033e1f443e984e70bbe25e20afc19d033e05440ad8039003a049c0d08129126612c40d1890f0c42025c2aa815f0e8205fc4b082d10452076c28784e709ca25e44b582638ace162c4ba41db8eda15540ce8193033e146c309804b12f105fe0cf81a3033a243c0c9817f0a36105c20e896b0ad625d20bfc19d033e05fa0afc15b02a200e400e8127033a06840cf812912660a740d1890f0c42025c0c9817912c2057c0bfc4e709ca25e42b6896a82bf05440cf819d00720074094819302b6188409381a3121e0684499829d02f2258425880970aaa057c4bc817b8ad216e44ba417985a208a435c415f82b6054401c801d024e06740d0819f025224cc14e84b10346243c31080970aaa064c16a86130d721dac11882290c6625d44b084170ad625aa025c19f034606744878417083a25ac2b38974803b025c835815b02a200e484d829d0962188404b81a30326067c0af84fb024a244c0bc899d04621074025897f003a076c27384e51ff615b44ca401d833e00e40a8815f024a068c489801d2135012e01c815102be049484d8263012e054401c817b02be04940cf84e5132a138c4cc81a3122605e44ce841d0462056c84d829d096215540bf81770216195c318804b0149098e0cf81a3003a244a0bfc1a3033e244c20e82310a3e028c322873f0ede14bc239833f132505ee0d1819f007205440af8125122605e44ce841d046213ec0ad909b053a12c431081930a363bb400e817b014505e60cf803902a2057c09284fb02b6426c2588621012e15540c9830702f225ec0bf851b0e2618cc77686e50ed6098c4bf830d05322652131c307033e155419283210ad23fec3868262861b068c0cf89130a3e14841148051014a0f1c00d80230666264c2a1839c85330c1c2aa819f0ad6159c4c186131ff505fe01c815102be04940cf81a3122610442bb899682f3025c0a8803902b6426c14e84b10c4204940cf81a31226064c84d84fb060e0a6420b89950ace3fec2b58983004208b42aa817f0c2605e43b3865502150c1e0cf84e709ca3fec2b389948533008411681db82f6146c77680a282ff068c0cf89130aaa064c2878417132a15ac2b389831ff61ae43b6861282bf06740d1892302be428c1118579138d057e01c819d033e259c27481a31246056c0a8909b053a12c431080970aaa064c0af817f0a5a16444f189e882ff06740cf89670346248c28f81930a4205fc4f48577213e15e44f086bd0a36271c7388eed0cb61f8403983f32156006c1a4839b13b905fe2aa81930b71057e0ce81510072426c0ad80970aaa141c26984f909ee27844f2815f0aee27a40ce819f12ce068c491829d0962147c29087f70c161cfc3a089fd0fc226cc4ee415f833a141c2aa852d02be163c2c889e882bf06740cf896709d2203c40685550e6e3b6438c85df1ff5056e04b906b02a200e40ad8127033a04944f5851f064a17d20adc03902a2025c0af89d702b6076c84d81a3033e244c4bd8021045a0a64192851f0bf214b42aa859102fe2672131c2631311076e192851f0072275c2fc852d02a2025c0ce819f0252257c0ed859112e9076e0ce81a1033e054401c81291266068c4878021045a0a6404b855502ff1dbc3a086870385056e0a8803902be0c9428f89d70bf214b404b855502b63a540ed81a3033e426c489899d02fe264a0edc3250a3e00e44eb85f90a5a054404b8555034606740cf81a10252243c499897512d205fe118841d0ede12bc011873f0c8a1acc052801506e1057e0ce819f214204a44bb415b8a3e0c940cf815f02b6267a0afc03902a2147c192819d033e04a44bb815b93ae3b2201cc1510a3e0c940d1819f0072266c48e815b045a08c44be89b102be26842a085f682bf00e40ad8151033e266c0d1891d046226c40af822d12fa088c4c38313033a25cc0d08943096205fc08580d701b21b044c8417f8072056c4fd89d1033e068c48e82291302025c0a8899b046226c42b589a709e20c3c2aa90230ca505ee0bb817f0e16042a0afc19f03462474116897d0342250c19283270036008c4d1854303b9056e0ce819f0072056c4b981a3123a01bc4c380710afa26aa0aec4b1053a3c2a0adc19f007206844a181a3123a007404b851f064a056c4d0906b0be9056e0cf81a3007224740ad819d12e606844a183251e0a035c06c82831321056e0cf8039133606744b982fd0342250c0d1891d02a2025c2aa851f0326145c2878417083a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c361847f0012001c00084590a563ebc1f289f89cfb386c705834f1cfa06aa4fcc6030765278600b89e120ca416c61b8553187d07860f08c3693c3419400b905b186e154400a8009000e3af46228b7f13c227e47ba41e184e206bc0f0824e8eab04343aa4e5d890209d419c90411cc2268435386cb1cba192c09480e6a12b19e41634ee99dd20432849cce5017e3252848c35f1341423e23f8438a0831b3472889a106724102845c017186d41ee1298c36a0cb005c7c1cf831879417613a905ca0bf154c82b505b89023e8c7368e1b0672268282bc4d506770cec7274f83886a3e0a714c6170add0cee19d8e289f07320415e4f598b22152a640c017190139f60dc8f589903415c06b8e7d1f06320282bce431f07005c7c1502984b20aac2e14fef85420a027c6c01116913e0e7c18c491fde30dc4f98c4904e63e2c7c65027806e00cc12081d4a04b1bd421c4f83802e40947c149fd93fa16447b5502598923fbe7f78c36a04700240038ebc9fdf0024003852b1f1a154c2d083331fdd3e0e00b8f82a03f323405f8cdc9f073e0c80f8c531476312c810c5530c69407e4f98c3f0d1e30da75ac2c31d69406e30b85c89d6b09cc75a4f8b89aa0b0c34b8f8b1c894066270801ca02708f44ca500f9d8a178a78fc2751e3d26064c08258a01b170c17782588ec70d7424187629ffb120c13a8e3b1c66192c37c869b025210f21b3c5d706cd3fee67880bf19413fbe2d98fee9feb116476f49898906262472e4feb802e314a7efcd5907062cfa269c4d3206e411a7eec201070607340d9857b0a9532066408ce89f4f11d47bf4f9f88da171a7c6c00114ee244c61f4bc7802a2f1a7c1c00114ee244a7b5c405043215fa7b4c2ab20553ab639386291d593c7e645827119f53c761298d528d431a8438d85b48d1f154c16184d51ea211d476183e50d2e3d14347496b84fa25aa771c5e51dc60dba78dc2531c713c4e1eb852298bf117c62f4f1187f6148a785c4df0a093c0e2a98c36946728cc1274305860a00d2723ce471fad3bb626f83b093fb3dfc20282191bce3d5477689fd20353bb67bf84050432379c7aa901b005a0d62772c4051c493b7e24182751e263dba3a5ce510e953b561c0835a9d93086c2bf4eb78bb2120c7e54deba08e10042698dea942f0b0c50b4eb5841a1892756c2c303ca3b540f34eab802e29c2642ceab018603046424eab99d202fc64c4ea99a8203046494e95992602fc6714e81992e02fc6734e7f9846030462a4a3b9476308a73ec121018918ae102862a8307060c1274e6789023b72732c0e70252093a72fc0391dfe042a721cc2101823102711c271186938361b189a09903030c6204c639ac6030464e4c2f88b23f725fac017002a2e225f9c017187d2e2e00a8b8a97df004c6204b8b802e2e2a0bdcf6b02f52fb60098c3894e329c45d74aef88b24102363c9a10d8e4102546c5511c5d29ce5d580151a3929c60098c3a94df120422c8f9f134129b65ef8017171d292e5d58013186d29260188e07006d291e00a801716fd28d622d8a34947f116c22c8c808ddf1bbc3b54a3b817e30ba51cc717146f07043438740946b11646314a33825e19843534a31897612fc7f84a2d8bb2122413a8f6c92f3094c4bc4a2184e23f5a50bc20d1d9d284600b8c469417137c1d94079936a05dc03c4a0387ca26da3f0c47f04e606b43f0867c93ff06dc15081b293fb09044f2418383061a8a4fdc0a7006127e61f289b293eb386c4da40799cfa01e20f2c2c303c927ce61089f1817e30b24f5c0e301ce0a3c08646cf8d9e1bf43b349e793ce33824f4c3631685279e05f8c9093cb06cc0db82a103b9278e69a81bd1a11278619985b293b730f40078b3c93af003c61042c1814e0b024eac00f168127462a78e7e85833fc41608034939b267401849c7846e0ca24d8c001136126de1028e24936b12041a949b38902399482049b1814e26ae0c680929347005c61049a189020d424cfc2631805267608b811b098600d24cdc16f00c5266623a875e932f08fc12280668bc3018c2f08068932b0bac0fe498185da0bac4c0831f05da0bac05d8062932312cc239498f85c6096a4c6c47f157626267218438930f3bd47b7498385d20b2a4c0c0690856018a1e5c3cb0a4525fe817806692fb17647e5497b85ce05ba4bcc2c3049925ce28e847292d707240da496997ea2fcc1618bee92cf0a8c08d496182d60ca20fbc1f903ee0ca24adc4d50586394a498c4d5074924b672f80e492270ffc6f583ae915b0dfc249835a903f12f42f847f7807e0fd41e583ae8fc31b34728876786a60f947b483b286270d8c189476589b640c483283b28ec73a0421c475f87060d6a3aace9901c91d1e1ff8f748e870ffc100472188b2116c5f645b7833216da38cc1991c4505760cc815c8e17066c50846e789e63c0a35ec54f1c191ace01e8f828d2f154c76f46958c423aaa0a8c2f902a105e60cd81788d2700fc8454669859e409a32dcea9075d190e00e8f1c8c1712bc3b245df8c42190a2eec2e10ebd16e60cc875483b7107c0ed417f846205fa29fc2952051146e16f90208a2f187c3a34039896200e20ecc4f520ad075e0ec832303ad144e001905e8a1f0a8c80f450d83e240621d1c5530745141e27a871889a7010c82d434586560d121f7c4b707cd0e6e218901286e3) (ReplayFast.packedGroup 6 0x3a72224c2a30436069422484bf023603a40058343066211b2224c6df06b606541a08953088a29e44fb8819213203a455c82b7159111160d286df05460cc42249099088a14aa4a9c5cb06e203a484c85270b9111267bb844883eb066c0ca81f512f6248a34cc195033225ec4a581f5953e2a2c1618aa481132a7c0cc81950112077c4a34089833606540cc89030112011c02e894d0a320c641888199032a15ec4a9855b203a1d0434c81f4963f029c58f4b2580620a8454d4b1f9e12062a578c42b00ba0f7a570c1b304fd1c66218871895030cd421b8ada94fb0cc47694a7994f22b6c53e845f15e129e65408a7908ba2b82540c45908b62a0254dc2f1065208ec54d4aab826a25ea54dc23d0061299e176817294bf0a8c77d4a1789c241aa508cef31c16386c23f82731f6619da505c2b7090235521e1cdb11b2e0f0c5e249eb89063a2c07349b7936e36646ce845d189d26de4db8aab18a926de22f845b1b75262624e8499096a0d62439c18d01211d762d5875c8eab17346504747863e05ba38cc2450171168e2d1844c8e2b13042f8471189261c2e08f80f68c4b189475846c98a9a1b1e2a382431d5d1b162f684c50cab0a0407d4639a0da148a31bc2e304b1189681b83468bbb0a9c155854c8b7321e443e834b110114de0d28d068a270f3c1a144d190de21042ac887283c3116462f407d802e005403e84d10a261204367905b1cd61aa40f04513802e005403e86c3187a134419783ff1226144c00544d1807e01145ce445786021c62229c6230e150fae1978ed684cf28446a342578c3e17720c1c0451dd9038e0228a0a80f301f4312848101c60d8c70680170d8e29bc73086c50d921b2c22b84531cba134426a87150c72192c71880151cca09941338637002201e46f38c0681c701f431284810306095c6ac8b6f1a4901f631284810d860cbc31b81a500fa0d8c70680170d8e29bc73086c50d921b2c22b84531cba134438a86390c9638c400a8e650022099c84d80791fb22dca03cd085090205dc03c80e313d60fac2dc86550a6e188c388407d8c6e069419781830d86005400b800b007e2e3203cc48102ee01e403e80e3044616e4783841d0a6d18de312848104ae0d8c70680171cc21b2c3258e311c46399212bc2570c4b1d5431b86250e8e1a3c4cc8d5d0eaa18dc31287470d1e060c6ac8ff51abd1d5631b832d0d8618940d2800b007e0054312863703062edc4cc8bbb1fea2ef23a3c6370c4a060c69289991a523fd46954743865a387a342c0171895189631b80110c4a2cdc59a82c3142e3d7c58885531bd62cfa312c637002a1a1436187430c4a0cee26a80171e060cea312cd0f1a4209c450b82c30c4a301c1028ee48e870cb401f800b1bd6297c3a18a9b12251d0e50b8a6712251a165d58ba90586285c7af8b750aa637ac5d94681802e2e0231bc6371a96417c68f4637802a1b0c31b81a5065e427231bcd0d002a004431b8c05142e347a31bcd1f17622cf41618403136e3b3a1dbc2430c6d0d8617282ca8673000c29542b987fe3b0a0c1c33909020ae400881830d020d840c1c011002a0ae419c84810d86060c5a483b7166d1a0659f8b6f166d0d8600a82b9067212040e681b504ca1a047338d2105860d8412746818dea1bf474c86a901ce03941278101058600c45d580a702ee2ffa0c1d09b065e06940da800b04ca00fc5d58b75058605dc0c143b79cba1d0a1b0d0410d4d0ae6296833904af0edc0088017090209c4820867d0d4e06bc0d6824f0496088415c829303861a1434086590d56095c5778a6f0dea0d843aa433981ae1b0c21a8339034a00540088747065a002c7bd8b4915fe00fc4cc89888e8f004400b83391aaa1d1c2d08b5b16491d1e6a987471a3d26661968998931309d42418b6108b23d4c4c482c3163d2d865b0868f16d92dbe2a98f5096b7035c0da828320aa17ac2e3845116b52b2e1978999834a3af23a3c4590e870b0c4c441b5839a06d219cc0d7050e1d0c5b78acb04ea0ce43a38d0f1f16341a3a3c32d0242035c2d0852b1bd6062c4cc8bfc867309d4241832d002200542968ffd0e8e3af461782c30aa626247ef8339111930be6908edd0dea3a64853474784ea0cb400a812101ae3af46f5818b14be202c2a8817721121d1c5ba4acb802e316c1388e73002a2b2a5b7c0d7050e10d424e8d55090609d444b88951d7926660bb880a8e871d0c22c8dc5002e00444cc848304ea10e47c286f49333116470089990dfa1aa4855824f058631924ccc459185e10e44cc8b6e9ce7357c7c58d2a9c03316c1388c650586093c3538e511ce52b2e5658bbd007e244a6e2c74308b235545add0a313111d0e6a980110e8637147008b5b1b6538067fe8ddf9aba154c6944dc59b8a38046ef82711f151d0e0088743168d42ae1388d18a1530cb475e46a585861a925adcb5b1b060e0c2a98f88a14f2eac59b875f070611d407380e502ee04047f88bfea1470b0c68f50a180222cfa52fc0031542244a289c51314bd427e00b8a76a13b3f645d84e7387fe10ec21c84c908ea39cc1d9509b834a3bf61978efca13306940055097802a2dd2832c6170ae93f5e1398fd68d87005c36149e18b22151a361c6c313c227ca361c0170d85415e30b85708d871b0c78190568d871b0c61f4f8386c60c324fcc3e51f5d1b0e7c18c490012)) (q (ReplayFast.packedGroup 6 0x145418c83150a16006c04486eb012e03bc7aa807712da020c00580e9050d03be3e887d300da0a8c1b786d70d0e07040d383f312da020c00580e9050903861a583f2811306540cb802b0036015402b90870336243c014895f0a32145436880e1011225b2070c683032e06543e887d30336243c18c83150106002c07480970382069c143408980ee025c1b7407785460d2c4b880ef1539015e02a802b032e066c0ca801b00ae0224487908700521c644af89750a6601dc34187390e2d01de18c83150385015e02a805700aa00ac0cb819b032a243c843802912be01dc04bc52d0a6a25dc2628f7080ef065c015819500aa066c487802912be02c48438077003603840d3821b12c60c6418a80970d06070a04bc197032a146439c815b012d03860cb819512be0c6418a81c10d061ce40cb819512be1c5c04bc57712e901de03b8197032a00ac02a80570dbe25c203bc4751d8601540158197032a0224843896d069629ac54f8055033600ac0ca8197121e00a404b87d10fa6099403b863b0c96197c0708f0f15262b54161812a81c306640ca80e11511025e102820d03662b3a044c05500af03ac0c84055805606640cb8195126601540c8802b00aa065c0cc8195126640d44a087a1033624043d180f10016022449a823d00ae02e414c8e07085624fc1ab893b031e24f41a5804502922b941d08942811306640cb802b0f421e8c0ca893301e22a7c02a800b0336240404b842f026202e411b80888263065c0cc802b0f421e8c0ca893300aa3c3c0c740978332065c01587a10f46065449980f1153e01540058037012e022649b81df028e24e202ac197033200ac3d0819b1202065449987a300fe3c241418197033200ac0cd8901032a24cc0428937153e015449a81df127201fc3d087a3063a050c1654055832e06640cd802b1202029c141831d02d500ae0158055011204c40b640898112015454f851106320c5418881990336006c28781f5034e064c17a81b10266241c48281bf121904ce099819305ce1e020d8c13303260b9c0fa850f011200ac54f8199033606c43d886ee8267064c173831f0a1e02240158a9f03321dcc04b81328ee7022402a8a4883eb015401587a703ea1dcc0b8818904fd1dce0fa850f011200ac54f819903360b9c3c087730ee21bbc045800a8f03143c044802b0f022a7a3d8c07f075907d6287808900562a7c0cc8193063e0b9c10d8133831e04cc1d6419380561e9c287808900aa2a7c0cc81930f5a05c41948133027207d411b823500611e9e287808900aa00ac54f8323063a0a8452487a70f5b04d40b847a780621e06042807f03320eb609c81f583ea0eb400546ef9212241c0ef890a8a1f022402a819305e22a6c0b5c32303f502260158193054603ac13f808905e20ca40e2823315c1022601582a301d60224287805504fe04cc0c9816b03361bbc3c090988f1b07043c2c6870eb51bbe02a8585153e015401580890a1e11140998699054603ac13e800a8d330cbc19585710aea10a41ee450f80aa05b2222c4451585062e0428ae082d700a407582a302d6271c570416b81d60a8c18f8ae10a1e021428e80b880ab00ac0c98055054603ac13e816b014e02c44b0818a84fb069413f416b8056015404480eb05462a7c0c9819b031a064409a816b1c3e1e34194899d047608d43c081df0f090226075808880ab00ac0cc819b00aa029c01d87730ee2002c07880898262063202ac02b032602240588055065205ac0c74055953e00ac04480b11556015402d903503321a6409881390dde002c71a832d0f8a07d410d8ab1157209f424082b719411bbe70483ac8d3302c454f8199031603c413e821b027207d458f83ad8f56077c3d741f58f5a077c3d841398f6e1ee4005408980562a7c0cc819303362c940188907012e24240ef890b026a063a015c199005606540cd89030d3201744a6805b128a07d43d387a5027604e44a8894b0112253c1d683a1156d1a660ca819900561e9c3d281f5153e1bbc3bd8945088a05cc17382ed0d3225223bdc2f103f51bbe0cd8195033200ac4818a9f047a08dc4a2894703be252c0fa8195033200ac3d387a502711b0621583dc866f08f40fd402b80560cda34cc13b14ea2b0c552825320d62b1219bca75002629720dfc445037e4114309413f8dde184209dc13f0276002a015c1f505461b7c19b802b153e066c0ca86990ef21dec7878139133a248c36081df12411a660fa82a302d6064c0588328805700f40cd8195123e200c40289c3005601747878e35001626f44df813b14d227144e0834115010cde0fa803d0dbe0a8c0cd819500c2016c49387790ef624ac787811b098612fc492834114fa24a419a8a8715b612041ad8ad683eb0cdc0fa8199033606540b680a71206024434c82a301d21b044ce4699833606543bc877b001511160f88a5c866f07d401d816c83eb1a640fa802b005240bc54f816d008e0154058805d066e1112224c80d101e002a19bc20505463afc28c83190326065419482f50892077c4ef89dd066e27b2224c2a3032a200c402800b01d22b82222c1f502da017405880550d3200ac81782a3032a05bc17a82ed0892200c40289b90016086c0748a6913820d044a9844514f111260b7869903ea05b402e80b100aa011c01585190632065417a8449139627244e78337866e) (ReplayFast.packedGroup 6 0x7fc17287c48feb3c940b247d3909e034c3eb47c580ca08f40fe41e183c2374c22e8c5c8f7328d46ea47b180060d1c0348bdf17c6117c5c747a785ca07ea3d1c56b03fd15a617985690f0308fc0fe458f882a163a3bbcc75147e31f23b9c40b07420fc23b2c88901a623aa3a8c02f03ad1c2610684d08e0f16542bf46ef99da07c466f46eb9e4a076236bcbaf07722eca368cbdb05862f4a359c3bb14d91a7e1a388a30d661a7c1dd8be28d6722cc2ae88a28d5b01bc3ec469f916622c42d488a68d371fb419a87e68d27213c02988ca8d0f232c06587bc8d070134027884a8cff07fc2b7823f03f5015627c840b00a9197e0018065202601a232dc35d04bd0eee6a283bb1ab5191e3fe855d0fcd19060d28c2918b209c4636463b8b9a18e606e8ca08c4f069414346258f56216442785291086171c2d680d1188d177e14d85310bc9148e11880a28673001419c4521831203e228fc6a30dea1d42125c47f0d461a9c70d8e510495072672d8fd508a227e20e2c1c50392067a28cc2f502dd145659c8b4704a62c6a288c41f070a0d0a287c3311dad13661ea8314892b1af46b1444387da3eba00ec01d089506ae73481aa888322d445b852a803b0074312443d803a18e221dc01d1f890fce00e8a9a87cf007478943cb803a3c421d4c01d0ec90dce00e83ca86df007448941f7803a07da1aec01d20ed0d3e00e8692869b0074829433f803a40da194c01d20650c9e00e8f86864b007432d4321803a3e9218ac01d1f8d0c2e00e8f8e853300747a74285803a3d0a0e0c01d0751068e00e870883430074291419f803a0ca20c9c011166d05ae1b983c90685056e00e8fc506ad03a634d8fdb06b902360da849501d202320a3c0430fe9050e02f9078803b068c0ad816b033e3cdc0c983d9003a0004356401d8382056c0b5819f03463cdc0c9832b003a147c0d081471e2e4264019803d067e050c24d8eb28383051c0b5832503460c9c0d08031038207520adc32506420c9c0ad8e928327068c0cf819284bb010c821424b9f6219da0e1c4511f5d07060d181a1071a00ca0cec67f035d056e0098a768293185c2e2401d954e00740608331064a06740d080f701f20a040d2815b02921104295415b803a0cc406081a1033a03dc07c83250502110c79541498b4a11320a3ca4f001e29da063c3cd068501ee313807a803b070406383490a3e06740d0849701fa099414280bf08de05241f2815b0d86007457c8ae308fe3ac41af834d0d9638c437c824f028e0a6200ec3e502b6147c23781c3049e1b7415a8a7b003a3a6c1a341c386421a9c728829909920c2a0adc1a303422bcc53f86dd0d46386c1a7800f06be00cc52a41498382147c237814902b629fc00b8add1ece070a0adc0c7069206840ce851f092e03f414280bf000209940e0815b0766132414c824b04b9056e063834902b60a120a4c0c706920a1405f832102920c2e165801c8293031c1a481a1033a147c24b80fd050a02fc13281c101ae052212ec1a3033e093c18586a71e6e394484f829915b90526190832504ba147c23785f50692068c0ce819f0a420684165836f072600cc0a4831513ba28ac5148993125e28bc4ac8a150a02104427780d30bbd0c5618a86c315220b0c568436f89c213240d1819f1e6e0c2c18a829904971bf4354824b15420b0c3208a96862b2a541618ad286170c941908327049e1a9c3308e5105322a545308e5914fd0a6621e843b08fe2be422e8a828383031c1a481c10509084629887328383031c1a481c10a3e0c940ce81a1092e0a0407e41c19596056a063c1c10422031c0038f410d862ab2108c21115650a1628f819d0342125c07c4211818e266483040c7818e29da0fac3771d61031e0638211017e070428f81a3033a14840d081f515d603dc07c826508ea092c3538e51087210f422d84c915c61acc78b8a63001a29620fac0bf033a068407b8ff701f1031e190832504ba147c23781c1033e06840fa8a9704a611744c580c712ad07d60e081f50423094c56341f586420c9412e851f08de068c0d081f508b611745718aeb1e2e003c52c41f5833a067c4c589d3024a048c72941c195ce070453f81a103463c5c0e1c00f14a9070653f801715b906c60d88a2301b627620d8c0dd01b227ba0a4c1b102922b620dfc5d90e5d06c60a48adf06d229420adc0c1064202fc0ad4193836205ac1958065000600f40c9852a8363068c0cf800100c9064e2d284e10285062e0e9854a82d7427c556415b859640620a4ca5314ae0d94574414789920ad400e41438a3e06741908521003a1acc1654133855a2a72098c4c107cd04ae021809881e317dc81584bd089503be0e282130365025e25c84bf0895023625f89668117090405e4089832a03641479059020901fe07d818c80ef0d0c2364057895a009429a8647014501561d084e50e1e1c1c26c402b80aa0a8c03b80eb04fe015403b80eb00ae0a8c0158029031500ae015805500ee03ac151819b032e09f402b808900fe002c5348919031a38440a286df123a246c21b8ab880ff069c02a807701d6015c03682a30056146418c830b0a16065c0cd808b011a010403f891115c2245c83f891b005e24541a583f304221a7c37840898eee00a404281b281070d2c1b74077832e00ac0ca80550336243c014895f00ae1f4484387d30a32))) (q (q (ReplayFast.packedGroup 6 0x18542948899112a125c2fe843f0b9122fe0d280270042278c49b84f9127e10bc4a288bf04921814450493f8f121e6412486050f1524de45c842f0f251d160de82731ad916e600381a500061ed43d987a90f7e13e43e38605027209244f18b38895700943dd413f855e0ac409f87a90b721efc3b88411073a1ef415287b5128617b4255861593162ce2255c02505321eea205cc35037a310a1cec2b1055e1ea415587b3054a1ed42d38003063a0c8c1da839d0b761f0449f893700ce05cc4898b7e873b1dc4116819b05120c7419187cd0c3e0b6c278839d0f5607f40fd8555008e18543b4876d0c621ae405082ff00da38243d7439d876a000c0f480510aba019c2ba8bb8827f16e44a185eb0bda169c0d282af05560a9418e8323027e102c415882910661df4208874503f6209416b82991062014425585bb107e0e742ae8bcb17b609cc5f244ab905220d40b984ab01a213ac3ea8a5b1d1d1d16157840b106616e43be8411027e17b43a2829910611d1602382af055620a44a185eb0bda169c001831d06460ed403381fd0c2e0e762aa83b50ade0e7441f440b932604fc2dc89430bd617b42d3800305560a9418e832300421e243c387930e8a011c14c879100ce102c0fe8555137e16ec3cf856f073b0b6c278842d0c2a0e743b483330dca0f1a4dfc52920351d163c38529034a07ec4f182490f160b2c07189bf0f22109c3a2901b07bd26fe3bf81a5076a419475d879b0ab635a40de8d14932704fc2dc825692cf226444182491155095e4a185eb0bda0abc15582a505120c7419182570b76259c4158829106a262c0688b2092cf2ce44b3898b1126034458d49679672069443a878710fa264c43f8411045a2d7458e84ab04ea032c08587db0cae05cc3188af684af169c29481a5000617244df84670342109c21683af0ade07f403381731672095c4c9887b16a62aa45ac42579316223c3c4889f0fba226c34180c90aae095a1ddc56f105220fc418883b0faa155c1dd89669317262c4bb49bf88da069459c89bf137a2cd24dfce0f034104fe2dc89430bd60abc1ac813f077a26fc417868b12ee26f459c49bf937e009c011877c937f0d644bb8961137b2c6c4dccb3d16922d0c5a0827308fe284428f499390ea262e1398b4892ef069459a413f86b216e44a185eb055e04fc49989758efa258e01184d692671a2c26bcb3d13d22cea09fc943055e0aac152888d105e21e4345813f1266228209fc2ab10f20abc4a185eb0bda0c74165813f0b76254209fc12110f2169c29485c9118a11b416d843509ba22fc273813f09ad1a2e01080270f1d16e62f585ed055e0a9415885b912820ef434587bb0f6a1ea44b185bb03421f340d2843108561f243de856f0aae14cc7028df304e636fa4b1c9410f761f040d0843108561f243de8533066a350a345c5ed063a0c8c34581fd03f6017c4b1497185b205824b6c4ab095e22ea4b3c0c904ad258e30b856f08620682345c5b90bda25041ac8007054a0ac418e868b05963b2c0d0849b086203dc0c48e090afd1a2e2dc85290d1613747b285bb0c0d1cb6396836906da37824b0cb391a5e0da469a468b8bda250c4a082af05560a9418e816f0d161f8c3ed87d50fba1f7c013893384922ce2345c1990bda17ac4a185b912820abc15582a5051224cc4b080c9019621d4414887d10ee21e4421887f044e0be4257840d0b76222430f84f50d1525861de890a92bf048c644495784e209cc61549459056009c44645b98bda16e449cc42b034116e64a185eb0bda001c15782ab054a0ac44a2834306b201dc24b80fb0b721ed43dd87bd0f821f0c3df8335069624e466282711bc116e61ac8343000e03ec2dc894d12a221e24a6c94912b2009c59e45b9868616e44a8894d12ae256641580dd106d255e013890b002e2cea4a9c84d0696214a4a8c8bb129f0344485494d929e0d2c4a68832929f20dc4a6c027164d06c624e894b129206c24a5c94b112a036440d494b81b603744054949998a33441b68b2a836312740d88c948fd31f8c3f8834b0fd1251e06880c90fd925162f68940928717b415782b1006200dc4a0c42f034124fe02381fb02e61eac02987a0927b32a4658847f195924ee3d481a90f5d24e60d28d0a926f185c0fe4935908a016c3ee493385a60b7416c8a04925f06947f749278a52001c49343cb86b6124c1e5492b85460a02494c4b309223d940c64927897612d4225492583420a642c989238bfa15ba490c359123f0fe40d0491d8aa634aa48dc3d9068d24660d2801b0046008443c88290a8a075a31fc41709e202843098ed90c7d245e0d281d7000600a4156811103aa068411d841f00cd24562b5805f03fd244e06980d10f411f4e3e98842922323fc47585ad1111243e294825f05524032224c007000622ac0928448921b109c214854680fb069461c8c351876308403e8c408d8f06940eb84c3055a1b1a485c1a5186a30ec58d8c4306da06f44174909800e03ec47488e30f8218ec4494907872e24144848b3b167a0d8c4834909834a24140de8d0b06da241e46185311181241641d883d0a5e20ba481c23b1d5d24060198529034a26540fe831d05e6074c3cf88c50b8a222441f80250a2922de46e834b1185206669b8d6f04a63112377c6ef1739203e62281f116fd20162d98d411aca117c62047c58006) (ReplayFast.packedGroup 6 0x29ae1cc80bb085615ca531ca63002e00540088afa94c7298c591800d170d298e009800f160d081e1038b67001e31c2530c3c11c4d297628e8406872b1b34715839480b3073402c49eb84ea27aa380c0431e411abe01d8189017e1abc0cf830b1c6d1abe01d821701520242350c2cf049219a435782c48ccb130c25f851d1d620f72230c6110e02118229fc0c905b214fc3328164811b1d7c7b38201096614440d0408184a61a8455d405983660cac1c68f670df6023401a842b2132020402c89f694b30c7c10d4a5782ae053c173817294ab41247584a5386b20dd40d04a51879a0972527c191029d06fe13981be94870c7c191825a947f124c76a4a37815a024a51ad073034128be26d844c88ef11dc76143559e7e01341aa40e1881a0382515c5ad13a528a604381908f1b14c43c685de944739040128533146d059e27a82e102cd285606584ef02c527e6011828f095e042a4fbc237017127be4ab8e23184527b61298cee86df15bc837857286730ce41b749e9883612bc011829501923c1a4efd0511e5e148a4eec19709ea3e642834463894e0cd423149d987123ac24e9c2970bcd273e17e81849397100c1ef49c98b7617d24d6c06f0446028a4d3c9c9135a269427189a6935b139427589ac939313bc27984e91485262e2808ec68b9709442eb84510b5a172c19a80d318ed258e15884c50239251621581429233131415885f4882b10542c540e189fa03823a2c199096218ca291c41d0a451c566a88bb103e2347a06dc0db02150efe80b90750382031a192c3cf06490abe7758676854b09ec24480e481171094045413f834a323209cc139055e0a9415883bf0f6a1c544a2813e8e2b13042f7c421034104fe15582a5077e21d4158813f055e262a1dfc139077e04fc15782ab056217bc0d08409084a108421183c30a9612ac28a8787110a1c5429988788e2b08b40d28b570f8e06a442e45098f9214243dd44ab8d1612ac3b845ef877e04fc2948007034a0abc15282b1096e130425e85ef01f600dc758844b073a11b44f187450206388a236c1a508da2ce209cc007034a0a9415881391232258c38a8b39034212dc23680fb164d1c564e4813f055e0ac438a49638562272409f82af12c61c5638a803692c70a9415588751232258a4e4c1390bde068212bc9c504ad271e117822710ad0eb60038003075927160d2846d04f62d924a8c8910352219a49dc93b0f69246609c81a11232006c1df813f0a52001c15782a5056212dc26084bd0bde3ac42258745004e25423a2c1a513c61ed43e08745136d270616782db116524fe1398c90923304e41df82ab05621ecc01388790982068209cc3bf05560ac449f81390f6624640138787085e21e249fc2af138a0ac415582af0786258c15288750a3a10241df813f085e10b43c38885045a24fc3e3852d0be124fe3c3887d034a000c42e8095035201cc58947c79c1201b47f143c3806210bc01b4139877e000c15782a505620c744c989c1040a38244e3835f085e109c2168093075e27241c2813907861f1c6af82731a611f1e3e38273002235223e3cfbd1a350f0e12480111a5904e60d281390492342209cc003075e069409c8021126e1e2c3c8893f0596052c6c583a10f3104e600183af000e06943df81390f7a0b2c0a585ff026a0f0c3e3493f80060ebc0d289370f161e4449f82cb0bfe04d41e1c3a10ade01941e149c98a3a04fc2f849c7855e271628e813f0be2270e2cb854a9383147409f88bf0be126fe3df80271171264e3da8945004210bc3c4494d91363e4c3c448bf8b2e15fa1dfc13f055e0aac15282b1105222fc2f8894d077e22fc0d0498b806e14524a6c8bf055e04fc4c581a0917f22fc15782a5056212dc26080371299262e28e84210846152c2f84963827e14524a6c7a9000e03ec4ac8b26917f0abc15887a9129a220c45f82ab10520a9409f85f1077f0efc29687a9033220ac003831d04d6165c2bf849b1076385470480f70c4610bc0c4877d059608c4828882d0e7605421dfc52d106610243d48199106e13f425285970afe20ec70a8e090c4610bc213806d0efa20c411890510e6a1cfc73886450c660fc41df80a0929b22fc0d0494384e624ce65f847f198122fe00d82af05621ea400382a5096e130425e85ef01f62564417835b1d6225341b283691991220e21284210bdb1df42dcc023105d142e418883b0efa000c03388250ae601442ad8b0c8a1314cc5a1446d84ea09c45ae439d964e06944f18745191904fe2f6813f0341095e59c8273165904fe2f6813f084224842f5894305620abc2f6813f04ae11b41ce4503834a2d2459a84d704e622321cec13f083e109420482b1073a1ef2236c13f0842107c1a18425128617ac152868b0c2a24cc44642578f520684212842107f2107c3be882f0686258a09fc5ed0a520abc155813f0342095c41984fd09f220dc41c85fd0b9210fc24b8e0f08d9095e2f6813f0342142c28485030b4e14a415582a50512095c43a887d09fa13e444088830c0a17f443b85c911120be416a843f0c22125c3b683590d7210bc116878684af0ac415282ab055e17ac4a1813f0b7217b40d088bf04ae185444842578bd6250c15282af027e17b40d082b1055616e445f898b085e095a4c5c13f09f213f415282af0bd617b40d082b10556250c2dc88bf06b2)) (q (ReplayFast.packedGroup 6 0x13ec16982d105aa1fc442988f503f6016c2b480310a920e7231bc221045e21b42bc88f089f712c431086b902ba1d6c00d839d0a5a097c2d385e684a30694143825104fa1f0c09c88f3024a22a429488951296092410485fd11ea0b6e2e2903e84fb04e44798125115214a40d282a3055222544408249041217f447a85c50b56330c113cd9104f637da104c8a91036001c0d2800311de055c0948d03191209ec67941258bfe23d447681250c4e252c3e1820902720aa44b0420991da17fc47a81250c4e252c3e185a7131e22042d78a6911c50496520881b0c0a23bc09284fb0bfe23d4273822711e604e413e8895060218dc44082db05160822113ca4111da206c30288ef024a13ec2ff88f509ce189c44a894b06020a443e1822704120b3416d82591101082630f8195034a18443b0876d0cda1ae40c2821d00da082447b42278c3e06540d282a9055a220441b82db0c221d843b6866d0d720614110822700da21b40af88529303260429b4a81827209f44a583710f85290629b88ed0c4e22544c0c27104f6373a4b0c8f30b562202092c121024a0b2c17387f091db189c44a8c9111da328247bc19f14b221b2476c1a504e63232470cd1f08fe348a463d0951ef9207623f8483196d1ffe45881df10e11fce78e8c3c8fdf117c62047eb870e1f961e983428f9f069465f827b1b111d4e153898e8e1f170412f460d8ada01840ff4141828225ea2aec55b0aba23f22b2c1a510760db44604521871e4052230c3fd0341112627884f30ff91046224812702462072205c6230c4223ea1c9c1a506d90c5e20d841d082229020accb0b02b22cca171c4fd155903f627e8ed901f90aae2058b1a840f05d423a894b01be1ed20dbc51d07b903f60cd84a10e1d00ae30b85a10b862a0415590710b42185c2e18a81055615542d390650ae210a4230832f000a0cb4195800906620e4c17181b70aee081c30383dd03421384023849f098a13040908521026e03f4031859514d6067c00d802b059a159437588c711da238447b87cf0ea613bc27e840d01960c5c74745658fde1ffc3f987e50fd6187c276860d09fa10347cc42078c2e15c42d085c315020aac55541b785c6118400286170ae216842e18a81055615dc0c68191036e0c2c11c8564836f0b8c0c681210b42185c2e190650ae210a4230832d06620e4c195832f0b4e181c09b83dd008e06dc47b86eb0fe506de54082e30b42185c2e1819120ca15c42148461065e0cac1ee818d0c0e04dc4b08ea5010a06dc053832d1562081a4b0c2ab05050b8e2d086170b8615c4230832d06620e4c0048a810556258414182e292c303fc07c84c50b223dc21c9c4b7092d0b8e54085a10c2e170c15590650ae211841c982e308520cbc19583dd0662002400285770c0a024c270805d02990b8e002906b0aee0b8c04c8093046e067a1c9c6170ae2164430b85710b42170c54082ab07262acc2bc81b68727168430b85c320ca15c42148461065a0cac1c9898112c12ace30b84d70ae10e4e2608392930300d401b8719098a0f9a4b0c4610656001419790650c2e15c421485a10b862a04155898107b91b16241827b1129118623090650c2e15c421485a10b862a0415581a10bd2131426084b7204614ac2bb85951d620694761828103aa067c362803705da2ac441b88950f8622f447187f112c20e740658e229563282c15b8b2d00223332230c5a10a560694230820788ea1684811844b20ca185c2b884290b862a0415581a10bd2131426084d7006e3ac41034aad881a2772230d0650c2e15c421481a10c2e16842e18a810b4e127c26284b7155a0bb429588e308c21f0c06587f0955b2a042d0861720512aae1718595033d118647188f510a60b7c2768460807300e42588eff02112aa626d83aa954f2dd40f88c0c954b0f3406384bb068d2a865dd825316fd291618a835a94730aa45344a1f9e52329a50cc5331471282601d80a710e507d61bb8547097a07d2288c3770a21117e6b282531a65116e22f8c291996116c66b445f9412309c22f8cc6941f327c64882531841282622e8459184903f607e80fb017e063a502ca0514120b4450c4a0585be0b6c16a8a04940f281c50782d7143d281e16f82db140d1c3e20d870e935f0d2c0388c1c92930d2c4a449a9836e07524aec51705b2034c4ae82951e29145e2d780d30a2d26964d789a509da13bc4d449a5935e269427a8a44935f13ac27884f3135d2a76042818e953710dc64c425b85de096a54bc56707b5104e0ca8412952b0db445d4a93900a21fa4aac80510691a2e3458b1a903f0324065887e89af090c0ea436d903e135c1b683651a9d207e59d8d43037a342a231c31f02e5104e20984eb08c5129e25384af12a91ee62dd881e8563131415885f683c307843dc8dda952331ac636845918cd2a2e21b8c408b7b14545db81bd1751096e15585bd04b51bae375816689b30cfc26c4a89896a12dc4f04a8788520682541c3c903412a062d0901a94ff010c1d445b59f7e16d21aac22906a929f6210842f012514461ad83590a220c5253dc49906b529de0608491022203ea192c03f064929d61ad9073202206823c2c47f1eda0d4c7d785ad1e311d3629a84ad13a61e14798464f84ea05dc7b780e70c9e1d32536c363147b154c51e417b8bb2122413a817a80d701ac2ba86ff0a31) (q (ReplayFast.packedGroup 6 0x1d40388782882720bc4a4883286db04e40d2854109ad0c0e218842d0069037e1a58073162d036e1b6847904fa061c06d90730a3a04940d28287040e0c0c156811d003600bc014841301be22343c48487084626bc4484487911a22740d285471136075429782351b82307c6ee820d10bd104e20981a51016208c4088291090e151c410852f09fe3702243c409034a108c26b88150a5a0d2c7714303834a0a1c113848709da006c181880b10460a44251866f100e06a4110878d1b82208429a842d102119be14881a5043615e410e88210a621e3427fc2711be90c0e00d81a501be227425184ff0606217c10d857d0af208dc448889b0f1214c403889de8607006c1028303059a02d60cf8599016a15fc210803486070884181829b0c42065420486bb0d7218c43ad89ad0bbe1e24218889a89ff069470484fe89db069414384870a3a047470484ed01be13fe42f8d191822083469544ed834a202c40381a91a310db623c827d01b641cc09281a5000629f423d83fd0af20a1c0498547015a10ac0eb8343090e13b406f836d102113b60d2836d1119121e41580df100111ee0018091084a026223cc27d030e328213ec00704f9112e0128afe8827128c25088c285ab187c443887f101221e42d4841284a313b427888ca830f001c0d2818704a203fa0c3c0db20e610240928529000e069414382d5086a3b2c81d8269089613242fe8605030e081c244848708f611e427f87cf19fe202c44581230fb913fe13a880b113e222c30f87dd0246277467e80191a0911e60b7831d14d1061e20481a5030e24fc29b8ca91956321c5428ca508f212142a980190a4a0b0c33088b313ba04b2245c41f084615ba0c3c1a5050e000c405888b030e22442be842510be1e24048806f12d1061e40582fd034a061c4b480751265061e40584ff000601b453e8187111a19bc250834b0e0a122a16ac1a5050e036c839812500061d54328880b0eda0b5423f881d1212224449e8093013210ac21880ab06de1c540ff8844927b06945fb820d126701c442f8789125708dc10d4909834a0a1c001857d084a217c048820d17ed0b560d28755050e000c65c8ccf05aa22341a588910afa109442f8091041a2fe216ac80b000629f4217842105aa2fe23b6c0db20e6249c09242d58f1201c444840db824a14a400381a50eda03fc06d82d506b6068404b875511ee2424493c6c509123532484c529000e025c0d287550ca212fc75884c51932224c294847f086e331444c84590bfa170c66948f786b632846aa8529000e025c74f4755927a1d546d584811b791d5624184891b451946139827b12650b5606d8261898606820d8c1a5127a250c65040db81b606c41ad837f146906c63b68125040e001c07f82d50eaa0b540d880db04c2151c3b68125040e001c07f81a5121223dc3288ca8921306c406d82610a8e1db40928207000e03fc3288cbe91ef09cc66a86518aee22da03dc20d00f50b563b681b1024a098444680db0a8e081c00380ff05aa15dc44842d586963252130c1b10eda036c2968125040e001c07f82b70ca217f430281a1093e12ec4ec82610f6a2274449889f11160a7416a84ed103716a42c142618a52170c0d2893d11da242440d826108b209cc66648ed998609cc66d4651824a1db4103800701fe0adc0d2893d194224cc13986511131206e66c8273198119460d084bb1536224a0d8c76d01b60494103800701fe0684078c529000e12f44ec85e90896097c22d8a0f10fd036e092876d01b604e4103800701fe14a40d28e9701e217dc1ad84bd127a3ac412b81d709f606c4417872d1651095e0d29026836306940eb84fb10561ea4417825704e606c41b28ccc81b704943b68207000e03fc0d2881b01b6075c41587551079036e3b68125040e001c07f81a5191a206c3b680da856f249c0d040db803614a40928207000e03fc0d28ca11922326c139880b0f6a227441584ff094a0a7406d85d90ca2327c33688ed048200b40ea835b054e0adc2e28c990bfa09a2476c80b034a000c3c4904b10be15f411a80930435206e3b68125040e001c07f8003037213ec01b881b194232446478c9b04e62274298889b0aee15e442f8099041a2fc240dc0070eda03fc09281a1034a0e04493893c840f081c4a587a48edb001c0d2839d054603e414344fb834a2c9c64681bd19350e760d2828085b715344aa82d38a52171c75881a5100a2a52092c007024a09f607f81a504a324ac07c42278a9a10b42a44209834a302c0de8bfc824b094409288a9000e06940018287112a08244798a81044e092444082d3058609f4753814c85a714dc1398cba844f08244798a81192108260d28287112a094409288a91036001c00182d3044e17f44778157041204a478f42278bae06941438895115214a447a82db1102171412485ab044d0b6e47a881b034a0a1c44a80d90f86175c4548529000e000c51c8ea711c6170c0a687f10b52048c78f8d0085a7094409288a91036001c00182d30bfa0e7416d8ea7029a257c3f842db91ea175c29482db11010e760d28287112a22a440d8007000609244408ea7029a1fc4091827c85a7069414388951152206c003800311de055c104812904fb321c1398c8a84a3206c09288a905fa0654191831d051204e4479827d0f860944440829f054e22544a588370c6e) (ReplayFast.packedGroup 6 0x23c446d88c10c7a39c407041d98ae21e5c3c4879b0f3e1e4c3c5878f0efe1e1c1a58559049237b207ec27d01fa1e6c3ba879f0f261e3c311819709ea076427e84a11f3103f64ef87f911fa236c46084f503b2187c07e41eb8eea1bac3cf418781b600bc2cb8297034a07ac20f8427121a15fc2a58235043606240c341eb81b600bc13c8597052e000c0f58309033e1864178856f00ca07fa184c233047622fc21089c283d7036c01782790b2e0a5c37f81eb026e118c19042c78a4210ca08dc88f11a2228c08d887a83d700bc13c85a7052207aa14dc5970a92151c11a8421117d09e62cb851d0bea38542a48277084208d42bf41eb800601a42cb85731d96048406d82970a5a41cc204827d04de07ac10387e70eea1f5c3238278840f1bac0ec86830ed23e543cd41eb8242165c296851d043a0c24187819f061609dc17b82070bea16fc4d286110ec21da43b586790e7619ac163829b02ce1a0c0f5877e85371fe48288774852f10940ed80850afd0a4600380030bfe17f40aa426f8ae623f43cf88d504de216a13cc71500a208ba103c8b311461f7c28d88468353222443d88430a361f6a097c89111b6229443e811b8c4601de17c86a0805f069406d82810a3a001c08d819101f600bc218842d09ae00d408f402f800e069406d82810236064407d818f1d96048428e85f720e61024205802f03b604bc44d88fb0f360a442e684a3033601dc2be821b02be236c11a885709fa20ec0d488c1084e234402a86e711f204dc3fc41a989460d2c01285351dc501de28e85f711f606942bf886f0842230403b883b035214d46e04077883e2344210834311f6147429481a503aa245c11d804b00ee3e7c42b888511ce01442d68bba825f076c28e85f7034a0a04097889d0f3a0a5c2bf8871083e108413c88c3040e20f411d81d4840f08c40d4828d040d0a5e3ce81a50afa086c0af8235107a09e421388c3116e00d4299802516d509e642c879d11a61bfc2b9826f80a2156c38a822f97ca11fc5f041db834a1094495857e825f14742fb81a5050214a409785310a5e08bc2e6826f120a075411d82351092012c2bf8879083e076c45a85731f3e156c40c426f834a1084213857f0436057c11a88250dfe15cc3be883100a2156c5f2422f834a20ac3a8888c825f14742fb840b034a0a04204812f0f12066c82887390e7618bc117857f083e10841a1888f111a09bc14b829b10ea20ac02581d484df128c2f385e50b4e11ac44984eb066a1c4c2428df8845f128c0d2821b046a20ac2ef8d6108fe353a097c4a3034a0a442e68c1f1b8237742f2820d0eae1cec828858d0f06087410d402f8816001c06d819101f6069444a88f311e20a44097883703ae075411d802f0052087411a8853009622f43cb886d110214bc0cd905105fe0b5c73b412f852223c42048531045e1634097857f10da108421281a9117a1e5c103c025143104be39b8ed90e82036c0c781a50436057c11b88530f2e04bc454817985f205e2097c0db0bfe04d447a87f10ab2141a08dc51d0bee081c0d280db050241cc204817500da0ff405781d5033e0b3427f82050af2021408d812f112a23cc41b88f10f2e0a4431b85310ee6066c137412f881610240d28705090e227446e88fb0f3a0a3427e822f033604bc13c826f9cf2277c13789e284f3066c117828d11ba102400185331186109c1d788d303ce1aec17c826f04f2069429b8fbd1b15079e31886ed0e7602841f883c102f904be46e81a5000635b429988c3084e0ebc46985230a6e364c6da8cfb0aa60e8416181e71d1204ba291c19b045e0a340de8d3b0a461c0e136908c890f1024246848711221e3446d448d853606943c4879b0b9a14c41178af51b823b9c6fa44878812121c213848d111a1e34460448d845a0d2c02b448780060ebc243888f0f1a2342243c19b09fa128c204876d0f9e17f42708435091a173444d8487113d123625190a5091a13c438188fd0e9e177a3e7c89911f21e362e687738a6235b2382c40b081220ac41e883310761df425185cd09fa066c38284271062121c41f876d0bfa20e23b6c77309ca3f32382c82f120a0d2c6fe411b80da14742fb907301b63b2c0c4866f023606c4415411b8a3a13ec08d83c28cdf23cc41b88f10f2e13ec298801b13bd13fe1fe8003012a10c42bf40af87fa000c057420781b641cc28e800301ae06340c883fd01c6081c2fb82c5033e02be10b80af01290b167658121034a0a0418f82cd0592075427f8895115223cc41b898105220be431086370cde09ec13a82c5159a3f02337c1a50a8236ac6da8dc10aa614d47e4454184e234ea27fc0d7034a1d544938ea086e337bc2408df0840f0ff406d80d7031a0694140851d0a5a165c45f8085042e067c13b85f50b4e0c8430c8137040e09f6478879711ea41443f887371db2076213bc597034a15242a3838f03a5081e7659073034a035c3aa82cd0616165c29681210a3a036c00185f50b4e0c8430c8137030e109c1c7856f00ca258c0ff82f70b7e269410386110ec21da433c873b04ee226c828878884ef03741388277058a1eda103c89f01ba1f320c3c1a50a96074c1b88032824b076427a87f481b70694092818704fa036c1438ca106e2081a276c1a5000608d40e98a370435121e27886230aae3e64309447988f2201c039877888f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e420580db025e0c74191851d0812001c00180570e7e1cec3228025076a0b7c03683fd08660f1413784a31d9609a449285fd03fa019c0b88449078d09be017829700ae1cfc322802505be01b41e280db09fe0ff41da873b033604e4205812f00e60c7419190730a3a1024001831104de011c0338a9903d2236c1e084fd0ed909be1da819b06de07ec30e826f09e20f1e38984fd109a236c0288a98878b0c7419188f11532011c02881fb10a50c4625184a908de238a16fc025076a015c39c862f01b604bc039802f02720c8c839851d034a063c10d8ecb0afe10842a38343014611ac01a825f05be0b4c251883685bf151c12f82d3105224145158834804b015c39f8297033600bc09c840b01b604bc039831d064614742048529000e05f4012884b119a07f4251856f0bfa113c46784f70c66138c23788ca804b1cfc32287351ce204e4204841f084e24342bf8e0900da009405183c5106d028e0d28310804b0c74191822d0142028c023802503f621220bec7371db21cfc32287351ce20a5c06d812f00e600bc09c831d20e610242948007034a07a4114817d083e109c486857f1c1201b405080a3008e013400d81d705be15c42fe844f07e20f1c0c481710faa00943f143f1917a009441b43c7834a0a1c0eb80fd078b20cc070882e85bf036c294861d0e2a1fa40b89081045f04d4303417d83d2000c46880670ae6187446a855905be141c30987e709ce42044674057852e036c0978073005e0c74191805711e241440be852f0aaa22f40fe861d084e214c2ae88cc80af0a5c06d812f00e600bc18e83230a3a128c1178057078a07f40fd855507ce05f446843c590ae212c82884270a5e212202bc31d081208a402b905102fa40b429785550c3a235421388c480af04e420481a511a2107c213890d0afe236c4608e09069601b402b883b06230ab401981d6845f0a5c01781390816036c0978073063a0c8c1178311076a0c7419183c102fa155c2aa81fd0c3a216a1e0c31d0646215c47c892303f90c461da800303d2014403385730c3a15745dc422f876a066c83984090a52001c00184c909ee1394227906d0e261b9418881e900a2019c2b987150c3a08bc2ae8333078d0c46188855503fa187418cc8570aae216a188c4e50a3a10240be885703f6011c1e383c506660e8423588db11ce108419a88c0852f00bc09c840b01b604bc039831d0646147420487970f361e7425182970efe07f40fd855507ce15bc3c885fd0f3213dc27283110e7e105439e858706321e0c2978e090afa24dc036876c862304e43ce84a308161024319874506221dc415182ad044e12343be429782721e743cd831d081207a411582970f3e18742aa85730b16107c21387350afe1e4c3c78e711c1201b407042978ab20b7c81687371db2183c2d5825f0f0d04be218829680e700bc18e80db20e6000c0978423085210b42bc85930f020ebc0338343012a063c76582c7061e214c46688d910da014403986d716f50c3e00183af061e2124426884112a601cc60e8c1b1826006460c430f8686000c1d785290e2a08bc220834b119108be02886d7045d0b1e3cb877f0f261e3c0ecc34b0e2904be2d3802f02720a2418e832320e61024294800703b217f430b844f03fa04bc3cb879b0f3a1dfc251822b02f214c43be82a1055a1e2407d877104ef03740d841799fce179a097c02f03b2185c00385290bfa113c2ff81390b4e147409785490a8e0a9c1c28f9e825f00bc18e832303fa001c294844f027241cc13b812f053e0aa415383c3030d04be18e832303fa09dc0cd80070a52113c09c840b051241cc06d82c70782128c187812f113622bc42b88850b9a0b3c17c8229201d04be13b828902720f04251819b08161024118812f0b9a178c3ab875b0e7616340be852f07e2210c0bc887687e308c40cd8255108e0b3c17c86b884ab09542ad88a3084e2282097c1390816001c0d2889910560ab40eb807f006604842108427025e015444743c18816227447d88b110b20954443430f84fa226c45788850492173469d42c7800641b415082a307860b1c41d87c900420c3a163c1a5050e035c15182a1063a0c8c0fe8139051208c41e0827d110e22c416782c684fb128c298827d0bcd0f061e18139064610240d2883d10721ea425184f70782142c782841f00da3b221e0c19b0272102c20483c0858f0a8415183c30336000c836813908160a2420482c7107a20e43d484a309ee0c3c1e0c883004615fc419882f1c12109c036876d10610c3e5a48b3f166e0c2600c8b44858f069416387cb094a00847748b3913722cd2163c4a30a62274c13ecfe520a109de0cd813908160a2420488f311e222a4429823105a209dc4408255112a0a84151883707861f0c29880211685095616882310336092433486ab04a909de09c88f305120a7c1538895106e0be42988e7883b300bc09c80db20e614a400385c5053e0aa415380fb078601fc11381911d9601b404f8187112a19bc41b87c3004211b20c3c00701f603f441e882b0c761ea207ec1a50eaa13ec4938541113a1dcc44d409f800e03ec3cb87890efa1dc406e84fa805f036c00381a5050200bc2cb829704f2169c0c3818f00fe01b41fe80af033e09dc30c82c70a5a41cc20481a5084e152c0e9801b01fa1afc0b682ed05ce011c0ec89df013e) (ReplayFast.packedGroup 6 0x36c041861d045e05ba041c02f010614a409c82a70b8e001c15080fb063a009406d81a50322068425d81730a8e3fc40eb40838b4e00bc18e832303fa009406d800701060a7c07d816f1d9604d40c881a11efe127c115840f8f5220ac41b8959036108ae09c840b0512271c07e88f30f862254454885302f2179c0cc82d105f23b1207ec00701f606447bf8549042228a401880fc84233dfc2a4857f010a00c40c3417991e614c44784083827215242d3831d064607f429485c70422118c01b822b091a271c09c8289081e128c0bc85e711e2230446d87c90eae009c20686d30105128e25184ad1179103e76188f311861f2c45b802716d505e60bc88b910fa26fc3a641798512103c0bc422b82720a243d48833104a20f441d8905081e08ac258817888c7009414bc4bb0341084629481390b8e1524191802501b606841ae9049097600dc29082110f5225d44174211806e15242558b43020b1524483402f805e0a5c14f84a5004a036c2318577034213ac25d831d0c3a127c19181fd02720a240828843110e1f6c414888910fe221416e85310a45041609c8549063a187419181fd0512069440c8ff909520aac00d8031010e28a405c818f01ae011c090855d020a194c73d89710ff61fe43fe85ab042115763e487ab0ab21f32275c31d0c3a068424f832303fa04e401b854d0b3e13ac290839109561452290c08720f913ae09c8289107a20a43ea883f120a3fe43ae4463804a036c01781a1052e0a7c252831d064607f409c8529000617142e382910976063c01b854d010e167c031840313960b7c5dc827d09560b1e231883084fb2c0c0d4cb0900322c3a017c297053e129418e832303fa04e4144802501b614a40018ec303520b2c27585a70b8a171c0d0818f06ba12ec01b854d0b3e15942fe83b30afe0f6c042806708d60b1c01788d304fa2332275c0db063a06a41658297053e129419181fd02720a24012861d031e068424f84eb0b3e14b42a68389056e12ec2908557910e1f6c4448a0510fe148e277881a8a430c7430e851b9382201427ec13905121fb447588e909ea16ac2c144eb834a15fc2a4808500620e4440c85151ff212ac15584bb0953244c4a387c08723000c03188430fb622144448787009a15645dc4311834a145408182aa8353009406d8139052e06840718121053e129418e832303fa14a40d28003050e062410d82910afe17142cf854d07220e2405d85e107b60b7c18c81a8852f129409c82b3063a0c8c0fe802501b6001c00181a100fe0a5c0718311095212ec01b80bd00d2196c1ed44a9800e036c03f84a502720acc294825f0522170a188c0db000e01fc14b80e31d8603ec0c88025034204e4252831d064607f40018063006202541ef831109760d1c1cb85790a910c4618e832303fa0094071800300c60f7c16f8ec302721534017859f05220c4214bc4a5000e03ec06d8191010e00c4001831d064607f4031806d004a068409c82b30a52097c25485c309760d742bb854d07c6027c16f8311052e20c2254c00701b60a4403f44a581b6001c15080fb094a28a4761831d064607f400180db004a001c15384a5095201a415080fb034a068403f81911d96038c05383db03ae27641ae84e508bf139c0d28a0f08be34243628d3288bf283c0d287ef08be1b1461a44e7834a220443a86510ea9117e0d2845f141e094c3628d1689cb2d240078c4889530c8c05e80b903a20214043859f0afd129600382a7054203ec09c831d064607f401280db0006018c254819113961292254c003063a0c8c0fe8063004a036c25483df01c60632254c003063a0c8c0fe80630272036c252c2df0a52063409082910352171418ccaa1175907660ec87be85bf0c6416f884a8943203c5c1448d891a23ec29988c2891b14c429a88c080730a7401c4487883e019c0b941d98f861eec0ec87aa882b20f43be87a9106220e4258841488d706940eb857305be2ee423182ab08d612163eb884301921eaa235c003075e1bbc2228bb30ab60e8446d44639076156c412444f861e206216fc31905be1f5a225c5ab0dd5065e42b88450fae211c3bf884310aa188c11882f9032e049c35044498ae6000c031800702aa1bbc18c8bb3088a13545da4445919e22ac47c855b0da10c66222804d063111163ba80510fcd10ce2228a9e88431e24124878a882b066c02a43c7907620ac41688290c4605421e2c3d703ee01aa1e0c347072622f2117c529026e08ba18cc2df0f210c460dc803517720c3c506844b0f210c3e2ae831885bf1a0c029877e82fb07fc0be88de852f1f5441f88250d060b84114855d0c7d09be3bf80230f55088e0528231044621ba0b3c16102ce1d92134c7d70fd21c520bec8f510b6076446240738a52212422087e30a362312017c837104a20cc0ec882e804b036c8398003005e0c7409c812f004a108c214842d0b2e15e42c98781014602540338303031e0b1c765830f11e6233445e883710a60fc429a80511615009606d812f00e600bc09c832320e614740d2802502fa01b40c7821b1d9615fc20f84210a8e0d0c051846b006a20f412f82d282fb00bc09c802511f60a5c18e832302fa21640fe81fb0aaa011c0bf417d805e04e401288fb052e036c097805711a605f4213890d20a2230c05187171209015e028855b02fd009614b819b005e)) (q (ReplayFast.packedGroup 6 0x188453c821d00ed0d2e06d8191054700bc0038261834a195208ac8ff0dd61fea089c8291ff2206206fc4a9103e1eca03ecec30a52001c07d9011098a12fc0888eb10d8e243c2a685c705a620dc414882f10661f5441a834b01a61fcc548402f804a00bc130807d1d9600bc01280df022604540d0411382720ab42a6835b0552068425f82d281bf00bc01281a1055a20dc151882b027220f42e6811311ed01f6017802501b60684089818c805f04e418e8323004a036c003802f00fa0b2c03f829f0542052406f80370a2e401c05e85318a12148e255877d0b721ea228bc13900fa036c003831d00fe0a8406f854d006e0d6c14f816f0a2e1ea441487d50192242a28bc1a505560e4c3dd887901921f8a284c54d0a2a221c414887910ee2ce429a8b5f05862cca15bc1a50e5a278c41740df80fa0c7406d800700fe0a7c01281a1097605bc15b8139005e0524150849f031e0a2419181f31efe037c2fe81470a2e12ec1a3856d0a11145e1cb801b0062029c0fd83dd134e201414bc87f0f821fb425482d90d263bda06fc0db00fa0c74165818f1efe00bc003807f054204e40f9829f004a068425d82b702920c8c294860709c2097455283d1072e07ec018808501bd04160d28537136e229c42781df10d1037e041880511c6229c427886903be2382041cc49002e352203ec02f004a037c03e8297005501f612f80df01063b2c0178025034212ec0828509152600bc03e80250106037c06d81390342041428484bb093e3b2c0908517026e148c2b98577100a1f0447488cb11ae23940cc840e8a4712ec02e80310a2a2014290c7c1106a00843ca451780fa0094017808301be036c09c82b3034204142848ecb02420694001806300d2145c0c482868a2f12ec254849f0aaa04e41448323034a086c535846d0036159c4028a0711d6061c3f684f51e2901f6012802f0106037c0d081050a1212ec765831d02e62a4c03e83dd052215d203ececb0242137c25d84a9100a238c3e087ed11ca13a403e80d70a7d142625d8139063a0c8c0d2900b068e0e2c31283d9017a05cc25187b310521f6c40f82aa8947069425482ab107a20d43be87d50b5a01345c8410581be00940d084bb005e0c7419181fb123604e404182b3034a0a1c06f802501b604e404181a109763b2c19181a50312086c082846d8a920694402883511d221a447385311a2634941068c0a820b036c0c480d7063a0c8c0fd804701be00940d084bb093e04840178555000615a42b5822f134a400400d8187020a238c440895d0fe1061e3d987c10f42145c3e6410582720a2408586531db239ec08287db142a21fa082c53f0ff61c343fe40df9d9600bc09c831d06460094003818701f6068414f84c70292037c0fd900708e1037e09c802f000e061c07d829f004a036c1918083031241f40d2821b01ae153401b835b020a15dc23687a9106e20bc41988270efa008c06f446d829212ac5a18515110e14d443c41058342127c191907d034a086c09c854d006e155414483170956271c284810b0cae1cec2bf8407018e15940828588830f06941438186862f153401b87a9105e24143be8023168505262948148830f009406d81a1093e064409c80830a9a00dc7658121005e155419182b304be169c30b822f062e061c17180bd008e0fc43ea86eb107d0fc609c8289034a0aac27d846d13c6040c13a87cb0f4218b43e64317805e020c09c82b304be185c06d819100da153401b8ecb0aaa0c741918a290aee027c2b881fb008e05fc47880fd10750b8e44e888d112a1f74448889f0c420b8a0c3c1390a9a00dc1ad8003012a027c2bc8187062e20dc31b817911e20fc43e3431b800e03ec115831b0f961ecc3e087b50b5a12a4320431b8c72227443a88930b5a0344641422b800e03ec479889511c622042d689130c81020e00382a101f604e41538ecb005e009406d819103423dfc04184bb0056043410588f3112a238c44085ad01a21902105c277113a21d444985ad01a231e46148489190504f620180e2821b001c07d81a50f861f2c3d987c10f6a1d542d685cd1bfe380c24088ec8107036c09c82a1000e03ec0c88f7f00da0a9c0178289063a06944f081d701463fc40438085066e020c3e187cb0f761eac3d987bf0f6a1ebc31085cd0696038416b82ff043e2bb436a4083863a04e406d82a1005e2784051800701f606440d281d71fe20cdc0428087004a068424f8f7f00da0a9c765812105120664041875508c62274446884510be21d444886210696038416b821f0de21ae41058d2b103a375a041c19900360a9c150813905120c7447988951102214c436862105ae0bfc10f831b00ee1964454810d0f5a03243f8402f82720c74191802501b6001c00181fd005e020c2cf85790aee04f40d082a10a86127c07d807f032204847658137026a038c04a8af1045606642758463094513ae44e8899111e188402a889088c73b0c13b422b800e03ec76187c30f761efc3da83ad0696260465b413d804a04e419180830b3e153415b802f063a036c2948007034a15e42bb81a11d86127c25d900b027a048409b822f01c618741ed85c7053e03ec1158463094b1f0c49d875488c73b0c0cc8463094723cc47788d9081e2332231c199034a1d544a88277113a2264447840f8c420152115c00701f6103a041c02f063a) (ReplayFast.packedGroup 6 0x9fc036807305e2067c11d823d043a08bc3068569026a3b2c0908025034214a42a480e10c2e07fc0239071133a171c1f980f1013e12ec08d8417014218c41e380fd09f612ac44a8179138a2d5a070c2f10c3a07dc0b940d381b6023c11780730c1a060c0708025034200bc00381a5032204fc52e408f805e036c003808f024a00940d080d3097613040178073011e41c406d81891efe03aa069c0db01c20d6c04780250342034c25e82a304ee021c017839d00e63b2c29482910aee06c483885c4836300cc481854d1d220c5c07e84fb0f860c4444040d3811e00bc00381a50caa01cc017808f01c2036c1ad8277010e00cc48180250342131c06985f30aee152a069c073005e41c429482910b91023e039802f20e200940d084c306b63b2c0b384bf0a5213142e384c31d62044436382da80e7038476580250342036c0478073031206c420384df036e131426184bf02221b1c487854d05a620d441b87d5105220e40698a8a836f001c039802f04c106c6039802f000e069409fc28114e901ce0478ecb004a06840178529034a01cc1ad904906fe0dd41c084c30982075c313810d0b8e04fc549831b09523104155848308b620d2086c529021901ce0478025034200bc29480730986130425d80eb021b403412f40eb834a00bc13f8ecb0a52171c08640738362000c04780e101b609dc04380631d9600940d0802f000e0e7403984bd1d620b140aa82c904b203ac16f813d036d03ae019800300c6069410580eb05c6139c25489ef17090b1601281a101c2036c0478277010e01cc25e8eb1005e0e740d880330006018c1f28ecb034a132426f83dd05be082c07582c51d720b8e3ee8845111a224c3c4841b019613bc0118354858b2e647318b9684ef038401280070006101c26f8a4e84d31e843d5804d0ee103ae1058b9b161e040c5c94073836200940d084c701b600bc1ce808f01c23b2c0908003052206445148063006604f42bb80eb1d5e15c42a3819f013e0f7c162807305be2bf4011820a8363023c7658167804a068425f8529098a243c2e3802f073a04fc22f88f6827f14a42e388f3112a1fc4471888101a603762d68640811f03847658025034200bc06d8529034a04d4117817d033e087406e84c5098612fc12c835b1d62171c30e8555036209fc0c88a2900da023c09f813d0aee15cc332804708be23dc44a88bd11c623c453c852f02cd06c60c484071e1605ca06ec34b004a068406e84bb0982036c017817d033e087409a813701c23b2c09081a50312021c047827f1efe15dc09f840b01e209a40d887c284d30a74134827710a622a443682d105f2077c4634269912a2114445885f113622643c4889305a20bec27b84e3083a16da0d8c7b5075a26040d8420b834a1f0c3da820b0ea903c60cd80f081bb036c017817d033e08bc09a80e1004a06841a58189010e00cc07584c704b60372075c1a5097a15dc2a381d701d5037601281a1098e05cc0238ff10aee069406d802f04fe021c036819f043a00940d080eb03ae14b42f4861d0aaa253406e8f9302ce03c60cc877081bb23c43e480dd01e1059e31185891f261cec3c381510f150496130819081d7021c047824681c300bc07580e1022f085c0cf40e1863e00bc07580250342045c26084c5024a038c06d817d052209a40ff8ff11d5e000c25e8eb107b60194042804720e20b340d2818904fe01b47618ecb0242129429485c905c6207c0b386631ce2038444a88f511c622042d7864081c3118c44880e111190b8e3f884630fb909a626084bd1d62131400181f7036e15bc1b68037017a08ae2bc8094824b00940d08117097a036c0be82910592049417b81d98056097a0bec2f5045d049607180250342045c26084bd1d620f6c16482cd098a3b0c0908003052201a417b817d03b209a412f85a70dd6049406586928423000c11e82330129045e10881170b4e14a40d280db01d600bc0c4827f1d863b2c01281a1093e085c185819f06420b3430c81370b8a170c25f84bb045607540e9852d200a151c7f881d904d205f42bc84f5027e0a742c1422b804a045c29480db01d600bc0c48217033e18642e1835d034212ec25f80e31d8600dc2a682c509f6104c41b4211822e14a4075802f042e067c17982eb0b89045e12f8116841719445cd827117b904fe0d288f3113a21c445888590eaa077c32889811975045e01780eb01b606940c4827f042e0c2c7618ecb027e045c4798887113a22c43aa82490ca20dc4650413f81d6036c0d2802f0312085c01281a10afe021409f84c30a8e07544ce413f81d6036c0d2802f031209fc2bf8085042e067c28b822f00da038c7618ecb004a068408684bb0a8e075416282110cdd045e06d802f01d606940c4827f0a2e08bc10b830b033e0bdc7618ecb004a06842bc813f0b3e07fc71289030a9a045c25d810d8416043209fc0db005e03ac0d2818904fe145c11782170616067c17b80030af2025448a80e31d863b2c01281a10aaa400c0fb84d7058a0e6c09f82e3127600dc25d820b841608aa171c13f093e130c25f834305c6116c476887f0b5623aa10bc003042e16c228bc29105ea067c30e82170e0d03ae7618ecb024200940d0802f01b614a40c8834b098a130c25f811101d63ac4363890f00fa15342e38135045e0b4c17a882b107a20a441a882d033e))) (q (q (ReplayFast.packedGroup 6 0x2960d282dd045201340528b010e062c120f5c5550ad215ac41f883109e20b84283804f0bb505e60a98097006614a42558aff02f206dc29a87e30f1e013c02684410f4621220dbc79d0ff6013c02688d30f4621620bcc097006606e42a684ab1685054e04b803300fe151c08a8555024a04fe2558127891a2d0a092c1a50066151c0eb882b105e1ea43be89051076008c3b78b5716c61cfc138865913f104560d280330a8e075c0ff8115105e1ea4412877d120a1f54011804d161504560ff85470066069425589c716722bfc134848d16ae2d7c5b881f110b2212442b8845083209cc7f440fd834a00cc2a381d7004a15bc71485730c3607ec52183170556037c07ac0730875025e0128285096a0684216842702f2025c1b7857e812f009414284b5034210b42bf81b7004a12d40d0842702f207fc16f809701fa0624090812501da054c216811508160a1429481a504360a6c11a8291069a03d42e285bd072103f60db815302f2009425a81a1085a04542058125012e03b40018285084e0ebc204835f00fe14a407e82cb0c0e063c036809506de41bc30e82df032e169c2e386ef1766112422284670416085c1128261033e1b5c144888f04aa21ea07ec4b50342109c21682850a520694001831f063a063c09f80951d5e0dbc11381ff05be03f4242812705d217141c885bd0225049e37781ff05be11ac22287e7024e228a0dbc17902ff05b40be817282a705e408a8125004a025c07684b50342109c21685290bfa15bc2e28153026e05b20a9c1ff00060a141d782df02a60d1c06f84a117122e1c5c783b91095054e21f815282f3000c01284b50342109c0338179085a15bc2aa8047022a102c04b80ed01e2102414285fd036e063c03681eb04c205fc47d87c911b608c4468426181e21e743b887930f2208c625884f90ed90896105817f0f260e843c8420b91b60e8446841eb8f3205fc47c41b7834a06240d8c15f0afd06a611282310f0505e60018025096a0684213806700ca0bc42168285035104560018025050a12d40d08427085a0454032806705e205e40d4c1fd046615fa0bcc13903ed045609c8025096a0684213842d022a38a42fc838f070a298a08ac115063e07fc09c8125004a025c0768003050a12d40d08427075e10b47e185f70b4e02bc1c7838504d615140c7811b209a04847b289c902e60b7c1dd8167004207aa08ac1ff0272009404b80ed00060a1425a81a1084e0ebc21681a5027e067c2bf8a59031205b416f8bb902ce04e40d28025012e03b409f8eaf03fe000c14284b50342109c1d7842d1f8617dc0cf83850c32045408d4125804a025c0768003050a12d40d08427075e10b40d281250272096c2b7907100ce097c0258a670b7e0b7c1a3813f1d5e059c08d8bb9022b3fe4187811482cf2c0c0d48b0c827f12d40d0834d071e0752092c025096a0684213842d024a38a412f4125824a009425a81a1084e0a14001813f00ce2654108818e827f04940128003050a12d40d08427075e14a412f813f0b863fcc73a8abe827f07fc01284b50342109c0928003050a0ebc04b80ed02da0b7c12f8529000e17042fe844d068e043424b82a706fa0dec08d8bb901fa09f429080cb0faa00843ba4125812e06240128285096a068421681a500963b2208dc1ff0f561ef40288770812f009404b8285042e064206fc4a901be1f6a07ec1a505561284412405180a21b5c5dc4097804a12d40d08427085a0a1403f8003093612641be837b032226ac09084dd012e17fc1648135061615bc032813903fa0b7c07e839102360c3c5dc411b91a61f9c22588d481fb0b7c09c840b034a075c15480f101fa03d208ac0210f2103f6154813904be169c08a80db09620fc427540f5882a20ca06dc7cd0dd61e8204bc02509323d9426e81a503ae01fc29480070006181c0aa87b902fa067c08c870f056501fe01281a501ea0a1a03ec0030856018c1f0407392e61f9430e406187f60d62017c5c7011d00960d28025005e068403084c5050201cc06d800700fd018606d802f073a01cc01281a1000e01f403084c300fd01f606d802f073a01cc01281a10a52001c03e861904b203f42e3407d8a52001c07e85c280c3036c017839d012e01cc01281a10236063403e816f0a320b9c08d825f06b6036c017839d012e01cc01281a10a52001c303818d031e138403f811100fa085c12e84bf0d8e05b4030854d07a20b4c2cf81128237025c03980db0a52046c0928607031e100c27041258236097c1ad80db005e0e7404b8073004a06840038003031a25ec1b0818f00fe04442018087097e1b1c031854d0cca0b4c2bb85750225046e03985191306097c1ad802f073a025c03980250342046c2638eb102ce0444363854d0a120b4c15b882b105a0924414411b80e600940d080db000e03f625f807e812f01cc01281a1005e036c2948007012e0e7403f40eb8fe634ba070c8e90ff61e7442c84ef1e7d034e0d28eaf03ae090c2a3409f8036009c01188290f0e0904757408f834a075c758880511760e4c41a4073834a036c047802f01a6062413f806d00e60bc40cf823b046608f410e822f0ad2183409a8ecb024200940d08f7f01c2131426084bd04b60fcc078854b0236027c0b98417008e028431883c7078212ac3aa8b39137a24ea070c1a501b6023c01780d30312) (ReplayFast.packedGroup 6 0x5fc7b281150b8e18742aa810903422a240eb82b3033e07dc2ca8247024a15f41ac82d2821300cc1e281090566151c0514115896e027a078c02301420bd404b8025087603c40394109834a16742cd8109033d03c6012802301c2028421d813505ea025c03f86170b7605cc09082f5006603c40d28003027e019c214890d0816075c159819f043a045209fc03301e215a40fe840b0a8e087411d8115827e20ac41480771059038601185190143008c04b8033004a14a40d2822f007212cc0d080a10b8a04e40c780af0bee074c4e140a1845e0094259816d08e613641a140398066009429481a50b9205bc4bd831f063a074c7e185308047025c019807f004a14a40018023008e0194031803901c204542e480a1047e15ac21481fd155e068418e84b712061532050c0df01ea087411d80a0822b009429484b303420f5421489730b8a04e4481854b0bed038601c80030046018c0328047012e01fc012856905e615b40fe821d047608cc050843b083e15fa050c54b0066069406f82ab0f5220ac41d882f0efa129c14784191fa500e6001802300c6019404b80390c12096c2b6804b120100e601280390192012425983e700962652024c529009100e60128529031e00e40d0843b096e01262e1825e80730f5c20f82111329008e01c825f0072025c01980a1009207a403f800301b6008c12d85c1022a1534758804b155e167c16f842309422ee41d786d70d0e1f9a011c025009207a406d8023007239d404b8033014201fc29480030c0e063c04a80e10b8610ec7f9842308520eba070c4b7034215e427f40958a963da408a40398092025c03f8025012a00e407080df01ea00ac4078c3681eb00cc0d280f50a8e0294084c1d7056503d60d28139096e03d2070c039012a025c019807f004a069425981a101c211cc1a183d3022a04e407ac18b0bf103860128039012a01240f48097006601fc0d280db022a04e40e9854b205500e60118025000600e425981a1084608ac0c74039809207a4012852901be00e401585c7094212dc54382de8073037c02481e90072068421482df0b26128201cc023004a063406b804903d200e403f809705c6037c01984b70d16037c147896d0212194c73d81e901c230e401981a501ea075c296825481eb00cc2a684a3105102560118097006600942948003031a063c07a82430472025421183cb034212cc25b89290a9a00ba07ac023063e00940c78323009207a404b807f01ea045425b80af034103d601280db0ae203d401280df1f86029601981a501a61534026c2ab062d012601180970066009402481ff009a029411d823f031a063c2a582110796052c25984b712520b4c18b414b8342107c24580fd1c52052a024c0390046025c01988490efe1f5c137815101422094424825f0092032c42785bf0a9a216429a815882a31f5c242804980922bea06dc0250c2e00ac832857109662a1a052c0390046025c0198025034a07fc02681fb0f4e0c740e980a51f86142425585ec814b00940a4802b096e10ec4e185f68073008c04b803301e201fc0d287b50f761dc43d080390f5607fc2aa804d0f660a2c16c80a503f61e9c18e861b0f6e074c3e682f90f52187c283822d1e01029610e823b046608fc3d4893b14461f22026c2eb009607ea01cc7bb0ee2106c3d0803301e2013401c80a10f5212ac14680a481430694153804b03a500e63b887a1009a08a40f487bb083600cc07887b315fe12ac3d480391d5e0c7409c818f05961f2c03687b70c420284318815080730c7c11a82cb075a1edc1248bcc8047025c019807f004a06940908039027212dc0d080c900461ed43b887a10f660a2c16c80db03d208a40268aff09561ea41b681d303ae08d43e4831f0a5a1ebc31182ff1d1a114c06f855d0b7601ca06dc0970072032401980da8047025c01c80c9004a00cc03f802301b5052e09c80330bf2052c2b489030a95052e0198849108609bc28a40db804a12dc0d084090272048404b8529000e06940018fc3052217dc2d389210b9214b44e18597092e240c0e985710752119c3eb885b043a0f8410340c9804a12dc12f85bf1eca027e4908496804712dc0d08409027200cc078802310f221d43ed8787013e0a3c02680a5949a0292011c139024200cc06d80230fc601343c74023896e06840f482df083e10a414a840901e208c425780c900461852064c2d702421dd43cd87930192188c61c842102961e6427484f91d46059206dc2d7052a00cc0d2815304622bfc01380230efa1dd40e980c9043a036a0a9c2d7052a069444687e30f1e032411480db94b630e45c0826d1d1900e60908097006601fc0d2815302f207ac06981d704860c74153852d03f6082c06d88c30f7622343f1878f10f201340648c3900722e0206dc07f012e04840a9817903d600cc06982a704860c740fd820b01b61f2c3ce87fb036e221c11489e881b701fc04b80330242054c0bc81eb01a60a2415381a503ae14b4121831d03f6082c118822704c209a43d9829101b616ac3e64261834a008c3ba8787019230e412acc35007309c4139803884631ed43c487dd10ea0324305422792ee2ce4256862101e208943b887a108360292112c27104e6397a105c033109212141378b1a83d700cc078883d105620bc3d4877d0faa188414e80230836029441281eb03fd)) (q (ReplayFast.packedGroup 6 0x1fc047842f06b2147401680850e322a742bf407f80aa063c011802f004a01fc0d0842f06b200b4042c4dd092d01fe023802f005a015401180250006147424f84b3096e12e425a8eb1010a048426e81371312035c043807f00d2400411e801b069a068c06f8291134a15fc05085550b3e14b405481070f7a1f2c3d087b30f82172c3dd40a98ca6196473d875902c61f6c3fd8a2b0fd902864d280df030e041c3298e7b0dc6058c3f187e70e561fb203fc025005e00b404284dd1312011c011805f005a021409b8025097212cc25a8eb1005e038c28e83db0056097c06f855509ba048425b849f00aa008c06b80a107322a5c00d8187020e194c73d807e8143008c02a80870afe00be02a818f004a008c02a8425034200b426f8a5d092628a2016c055004600942948007000602140168425050a068425984b7089a02a452780a1092602ec1cc804b0a8e00ba054c025004601540168425011e068402e8a29130a124c52e40a1804a008c02a802d084a023c05880a1034212e41a684b70966021429480070006293c0aa849305d20c2c20382a70a0a171c30e40a1804a008c02a802d084a023c0d084b3010a001c294844d097212dc24f8285062a06940018607045e170c514857d0616012424980df080e15dc1d8850500be027c0f089b70eee13441068beb0e422fa204fc8bb11ce281c43f88e90a5e13f2047c1a10972023a016c023005a04bc0d04097861e232a016c02300aa02140168087004a001c001822f149e03b406b85290c0e048428e849f096612dc25a84911d62012406f857f07321c64122801b069a011c18581d10512167c2aa81870332042c3298e7b0dc601fc02f89a5013e058c3f1872b0fcd01fe02480df0a52170c4028a0702c21fb2016c003076602140118025052200b4215805d034210ec36084b51d6100b602a81910046021c0128f4d0bfe0214090807f0a5202842188399048a15a40d0843b069a00b453b8341012e127c25b82a701e2171c05487af0f961edc3d587b30f82087c3108a7900ed02a629485c70332201404f40a180aa008c043857e811f02e405b82410699021e0d2892a810b063c02ac023004a000c04380850142147425a8315011e17f41d98055152e15fa02ac025014202f425c84b51fe2023c25b84b30a5201542a6812501a6171c18e8a890c39027e46588d711ca103c47440558046021c001808f0bfa0ecc2ff8025014212e425a80bd1fe2147418a84b70966127c0d281d7013e20f441788330f5220d44168831107218840cc8335074201546f182c31ba1027e0d28025014212e425a80bd1fe2075c03f8023010e0214054808f0bfe17f449483590a3a0c5425b84b305a60aac12f82ef20d607f432f859f013e05bc0c484fb0206042204fc93b013d023e01280a1096614a425b85c3097212d405e8ff11252008c04383590192034c2a6808e8193009405084b30a5212dc2e1825f019212e425a80bd1fe224a428e8315093e01fc0d2831d05120acc0eb852d022a06240b782cb0a36155a08ac0250142008c49480871311032601280a1096612dc01180bd015212e425a8ff100fe069402480c9033e07f41598a8903ad032601280a1097202f40118003010e12d47f8851d02860ebc494852905ca181c2708189131102f601280a109721474011808500fe02f483c833703fe08f41a6831d151226a205ec025014212cc29484b7017a170c25a851d062a12e401180870006032412f817f01be0bdc61b860507661b042ba880f20ce212442788590fae172c42140c9804a02842598529096e02f42e18929096a147418a84b9093e01fc0d281150092032408b87ab108a216c42788590fae210c14785ab136e09cc3164117804a028425984b50a3a0c5449484b7017a12e408a804901be30dc24f8023010a021c001880f0ae215d41cd86c100360ecc0718605031a035c02480df0a52170c1d681070ca61aac3ff880510fe1cc44754115845e05c2064c049022902f601280a10046021c25c84b3017a032408b82f505de045606f8c38821b0bcc19b40c9817a009405084b70966043406440f18f6a066427540c9817a008c04380030bfa0ecc2ff8025014224a425a851d062a12e425b84b3010a01fc29485c702fe259c06f8291031a035c2bf839b0ad2095c082852d01e209cc44e87b510ea224c2d68732817b008c01280a1096a147418a8087000617f41d986c10bfe24a425c84b70966127c042807f0a520c8c18e8289017a0cdc00d834d054e171c0bf810501be0a444d38c39031a0a5c4b380d703c20eb408386531cf6032413980f1986631ec26a8c7e81931f7433a888a8143008c0d0842f085602ac056834314c5027e1d68536812f001c001819f061605f40aa4023804a025c01180ed0266009425c80350231008e04b80250046028417680f1013e04e425b80c90342063c057819e81e30bb40b7825f0b8208ba04fc0971d62069401980a1024a075c291807f004a027c49489210a062ce204fc097004a027c04b8eb1034a00cc050812503ae148c0788115167104962ee86c8822b008c05082ed012e01fc12c81a50066075c24f851d06460a242cf81090f5220ac41e8905044a2d5a084c1a50556123400b8b6881e3076405040e1834a2ddc5bc827316f902860118097006601fc0128529034a028417a80e101e2) (q (ReplayFast.packedGroup 6 0x10142368805046e1482027c023004a12cc027807d9eca05ba023c039064601dc01180070a3a01cc38580ec8073009401c84b9008e0c740d0811f00e700d418180ad03b5011e0cf80390196009425c8921004614a40038003051204e408781a1092e011c2398073087e0d0c30383d514ae0b2a023c00700060ea401780230a5211347b2816f059617f406e807d086210a42bc804680fb3ac42a68509056e10240d28003081602c42b2857100fa044c03482ab138e1f4c2c684330d3e1bbc3a082d1057e1ae206ec54d0006108c20f842501620b7c0348bb68197009425c80ec807301dc003802301ee00940658eb101da12dc01c8359091e10142be857708d900e603b80dd033e0094011800701ee03b402782e705ea12dc2a680370a3a032c758802f034a12747b280390a123cf42ba859f02260aac27d839302061eea076c0b70049037609c82b28197009425980b79242126a03bc02507de1b7c01b80b7096611cc1a181a1085610a403b40b7804a1b7c01b83ef0a9a3ac405b88290f52253c41a40b7804a1b7c05b81a505560b4c06f8f6502de0c7414040b7834a24842498286816b0d0c40240b3800e03dc404887510fe1ecc06c845a810b097c43d888f01ba234a02fc4d100be0212027c007097203dc027406f900601bc3bf405f90c621c4297886e80b716142ba404f896612e412f80df096e06941a6854d055602f44154047800601a404c805505be2dd2017c025005e011c026c4b512810126405889100ea217a023c04d005e017c11e80250686013c02480b5016e095c01b831d054e07f402381491321011e0038023016e013c01b804904ae0a8407b802f054e0a24026805b00be02cc00d81e9034a037c0d0849f008e02f64f78c38808f011c49a888f0f6a21d427982d91ded02de026802f009e02cc01284b9034102d601280a9827240aa024c04d005e013c05980250092032c2a34049809a00bc02780a7016e00940598569034212dc25c805b0966012406f805f134a127c296801b008e008c54487810f8a0b342bb80a910fa202443d88890a020b52054c343016a02a461d40b58f761f8c10188ba81531a6c0b486630cce19b431780a9102e21a446b88a700ea140409189ce81530cd405e404f834a02a40eb8903009e0c7409c89e10f0102a6026802f015202dc0558025016a1534065c4b7034102d6026802f015202dc055805f0686016c01280b50faa20bc41880ed034212cc25b84b9106a02c43d480cb066a31ca076c579015102d605b8579009a00bc055805b00be00940d281a1096612e415580df04be38a432f40a9805e02d4026802f00b6017c0118025034a000c23d8099034212cc25b84b90152153407682ab01be012412f865f0ad238a2076c3430faa20d43d4882f1062032c19a8c7316460da42028c6e817b28ac46940b5847a0e6405d84250afd013e0d281d7120604e42a3402f8046000c01782050122009402784b5097200cc25b80a90a9a148c05a80bd016215dc064c055162102f65af820d163102d6012804f097212d401980a90a4612dc2a68023000600bc1028091034a2d5c58980550aee02c62468904805f009402784b5097200cc25b8023000602a401780bd016202d4246857b012602da05ec025009e12e425a80330152148c25b854d168500be012804f096a12dc25c803301521534011800307ca024c05b882708f202d401740b7834a057a05ac86310e214d441340b19066209c2bd8904815312d425b81a503ae240c5448547063a1e02042c86f0f0621940d4858f1e5e088a027c04f05e615a40268023034a000c032815f0afe00b40d0841f1fc101962308092809f013400181a1009e10a44cb806505e2164c0fe404f8342008c0d28003009e107c042404f8046000c026804f00ca0bc40fe823304760c8c0d08025000e06942bf83f9016a0a0403fc70b0935013e1f3856e809b008c0d2800303fe013c2b5856d009a01fc0d0848b010b024c0d8407f809a013c0ff80850ad6009425c8033096e01da026c23d066e01fc3bd82eb0099021619f802480ff24e40274077834a151c0eb83170a46049a026c1ff009e15ac01281a50a3a12cc25b84b9096a151c06f807720f2075c026407784ae00cc18e8336809f07fc0118003009e15a411f867f0f4e1dec18e82eb0af201dc38c8577013101de2948607000601dc2bb83ae80ef008c0018091000e053401281a51fe600ac7e182810b2616440d089a9097212d4524853080ab11e440a879300de219a027c1ff0ade0bcc0868025009e068425b84b9096a05cc07e404f83fe38a42b782f303f6290c11d821d00460dbc001810d012215540f484090a3a01541b0817100fe021402780a1015201dc3bc879b0f0e065417e8623016d01de01184790aaa00940cd807705fa01bc3ec885d10de219c16c8293050a114c299886280ef008c0128821101220543118285029601dc52f880a815302c40cd80a91042201c404862305f602de14982cf1cee162a058c77902461dd2054c1230d590286406878b00de2182027c1ff0ade0bcc0b88361021a2fec5ba8c0117fe0b0c3ef878b009e228a042c8010efa209c418883b105220b43ea806f059e048c279804f1fd901fe0128035050a15fa02ac1ff005a15ba017c209163100b60118007000617fc2fe8156804700bc011802500aa) (ReplayFast.packedGroup 6 0x2a41de80b11632004460a404d808e00e40178023004a000c1d7906500ae085c032805d034201342048061015a02ac1a1854b092e017c05480770bfa00b4037884b1026233c45181290ddd01de01c80250a523dcc303406f8a9600e401780230c8604e4205856500de156c359406f90062134424885510b2065428084ad0ed9017e1a18039005e419400183af0bfe017c18786b280c720941c9884880bf152c1a1852910620e4c220405d8006008c02b85790131015e02381a1007200bc83280030046069420480570afe382452c808704360a04033821d17fe2a9c401884d0efe215c42588450a02079c07083010ce20b7c0c2812102e1015e0018303085a10c402e404f808e00e40178023000608140278057013215fc0d080db060610b4218842900bb0d641a1806700a9015e0278205008e06840128285083e0d0c2128035005e000c033802308f600e406d83f900ab2ffc6018aa7180a2c441b28848809f08140238039005e008c01284750006068406d804907ca0a141fc84250846107c01a89c300ce01bc38a804f0a6e0d4c3658749166e0d0c29182b7056202c43588d6c809f008c017806f006a081401c8529041a077c4bb80a10a4617fc15885c321061712024c57f08620152023c023004a001c0d28003125e068402382350afa086c2768a7d00c20ab407b849a808f06840d280470afe22fc21684310146135a023c023004a068423d8039005e036c497800700060a142bb8425083e0fe40338343092e126c07b82ad008e067c02482df009e3aac250404f908a210403780e0809300e4173816d09ba190a023c02f0006019c18f8173063e001c011892f01ee00bc00180250072036c4dd82cb05be0c7c156800300ce14a412c811f039e40ac2e3843f032e2e7420884450fa204a43ef4039805e0094001803904be011c027804903420c8c120824300ee018c2bf8285083e0fd416f857306860c644c8887f10f61b5c3d84049808e012401c404f807208d402380498046009405b81a0808f011c12f80390046009400381a5096612e425a80df125e03dc02b8033048201242be821b1312029c7b2816c809300bc023825f004a12cc25c805f0046017402b801b007224bc06f84b51d62012402780b3059a01f202fc8430f560344427405d832a06643d24057800e008c01284b9007224bc07b804704be12cc06f84b5096e069406981d7063a151c0b785771eca2622027c039125e009425c84b704be008c024880910ea221c3d9885d06020364310821f02b901260038023004a12e401c892f01ee011c12f84b301be12d425b849f0a3a00bc0018515006601241d4848f1eca05b428c8a0900ba015c52e804f0f6a1f343e087bd0d6e1eba027c0d1102e224c45d88d710d223ac18080d9081a01d4128898a8093090412f80df034a262424e8577080a151c05c81d500ba0c742b9861d1032157418780d11195011e0248039005e008c0128007034a000c497807b00be011c191831d055a0a9c05b80f70342013c259831502de00b47b28c370166262424e85770afa10142b8810517ce1c2440c4047804a01ec01c892f009200bc0118077096612e425a80d304be029400d8257033e151c16682f50af2015c0428c47008e24442d48886810b213c40b88930f8221a4180821f011101de00181a100ee166418f82350482121c2bf407b82723f0a02fc04905ce0b2c2ff80390ea605044978025005e008c2948007034a000c02f8323055a02dc07b81a1009e12cc18a844d0166262424e8577067215c41ed8819016a025a02fc025007214a4003830b046a0904121857f050a034c01984b90342248420f84970686264422640498072008c0128529000e0694001804900f6181402f892f029e12cc25b84b501ee0b2c22680a5063a262426581d480f7009425c805f807200bc011802500be0682024c0070006008c01c81b9005e00940d2892f00be068424f84b3096e12e425a8eb101ee097c05280af0092151c07a81d7013602f41f2857d010a2f9c03d83a9091e101a03dc10500f630da042c31d04be3ac40038003029a282420186c10ae61874042809e817b069401c8025004600bc02f81a1096e12d4024854703ae12e400384b3014a097c49780f501ee02bc758849f0006053429489890afe0ea4226821b0bfa3fc42b8809f0d820216042830f089e30c440487db024621da024c025004600bc01c805f0342001c49784b901ee000c0d285770af202645f380bd009102be01c802f004a14a400381a5033e075417b85470bfa15dc2268988814b0c8c12082430149017e0d28003081202dc18f83230b3202bc11a82411f8609e42bf806303ae0a1420f801b0ae60b7c30e805f16e6128403740b78a3a24bc00381a5000601dc15680f7009e02da03bc1a504f2075201cc25f0071015e30f862111fd013e14284b5009a0684049842d1d9100e60128039096a0a140178023034a000c0d0804d0812109c53e842d0ae615fc52c8e090c3a0a047e1804f089e204c425888f11a6234446a8831032a0c0416b85590d29013e40488430f0e221443e887b00e2015a023c5af122100e6011802500ee00e418f80470196091401a81a1062a12cc25c804f0a46145405940cb808e00e418f8077004600940d08315096612e402780b3096e00dc0038515004603dc012849d1312))))) (q (q (q (ReplayFast.packedGroup 6 0x52c69681658d8601ea0b1c55103e238720b0c0151755057e5f78bb482bb2fb45d6415b96ea05660098be6819300fc0648373075d021e04386a9037502ee80087470175055619789b1024903ce079908e81b70f241e684db02aa000406d4155887640ea0a9c5510e510346249811101a10526200807b0702052201ac401006a0c9c1ab41518186144a0a5c3cf1faa26140e0834282933ffc4d8414388fe05060e1802a8217030408b408d9e8a386202fcfb5011a339c0858cf10656337c6708553016e33bc61689ed08ba16d4675805900bd042e7da810b19d104fe10981c68153008c7b580a91ea904ee0f482051d0d04e60da8ef9207104de1af80ec813b247c04e41359c9e114471683468007000c7864133800604ea098c0030e8504be00183ea8253000c2fd412780060c12092c0031c3d048e0018e10823f000c7a3411d80063b8208dc0031ddd04660018f0e822f000c72a400b8006002a046c08d19b90456001852a8227418c72581f5151d04367ac856313c1040e23f81028213000c7a0408d9f6a33c4046810b19d233ac19580b719de0424670410b8b4a041e0018e82811b33c467380b919d23384139808d19ca11fc670832b016e33bc7a98c2c811b041c0468b2f06ee401c0068b9c81f30ed407c4109807230b2083ccdf003233b2082c369055d040e1ec8fa081fb11647e740f983d232f207bcf59026207ca07ac47f06d214f435a40f39f6e19da078c0031e4503b64f085d70b9d03a623f8f3a81cf000c77e407b800601ea061c38b018503860098c2c81bf30b406ec013173900ce25f84bb0065036e1f183df08ca10f2049c003012603cc4d540d984e6391a069c3d90ac103460c780f88197120c0008e1b1d32382c1a983e501d103261fb81a08173000c28740b184ea02d201ac16b00861c04200904709a600d426f8fd501623b4405c40c3870e068205eca83155217bc1a140b993563d2c5e140b780063af205ac9870db902ce1af9006816310041e4835709260682057c467005502b61ff832706b102ae009800d163502a62a183b6814b15440f881e4814709ec7108a650ba902861ff8359057212d419c860305320eaa04fcbbb08b22eba04ec29906b1026e1bb8022812f246425b80fa812b11fc76d408f84a63102044c04501860ea2043c47f0d9d021624080e68103010404c407f87a2097203ec1c5036501ee1978fd880ef17642e84073801a2cf2030c061187901c65de8013189101be0098bac80d3004c5da40678a3e0392032c00f1671018e0078b3e80c3004c5d8405f801e2cba02ec3cf04b9015e1e7818280ab05dc4f5405181aa10e2027c003215101362e285c9097a3dc2025d06906f2007c18a404988b2110a023c37514a900e622e8080806b10040ad402f81ae282a016c5a5145d00961508328804710141ac4021817e03e2003c1cb0bd61522001c0390a52009401084b70966170c30c85c700060a9c12c4003800e008c0108025034a124c14384b9006a12dc29480390966171c2e1802f01b612d428e831500060ce420283db005a1464034808f0129008e0108025005e12dc25a854d0a5200e425985c701b61474025859e800f009401084b70a5200e425985c70b8612e40118007034a17f42d1849d01ee0a7c1404035807214a40128021096e12cc2e186190b8e12e40118047009201b401a804d069a0e642bf404d804a008c0108039096e14a425985c70b86186402382a70482067a01ac025004200e425b85290966171c2e18619009201b401a4049804a008c01780210072036c25b85290966171c2e18619008e12d428e84b90092177412c4049862a11d4024834d054e095a024c1a50006075c0248099040a40f420580b11ad206940eb835900c60d640d28d4f1686344c6928d4303de07b41b2881111721eec0ce850108ad01260d281d7073202c46054047896a12e425b81a50006024c019812503ae148c06480359c120962010c039005e008c01284750006013401a8021008e0ebc83281a1086210b403383590686013c02486b31192204c038879080931c5400183af009207c402b8d20809f200c42680710efd012600183af0e2a1b5c5d983ed1191011e5438021834200d4026806d008e00e40178023004a14a40d2800301b601247048a590436076c140804f084e0ebc033802107860df41c3838f056241340b982df1376012c16585c7087e065c02a8bb8804300d4026806d034a008c0248e0905020094003802104d601fa010c04f084e069401a804d00da008c0248e09050200e4012800700a20084388849880ab1bbc36b84110fcd008601a80250072013c2138051003e00bc001804d00da076c03383af034a008c0248e090502296406d80471d9a047408d817305be059c5dc82c709f600844c980d90ef101461cb833d2099013e0d28035009a01b401180491c120a040238025000e0d64039807e806b01340278047007200bc0128475050a068406d841f0686108c2a58425006a0f941fc83f500c6152c01a800300ce1c54028805480af153c53040558a9600d40018067034a20bc3be850b035602741b48bc880a30d0c1c988b500a21e3a026c047007200bc0128003009a0a140d080db084a107c033803506860fe41fe8054809b0134543804d008e00e4011802500060684213842b06b201cc2a58065092e) (ReplayFast.packedGroup 6 0x18d42a98a7281a3015405c81c1190204c405c8b8a813b07dc04e857480ab015406888ad0ebe0e0c100847507ca06ac07089d10aa6013c0868d268357034410083e500aa0e0c45680b9065a350405b810d0929034602a81ab01a2071419680b7057a18d42a98d2b1a0e34a46928039186d034609081c50d8603444b580b9009e18d42a98d1b0bee34ac6948d2520f6070a0e2c6350aa634720e1c5d9038506ae0de80b91ac2032c68881ab1a45070e23881e104be287202ac0b900aa1d7c23a820107ca0e0c53d84b713c2070c0e289d1057a01e464e41c5892a070e6a089d11a89015602a81c3057a408403c8c8e8387013c05c8d330172326405c8d651ace35840e185531a45070e13a807680ab013c05c8055027a379202ac1c10c6a154c65a84d500aa35246a18c030906193a02acc1700aa37ea0e0c0b91a8106f605c8d32837731a400b8de2836f09d471c83671f9506c6202827b1c761d2423b41ab8aa63ab2046c08d1c6506a600a8b9e834b3fac6cb41a380f6056a01ec03d0331066e354897883332fd469f4197a14234fa0cac0651871064661a82531a2d063e4d18c92830f2c440078be682cf2d340078c4c82cb0054340416393ae2c9a0accf8d1a91044e2c881128293088417d82cf0526061a06acca101aa327203ec19f042a01f209ac35f12dd03ce00c8c0c81ab006464740bd88ca02f200ec0c10039033e0a48c848197348c2a98d330196058c60440cb81963dfc23a8d671a66154c06582731e76013c6b240cb874e34cc6a68d670196348a066c1591ac5032e2a980cb1812059c7eb40cb84e600d40658e4900bd032e0b68031806a00c46ab80351a62065461f406b8e963b72018c03100d632040659023019a30ec6248c47003e012c13985d916361cbc1af8a44819b408c007819100962d2401c8b46819700c40358c8118823504051c00f00962d02035c03100d6028c0668c3d1892032c4f940cd806201ac05186c3019a033c0a480cb1a79033e018806b0146033406790931422059437a80d5211d033e018806b019e032e508847f0195033e0c78c051d6a347a066c6c31ff6352426a891d0269032e37a8edc81471b0c06b8271005e1274051801b016a30f46248c3b14221bd41388165049638f416780f30d96192c3a482a51ede174c14e84b11dd102d63248ef10872033449640a3834e035c143802f04e214b40eb8a01037a0aac59e8b490c922844812406b814632140188d6700d63ad4691406b8062359c1398c41002e35040098bb5001e2d0460480a71a46154c16180190d1a358c0f483d900d5028e01880d704e2310400b8d4100262ed40078b411a9a069c6b3849d050e122405a86491aca289423480a318120fb47ad820d1a45028e06182c0806300c469986c3187234b40258064806334cc697803113ce1b0c6968d3b08fe0dac68d40319a6634bc61c848101ae069c69d8287093a00c404a83ed0d963ebc32580cf054900c613d8c3900262eb40078b390902035c60080a30196029c0dc86f5139a00c484782a901aa284a0cac0352046357c01c8d5c83231b0c8118d490072351a0c7c0011aaa09cc0c68d1e80cf1b2c70d864b00cd04ee05389cd063a21cc09d899a831b135416186a50d2e18ac51940a38906028a0c5c4d50269061e34e820e830b28c4160416d808205b20c0cde902622f620bccdc902622f320bbca1706c2415a043c32b010d05c62a980da81f30fb42c8820d0aa639f434486d903c603e41d1416d8656002a024c47f0091036e7758094807b00f406d4167872a19f20b2c24b157500762d287eb003a11940d041598a9e1b6a09ed0211b8d03861c18f8881b70cb40054035825e00d2056c5a509b6000481883b301b6111c1428eb0806b00d4070813d006a05640708165058602b403f8d631ace154471f413d827a33a20b2c0351a65058e06c8d6682b300d469140e1806a02b40a583a6815b057c01ac035027a0564056803503060f3c07183e501c234746018d2d041a06046a44159815a00d40c183cf02ee03860b280ac806b02b401a80e102b201746714159815a0cbc0b680e1815a052c01a8fb481bf070428940ad815a04f401a80de815b02b401a8a4b01c22dd45ce820d01c60f945d68181177903860ac815b01c2060c1e680e307ca011452580ad065e08340b3818102c6060c1e68d7082cf34dc28680870d1227d464840e1806a03820a8c0151a7902b60ad80ad00c105263618e94819309cc3c24087817e002a01ac4350242054401a8087086a0cbc0628124810f10d40a88167006a03240a4808700860cbc00584cd0d8604444fd81b90fc23522043c121010e13320a4c43502a2017401a4087865e04940a486c31a7900d621a816702a2010c01a8a4b010e01c20adca4714e100d621a815100c2291c01a8a7082a305c40bc815b079e3f544c283e50992398c0a884e482b7056c0b38a4b1d6a01c20bfcbb9002631120bcc17102ce05e401f817f010e05946a4417f82ca34720bcc16714e605fc75a817882ff425c601417d9a8a00545dc41799a9200545de417182ce05c40b78eb502e505de0508d3c82e702846aa4171814230120b7c0a11a3d059e0b38d3302ba05bc02e8d2c82df0cbc0b6c6c3024905ae3948d3a82ab100c0aa40ab81562bfc0078b7e82d3149472886cd08fe1d9a0b3c15d1a66)) (q (ReplayFast.packedGroup 6 0x347c02d8d1d02de00f4339405b9a3e012c0cc4053891202c2020c55f000900be095909a800b02a40178d33000a00bc09582191a46355c2a98ead00d633a2017c005005e34bc68d8009204604ac3618de704ca08646988d391a7634b42a9804101d234d4094903907b2014a017c00500b6347c6f38265204604ac0008d4b1aa606348498c3d005e3d4a02dd0231bce099402d8d291a5611fc7a98c3680b7408c6f382650256000402d808101160b0c0c6824f1dea04ca045c2190256017c035c0bf1f2d016e36181f31d5a017c02d85b31f9e352202dc0bf01aa12043948d731ea63122026ce2b1ca224c426a8fa8804b12042928fa30d9a0512005c19b0df900160058d330016348c005909b1aae154c6f382651ace00646b181cb043227fc7aa8de70b42045430b8025000a04fc048809904820c840358577009a41c482b400b80b6002c84d8d2f1a3634c42a9808b1a5a03bc69c80fd1a7503be6988d1b0aa600ac22881c2811734c46f38265022e042469c8d3b01d234d402c80538116014c02f405b8016426c6988d1b008334dc00c8d3a8017426c00580ef0082017c10c8de71eaa09940dc8d4b004a347c6a982c30d2e093c1f286a3200615fc3928d4f0b0214e46aa404181de426c02082191eaa27fc09f805a81df002c84d80a79a96079468f405b81220904185814f029a01ac0ab816d014e1b043bd805a80d7164481c85fd0ae225142b740258b42285c30b80251cea15c42c8804c80a711fc03585d48017426c005808100a634946908de704ca34ac23f80ef00be135476e8e450dea0ad47798a171ede34a2077cf55043227fc04080531a5603d40778d25008205b4185813f1a3a05340488f83014e1b040f0877b20c903d669281b903ba2cdc2ca823b01ea415c69440539bce0994082813100be014c002832b031a34fc6af8d5903a23e0a029c2c3049e1a9c71586610d463bcc05b8125026613545b785530e3e04b423f80530d1904ce6af8d591aba11fc7b7413181de08644ff8de700820c2c098813f0122053405381330ef6161434c413f843207aa082cde704ca08644ff8f5503ba055c2ca823b00be15fc82b83e50d2e0412040cde704ca08644ff813f2006164481c83e5033e186c2b881f9010205dc02f81050d2e34ac3c28d28820b357c3c28d5c8017379c132909b00163484693854f1c7634ac014c74903d9008623f8fcf1c7216b479c400ba13607bc0f9800b020a0084756805e804303bc10c89ff0656149c0028f971bce09947aa830b03e206247ae813103fe02440a683fd099217f40148a671d82008402684b308ea2014722886b03be2142082c2191bce09944ff8f5502ae041402f400b83e608647cb8de704ca002c08e803b00be0b0c12786a70cc238ac34681d509aa2dbc1d2812d08fe014e0298bbc83e7154c742410583ba090c2bf83e50d2e356c2a8810483df086484d903903de13320f8c21913fe1aba0f7c2192072045c0f7800d17662ef400c8bb883df2cfc1848b4883db11fc2ea41eb83123e5a0f4c0550999075e025819482f3093472986a708a238ac0bc414588a2424475840b5890202d2095c2191bce051c201812b028a3e72065cdcb019637620d9c1d71a65022e10c80819f2e062402080810122022c0d941579eaa086402089e51f2e09047cd414f82ae3afc0a741e78032359a079c0f31821035606a8c9683cb355400c8d5083c729fc0edc05d015907665f38c0f181601e460841d78196355a0eacd21176607c46ad40639a9630fc02a806283a7063c244808283a3114422c802b1ab9073e0098b948397359478d8c40838f34743618d22838b1af469341c39f9e34ea0e0c5530db506f6195811d01a5041659f8d5f020a35620ddc3cd017a4022063c47f079a031a043c045010d019e13889a10902019a0d8c7490b9d031e063834706be1144183835081c303846a141ab9a6200d46844199966e003c61b4193832634720c0c00d176105e637b83a4823f047c02f41318dd20a0a08fc11f015503c60788b40824f02dc6b240cb817231041cf80cb13a903c60078c40815327f40544055809603c402a803d01a31b0c696405580aa034402f40f1807a06f203cc45d00f100f602580550196339c05c8d3f190200f2019c033024d032e025805501e2032a001c00300bd032e68e81310196154c6a4832d01b2300c0d8811d192504c602a805e8197032c0988179002a0cb405c8c8100061a020bcc05501961c8a098cd0b0197015406580f180be02e4640832d0006291a070c015176d032e05c8fdd1a3a154c6a48d431332032c6a340d1865a000c0ad40cb900a30ec03cc2530b690156025807900aa06ea04ecc3f00262eca03cc0d100f2015469f80f1013a032c07086a71abe394475a8f331f4e301a078c13101e1027602a8d2080f3034406580551a7e01e46908551192e0274687413d87d2093204eca3f12d6356c03e861b013a0662098c5a11bbd034602a80b9065a04c409e8c810e4e18a4068413d80aa34fa098c0551a423ab468740e180aa34844bc8c3e81a334840cc82c30d22049460340cb8172355c02ac04b00a9024e0658d6080ab01540688093027a18d436183490aa60382049c05501a2048405c8de5002a3dfc20280b9065a0d240c08bd90002029c04940e1802a05e2068c0d100aa02e40e28c810262) (ReplayFast.packedGroup 6 0x8400a854f0aa600d46938ddf00aa346c8038b37022634ac1af81bf1a49005600a8035004301540554015806a015400a811b0316017a00ac7271cd606540cc8a2102c5001e05c8003000e008468885a1006a355c1f681070029008601483ed0042001c00181091a16346435e847f02823452014c0070042000c06a8d0e8043001c01083ed00661b6c014802b08a23ebc23f83ed1a9234ac7d680f91ad900a61f680db005100ce1cf8553010e050c69540299a921af46b84021806a34c401a8d211abe09cc7eb80290cf5001e05c80030042001c68880351aae0fb400acd41092a00d46ab80330125001e003800300421152003c021006a016404780070aa6377c0248d2a800f001c1f6808700ee036c35e8d48800f001c00a80f91a5501de6b88d45009235ba00ac3ed01b600546a44059806a008469f8045806a2fca010c0b90006008468880351aae024c066803381f2348a010c0030042341c68c803302e2343a019c0c702a63452010c033006a008469886db0aa6021c0818d2a807f154c68d4033806a0084698807108fe025436586f91a723e0461c402180420fb401a80330db5008601080351a4208346af847f04e603640ce80b303e500ce2a98ddf019234aa010c02107da00fc0098032807f2eec0648bbc8067311c0648c48804300d404e4007800e036c1578d3f06c63562003c525010238ea001c55f000e2af40018007180200846988d1b0aa634cc06d8d3a8043001c0a5815c800f001c131855f000e30245ff8c03006601640108c0a8067001c0c34021800e00846038553000604246078c111f9e39b40588f628043001c4cf855f000e30245ff8109004201dc055402180b2029c606855103b100567d68d6c800f157c01083a70066000c0108015007e005c61f800307da020c3398a73000e071201fc003004200cc04f8015807e0aec19786c3002a011484c40158d862b2c3398017002a01ec03e808d185a2ee41618551027100fe5658d41007e338c07183e51a9211fc4028fae807f2b2c197803f011a04542c880a914c500fe68e82c31a8a154409c8a63007e05a40ac40338042000c01980bb1e92000c01080330176030c0678a6d2115033e6ab81d11f06357a061c0030176005c0438fad07da30fa05dcd41013f34fc047cd1d0aa6036c6a44033804200cc0478f0b02b5023e001832f016e00840478017013e35846b28b8b06c601ec721817b1acd027e00a86c300f6038404f8f831779023e001832f006602dc0108d41011e352479a83e51eea056a047c6cb1c6200846718d1d1a8e25e461d4033865e008400183490066048407183e50346056c08c80cf204611c4402825f04ce12740e98a1b1366023a019c0bb004201f4019801701f902ee010807d0aa235146b186c300f605f203ec1c71a3a01ec0b040339d5a338a010c02100b2000c08480330172029c05d896b00fa186c06181f707b215d2061c021000600cc053809d0382292a05dc0bb07da07046958d291a4a28b464740bb9aae35746ac8d5f192e3b7c7db817a8067157c01080590006042401980871cda3bcc05d86db1aba356406f8d5e817703bc691408783e603d4690403380420cac0a580bb008a038c04383f51f2e030c4fb80328177008402c80030296042407b80bb0026292c07ecead185903de525855102fd00862af802081eb07cc2a78d268043008407840ef9aae079c6b14021800602ac03b802107b2401c4b2835f1abe28f46954021800602ac03b832b0042046402f80f701ea003c07740f79a4207cc7564021800602ac03b802107b20d1c4b284511abe32841f689b28043000c08480ab00ee008400180f5001e318439484e481eb2d145a48019166d00866908d5d1abe325c0f98275004101de1e7803f0fee060c03b40838aa6020a003c0070119020e06d808281df318436d40a78fd6029a05dc0bb01de3ab45d340ef9c763ab43a48ba117462e9406fc47f1f5502ee5e78bd717a22f5423f8e3b0bb206c2053caa5034100ce0198eb081031b343a4847f026e19da03bc0bb12fe4002039c0a100a9000e0018d2f00e6028404040738006075c697405b923e294a001c00300b601ae0848ac080b7000c02d855f1a99016e001805b00d6352c05380731a7a01dc339808d839a03dc0da40779aa6353c6aa84590aa616d4046824900ed01ce21a8d5301be353c02c8b3d00e6060206fcd550aa61c7438d808b187902c62288437026a3ac2053c00300d6029a003c591000e07dc82b4073a00e0f641c4809080d7000c02d80b10abe35343618d3d00d601cc0848d5280e72ec46aa800100e60efc0568d4f1aa235342a88e2f1d6e0b0c84940b180b6000c05880d5865e02da058c07b1762054405880739762016403940b197620cbc6a79099008a339416180b1151a3542058cd53079a0d1c0b984510bb21fcc09e40a98a0a0f44300856e807b0f340c140038006028401e80b919022ad402d80030142144481180b9036600f405480b10d1e017c05f80d50a763de40b18eb709c903565a18b49168e3adc59340b19ab235746af8eb71d5a3a02054c55300c502462378346800702e405081b300b60244050803d065a298c0cb868f0005024605c8091014206ca048c05b00960284031868f023d022e1298f26810301546b5405b80b6346a035c0011faa0f3c06f83b080b7))) (q (q (ReplayFast.packedGroup 6 0x14200ec0b9007a0074084803b00a6355c61f8d5d1abe1174129898c80a7007400380b9021200ec029832b023a01ec4ab8c471892015c0818c4300da02aa03dc059002632840818b9480a70424049806d01e100ee1a4803b1a35007601080b9003a04240368f90803b042468b801d0e36342400380291a2634640458053024228ec0b64079890200fa029c48900a501de0018d8880cb11d401f400380060192026c003009901be00180788077000c01d406b800605e2031c0031ec5016e00181b680af000c0744053800625f2028c0031e35011e0018eb6807f000c7d1402580060092016c02d024900e60018e4c805b00b4001803f000e011c1988005065a0cbc028810f02220a0402984970072355c6a58d5f08fe09cc44b403983120cbc02f805706620cac19680391a7a35246a082c309aa395a02bc32f00be0cc419d82ba80a70cc4004832d092e03fa028c331000a00244fd8ff1209e03ec1408009021e0a8407d404f80063f22024c0031ec1011e1988005065a12741438049008e01241988005050e3264198832d093a325423f893f112d01266508331000a0a1c196849d009e01246aa404f8662359a024c4810a82225a023c331065a09ec44b848909063532022c02f0087000c01fc0651a3500b6198800506561152015c0031cd90076001871c8023000c292400b886a0012001c021003a000c00581bb0055002e00580111f710076008800b001e0072008c00b0036001c001801100fe010c201901714c500460088c3f0aa600e461c402b80060424024401d98a6154c6254011801e002a001c003003a1544043800b00220034016802b1b3500b601a808680570c945e540038006021a00ec02b010e00b42af8035003900ae043803500810076037800b807e002c01a8087003a00bc2a98b3f0172355c02284510056377c7b384591a7d011601a802f0aa6021c05c8d5700aa02040358046803b002c01a801d007e00bc2a9808100aa2cfa01fc03f00150076005801d007f069c01f81aa803b002c03e8035010e00bc2a98b3f008a34fc61f8d5f00a2355c00e80af192e014c6ef4045805e154c022402f806a00e46904003805e000a005c021009e154c2a8800b16a636c405c8dad1b6a015c23f805a80af015c08481a480af36d46d68db300ae36bc0318d970096362c6d080771fa2314a03bcdb51b5a1bcc38d808b18a5018e6d9831300b701546d0405780ae36cc6da8dad00aa01b46d08d971e66116436186f51de6016c4f0810d0bae3cb404b40579b6636d46d68cab00ae01540368da11b2e2bbc0318a6e80af36b46558db31b6a36bc2ec80551b160a1c6d0849d04ea0c4c5138d97068a17c2005c04f0aa2002c02b807b00ee2d540448b3080ef01dc0468089007a366203dcdb9011233e203bc07719ee136c28281a880ef02247858bc680af013c00580770aa2015c5a78b59007a2cc202bc04f0aa2002c03b807b0106366c02b8cf881073c2c046407b809e002c03b807b010602360538cf4810700f4019407b8aa2020a03bc6c300f60592005c07700161b0c047400b80ee013c2a8800b0107366c2a88dc30aa202846d3847f039202345e5400b865e02dc03b804f010636740508d951b3e361c627800b1fa1020e050804f0122020c6d44091879a01dc053896516b9020e1e680a116a21bec1a38da51b56362422885d9058604f41298c5080ef013c041812f0aa236645aa8db902120f346dd83470df636346de84511b6e0b0c2ec807718a9020e041808f81ce001a046c01318ad020e04180b916a9020e0038083028e048406b815509b62f1a041c0171cfd013e5a5804f0d0a35da027c04f1afa020c6bd854f1b02312c003812301a60232041c04f1afa00b60f1814b0059013e0258d790212360c0278d7b0a9e36046ba806d1afe36140418fd11895020e6c286f30e36022c625406d9ece0e344f084bd0219013e192808280830014683403980722a8c54f800700da34ac1398e3f1c723d847368e0b029206ba01cc39f011e347c02080550326013c6948007013630dc69580391a49023e04780b91a45023e048908b011e347403e81091a5230dc695845d00d5023e0478c3681230e7c043408f9a56014623f8a110d461bd40288aba809b38f482e86a7009a424a046c013177d020e5df8013189502062a980351a9501f601a8d250aa6356203bc253027901be0088d7680cb00ec61c80a100aa019201dc2bd007501ae23f908f061a018e37a835f1de603b201dc007007634b4697816b1a6500ee0318d2d03b600ec0ae406398720cc4092806e8077042c01d8c391a62019409185531c26385c2b0813b076a06e47ab8a031cdd016e1af830c80b309c405a402d815a02f40164049879a2a940484047923a357a00fc01f008e016a020c0b9019500ce0b28d0a8053001468840218082000a00ac39f00a900160028002800f001c00a80b918110056003899f000e00546028be70052304400980208053001c5ff800317fa00d40798c068043040c5ba4015800e267c003804b030d001e00a80b9000e0e9c6a680a3188100560018015000e343422a804b1f210056003801500d6028400a810903d1005600380151a5e347c10680351a96354c5608c3d00c203ac195845d12b6339408c8c950ec6355200ac015006a07a200ac035002a001c0314015806a) (ReplayFast.packedGroup 5 0x4c0048483001a00fc228805a8003005c000800f1a9e005c0088015001e11f200ac015001a004c13880488023012c0084015834e003c155800100e630f2008c01100121b0c370800100121b0c0398d3c8003008400c80150001006600a8454801f00640048013004a0064288800f0016343200cc00b08aa003e0078019002300243618c3a800300340098271003a06bc0d680110372081400980090902003413886c300021b343268351136a0214072835f07ca05d403a8101004e026401b8b14803b382c01540198032003c00486c31a7a01cc370400f801a002400e8013005e019c28880d7000e003c59e838d1ece0614030400f801e00be00e8511187a00240098481009d00761af8511003a3ac42288009002601e461e401d9d62144400980d70032276c0308185000d0066006800900b2004a006c0090026003400c801d0006373428880251b9100760068009086a00740028d8e803b004c004800b1aea0064288802500ed0036006801981a2002200ac013004a0022006c0090032005c00a800b1b12343c1a78bc1009600345a6400b8016002200ac009086a001400b8d89002e00540b34019804a004a00bc009086a00c2004c0b91a660024009802904e2310402881268027004c00e8ea9003a005c721401380320304009801d1882001c02e80688027007400c80c11882355c0038d23005e004c5da81bd03ce318a017c019018203c400ec01d003e00740f480a1003b0064060801d0082011400ec02f006a1b0c00e803b203e342461a80071a160b0c02e8a51028e2ea468a84c9014a3a2472c403b805e00d400e8d0f0d86407c6848d0b058613540358109032100d6001803b007a0b0c0218035204601346b98d5f04a61354035404d849638f2021c043006a30fa021c03d00060b0c26a8e57189100f600c89f10076006405f805f000e017406e403b8d86006405f8ce30d8600ec01a8d3e8077000c16186c309aa395c6a4402f8d8634f401d802f1a3e424c00e80771a961354161804d1aa900ee00e8d0c805f007401a8d0c803b006406080048033063c05c801d193a010c0d3803d007600bc64b80191941010e01d8043000a343a021c01d00860014657404380860014651404380320014658403d994a000c659401d81720074062403b8076001c610805d039d00ee01a8021143d00e626a803880471354031401d8046007405c80211a1200a46868d19186a04240898d1700de344a011c0430212001c00e803d0076311c6248c3d00aa008c0898b1b06be06fc621403b81720424003801d0076359c6b98d5508ba01947bf403b807a0074084803b1aa6015432e403b84e6)) (q (ReplayFast.packedGroup 3 0x8c68740138172003c6ab8d5f187e11fc1398f5302123572008c015001f003c00384cd0016291a007c4cf167600440034009833200241998017000d002668e80070012292a002c01300c1000e05c8003000a343405c8005001a000c00c8d1901720014687847f001e000401c805e8033000c05c80051b19000e001801900162cda00cc0031495003e010800e802f002c5394015800e00240554013800e002c4ed40118016056a007cfbb001600ca000c00102d9003600080e6801700040164009822e0006004800b00023462004c0010016003c00680090026011c68b85a10021003e0008009086a00140078d128023) (q (ReplayFast.packedGroup 1 0x2e400380110016057c0048349000e004400d8003001e003400a80130002017c161800b09aa395c03840158172001c007800d0002017c01080291a32) (ReplayFast.packedGroup 0 0x1e000400f80048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32131 : (runProg 6 (evenMask 217) (s32131,get4 s32131 0) p32131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h18 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h115 h119 h125 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have u63 := (R u127 Z3211 127)
  have u123 := (R u127 (R u125 (R u119 Z3248 119) 125) 127)
  have u111 := (R u127 (R u125 (R u119 Z3251 119) 125) 127)
  have u95 := (R u127 (R u125 (R u119 Z3252 119) 125) 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s32131 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4190,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5357,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2016,(R (R (R Z7084 u18 18) u82 82) u89 89),Z2016,Z2016⟩,⟨(R u125 Z3137 125),(R Z7815 u123 123),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨Z329,Z4446,Z329,Z329⟩,⟨(R (R (R Z1408 u89 89) u95 95) u123 123),(R Z6221 u74 74),(R (R (R Z1408 u89 89) u95 95) u123 123),(R (R (R Z1408 u89 89) u95 95) u123 123)⟩,⟨Z2204,(R Z7284 u74 74),Z2204,Z2204⟩,Z3509⟩,⟨⟨Z565,Z4733,Z565,Z565⟩,⟨(R u32 Z1578 32),Z6718,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R Z7441 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3710⟩,⟨⟨Z740,Z5097,Z740,Z740⟩,⟨Z1853,(R Z6904 u74 74),Z1853,Z1853⟩,⟨Z2840,(R Z7573 u85 85),Z2840,Z2840⟩,Z3992⟩⟩,⟨⟨⟨Z158,Z4238,Z158,Z158⟩,⟨(R u32 Z1206 32),Z5658,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),(R (R (R Z7174 u18 18) u74 74) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z377,Z4514,Z377,Z377⟩,⟨(R u96 Z1444 96),(R (R (R Z6354 u18 18) u82 82) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z7318 u18 18) u82 82) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3553⟩,⟨⟨Z618,Z4770,Z618,Z618⟩,⟨(R u96 Z1650 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7504 u18 18) u82 82) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3769⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5146,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1873,Z6939,Z1873,Z1873⟩,⟨(R u125 (R u113 Z2924 113) 125),Z7597,(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4314,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z5764,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2112,(R (R (R Z7208 u18 18) u74 74) u82 82),Z2112,Z2112⟩,Z3394⟩,⟨⟨(R u65 Z447 65),Z4574,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R (R Z6379 u18 18) u82 82),Z1480,Z1480⟩,⟨(R u112 Z2285 112),(R Z7346 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3620⟩,⟨⟨Z654,Z4915,Z654,Z654⟩,⟨(R Z1759 u114 114),(R (R Z6799 u18 18) u82 82),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2672,(R (R Z7524 u18 18) u82 82),Z2672,Z2672⟩,Z3832⟩,⟨⟨Z1014,Z5215,Z1014,Z1014⟩,⟨Z1934,(R Z6960 u89 89),Z1934,Z1934⟩,⟨Z2991,(R Z7621 u123 123),Z2991,Z2991⟩,Z4094⟩⟩,⟨⟨⟨Z293,Z4378,Z293,Z293⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6074,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2159,(R (R Z7233 u74 74) u85 85),Z2159,Z2159⟩,Z3447⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4644,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z6557,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R (R Z7400 u18 18) u82 82) u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3670⟩,⟨⟨Z692,Z5058,Z692,Z692⟩,⟨Z1820,(R Z6826 u85 85),Z1820,Z1820⟩,⟨(R Z2756 u50 50),(R (R Z7546 u18 18) u82 82),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3873⟩,⟨⟨Z1057,Z5260,Z1057,Z1057⟩,⟨(R Z1975 u110 110),Z7017,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3061,(R Z7688 u89 89),Z3061,Z3061⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4202,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,Z5441,Z1151,Z1151⟩,⟨Z2030,(R (R Z7088 u18 18) u82 82),Z2030,Z2030⟩,Z3158⟩,⟨⟨Z336,Z4462,Z336,Z336⟩,⟨Z1413,Z6257,Z1413,Z1413⟩,⟨Z2209,(R Z7296 u89 89),Z2209,Z2209⟩,Z3519⟩,⟨⟨Z588,Z4737,Z588,Z588⟩,⟨(R u32 Z1629 32),Z6723,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2459 48),(R (R (R Z7490 u18 18) u82 82) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3739⟩,⟨⟨Z761,Z5116,Z761,Z761⟩,⟨Z1858,(R Z6909 u74 74),Z1858,Z1858⟩,⟨(R Z2862 u55 55),(R Z7579 u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z4002⟩⟩,⟨⟨⟨Z184,Z4262,Z184,Z184⟩,⟨(R u32 Z1215 32),Z5709,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R Z7185 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3328⟩,⟨⟨Z382,Z4530,Z382,Z382⟩,⟨(R u96 Z1451 96),(R (R (R Z6359 u18 18) u82 82) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z7323,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3561⟩,⟨⟨Z634,Z4777,Z634,Z634⟩,⟨(R (R u96 (R Z1658 u95 95) 96) u128 128),(R Z6768 u89 89),(R (R u96 (R Z1658 u95 95) 96) u128 128),(R (R u96 (R Z1658 u95 95) 96) u128 128)⟩,⟨(R u113 Z2519 113),(R (R (R Z7509 u18 18) u82 82) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3793⟩,⟨⟨Z941,Z5163,Z941,Z941⟩,⟨Z1899,(R (R Z6946 u18 18) u82 82),Z1899,Z1899⟩,⟨Z2958,Z7602,Z2958,Z2958⟩,Z4058⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4330,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1255,Z5883,Z1255,Z1255⟩,⟨Z2131,(R (R (R (R Z7213 u18 18) u74 74) u82 82) u123 123),Z2131,Z2131⟩,Z3424⟩,⟨⟨Z471,Z4590,Z471,Z471⟩,⟨(R u125 Z1502 125),(R (R (R Z6393 u18 18) u82 82) u123 123),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2295,Z7356,Z2295,Z2295⟩,Z3645⟩,⟨⟨Z659,Z4924,Z659,Z659⟩,⟨Z1765,(R (R (R Z6804 u18 18) u82 82) u123 123),Z1765,Z1765⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z7529 u18 18) u82 82) u123 123),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3855⟩,⟨⟨Z1023,Z5225,Z1023,Z1023⟩,⟨Z1951,Z6965,Z1951,Z1951⟩,⟨(R Z2997 u114 114),(R (R Z7634 u85 85) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4106⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4394,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1364,(R (R Z6115 u18 18) u82 82),Z1364,Z1364⟩,⟨Z2176,(R (R Z7240 u74 74) u89 89),Z2176,Z2176⟩,Z3455⟩,⟨⟨Z541,Z4662,Z541,Z541⟩,⟨(R u96 Z1549 96),Z6578,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),(R (R Z7404 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3680⟩,⟨⟨Z697,Z5063,Z697,Z697⟩,⟨Z1828,Z6842,Z1828,Z1828⟩,⟨Z2775,(R (R Z7552 u18 18) u82 82),Z2775,Z2775⟩,Z3877⟩,⟨⟨Z1095,Z5264,Z1095,Z1095⟩,⟨Z1981,(R Z7043 u74 74),Z1981,Z1981⟩,⟨Z3092,(R Z7698 u89 89),Z3092,Z3092⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4214,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1173 u55 55),Z5537,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2039 48),(R (R (R Z7093 u18 18) u82 82) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3181 u61 61)⟩,⟨⟨(R Z347 u67 67),Z4482,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1420 32),Z6310,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2219,(R (R (R Z7309 u18 18) u82 82) u89 89),Z2219,Z2219⟩,Z3525⟩,⟨⟨Z600,Z4754,Z600,Z600⟩,⟨(R u32 Z1634 32),(R (R Z6734 u18 18) u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2464 48),(R (R Z7494 u18 18) u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3759⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z5133,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1864,(R Z6914 u74 74),Z1864,Z1864⟩,⟨(R u119 Z2867 119),(R Z7585 u89 89),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4014⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4278,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5720,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R Z7197 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3335⟩,⟨⟨Z391,Z4542,Z391,Z391⟩,⟨(R u96 Z1458 96),(R (R Z6365 u18 18) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z7330 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3595⟩,⟨⟨Z645,Z4854,Z645,Z645⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6780,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2646,(R (R (R Z7514 u18 18) u82 82) u89 89),Z2646,Z2646⟩,Z3813⟩,⟨⟨Z967,Z5183,Z967,Z967⟩,⟨(R Z1922 u117 117),(R (R Z6950 u18 18) u82 82),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7607,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4068⟩⟩,⟨⟨⟨Z263,Z4344,Z263,Z263⟩,⟨Z1307,Z5990,Z1307,Z1307⟩,⟨Z2136,(R Z7218 u74 74),Z2136,Z2136⟩,Z3432⟩,⟨⟨Z475,Z4606,Z475,Z475⟩,⟨(R u32 Z1521 32),(R Z6454 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,Z7364,Z2308,Z2308⟩,Z3654⟩,⟨⟨Z667,Z4932,Z667,Z667⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6809,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2688 49),(R (R Z7534 u18 18) u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3859⟩,⟨⟨Z1035,Z5236,Z1035,Z1035⟩,⟨Z1960,(R Z6976 u85 85),Z1960,Z1960⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R Z7644 u85 85),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,Z4122⟩⟩,⟨⟨⟨Z309,Z4410,Z309,Z309⟩,⟨Z1374,(R Z6162 u123 123),Z1374,Z1374⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7250 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3464⟩,⟨⟨Z550,Z4678,Z550,Z550⟩,⟨(R u96 Z1559 96),Z6641,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7409 u18 18) u82 82) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3688⟩,⟨⟨(R Z721 u110 110),Z5067,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1844,Z6869,Z1844,Z1844⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7559 u18 18) u82 82) u123 123),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3974⟩,⟨⟨Z1105,Z5272,Z1105,Z1105⟩,⟨(R Z2001 u55 55),(R (R Z7054 u18 18) u82 82),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7716 u89 89) u123 123),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z4228,(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R u119 Z1193 119),Z5606,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2047 48),Z7137,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u125 Z3191 125)⟩,⟨⟨(R Z352 u67 67),Z4494,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),(R (R Z6349 u18 18) u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z7313 u18 18) u82 82),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3534⟩,⟨⟨(R Z613 u74 74),Z4761,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1639 32),Z6742,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2469 48),(R (R (R Z7499 u18 18) u82 82) u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5141,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1868,Z6925,Z1868,Z1868⟩,⟨(R u119 Z2876 119),Z7590,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4030⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4294,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1236 96),Z5744,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R (R Z7204 u18 18) u74 74) u82 82) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3385⟩,⟨⟨Z403,Z4558,Z403,Z403⟩,⟨Z1472,(R (R Z6373 u18 18) u82 82),Z1472,Z1472⟩,⟨(R u112 Z2275 112),(R Z7336 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3616⟩,⟨⟨Z650,Z4910,Z650,Z650⟩,⟨(R u2 Z1727 2),(R (R (R Z6795 u18 18) u82 82) u89 89),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7519 u18 18) u82 82) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3828⟩,⟨⟨Z989,Z5208,Z989,Z989⟩,⟨Z1930,(R (R Z6954 u18 18) u82 82),Z1930,Z1930⟩,⟨Z2979,Z7613,Z2979,Z2979⟩,Z4080⟩⟩,⟨⟨⟨Z277,Z4358,Z277,Z277⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6018,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2144,(R Z7224 u74 74),Z2144,Z2144⟩,Z3437⟩,⟨⟨Z518,Z4626,Z518,Z518⟩,⟨(R u32 Z1531 32),Z6534,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u61 61),(R Z7381 u123 123),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3663⟩,⟨⟨Z676,Z5002,Z676,Z676⟩,⟨(R (R Z1814 u67 67) u115 115),Z6813,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2749,(R (R Z7540 u18 18) u82 82),Z2749,Z2749⟩,Z3863⟩,⟨⟨(R Z1039 u82 82),Z5248,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1969,(R Z6985 u89 89),Z1969,Z1969⟩,⟨Z3054,(R Z7660 u85 85),Z3054,Z3054⟩,Z4134⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4430,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1378,(R Z6193 u74 74),Z1378,Z1378⟩,⟨Z2197,(R Z7262 u74 74),Z2197,Z2197⟩,Z3501⟩,⟨⟨(R Z560 u67 67),Z4694,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6702 u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),Z7418,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3703⟩,⟨⟨Z736,Z5071,Z736,Z736⟩,⟨Z1848,(R Z6890 u89 89),Z1848,Z1848⟩,⟨(R u127 (R u119 Z2822 119) 127),(R Z7569 u85 85),(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩,Z3982⟩,⟨⟨Z1141,Z5293,Z1141,Z1141⟩,⟨(R u119 Z2009 119),Z7061,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z3104 u128 128),Z7735,(R Z3104 u128 128),(R Z3104 u128 128)⟩,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4194,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u82 82),Z5368,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u119 Z2019 119),(R (R Z7085 u18 18) u82 82),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u127 (R u125 Z3143 125) 127),(R Z7830 u123 123),(R u127 (R u125 Z3143 125) 127),(R u127 (R u125 Z3143 125) 127)⟩⟩,⟨⟨Z330,Z4450,Z330,Z330⟩,⟨(R (R (R Z1409 u89 89) u95 95) u123 123),(R (R Z6226 u74 74) u123 123),(R (R (R Z1409 u89 89) u95 95) u123 123),(R (R (R Z1409 u89 89) u95 95) u123 123)⟩,⟨Z2205,(R (R Z7290 u74 74) u123 123),Z2205,Z2205⟩,Z3510⟩,⟨⟨Z567,Z4734,Z567,Z567⟩,⟨(R u32 Z1580 32),(R Z6719 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2456 48),(R (R Z7442 u89 89) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3716⟩,⟨⟨Z747,Z5100,Z747,Z747⟩,⟨Z1854,(R (R Z6905 u74 74) u85 85),Z1854,Z1854⟩,⟨Z2852,(R Z7575 u85 85),Z2852,Z2852⟩,Z3994⟩⟩,⟨⟨⟨Z159,Z4242,Z159,Z159⟩,⟨(R u32 Z1209 32),Z5666,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R Z7175 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z378,Z4518,Z378,Z378⟩,⟨(R u96 Z1445 96),(R (R (R Z6355 u18 18) u82 82) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),(R Z7320 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3555⟩,⟨⟨Z621,Z4773,Z621,Z621⟩,⟨(R u96 Z1652 96),(R Z6754 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R (R Z7505 u18 18) u82 82) u85 85),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3771⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5152,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6940,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2927 113),Z7598,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z5797,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,(R (R (R Z7209 u18 18) u74 74) u82 82),Z2121,Z2121⟩,Z3395⟩,⟨⟨(R u65 Z450 65),Z4578,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1483,(R (R Z6381 u18 18) u82 82),Z1483,Z1483⟩,⟨(R u112 Z2286 112),(R Z7350 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3632⟩,⟨⟨Z656,Z4916,Z656,Z656⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6800 u18 18) u82 82),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2673,(R (R Z7525 u18 18) u82 82),Z2673,Z2673⟩,Z3842⟩,⟨⟨(R Z1015 u18 18),Z5216,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1943,Z6961,Z1943,Z1943⟩,⟨(R Z2993 u114 114),(R Z7625 u123 123),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4098⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4382,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1359 u74 74) u82 82),Z6090,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2162,(R (R Z7235 u74 74) u85 85),Z2162,Z2162⟩,Z3451⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4650,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z6558,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R (R Z7401 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3672⟩,⟨⟨Z693,Z5059,Z693,Z693⟩,⟨Z1821,(R Z6833 u89 89),Z1821,Z1821⟩,⟨(R Z2757 u50 50),(R (R Z7547 u18 18) u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3874⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5261,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1976 u110 110),Z7028,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3075,(R Z7689 u89 89),Z3075,Z3075⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4206,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1159,Z5459,Z1159,Z1159⟩,⟨(R u48 Z2032 48),(R (R Z7089 u18 18) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3176⟩,⟨⟨Z340,Z4470,Z340,Z340⟩,⟨(R u32 Z1414 32),(R (R Z6293 u18 18) u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2211,(R Z7305 u123 123),Z2211,Z2211⟩,Z3521⟩,⟨⟨Z590,Z4740,Z590,Z590⟩,⟨(R u32 Z1630 32),Z6725,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2460 48),(R (R Z7491 u18 18) u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3741⟩,⟨⟨(R Z771 u95 95),Z5120,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1859,(R Z6910 u74 74),Z1859,Z1859⟩,⟨(R Z2864 u55 55),(R Z7580 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4006⟩⟩,⟨⟨⟨Z185,Z4266,Z185,Z185⟩,⟨(R u32 Z1216 32),Z5710,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),(R (R Z7186 u74 74) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3329⟩,⟨⟨Z383,Z4534,Z383,Z383⟩,⟨(R u96 Z1452 96),(R (R Z6361 u18 18) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z7324,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3564⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4778,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6770,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R Z7510 u18 18) u82 82) u85 85) u123 123),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3794⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5167,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1918 u117 117),(R (R (R Z6947 u18 18) u82 82) u85 85),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2959,(R Z7603 u123 123),Z2959,Z2959⟩,Z4062⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4334,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5943,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2133,(R (R Z7215 u74 74) u85 85),Z2133,Z2133⟩,Z3427⟩,⟨⟨Z472,Z4594,Z472,Z472⟩,⟨(R (R (R Z1513 u85 85) u89 89) u95 95),(R (R (R Z6394 u18 18) u82 82) u123 123),(R (R (R Z1513 u85 85) u89 89) u95 95),(R (R (R Z1513 u85 85) u89 89) u95 95)⟩,⟨Z2300,Z7359,Z2300,Z2300⟩,Z3647⟩,⟨⟨Z660,Z4926,Z660,Z660⟩,⟨Z1770,(R Z6806 u85 85),Z1770,Z1770⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7531 u18 18) u82 82),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3856⟩,⟨⟨Z1024,Z5226,Z1024,Z1024⟩,⟨Z1954,Z6966,Z1954,Z1954⟩,⟨(R Z2998 u114 114),(R (R Z7636 u85 85) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4110⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4396,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1369,Z6133,Z1369,Z1369⟩,⟨(R Z2183 u110 110),(R (R Z7241 u74 74) u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3456⟩,⟨⟨Z544,Z4666,Z544,Z544⟩,⟨(R u96 Z1556 96),Z6590,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),(R (R Z7405 u18 18) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3683⟩,⟨⟨Z705,Z5064,Z705,Z705⟩,⟨Z1830,Z6850,Z1830,Z1830⟩,⟨Z2776,(R (R Z7554 u18 18) u82 82),Z2776,Z2776⟩,Z3878⟩,⟨⟨Z1098,Z5265,Z1098,Z1098⟩,⟨Z1984,(R Z7046 u74 74),Z1984,Z1984⟩,⟨Z3093,(R Z7699 u89 89),Z3093,Z3093⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4218,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1180,Z5592,Z1180,Z1180⟩,⟨(R u48 Z2041 48),(R Z7109 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3182 u61 61)⟩,⟨⟨(R Z348 u67 67),Z4486,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1424 32),Z6313,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2224,(R (R Z7310 u18 18) u82 82),Z2224,Z2224⟩,Z3528⟩,⟨⟨Z601,Z4757,Z601,Z601⟩,⟨(R u32 Z1636 32),Z6735,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),(R (R Z7495 u18 18) u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3760⟩,⟨⟨Z777,Z5138,Z777,Z777⟩,⟨Z1865,(R (R Z6915 u74 74) u123 123),Z1865,Z1865⟩,⟨(R u119 Z2869 119),(R (R Z7586 u89 89) u123 123),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4018⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4282,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5727,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,(R (R Z7200 u74 74) u123 123),Z2079,Z2079⟩,Z3337⟩,⟨⟨Z392,Z4546,Z392,Z392⟩,⟨Z1463,(R (R Z6366 u18 18) u82 82),Z1463,Z1463⟩,⟨(R u112 Z2269 112),(R (R Z7332 u85 85) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3613⟩,⟨⟨Z646,Z4904,Z646,Z646⟩,⟨Z1712,Z6787,Z1712,Z1712⟩,⟨Z2647,(R (R (R Z7515 u18 18) u82 82) u89 89),Z2647,Z2647⟩,Z3823⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5184,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1923 u117 117),(R (R Z6951 u18 18) u82 82),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7609,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4070⟩⟩,⟨⟨⟨Z267,Z4346,Z267,Z267⟩,⟨Z1317,Z5994,Z1317,Z1317⟩,⟨Z2138,(R Z7219 u74 74),Z2138,Z2138⟩,Z3433⟩,⟨⟨Z478,Z4610,Z478,Z478⟩,⟨(R u32 Z1522 32),(R Z6466 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,Z7367,Z2310,Z2310⟩,Z3656⟩,⟨⟨Z668,Z4933,Z668,Z668⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6810,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2700 49),(R (R Z7536 u18 18) u82 82),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3860⟩,⟨⟨(R Z1036 u82 82),Z5240,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1962,(R Z6977 u85 85),Z1962,Z1962⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7645 u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4124⟩⟩,⟨⟨⟨Z310,Z4414,Z310,Z310⟩,⟨Z1375,(R Z6174 u74 74),Z1375,Z1375⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7251 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3465⟩,⟨⟨Z551,Z4682,Z551,Z551⟩,⟨(R u96 Z1560 96),Z6642,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),(R Z7412 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3697⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5068,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1845,(R Z6884 u74 74),Z1845,Z1845⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7564 u18 18) u82 82) u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3976⟩,⟨⟨Z1119,Z5280,Z1119,Z1119⟩,⟨(R Z2002 u55 55),(R Z7056 u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7718 u89 89),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨Z141,Z4230,Z141,Z141⟩,⟨(R (R Z1195 u85 85) u95 95),Z5632,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R u48 Z2048 48),Z7140,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 Z3193 125)⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨(R u32 Z1431 32),(R (R Z6350 u18 18) u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z7314 u18 18) u82 82),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3536⟩,⟨⟨(R Z614 u74 74),Z4762,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1642 32),(R (R (R Z6750 u18 18) u74 74) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7501 u18 18) u82 82) u85 85) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5143,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1869,(R Z6930 u123 123),Z1869,Z1869⟩,⟨Z2878,Z7592,Z2878,Z2878⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4298,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5745,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7205 u18 18) u74 74) u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3386⟩,⟨⟨Z404,Z4562,Z404,Z404⟩,⟨Z1474,(R (R Z6375 u18 18) u82 82),Z1474,Z1474⟩,⟨(R u112 Z2279 112),(R (R Z7341 u85 85) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3617⟩,⟨⟨Z651,Z4911,Z651,Z651⟩,⟨(R u2 Z1730 2),(R (R Z6796 u18 18) u82 82),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7520 u18 18) u82 82) u89 89) u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3829⟩,⟨⟨Z997,Z5211,Z997,Z997⟩,⟨Z1931,(R (R Z6956 u18 18) u82 82),Z1931,Z1931⟩,⟨Z2984,Z7615,Z2984,Z2984⟩,Z4082⟩⟩,⟨⟨⟨Z287,Z4362,Z287,Z287⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6035 u74 74),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2145,(R (R Z7225 u74 74) u123 123),Z2145,Z2145⟩,Z3439⟩,⟨⟨Z519,Z4634,Z519,Z519⟩,⟨(R u32 Z1532 32),Z6541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u125 Z2338 125),(R Z7395 u123 123),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3665⟩,⟨⟨Z677,Z5007,Z677,Z677⟩,⟨(R (R Z1815 u67 67) u115 115),Z6815,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2750,(R (R Z7541 u18 18) u82 82),Z2750,Z2750⟩,Z3864⟩,⟨⟨Z1040,Z5253,Z1040,Z1040⟩,⟨(R Z1971 u110 110),(R Z6987 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3055,(R Z7670 u85 85),Z3055,Z3055⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4434,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1380,(R Z6194 u74 74),Z1380,Z1380⟩,⟨Z2199,(R (R Z7270 u74 74) u123 123),Z2199,Z2199⟩,Z3503⟩,⟨⟨(R Z562 u67 67),Z4710,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1574 32),(R Z6714 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R Z7421 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3704⟩,⟨⟨Z737,Z5077,Z737,Z737⟩,⟨Z1850,Z6896,Z1850,Z1850⟩,⟨(R u119 Z2823 119),(R Z7570 u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3984⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5303,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2010,(R (R Z7068 u18 18) u82 82),Z2010,Z2010⟩,⟨(R u127 (R u125 Z3132 125) 127),(R Z7766 u123 123),(R u127 (R u125 Z3132 125) 127),(R u127 (R u125 Z3132 125) 127)⟩,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨(R u119 Z2022 119),(R (R Z7086 u18 18) u82 82),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u127 (R u125 Z3147 125) 127),(R Z7835 u123 123),(R u127 (R u125 Z3147 125) 127),(R u127 (R u125 Z3147 125) 127)⟩⟩,⟨⟨Z334,Z4454,Z334,Z334⟩,⟨(R (R Z1411 u95 95) u123 123),Z6243,(R (R Z1411 u95 95) u123 123),(R (R Z1411 u95 95) u123 123)⟩,⟨Z2206,(R (R Z7293 u18 18) u82 82),Z2206,Z2206⟩,Z3514⟩,⟨⟨Z586,Z4735,Z586,Z586⟩,⟨(R u32 Z1627 32),(R Z6720 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2457 48),Z7453,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3719⟩,⟨⟨Z748,Z5104,Z748,Z748⟩,⟨Z1856,(R (R Z6906 u74 74) u89 89),Z1856,Z1856⟩,⟨Z2853,(R (R Z7576 u85 85) u123 123),Z2853,Z2853⟩,Z3996⟩⟩,⟨⟨⟨Z160,Z4254,Z160,Z160⟩,⟨(R u32 Z1210 32),Z5687,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R Z7178 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3320⟩,⟨⟨Z379,Z4522,Z379,Z379⟩,⟨(R u96 Z1446 96),(R (R (R Z6357 u18 18) u82 82) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R Z7321 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3559⟩,⟨⟨Z622,Z4774,Z622,Z622⟩,⟨(R u96 Z1653 96),(R Z6755 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z7506 u18 18) u82 82) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5158,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6943,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u125 (R u113 Z2936 113) 125),Z7599,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1247 96),Z5800,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2128,(R (R (R Z7210 u18 18) u74 74) u82 82),Z2128,Z2128⟩,Z3397⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4582,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1489 u61 61),(R (R Z6389 u18 18) u82 82),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2287 112),Z7353,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3642⟩,⟨⟨Z657,Z4922,Z657,Z657⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6801 u18 18) u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2674,(R (R Z7526 u18 18) u82 82),Z2674,Z2674⟩,Z3852⟩,⟨⟨Z1021,Z5217,Z1021,Z1021⟩,⟨Z1948,Z6963,Z1948,Z1948⟩,⟨(R Z2994 u114 114),(R Z7630 u123 123),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4100⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4386,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1360,(R (R Z6113 u18 18) u82 82),Z1360,Z1360⟩,⟨Z2164,(R (R (R Z7236 u74 74) u85 85) u123 123),Z2164,Z2164⟩,Z3452⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4654,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z6569,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R (R Z7402 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3675⟩,⟨⟨Z694,Z5060,Z694,Z694⟩,⟨Z1822,(R (R Z6837 u89 89) u123 123),Z1822,Z1822⟩,⟨(R Z2759 u50 50),(R (R Z7549 u18 18) u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3875⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5262,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1977,(R Z7029 u123 123),Z1977,Z1977⟩,⟨Z3077,(R Z7690 u89 89),Z3077,Z3077⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4210,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1160,Z5464,Z1160,Z1160⟩,⟨(R u48 Z2035 48),(R (R Z7090 u18 18) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3179 u61 61)⟩,⟨⟨Z341,Z4474,Z341,Z341⟩,⟨(R u32 Z1418 32),(R (R Z6294 u18 18) u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2212,(R (R Z7307 u18 18) u82 82),Z2212,Z2212⟩,Z3522⟩,⟨⟨Z591,Z4749,Z591,Z591⟩,⟨(R u32 Z1632 32),Z6726,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2461 48),(R (R Z7492 u18 18) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3756⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z5122,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1860,(R Z6911 u74 74),Z1860,Z1860⟩,⟨(R Z2865 u55 55),(R Z7581 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4008⟩⟩,⟨⟨⟨Z186,Z4270,Z186,Z186⟩,⟨(R u32 Z1218 32),Z5712,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R (R (R Z7188 u18 18) u74 74) u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3331⟩,⟨⟨Z386,Z4536,Z386,Z386⟩,⟨(R u96 Z1456 96),(R (R Z6362 u18 18) u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z7325,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3589⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4779,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6777 u123 123),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R (R Z7512 u18 18) u82 82) u89 89),Z2628,Z2628⟩,Z3799⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5173,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1919,(R (R (R Z6948 u18 18) u82 82) u89 89),Z1919,Z1919⟩,⟨Z2962,Z7605,Z2962,Z2962⟩,Z4064⟩⟩,⟨⟨⟨Z261,Z4338,Z261,Z261⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5955,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2134,(R (R Z7216 u74 74) u89 89),Z2134,Z2134⟩,Z3428⟩,⟨⟨(R u2 Z473 2),Z4598,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1519,(R Z6405 u89 89),Z1519,Z1519⟩,⟨Z2304,(R Z7360 u123 123),Z2304,Z2304⟩,Z3649⟩,⟨⟨Z665,Z4928,Z665,Z665⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6807 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7532 u18 18) u82 82),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3857⟩,⟨⟨Z1025,Z5230,Z1025,Z1025⟩,⟨Z1956,(R (R Z6971 u85 85) u89 89),Z1956,Z1956⟩,⟨Z3009,(R (R Z7637 u85 85) u89 89),Z3009,Z3009⟩,Z4114⟩⟩,⟨⟨⟨Z300,Z4398,Z300,Z300⟩,⟨Z1371,Z6150,Z1371,Z1371⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z7245 u74 74) u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3460⟩,⟨⟨Z545,Z4668,Z545,Z545⟩,⟨(R u96 Z1557 96),(R Z6593 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R (R Z7406 u18 18) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3684⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5065,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1834,Z6860,Z1834,Z1834⟩,⟨Z2780,(R (R (R Z7555 u18 18) u82 82) u123 123),Z2780,Z2780⟩,Z3879⟩,⟨⟨Z1099,Z5266,Z1099,Z1099⟩,⟨Z1990,(R Z7050 u74 74),Z1990,Z1990⟩,⟨Z3094,(R Z7700 u89 89),Z3094,Z3094⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4222,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u119 Z1181 119),Z5598,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2044 48),Z7131,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3184⟩,⟨⟨(R Z349 u67 67),Z4490,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),Z6322,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,(R (R Z7311 u18 18) u82 82),Z2230,Z2230⟩,Z3531⟩,⟨⟨Z611,Z4758,Z611,Z611⟩,⟨(R u32 Z1637 32),Z6738,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2467 48),(R (R Z7496 u18 18) u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5139,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1866,(R (R Z6918 u18 18) u82 82),Z1866,Z1866⟩,⟨(R u119 Z2870 119),Z7588,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4022⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4286,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5733,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R (R (R Z7202 u18 18) u74 74) u82 82),Z2083,Z2083⟩,Z3339⟩,⟨⟨Z398,Z4554,Z398,Z398⟩,⟨Z1466,(R (R Z6367 u18 18) u82 82),Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z7333 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3614⟩,⟨⟨Z647,Z4906,Z647,Z647⟩,⟨Z1723,(R (R Z6793 u18 18) u82 82),Z1723,Z1723⟩,⟨Z2648,(R (R (R Z7516 u18 18) u82 82) u89 89),Z2648,Z2648⟩,Z3826⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5185,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1924,(R (R Z6952 u18 18) u82 82),Z1924,Z1924⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7610 u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4074⟩⟩,⟨⟨⟨Z275,Z4350,Z275,Z275⟩,⟨(R Z1329 u18 18),Z6002,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2140,(R Z7220 u74 74),Z2140,Z2140⟩,Z3434⟩,⟨⟨(R u2 Z479 2),Z4614,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1523 32),(R Z6497 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,(R Z7368 u123 123),Z2313,Z2313⟩,Z3658⟩,⟨⟨Z669,Z4945,Z669,Z669⟩,⟨Z1796,Z6811,Z1796,Z1796⟩,⟨Z2734,(R (R (R Z7537 u18 18) u82 82) u123 123),Z2734,Z2734⟩,Z3861⟩,⟨⟨(R Z1037 u82 82),Z5242,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1963,(R Z6979 u85 85),Z1963,Z1963⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R Z7649 u85 85),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z4126⟩⟩,⟨⟨⟨Z320,Z4422,Z320,Z320⟩,⟨Z1376,(R (R (R Z6177 u18 18) u74 74) u82 82),Z1376,Z1376⟩,⟨Z2189,(R Z7252 u74 74),Z2189,Z2189⟩,Z3467⟩,⟨⟨Z557,Z4686,Z557,Z557⟩,⟨(R u96 Z1561 96),(R Z6665 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z7413,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3699⟩,⟨⟨Z724,Z5069,Z724,Z724⟩,⟨Z1846,(R (R Z6887 u18 18) u82 82),Z1846,Z1846⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7567 u85 85) u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3978⟩,⟨⟨(R Z1121 u18 18),Z5287,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u119 Z2006 119),(R Z7057 u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7721 u89 89) u123 123),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4234,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1201,Z5635,Z1201,Z1201⟩,⟨(R u48 Z2050 48),(R Z7143 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z354,Z4502,Z354,Z354⟩,⟨(R u32 Z1432 32),(R (R Z6351 u18 18) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7315 u18 18) u82 82),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3540⟩,⟨⟨Z616,Z4763,Z616,Z616⟩,⟨(R u96 Z1648 96),(R Z6751 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7502 u18 18) u82 82) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3765⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5144,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1870,(R (R Z6932 u18 18) u82 82),Z1870,Z1870⟩,⟨Z2882,Z7594,Z2882,Z2882⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4302,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),Z5757,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7206 u18 18) u74 74) u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3392⟩,⟨⟨Z405,Z4566,Z405,Z405⟩,⟨Z1477,(R (R Z6377 u18 18) u82 82),Z1477,Z1477⟩,⟨(R u112 Z2280 112),(R Z7343 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3618⟩,⟨⟨Z652,Z4912,Z652,Z652⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6797 u18 18) u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7522 u18 18) u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3830⟩,⟨⟨Z999,Z5212,Z999,Z999⟩,⟨Z1932,(R (R (R Z6957 u18 18) u82 82) u123 123),Z1932,Z1932⟩,⟨Z2985,(R Z7616 u123 123),Z2985,Z2985⟩,Z4086⟩⟩,⟨⟨⟨Z288,Z4370,Z288,Z288⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6045 u18 18) u82 82),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2146,(R (R Z7228 u74 74) u85 85),Z2146,Z2146⟩,Z3445⟩,⟨⟨Z522,Z4638,Z522,Z522⟩,⟨(R u32 Z1533 32),Z6542,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 Z2340 125),(R (R Z7398 u18 18) u82 82),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3666⟩,⟨⟨Z678,Z5045,Z678,Z678⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6816 u123 123),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2754,(R (R Z7543 u18 18) u82 82),Z2754,Z2754⟩,Z3866⟩,⟨⟨(R Z1041 u82 82),Z5258,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1972 u110 110),(R (R Z6990 u89 89) u123 123),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3056,(R (R Z7676 u85 85) u123 123),Z3056,Z3056⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4438,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1394,(R Z6205 u74 74),Z1394,Z1394⟩,⟨Z2201,(R Z7273 u74 74),Z2201,Z2201⟩,Z3505⟩,⟨⟨(R Z563 u67 67),Z4714,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1575 32),Z6715,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2406 48),(R Z7425 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3706⟩,⟨⟨Z738,Z5083,Z738,Z738⟩,⟨Z1851,(R Z6899 u123 123),Z1851,Z1851⟩,⟨(R u127 (R u119 Z2833 119) 127),(R Z7571 u85 85),(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩,Z3986⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5304,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u119 Z2013 119),(R (R Z7082 u18 18) u82 82),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u127 (R u125 Z3134 125) 127),(R Z7785 u123 123),(R u127 (R u125 Z3134 125) 127),(R u127 (R u125 Z3134 125) 127)⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,Z5436,Z1149,Z1149⟩,⟨(R Z2025 u111 111),(R (R Z7087 u18 18) u82 82),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u125 (R Z3156 u117 117) 125)⟩,⟨⟨Z335,Z4458,Z335,Z335⟩,⟨(R (R (R Z1412 u89 89) u95 95) u123 123),Z6253,(R (R (R Z1412 u89 89) u95 95) u123 123),(R (R (R Z1412 u89 89) u95 95) u123 123)⟩,⟨Z2208,Z7294,Z2208,Z2208⟩,Z3515⟩,⟨⟨Z587,Z4736,Z587,Z587⟩,⟨(R u32 Z1628 32),Z6721,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),(R (R (R Z7489 u18 18) u82 82) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3735⟩,⟨⟨Z749,Z5110,Z749,Z749⟩,⟨Z1857,(R Z6907 u74 74),Z1857,Z1857⟩,⟨(R Z2861 u55 55),(R Z7578 u89 89),(R Z2861 u55 55),(R Z2861 u55 55)⟩,Z3998⟩⟩,⟨⟨⟨Z161,Z4258,Z161,Z161⟩,⟨(R u32 Z1212 32),Z5695,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),(R Z7181 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3322⟩,⟨⟨Z380,Z4526,Z380,Z380⟩,⟨(R u96 Z1450 96),(R (R (R Z6358 u18 18) u82 82) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z7322,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3560⟩,⟨⟨Z628,Z4775,Z628,Z628⟩,⟨(R u96 Z1655 96),(R (R Z6765 u18 18) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7507 u18 18) u82 82) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3774⟩,⟨⟨Z936,Z5160,Z936,Z936⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6944 u123 123),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2946,Z7600,Z2946,Z2946⟩,Z4056⟩⟩,⟨⟨⟨Z247,Z4326,Z247,Z247⟩,⟨Z1250,Z5879,Z1250,Z1250⟩,⟨Z2130,(R (R (R Z7212 u18 18) u74 74) u82 82),Z2130,Z2130⟩,Z3399⟩,⟨⟨(R u2 Z470 2),Z4584,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R Z1490 u61 61),(R (R Z6390 u18 18) u82 82),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2292,Z7355,Z2292,Z2292⟩,Z3644⟩,⟨⟨Z658,Z4923,Z658,Z658⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6803 u18 18) u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7528 u18 18) u82 82),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3854⟩,⟨⟨Z1022,Z5224,Z1022,Z1022⟩,⟨Z1950,Z6964,Z1950,Z1950⟩,⟨(R Z2996 u114 114),(R (R Z7633 u85 85) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4102⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4390,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1363,(R (R Z6114 u18 18) u82 82),Z1363,Z1363⟩,⟨Z2170,(R (R Z7238 u74 74) u89 89),Z2170,Z2170⟩,Z3454⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4658,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z6574,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R (R Z7403 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3677⟩,⟨⟨Z695,Z5062,Z695,Z695⟩,⟨Z1824,Z6841,Z1824,Z1824⟩,⟨Z2774,(R (R (R Z7550 u18 18) u82 82) u123 123),Z2774,Z2774⟩,Z3876⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5263,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1978,(R (R (R Z7039 u18 18) u74 74) u82 82),Z1978,Z1978⟩,⟨Z3078,(R Z7691 u89 89),Z3078,Z3078⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4212,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R Z1172 u55 55),Z5492,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u48 Z2038 48),(R (R Z7092 u18 18) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3180 u61 61)⟩,⟨⟨Z346,Z4478,Z346,Z346⟩,⟨(R u32 Z1419 32),(R (R Z6295 u18 18) u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R (R (R Z7308 u18 18) u82 82) u85 85),Z2217,Z2217⟩,Z3524⟩,⟨⟨Z599,Z4751,Z599,Z599⟩,⟨(R u32 Z1633 32),(R Z6729 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2462 48),(R (R Z7493 u18 18) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3758⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z5127,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1863,(R Z6912 u74 74),Z1863,Z1863⟩,⟨Z2866,(R Z7582 u89 89),Z2866,Z2866⟩,Z4010⟩⟩,⟨⟨⟨Z187,Z4274,Z187,Z187⟩,⟨(R u32 Z1219 32),Z5714,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R Z7189 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3333⟩,⟨⟨Z389,Z4538,Z389,Z389⟩,⟨(R u96 Z1457 96),(R (R Z6363 u18 18) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z7327,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3591⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4849,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6779 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R (R Z7513 u18 18) u82 82) u89 89),Z2645,Z2645⟩,Z3800⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5176,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1920 u117 117),(R (R Z6949 u18 18) u82 82),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2965,Z7606,Z2965,Z2965⟩,Z4066⟩⟩,⟨⟨⟨Z262,Z4342,Z262,Z262⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z5974 u18 18) u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2135,(R Z7217 u74 74),Z2135,Z2135⟩,Z3430⟩,⟨⟨(R u2 Z474 2),Z4602,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1520 32),Z6413,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,Z7363,Z2306,Z2306⟩,Z3651⟩,⟨⟨Z666,Z4929,Z666,Z666⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6808,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2687 49),(R (R Z7533 u18 18) u82 82),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3858⟩,⟨⟨Z1034,Z5233,Z1034,Z1034⟩,⟨Z1957,(R Z6975 u85 85),Z1957,Z1957⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z7641 u85 85) u89 89) u123 123),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,Z4116⟩⟩,⟨⟨⟨Z308,Z4406,Z308,Z308⟩,⟨Z1373,Z6158,Z1373,Z1373⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7248 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3463⟩,⟨⟨Z548,Z4674,Z548,Z548⟩,⟨(R u96 Z1558 96),Z6606,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R (R Z7408 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3686⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5066,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1843,(R Z6861 u123 123),Z1843,Z1843⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7558 u18 18) u82 82),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3881⟩,⟨⟨Z1104,Z5271,Z1104,Z1104⟩,⟨Z1992,Z7053,Z1992,Z1992⟩,⟨Z3098,(R (R Z7703 u89 89) u123 123),Z3098,Z3098⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4226,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u119 Z1184 119),Z5603,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2045 48),Z7134,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u125 Z3189 125)⟩,⟨⟨(R Z351 u67 67),Z4492,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),Z6338,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z7312 u18 18) u82 82),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3533⟩,⟨⟨(R Z612 u74 74),Z4760,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1638 32),Z6739,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2468 48),(R (R Z7498 u18 18) u82 82),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5140,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1867,Z6923,Z1867,Z1867⟩,⟨(R u119 Z2872 119),Z7589,(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z4026⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4290,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5743,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R (R (R (R Z7203 u18 18) u74 74) u82 82) u85 85),Z2084,Z2084⟩,Z3384⟩,⟨⟨Z401,Z4556,Z401,Z401⟩,⟨Z1471,(R (R Z6369 u18 18) u82 82),Z1471,Z1471⟩,⟨(R u112 Z2274 112),(R Z7334 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3615⟩,⟨⟨Z648,Z4907,Z648,Z648⟩,⟨(R u2 Z1725 2),(R (R (R Z6794 u18 18) u82 82) u85 85),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7517 u18 18) u82 82) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3827⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5203,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1927,(R (R Z6953 u18 18) u82 82),Z1927,Z1927⟩,⟨Z2978,Z7612,Z2978,Z2978⟩,Z4078⟩⟩,⟨⟨⟨Z276,Z4354,Z276,Z276⟩,⟨(R Z1333 u18 18),Z6006,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2141,(R Z7222 u74 74),Z2141,Z2141⟩,Z3436⟩,⟨⟨Z512,Z4622,Z512,Z512⟩,⟨(R u32 Z1530 32),Z6533,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2318 u61 61),Z7380,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3660⟩,⟨⟨Z670,Z4984,Z670,Z670⟩,⟨(R Z1812 u115 115),Z6812,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2748,(R (R Z7539 u18 18) u82 82),Z2748,Z2748⟩,Z3862⟩,⟨⟨(R Z1038 u82 82),Z5247,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1966,(R (R Z6980 u85 85) u123 123),Z1966,Z1966⟩,⟨Z3052,(R Z7653 u85 85),Z3052,Z3052⟩,Z4130⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4426,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1377,(R (R (R Z6178 u18 18) u74 74) u82 82),Z1377,Z1377⟩,⟨Z2192,(R Z7254 u74 74),Z2192,Z2192⟩,Z3500⟩,⟨⟨(R Z559 u67 67),Z4688,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1570,(R Z6682 u123 123),Z1570,Z1570⟩,⟨(R u48 Z2402 48),Z7416,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3701⟩,⟨⟨Z735,Z5070,Z735,Z735⟩,⟨Z1847,Z6888,Z1847,Z1847⟩,⟨(R u127 (R u119 Z2821 119) 127),(R Z7568 u85 85),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩,Z3980⟩,⟨⟨Z1137,Z5292,Z1137,Z1137⟩,⟨Z2007,Z7059,Z2007,Z2007⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7730 u89 89) u123 123),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4236,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1203 32),Z5636,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R Z7161 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z375,Z4506,Z375,Z375⟩,⟨(R u96 Z1440 96),(R (R (R Z6353 u18 18) u82 82) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R (R Z7317 u18 18) u82 82),Z2242,Z2242⟩,Z3543⟩,⟨⟨(R Z617 u74 74),Z4769,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1649 96),(R (R Z6752 u74 74) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7503 u18 18) u82 82) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3767⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5145,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,Z6933,Z1871,Z1871⟩,⟨(R Z2892 u128 128),(R Z7595 u123 123),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4306,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z5759,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,(R (R (R Z7207 u18 18) u74 74) u82 82),Z2110,Z2110⟩,Z3393⟩,⟨⟨(R u65 Z443 65),Z4570,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1478,(R (R Z6378 u18 18) u82 82),Z1478,Z1478⟩,⟨(R u112 Z2281 112),(R Z7344 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3619⟩,⟨⟨Z653,Z4913,Z653,Z653⟩,⟨Z1749,(R (R Z6798 u18 18) u82 82),Z1749,Z1749⟩,⟨Z2671,(R (R Z7523 u18 18) u82 82),Z2671,Z2671⟩,Z3831⟩,⟨⟨(R Z1010 u18 18),Z5213,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1933,(R Z6959 u85 85),Z1933,Z1933⟩,⟨Z2988,Z7618,Z2988,Z2988⟩,Z4090⟩⟩,⟨⟨⟨Z289,Z4374,Z289,Z289⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6046 u18 18) u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2156,(R (R Z7231 u74 74) u85 85),Z2156,Z2156⟩,Z3446⟩,⟨⟨Z531,Z4642,Z531,Z531⟩,⟨(R u32 Z1534 32),Z6546,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2341 125),(R (R (R Z7399 u18 18) u82 82) u85 85),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3668⟩,⟨⟨Z679,Z5057,Z679,Z679⟩,⟨Z1818,(R Z6823 u85 85),Z1818,Z1818⟩,⟨(R Z2755 u50 50),(R (R (R Z7544 u18 18) u82 82) u123 123),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3868⟩,⟨⟨Z1044,Z5259,Z1044,Z1044⟩,⟨(R Z1974 u110 110),Z6996,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3060,(R (R Z7685 u85 85) u123 123),Z3060,Z3060⟩,Z4146⟩⟩,⟨⟨⟨Z328,Z4442,Z328,Z328⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z6206 u74 74),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨Z2203,(R (R Z7276 u74 74) u123 123),Z2203,Z2203⟩,Z3506⟩,⟨⟨(R Z564 u67 67),Z4722,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z6717 u18 18) u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2408 48),(R Z7435 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3708⟩,⟨⟨Z739,Z5091,Z739,Z739⟩,⟨Z1852,(R (R (R Z6903 u18 18) u74 74) u82 82),Z1852,Z1852⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7572 u85 85),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3990⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5305,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u119 Z2015 119),(R (R (R Z7083 u18 18) u82 82) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u127 (R u125 Z3135 125) 127),(R Z7794 u123 123),(R u127 (R u125 Z3135 125) 127),(R u127 (R u125 Z3135 125) 127)⟩,Z4184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32131 ok32131)
