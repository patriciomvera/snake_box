import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s42479 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3408249) (lf 108856349114404) (lf 1138821)) (node (lf 168228903354419) (lf 5829873768000938803216) (lf 168228903354419) (lf 168228903354419)) (node (lf 1728595) (lf 1157559254585868308) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 76969169731596) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1187857) (lf 954852741401444376) (lf 945863679390810150) (lf 1187857)) (node (lf 67623924949035) (lf 9372080982320913285148) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385289) (lf 1157559257807093828) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619388) (lf 1107963581577871374) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 837756402579759242) (lf 981877088682983464) (lf 1099009158747635754) (lf 837756402579759242)) (node (lf 401441) (lf 9371783754641110941742) (lf 401441) (lf 401441)) (node (lf 8523604059) (lf 882786895388639240) (lf 8523604059) (lf 8523604059)) (node (lf 3277083) (lf 1107966880112738324) (lf 3277083) (lf 3277083))) (node (node (lf 89464347826477860678565896) (lf 1144014371850010678) (lf 9076743951245441122378) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 9372062995410194464846) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 891820483057057800) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457353) (lf 1098962979258679322) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677860873) (lf 3473789) (lf 945863679390810148) (lf 1677860873)) (node (lf 134702591025301) (lf 8043492068447412797464) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 134148203511841) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028513516011702) (lf 9002902897670079692812) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 46732801155093) (lf 837759151358033948) (lf 1098989367538040870) (lf 46732801155093)) (node (lf 4094124061) (lf 8855274911780210950174) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 1098993765584617505) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186097745982) (lf 1071934784022134798) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386186389) (lf 963877534184423468) (lf 1107994367903711282) (lf 103914386186389)) (node (lf 2105505) (lf 9371927869829187059758) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 945840589646282760) (lf 1056857) (lf 1056857)) (node (lf 3227941) (lf 945837291111530516) (lf 3227941) (lf 3227941))) (node (node (lf 24741897609229) (lf 954873085252239432) (lf 9076897093423981297774) (lf 24741897609229)) (node (lf 1712325) (lf 141296773742600) (lf 1712325) (lf 1712325)) (node (lf 1144046262788145326) (lf 1071967769371164680) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391829) (lf 945840589646479386) (lf 3391829) (lf 3391829)))) (node (node (node (lf 24740957921293) (lf 783715955024183312) (lf 1098993765584617508) (lf 24740957921293)) (node (lf 16577405111) (lf 8855148809891132719132) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206597) (lf 141304022384678) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 693632410356760590) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282224793) (lf 1144003926019784732) (lf 1126035154961088550) (lf 12282224793)) (node (lf 16980091053) (lf 8855220874082240544808) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 639588113840177160) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 9002920913168100835342) (lf 2105599) (lf 2105599))) (node (node (lf 12819095707) (lf 963865988708352046) (lf 1108016358136594482) (lf 12819095707)) (node (lf 1630279) (lf 9371783759039157452854) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 135247849357320) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 9002902902068126203924) (lf 3506477) (lf 3506477))) (node (node (lf 131403519221903) (lf 1117005968225271886) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 127550328414216) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789224625) (lf 5682236762817187397644) (lf 132506789224625) (lf 132506789224625)) (node (lf 3473761) (lf 8781541976481743814682) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2080514063) (lf 1134996725959720976) (lf 127550328487974) (lf 2080514063)) (node (lf 12416639129) (lf 7379535384781250838556) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 141300800766002) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140467) (lf 909805195020763150) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 84628054252200188107194376) (lf 1116982328389730334) (lf 945864778902454314) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 78068144259080) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 693635709294297108) (lf 3375377) (lf 3375377))) (node (node (lf 30239724216359) (lf 981883685752750132) (lf 7748542346939895201862) (lf 30239724216359)) (node (lf 57729796874249) (lf 8043708259921224646714) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355549880488) (lf 111055640805384) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506491) (lf 882790193923653658) (lf 3506491) (lf 3506491))) (node (node (lf 3288670225) (lf 1135024766928781398) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 141296773939214) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 76968364376076) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3375473) (lf 9076897047244492931098) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 130849266024484) (lf 1597579)) (node (lf 31339638579237) (lf 6862900443329807499280) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823505580115) (lf 1157536165243994138) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537855774774) (lf 1098955282677317644) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072136) (lf 1116982327987077144) (lf 1107993268392067110) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 8043555122140730982430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 1157552660871446598) (lf 5973286937) (lf 5973286937)) (node (lf 16980599029) (lf 891790796242894862) (lf 16980599029) (lf 16980599029))) (node (node (lf 981886983952621706) (lf 1116985077504344104) (lf 891820483057057842) (lf 981886983952621706)) (node (lf 1564849) (lf 9371846805035894243374) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 1044916484389896200) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 882786895388786708) (lf 3391773) (lf 3391773))) (node (node (lf 15570763945) (lf 954865386523361338) (lf 9076870052035007725642) (lf 15570763945)) (node (lf 1486246157188972619) (lf 9372026971011221946454) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856700463) (lf 1098986069003108360) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244363) (lf 882790193923702810) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899282953) (lf 3383707) (lf 945864778902454308) (lf 4899282953)) (node (lf 1098981675520925844) (lf 9372026936926361485336) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311307530437) (lf 2818883617) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 9002920912068589207564) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1243039680132513813) (lf 927831143905607708) (lf 1098993765584617510) (lf 1243039680132513813)) (node (lf 8389107765) (lf 8043681222930297585694) (lf 8389107765) (lf 8389107765)) (node (lf 51133398212635) (lf 1157559260223012968) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578824383) (lf 7305793436785970806798) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8117414157133615939732) (lf 1135001675037114412) (lf 1071967769371164722) (lf 8117414157133615939732)) (node (lf 1663171) (lf 9371765743541136310324) (lf 1663171) (lf 1663171)) (node (lf 1810649) (lf 1107970178647539720) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 882786895388885012) (lf 3211559) (lf 3211559))) (node (node (lf 11879686285) (lf 1080973872671359048) (lf 11879686285) (lf 11879686285)) (node (lf 1613965) (lf 2550407176) (lf 1613965) (lf 1613965)) (node (lf 13577380161132323012656) (lf 1044950569250865160) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3408215) (lf 1107970178647736346) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10537246859) (lf 837759150552727568) (lf 1099005860212703268) (lf 10537246859)) (node (lf 3825655861) (lf 6862945485923151052828) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 141300532297770) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302006923448) (lf 7231817309306648477710) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12215107736) (lf 783715955963707422) (lf 115454224252970) (lf 12215107736)) (node (lf 4228341807) (lf 9371765736944066543656) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 76968632614920) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 9224317870850037137422) (lf 3187075) (lf 3187075))) (node (node (lf 270367) (lf 1080959579020197934) (lf 7748524331441874059332) (lf 270367)) (node (lf 5839118407) (lf 8855392018564662329398) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642313) (lf 107756703236104) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 9224281845351552991252) (lf 3195187) (lf 3195187))) (node (node (lf 130853696299150) (lf 963886879429279828) (lf 130853696299150) (lf 130853696299150)) (node (lf 114912858267791) (lf 134151224066056) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 8781289767206029213708) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 9002920919765170602010) (lf 3162467) (lf 3162467)))) (node (node (node (lf 3154370575) (lf 734173610880778264) (lf 137447141097510) (lf 3154370575)) (node (lf 16711622837) (lf 8855274910680699322396) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 141303619682354) (lf 14564384967) (lf 14564384967)) (node (lf 140204578857179) (lf 1098956382188896270) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 972878685320454292) (lf 783718705078321192) (lf 1126008766681628714) (lf 972878685320454292)) (node (lf 12819226783) (lf 9372080991117006307372) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 909805195020582920) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 9002704743684521541652) (lf 3490065) (lf 3490065))) (node (node (lf 1324087980348211239) (lf 1144013272338382900) (lf 8781596043866528170054) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 9298140900131284402234) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255299691) (lf 134148203560968) (lf 8255299691) (lf 8255299691)) (node (lf 3440961) (lf 1071941381091786778) (lf 3440961) (lf 3440961))) (node (node (lf 11879702697) (lf 1117012565295038554) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 1157532865903755278) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 1098955282677268492) (lf 139104933028053) (lf 139104933028053)) (node (lf 3482023) (lf 3355754532) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13221666949) (lf 3244411) (lf 107756703334436) (lf 13221666949)) (node (lf 64325524299827) (lf 7600959357463881646096) (lf 64325524299827) (lf 64325524299827)) (node (lf 981902380739748034) (lf 1157562553523453978) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672215) (lf 945832893065084940) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 792721505079378060) (lf 878288799225069596) (lf 1044943972181000230) (lf 792721505079378060)) (node (lf 137451705696443) (lf 8043591150937750011934) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 1157540566511796298) (lf 16711885015) (lf 16711885015)) (node (lf 16980549853) (lf 1071934784022069262) (lf 16980549853) (lf 16980549853))) (node (node (lf 51129237069845) (lf 783720904101576748) (lf 1098986069003108402) (lf 51129237069845)) (node (lf 1548465) (lf 9371873826633658515502) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1125981278890524680) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 1044916484390043668) (lf 3359007) (lf 3359007))) (node (node (lf 58827026571307) (lf 1080966176089964602) (lf 8781695129655400267858) (lf 58827026571307)) (node (lf 1712331) (lf 9372081016405773746266) (lf 1712331) (lf 1712331)) (node (lf 13503584176538449985582) (lf 945864778902454280) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3359055) (lf 1044919782924959770) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 1126008766681628708) (lf 40134926082057)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 141300398063654) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955257345633878072) (lf 9076842996352382992396) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117110136316053) (lf 963859940924637212) (lf 1099005860212703270) (lf 117110136316053)) (node (lf 12685107381) (lf 8855419026968287068190) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 1157559260625666158) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153061709118619838) (lf 8560181040999756775438) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 34636696870927) (lf 819750800632234030) (lf 1044950569250865202) (lf 34636696870927)) (node (lf 21743861829) (lf 9297996781644673400884) (lf 21743861829) (lf 21743861829)) (node (lf 1777873) (lf 3355738120) (lf 1777873) (lf 1777873)) (node (lf 3522857) (lf 1044916484390141972) (lf 3522857) (lf 3522857))) (node (node (lf 26941189349415) (lf 1135017070347386952) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556295) (lf 2818842632) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194321) (lf 1071984262045827080) (lf 16175194321) (lf 16175194321)) (node (lf 3539287) (lf 7748515301152875118618) (lf 3539287) (lf 3539287)))) (node (node (node (lf 95118293082253) (lf 927848735286345744) (lf 1126030756914511908) (lf 95118293082253)) (node (lf 3825639465) (lf 9297933718055750565916) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 141303216980010) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827377979451) (lf 8559982882616152113166) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14362787998) (lf 878304192522305566) (lf 137447141163050) (lf 14362787998)) (node (lf 4228309023) (lf 9150422822457658785832) (lf 4228309023) (lf 4228309023)) (node (lf 1126020867820241098) (lf 909804095508938760) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3350935) (lf 9224416950041839468558) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 1135014320159031342) (lf 8560199085085080240196) (lf 1319071)) (node (lf 117661167575234) (lf 9298140897932261146678) (lf 117661167575234) (lf 117661167575234)) (node (lf 1621361844068098120) (lf 127550328455176) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326259) (lf 9003056024455457079316) (lf 3326259) (lf 3326259))) (node (node (lf 1450033) (lf 1117009266760155220) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 141304022384648) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126035163149394130) (lf 666609714020384780) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3309923) (lf 9002956948562189631514) (lf 3309923) (lf 3309923)))) (node (node (node (lf 113810124972175) (lf 783715955561054232) (lf 115454224252966) (lf 113810124972175)) (node (lf 9150418326558640242840) (lf 8043681221830785957916) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577650899) (lf 141304022384690) (lf 16577650899) (lf 16577650899)) (node (lf 1144052860663513274) (lf 78068681326606) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 50031738724379) (lf 837761900606865448) (lf 1107996566926999594) (lf 50031738724379)) (node (lf 516157) (lf 7822239238048180518958) (lf 516157) (lf 516157)) (node (lf 1810645) (lf 1098956382188716040) (lf 1810645) (lf 1810645)) (node (lf 3326229) (lf 81367216193556) (lf 3326229) (lf 3326229))) (node (node (lf 22542605918217) (lf 927848737836482614) (lf 9003056051943247773766) (lf 22542605918217)) (node (lf 128107132035269) (lf 9150512912042392404040) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255266859) (lf 108856349179912) (lf 8255266859) (lf 8255266859)) (node (lf 3547567) (lf 84665214222362) (lf 3547567) (lf 3547567))) (node (node (lf 11879686289) (lf 1135039058432458864) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1098956383061966862) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863572) (lf 891789696731234316) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3277173) (lf 115454224154660) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 581641) (lf 3375485) (lf 127550328553508) (lf 581641)) (node (lf 33538661720085) (lf 5829873772398985314328) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 141300800765988) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 7305793435686459179020) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 936845490254913676) (lf 783715955829489692) (lf 1126008766681628710) (lf 936845490254913676)) (node (lf 137451705688218) (lf 7600896314765679738910) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 1157560357721391178) (lf 14564368537) (lf 14564368537)) (node (lf 69826975227999) (lf 891790796242960398) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85837127663781805736280084) (lf 900814494413422636) (lf 945864778902454322) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 9371909855430677545006) (lf 1515681) (lf 1515681)) (node (lf 778273) (lf 84665750994952) (lf 778273) (lf 778273)) (node (lf 3490079) (lf 1125981278890672148) (lf 3490079) (lf 3490079))) (node (node (lf 1342130966965370923) (lf 1144016570873266234) (lf 9224480037820018114642) (lf 1342130966965370923)) (node (lf 13624713357) (lf 10805583880) (lf 13624713357) (lf 13624713357)) (node (lf 140203773255855) (lf 1107994367903711240) (lf 140203773255855) (lf 140203773255855)) (node (lf 3227987) (lf 1125984577425588250) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403045515) (lf 734173610343907344) (lf 1107996566926999588) (lf 10403045515)) (node (lf 65425170161715) (lf 7600770212876601507868) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704470319253) (lf 127550328455201) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775456473) (lf 7305577264003856629774) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954848893111279748) (lf 1080953531236483100) (lf 1108016358136594470) (lf 954848893111279748)) (node (lf 12685058221) (lf 9372026940224896368670) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 1157560360539963508) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056895) (lf 9224263827654508593166) (lf 1056895) (lf 1056895))) (node (node (lf 10551960982613844549658) (lf 927837191689322542) (lf 1099005860212703282) (lf 10551960982613844549658)) (node (lf 13490495621) (lf 9372062981116543303732) (lf 13490495621) (lf 13490495621)) (node (lf 1712289) (lf 115454224138248) (lf 1712289) (lf 1712289)) (node (lf 3309867) (lf 9002893894868871446548) (lf 3309867) (lf 3309867))) (node (node (lf 61026049810447) (lf 963883580894396494) (lf 61026049810447) (lf 61026049810447)) (node (lf 61029271330831) (lf 108862456250376) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507191877809) (lf 1099009158747635720) (lf 132507191877809) (lf 132507191877809)) (node (lf 3318163) (lf 9224254827052323602458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11610988677) (lf 981874338628845584) (lf 107756703268902) (lf 11610988677)) (node (lf 8120639529) (lf 8043591149838238384156) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897094) (lf 137447141097505) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 67627146502203) (lf 78067876003854) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10330428900450345582600) (lf 963859941058854942) (lf 1071964470836232234) (lf 10330428900450345582600)) (node (lf 8523341855) (lf 8855364989270316662824) (lf 8523341855) (lf 8523341855)) (node (lf 1126020317460381850) (lf 1125976880843948040) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 9224470993237368012814) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 900818892459933748) (lf 9224317900536851087428) (lf 29140078370853)) (node (lf 40136939708425) (lf 9372062982216054931510) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803241) (lf 137447141064712) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 9224470996535902896148) (lf 3359031) (lf 3359031))) (node (node (lf 7583703087) (lf 1080981569252753494) (lf 7583703087) (lf 7583703087)) (node (lf 1071971074416656526) (lf 1157555955514064908) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 66528305913909) (lf 693631311784656908) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309929) (lf 9076843004048964386842) (lf 3309929) (lf 3309929)))) (node (node (node (lf 927828394321764490) (lf 837759151089598488) (lf 135247849472038) (lf 927828394321764490)) (node (lf 34638576115739) (lf 9150566931048665137180) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401685) (lf 1157540566109143108) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 945833992576614414) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 954855490918711336) (lf 1126015363751493674) (lf 102815008792731)) (node (lf 499769) (lf 9297978763947629002798) (lf 499769) (lf 499769)) (node (lf 1810589) (lf 81366276538376) (lf 1810589) (lf 1810589)) (node (lf 3473689) (lf 945837291111481364) (lf 3473689) (lf 3473689))) (node (node (lf 26940786647049) (lf 1080963977066709046) (lf 9224444002425929318470) (lf 26940786647049)) (node (lf 1044949476249747652) (lf 9372081006510169096264) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1974445) (lf 130849266089992) (lf 1974445) (lf 1974445)) (node (lf 3260741) (lf 909811792090546202) (lf 3260741) (lf 3260741))) (node (node (lf 16174686353) (lf 1135043456478969976) (lf 16174686353) (lf 16174686353)) (node (lf 1712273) (lf 1157536164841340948) (lf 1712273) (lf 1712273)) (node (lf 1135043461982617780) (lf 1071933684510408716) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3211639) (lf 135247849373732) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 1335429) (lf 3424633) (lf 111055640805412) (lf 1335429)) (node (lf 168229171789875) (lf 6862891436130552741904) (lf 168229171789875) (lf 168229171789875)) (node (lf 50033618231379) (lf 1125988427461771284) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 891789696731267084) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9346855575561) (lf 963859940656201752) (lf 1044942872669356070) (lf 9346855575561)) (node (lf 67623924949019) (lf 6862945487022662680606) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 1157560357318737988) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 1125977980355788814) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 981871590655615114) (lf 981891932425502760) (lf 1108016358136594474) (lf 981871590655615114)) (node (lf 96718788214909369626001440) (lf 7600959373956556062766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 891794094777597960) (lf 6376087583) (lf 6376087583)) (node (lf 3293467) (lf 1125981278890655764) (lf 3293467) (lf 3293467))) (node (node (lf 12349472937) (lf 1144021519950659638) (lf 9224317903835385970762) (lf 12349472937)) (node (lf 1486246157188972619) (lf 9372081009808703979598) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856929839) (lf 909834881834975240) (lf 62129856929839) (lf 62129856929839)) (node (lf 3490121) (lf 1107970178647638042) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2751602697) (lf 3506557) (lf 1044942872669356068) (lf 2751602697)) (node (lf 134702859460757) (lf 7822176175558769311768) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158293) (lf 134149076582436) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371592886) (lf 9076689873965052117004) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 46732801187861) (lf 878304192388087836) (lf 1126010965704917030) (lf 46732801187861)) (node (lf 8389107771) (lf 9150422816960100646942) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1157560358258262098) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 1098956382189010958) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 103914386137229) (lf 981879287706239020) (lf 1126008766681628722) (lf 103914386137229)) (node (lf 9445588753034933305504) (lf 9150666020136072118318) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056849) (lf 1044919782924828680) (lf 1056849) (lf 1056849)) (node (lf 3260709) (lf 1071938082556952596) (lf 3260709) (lf 3260709))) (node (node (lf 26941055082509) (lf 963880282359513160) (lf 9224471046013926146158) (lf 26941055082509)) (node (lf 14027366541) (lf 141297176444936) (lf 14027366541) (lf 14027366541)) (node (lf 139654017433774) (lf 1098989367538040840) (lf 139654017433774) (lf 139654017433774)) (node (lf 3424597) (lf 1044919782925025306) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1206988891270283277) (lf 878297594512916496) (lf 1108000964973576228) (lf 1206988891270283277)) (node (lf 16577454263) (lf 9150296715071022415900) (lf 16577454263) (lf 16577454263)) (node (lf 121510330671253) (lf 10804936746) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641107641) (lf 693632410490978318) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429708441) (lf 1144021518205829148) (lf 107756703334442) (lf 14429708441)) (node (lf 16980091037) (lf 9150368779262130241576) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 666609712007053320) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 9076707889463073259534) (lf 2105597) (lf 2105597))) (node (node (lf 12819095695) (lf 963877534318641198) (lf 1126030756914511922) (lf 12819095695)) (node (lf 47834058006599) (lf 9371846809433940754486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1597603) (lf 137447141048328) (lf 1597603) (lf 1597603)) (node (lf 3457327) (lf 7748542319452104507412) (lf 3457327) (lf 3457327))) (node (node (lf 131404458745999) (lf 1135020366734786638) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967755) (lf 141302814277640) (lf 131405666967755) (lf 131405666967755)) (node (lf 9445818464106941382832) (lf 639588115450806284) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3490145) (lf 9002902905366661087258) (lf 3490145) (lf 3490145)))) (node (node (node (lf 25840603766799) (lf 1135014318145765392) (lf 130849266024486) (lf 25840603766799)) (node (lf 16711622839) (lf 7600896313666168111132) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 141301337702450) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140443) (lf 945833992576598030) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12416393365) (lf 1134996726899245086) (lf 1071965570347876394) (lf 12416393365)) (node (lf 12819292335) (lf 6862999537914772619308) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 78068681129992) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 693635709831168020) (lf 3408145) (lf 3408145))) (node (node (lf 3154452519) (lf 1080962877555081268) (lf 8560199086184591867974) (lf 3154452519)) (node (lf 99135754527527676485877768) (lf 8043735281518988918842) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957033337000) (lf 115454224187400) (lf 131957033337000) (lf 131957033337000)) (node (lf 3350935) (lf 891797393312612378) (lf 3350935) (lf 3350935))) (node (node (lf 7583703081) (lf 1144031964036055126) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 141296773971982) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 76968632811532) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3408241) (lf 9224470999834437779482) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 106663500660868) (lf 3539321) (lf 134148203560996) (lf 106663500660868)) (node (lf 31339638579221) (lf 8043492064049366286352) (lf 31339638579221) (lf 31339638579221)) (node (lf 185823505596499) (lf 1157540563290570778) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672243) (lf 1125976880844193804) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 82209907429036952849055752) (lf 1134996726496591896) (lf 1126007667169984550) (lf 82209907429036952849055752)) (node (lf 138001394393243) (lf 6862972508620426952734) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 1157555959406379078) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 909805195020812302) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 909834881834975282) (lf 1286173)) (node (lf 1564833) (lf 8855364992568851546158) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 1071938082556772360) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 891794094777745428) (lf 3473693) (lf 3473693))) (node (node (lf 127555698294953) (lf 963872585778118714) (lf 9224444004624952574026) (lf 127555698294953)) (node (lf 14698537163) (lf 9298239996915272777818) (lf 14698537163) (lf 14698537163)) (node (lf 69826438324271) (lf 1107993268392067080) (lf 69826438324271) (lf 69826438324271)) (node (lf 3260747) (lf 891797393312661530) (lf 3260747) (lf 3260747)))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 1044943972181000228) (lf 22541666230281)) (node (lf 134152768102548) (lf 9372080980121890029592) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704738771155) (lf 10804871206) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943320) (lf 9076707888363561631756) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86321931657349) (lf 927848736091652124) (lf 1108000964973576230) (lf 86321931657349)) (node (lf 4094009373) (lf 8043708244528061857822) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195859) (lf 1108013059601661985) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204310388927) (lf 8560172033800502018062) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8117414157133615939724) (lf 1135014320024813612) (lf 1098989367538040882) (lf 8117414157133615939724)) (node (lf 1728707) (lf 7822257255745224917044) (lf 1728707) (lf 1728707)) (node (lf 1810641) (lf 1125984577425457160) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 891794094777843732) (lf 3326247) (lf 3326247))) (node (node (lf 12684992653) (lf 1080973874818842696) (lf 12684992653) (lf 12684992653)) (node (lf 1810573) (lf 10804838408) (lf 1810573) (lf 1810573)) (node (lf 111225898279995991730552880) (lf 1098993765584617480) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424599) (lf 1125984577425653786) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11610988683) (lf 900809545336029200) (lf 1108013059601661988) (lf 11610988683)) (node (lf 3825655849) (lf 8043537106642709839900) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 141300800765994) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445854496202495295672) (lf 7305604285601620901902) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14362591384) (lf 810737553727979550) (lf 130849266090026) (lf 14362591384)) (node (lf 4228341791) (lf 7379535391378320605224) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 76969169485832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 8781695092272004923406) (lf 3252619) (lf 3252619))) (node (node (lf 270365) (lf 1080971124630487086) (lf 8781541999571487998020) (lf 270365)) (node (lf 118211393167559) (lf 9371900852629469298742) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 108856349081608) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 9002956945263654748180) (lf 3227955) (lf 3227955))) (node (node (lf 1071961176731410574) (lf 981901277938794580) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967695) (lf 135250735710216) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846348531) (lf 9224011624975863758860) (lf 16846348531) (lf 16846348531)) (node (lf 3195235) (lf 9076707896060143026202) (lf 3195235) (lf 3195235)))) (node (node (node (lf 5301854223) (lf 756694357796782104) (lf 107756703334438) (lf 5301854223)) (node (lf 12416524441) (lf 9150422815860589019164) (lf 12416524441) (lf 12416524441)) (node (lf 16577667287) (lf 135247849472033) (lf 16577667287) (lf 16577667287)) (node (lf 140204578660539) (lf 1107963581577854990) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1269787) (lf 878297596123529256) (lf 945866977925742634) (lf 1269787)) (node (lf 17114325167) (lf 7600869301964008489006) (lf 17114325167) (lf 17114325167)) (node (lf 1810651) (lf 945833992576417800) (lf 1810651) (lf 1810651)) (node (lf 3522833) (lf 9224065672569438814228) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 837769597188259894) (lf 9076743949046417866822) (lf 1384489)) (node (lf 128106595147973) (lf 9371927876426256826426) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960523) (lf 135247849406472) (lf 7449960523) (lf 7449960523)) (node (lf 3473729) (lf 1098962979258662938) (lf 3473729) (lf 3473729))) (node (node (lf 11879702673) (lf 1135026963804553306) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 1157533965415399438) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 76968632827916) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506545) (lf 107756703236132) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 107762072780933) (lf 3277179) (lf 108856349179940) (lf 107762072780933)) (node (lf 29140480991253) (lf 8043681215233716191248) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771796639938) (lf 2550431777) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204444672183) (lf 1071933684510507020) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 936836693155233932) (lf 756694358065217564) (lf 1071965570347876390) (lf 936836693155233932)) (node (lf 1126004373065261210) (lf 6863008537417445982238) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 1157552661139882058) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 1098956382188945422) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537051025421) (lf 810742501865848876) (lf 1107993268392067122) (lf 33537051025421)) (node (lf 1548449) (lf 9150539919346505515054) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 84664811470856) (lf 778329) (lf 778329)) (node (lf 3408159) (lf 1071938082556919828) (lf 3408159) (lf 3408159))) (node (node (lf 58827831877675) (lf 1080971125435793466) (lf 9003056058540317540434) (lf 58827831877675)) (node (lf 14027415693) (lf 9372063014101892137072) (lf 14027415693) (lf 14027415693)) (node (lf 140203907735759) (lf 1044943972181000200) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457359) (lf 1071941381091835930) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 945866977925742628) (lf 9597722763)) (node (lf 31339772796967) (lf 6641539521041959993372) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 108862456250406) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554793) (lf 9076897039547911536652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 1108013059601661990) (lf 117108525670533)) (node (lf 12685107373) (lf 9150566932148176764958) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1157560360137310318) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061709118554302) (lf 8781541969884674048014) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 52228882915343) (lf 837765199141748782) (lf 1071972167417741362) (lf 52228882915343)) (node (lf 178126521434181) (lf 8855364995867386429492) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105561) (lf 107756703219720) (lf 2105561) (lf 2105561)) (node (lf 3195179) (lf 1071938082557018132) (lf 3195179) (lf 3195179))) (node (node (lf 34637770743847) (lf 1144024267454660680) (lf 34637770743847) (lf 34637770743847)) (node (lf 43435743043599) (lf 8657387528) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194289) (lf 1099005860212703240) (lf 16175194289) (lf 16175194289)) (node (lf 3359067) (lf 8560172040397571784730) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10537279629) (lf 954852740864573456) (lf 1108019656671526948) (lf 10537279629)) (node (lf 3825639449) (lf 6862972507520915324956) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834291348) (lf 134151224066090) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727732002907) (lf 8781343811501069385742) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1253401) (lf 900809546275553310) (lf 891820483057057834) (lf 1253401)) (node (lf 8523341879) (lf 7600959370658021179432) (lf 8523341879) (lf 8523341879)) (node (lf 990912328639266970) (lf 945832893064773640) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3416479) (lf 9003083042754686468110) (lf 3416479) (lf 3416479))) (node (node (lf 1319069) (lf 1144009973803499566) (lf 9076707919149887209540) (lf 1319069)) (node (lf 117661570228418) (lf 9371927874227233570870) (lf 117661570228418) (lf 117661570228418)) (node (lf 1621357445551554600) (lf 130849265991688) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375413) (lf 9003083046053221351444) (lf 3375413) (lf 3375413))) (node (node (lf 3288719405) (lf 1135023665269669972) (lf 3288719405) (lf 3288719405)) (node (lf 131405532684431) (lf 725160913262510092) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 9002677717688710758412) (lf 2007157) (lf 2007157)) (node (lf 3342691) (lf 9076743924857162055706) (lf 3342691) (lf 3342691)))) (node (node (node (lf 113811198713999) (lf 878297595049787416) (lf 127550328553510) (lf 113811198713999)) (node (lf 1531963) (lf 8043708243428550230044) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 1157533969039278148) (lf 16577650887) (lf 16577650887)) (node (lf 1144052860663316666) (lf 882783596853903374) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738740763) (lf 900812295390167080) (lf 1126010965704917034) (lf 50031738740763)) (node (lf 516153) (lf 7896026214343152943150) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 1107963581577674760) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 882786895388770324) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241189) (lf 954863187500105782) (lf 9076843028238220197958) (lf 57727112241189)) (node (lf 128107668906181) (lf 9371873840927309676616) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 111055640870920) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 84665751093274) (lf 3178821) (lf 3178821))) (node (node (lf 16174686381) (lf 1135039060579942512) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 1157562552718147598) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863540) (lf 909804095509151756) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3309941) (lf 127550328455204) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 319503) (lf 3391869) (lf 134148203626532) (lf 319503)) (node (lf 64324987297813) (lf 6862891440528599253016) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 127550328438817) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310192311) (lf 7748524300655548481548) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 878297595318222876) (lf 945866977925742630) (lf 1220629)) (node (lf 1548349) (lf 7822257243650597011486) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 1157562556744679498) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634747998) (lf 909805195020877838) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663781805736280076) (lf 927836092177694764) (lf 1044943972181000242) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 8855419035764380090414) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 882790193923571720) (lf 761945) (lf 761945)) (node (lf 3522847) (lf 81367216242708) (lf 3522847) (lf 3522847))) (node (node (lf 1417261) (lf 927851485340483656) (lf 9003083092232709718120) (lf 1417261)) (node (lf 1810635) (lf 134151224172660) (lf 1810635) (lf 1810635)) (node (lf 139654084813006) (lf 1126008766681628680) (lf 139654084813006) (lf 139654084813006)) (node (lf 3277139) (lf 882790193923768346) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624270987) (lf 756694357259911184) (lf 1126010965704917028) (lf 13624270987)) (node (lf 65424633258023) (lf 7822131141761518780444) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 141302814277670) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775456441) (lf 7748299121773691174926) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954862087519273109) (lf 1116982328255512604) (lf 1126030756914511910) (lf 954862087519273109)) (node (lf 12685058205) (lf 7379481348182792060968) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 1157562559563251828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056893) (lf 7748542316153569624078) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550798350) (lf 927848737299611694) (lf 1108013059601662002) (lf 86441664369572614550798350)) (node (lf 117111478853765) (lf 9372080995515052818484) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153042465383121056) (lf 127550328438792) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3326251) (lf 9224254823753788719124) (lf 3326251) (lf 3326251))) (node (node (lf 61026049777679) (lf 981897979403911246) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 141300532297736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145169) (lf 1108016358136594440) (lf 16175145169) (lf 16175145169)) (node (lf 3375457) (lf 7453376403172240179226) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11611119757) (lf 1080953530431176720) (lf 108856349114406) (lf 11611119757)) (node (lf 8120639513) (lf 6863008536317934354460) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822162) (lf 137449758998570) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13946306041455445885018) (lf 78068144439310) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10330573015638421438472) (lf 981874339568369694) (lf 1098986069003108394) (lf 10330573015638421438472)) (node (lf 12819325111) (lf 9150512894450206359592) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 666610811518697480) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 9224480000436622770190) (lf 3547567) (lf 3547567))) (node (node (lf 160531650773029) (lf 927840490224205876) (lf 8781695121958818873412) (lf 160531650773029)) (node (lf 57729259986953) (lf 9372080996614564446262) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 3355787272) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522871) (lf 84664945770522) (lf 3522871) (lf 3522871))) (node (node (lf 3288703017) (lf 1080981571400237142) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416623758) (lf 1125988426924900364) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727329169461) (lf 7231817308207136849932) (lf 68727329169461) (lf 68727329169461)) (node (lf 3211631) (lf 9224416956638909235226) (lf 3211631) (lf 3211631)))) (node (node (node (lf 927837190414786698) (lf 878304192119652376) (lf 137447141163046) (lf 927837190414786698)) (node (lf 34638576050203) (lf 9298140883638609985564) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 1157552660737228868) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084829) (lf 1044913185855160334) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 120407194837147) (lf 954870334661230632) (lf 1071984262045827114) (lf 120407194837147)) (node (lf 499761) (lf 9371765740242601426990) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 81366410756104) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 1044916484390027284) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128485) (lf 1080971125167358006) (lf 9076897071433748742214) (lf 57727649128485)) (node (lf 1044953874296258756) (lf 8855401038958056620110) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2072749) (lf 134148203626504) (lf 2072749) (lf 2072749)) (node (lf 3293509) (lf 945840589646381082) (lf 3293509) (lf 3293509))) (node (node (lf 8855234388183685070992) (lf 1144050655733727352) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 945837291111456788) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 1098955282677284876) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 137447141064740) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1597573) (lf 3449251) (lf 115454224187428) (lf 1597573)) (node (lf 168229171806259) (lf 8043483056850111528976) (lf 168229171806259) (lf 168229171806259)) (node (lf 1522266157846528083) (lf 1157562553120800788) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537923154006) (lf 909804095509184524) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 44531361882121) (lf 981874339165716504) (lf 1071964470836232230) (lf 44531361882121)) (node (lf 67623924883483) (lf 8043537107742221467678) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385241) (lf 1157562556342026308) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 78068681359374) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 981886983952629915) (lf 1080956280485314600) (lf 1126030756914511914) (lf 981886983952629915)) (node (lf 1564861) (lf 8855337970971087274030) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 909808493555515400) (lf 6376054863) (lf 6376054863)) (node (lf 3326235) (lf 81366679339028) (lf 3326235) (lf 3326235))) (node (node (lf 127555698294953) (lf 900822190994817082) (lf 9076843030437243453514) (lf 127555698294953)) (node (lf 181426532761675) (lf 9372026969911710318676) (lf 181426532761675) (lf 181426532761675)) (node (lf 69826572574799) (lf 1044942872669356040) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539273) (lf 1125984577425555482) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2751668233) (lf 3539325) (lf 1098986069003108388) (lf 2751668233)) (node (lf 103366442524820) (lf 9371765728147973521432) (lf 103366442524820) (lf 103366442524820)) (node (lf 64327135043605) (lf 135247849357345) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280234678) (lf 9224263826554996965388) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1243022086335823893) (lf 900809546141335580) (lf 1044950569250865190) (lf 1243022086335823893)) (node (lf 4094074925) (lf 9297996769550045495326) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978131) (lf 1157562557281550418) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889967) (lf 1107963581577969678) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 121506572181645) (lf 1080958479508570156) (lf 945866977925742642) (lf 121506572181645)) (node (lf 1614019) (lf 9372026949020989390894) (lf 1614019) (lf 1614019)) (node (lf 663585) (lf 1071941381091704840) (lf 663585) (lf 663585)) (node (lf 3309861) (lf 1098959680723828756) (lf 3309861) (lf 3309861))) (node (node (lf 33538124849165) (lf 963880284506996808) (lf 9224480053213180903534) (lf 33538124849165)) (node (lf 1712269) (lf 88521021014024) (lf 1712269) (lf 1712269)) (node (lf 1974385) (lf 1107996566926999560) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 1071941381091901466) (lf 3539285) (lf 3539285)))) (node (node (node (lf 147337511043085) (lf 810737552788455440) (lf 1126015363751493668) (lf 147337511043085)) (node (lf 135252682408119) (lf 9297870667660967264284) (lf 135252682408119) (lf 135252682408119)) (node (lf 134705007206549) (lf 17247387690) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812360920) (lf 693632410759413774) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14429905049) (lf 756694358199435294) (lf 108856349179946) (lf 14429905049)) (node (lf 1564735) (lf 9297942731852075089960) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 76968229961736) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 9224281842053018107918) (lf 2105593) (lf 2105593))) (node (node (lf 855771900802187406) (lf 981880387217866798) (lf 1108019656671526962) (lf 855771900802187406)) (node (lf 5302198343) (lf 7822347328837284118582) (lf 5302198343) (lf 5302198343)) (node (lf 16241934498) (lf 2818883592) (lf 16241934498) (lf 16241934498)) (node (lf 3522863) (lf 8560199058696801173524) (lf 3522863) (lf 3522863))) (node (node (lf 104465417232526) (lf 1135020368882270286) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300559) (lf 130852689133576) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 639588116256112652) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 9076689881661633511450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43432789811215) (lf 1144003925214478352) (lf 134148203560998) (lf 43432789811215)) (node (lf 12416622761) (lf 7822257242551085383708) (lf 12416622761) (lf 12416622761)) (node (lf 14564384979) (lf 141302814277682) (lf 14564384979) (lf 14564384979)) (node (lf 140204713140411) (lf 1044913185855143950) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14563877013) (lf 1144003926154002462) (lf 1098987168514752554) (lf 14563877013)) (node (lf 12819292319) (lf 9297969755648862617644) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 882783596853706760) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 7231817312605183361044) (lf 3440913) (lf 3440913))) (node (node (lf 3691323431) (lf 1116991674574110772) (lf 9076707920249398837318) (lf 3691323431)) (node (lf 99135754527527676485861384) (lf 8855419042361449857082) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355079848104) (lf 127550328487944) (lf 136355079848104) (lf 136355079848104)) (node (lf 3375425) (lf 909811792090529818) (lf 3375425) (lf 3375425))) (node (node (lf 7583703057) (lf 1080983768276009050) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 78073983025166) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 76969169682444) (lf 139104664576213) (lf 139104664576213)) (node (lf 3441009) (lf 9224480007033692536858) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 10000375941) (lf 3187075) (lf 135247849406500) (lf 10000375941)) (node (lf 33538661834789) (lf 9371765723749927010320) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953392339) (lf 1157555956453589018) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 891789696731332620) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 97316511015053) (lf 1144003925751349272) (lf 909835981346619430) (lf 97316511015053)) (node (lf 138001528610971) (lf 8043564129339985739806) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 1157559257941311558) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 945833992576647182) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944730714125) (lf 1135014319756378152) (lf 1044942872669356082) (lf 15944730714125)) (node (lf 2105535) (lf 9150512897748741242926) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 1098959680723648520) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 909808493555662868) (lf 3490077) (lf 3490077))) (node (node (lf 127555698294953) (lf 981886984287633466) (lf 9076897073632771997770) (lf 127555698294953)) (node (lf 981897982089117834) (lf 9372026973210245202010) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076637231) (lf 1126007667169984520) (lf 61030076637231) (lf 61030076637231)) (node (lf 3293515) (lf 909811792090578970) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 1098987168514752548) (lf 40133852274697)) (node (lf 134153036538004) (lf 6198817663272125448220) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311307530389) (lf 8657387558) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445950812216) (lf 9224281840953506480140) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339658901) (lf 954852741669879836) (lf 1126015363751493670) (lf 99516339658901)) (node (lf 8389107757) (lf 8043735266125826129950) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905947) (lf 1157560359734657128) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118619886) (lf 8781532962685419290638) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 8117414157133615890572) (lf 1144008874291871788) (lf 1107996566926999602) (lf 8117414157133615890572)) (node (lf 1613893) (lf 8043618184630142189620) (lf 1613893) (lf 1613893)) (node (lf 2105565) (lf 2550431752) (lf 2105565) (lf 2105565)) (node (lf 3424553) (lf 909808493555761172) (lf 3424553) (lf 3424553))) (node (node (lf 103365905588364) (lf 1117002669690388552) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280788394124) (lf 8657354760) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13577380161131920359472) (lf 1108000964973576200) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3473751) (lf 7305793443383040573466) (lf 3473751) (lf 3473751)))) (node (node (node (lf 86321394720901) (lf 900827137522073616) (lf 1099009158747635748) (lf 86321394720901)) (node (lf 3825655833) (lf 6862963500321660567580) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406036) (lf 141301337702442) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 7453178238191565750286) (lf 2056315) (lf 2056315))) (node (node (lf 14362787992) (lf 819744752982736926) (lf 134148203626538) (lf 14362787992)) (node (lf 8523341883) (lf 8043618178033072422952) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 882782497342062600) (lf 138003407855771) (lf 138003407855771)) (node (lf 3285391) (lf 9003056021156922195982) (lf 3285391) (lf 3285391))) (node (node (lf 270361) (lf 1116988376039227438) (lf 9224263857341322543172) (lf 270361)) (node (lf 963883583378350274) (lf 8855401025763917086774) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 62129453998121) (lf 111055640772616) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 9224317874148572020756) (lf 3277107) (lf 3277107))) (node (node (lf 1071961176731410574) (lf 1080980469741125716) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 141303753916424) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 666609713080860684) (lf 16577880275) (lf 16577880275)) (node (lf 3228003) (lf 9224281848650087874586) (lf 3228003) (lf 3228003)))) (node (node (node (lf 43433863667727) (lf 774708756306296856) (lf 108856349179942) (lf 43433863667727)) (node (lf 16711622825) (lf 9297996768450533867548) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 141303753916466) (lf 135804116164807) (lf 135804116164807)) (node (lf 138005018534075) (lf 1125977980355772430) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 32437673631771) (lf 810740302842593320) (lf 1071967769371164714) (lf 32437673631771)) (node (lf 17114325151) (lf 7379517380278345973806) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1044913185854963720) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 81366410887188) (lf 3178773) (lf 3178773))) (node (node (lf 26940786663461) (lf 900819991971561526) (lf 9224317901636362715206) (lf 26940786663461)) (node (lf 128107132035271) (lf 9372026955618059157562) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 137447141097480) (lf 7449960491) (lf 7449960491)) (node (lf 3506497) (lf 1107970178647621658) (lf 3506497) (lf 3506497))) (node (node (lf 16174686383) (lf 1144034163059310682) (lf 16174686383) (lf 16174686383)) (node (lf 1712335) (lf 1071934785297694734) (lf 1712335) (lf 1712335)) (node (lf 136905641074869) (lf 76969169698828) (lf 136905641074869) (lf 136905641074869)) (node (lf 3539313) (lf 108856349081636) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 122889) (lf 3309947) (lf 111055640870948) (lf 122889)) (node (lf 64324987412517) (lf 9372026932528314974224) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970819895490) (lf 17247289380) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775308983) (lf 1098955282677383180) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252850316) (lf 774708756574732316) (lf 1098987168514752550) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 8043600158137004769310) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 1157555959674814538) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1107963581577904142) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069837) (lf 819749701120606252) (lf 1126007667169984562) (lf 51129237069837)) (node (lf 2105533) (lf 9371900848231422787630) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 84664945688584) (lf 778321) (lf 778321)) (node (lf 3440927) (lf 1098959680723795988) (lf 3440927) (lf 3440927))) (node (node (lf 1342130966160048171) (lf 1116994973108994106) (lf 9224416987425234813010) (lf 1342130966160048171)) (node (lf 14832722117) (lf 9372081028500401651824) (lf 14832722117) (lf 14832722117)) (node (lf 140203907735727) (lf 1071965570347876360) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162451) (lf 1098962979258712090) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10403029131) (lf 734170311808974864) (lf 1071967769371164708) (lf 10403029131)) (node (lf 65424767508531) (lf 6862900449926877265948) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319301) (lf 141300532297766) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554777) (lf 666610812726706190) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 117110136348821) (lf 981874339434151964) (lf 1126027458379579430) (lf 117110136348821)) (node (lf 12685107357) (lf 9298140884738121613342) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 1157562559160598638) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061708850118846) (lf 9002902898769591320590) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 52231030431771) (lf 900815593925050414) (lf 1098993765584617522) (lf 52231030431771)) (node (lf 21743960133) (lf 9150548929844295155764) (lf 21743960133) (lf 21743960133)) (node (lf 1777825) (lf 108856349065224) (lf 1777825) (lf 1777825)) (node (lf 3244331) (lf 1098959680723894292) (lf 3244331) (lf 3244331))) (node (node (lf 25841409253391) (lf 954876381639639118) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 17247322120) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192074449) (lf 1108013059601661960) (lf 132507192074449) (lf 132507192074449)) (node (lf 3391835) (lf 9002893898167406329882) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11611021453) (lf 963859940119330832) (lf 1126034055449444388) (lf 11611021453)) (node (lf 8120639541) (lf 8043564128240474112028) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 141303619682346) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 9076491716680959082510) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31337759285257) (lf 927831144039825438) (lf 909834881834975274) (lf 31337759285257)) (node (lf 4228243487) (lf 8855337967672552390696) (lf 4228243487) (lf 4228243487)) (node (lf 1126020867820241050) (lf 1044912086343319560) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3449251) (lf 9076870019049658892302) (lf 3449251) (lf 3449251))) (node (node (lf 1319065) (lf 819754099167117364) (lf 9224281871739832057924) (lf 1319065)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 134148203528200) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391797) (lf 9224443974938138624020) (lf 3391797) (lf 3391797))) (node (node (lf 3288719401) (lf 1144030864524427348) (lf 3288719401) (lf 3288719401)) (node (lf 1071971074416656582) (lf 666609719321985036) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727597867093) (lf 693631310979350540) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178857) (lf 9224317877447106904090) (lf 3178857) (lf 3178857)))) (node (node (node (lf 113811198828687) (lf 810737553325326360) (lf 130849266090022) (lf 113811198828687)) (node (lf 67624059232283) (lf 8043735265026314502172) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108004270019068102) (lf 1157536168062566468) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135045111048782010) (lf 891790796242862094) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1270064576834273307) (lf 927833893154439208) (lf 1071972167417741354) (lf 1270064576834273307)) (node (lf 516145) (lf 8855256906177794457646) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 1125977980355592200) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 891794094777729044) (lf 3408153) (lf 3408153))) (node (node (lf 57727649128487) (lf 963870386754863158) (lf 9003083073541012045894) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 9372026963314640552008) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2072817) (lf 115454224252936) (lf 2072817) (lf 2072817)) (node (lf 3195205) (lf 882790193923670042) (lf 3195205) (lf 3195205))) (node (node (lf 11879653521) (lf 1144046257687216240) (lf 11879653521) (lf 11879653521)) (node (lf 1712329) (lf 882786895388745748) (lf 1712329) (lf 1712329)) (node (lf 1117027414004367540) (lf 945832893064986636) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3342709) (lf 130849265991716) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 581647) (lf 3416479) (lf 137447141163044) (lf 581647)) (node (lf 93091568025198314593337364) (lf 8043483061248158040088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 141302814277668) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371822294) (lf 8560181039900245147660) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 29139004497941) (lf 810737553593761820) (lf 1044946171204288550) (lf 29139004497941)) (node (lf 4094124085) (lf 7896044219945569435678) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 1157552661676752978) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634747966) (lf 945833992576712718) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85837127663781805736230924) (lf 954857689941966892) (lf 1071965570347876402) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9150566940944269787182) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 891797393312530440) (lf 761937) (lf 761937)) (node (lf 3178789) (lf 882786895388819476) (lf 3178789) (lf 3178789))) (node (node (lf 26941055131685) (lf 927851487487967304) (lf 9076870068527682142312) (lf 26941055131685)) (node (lf 14832722061) (lf 137449759055994) (lf 14832722061) (lf 14832722061)) (node (lf 139654084812974) (lf 945866977925742600) (lf 139654084812974) (lf 139654084812974)) (node (lf 3293523) (lf 891797393312727066) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624369291) (lf 878294295977984016) (lf 1044950569250865188) (lf 13624369291)) (node (lf 11437512784544570728498) (lf 7895918118056491204636) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119311307415701) (lf 141303216980006) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 8781316789903305113614) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954862087250813060) (lf 1134996726765027356) (lf 1108019656671526950) (lf 954862087250813060)) (node (lf 16980091061) (lf 7822203205952626606120) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 1126035157578367094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056889) (lf 8560199055398266290190) (lf 1056889) (lf 1056889))) (node (node (lf 10551960982613844549646) (lf 954858789453594670) (lf 1126027458379579442) (lf 10551960982613844549646)) (node (lf 14295801989) (lf 8043618185729653817398) (lf 14295801989) (lf 14295801989)) (node (lf 2900074) (lf 130849265975304) (lf 2900074) (lf 2900074)) (node (lf 3375405) (lf 7453376399873705295892) (lf 3375405) (lf 3375405))) (node (node (lf 91277957943850287122169870) (lf 1080977171206242382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 141300800765960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145137) (lf 1126030756914511880) (lf 16175145137) (lf 16175145137)) (node (lf 3408225) (lf 7748524308352129875994) (lf 3408225) (lf 3408225)))) (node (node (node (lf 6346382602072256233604) (lf 1080971122617221136) (lf 111055640805414) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 8043600157037493141532) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419557713788998) (lf 141304022384682) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13946297033705294348346) (lf 78068681310222) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10330573028833030774804) (lf 981891931754414110) (lf 1126007667169984554) (lf 10330573028833030774804)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 78067741605896) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 693635708891643924) (lf 3383707) (lf 3383707))) (node (node (lf 160532187643941) (lf 954862087988478004) (lf 9224444001326417690692) (lf 160532187643941)) (node (lf 57729796874309) (lf 8043681238323460374586) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 107756703268872) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359035) (lf 84665214205978) (lf 3359035) (lf 3359035))) (node (node (lf 3288702993) (lf 1117010366271782998) (lf 3288702993) (lf 3288702993)) (node (lf 1071970524325265550) (lf 693632416597884942) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1675407239156768852) (lf 7748326142271943819276) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3244399) (lf 9076870025646728658970) (lf 3244399) (lf 3244399)))) (node (node (node (lf 927837191354318991) (lf 900809545872900120) (lf 891820483057057830) (lf 927837191354318991)) (node (lf 67624193450011) (lf 9371927859933582409756) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901719) (lf 1157555959272161348) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084797) (lf 1071934784022036494) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 120409073885339) (lf 963862690173468712) (lf 1108013059601661994) (lf 120409073885339)) (node (lf 466993) (lf 8043618181331607306286) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 81366679191560) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 1071938082556903444) (lf 3522841) (lf 3522841))) (node (node (lf 57727112224777) (lf 1116992774085738550) (lf 9224480031222948347974) (lf 57727112224777)) (node (lf 1044953874766045382) (lf 9150666037728258162766) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16913399980) (lf 135247849472008) (lf 16913399980) (lf 16913399980)) (node (lf 3342661) (lf 1044919782924927002) (lf 3342661) (lf 3342661))) (node (node (lf 32439284441139) (lf 1144052854756982908) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 1157540562887917588) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 1107962482066243596) (lf 69827109511255) (lf 69827109511255)) (node (lf 3277175) (lf 3355787300) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 1335435) (lf 3473785) (lf 127550328487972) (lf 1335435)) (node (lf 1482805) (lf 6198817656675055681552) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 88521021112346) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684412239320891446) (lf 1071933684510441484) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849072140) (lf 1080953530968047640) (lf 1098986069003108390) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665754) (lf 6862963501421172195358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 1157536168196784198) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 882783596853936142) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 981886983818403978) (lf 1080971124227833896) (lf 1108019656671526954) (lf 981886983818403978)) (node (lf 1564857) (lf 9150485876150976970798) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 945837291111350280) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 81367216209940) (lf 3375389) (lf 3375389))) (node (node (lf 15570698409) (lf 927843788759089210) (lf 9224416983027188301898) (lf 15570698409)) (node (lf 181426532859979) (lf 9372081013107238862932) (lf 181426532859979) (lf 181426532859979)) (node (lf 69826572574767) (lf 1071964470836232200) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162443) (lf 84665751126042) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899151881) (lf 3359103) (lf 909835981346619428) (lf 4899151881)) (node (lf 134153036562613) (lf 8043618169236979400728) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400632852) (lf 141303753916452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 8560199054298754662412) (lf 2039929) (lf 2039929))) (node (node (lf 1243039680132481045) (lf 900827138327379996) (lf 1071972167417741350) (lf 1243039680132481045)) (node (lf 4094074909) (lf 9371783745845017919518) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278171) (lf 1157555961688080488) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578889919) (lf 1125977980355887118) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8117288054694580748428) (lf 1116987276527599660) (lf 1044946171204288562) (lf 8117288054694580748428)) (node (lf 1630403) (lf 9372062977818008420398) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 1098962979258581000) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 1125981278890704916) (lf 3326245) (lf 3326245))) (node (node (lf 11068316686594672508940) (lf 981894680869027912) (lf 9224480056511715786868) (lf 11068316686594672508940)) (node (lf 1810629) (lf 2416189448) (lf 1810629) (lf 1810629)) (node (lf 13577380161132323209264) (lf 1126010965704917000) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3359063) (lf 1098962979258777626) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9731940491) (lf 819744752043212816) (lf 1071984262045827108) (lf 9731940491)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 141300398063658) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 693632411296284686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905055) (lf 774708756708950046) (lf 111055640870954) (lf 14429905055)) (node (lf 4228341815) (lf 9371729708147047514152) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 76968364179464) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105585) (lf 9002956941965119864846) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 981891932828155950) (lf 1126034055449444402) (lf 1318945)) (node (lf 5839069255) (lf 7896134305132256542774) (lf 5839069255) (lf 5839069255)) (node (lf 1908841) (lf 3355754504) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 9002920916466635718676) (lf 3162419) (lf 3162419))) (node (node (lf 130854635831471) (lf 1144027565989544014) (lf 130854635831471) (lf 130854635831471)) (node (lf 131405666967751) (lf 141303216979976) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 7453124193896525578252) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 9224263834251578359834) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43433863553039) (lf 734172511369134104) (lf 135247849406502) (lf 43433863553039)) (node (lf 12416622745) (lf 8043618171436002656284) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 141303216980018) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067032763) (lf 1071934784022020110) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14564139161) (lf 774711505823563816) (lf 1107994367903711274) (lf 14564139161)) (node (lf 17114325175) (lf 8043618180232095678508) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 891790796242665480) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 8781343814799604269076) (lf 3457297) (lf 3457297))) (node (node (lf 3691372583) (lf 1135006073083625524) (lf 9224281872839343685702) (lf 3691372583)) (node (lf 114912455614661) (lf 9150566947541339553850) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621220008) (lf 130849266024456) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3408193) (lf 945840589646364698) (lf 3408193) (lf 3408193))) (node (node (lf 11879702701) (lf 1080983770423492698) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 882794047180668942) (lf 7583965257) (lf 7583965257)) (node (lf 134706483601589) (lf 1071933684510392332) (lf 134706483601589) (lf 134706483601589)) (node (lf 3457393) (lf 2818883620) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 13221601413) (lf 3219847) (lf 137447141097508) (lf 13221601413)) (node (lf 33538661834773) (lf 8043618164838932889616) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056162730178) (lf 1157560354500165658) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775538359) (lf 909804095509250060) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 114910844559503) (lf 734173611149213724) (lf 945864778902454310) (lf 114910844559503)) (node (lf 104466222637210) (lf 6862999530218191224862) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 1157562556476244038) (lf 14564384969) (lf 14564384969)) (node (lf 16980598973) (lf 1044913185855193102) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537051025429) (lf 1144006675268616232) (lf 1071964470836232242) (lf 33537051025429)) (node (lf 1548473) (lf 9298086850338686091310) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 1107966880112607240) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 945837291111497748) (lf 3522845) (lf 3522845))) (node (node (lf 32438747504683) (lf 981891933633462330) (lf 9224480033421971603530) (lf 32438747504683)) (node (lf 14027415749) (lf 9372063002007264231514) (lf 14027415749) (lf 14027415749)) (node (lf 69826438094895) (lf 909835981346619400) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342667) (lf 945840589646413850) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 1107994367903711268) (lf 40134926016521)) (node (lf 1098981675520925844) (lf 6346391615862070296604) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785989) (lf 17247322150) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445145505848) (lf 9224317869750525509644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117108525703317) (lf 954870333855924252) (lf 1071984262045827110) (lf 117108525703317)) (node (lf 8389107741) (lf 8043744273325080887326) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 1157562558757945448) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099734106302) (lf 9002893891570336563214) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 810743601377476654) (lf 1126010965704917042) (lf 1302559)) (node (lf 178126521434181) (lf 9150422829054728552500) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810593) (lf 2818867208) (lf 1810593) (lf 1810593)) (node (lf 3506473) (lf 945837291111596052) (lf 3506473) (lf 3506473))) (node (node (lf 1433647) (lf 1135017068199903304) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 17247289352) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1126015363751493640) (lf 16175194345) (lf 16175194345)) (node (lf 3490135) (lf 7453367395972985421850) (lf 3490135) (lf 3490135)))) (node (node (node (lf 95117487743109) (lf 927831143100301328) (lf 1108016358136594468) (lf 95117487743109)) (node (lf 8120639543) (lf 8043555121041219354652) (lf 8120639543) (lf 8120639543)) (node (lf 9002984002601856041108) (lf 141302814277674) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827377979483) (lf 7748326143371455447054) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117659959279768) (lf 837759151492251678) (lf 135247849472042) (lf 117659959279768)) (node (lf 4228309039) (lf 8855274917277769089064) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 891789696731021320) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 9076842997451894620174) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 1135002774548742190) (lf 7748542345840383574084) (lf 270353)) (node (lf 113263121064130) (lf 9371909859828724056118) (lf 113263121064130) (lf 113263121064130)) (node (lf 66527500509225) (lf 115454224154632) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 8781695095570539806740) (lf 3309875) (lf 3309875))) (node (node (lf 130854635823246) (lf 1080980471888609364) (lf 130854635823246) (lf 130854635823246)) (node (lf 113813078204559) (lf 137449758998536) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 666609713215078412) (lf 16846315731) (lf 16846315731)) (node (lf 3260771) (lf 8781596019677272358938) (lf 3260771) (lf 3260771)))) (node (node (node (lf 96217938927759) (lf 878296495538143256) (lf 111055640870950) (lf 96217938927759)) (node (lf 16711622809) (lf 9371783744745506291740) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 137449758998578) (lf 14430134471) (lf 14430134471)) (node (lf 1144052860663513306) (lf 78068144455694) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50029859676187) (lf 819747502097350696) (lf 1098989367538040874) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 7600878309163263246382) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853149) (lf 1071934784021839880) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 81366679322644) (lf 3293461) (lf 3293461))) (node (node (lf 31338833174565) (lf 927841589735833654) (lf 8781695123058330501190) (lf 31338833174565)) (node (lf 128107668906183) (lf 8855365006862502707272) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255266891) (lf 107756703334408) (lf 8255266891) (lf 8255266891)) (node (lf 3522881) (lf 1125984577425539098) (lf 3522881) (lf 3522881))) (node (node (lf 11879686313) (lf 1117024659922944112) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 1157555955648282638) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 882782497342275596) (lf 139104664330421) (lf 139104664330421)) (node (lf 3178869) (lf 111055640772644) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 319497) (lf 3342715) (lf 115454224252964) (lf 319497)) (node (lf 64324987412501) (lf 9372080975723843518480) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970954113218) (lf 17247322148) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204310421719) (lf 1125976880844259340) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 936845490254913678) (lf 878296495806578716) (lf 1107994367903711270) (lf 936845490254913678)) (node (lf 137451571470490) (lf 7379535385880762466334) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 1157559258209747018) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 1125977980355821582) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 85835946946058649289785356) (lf 837764099630121004) (lf 909835981346619442) (lf 85835946946058649289785356)) (node (lf 1515697) (lf 9150548926545760272430) (lf 1515697) (lf 1515697)) (node (lf 1056863) (lf 84665214124040) (lf 1056863) (lf 1056863)) (node (lf 3473695) (lf 1107966880112754708) (lf 3473695) (lf 3473695))) (node (node (lf 1342130966965354539) (lf 1135009371618508858) (lf 9224444009022999085138) (lf 1342130966965354539)) (node (lf 1663173) (lf 9372081032898448162936) (lf 1663173) (lf 1663173)) (node (lf 132507191861423) (lf 1098987168514752520) (lf 132507191861423) (lf 132507191861423)) (node (lf 3195219) (lf 1107970178647670810) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624254603) (lf 734172510832263184) (lf 1098989367538040868) (lf 13624254603)) (node (lf 34638307680295) (lf 7379409283991684235292) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 141300800765990) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554745) (lf 666610813532012558) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733705035423876) (lf 981891931620196380) (lf 1099009158747635750) (lf 810733705035423876)) (node (lf 16980091067) (lf 9371927861033094037534) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 1108019657409740916) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 9076689875064563744782) (lf 2105473) (lf 2105473))) (node (node (lf 10551960966121102983182) (lf 900827139535339566) (lf 1126015363751493682) (lf 10551960966121102983182)) (node (lf 14295834821) (lf 9372026952319524274228) (lf 14295834821) (lf 14295834821)) (node (lf 2105553) (lf 111055640756232) (lf 2105553) (lf 2105553)) (node (lf 3260715) (lf 1125981278890770452) (lf 3260715) (lf 3260715))) (node (node (lf 61026049810471) (lf 954876383787122766) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 141300398063624) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074417) (lf 1126027458379579400) (lf 132507192074417) (lf 132507192074417)) (node (lf 3490139) (lf 9076680874462378754074) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10537246853) (lf 963877532305375248) (lf 3355787302) (lf 10537246853)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 141303753916458) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 9224065669270903930894) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 48929945329673) (lf 954852741804097566) (lf 945863679390810154) (lf 48929945329673)) (node (lf 8523341871) (lf 9371846801737359360040) (lf 8523341871) (lf 8523341871)) (node (lf 1126020867820175514) (lf 1098955282677071880) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3482023) (lf 9224443971639603740686) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 837768497676632116) (lf 9076743947946906239044) (lf 1319057)) (node (lf 57729259987013) (lf 9372026953419035902006) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 135247849373704) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 9076897043945958047764) (lf 3424565) (lf 3424565))) (node (node (lf 3288719377) (lf 981902377450422358) (lf 3288719377) (lf 3288719377)) (node (lf 936862535504150670) (lf 1157506477490077708) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867061) (lf 693631311247785996) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211625) (lf 9003056027753991962650) (lf 3211625) (lf 3211625)))) (node (node (node (lf 783713206245908618) (lf 819744752580083736) (lf 134148203626534) (lf 783713206245908618)) (node (lf 34638576115755) (lf 8855419025868775440412) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 945863679390810145) (lf 1777753) (lf 1777753)) (node (lf 1144052310303523002) (lf 909805195020779534) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1270064576834289691) (lf 927848736896958504) (lf 1098993765584617514) (lf 1270064576834289691)) (node (lf 516129) (lf 9150404811357684154414) (lf 516129) (lf 516129)) (node (lf 2072797) (lf 693635708220506120) (lf 2072797) (lf 2072797)) (node (lf 3424537) (lf 909808493555646484) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241161) (lf 981884785264377910) (lf 9076870049835984470086) (lf 57727112241161)) (node (lf 972891882211819716) (lf 9372062992111659581512) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16980517037) (lf 127550328553480) (lf 16980517037) (lf 16980517037)) (node (lf 3227973) (lf 891797393312628762) (lf 3227973) (lf 3227973))) (node (node (lf 16174686377) (lf 1144046259834699888) (lf 16174686377) (lf 16174686377)) (node (lf 1974481) (lf 909815645347594260) (lf 1974481) (lf 1974481)) (node (lf 1135041812513849524) (lf 1044912086343532556) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3162487) (lf 134148203528228) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 581671) (lf 3441021) (lf 909834881834975268) (lf 581671)) (node (lf 93091568025198314593222676) (lf 6862900447727854010392) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 141303216980004) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822262) (lf 8781541968785162420236) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 1071967769371164710) (lf 46731190542357)) (node (lf 4094124077) (lf 8043618172535514284062) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1157555960211685458) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 1044913185855258638) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86322065875085) (lf 963864889196724268) (lf 1098987168514752562) (lf 86322065875085)) (node (lf 2105521) (lf 9298140893534214635566) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 909811792090447880) (lf 729169) (lf 729169)) (node (lf 3195173) (lf 909808493555695636) (lf 3195173) (lf 3195173))) (node (node (lf 33538124898341) (lf 954873083104755784) (lf 9224444021117626990696) (lf 33538124898341)) (node (lf 1663117) (lf 76974471086088) (lf 1663117) (lf 1663117)) (node (lf 131957436039342) (lf 1044946171204288520) (lf 131957436039342) (lf 131957436039342)) (node (lf 3342675) (lf 909811792090644506) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155085) (lf 774708755769425936) (lf 1071972167417741348) (lf 1155085)) (node (lf 11437512784544570728486) (lf 8043492070646436053020) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134704738771093) (lf 141303753916454) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641238745) (lf 9002677718788222386190) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 954862087519248516) (lf 1135014318951071772) (lf 1126034055449444390) (lf 954862087519248516)) (node (lf 12684992669) (lf 8043564134837543878696) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 1157562559697469558) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 8781559984283183562766) (lf 1056881) (lf 1056881))) (node (node (lf 10671579279) (lf 954870335063883822) (lf 1099009158747635762) (lf 10671579279)) (node (lf 954873085387358340) (lf 9297996782744185028662) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990851) (lf 134148203511816) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 8781541973183208931348) (lf 3391789) (lf 3391789))) (node (node (lf 91277957943850287122137102) (lf 1080977173353726030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 141301337702408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16174948529) (lf 1126035154961088520) (lf 16174948529) (lf 16174948529)) (node (lf 3440993) (lf 8560181047596826542106) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1171471) (lf 1116982327450206224) (lf 115454224187430) (lf 1171471)) (node (lf 12416639145) (lf 9371765730346996776988) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822150) (lf 141300398063666) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13946306040904549089338) (lf 891790796242845710) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10330573028833030774792) (lf 1080953531370700830) (lf 909835981346619434) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 9372062974519473537064) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 78067875823624) (lf 8389369947) (lf 8389369947)) (node (lf 3326221) (lf 693635709025861652) (lf 3326221) (lf 3326221))) (node (node (lf 160532187676709) (lf 963869287243235380) (lf 9224480030123436720196) (lf 160532187676709)) (node (lf 57729259970569) (lf 9150485882748046737466) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355549880520) (lf 108856349114376) (lf 136355549880520) (lf 136355549880520)) (node (lf 3391803) (lf 84665751076890) (lf 3391803) (lf 3391803))) (node (node (lf 7583703085) (lf 1135024764781297750) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 78073982910478) (lf 1712209) (lf 1712209)) (node (lf 1675407239156768820) (lf 9224065668171392303116) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3285391) (lf 9224443978236673507354) (lf 3285391) (lf 3285391)))) (node (node (node (lf 927837191354310794) (lf 927831143637172248) (lf 909834881834975270) (lf 927837191354310794)) (node (lf 32439015923739) (lf 9372026939125384740892) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401625) (lf 1098986069003108385) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227619420) (lf 1098956382188912654) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 120409073901723) (lf 963877533915988008) (lf 1126027458379579434) (lf 120409073901723)) (node (lf 1056825) (lf 8855274920576303972398) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 81367216062472) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 1098959680723779604) (lf 3244315) (lf 3244315))) (node (node (lf 89464347826477860678582280) (lf 1135007172595253302) (lf 8781596046065551425610) (lf 89464347826477860678582280)) (node (lf 1044953874766045380) (lf 9298239990318203011150) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1957999) (lf 137447141163016) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 1071941381091803162) (lf 3424585) (lf 3424585))) (node (node (lf 1378133375436881971) (lf 1144052856904466556) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948497) (lf 1098959680723755028) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 1125976880844161036) (lf 69827109511223) (lf 69827109511223)) (node (lf 3375481) (lf 107756703268900) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p42479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a8c04d8ac90d821b145ac86c716ae1b0c5ad86b70a6e0c8418f86d514be052c27382af25521a1c17e881b10461b4c36c87e30e1a16b408e83eb007e026450646d5a5461b1c361857d15921b043628b5916ae1adc955863110061b543f292a1141a4abe0f283eb0b594ab61548686a557096c12a8a25015a2ca2951c9830d8e1b0c2be86c10a5a0c8418a92ab2546297c02d812ca5472b2436086c516b21b0c5ad86b70a660c8418d92a904b64a8a955c6c10d8a2d643618b5b0a6614b42e985d5089a2d2a954c2af09ce18c434392a790024a9640e881aa54703a451252a18a6e0c8418f805501314a7e2ea848309c618c421387a110014a7694c8334a5371b1436385608d9314f436487c8a5331df4393815e96831c943bdc7b90ef5260e36386c30afa1b043628b5916b626044c1831b062a0c348d585450b9e48dc59485d718d22d028d5c5c90a891fde402881e8dfb1b6c37e47738ee620343fb4ac98d8e1b045ab86c516b2152c5648547235532766578c930962327265dc54706fd2d061488b4098d332ec62a828118d14a5e19892958a7a1dcc949c80d0f914a4627382af02324a3e38686d910461a1a946c315061a19b4149528b8502482a944c03902114a1e09f8102a50b14dc299800f06fd4a0e2379272a50300e4005527f833646e293ec6c10a7549ee2ac864aa4f307bc0c14a51a4f20a8c14f8a50a4f329341568a6ca4ef0c0c3179275a4961da2939c32706a5498e1fa9262a4e30c340a2526f8a4e1a7c92187baa4db054c277853a904f209c4148818a4d7496c2695269862e499e18381c4a4cb171c2a25263866e0dda92cc4eb07164962930c33709e20eb292fc38b07ad1d9e3b38302a4bb15b48dcc53d2372065292cc3ef24b214ea92dc4110826173c26b433f864a0cfa922d245060549661b483d6a4af0c9c00552558b3a0f6a929c03500b949462e5861ca49f1b6c3e3524d8d721af456f524b8daa200a918c5270e1220743de4117a462045a39fc81d0e7d49260a984f900b604aa3d0c81d0f411f0e36c87c30a4d491e181921f248b1d94921c829104d49061c584d2a08b4114259903a8eab20743aa46ff8ff61bfa91fc2831c0148f62ae864aa47707bc15c81ac8eaf20143ab52398b96151291bc2b9044d48d615c81ef064548ce1fa833706fd48c638683030db21db2621cc4518860c8a917cc2b185e0c8a916c2db051d48ae3ef8736a4531e243cc52278f72205290ec2af24394896194838c8d471ae428386a2a4471a94312475d90521d721a6c3270699488635c850b0d45487e35c86a2a43b1aec2738303023a1d9c90dc81d0e11486635f85ab242f0c0c3f387e90ed52e0e3cc8b7f8ff620423d3c8290f4d2b463f0879190521e42367c79d0bc61b3c3f947cb8f9614f2567c6c70d861b045c1858716fd2b2e36386c515a22b2c2a48acea41b0ebc8ec46d18da21cea8f1c57323c30e248f081988e571b443954beb88de0342336c66d0d8e1b042cd830d0d861b0418a91e30cda48341e883cd17d5483618686c30d8214b418a84d30b9e4832901c6c70d82166a3c4c7fb0f1119b636186c1062a0c3433691e3851e19ca39ac73502b61b2c3904b13883e2bea393c6d10e4d1b362b691c68cdb485c336852d2406128c36286c10a660c7c18d830d038e478c2e385cb089231b41228c6318ce31a46228c5f036e107c3668b150bfe2c4a90bc52d24060e5c26946c98d921c740af52158f321022909c41f24231024907c335237b474c3ca4cb18022002a376c80d0dd9323608680f4984f11542054c0f8bae17545dfc203169f48242044b4d8f721e723e7c7cf0a792d1e2ed8afb8a7a10243e7c7cf0f371f7c3cd466da406478c2e385cb0cda2bec00b8bbe965f0dac2af4afb861a0c6c122852d09a60ca42518b2f15f632c41c583971902303c65c86c70d8214cc23a8c8d08ae2d345a78585168d303e8de840b0f2a1b243b9833106aa0d3a57dc52d09a62cbc186831b048a303c57d8b45802e2f1a57dc4a30d8e14cc296831f061a071c366838b072e1124623841f16891b3636286c10ada06dc29e8afb15ee1f3c2fe86cd0f36102a607ccb3181e315c2b6827f23d52cbe11d8c0f165e09fc62b4b2f8476128c65c86c50d860c6c18a8c27044e47c410a874f165e2cc436785d50f3a10228f1c6c30d82478a906c28f0ce1482e205820524131e743dc874ea40f0854902c17302b9480e36186c10b9e478e8f18670a40308ec8f5c53d23d608125a2cb4515e216245a44beb8036007c5f551ff847608128fec7cf0a7947ee10a91f123f3057c3a391f7901a1c728fad1f123e747ac29e51f1842a080a8f7d1b70f1147b629e820323d71f3c8f4c7df0e99479e8dd8196a3cb180c59351d9a3b20e228f1c315061a0a3a8f0c73923bf1ee43c651dda3b20e1a8edc00f239946c62b691b0a3b3470c3c451d7870e0cd48eac78723a720343b951d18d8a1b04236861ca39f1b1c3608b1b164216141c451cd8066002a8e5c01f1891472639a8196a38f14f48dc8198a38b1fec39a51c38d9647063e6853c95d71b143618aeb161a175c58751bf88de105a8dec45506a546c68d891bb8a7a46e639a91b78ff61f32394c80f0e5146d60db91b38ada06628d8c1b7033146be62781b7194d46b61f381e30a9a16aa8d5c31f063606128d4c34b06e9) (ReplayFast.packedGroup 6 0x1b042968039062a0c840958a8117c231943628b970a6e14cc18f831b013203a45d18a17145600ac016804115c22de4574926324762b7219dc04b0d861b043628b97064214dc299852d063e0c6c18a800f002204b404c822f01d22a0450b8b3b145602746008ba30bb200b45c3833b16f1324640d8be18d861b043628b97008e0c7c18d818d15c2152c5f04c658d8e1b145974c05801a2d6a5c8c04b0d861b0419085330a5a0c6c18a822f01d22e442298b3b145630040508b8697c3012c6548c1d0d861b0418d8315044e319410a8b3a97432e84602801717c1301600a8ba19742006c5d74bfd8b9a47425fcc1830ac11e1636386c50a660ddc5bc855f14191bae37587710f092fce04f84e513ed2e4602586c30d821b145cb85330a5a0c6c18a822f08a62b7659d85d9170d27fe3f586f78f8a1ba22fcc1e507d6021a025c04b06360c542fc8225192117e656e83370d861b044ff86b70ba61bdc2a383210636012c29980e914561b145cb8b6b0a5a0c545c3809f150204b402485f895bb1b1437b86c70abd1bde02586c30d821b145cb89fd13fe011c19085330a5a0c6c18a86f7025204b401a80e914562b745bc8549178600b450b804d00152b7636186c10642012c18a852d0dee04b4094803513fa27fc942800a8def1b04361804b0d8a2e5c02383210a6e14cc18f831b0dee03a41bf8a2b16f215245e18031031a2b8237bc6c10d86012c37b8b79008e1b0c36086c5172e15244fe89ff064214dc299831f063603a45e18a2b005a285c04c91db012d1bde36086c31502012c1908533063603a45158b8d0dee012c36286c30d8214b419b8399170e17c404f85c717fa30145fc84d109622e42025cadd17e6012c006928f8d861b044fe89ff001549d60a582af176f139c9478bb6a37f052c94845f98d8a1b0c18d8315237e002c19e82250bf146fe18d8315044a4ad25b5c14d04b6122c06e92c50c6129f6411870d8f8a1c32537c5c50a89291e5b58a7d14de03cc5234b6ba4ea2a9c0778b6a871b0c9c1e7838c8e370c9c2e491be8db71b6c38d52bb8a96096490bd2170b5949d607880ed156d49c6142819697e70c7c18a81ac972b0c9c2a24b93987632b411d8c64971b0c7c18a8b8c808f0c54023831f171b06b456e4b6d82962db25c4c4830296096c04f8b6d81c21c2408c4b25835a15f255cc2af09ce1a0c953862c942b09540a5848b013a03724fbc14d25751bde36286c3086a17242f846d98606037c3b48567900a1bda14ac7690605011e36386c113ea27dc2b3800b0d8e1b04190831f061a00cc01a8295038a49c45928ab900c6011c50a45678d8e1b64362831f0636060c2b3856125090a5636186c10d8e2e542968315061a00cc01a803717c219b414a84d717e62db432a8b8c970b1b1c360859c966f49d41814a7f829a038404586dd8dee201437246d9807e4b1c36386c113ea1b0c5ca89f70d6e002c36e8049013629fc0a584e7055e2edc38686d910461a1c36186c10d8e2e543628b930baa175c5c280b1166d1d6e36d875a8dbb4b1c01f86c70d8227d44fb8321062a0c340058033006a00dc024927114fe2ae496492cd05fa03145c4850925961b72388c1b918791b7636186c10d8e2e5415784e702961adc18a830d02361c1c38686dd0db21c4441181390d060b2c326829516d94b3636186c10d8e2e5415784e702961adc29682d1259a046c383870d0dba1b64388882302721a0c281864d09ae2e32966c6c10d8e0c5418692cb81da0a3c5b6475990521d62964c6c10d8e1b0c5ca86c517260c6c18a85d30bae08a459b52c78a660c8418d800d01d14b1640486fb8f8a1bea961c1d90b5946be8d78c3aa55b30d462481b7191531f66238c7d036e30c25dbc2af02392dd62eb92ac941b28345db4add8d8e1b0c2be4ad78d8e1b0456b854915b92b5e36386c115ae2dd2960cc7b0f754afe29386e78dee20143df46d78dae1b9a95ec7e118f720a438847f78fee1e8a639c0730b392ede6398c7b06b62eda95dc0e10e1204723a4c7490ff3203c3fc52b9880e482410047738ee60cca95bc6c50d820c6c18682450b8a11cc30e52b58d8a1b0c2a085f29453157c0c24347868e0cca506ca0d06be28a2959c4b125152d065a0833295bb153c56e4ad78a962b5a958c0b50be128a61ac8c888acf1b1c36285670d822e4c5148add16ea153c0188bc2a5571b1c36285370a660ddc2af52a3a3de0cc2950c33523df2d040ae51c98db61baa365c6cb2391324636286c30a6614b42f985f90b92112a5adc03500152d66190831f01312d5e11b921896a709145a5c23b05f92d0e94a83348f931f2429e4b298a7a47bc1c24ac986622d040ad47098e12207437a4a5f8dae1f9a512c6c50d82187a506cbbb176e0d5c5e14781900e1fa43c049838136114a398c6db0e61206e36386c50abd1b5601b800a8da700f4005451f8096002a17ecac90d821b145ac86c716ae1b0c5ad86b70a6614b42be898305fa146c28f8483090e122c5a58b43144a0cdc224844b0ba602bc52f82af0d0e206c36992a10fc628340f285ac85fb260c36186c10d8a2d645ad86b70a6614b4951809b05fa174c2ea85d716962ca422480b1016a0e5c5128a5f029a139c15786d50da61c2440d81190d0a03ac2698b53096a200e25b8c908dab1b043628b5904b6053437a80dc85fb)) (q (ReplayFast.packedGroup 6 0xfa45d14ab98d762ae219dc14d06752ba60a58bb694571aec95448298656496a40ec48517e5203e2728b88901b1aec94f4805829648723f8c48517ad1fbe35e8b6a8fd3053451547df8d762ba23ebc6bd16e91f1635f92c28f731b1493d47b784ca48d23b8c6c5247918c635e86308c5f1af4317462b8d7a18aa08dc14b023504660a58118823b052c08e469f8d721a7a350c6b90d411a6e35c869a8d3b1ae434e462d8d7a18b2340c6bb0d01022e0a7808a810f053c04345a78d7e169a2d6c6bf0b5903860a680e081b7053406d40dd829a037206cc14d01b1037e0a680de8d071aec34146878d761a1a33fc6bb0cfd1a1635d86848b531afc2d447458ee21d12387c7710e1d1ebe3e287b68f071f143d747638f8a1e0a38cc7c50e311d463b187508e0b1d8c38246f18ec61bc236fc7630dbd1c0e3dc87028ddf1ee437747938fd21e4a3a1c7e90e851eae40287aa8f4720143d1477f900a1dfa3dac81d0f691d7e40e875e8f6720a43d947d58fbe1fc2380c7df0e011f4640787d68f8f20343f747c1901a1f5229ec7d10a79149e3e385268f7f1f0429347bd8f7e149a3ddc7bd0a4d1db63dd852686071db4181476b8ed60c0a25cc6bb0a02193c26f84b8a3b70c948ed4137829204da09cc149027104ee0a4813a8113053c044413d829204f25d0c3e717412de63618b78972f055c5cb46e985521ba22fcc14f0bf12a062708a80a3c31afc95751c3892a498a8dbc26524f146b61fa9260959f3244567409982ae0262049c157012502460ab8090812f055c04b412982a604a204ac1570129049e0a981268257054c09545c38d8e170a209c32b082510461958410881f0cac2074cb38ae60e1a617c6bf23590d461938350869f0c9c1a744158656105220bc32b082d03a60aa80e88c971b1432546b58d821ad2324c6c50c91191e36286468c8b1b14322414582a20512359c6c10d651ac636086b08d5f1b0435746ad8d821ab2349c6c30d250dee0ab837a8ed30afc924472d82fe0c0c3b488050e59302e102874d032d1dbe1818527249e1dba3b2c7650605302618187710edd2f8610281990e9b48ac3a64811802e34e23fdc13f00f10d4e19383d306a51f360ca816302b51e7629e91eb0fa21f343dc87fb0f3a2044947840a971700e49604b8189622dde1c4922908151f7629e91b70fb9073e0dd81b920b507260e48309039d16462b485908fcf0fac29387c10fd21f9c9574b738e3a056a5b8c019175d2dbe1958b5f8b9e15125a8c6c50d82011c5c0854916e51e3632f92270f192c562b4856f19292c46633823b19652b4e09f92888f5b1e4c3f487ac958b1b1c5628ad30a9e152c5b74ad38d8e1b145be854d16e12b2e2ea8b148ffb1f7c3fe48138fbe204a55dc6c515752b1636386c515a52b0e3628b1115952b065af8b5119152aee5608ac51586152455d47118e2206d40dd8c508e231c446174b5f876a0edc6434b518766325238ec53d25261c72401cb511006302a5a8c4b50962302259fcb3f250a1b0c17e8b3f0ca22d425a9c6c70d86011c5c5865116c912e625c869f0f6e1f144184b238d8e1b045f04b178ad21a5c58b4b198ade12dc1c44b178cbe470c4084ac18d8e1b145604b118a962d7a583c1a1032d2b7e22585f095af2e4c36286c1008e2b5c56f854d16ed2b162a5854d160d2afe36186c1158e2b143278abe95832c8c560854f1609205e09f80d08e771cec32f8763102d1f3e3e7840a961f15c492f4b0d8ae2471a585cc57063e0c3418d8315245e2d4c6214ad995b2322a56dc5730d861b045888b0f0ca2193c8f04ad9803e30f2569cad915b615245694adf8d8a1b0456b8ade8b231a5c2c84af38d8a1b045794b038d8e1b145868b0b0a922c0a579cb17163217fc2fe8af296331b043628b1705fa180458c52c1827e01fa95ac19b0af91f6e40787da97270c6c186824517260bf2948c7b90f1a0e123e9c7d30a794a3e301865e967f1b0c17e8b3d0c9e2cfa942c6570caa012a93fd1cb245d497e14291c6a3cb49fc2be51d18ae62ca2654c357066132462c78589008d3036606828519693006032806715192f865818b730b0e2dba5ebc14b013e095c0704ba3805a07740208a7e8bcb17942a24ba18d7e078c2a685ac972f07c404a4b1795ee479458b437b87fe07e404b437986f214c41bd4b9187da497a5c3c3f509d614ea2d5c6bf0b552de62f784f30d252cee36182690bd6191a096c15302592ba6157868495c3123c1f7853a95bb149c960813c9503052c15080f1023128ae23f80dc942f052c155804102391e16189831107f2014c04c46e98d76138c2ed86868dcf085410d8f2a8d6f1724195843908290cee12d848b0643149c37380dc80970c840258ba100664a3a025c04b001a2e42190c537063e0c8404c804b174214b418683ad00760cec1e7807b2406071a19dc6c10d8614dc3c2804b9742017c36186c1008e1adc19085370a6614b418f831b062a2f842a38c6506764a3c019803902562a040a58099142e07941f592af0fd61f14374808915ba012c0748a2b005a027c5bc9263170d2b7636086c30a5a2e8419d928f00720c54190803302562a0429b831f0d8a1b1c5f08099142e011c0a5805f0d6e151c95787eb0f8a1ba42fc804115d231942998c910ac2498c91d80be80972e8419d928f00662f5c0258c010d86) (q (ReplayFast.packedGroup 6 0x2d342c04b238a9232ba578cb490b0e2bc2580c47324e52bae36386c115d62c0258ec47306a1186630c846f0ba12c4618f831b03052c16651869719492bfe62e869718ad2bae2c28afe8a3f15ac5944059865a1b1c361857d0a8219b419385370a5a2b6c1d680590a3d2b6e36186c7073e2baa2c0c5810a792b66140857124012b5694d8ca6959f30f411886c50d822c442398622958b1b14360804b171e175c2ea8b4f04012b0e36286c30d822c8458e8b1f0ca2303a560cb85168a30f2508c7cb0fa21552336c66d170a2b62336c66d003e2dc2336cb850cda1b1c362856114222c8c9558ac30ad614dc1ea92ad159e2b02561c3b1186a005c5dd4ac198924ab456d8c8e94232c8c6438019177919b65918537170a0f543368a1119292aee0db91b89423321c64985370a662ef41be835b160928361d48b8c8cdb2e1455d8a0d0a6e2c8c1ea866d17de2b04508466d958a2e1455d8039194e322c29b8533063e0c6c1be8bc706b606346538c510d8e30f460b866d251a2b546068ac29607297c4174a1197de329c64585370a660c7c1be8bc7012e0d6c1d48a1101062f62562cb851576329c29b8b2307aa14cc18f831b16062fbc560837d031a2b12581ca0d075214dc5c28b2307aa2d6403d4abb964614dc5c283d50a662aec1be8b0495d70c7c18a8b24959f14dc5c28b2307aa24e436386c3187615f492f8c55075248ec5754abb8ad62c8c29b8b8507aa0d5464483b115762c0c61d8c4e95772e148d78537170a2c8c1ea8acf19120ec41aa856b141a2aec1ad8b510b0e2ccc5e8864f23b12cce36286c716fa26f419286c30a6615f492f85450752173c2e5923b08ea2ccc5bd85d70bfa32e2644c3550a6e2e1459183d5191247949568b02a3cb31242b58c9118771b1c36191e4941b30ec299853706ea2e1459183d5141a2c1261dcb85194e307c5c28c51164632542b98bc30e3a1b1c36192b502b52f0e0b98c3c964730ec5e14abb957632445624b098f2620ba582c6c70d822c8c6488b050b0a2c2261dc39725552dce0d08b7297872e1456c86c70d8615f45c28397033630ec5e1525d8502302a61dcc3b18924ab492e4c3b98760d5c00f8c3098770c7c18d8315061a007c618922f0ada4a5a5e1cc8900322f0a60ec357252d305e5e38ca702ee30f260acc15183a307c60b81b715752ebe61d8bc302e62eba61dc17102fa30ea9d4c5990d694e9e1318648a74b049c09582bb01794e8e27484d6a7430ba40a24be984d603a25f3cbe717d214ea9cfc5cf099a10529ced095273700646aa539985c64e5e1308244a72b01e40f58098a727005c6c053919eea005c68d538f87620e1297ec27f25f94e361aa8350a7173ddc00c8d14a71341b49c3c0191a8d4e166fa80331cf1347600f8d1ca70737540198e42a703005c660537fa54a1d9a9bec06701114dee00b8d94a6f30b7c1475377899a4c5a9bac2b1051d2d6e1958b5aa6e7005c6cb5371802e33529b7c2b903ce0c8a568c3bf15a216aa9b6c6290aa94dae2e385ef0ce94da600b8d70a6cf08ec0b45365883e178a9b1c23b04014d8620f8f14a6bf00646a4535d802e35d29adc0171b214d661ac8d229a3b005c68e535787e20d3a922d2450d414d5625991c10a7a1e245a692c2a49349245eb535388aa49ca9a8c01719dd4d3e2cf81f900f54d3600a8d4aa6970fe45cb5349880e0d5422a8350a60f4c1c3c753478c4e17c29a2d2f51fd94d0e68a827f1a8d4a4e9498388a68311bc941835107de0d4498b836f26354cfe2e784150826118498d533d878e4c0a99dc67105ce1ad299cc2630c8d4cde00c8d748d971b2c3905335832e4cce3a68202a663128c6595029803e40a2997c435067d4cb60da8cdca65711bc1a85329802e34f2993c3af25054c9621984148aa318a42a8523d86aa48f2991c5cf08294c862b1855f04da191a98fc0191a9d4c760b98cd4a637130429d5319886a104a98bc5cf082d4a7e8e98330865f101c3cc87950f12474c1c2929f065d4c561d88b28a6270dac96c834ea6230e24987d22908114c362118406a6173e749738fc2a613005c69940458662011436f877ca60f1b440ca530584b61dba981c367069d4c061b5834ea5ff06e40ca52fd84762f8297dc71906054be6925882ca5ef1c643b052f5802e34d2979c36b06a14bc67f680191a594bbe2b1855f04da4bb62488646a5d74a943f152e9864a1512973c21504014b9612292e384c2032a970c35f1a394b7e31485e0a46b48d429e52dd8e9e080296dc13f00ed4b4e14592d2a5b30ebc59452d7842e080296ac3f9012d4b4e1468322a5a3127c05e46618cc21512967c4fb058604b2966c801254a1a0a965c2010bc24b263e38746a47b48f41a752c782fa056a961cbd70712492622a9248a58312cc1a78351075e11541c4922917ad4aee5a68724a5730f4c1a752af8426498a954c423042e4ae294fc35525270ebc1a7528f8e6a0652944c5c70d1619d293dc4212455498e8fc8200a4c300d400783250015497e1929264a4b71f0c418524f86aa0d3a2a8c6050aa21a542d2859aa4930ebc939523d875e0e1291acb4d080d48ae9078406a44f176c101521d806a047c08351d5864e2d6a8e7c38523aa0cba5f9c20702bd2f5e259840a976f16a452f87be974707ac04b4b8983c64aea08bc14b022d2dd62b591ce96d7) (ReplayFast.packedGroup 6 0x16ac52f8806962b470429e878916232d341c483af184e49ca585c455160b48349394aff850a066257cc5ab13fe02223fdc0390ff52bde239824495eb2da40768a7a95e70a045f04af18502471a577c4b7050a478a375c6eb06c52bb68fb815c95d712cc2044adba4961ef256bc41f06652b3e8f482009597003408f80be954f04bc0d7807e941b00ec03f481b8372471a39ac64f154d1b1e1bf83508d8b00b453f46c38ef60cca360c457246914b63688198863f17ec34f431b98f604e218ac7c70f91064e1aa932a808f28340238adb0d82324c0c98c7506be2ef2186c2810331011e5778acb008e0c3496c85730ad63142186d24f0325011e02381af0d8e1b0c18f831b062a0c340e392030afa0ebc0cd852d24fd1b060c983551035147e10d815c83271b1436186c103262bac28f8aef0e6a171c338866f0be217cc13984a30832081c5df8c448e6b064c5758aef0e6a15ac6288acba4062b2c5f1801517692b2e18f831b062a0c3456747358d8e1b0c18f83150afa1cd41d481ac8e6b3154623841f0c3114b62b98ad68a3f147c90183af1596064c8e88c5c8a3f2bac565852d15b610042688193008e06bc18f830d196a147c62e81cb0fa647043688735033212cc1398ad318212bae5658aeb0326011c5768c5c95d7064c5758c4d15df011c576c1af0ae630ea575c5cf0d821b0c3388315061a19bc266828e95ab1d448f8419395b628345658c9b15b631d46258c1906621df43bd87270ea2318456d86c30d8214f456a8273032619c40af85c7042a325a56acadb0d8a1b0c10191f1040e325c2e385f295972b2c56a4ad7a60e0e1256ac047063e0c3456a81c68fbb1f742c84ad58d821b1c2cd83af15b6312c2b78b28959f48bc1e991ca959715c402381af18752b1e58185a8958b11bc20b4ac38ad214f2560d29906611cee2b881948cdb0d5458e45378e760662299c09900f1011e56d804683ff107c91a4047808e19b41938b850a6e14cc18f831b141a07fc0c1929b06fe30545d785450d8e1b0455fc905121e161c4744a2592a616144a447358f1232ca0ffc1ff008e2e1436186c1192a314465a866f0946160e2b991dc85fb1cd40cb41ff970a1b1c3618b1505fa32546288583075e307c51292b502b61c940ff8720944b2e140b58bc315a91c4663d813c8b070bf45c28a250e222fbc326852d0b062e2c26b458385fa2e1464a8b15170a3144326866d06360c541868291159e160c1228b3e944b2e1417e8c51170a325458a8a250a7a477c6594a25a50a471a401d2a50f751f3e8f089ff0bf1188e01c8101009a01da30cd29506650bf632682fd0c322bfc5854619861a0c5418d831f05fa310c625864d0522011c33686c50d861b042968bfd144a18742688c4d046211542588b532416102c3cf87510402081c30c8ac50be631a230cc587157d0bf63268315061a0a445c28b15008e19b429687cf05fa2ff451284d10c310bf65c28b1518da326414082fd0c451f3e50685fb0d2e14dc2998b1125360dfc56b462395d62ca230cc2310b0631842c5c28123d5160e023866d144a1b04362861d08aa08c45fe8b850b06327c631828117c2081464892910e9d160e258928b18ce102c3cc8789071232445ba45818962102a149c4b10f9d07fe8ef91c507124a140cb4059a3e60802025c21503fd011e0258059170a31f41cb8ac1009632445c280470b96147c1498b29186d147e2b58b1519350a4e560804b036e0e5c28f8c4a808f1b1c3368c65072e0a4c560804b19221b1418d830d048a011c2c3858b0b02160c6308c37192608ec3148b548b072b04336804b05260e5c63280471922162c594451f9582012c17ecc911651011e18d830d048a32440238b9305fa160c28f85819652326228fc6290a7a47f43e591df0ffa1f44302845506a20d542aa8161070a30da149c0591582147c50685c505261864641451f80b232041cb8c971582012c648851e8527171c2e28c850d2e320a025c0590cda1b1436085330a5a0a4c0258b270b022b0c5fe85c50c4619b4360852d072e31942688b21193a319436286c1164e011c18f831b10052b0e36286c105262c9c02380590cda0c7c18d8ac3190631944018cac95871b143608293164e011c02c866d063e0c6c30c8c651726200e2a5818b158d188e640844915951866618831b061a09145a58c5e8b030a4c02c831b061a172c50682451862317c5a58c828527016456086c70d8a1b0c299852d06360c3414985c70b9e172c1228a0d1862317c6418449190208ec5788af70baa2be2149c0590cda14dc299852d06360c342c092b70c3209145fe927306a2188c1498c3118be320440183cf00362f9a401cc790a5a31d426884b115850a4e36185410cda0c9c5c285370a5a0c54186839706720f6426892810526200c57e8abf8ca22c7a311cc41002e2f422c0c059158219b436386c50d86188c22a847308de2c1457b8af515f216142c08aef190a0d2c6328b2315d9188e33680590a820c9c5c286c50d8214dc296831f063649cc579862306a2320c65f8c3f06720e5c6328bcd03160f6465681772502135c55f4b0580b22b04361866d0a5a1154239846f160a2c6c34b858119060e5c64c84d109622c7a58dcc41197e08ec638458195822c1402c86c70a5a1a5c3278c83072e1344205858116352c961c584d08b03)))) (q (q (ReplayFast.packedGroup 6 0x284a9edc15102a6292c0768a84979729bc5e553d58056095c045811318112f2e29a83190c92055c5078155144e16bc2ac8acd16cf00ac59ecbcf17961a5c5e24b2b86164f52549c10515262d9a57ac10502a2054c57a4ab38a6a0c64189852f0136027c04e8229089a2caa549c15102a62aca52dc10502a2054c59e8a9301de296a9ecc27f047625aa367c2150d9e101a9ebc57b00b94ea60d086c8974b19d433985cb27512aee2b68aba820b05440a9810517491f762b487dca7ab29bc35853d38b9a11b420b53d187a248929e7c1e50b512ede0f283eb176d4c1624593048c131a5c304470b8e16022a9e6c6330abd4f2e3198560a79308ec02c52778962477255bc25b091649da39ac7350caa194455b47358e6a2a7a9dbd2a50d092cfe37e91c9276d29ee2878b3e826b4b343184111826a0fac0f2876f0606044437d80dc826b079409a410d83ca122c12d82af021a04d609a813306061bdc37d8a7a821b0abc27383eb03ca122c12d876f0a4e04c48e485f9021a0cea9e3c98d131e054454f815305b20b4452393c316794ee637d86f709124ee29e2c53502a2095c1298a85152217b43b853bb8a6a0c640a88833104a1a7c2fd86470ba617a49dd52858a6a0c641858611250a191a9dac15111b623740a982c7059a2a5465ed3c3148d327e12b81e100560c0c64f86f727691a660a8815301da237446d93c3148e055c50583eb054214d418c81471676192499c936f156a19cc2a385d3197a1a0c410882314be1f0c34c8c90a78714d41858613250a4ce29e0c30b277f1ad435993bd8b9619d29ddc68315694ee601683e9276f03849dac10d0115327e01581e1193e03829d9c5ed14e94ec63de87ab08b54ebe0a8815301e603c432a8a44a75b055c0a88a0903ca2a829d5c15102a62a8c0778a6a94db05440a98a6ca71f055c0a88a0907d60f9455085931531286e0a8815302aa286c0778a1e94f717e408680dc94f3055c0a3815302aa299c53d8a79140a287453b827504fa1aec12d81e507d630243f685a8956729e40768ab2a6df03b42738ab4944305440a98155144203b450e53418dae1daa99fc24d26374bec09e530782a2054c32b865115e92a960a881530c9e29b65368aa4a5b306dc97e52d38ad60a0c25b8b190d2e1e3295bc4f1255b31e419152ab89d64a2294dc4ef02514a661a79273204b0d5422a8c7298d731ac77f8421204931ae20f84231de5056e0d0815a8d8f48bc3634c3984ce02c45e0c49901d12ea661c8bc102e62ea261cc17102fa30e2612cc6b042a3092948c4830baa18b2946c4ef02554a1693286b0a4ff11ec2828526a4df016c628526d84d217b4325525f83e2026292cc4990891110621d8441064548be1a883ef24e52e5e15c82248b432e5c1f983ff0b4148362e58676a4070fb491251f98b8e1a2433a51ef87e2170a8f6c001250d479620f92dea39715b429e51bd86d20cfa8dcc3ed0b9e2e342e79317183e10528d7c429067d2e0e2b784b108122e0c32e510d85960a2497b813a997f0dac2b14af786320544185815501922bdc0654cb98d4a166a65ac273040532be0ab8151079e01e2656d1f90405329e31985f2994b046409c8c7b0e0d328e06e8c9f8ace0a5264ec2f105e62ed408e4c07855e1a0a5d2cba5002e301a013c6ef0ef6029c013833299370d7c31483330fb21552591c4e91645326625a840a992f00e409f8ad3192b0404277812c992715ac9c74c9183ca0fac2d54c8f864e0ca42c983f107a9322e17485950d69322612d848b0dbb037c36e8088990f018c16a813c990b097c641c1e90315320612d862c98fb006c9a64c79892a12341a84c75883e31ce20391bd066530f61738c3c96f30af45bc47d98ef61f62638c48f06fd31b6344867098d30ff404b4c6398c631a41da83b7222d31a689483b32239319e176814498cb0fcc04c4c639d423a641d88e9a98c307b42be4c5f8cd61ac262ec2eb2751315e17386b098ab12c49884c5189f204b2627c35f06613136382878e98970fec2e14c49a2360d648864c4789e20c8a622c3ed07b1310e13580c898830d5c1994c3f89924c5a61ec61b0d6930ee2478b74981f303c9d34c37872a0da41914c3583de0acc14c4c318032007c6a64c2787e2165c0f685c2983f1234191458b8ae2162a60cc6a50c39305e11880cc982b31cc2cd4c11a672303e3078544981b185499c4bfd892219225f7c4710b9a104a3b8c26d0ee12f9e04e87e897c70b1c124876697b3139c952921b0e7e1a1408d8285034d2f4612a85d70c592f36173861b0d612f1e24f826f01d12f0e0fc8098977b123c24e80cc9777003405b4bb58e1203725d7c49f0c952e4e1b98564971f16bc2cf4b8d89d613c420a4047808e4dba5c3c04726812e16023933e96fb011c98d4b7b808e4b4a5bac047170d2b860238ae096e3011c92c47b7808e49b229dc0470f6d0c8e023853a8533011c191429785020a14771422d852e0c1414c422b845a0c3c1154af595ea2ad2536c0ef14d92c361408b0c96b31dec3f94b55960616aa5a9c28123d92d468f78332969f152c0ae4b4b812e01725a4c42315f52d1628782d924dd2cfe16c86a09667107c9154b27842e0162544d2430d412a1e2668102945f28bc54480f1150d2c8e20684d29643150433780ff0ce11c2e36b870a963f096c245862f1637) (q (ReplayFast.packedGroup 6 0x55c50582a10aea29dc114857b145d0be62bf81c684530fac02081a70e821cfc37b87e3011616b40158547190a2a1208ac151020a043407686bf0d7629dc2ba8ab48227055c0a88105021a03b45058153061607740eb81e5145e2a3453b8577022616549df411382ae0544082810d01da282c0f28a7702a60774517857715ea19cc39a8c5b04fe31ba087c151020a043407688db11ba0a84510814702a60c4c297810f0a26146c23f8485091612245578aad15262aa494293c5148e30249dd864d260e17a4349410f82a2041408680ed11b623745108153021e093412d8253152a2a4c54893c3148e044457a936f0ce64c1c3ef88231032490c0898507155e1854509869914ed044e0ab8151020a04340768a0b028e1f0c1f5869f14ee17ec50941118a6a0c4c2978b3b0bd64834349410f82ae0544082810d01da282c1508a210a6a051c29c876b18121d9c1818a5f104a4ee4554810f193e0444089876f26de13945568575066e29dc1bf85471679044e082810d01da05445428aa902ae282c1508539063a144408985a914ee156c2e1857515ea1a1439a85930b2a3004555411380be0544082810d01da236c46e81530a720c2c2bf83b915560f6c1a58aaf0a0e291c35986b50b96198433a4111828e04341508767021e3024412876b14be1b5c0ab8151020a03b45058153061604540438511008228bc2bd857915ea29dc34293cf0c9a1cd42bf86b2821f055c0a88105021a03b450582a102a60fac53b85750af22bd4517804117b10436082831902ae05440a38153061605544c7898d153e289c507810f022608a417c8a930d7a122c08691f91656291c16c850f02222d9417d854715ce2d846138afd14de075c031933f048a296a573c147020a054454f8157141e055451382f915261af42458229021e054c086898d131e47e45958a4705b204445b2850f02260f94032811503ba2b9c2bb8af509ce1f0c290c8230d0d04563b5876f0dae0454043410d82aa289c17c8a9309161af4114810f02ae283c0a88a9f131a263c082814702a60c4c297852116ca04340888b6905b21a4c596c661148d14860a88a9f131a263c08281530616148416c82d5148e2bf42ca8ae98d6648e435a452185f22a4c35e82290226043c0a38521181220942ba8af509ce1a1a290c157141e07742bc8ae685f71af4515863116d2202c2bb8c0903ba2b9a17cc2290226043c0ab8a0f02aa289c08285350632051c9e382f91736192c2a38b3d16ca1ee4566802b17910be608293c70452044c0878157141e05545138151153e26344c7814702a647e45958a470d720be45b281e50222302428d8485104a2d8c34385e916d10be60a88153020a26344c791f916562f2c52342298226043c0ab8a0f02aa289c0a88a9f131a263c082814702a60bfc126825b04a6296c5498b2d2786291c28782290bd617b457a8b6309ce121404f868715d2208c02087c315ce0fac17c422982aa289c12d8a93049a296c4c6898f0a6a3042089c155144e26344c785350ba6044c126825b14b630445494113862614bc2e9811316d21a4c0aa8a27131a263c29a82290136027c5b18b5f089908a60ab8a0f05f62b9c0ee810f02aa289c08281470452148428d848b142e2a4c38693c7060508a6189852f0ba6044c5b4869302ae283c17d8ae702aa289c4c6898f0a6a2dac5ae822909ca2d8c19b8b5f089108a60ab8a0f02aa289c17d8ae7176a285a089c157141e0bec573804103ba055451384e704522a4c245825b0226026c64e8804822708a454985d7165a174c08942298ba6055c50782fb15ce07741148b650d76043c0aa8a27020a14d418c81470c964f1c3dc8557159a2d7412b93b906050bee2e98157141e0bec0f282f885f715ec57a822905f315e45b2422989ce1aec0878157141e05545138151153e26344c781050a6a0c640a38153021a0fac549864b278e151c8f087eb0fda297c37b8c0927aa09345668a5b0ee24f0c5ae8a470912143c3df411386320c4c114410f820a0be417d82ab02260a9c08782af15ce2cb45b4857716ca2d9c0ab8a0f07d605545138535011629fc37b848509161fac5b18a930b5a151c9364b6782ae283c0aa8021144d2cf60f283eb242d1eee26f867e817715d4552408582a2054c08291f915621e9407788d1119e2cac52385010d72055c50484e11436174c0a381550bd217ac05d8a9b151e121404f825301091e960828ab1143647e42e9815702a2051c0a981551142228c5018a351656140c52386b9167a17a42f580bb14ca295c26e848504a60284042cc03096e12d45fb8427073e1e943d08bd30dfa1eec04280e0967b05440a98a3505b2140c0ab8a03143614d418c8a6d154a137c33f88191042490c52f869f0d4217ec2bf86490a8e4784534855916ce2922558d1f90ba6041429a831902ae05440a9815501e203cc500888f112228645958a470cae14041668ab1148a0a8c34088191042490c52f869f0d4217ec2bf86490a8e4784520855916ce28b2558c15102aa054c50c85e90bd602ec51d8a330142300a3aac15102a604148fc88b7116a2cac5238a3f059628842e9814704ea4c1c14185e90bd629d452c825301421d9c3aa821c94ef05440a98a7701da2ac2509c15102a6041418586b1148e14d418c86491442055c2d785590aae4f6c59e802b0062) (ReplayFast.packedGroup 6 0x1ee454b854702622a849d684890d7e47843f593b90f8609342808cbd14b50216067810d020a0444077815101e22a8c46888cf09c2054c29c831d0ba647e45958085148e29b42808aa5055e1a1c40c924303020bd49d686a10ab215fc2e141818ba60444082810d01e203bc0a88aa3010a29b415784e10d0e208452f88192486054c8fc88cf11a22cac5238aa50a02033c0ab8a090a6a0c640c082f30d3e17ec32485470ab204c42d68aa08303174c0888105021a03c407781511546021453682af09c21a1c412882302a647e446788d11656291c35c80cf028e30240c082d314b506060a888d102aa287c4678157141214d49dc8a970aba303a067c10d020a0444077815101e22a8c4688155143e233c0ab8a0902a62a0c01580cf23f22cac0428a47154a2f3a067c105021a0444078815502a203bc55188d1119e14d418c86470a8a183c30680ce82630fac1f48aa10aae2a5a088c10d020a14d418c815702a609d43d282290c9604440e68a1b140604c40c083eb07d229a42ab8a608303055c0a98a03149200ac0f0827b011104c60ab81531406292401581e104ae054451a83190a6a192c2a381470626017c032813114c609f453486bf23c22cf43f587ed0df61cc406c8181013608641178a5684fb14e42ab85af163a0f6a13dc15702a6280c524802b03c2095c0a88a350a060c6429a864b0a8e051c29786e50dee47242b3877f0fd616b4534855714c22e6424483650a4e038419684dd0136114c53241cd863214d408687a50c96151c082815702a2054c189815501e6280450c8a2d04ae0784015827b1482155c2d78a37178a2f2424483e904fa1cbc0c0817f039a0224372856701c2026c10d822f146507360a88153063a0c2c02f81bb039a28c213ec15302ae054450083e902aa286424485390dee1d8c044836300be0d041db83db147109ee0a8815502a6041408680f31432055c500802b03c2095c1f591e10fd61fb437b87310112006c0bf4111820a043413a83190a6a1e94325854702221dc413d815702a2054c50d8a03146a29a453081e507d6478401687eb0dee0184044427b863214d408687a50c96151c082815702a2054c0aa80f3140228645208a3703ca0fac8f08489005a1fac37b8763011200741b1427582a2054c9d580f3148508a6086853506321e943234111821a14d418c8153022229ac3d287b8822304340828535063205440a980f314862ac43dc410d821a04440a98157140a0774527810514ce07942bc8a76826704cc95f80de8317156c0c541cb8916096c36c41158cc21aca088c15302ae04345028151147e018408a8153021a299c0828151147e0b2c0aa8a1d116a22dc0a383130a5e044432682750d262cac52386b90a1e1d541dc411182a604340aa8a1d02ae281401081150452054c0868a6702a228fc1658157140a14d418c814701121bdc088827b1526191c0e58b3b23f229645ce829d060509ee0a98157021a2814114815519122872088c15302ae0434502822901121bdc0aa8a1d022232245494111822a054c0868a6702a228fc16588b5116e051c0e5827b06060a7452c827d022109ee0a9810d116a22dc08281510d722cb45ce41cb82aa054c0868a1d116a22dc126825314ba29649e18110822b08a40a9810d14ce04140a88a3f0596055c50281150a2209ec17d8a470396182c04486e10a46490c18f460b82aa054c50e815700422812291c11504f6054c0868a6715ea0a8c35d8151147e0b2c0aa8a1d0a6a0c640a386e30dee4a94181868104b6174c3238a92839705440a9810d147e055c502831d0616017c0318a55039604340a98151147e055c502806514e6018c52a810505f6291c08a827b0452299c2bf859714f62b1c53b42fb82a605440868a3f02ae281417d8a730a46018c52a85992781148e086815315ea04540a8851114ce0a8c35d8a3f0596055450e88b5116e051c99f8a5d27860ee6549825b26350bee0a9810d15ea04542718a7502a2144453382a30d7608a451f82cb02aa28740ab8a05116a22dc0a38065267e29749e18a9304b61dac36b87930112021c016803f14e246b48e1838106820eea13dcaf502a2054c0868a67116a22dc082830b0c9a0a14328867b148e1ac45378c52822b054c0868a6715ea0a8c35d822902a228fc1658155143a055c50288b5116e04140a3827b0ca2291c08a8a7300ca143499f930514ba4f0c54941158c9a0c2c0a88153020a2bd40868a670ca2291c35886b30afe22d445b811514f209f6305854484f7054c0868a6705461aec1148151147e0b2c0aa8a1d116a22dc08285350632051c3428819104620949218c09049a096c1298a5d152629649e18a470a1e1a7c3e185fb090a4ecc323422982a604345338151147e0b2c0aa8a1d02ae281445a88b7020a14d40a385230a3a0fac1f28a7714e615e42ba8af514a2045434288251812095c126825b149629745498559181d0456082815102a60c2c32686510227291c087c5930d6504360828151021a28840768113022a043c179827d276a2a4c245822915ea4dbc3ef881f0ace037c082810d01da05440ab8a0b1442044c08a810f05e609f4114936f15ea1f7c41193b91552208452f82c9151a0b1c54a802b150a32142a3855b23c229da114c105021a28840768113022a043c0a8815305922a341638a9504f6))) (q (ReplayFast.packedGroup 6 0x2ec52282a30d0a208452f93bf02a6055c0a88a010afe164c9e78a40817705440a981050042291c086806101e603c444788910cc20c4c29780ba819f05440a980f101e6223c44883130a5e19349d780bb96561a4a042c15102a604140108a47010a043403080f102aa03cc50c848b02ae280435e81470616033c17882c91462045405d8a450d0a208c3e183eb07ca290451c8595174a1aca05dc0850d7a0414086806101e203cc0a8815502a6286424580cf0042291c1648a31022a0bd40a380bb0f7e297c05d815102a615d40898a40822b05440a9888f11220c4c29784df09ba291451d86610bca1a4a089c31d06160be42d440cf82a2054c0828021148e0214086806101e205540798a190916223c0ab8a0111221af418580cf0fda0454517829f03ba04c428e84df148a15d452081130b5104c64128151028e054c29386850176291208ac15302ae05445008147022a149c1f58579148104560a881530229033e0428105021a0184078815102aa054c0798a1904b6055c50086bd028e044451780cf022b137c2bd8a44819f04140a98151021a01840798147010a1af407881571402055450c825b022228bc0108a470916223c448830b019e29142bb8a41176e044e2bf811482230a7c0ee8c08819f0214082810d00c203c40a8815502a603cc50c825b02ae280435e8147054630240f280ce80430214082810d00c203c40a8815502a603cc50c825b0916055c50086bd028e195c28082cd0042291426f82a30d0a208c41287c318120fac067c1dd039a2902010c061059a04342808657010a0414078815102aa054c0798a1904b6055c50086bd0a6a051c29c802109ba28ec2ba857b148228bc0f2829f167a30242a38549106628dc350869f066e16142fe837514720d2c51e4021820a043403080f101e602ec280808502a205540a98a1904b6122c35e81470a4e1bf40a8815502a628640ab8a010042037a05dc15302ae054450083eb0aea2902030c10d020a02ec077815102a601848fc88cf11a22cac523850102ae282427080851436096c24586bd019e04442bc8a2f055601044fb809d151e20742a285e7153504460a881571412051c55093ad07d60602067c15102ae008450440bb820a043450d815702a6280c010815102a6041403091f91142228c5958a47021a28d428181571406021450d825b09161af40a380cf022629a405d81dd0af2293205dc153028e286c0ab8a0302a228d4281811314d20b6410c80bb0221044e0f283eb0431033e0a88153146a041403091f91142228c5958a4705b204340ab8a031436021435e814709be137413d8a6d14ca29a42bd85ef03ca293452b82a5039501860868105019e03bc50d818d020a043409880cf01de054c26e8a6502ae280c0898a69010a286c0308132831b054c0ab8021140504ce0ab815314060fac0f2825b091614d429780890dca1bdc2b387eb01c2478404d854908a60cdc530413182ae054c0868105019e03bc501811314d20fac0f28503010a286c12d848b0d7a051c29391c9004204cc044411382ae054c0868105019e03bc5018503010a286c12d848b0d7a05440a3830b04f6044c52481310a4e1f0c37e8823031a29340ee8575045229b4528864d0c9e1dbc52382d50d661654529418d84f6055c0a98a031436096c245831906260c742bb8a6d0fae295c117809b01c200b40c6855b14c108a613d81530af215d4528868514d904c60868105019e03bc0a981131492055c50180851436096c35e815107ca0fa45318a610af2156c526813103ba291c16c82290221044e082810d01de09ec0ab81531406140c0428a1b04b6122c35e8151028e0c2c13a83e514c615d4536827d0c9a193c089427d81de054c0ab8a03143609ec2ba8a6d0af229440158685103e159c06f427b89be15d453642758056078410cc1330a4e4724044411182a6051c28e85790aea29445368c09104a1a12067c085020a043450d825b091614d40ab815102a614bc5048a3509c20444541802b019e291c13a822907d62a842bc8575145e19cc155804117b620744fb83a913062a6a067c15102222a0c0ab8a09010a0434082830b019e0fac9c78aa10d6a1acc2ba93bc819f286c0a88157141200ac0f08153146a138446888cf04b6122c35e8147062614bc59f88250a4e12bc067411182a2055c504810502a604449d681dd039b15e45174111821a05440a98a3509c2055c5048085020a286c12d848b0d7a051c0888a470a02073454b8219045209d41f583e515422a642bc8575184e28bc5368a8b05561a1416b937e84eb0414086815102a6291c1148501146a13840428a1b09161af40a383130a5e1f0c41187df14da1a4c33b85cf15660cea114c3130a5e19343498aa4843305440ab8a09028e151c2ad8218839b00b41f48181967e149a088c10d02a2054c51a84e111a2233c0ab8a09010a041450d848b0d7a051c08881810a8e073410cc7e71541073618585af15d1060618c831d03090446082810d06320c740888184826314e418e85930b8504460a884fd153a145446888cf0616151c08885ad154216bc35a86170a8904460a884af02a628d427088d1119e0c4c29787e3254a033e3ef8a6d0cc21a4a042c10d020a14d418c815702a2051c0a98155022203bc27080f11412233c50f88d11546033c04287710c96) (q (ReplayFast.packedGroup 6 0x4a64875856f21f14a662b88573230549b6879856921d90086010926ca50b1d445ce527f883e2e72937c3c124db0e6c191520b8962482c94c4b11a3be2c4254dc41f153549262c7865ea47b1e9c22f4b0b89622c2c14952238036395a90bc0151ab1483e00a8e42a41b12cc851520b875e4c42904c1711a552cde59b862ca39f41d400d8ea0948f291c57e47838f06117a58bc285162d2f261e792728ffb2f2430e441d883a106c3b74609a3fa1ff430451c9802a39ba8dfcff90b8a3fda8d7c5c5235d46d690f91b3827a1b6e36d8832a35f18cc2fa51ada3120f4c761502d8c66187275ace63002a34e274cc0171ac539a622a83528d1717d42f9868b089539361408f849c9719bc71dc2e10d6938de00d8e9c99d717dc2f88cbd84d22ff2657c2832401327e33c8c9e995b09fc141900e993f081c2fb4c9d8036392a642c01b1d31320610b902c98fb1d1c3e392de98df006c75a4c5f88e60d4a62dc01b20dd314e3938c1095ff47040dc91c515fd1d6e3ad880a989b0bac2cc86b29883006c7344c3784fe47ac296c7d302ce14b260cc6b30c4930462108b9c8f03092c08843638c5e1e041b14aa3874a2a8a607c56b0fa510c62128f20881f0c8c5be8431081d30360be8afc980f06e48d94c0387920c8a600ce6f07a6418a5f3c4b317cd2fde6598c4d01ed2f9e2b58be7169a49248ec4be78ad614f25f1ca7d04e92f6e2698674945f15b45174bd985020812197c32f08aa0d449398355075e473a5e9c27f23692f0e78a801b1c7d086610c8bc2973b1e7c3be8a9a945f10845ce8355145d2f3e0dc819897970a0c8744bc98c420b9c3594bc588ce0d425e1c3cf0c1d2ede2698676975f098c3254b2d965a1f4a532c57314c92e9613f8ac70e9b1d348f84b3f8f92474c59f4b9d884218625cdc14b029a02925ccc061258a037a5c4c34506612dae259853d23b22d341a48bd696d31e8c2134b678d4a19da5b2c17302b52b9e13f8ae696c7007c7f94b3d88422cf23d7c7af10452d8610a827f16bb06846564b598426374a5a5cc2f168f05fc39887ec968b08541098f24967f107c6204b3d883e3c9259dc0191a892cb63938afc9657133c9124afd8426057257ac01f263d2ba612e822495cf1ce40cb4acf802e3622564c4a3168d2b1e13f8196956f0d5c69d4ab5a03205dc7f44ab38ad22aaa3b1c17d0ec52ac62108cf8955f0d7c0be8ac8955b15b438e4aab850647d2554c1eb05312a96246844a95470eac1914aa18e4a2a7e3bd91df247a0cc254ec77b169a2a6e9a48332953305cc0b88cec952f047c05c4a9596b21782549d225152313ac26a4a8fa5aa0172546c227057602e2545c2690c952a161af8a848e831d0476285711d152a160be8b5094d30aec15c8a6906220aec15c8b4a950712342294a798562089a3b8c4b30ee129de13380b8824b049405c4a75a412101a539c35916a129c624e837e94db15b43e94a6b856e0a3a534c3f900b9198616d82988c1b0e4c33045e58bca1832533c2b50251299613f91f494c3298475f856d1d15298e13f820294c315ac2b98e9094bb480c1914a5b8b62166a52cc52b0a62114a52bc6a50cdd29567268e530762392a526c413149a105a529c5b10b3d294675082151da528fe51f8e3f04263a8a527c3ed069d2936274845294971df419a4a4982ba291e5678722948b0bac35941ab835606a414c4a438f2a29068fb91d30f8e0574199854f0bc128fe10a821b1c6d28f696485e2947712cc13f8bbe94731a9430f4a3789660e1a51ac2c70e5911462b984509467007c5014a2d945a39f2518d327163128be3dc8350945b007c7594a27802e3372510c36f143f11a41a84a1d8e4a057250dc449093202da50cc01719d5284e10a8b50941f05cc75e4a0b8ae60e22504c3cd24e5281610a93629407005c6734405a41e1012500c00d017927de23284129307006466f44518a7a1dec3dc845091bb13248dc9224914715bc38e481d9cfe1f9e00b8cf08fbf0d5430c47b988aa48d23d2c15d23ee1d1c8f8477f875e2c02228d38d0665113e2288529089d1dc698783868ec705742ec85548eab10645f747418ade15cc74b473586ae1862397c4b10ade2bea371c28123e91b66140857123e91a6622a82310c4e188233dc283096a482a330c39d0645185e1e6860f869e49cc61d92248c1b38ec2128ec68c1707b40e245e7a44a128c90845e5883e108471f4539829a4cfa29bc6bf0fcd072e0a681ca8a6b053c59e452f829e2eda291c14d156d14760a48b44895f15c429b43b98d7a2e22089c2c7022504460a7811086cb0f8493f433b853a2f8a18fc367186d0c762448b6a82670794099410d83b2043218cc25317cd0c4e35d91be80c3122c030430b87d64f3a17dc4e7180d06260088447067d061e0c48317030d0be600e8c7c85e70dcc8d742f18916320213ec5cb244509ee2e58c1884eb139c3ef422f84da1ee2114c2bf24dd086601d8cae839b0bb4358418d89361dc20c0c26f175d055e2488c0c82ab0ffc5e1415385c2317a0a8c49d17d1051e2d7856082670fac04389ff279d04c624385490c5d04560f381c482270a74124876a821b16242d5410583d2033e17181c481770c5c1888224810b037c11f87590de5018612d862e804305440a9830b020a043403080f101e6008452380cf010a144428a84ff1472) (ReplayFast.packedGroup 6 0x1074302835d0c6148a64ac89a71502229405680dd10f9290e2f190571fce150420a86b7083210d4782905904260cd4950877d02d61bc40538d4502fa00c483089590bda15923facc2b07ea123c19147b78d12178a34ccbd7245228da31dc11f0205178e61590571fce1504001800720ca18ec3db869908aa123c2f190591486417c3fa8c3b282a108c782941723e21d3c5a6840b283641742588bd720d23dc4a0c867505160c8c27c80b927f202faa0dcc3b072a2b849125417a82a30ac34c87b71876123c31d90571fce419410a854104e6505c4b0941913d619d42ea906913d2194413489ed0c22191aa0bcc2b0d321edc247863b282e506627b8322a82f30ac34c87b70bc6416461d82731486417c247863b0a8219d483484b120ba0e54191541184e6150433c9410a82b30ac34c87b70fea30ec82b8a4320be11548328fe70a82101c36789cb0f3e19e43a891f104e6504632a867520d11fd62f187f520b1290e2f190590d321edc6158541066e305a2f1c7b70d3211541aa90651856150463a905f0bc6106460b45e39fce415c83287b706aa1a6422a8c7520be0854199877d0ef21d443ea85e3282247c434c840d0cf2415c7f39065042a1504139867520d219544b08a430455504634c87b71856150460bcc3b0829290e13990570a82001c05a840d020e19d45a746998f6e0d547f3906520ae08545219059182e417c20f8c7306661df43bc87510f361f5434c85e0982f305c115863b185615042098433085a0c8a60bcfe7148641643db83550c76419482b8215185615044af8c1708321254199877d0ef21d443cd87d50bc21a6482f8417259713a419146999fce415c10a85410d3208043009066982f415c7f382150a82104c4ae841f20bd290e82b8fe720ca08542a087f50826417c521822b1e0a108c4ae4a438fea0e9c3db863b1856000c5218c170179290e3fa83a71486000c3db863b18560aec05c8c17893a0c8a5a7cf71152b0a0c8344a43844e097413380cc8feb0cdc3dbc63b1fce419482b8215185615040018a4320c21fd44ac8d450f6e0d444af905b06b2416419f841909e22a5482f845720ce2d3c93e86250c3a08c431392ca969f000c19f8499092e2e4c066855f03ee097c0c147b78fea18ec82b8fe720ca0854615854100062cec82d8c4720b22d3c4ae841f084a417c782841508c21edc05f4b4f985618ec5a74a9585e60c8a3fac003185618ec3fa905b06a2311c82c845514864184a098227062241940c185650922191c2368b3320bd1fd652190612826089c188822b1fce419482b82150006060c2b28627152a416419f8419016210dc2f0905f0fe61fd45a68751080e080422a8c16952b290c8309413044e0c440c185650c4e3f9c6a282bb0456419482b821500060d64a0880b908322a54199541384ca09a42b254118456290c83090650a82099c0588227133e0c4420f818320be1594209849117de191aa07d05b281b151c7f381871a8a0d6c0be88f2a54725644ad834312bd290e52192a2a56f0af41134c47867e2d3e2468c46948718ec8328c2b20ae3f9c001835108aa11bc82f8a4320b24adc19f4a43842a107c52184068c770fd431d90610a623f9c8329057042a0fb41a7905b07ee0e8482c8357195225644d4877d15161c9c5a789aca817416c00e8e6e8c7718ec1b692a28c7718ec29885bb26414a8e59d905a8c7718ec82d836d149d18ee83292a30c76415c7f3821507ee0fd41f68563281625644b1895b0686257c30889690b361614831540b844e50261888182a5473f9c82b821507ee157c2b0835506e205ac95190588863107c21850cb836a06ec8655407850234aaa02c3cf1655500e1e885e6a803047c547440f8b9e103a29cc2d10a7114de0a785368a5f1afc29745358d7e14d228ec6b90a3949762b8925ca7ff0ca45af53fd865248e293ac6bb24e949c62b89270821b0f8c08653198b924c62595c03d16554fee08f8100a7f3099c11351cd864e47329fbc2b3051d4fd6344866ea7e7005c6c753f18966463a9f7d0370ae6402a34cc41f042a1784203869904014fb610093eb8e9e4fa63bd8334a7cf006c76253e5879e0d3a10cc03b0431329e2e28ca6a62b15ac98a53e38b5e157a9f0c35722754ea62b693a8a7bf007c82b53dd8d1215f2334d2250cd2166a3a4c3f50645181e2fb85f1040e189c10087490c0d4f6e3ae8288a7ab10841a34a7588ae29d48ff53cf891a188275cc01b1d714f1e2e286330be14f1620c91fd193f47a44098203193e19729e1c4b321e50d1e3e4923523a60d1a8b3d3c322ce15cc87453c38ae215bc86f5179a78645e42b690e8a78715c42b490e29d133a242b88eb8a78312d48b353bfa07615a481a51438ad615bc8a153bd8ade482a961c1f5012d1e3e259879f0f1e4b0a9ddc01719c512be34b84ae9d370ff41bf4c5b98b63a6a9dcc5af0ac54ed62b787d2a76715cc84d53af8036396a9d6c25f04894eae17686b4a71f15bc585538d802e33e29b7c1f5030939b67369349802a350a304c5690c114cfe8f4856d23f94c4672d80151a5d392e3448e4b23f14c3e34485f6a5b315b496c53078036391293fc75124fd4c1600a8d448f3b0a04258879ca59341a42b49062a57f15a46b651978ea2303a608c21304021d4460850f5a32e43e42b490f4a32f15c42b69196a533))))) (q (q (q (ReplayFast.packedGroup 6 0x1504209905f24f62f5c329835d185608945cb82bd09d612b2944c3f70af949ee20d835d0bc6150400185f7017a257443a84ed1e0a108404f9059113a0b0c1d4812c97af15042f1874b0bea098c066474b84ba0332329c5e30a821d2c2f886530bea0af4112825d04ce03345eb905f0a82178c3a585f50ca617c415e82251e0a000c247833f2826351482c906106be10844cf4bd78a82178c3a585f50ca617c415e822508261184247905b28262d3ea0690608ca715044fb874b08360d742518fe720be194c22a848f08161e548fb815d02d61594a0b90608ca7178c0018541098a08843a585f10a520d74329861d0cc6135407280b901f6032a329c0e50ca51d2e2f18749892219ee31a8658898b4b442fa441b8bc6415c7f38003040e084c782841b0e9610fc968441b8cf60d7420d8c2b098a2d3a20dc67b08363f9c82b82131e0a081c1ae85e3185615043a485f709da2d3e1c883228e9313a421c84d48cf7106c834905d0ade0d7425191dc88373f9c82b82131e0a081c2f18541261e0d7425185e30832111c21c90592422417a1c1c5410d1217ca1aecc2b0a820d7420b905f08360e0c833867b06460fd41f6922f20b6115c4dc8345134519ee2f186590e92418433d80cd177a039c4ebc565102b157c3dbc1f703051d2633d8bbd06a2503a33dc74b0bc6415c2a0823104021d3c3bd867b0be217d412e82bd044a091407282e5019519ee2f1841908762d3a32cc643093e194e06680cb083b0b941224383883615041ae85e31856001c1c1861d0c6a107452e905c883b178c2a0838327ea178c2a0835d070618743198653082e417c7f39069096227ac2f5857b12c2248c0ac818712010e0e329841b0a820d7420b905f1856001c34a8659083a307482e87b720d2196c258856f102a275c8ef8383075e49cc82d83430e92269a32dc4b10ade196a20ec65920ae15041ae841720be178c00386350c4208c4173874b0f6e41a4359841d12be19ec4eb82bd1ee212c4148905d15a648941e6940a883b0d742a085e30c6a188417390570cb208c43a582010f6e1acc834869508391d2e2f190571fce150410382130bea10fc782441d8ca6001c3a7874b0ef62dfc5eb865b0ade107482e4bd78a820d7420b905f080612c482e8335072e416232cc653083615041ae841720be178c61589df13d6100c4e98659132e2f5c1918635087e17cc310922985622ba25ebc9df07ea0fb491789af17ae270a32cc65313d6106c2a0835d082e417c2f18c2b000e09cc33a90690cb212c4521905d0c6a3076901927c8ca7106c1ae85e31856415c2a080070cf2194c13994110cea275c8348659050619447b889ed02120734521863506460fd41f6922f134e26ec5ebc34320b5290e2f985f10c420aec12e80b50449194e33c841b0a820d7420b905f0bc630ac0038a43131619d44c6840320d212c425a864f0ca6262482e8f711332480c9128109039a0bb493e86b30b2610ec63c8495279a416482d8c1d20c1290e33c8a4320d2150433782e108360d742f18bd72452091412e82630be548a617085e30a82033491485f30be20ac413380b1044948a6615849f04de0c8c32483f507ee158c61a857c97af19e452190690a8219bc20d835d0bc630ac00386a520c62f5c31086350646480c917922920b92f5e2f190570a8208c41208613040a17cc2f8874f0562089420c877b088e2d3e19a905894870d74003864d045a290c08182b505220b6c0684a438c9a106c2a085e318560b7c14882b1056617dc2f98497095b12b42be47f5845a1a6614882df0205196682b800704e60a0c0838f70883713c427c854106ba105c82f83a720b2106c4e5842109ee27ac45a85e30bee081c82b85d31fce0c4c6a28659040609cc141928920d119663a787470ef647dc198802902b9106e1cd905d06ba13c41d390590a82178c27b85f10bee09a410384f920ae105c82f85d3096212cc8348f7125120a2c13982250406026c3a7877b066a100c458831313bd0d762a0835d09f213c45c684f708360e6c82e441b8a82178c2f885f704d2081c82b905f08aa000c003841b04e6080c3a78b4d17ae3dc408182b1044a030c05c441b8bc6001c944810720d23dc42b7869886bb11542f18c2b20ae3f9c2a08003000e1fd4521905f06ba081c1098f050312416491584190bea02fc2fb8491080e297482e927b075a19648fc921d169e106a93dc3f707da166c1a7906324534c5482d4659875a1a2408f822c88371504003898d0cee41a4258905d24060082203c4910c220c8c527847486bb415c3fa8a4320be11542f18003000e0d7482c8189067e3c1420c84070f2a1e7c37687510152080c0858273020e3dc414180f120d24dac4b0435da0ae1fd4521905f08aa178c7f3835d0f3e1f4c205841b02ba1c8c8f4820304e619648fc9068883b48941e683d12815106e3fa8d4502d6178c6158fe702fa41842b285630c7e12b21aec7f51486417c82b84551fce48ac93d8f05083630a461687270ea2057c0ae82030402076c14f82c704960c0c37d870d24520d740b58fe7083a5054a0bc17d1a8950560b58c2b20c2158c256c3f706451076234849120b61594654906086bb30b461482c7052a492c3b287590ece1d7c139841b0bc6174c2a087750ef21dec3fc879b0a7a102c32c9069051219dc2568695047e) (q (ReplayFast.packedGroup 6 0x2aa2623caf7188d110e57b8442a55b2bdc956435d95ee0d720bdcaf702f5307657b8c1c94bb2bdc52e52cb95ee4b2a329caf70ca5198657b8660a4f72bdc93d4aa395ee2a8a937caf724dd183e57b860e881f2bdc2074c0395ee300a306caf70c19237657b88dc8c2f2bdc30b41ab95ee06aa220caf7088130ee57b8c3aa3732bdc8dc4c3595ee30d218fcaf7063d011e57b8046970f2bdc5c34b8595ee2e125becaf716f92dee57b8b7a96eb2bdc5ba4ae195ee2b825b8caf716e149f657b927c8a772bdc29d432395ee0c8a14ccaf705314f4601d93d0a8571ae41698294a853015492f5427827e205ca12c0cb28470984074542189620e1a365c1a10d96056aa0fc3af035e478a5c0c56f17012e960d08ba4a83b08545244c73884231caa0dc17102b950660d091e6948f084c5234c33867a1052539c41f14e52ee601880a6975715cc0ca4af795ee2ee4619801917552ee657b801f002e2ee297fc56d25fd505e0c18562a82b0014001854494af172c52b541182060a3aa07c0e5087e02e2221c43d08860c8aa06c4fb02594b4624b92d0a783125c209536b8926126420951a9891e46a29b0ce771cfa0ec473a5333850a0a047af52ad891a13cc19152a7860e0c14112524785ca03327ddc2bd0d25328628586b903ca16149234b038c421ac210ec24903fa0872413c5070ca21a7c41386828dd7121c017854f0dd60222439c3ed0da70eb427b857c8a4b14947dd93c122c11496292916d096e3ef2292c4b309623f1a1dfc3290da50c061a183be85ef149418082f70a3216142d58b030d4121be43d873190de21cc005417f82fe1cc4405487390da063c438486f90de063c439487b90f221ec0054c7f857e06b2554c2e3155131de1fc83ac97ff07c40d647af8f5e1a0a3abc4030975087e40f8757043d234646788d100151e5e029879697f74a9c31844ad87fe12b25facbf518ee2fec2128ca097eb2ffc5fa842318fd2ffe20f842117fd4a8616a813a8cc309743304ac784fe4ccc563514fa3f213a42695045816e02f427a812a9f630dc42b14faf9f5e3ec425984b522a93ec68ac84b7229d3ebe7dc8fb109623eba7b2d0451ede3d9c2588f64a08b411425b84b5206549ee95683daa45742ec7bf84b7213d483690690ad1ef612dc84d520da41a12d42588f78a41b48347c2417b89e205ea3edc4eb0716135a2c8c7db0b2130b66169081210e108c7844c2d985a4d847874c2d884a10848544c2b84ce0322515c5d71455307e14e874497af0ffc2e14b4f89f604aa3cbc4f902551d1612887648ddb02b409445e38e8a20ca256c1f90129106e2e4841486bb0b8c0f6829882f7123452e40a98f2e0fb43cb817b245e416c05490590a6212b420c841b06ba178c6158fe716ea0fdc95092a302d617b42b08b4e82f702a482c835d095a106422a840d2456417a054c7970a6212b42f1843507da2f5c9818475095a178c21a8797088e106482b841b06ba128c82f8bbf1e0a10243cf875104020b1c7f387950dda02a415080a7049a47dc6148c2d0bf608fc3ac876502f641841b883f7279905ee0bd815c97af106c82b84ad0bc610d482f84471e0a0d74251841908121e7c3a8820104621e5437680a7146b034c06648a381a6032a3cbc35d095a13a420c841b0946178c6148c2d1856415c7f384410646416421f842b18f23c1482f905b08122efc3ca879f0dda47dc8e98751014e02a40af815d0666080412682a103b60d5c1ac8a348ca713a460f44ad9856194c2568797064512b61ae84a3095a1154451905f08161e548fb8bd70ca6106c2f18fe724f605740b585650ac618cc1f8834f08e949ee1ae84a3095a1154451905f08161e548fb8bd7083630ac7f383fb26d5228e1ae84ad185630ec7f38c2b0836415c1ae88a309963dc400388dd20d20a0c101874723ee05740b591e90ca612fc1918bd70ac647f42da92c8914730ac329835d095a49ec7b884c306463f9c20d88a302ba05ac61d8bd7281716ec2b148a3a0ba0d7493d8f71099a228c834536b82ba05ac61d8562a4f70d74075927b0f2e135a93dc541185612b45eb865306ba178c5be85bb0d1215f42fb8c3b154632a691d856297af000c2a08c2b095a49ec82f8c1720b241845eb87250ef632a4237905a97af3f9c830841b17ad4d1e2f882bd0449305e60b833ea4f73f9c830835d095a115420d84a308161e548fb8bd7a82e05723cbc4eb06b912b6329835d185612b482d8b7506a112b625690570a82104c82f865308360d7425185e3185649ec9a3906708ae102c3cb879f0ff21d44101820104622f5c06853478c664f1c30e84ed0cc60c8c26883c30ff912b6329835d18562dd42a0841320be49cc82d835d09464d1c205845720ce12b420d85e32546503413390610c664f343db8564a68f1504939905b0f2e1fe420d90570f3e1d441018201046203445eb85e30c4218cc93dd0610ca60d746158b7528192f5e2a0841320be0d742f1906708ae2f5c34a81cd0c0a198c9a34bd78836257c13985e30a82278c2ff89dd0bd6277c338865120d112b61ae8003095a02e427785410826417c93d86530bc630ac191922f20b62f5c2f58b7507ee157c5a74bd79856194c1ae8003095a02e4277832316ea15042f185f1245e416c256841320be062482c85e31a8a50341ac9061134618cc22b9066895b) (ReplayFast.packedGroup 6 0x13ac60c8107150215045c684fb09e200842f884db073a22f44e9899713d60aac078811b1976148438384ab0806195c63d89df13fa184435881cd058a04e4471439d89f213ac60c84f11bba0e744c489cb01e219542904ddd800e13e42758c19020e14a445088b50caa2a8c6ee47f1a78643e2290c00709f213ac60c81070a522a8c6ef44599f1a12c47c7439d8042174c1ce809b24e90e7622c8a81055a001c27c84eb1832041c2a08b8d09f613c401085f104d2174c26d8003017648fc290839d03061fc437a921b023604748d493ca8fe31fc432a888528b224028d4c0f105060a14442809f1e351fc60018007131a21ec47894630fe1148615691a90e1a1482a2cc09f090a095c06e51a98006001c08d811d23524f2e04f887aa47f150427d84f1004217c4134852901d146a63c0923e88b32a0415684f909d630642a08b8d09f613c401085f104d2174c29484db05f6206441187a70e1a046c08e809b013e116407488849bbb201470544598006001c07880ef10f62344061898b09fa100c23c8459003e42b2540c4eb0a822e3427c80210ba613ec09284f1125224746ee8a809c1329f417d4c19800e30626eec12509f624a427c8895055e13ac491854109e200842f882690ba6136c003864d255619bc17d82b105c2208c112828f0e1a026ca2c81029503001c540891718330ac43fa4a8192462254003827301e2195408382fb1f563f547cc8819104609dc2018c7b0e1a247c540809f10da030c4638503027120163c08e1704fe377a3c0c28505023762342cc0902de08cc524402189f20e9c342802109e208ac00180b904ce089c158829b062213ec09285290a82001c5c684eb13d6041c49189cb131a2a8c04d84db1516216402081dd142e1c344118781183203b446d80c1030625dc48082c70496201260ccddb083e3772545c52b01311e063418e0905023852348c13f02011a16a32802189e208ac00180b904ce089c158829b062213ec092852b0a52136c2a080070946105433a8107075600841d38f651f5e1a4444a88bd115a22848d486bb0caa03cc342888f104a03040c18099113e224c41b82c70f011a462a084f1094610541338227056213ec33a852b0a52001c010920d1eca04942be822b07560c44182809b00062f8c53b8917235203bc34888d11516191c2d780c3018230628d4c80d083e3e3c0d08ddc94ef03c453b841f19752f8e4e98989150219545f14fc9803e149265dd42f1f1d29de0788fe31f2a0a047d346918136000c00380ef01e2234406180c103061a42406cfc91fa212c47f14691932e26544c4898b12d623c4201824f02e6203227dc4f100060af427d8691045629dc113434b9126227c0b08898824b0494348834a824b0ae42788003045648dc18b8267024a06b21a5c2b90a520d2c3e2caa303590d2e3e2857909e20ae42a085f104d20894a30809b197614a455181ef03ce07c40a58541094610542e984db074e49d44e989f110c2253c48586bf07d62da44ef93cb069626bc2b1802f0a9a33521a5c52b069646a29e5c94f10c227c4003859f138601ec03385891b910d2e4f885290a8e4f2c3e7847500ce0d2c4e147c58af213e4a3084a30ba60ae42948aa3074e48ec5ff81ad0612079c3e25461a8c213e4a32c4eb1169518615c854109e217c413482250136174ca3084eb13d5518693a8cbb8572136c01f923b17fe06b418481d1062e02ec0f381f3044e026c2e9869109f213ac1d387c5197627944f58859128a0abc18983eb0d0e03ac410828f14be4aac2d4857f0b0e1acc4f64cbb857200fc91d8bff035a0c240f381f3062e089c2e9869109f213ac1d3839b0f8a052c27880bb000602e42a08b8d0136136c0038cbb0626242c4e98861129e27c41f586bf28c225fc0b0946502062da406189de96d313f4201847916d21ef2a32c541171a0a3c955920ca8c3253c4308007018a03044ef80770206238c20180631c9d32ee2a08b8d0006001c07580f101de0a3c46892ab018251923e2c52b0a5222d445e8893106e226445c946107d61eec4108a5f17421f1465d88a4a8cf07cc0d6546581d603c4906896b02ca23c2a31c64d0caa3d94906817111e15186326865505222282a2fc2730ce9517625984b117c60462a2dc64d052151665408119122e03ac9bac2df26e94a462348c7906a2126c24e818711ce515c5de8351093a21b424d892704b649cc63c891d08ee14c412e80cb05ca09142fd9459107e00ac06f86fb10124a4417889290ba64adaa2cc00300e2051404b809306222a5c1125457830e239c4368927123a150400189130bea02f42ec80a128823bfc0be8f50a8ab35446da823b1aed304e2a38ba9182605dc5d3545384b2152c317545183ca0222a27c071012d51360088437182d512e9178322a847032c06884992845512609f80caa88f040c15a8290a88b2b142378b87144250e491784c30645510e27d82c302515106a1f8d311a7e085c67c543fa87e35ec10d8cfea87f08541098d0ca87b36cc69d82151aed2d9e2e58b66a8770fb4623543988264e8c20b54378d2217daa1ac07107e650ce0a28309012d50c625891d8a85f3f541408fa08e631cc443d87ef13291cc6a178731031e1fbc493542f90e21fbc4a6542d92de25c40054c17982e104a57bc1771935101e57b8406982f2bdc60b4aa995ee))) (q (ReplayFast.packedGroup 6 0x47654584f7024a00842948541000e04742be84f109d62a8c1cd81ef035a17dc15986850cea041c27d4685804214a42a08003000e15f42788b8d09d62a8c1cd81ef035a02fc1598675020e1d3414b8685132e26244c685db1019047609281f718b204940fb81831516047427b888b013a094c0018021016e04942a0825f04da25fc4fc85f309161f5c79a8f1504762854962862c8faf176427889d2823b04940fb8a8b09ee00842a08003023a151c0c28307061e09b413585f3016e1f5c41185d70bb63182411d27506263cd401f81a101d609fc0d6828f122d1f5e04e80a309e2220208ec12503ee13dc0108541000604740c2826d04d617cc05b870d8e1a084c10d91388e1b3d4410a8f30823b04940fb8a8b054e136c2ac855b0fae3774411870d09e227442bc80a3124e068408e4ddd8dd2318627889d08faf136c3eb8487091621f462cc26b03052a2e092802109b6227454584f7117a31642a385590ab622ec45284870fad31660c3812497f7151c0c34be3814203823ebc2550fae175c5fd4a8b8042227409285290a82001c27b88bd0afa13c45c684eb07362a8c0f785f7115a22d40d685db056619d408388a1101a195413f91468feb005ca20412589ee04923a6cf37042a3d62342c297131a12dc25a8f4289f7084c10d80a32256451c7d384b71395049627881248957001c3fa4125824a008426d84fb0956274c45688f912ba05b40b78159123a1a145f184eb13951a160a582af0d760acc34280eb02321c34411830304ea0b14a2d4685a45a0a3c4b982dd02c224f2255c4fb0956008400180bf0a821a141d38f29083e3cbc20a84c3098208b479b8297132e176c4ab468589f612ac01085410bee049429484db042a259c44e88ed055e17544b2816512aa055c99c861312be17ec4b484790a0e0854931801f0342117c08e870f0f6113ee2558021000602fc10d896709f62272255c125004212ac34288ed1126028c47c4685804205b40b781730d0a1d344b380a313a51d360a5802109b61aec15786871032208441287a714be302416281b315161d34109823712ba255404f8875018a0984060801f12be0914465850908f217ec22f474d8a8217dc89c874d038e2a046304a8b925e028c49e4a8183ce071a3a6c57f0b5e169c4b180a313991a160b88021000602fc2a085f7287e2272255c021000602fc2a085f7024a3cd425581711a1912ae48588930c0e49d4075827f007e068447888e705660a3c18481ac824b008409284ab0436259c44e84f10136008427dc95d0baa027c4b28bc710e912ae09284f1013600842a085f720ee084c4ae8b8d074e30b21cec541000617dc05f8f14824b04942e980210a82000c2788b8d074e02fc6168f07042a25721a5c5291545068e3a68196824b00842a081251e2a13c42fb41258042000c27880be804314a42a0820709e2049427d80210ba617c413484f909d6068c955866f04e60ac41708225051e0a6404d80eb06960e74255857d154616cc2de81f70c0e1a146fc8ded267e080a342c1712639181e4858313112514860da817111d112ae27d81250afa0d2c01081a325560ac42a084fb09e217c413484eb0cde0b8414c828f04e613e40928207000607e49298e01073616cc1018e05232e381a1cec34b0a520e745518de2873b0e741a58529154637921cec34b09d600840d192ab056213ec2a0866f05c213c42f88269053209cc09282070a52080c3a8839d154629b46f3439d94ae19242db857c869713c427c854109f600842f8826903464aac158822509d619bc1708299051e09cc5408125040e0e740d0834b1fd20e6c7f782030ae647ca1a5c0eb01360d2a1cec09b0a8217c405480eb0697150433785d30afa16cc0fc81ed03ee392c309834b00820c4c43041a3950213ac27c80071832041c1ce803f0956181c8d481a30a42195445a804110b21a1407688db18ce0bb4038806f0d662a2c2d9859e8d0b13ac27884ab0346148432a89cb09f222d41ce80071832041c5408541171a00842e98cbb074e0c4c2108f8903423d82290c1a309f213ac5408c19073a12ac30391a9000e041c2a08b8d131a228402088490a420e6c7b281a108b114864c6803f0006001c07788d118ce0bb403780710d6609e60aa859e834713e42758a8118320e7425586072352001c0838541171a000c29081a3131a228402080ef1092234463390f900e206849128f648347136c54084ab055a00842e98683104a001c27c84eb1832041c1ce85210d76081c6ee80a918b24344807827903461a128d4c007020e23044f6899901e219542904607895613e42758c190c0e1944327898c8c0f2a0425582ad0d760e7400384f909d630640838541171a13ec27880210be209a42e9812509b6000c3418819104a490c2908607131a228402080ef1092234487c81a107363d9287cc00721f212cca1a922521e5181e2a085f1059a37740548c5921a2403c87c81a30c0e302445a816f0afa010448088590ab24dba303c2cd0a821404078869f115a08ec20186069bbb068413f901c89570e7400384f909d630640838a8109f622f44cb89eb01e212ac4fe86570a433e640d08f6e895713ec27889d309d627ac00384f91832041c2a08b8d132e22f40788cbb0806277c540839d0082218401f80210be214ac30886b1061202621cec00709f2) (q (ReplayFast.packedGroup 6 0x190431b864300420c8c183824704de09a42e9817924660d3c9cc92b528e54e662a08977130225d435884750cc610342fb5233806200ac25d8ab50a1613fc91983fd263a26cc4d381fd02a62612919c84710ca21640fe815310912ad64cd83fd109d12ee55a817102fa41ca0bcc5190a2e1444001800710ee21d4435887f0a1613fc44688850d62054c331864d10f6222c0fe82c7053a1ebc3418ab5104a05e4604437f8c6e1904321800304da09a4131826f061e0c5ca2d84bb10ee21d44358835246621b40d6805b07520e9405b837f28e64dbe017887ca46709bc25d945b106a09b4435826910ea098c43b86370c82190c2a0815928e217dc919834f10fa00bc9b79398a8e309b413784bb10d609a443a945b106a098c43b86370c82190c00185e9017a51c4a39d32f0f5d51c6017934710f93bee77681771df54f2e1fa832289774f2c25d546b92ee25840fe898ca8cb05cc69b53cb8c864d1e1fa9196a65f4cbc11d8d0f1a814cbe696821319f512eea2d86370c82190c001826d04d2098c1a784bb067e111c997934712da23cca2e93cb28aa51940b98d30a68f4d1c018802d10754d1e1a793cb28ca4e646be8d711aea4d1c22b847511f95196a32946b1a1e084c47781731a1151ae00f8d34a8cb25544769455047605cc6a053cb869e351c6a58d2d19f6084c23a92a289770d3ca2d86370c8209b4134826328ca12ec9e5946b11de20ec0168ab728aa51bc1098d0f19f551be6b783571ae1343e109823b1a1d4f2e4aa88ed28ba516455b946d27963542a36c1731a920d5c6a5546ba8ba516455b82131a1251a60b98cfa956f34d455b8d3289771904136826904c625b4479895928ba12ec4c281fd0f5f4d1c69844bb84d2190c1878307051e0a44344864d01d625642e980210a8217dc4d7844b0552100426689a709be1ebc25d54658c6e190c134826304de4ad2a31c28304fe35b295ac003017a10e495a546191ea23cc1a188fca8bb00ac018884aa8b7190c99c5459a73231249a3543787f20c8a9f7c4850912267a9e5c23b1b694f0e05482811ab13126624835b06be44229cccd3120260d6c80c536f9a8208ec69653479a8e05cc6bb532f80064cba99fc8e902b2244299cc3f9232d4c76477803112d94ad61a7847501994a9e48d8343123d491e45288b1068622a291fc0a1013a22b28f9c2a101da32928d4c3fd0645465e0108322a28f21ac0b088708db704e436d869ea2731afc0f18764a1f3142428789e2a1cf176412a862ca1b702b4112503781a2032c16d93968c17182c2cd4ee18a823b8280dc541085a104a7a8c02106a211a46014f4381764a9c0e34f3784c20b9c1224f318966269a78ec4691c0d3c1e2b98ee98152005c6b54ee1892a123c2094e0780420d3c1e3c3c70645381600f90e69bcf032c9cc80d097ef12cc13f8bf69bcb00b4015895911da15762ae818696832d040af4de3830e23b26eec0a30142219a656c9f913a617644b34c6b8a8208ac133934698c3000c003898d01de2342611c3f507ee157a40ac187093a09ac40a4c219dda3bcc67c8efb06be05dc4794c0b86f229dc6058d331a6a0d5c5c64c0b94ee05dc7f5835f171b26b42a589a894ef2414484854911e51f5e2a087d7236e17ca3ebc56510c227e44d7890b005e153c69d468793820d0c4d644f7a48e0512197c2b7052100862788020841726642c78932823b11c40e6402189ee04740108541000617dc27c80bf041631846358021000613e405f85410bee04741978eff0416028c3eb8415098613041168be91141082e343820b004213e42a085f7023a0cbc456852b000e13ac5c683ab0736272c8208de9206e12cc0208f6b10a6040c0fc813f01291a1e10585791239082e08e8541004217dc19789d3256a247480d800309f202fc77f8c6b0416083c6118c211fee1f5c26d8687073620942758b8d07564fbc4e58a7704e61a1460581d1046e3022197c32f0fae31ac08e8541082a130c260822d17d2265c2ed8988865f13ac3eb8021000613e405f85410bee31ac08e84db195a37744e988ad05520e6c1d3832f1df2517477b432f98d6047410b9017202a3fa48088573003e0cbc8094ddd823a3182656c9eb0bb6272a3ebc541004217dc635811d00063ff480582170fae3bba635c4f709f213ac2788021000602fc4ae85410bee047420a8c61874e2cf25f4d33314f92cf663590212082109477c4a7da03a32b47b74a778a82001c08386751ec9208e53e81188e0712dc142898c823b13c408e8703104629dc5a28a8ba19a086c78d4a7780421504a1b48238042000c3eb47038042000c27887030faf13e405f4703804213c42a087d7286e1c0a3ebc02109e2257429585290a82000c3eb8415182e2df4261822d12ae208c2128ee11e4e0a0c78d4823a18643741418f888faf0084278895d074e10c621890d708463c72381c5410e062e3487b470389e200844ae83a709f72cf486d411d89f204721a5cee904263e9a117cf47042644aa092c7390e0603d208ec4f1151613dc010811d024a15042fb83a712ba08bc1a5880d004215045c684eb073613ea117c021023a25742a08a8b09ee17dc4b381250a5215f448987d7045e068443a8965013e175493a480d83de1a123ebc021024a000c05f852917d11a1615981ac89f725842a0800712ae19d40838a771f5d) (ReplayFast.packedGroup 6 0x4b847df4a8d951a02f2a52c311062e089aa51c25d0191528669c82151b55527e18a85e0a2cb11c42379164a93b4e9405c417b82f61052a4dc493017149f6917927c98d3132420a467383d631a2277d443025213bc339547d8a0e51f2a15c507285552660fb825f05312ed604f84e517691c2e50b80410e15525e352859c847f092c0b0823e86030f841804321829a139404f832082ff152c0bf9452968f2e84017854d168d178e287806d0b1e46d20a9d21f0bc606fa086c10d00da0b540a94ad187c62b42a4ac50105a617fc34f92f90c5d046e27382af0235524e168850d02795246016824d0912037a6ebc2eb0d6132fe10982171ed51e066eb87811bbd2cbe00b8d9a84db2cbc65f826d25da4bcaa47c48f064530d616d8c3494370cac1928005143602fa9b7c6bf0d7627ca53fc3e9091200b4129809d14fd27fe64889ff26dd0bfe37286d70ace1efc17f80dea91b09b414c548b8b9210e420948038296139c40182748ab707dc2ad8c4aa9130b0c3cb548786e60cfaa42c5e90c9545360f2854924314426884914d0502434aa41c3050d1e1acaa40c63f06452ed65da8118a8ff0b2c09d547d8bfa1a7aa3dc5e90c8d51e603190e783ae0222241c48321cd51d60a483e500ca51d2a3bc40309fa4ec2a3ac50d15b951ce1888098a8e347b4940546b89e24f2aa2dc3f92851514624f826f0c8d50ae301869e86031414180540b8686117a9ccc61125d94dbe1f5945097c7094c5f152bda57a1bd298ec3e904a61b1295ed2a50dd14ad60dd81b71d2d49ee2d7859aa493480c2378617079e1044278927aa28f197c0cc8695035e168a62ac4b10ae60a0462a84090f3247145bf924903313ec630189408c6f126c1f7832281b3036401086371bcb0fb41914d7d90ea221c43e854d28792be6a2e936f106921be3688a6c8ee7078c0ed89248dbb24e44de8587138d19160039225137651ac63146418006001c437463da28e21da06cc0d90c81098e14e82a9132d05d62ca81c682a74af409e40d98c7a09a413780d902ea21d46f28031108a0ff44ac40d987f209bc13480d910ea054c4ac848904c625541ef863d048e21143b981e124d2017c36e415384de09a406c826312aa14c41ef863d02a60c5c18383fd07f621144b181e10ee6071c302859b0a8e191430880cc8ee721144ad8007125e01ec0b0806719bd181618b830724d2071c02f857f15f105d61fa817504de098c136863d0c0a14c40a9830f060e2e9c32284bb03fa1dca5d3c5b50ac51dce3b9803128ba26141ff8cb905211dce001800710fa21ec0178291106a0ffc65c417584de098c136863d0c0a054c18b8307038e05d43b984bb03fa1f3c5d38d7d1f6221c443e8589005e221c1ff88349f6300c4a2e893507fe16244d44d7d90fe00c44cd4ba781521f3c2b684bb000e0ff403d8ba710e200ac4204ba78372294672c91f51cfd1f3e857817d1fe91dce13683f52815181643b931d00560ff44234175a28e0584018802b126a0ff442040d984c609bc066815304d209bc0019441017a1064298826d060e189c22a8ba701b21a5430887cf0c8a1ad46be85b526423ec430283550ee635ba06cc63d02a6098c1378317060e03640ba89530c86071a3e7c26904de000c298815304c60c3c18386110c8a1ad42a385b514a24c8493480c9027e0ff402f828f208a00fc8cb81fd13221f3c424519792f21f3c4234ba782a62094298863d060e06bc0b08ba70c22191452886b4974f098c06c898094a316d42cf482594a2351a0bac981061e0c1c3d78a5103fa05844cc8953051e49a409f80c881b3054ca20809b0c7a098c1378247062e0c1c412943d0f5e29440b98175174e34fc697821101b2296c8cb40d98afe071c0db8871126250ac2b380d894a3355410a8d2c904b1ae40a9863d04c609bc1238317060e151c32181c7232e209449c896f10fe0b3c0ea8161029a351c6aa82110e5920962c785850b762522321c5b50b3518f60a9826d04d2098c1378317060e23b4412863d0c6e191452888f50c82190c0e386b511d2243c2c791979a7a4ad46bc4a518c6e18f41368153232e14c41f783f10ac6191231ec63d06fe294431e9338a56b08546dc4a5184da18f413488ed02a60084131826f062e0c1c066861114a248ce1fb8322904b09b4137864107ea2092528c905107623d4003890f0b3616140e388e900f6019c5288e66904b21ac479802d07f220ea321c54710d60534477830f060e15fc2da859f120a4c8493480c90d7e0ff409f883b051e079464888f114be044a320d1970c6f09bc13184910199145e41d8513805a23ca0a9c1530c860dfe1f6919682f3084c69d41538c6e190432185d300421504136826904c609bc123830706fe1444289832302f2145c47688f50a16141427f890f11fa240435881530cc6193447885f712160a74206868308ea207c98185670896026c06e45178c8600841bf83230a32145c28886370ba615041348263048e0c1c919895512b6142c28284ff12d2257c4b086b102a6198c32689570bee259c16382a3081a1a0c23a8825069e30241fe81e1108948ce183824704de098c134826d0ba6190431b837f02f2190c0108323061e48cc9cc850b25694e663d7800312de07f4a398987016e0a3c07e80f91376140c46a52b58c86008419183f506fe13fc282826304da)))) (q (q (ReplayFast.packedGroup 6 0x53d624894f927ea184423a437589360dd233dc6890afa0fdc2e385f129ea4fd427594810cf553de0209274a82b0624112467ba9ea4fd4275930f0d12171c33882b10cf610042be83f70be209a4a0a822529f653daa7ac6890afa0fdc2e385f1261e53d427594fd8e920c8aa7ac6890afa0fdc13485c723f20ac417082990b66392c31a94fc8cf7171c2a280210cf653d2a7dc0fd0646127c05c54f787ee0a3c92094fb05ba168a33dc4550b8e1a242be83f70be219ec191524189d64902560c603158153d6344857d07ee171c2f8930f29ee53fc27583230d12171c2f8930f0ba6193423b849f0922540415d8545139253d4441809f1161540698785c70d1217c4a7b8269044953fe13493f523f20b8415880bb053153de344857d07ee171ca7b847729fb0c8c0108544a9f313ac19154f781361a242be83f70b8e17c42e9864d29f213ac191849129ed53ee2e18309051d53e6987822301361a242be85c70be209a42e9864d27ea47e417082990b661ad430894f78a8a53d64e489df123e0ab42718778a9e700c4962d0231b0a05cc6a44dcd80c2122c261d2c501b910ce2618433082128f613f8215147a47c2544ca89042e08546e64bcf8c26315a399c03b0c2d16462b48bcf037216443994a9b8ef62d3454d4b8997122ca25a5c54d1695529e0f482e3038d494e08f9252863f0c7ca5354d786d6535aa78c32b0b9a1512a77c17102fa3c42820d041042e405a95ec17d0e192cc641687ab08bd2b963d386f28d47180c3514ae395c62b9414f8b3095c70ab415482a315c52c962948b2497c74af45f154ed8bb6028c18954eb80de4e82a74cfc9241913ce2f484f30891539ea5f9440a9cb0c941938e09233517ae15e85eaa9c325a44ad88cb0bc624baa62d33f02b2231c496891b0bc70b542f154ab82b2466aa34c61301995176001833f006252fc4cf537da8ba3d3a991c09d013e2572922c0d30191475e0fb8184a337408c55b835f06b240aa5f1c48517c546460ea802b26f943de00f8d2ca04734cc81181771fd53d3e684946919f13d2e6628cd502e6331a79ac6b92489288e2408489144509be24f826f0c913be60b881731ac938567fb8d5502fa42c2704cdb90f9e354a6dcc17102e636c22efc7c70bbd342e8cd8f4f0846464227dcd871a1610946dc4431886213ec87b4de99e5e3cd420f8f289927100c5accef91e96085479746a385a61a8a560c2d3243e52ac22d4a899bd22d6470a47778d720b345448c1e8bd709a42f58226885f0b6434f411b9c12046a207cc3b001e0e8c6234387891e12449f1407d8b9e10bc99184c118761ddc1c3840f003a33842328de516fa0fdc1fc8689261e2a8c2f8857d0ce248ec65e93b927561ad4175807c8eef10bc5f74387885e4c8c2648d61094647742b58d671876173c195846516fa53841fb8d65070e475a217c42f15823582217d4c5085e35741a091c30b9e1ddca738d648eef10bc6ae84191926359c3bb8334992710348dc84f10682470c24694e529c11dde3bb87891925539e195835723af475c2a254e5a46632e2a70c5af26410e1e1aa932329c235741ab8d65264234bc1c393dc885f10a421794e387420c8aa70c46507422df21b3c3c906ce0d32a6fcd5f065a34bc0548d65030e0de40b994dd86ae23ca987c5c7261d536e00d8ce0a98b1724195801f015215129fac5c727e94b7e2e694c4883710d420d52bf87824c0a8ebc547015234bc0c3817311e532d695f8d669777047c5dd4c69807623725f9c42f06450c5618a92de8e170774385440f8b92103c2098d4508de1ada207cd2f070e199c206842b2512103a560c8dd0076536c67046b7803e357a1c3c6890d6e173c2fb84351aba0e1c20c8cfd0336356c109929c8e4b4fa439246b7870e1adc5cb43878b9e51341c38d5c8d6f081c0cd8d5b02be1c8c8f48cb50b9e09a42f8826704ba47e420680cc870f066c2e7948b08721adc63484a31ac22fcc1c385f70be215ac1038221044648ec2488d67158206b45be85b106aa079c9dc94970c912fce2e78439291617c42488aa2870f0e1c8eb8787083247dc5f985f6a9b700742378d5ea9b30fbc1fe8078a44f19e43cd91e90b961a9452b8671094609cc9138408a9af0d44a1d834ea9ab173ca264c33886a1724619833ea9a751c456982b5025950c62b79430985300841a8922f177a0c8a5d8cbb1002e30a25d1c3f31745534665c85a303da033aa67c329064e363a5a9c57116a553362658416a99712d425b90eaa99314c41eb54c7825e1154068438d80760e32a62c46d2987105ca60c413226b48bc2748c790645444610991350842444219dc29d03fa0cec3af8286a97f30b40b88b3ca97b076c15283028fef127424c85310a520cfc1d640ef81de04623bcc6830fee109a330c2b10cc11c2604e82a706321c2408c46e98cc6494210fc5db0dd2028c10f45e1883e31d410a8333173a1de43a887d5040218042f053cf892e4f3aa5dc3ed260531f610b8c7d26c54a4e3cc8789252552e61828311038952de980836b294d27de21689f6a96b042408182b518a12e8e0398ba2a4c708540d09262a4cf07a49338182942318a450854b383422eaaa58c25d048a0c1411354af869e52b61b48322a9571eac41654a981b2090431054a780220cfc1f68442a6b3344c10a8d26a5c34b841ab9358a5c3) (q (ReplayFast.packedGroup 6 0x24d2240c48108f6272245bc3cb064522ce15a828e915f00bc41f40f198c203c407688da91571afc35e89ee9137466c44d88a782fa05c4841489b90ba361244bc02129f922463508a7b0a0e236233dc2eb05ba19c2002c67b0af2001242ed46d156d08fe16f80ff0289001634485c70be208fc987867b10ba0012431c1610b1239f242ec63f154648ea002c5c70d1217c411f863f000a151401093cb0ac5215e0a4814f140d213616d8244908700c412b883d97421fac37d80de90430bb403f465985aa51d2134ccdf19da05cc66e423f8b8e1a242f8930f04d208fc3248cbd0cb106a69fa86890b8e19c4987867b057217c413484cf16f650540d48802903f03f43b4423f8d124c3c33d82b90b8e17c431a87a3047e1f123ddc1e510851e8e1c8839b064508fe2e386890be218d411f83a729c514be66f8d53076e352a26dcf4f29de3bea11fc67b03ce525c0f881ef0b8e1a242f88635000a4c3c15c82690ba608fc33a867125563794308861324d62dd42a28225069a03ac003809b00f6136c4ec8941134626e442a88fd0b1215340338eca89b709a406690db0c0e101c18989d31386253c43089f108f21394282852e880f22e492388a5113222a42c4854d22dd08fe33d81e7292e07c40f781a90612171c34485f10bf6001498782b904d2174c11f84db025e1514112802101360a3c1d680eb273e0fb41fa87a30c2a101c06490db10791e8e097800700ee27644a089a31372215447e85890a9a19fe0318eca89b708fc33d81a90612001498782b90b8e1a242f882690ba61514112802101360a3c1d680eb273e0fd426d83130cfe184446c80f9116119fe07586890ba64fd4a7f80fd0f75136e010868913be238c20394fe847f19ec0f881ef03ce171c34485f10c6a001498782b904d2174c3268455047e089404d884d0cd6184c2a2802124fa0c8c26d83ed298e19fc4e989c3129e21844f589f108f2141426e852e8cff03ac189885708f2138c33f881f10421e8c52f8427080627944d38ba11201215e46b80f91159214626e8b68909b4c3c33d82b90b8e1a242f88269044a026c9cf80eb03ce18d400285fb0ba64fd4a7f84c701fa37942a287bb107b206418989c313fa178c4a74819918222642f188a88f77238c189888e8cff138c33f423f8cf60c249fb40058b8e1a24194832b047e00143dd48038a5214c41d647bb84fa19d23bcc1f30b85136e1fa8374800b19ec11f800505be4fda002c5c70d124c3c2f8800509b51d6628791b30d3914ee00f8fac8a6f007c7de44dba4522f1c064427d89d6134a002c27d0b8e1a2498785f10cf608fc1958327000a0ae4147922d06120b840d68769074a02e4a7a862504dd09f62e386890be209f42d7863f278e0cac19384db0ce24cec23a93ab01a1136e33d827d0d124c3c15c85c70be209a40f982990c7e4f1c16f866106560c9c23a80d084fb1a242e385f10c7e19ec987826904fa0dde93c856284fb0c9419383f506ed08fe1928327261e19ec15c85c70d1217c413487790a6e213413e84db047e18fc1bb856289b70ae426d853a84fb0bac023423f8b8e1a242f8930f04d219ec15c87790a6e21341938325065653d400280090652174c26d81ab075a14a426384f902062e5c05c823f0c92030413e423f864e0c941ba936f06520f544318327064a0dd4326945b107a08fc4db88f7137e138c5d092eb0cfd08fe1f083250652193426d81ab047e0eb44a184f908f61414401889a89b7002418482e105da06b402d8100847f0f8419283290c9a06ac14c83ad03a2136c263867f0d6a1eec40c85fb0c2625ec4838759059e08fa426c32506521a242e3867127ea0a3427581ab075914de34485c70be24c3c134867b05721de4075832b0652174c29883ed074a0fd429b867127ea53fc2cd828d01fa48ec0238b970ac6026c3248863062617ec46188911136178c455453787ea0e941fc83ed0a620f7c295936f06560ae4134840710ae14ec02382990ac6167c0e886490c26218c41e8b97013614dc4b8893b11ee21444df8843849605845a345378c9a14dc335885d0f76250c49f8947109a210a42ec9cf10ba276c4f3884d89c6053c5b447bb8b1216a4a7287e312064a943dd483d934a26844ce8937109a26ac2828479112d14de29b88ff120e23ec475883d08f6141444bc4e30a5f16242974537864a0c9c8cd94e51752225c4a1893f1086252c23d850509c6153429b48978b12264c4bd89cf13b60a8c164824b09c630241b24863936227cc4e28951121a1624a72485784d21a9c65486488ef31a242e381f316f60a6433a86710d521a9c26387790a6216ec3244779a902170a33dc5c70d1217c42be83f70cf60ca40048005064e0c9419594f529f653fc17687790cea4aac1d6832309a6127c31a944901f61ad402e85b325a91de6a7d867b06520caca7f82ed0d1215f464785c70be20fdc19394f5064a002498782690ba61934158866b053216f42d981f703da07e41ba93ab00f618d430981450646033407580f909b62f1c04d885710c622dc4578897117e229c2018481055a1de2431c31313622714495890d10c60f94017870a90af24844f0885729ee22caa7fc6890b8e19c49fa84eb01fe134aa7dc5c70d1217c42be83f70cf60c9c19594f507ee0344065849f29f653e49fa54fb85ce184c9d385af0d69) (ReplayFast.packedGroup 6 0x102e1a8849d0ccd065687c85410cee128c09b874f040a0b2c100829d0e723c1c1048213042a102c08f8005029232dc71981a1032a006c0d892fb2541102e0028f56826f2d3420584090036007c23c851d026d0296326821f059a1d64389879f000e3fe47c18101021624346fe811f1e2e084c100874f0dde228c052490da4c6001485e46db8a82104c8c08f070a82104c85584a3003e2c148b5442f8a8219dc2678759059a087c326879f1f0610bc0da86db1bce254a217c5410cee133c10f8f830eb20b3487c80070c9a3954486947f0e3220c42178de700fe254c1e881b71fb9243636d89988f3f43e413f899905b210bc6f3883112661c64034813c8eb3087c774471381a215044868677094619c447f8419059a087c3268de70196098424c824528f6199c16287130f3e381413f8999126606dc0da87588f3f19e40548ff9147a1a2485e4713a1f2052436d813913c6254c4cc89fb0e261c5463d86bd08fa1d7c92587ab08b610243cf875104020a7412a8765051218b40d882151ff1243610f9036920f02bc08149038412083479a48ff84620342333c02128950b3616688d711ca1ae446c8507043e150400180070c9a379c06880cb119208c4130849905ae2134338867711a251ec25188e10bfa11f4a3e882d1066492c3d5845b0cce41e486781b7031e450446385770b39199e204879f0ea2080412a829d0c5a309410a8c091ff206c480642cd843e150433382cd206e19da333c21f0a8240dc33842cd91b2239400180070c9a199c46882cd11fe23842fe947d105a492c24188cb01960af41338689044d23fe10f80cb11f71a24a2848bf83d2060a415c47909ba1afca3b481987860f140e4421fa4a2087c01088191bc9120623c84811345206624f80ca8aaf15d4a4b4515815e113217bc57b1259087e928821f0bd603642a086250bf60084003864d24e60bdc33b9225056e0b6c14780eb0196127c19188190b4601fc2ab94e1029243e436d89c712a6318c16a806d027231ec38c8515121e09444158577125a53145ef94bc905709444e3895300da0b542d186dd1056083473345158b460b6c14c81d1186a526449686dd054a2fb428a8e668aaf001c03f85a305b60a64912927311b6236447288d5119613f4464855718c60b5c2c788c5186a52640fa88c711be20e4152814f00ce32841048e669033001c554835d00f232e40e4455791aa23941ef81d1000e168c03f88c905ae163c34f882f0dae297c2ab883900ce022473385e382e239f22abc1f9117e30bc46f42f78a82189412182f68a2b08243b242f7843e199c92885eb01b2150431285fb0c9a145417b814921f2155c47d86b905b210bc41892430e3204f402f94d103922064a7082c30532074447f85e3130e307c47a48ff9266307c47448fb8bf6001c4cc89c712d2230448782cb053a0b0c128882b0aee0d74496895300fe5314036818f1cb520ae4e38149197227d489c8c7b027a017c03681c912a5155e17b821f24a203642a08625000e19344158999138e23041618299293207bc0f48cb90dba24b44a9807f00da155a415d0f90a82189406c85fb05b210bc417883114be1c6409e805f020a20641618299293207440fa86dd030e151c2d3885b00ca26f217bd251043e17ac06c85410c4a17ec00180070c9a234446c88e5111e235446582cd0a0e0b0c34f829924860bdc462949903de07a40fa8cb9118e01fc36e88c91072019c2abc18f1d210bde0e886b9059a307c0a78c1305ee20e40fc88de8a2b150431292510196087c33385eb0bf6000c003864d0216052c28a88fb0d7223fc283882b12062344166869f24862f1c2ab80be920717ec32682d9085e03b441889870e32178c09e893300be53440e44557893e03642f49485016206342ab88cb118a237c0f18c1e905719342fd88ff0a0e1454065927324a2000c00386db11a20a84166869f1056486c5e3809b023213948e188d691f7087c33392510196278c4728999138e142416582a101da23ec28d8ca501362f1a47dc667133203b416589e30a1204e438a87ab0bf60d2422f45158a2a278c4728999138e26cc28482cb01da0d0c23d81390a3b117c3d587148a2b145447f851d130a23ec46948ff91b2262c47dc0ed0db51476001800708f6147446888d5059a0d0c598869e8a3b11ec36d842f01da20b44c387ab2815087e92885410c4a17ec010864d0ce219bc16d80cb093e379410f88f716ea145447d851d135e277c47189c308f60d0c598842e91f7223c4588515248e2294217847b166123de07e88b28a2b144428a451d843e00842a0866f24a2032c24f8de50bf619342738b7511ee145628a85070a1614744d148f7a4a2150433780cb093e00846f28b7509ce0abc0a5821f0d7217ec3268375085e4edc415437591b223543b688d2866f155c2be421f8042150433792510c4a036433882db0196127c6f292730bf6278c47289fd138e14240a486bb11ee0a3c9fb831105360ac415a892d12d22304273876d13660fd40c18b7d121e09440ac821f13aa0cdc224902d06e91db623d834307c21db247bc6bb004237944e380fd16ea0c8c46089b307be139c23d83430edb48f43b646dba1f20b6436d48c3920a26a449294ab12c51b7636e8a250b1e16244fa451d937223544e3847b0a3922fe04083f307fa2ad446989b30bc6))) (q (ReplayFast.packedGroup 6 0x134c08080af14861132058c5310042150416580b10be6146e1c78448859714c4010838f089504e602d866b0cc6034417380cb04c20914309890d0ed605fc2008bef02720b2c28d888f117a142445d845b0f4e1ffc5e88c391139146e06580af28450b2e23e847b05430fd44d6413987be24ac15089370a1203b416581390e2a1eac22d851b194a026ca11493782960f7c47088e30d7a11f427393b10a0a0fb446a492b8296233c4ca89970a121af423e84e72761243602d85fb01a23cdc065490383d607123b5c76b01a123ee1ac88f291b3175409a47cf800e071c0e481eb00f11f1e98b8ee116f91dae971876a8eef06dc77c476b80b60b9c01085410006091406586130646039424e936b09320d443accc6b067e20542fa85650b82242447688f911e6510459e85d90e1a44441af8f388b8315042fa8003067e170459e919b133d170626d85410bea000c19f85c112b24af4a2045c18a8217d4a2c889b042625744b284250842153c8c9420180060cfc218899f12ba23e48cd8b4528b105fe0108541019605fc191936b040105fe02d80d105ce032c13082450c261a940bf8c23063702a40c388fd059b3be46978177200d05fe46c82e7048a17ec30989dd02fe250416a83df0d7a0524003831b0532060c14d88fd04b205d43b58c090dae202c20585c113b20b34098877729b2268a2e0cbd7189621544d1802f28f1102e2b283fb0ac10c6e4a0831b081623f43ac87770b8215823bbc711036a06e43e747118e2205dc0be8e588eb3001c04780768e7b06d40dc90ae8e2339940b88e7a8817308c0c3431b928248bc46c8007063607d442a807700c6337c00f8ce6863725042df82cd91fa27744ec85610a9636c40db8d5082ff0f7c00381c9294e071c0f581ed00be536447e81d110aa27644d182590dd6121c017801f02fd082616682091ce10b360da81b920e9087e05490cb1d0908260db8ea0832b150415d82252562089a0bac1d503c625040ba89d8814b001c15890db2821016e05282cd00b6278c16c819521f2087c2a0864d1bce0344065894104c22134338898b04fe063c09c891f0e3215dc41889d90b0e1a82052c2cd00b6278c16c80a5032a43e410f8541015208ec4ba80cb04c22134338840b0636257c104801f20010c6e1308245060a21344c594b121b608942f788b10136272427291f28413087c02d8195014a02a411d89750196098412283090a8221343388de712820b344f182d921f2193410482150aee27642ce86890b0e440202dc0a5059a087c2a0864d063603446f380cb04c2213412286710cee0b1418283090eee23ec02d4209815208240b1818311cd082610486b902920a940e989030eca06ec388405b8196102c05490f911461f1c86d88ff053a2434075928d007e248402d875903a6069c39e924318f604f4643805f03764b5453d88649243254c2fe894c921b04e497b82888f8f228c00381010f8e03b446085fd1175228e4cc85fd13291f1e7c584571f1d1dde10f80d1019609842a0884d0ce21a243bb479fa7b61d923bbc21f01a2379c052879f0bfa254c0658261109a266435e8541082619c49b5947b048a0c24162831b059a052432694b10f8e23fc0c180af053a243c3bb88c08f3f087c2a0841301a2032c130884d0ce24daca3d824506120b146f380a506360b340a4864d132a27ec4a686b90d1252c43e388ff030602bc14e890911761dde0ea8c1f01da4f6a18dc21f0a8203440658261109a19c4344831a8e2726540c7894c8637087c06880cb04c2091418482c5109a379c0ca80a5059a43e40a49451296223fc0c187130d7217f44ca894d121209fc18d4713829226644a989fb121e09fc35e831b83aa0c6c60f46c38d86084c10a8f408d87320477a451d96b241041098b58832b029416690f90292087c32681950a3a115c6f380d101960984426824506121c4c3cf94b111461b0c3bb48ff92d217f44b24777a0e2405c0c18d750eee05c448746c39146087c16680a5032a1474068879f2962032c13082450a8221340a490f91bce0c24389864d26ee30fc20984190f8e513405781830d863fa47af8777133203b446046c391fe41bc6a3906b0ae614f41ac86c291ff05243bb89991182243c07681711a311dde2fe8995129a24244b281b703621dda451c21f014a065428e80d101960984122884d06121c4c0548ffd0306356c0b8890f0bfa24223e3c5412846104a3cfc21f01960344130884d0a8231b23acc92d0bfa249a389c5410ce2115c24f947b08264cda36dc5fd0c022602333c9fb0c0625f228ec0cb081610be9b4906c8403150400180cb01ca08020cac5410006065406580e526d6080624c849d093e31ac4e4833f102a257c2fa94e711f906560ca820113c60b3487c864d128210bc16c8e851ce206dc8d98a7a885f0b34034894084030084003819500fe01dc1f98322832b087c6f3413787fe166a052c21f014a032c2059121003e41e2052c21f206e23fc3ac85410ce219e433b8713043e10bc36d80a5207204dc10087470f8e1a248c6926326ca38ac1d49152826f10bc10f80a520721c4c10a80052319029610f87130a8219dc3ac842f0db6128c16690f90042150c003864d0f3e02949358101026e1d3c1008207032a147478092d720a617d400f902f06a218dc939451d840e000c05e801f205e) (q (ReplayFast.packedGroup 6 0x1d766a88753803e364a157c54102221a9402d82ed055e101c63380cd0ea622cc33a475387f21bde0108543000e0fb403d81c7062204ac09483930b5702bc93544078a8203ec2d542af8a82044431083f70d4a016c157816b01b20bb49178531000e0fb42be83f507f22a042b1807b0c96101c63380cd0ba603ac074809b062627c443089af12fe1eec4a742af87ea0fb41574659907e00b443642af87f20aba2d4c1f503050abe02d82ed02221a941fb85a9000e01ec63380eb055d16a6540857c855f1504088862101b20fdc02d82ed0a62193406680e9013616a414c82a903de15f2154c0d90ac6224c485864b055e0aa22d4c0d906220a6c0c185631126242c32582a98ba60aa228ac541295104ce0f681c68223016c9d585b100b60bb49d58111062e04cc02f830b838a1452099c11101b20c2c4f785a9061e0c5c02d93ab0afe196449381ad007e04ca32cc11101b20c2c4f785a900b64eac2bf865907ea308c64889ad030e30bc53b46eb8006038c066825d01790c2e18585a90222016c9d586590fd61bdc3f0879101b215fc1ef83ed07ea308c2cf926900be1bac0c3863111f91bae187831703c2021c044803f005e06b448c46598fd61bdc2d4805b2756044406c830f07be00840ee83ed07ea308c2cf926900be021c044803f0082061c09f812b112600bc452463191ea0c0447945ab81f219d2185c5a900b64eac2bf85ab061627622d5c5a900b64eac088830f062e15fc29885ab0f8a249464883f50a9224622d5c57f03ba0c2c06c83df07da0fd4611859f137a26a4934834300be1bac0c389048b53044402d82ed27560cec18783170a6221542d487c5107d16a642d857f07be077c2d483ed07ea1f842cf884f10961e44934805f06010cee1ff833a8ab32c6c318411180b64eac08885b50ab2319c04783f5282d156602d93ab02220bb42da83ed07ea167c2b181e90a4f04fc0e2421d853a0872165c5b50a62191c990856105960fbc0f4859e86770fcc150806f0b3d0876163821d03fa1d4c3ae828683d725bc4de898712b61afc0bac2c70675044602d93ab0b62016c176824502ea319c9bb85310c924eac91783df02220a840f5897913de216c12786010a4e31740e289bd03d224142ac83f51351156623e8343005e153c1b145278a6219244f7859f12920fbc4d48187120a05842a790b283d70a84298864903d6145442f8c5d038a07a448483f5135a1a1c2a6802f1b250a861f989030b3d07ae298864903d6152c1fa818714ed07ae122857f07be07ac4238c910fca492c150851587da167a150c47d038a52e408a81e9122a23bc12c94530c62174c113895502b240f422b902a83d711f412786011d9e42cc87e862f036a201c52f8c910b5621040e881c4822322ac4ba89dd0222061c47e4111849e27642bf83df0a96078c2d581110b3e25041f783f302c2268c42a802f169504463f192a50fda016c63382ed038a04540f5891f10aa0a844c582c702210a8602d864d0cca03e44ef8275116105d6298864900b60bb412293ab0afe48bc1ef805f0796023c0c2829905360bec645806f054225d44ee88fd13b2215412781750a9615640a7876c85430f7c28a865912fa27bc42f824b03c6053c29382a10edb48644ff823909751dae52f830a8a4f149c150c54d05411c3e11b93408cb30f7c3b5870f12de19644de476b84b2211c42d86010a96078c65590b316ae44ea387c3df07ea1c3c4b6865913511c3e0f083430dd5196630085598a96149e859904b02e227fa28ac8ef121223d430083f511e629dc1a1917288f704fc02d42fb8796001c03d83ff0b3d023e1e580070382023c03d42cb8b6a2fe2154c2fb09ce208a12ac1e9038d05fe0bf88c900ce20e20bfc06d00ca2102086d24510d503be06c855923ad02c61a1806719cd0296003807707e601fa02dc90d0ed648bc29883df02fe016c01085410c9a034406582e704c2091435286130162105c1658675021a029435d85f301de236c4f489610292142423e8bd104aa175c4048ab90f8622d42718515139503be29883df000e13f426f847b01de11f423c8375055253641fe87070392217c63d8c87129903be0a484df09fa1aec01085270f7a51dc387924b05522f444ae844d013602bc44e82af01dd0aa626f802113a2259422682a9013602bc07788ba88f72384465847d05522f442eb92cc85970b9c332800724060f7c1f683f507ee0fe461187cf05960dd623e847b13590b2e455800700fe0b2c084837513d2238432c89c086eb001c03f82cb02120dd43b688d311aa237c41c88c90a920d0c0338eb08edb19644c3884f127226f44cd80f300c6152472846598cb224cc42080f300ca295232cc14905aa01b456e8a550952129c75d437591b626ec4d389e5111e251209cc407112504364f584fd07da0fd41fb87cf117902c602d80d105ce032c13082450c261a94486876b02fe198c335813901621eac29883df16ea0fb41fb83f90f9e0b2c45588bd06ea052432c810d13a21db44e0437591ae20e4271814f06e904360a48659021a27343b689bc8cb3267c49a899b1096138c32c410d82921524086893d12721db6271876c821b052416a810d136a213c271806315b922f647189f9135e270c4f8894f111f152408647ab88fa11e44e842cb8a12141446a40b18a6200842a080070162) (ReplayFast.packedGroup 6 0xe0c041805b062e08fc09f8097060e071428a856506a21d5c2e187ed107221ac47e88f311ea23a441d802d016120e61c1805b00062be44118575080e02dca2089650a9e2562411c3511b2650f495147ed80b6164c3ebc57503c51d5e010832308ee0c5c04b8307038a03642b282470fc62be43b98d7d01be1be452f87570afe167c1eb839711861f5c2d3475787b61ad436e87568fc7159443588ed11e629dc41d802d28791f861e88b2a8faf1584605946d17191f1606c8247121223b4449890b14ee28aa273c965113a259c571895d09ca236209ac0d9048e22b44e989d109ce175c09a47bf9bba48fc4404647802e350211fc25f0199078e18783070a8219c433780ff051d020e1fb80828223150433882df047d020e0f180d901060ff408882238b52158a088c11100b6078c06c85310445150e70487571fea05dc823408380b604440f180d90a62020c2a382238446192a11fc541000e19c433780ff047e4de403d8311038d088e2d593dc8107016c08881e30dee0364917853107be150400180070c9a0fb41fa83a50722150c2d5857d0bd61a2434786470c9617ec312856305ca030412a8299016e1b7403d81d10f7e020c432885b0446213a041c083248e1f140208e128107365470f80831d651f16951924700822a223dfc7bf107d16ae2a0857b0ce219bc16f80ff27ed150e1fa83ed0222016c01085430a82001c3d987c500f6051427b830505be04a42d586768f8b016c08887b303c61bdc06c85310042150417481c704aa0c442b1812926f2192ca458bb68f7f1b74496891f124a246c48c89110a0e0794953806715a1088e28582228f67150407d80f90ced078e08881e30def0fb42cd41e387ea078a36dc9c10a9626f20f1c05b0222150430e81e30cce0dd41fc86db07da1b7412a856105d2071c1888a81039248bc40b828f0cee1bdc3d987bd14ee18144fd858513dd1ef68b9801f21651ece003800300ba22a4427899b138226f448d80410a9238c23b5c07503911cc64d989a90b0e24d236dd22f22ee007c85c466785ca4e5a1bac3750cce277234dc213254519164ee89c112ca1a1c3618c6283c70fe40f143939c12302c82341e38a82044430e805b03c60abc06643758db6278c2ff8974855f0b949d6425585d20952111cb550d35078e088864d04460fbc1ba81e3121e20ec48288fd11ea141c2fe85850d361dac41741e38222088c1f783750ac2150430e81e313ea276442d88870bfa078401582af1a8205cc6ab41e38222088c1f783750b360d542b085410c3a078c2a58731055e22341c9864510fd0abe01582ae8e63219442a8ab50bfa19162c2919c86eb166c2b089fb13de217c4448909138200ac2c287568447044411183750c0f18144f7854d135918162a5854f13510dd6088822315f215842a0861d1b6a0dd41c9c883111a17f444443759a7635440b68d650a82044430e8db528aa0f7c02d82af13de277442f897d05ca09141ba8605036a2482157cdb502220abc43285fd10a90abe6b28d511b6a51541ef805b055e27644ba82e5048a181464481b512810abe9178d9302220f7c02d86db08ae0b946448da900be4ddc0a242238ac2150430e890f121220ec47e886b14ee23cc2fe802d1b690446917805b0042001c17681110bf61a941fb82af0c26088c3038c670182145439885610c8a0ebc1fc807b038e0c44095812901360fd41c987b3121221ac53b87bb84b637323d9caf90eae1ddc1d88d4b1b2605cc69a47779b3e51946a647579a7a36e46a94731a94e1cc41fe81f514511cc6003807b07de1b962af81868c8b0fe43728021038e01d41888645013604a2372c00707da01ea1bac25703c2022464486e513ba159c1ba80de8d17152c58f4645938221fc4de88f504b2152c6e646078a622a8c111805b080e0b0c0888515055e030407c80fb26ee14c40108003025a47e41d08449151916b600180070e61088e08882af0c26308c111452f800e14ba111c3a1044514be3318665020d13ce0158c8889032254489809d10d9088e917837902220abc30983f700b6150411193170182198c28a8481291617cc5cb857c8903000c2988541149a02dc91b857c84470fe408882af0c26016c91785310042000c11184490902097411580c11519120600180bf0182061c2e08313907623cc476886b005a5102111c111055e184c02d85310a82000c111868b018202da111c3f702220abc309805b0a62000c12e80c10626088c11280b90bde15f2111c0210a821a341118ade86270fe4157805b05da097406081870ba6044430983f70d4a48bc0038a81172e1a2404d83ed00f604e463380eb0c0e0c4c57c87d71386253c29787771c110abe1578663090203342a08417022218842f580d90a62000c27980bf01d11206157857b0901157642381fd1091120632683f7055e19942a081110c4217ac06c805b05da0b0c14c81d1000e198c901922f0d4a1eec1ee8c6701d6105c0e486450f7a07d4279855d0a320f7c5fd848083d7213c0a781ea8a330f744de89791322258c0fe8c6289031afc2d687e114be1ecc24087c512b9120626e84810f7e053c28c875710a91efe0f584ff0f7d1f16429898912e6053c08947bd81b20bb4161829907f207ea3ddc05b055e04fc3dd44f38a620e8427947bb85862d3c3d5c53115451db61ac81712121)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb459580eb0106008419184770162193406682450bf61a9430981c902720ec441c85d3107e151c293809b044a48a45cb829b29060aec0028441100600fc432862b10024a9439f86811252253c4cb81d3031e069a432c9f9023622ea41fc08300420c8c2e180bb0fdb10fc0024527810602c4595811100b60bb406682450bf61a94309813910720724939802106461fb441f89dd0a4e1284343843f1e7e073c71c45278162020c595813910720084293483f8ba617ec0418021064611dc2a0862b0f761ffc441887f0f4e141422d845f068621f424a85f111021ba42018884907300841918003000e5294113822b246e0aec5468443151e200a3f6c94d0f7621c2322c1bb037202a21d8c13901620ec411392370a3b0af42be43b180b6044406680b102722cac041800505da091430980210646000c00385ef088210fc0ca80bb172e2a3c1d64139822202c402d82ed019a09143098383022202c402d82ed019a091435281c90c2617ec595927326ee03ac0418021064611dc0018139092a02f432287ed076226d449e89cd18c6162444a8215042e3bf21d8c1c90762270443f89390bb2028444a8f25037238fa1d8cc630a3a1b0c1d888950846208e10a8efc87630edc1d88a3f1cc11fb6455895f12ca21d44ae895b12c6096c0a6850507c60c8444e80fb12c21f1e26e94768f6f12540e4886109f519162ad8003092a02f40e4837b0c8a0dcc45646458ab6000c05e802106f2312c18881f3075215d409694570fda22c4459413980b6044406680b105da09143098b2b0106008419184a102722eec0f1c443075904e602d8111019a02c417682450c261a9459592730c8a04e42af818703c61f8c57c86051045078e02d8111019a02c417682450c264ddc04180210646128422783a9012504e605887b700b6044406680b105da0914309856506f620e41894111a4e64ddc04180210646016c2a080030f66078c31292510c6a534424f86390936125c05c81870456080409c857506f6044209cc187000602e40e492730dba04e43bb84db1e2620fc71e47778f7e4c8c43a41e380b61ecc9bb808300420c8c058841d025f49cc2a08003019a2ef424f849901ca0cfc40a8c6b0aca17d42e088fd11da23cc47a889311f20d0c05186c31bd1039e2fd849f0cce0dd2058c0b10106008407383228163036418783170106016c01080b126f20c8c066825d04be0e0c0f184a1025e0ea422180990e970d94289caf91076144c435412f81b202c402d830f26f2033412f81e30aca0d4412e838301060084191812f203604a41b284a70e9621ac47688f311261b0c04e835b0e1a30823a5c4db0c6221f44ac809d114918c6018919b257a21d21b2c56528822594476895912ae1ebc2a78d6504fe348a097c0d90106008402d830f01624de419181e309420c1c066825f0aca000c1a8825d070614540a2805f08ee04bc2a0844f013602dc3a584d30cee19d435a87c706ca129ca1e87af28de23ca253cc49097623ca1b2c57f048e0c5c1b284a710d623f447980dd005a1bcc41d8791289e18c2253d48915f10d9606c856506a2091ca1e935929421ddc435890911fa23cc53b8901029a037435e8593094e1bf41b288f48eef1ddc42e8f308f8f03642b2835112ca21d447689590062153ca2c889b25c21ddc6d48bf71ac91d2e058830f019a097400180d90706020c010832303c61284227839f2089078e06c80b100b60c1c1879379019a09741c1825f0106008419183170a82000c3e38495017a04a43a581e30cee19e443292410aea166c0e384fb111e1b7444a87bf1e463bf47998a3d1dcd22b627d888f10a651023a5c0b10042016c18380cd04ba020c19180d90706145412f81450d6a051c1a9874b06f221962bd88bc8e97016c18380b1061e4de40a28353019a097c06c81470042020c3e385410cea134c1cb8378847f02a46168989123a063c49e40b181060084058823f0a4f001424a8322847f1d2c058823f26ee03ac06c8317060e020c02d802100060c8c24a80bd10ca22f4456891312ba203c21880f912ae063c293892e915b22b4041823f016200841918865117a4ddc4698003092a02f4029944110a6005c61648d789ba0fac5b44853910223e4015885291a722b402d88650006001c02e813f062e4b52456c083047e02c401080d90646219445e8003092a02f49bb80eb061e04b440783ad0e134ddc24a87bf16b203ac267870911fa23e420189008e131254a7389c9110222b44e584e10e11203e00180bd12ca21d4476891312ba2274a5f82ab101d22f60018495017a036418783171726515c1d4809918a222c443a88b391da227499184da91631efc26d890911f220ec44985d90082374a432c30f062e06b41d48864912b3d4c89f82132099223e2188c2d29ce21ac48488e9014217640db8f5289f71254476892f12ba52fc2188c2d036e13ea432c0030162020c010805b01b208fc1918495017a4ddc18b8307027e07142bc856110c225944768963125e25742a58431185a17960da85e51d5521862b0885511f2274449e89cd0a961c347f99007036a399242acb3d086230b43868a3f02e620fe0da88e88fdb21d4440886729da222a3abc86b11fa23b4384889281634ddc06c830f062e020c01080cd064609742508383016206b45dd83a9089d02c606c80cd04ba) (q (ReplayFast.packedGroup 6 0xad415880b68987000c26192b7016d130e04d8021058602d414c812b12ca0744046803f263a217a241c09b00b6150432680b10106008419185570e16188406085fb08ee000c54685d30be2198c21383b993d2274426e89dd09fa100c1dc442784b6130c178414b8136016c2a0864d0162020c01083230aae1c2c31080c10bf611dc00188830296125454688810ba617c4331888509fa100c26e83b988b6109c3d087a882970bb4060802106461284221843f0dfa21f4444856510d6153ca2c889b23360ee443a822714f202d4a52829b038e170c0a543b9a87a08541ac917082f3016c38481110a821934058808300420c8c2ab870b0c42030463385fb07720c644448177094221f437e856510d6136c2a781790976084c10b919b088241220bcc1790f5d05de444820700be00842a08003092a22042fa84830bb2201c44a86d702ee529c2ad8871110e162443f8071106a17e401f9279274a0a220bbc889092a22042ec82070a8217d443594e71726510470a92bd02ee412218cc0b10106008419181110c9a016c2ab85fb0e16150431080c106321d7c10385f528821d9c3df80a1024e014c429476784a611dc06e86fb10121d9c241862f11f2151c26d4767840e15042fa89d11212539c5c984da8ebf094c23b80210306061c93c831103ea151c09487bf01ba1eec37a921b0eaf274445d885f124e139450b43198a82008419185570e1618840608c6708ee125418c86fd8306061c0fb855e863317ec0108565063226b4479875709b62be404e88a50f0a04a218cc2070a820c6401884db28821d5c04e85f3288622ea18cc90911fa1d5c016883b00e223d41a1850508be1ec43d386fd0ffe0c645e888932886242a3abc2532882037c2e986fb10120bc21dcc05b0e12150432680b10106008419185570e16188406085fb08ee1d5c3af84950772259443a895904b61d8406f86fb101218bc2a3854f1bc51d86018802d11da16a442243b981060084191849500b6150432680b10aae1c2c31080c10bf611dc1129229045602ec7a1829b05760af42e981830aca20fc0a583b9135a242442189ee87730bc440092a50d0226bc4f888431215052e444887110fa219c435888710f2052c1f382c907711d7e25e895c8eaf016c38481110a821934058808300420c8c2ab870b0c4203042fd8419097a259443a8757030e00842a387bb03064c8c188812911391d5e058805b01060084191864d0aae1c2438584bd05da150431080c110ea12842fa88ed0eae2e4c2b0813309f51d5e08880210a820de426d9323113a04a40939443056a0e645ed470b893e51a2384c64d00b602c404180210646155c2a080030c4a4944060849b092e18e431a833f0c632a3411581870c5625644ae88ed10ea30b459e84db29e605cc2108425232518ae0c3822b00060cfca2084a70d8618ac4cf863111f118ae59e94bf0e1a0d6c47945578a8210749d580cd177a30a424f936b0932039463580e7102a15942e088f9121223bc47e88ed121e120c16992f928550a1e4b789310b1e2602088c05b0222101c2bd82868a4f1a9412241118106008419180b100b6155c315849b022211ee13d8526822311ec0418021064618ac24a8541093602c414380030aae02e45cb85f502224ddc1ed836f06d2061c2bc87b68c570d442ab82870222020c058805b028204fc066811507b609142bc94968aaf0a1c0418021064602c42ab80e5172d155e0418021064612741a88499050e4ddc02d8003017e12642a0849f0bea000c24e833f028204fc08a88150aca170447c885511d90a1e088937701060084191805b0a820a1c09f862b07ae133c2ab849f093a1264072881518d615942fa85c111f223f444988ed1202028c6494557800e0a1c02d813f0106044431583d7099e041c14583db028203ac010832308ee02c400180cd048a17ec13d8a570aae126c24b86390c6a17ac2ba810515520cfc461873f0d7e1c244af895912ba258442283e90f8d1c2600180b90f7e510426d8853112613943ab462b80b604fc0a0828702224ddc075808300420c8c058854100060d4463c8a2118520da424e849b0172061c12284bd04f617d4407870907b112f62a0822b044a1a342f8431b913e24544b68973108e0fa404f84e5005a1c2a144c86710da010441a42878222020c010832300b60ec4143849d06a20c8c09f80e507ae0e7c096428780b61ecc17680b107620a640e880f901f604449bb80eb0106008419184770c9a200c24d849508f618ac066834114420da49488245030e17ec352876b07b20e0441c875f097a0a7c0c782c9050e0a2418d89e90ec213f43c144bd9316262425e898c850f0a7c16482868ebf25044a2893d097b13f426e845f097a1ed43d4428784b61af40a681d108ee0c0c3b38c090df61d7c40580dd050e18b404d85d3042e02ec27d4839911221c443c886b0c821af4164829f04b22ec43cf473f829e1cfa401c05b01f203ec0888351027e18aa39fc14d106918ae058808300b60f6c5b38527883a0332088c05b027e04421d8c2c3080d069e00381f103ce01ea09cc00703824d3a088d27326ee03ac0418021064602c402d85410006193408882ed0272127c24e849901ca030419f881518d604bc2b285f501f2101c2e082c311de242447688f911e20a6435e8bf503a205d209cc05b0222) (ReplayFast.packedGroup 6 0x21e40fe8e00822f130c00181790236036415580b7022e21dc41a886710ea0924153831d008205d457c886b01de060c0c381e9110e151c43882cf0a690c7600184c302360aac05b805b09220c7208bc0030986046c15580b700b612440bc8117063b0c74590868901b2192c23d857706ed11ee48c89130cb2510218ec05b0042124419180d90986184417683190a5e19245d385b524f215f2155c05b0922036423d822b0bd608942f68b21060a4e7c144c6110632381c23a41178042124419183df01b21cfc08b895912aa22744228761049a01040b7cb9f0555045e06c80eb022e05bc4528041109505be010849106460fb41fb82a504a6000c05b83df0e7e0c74244816f005a01043188681265e22a445c82370476184465088c082df0a94075883710b6213c04e86bf0d1a157407f885909c213fc9188118822f0a941298003016e05bc18e8175006200b441d8837030602740e8811682eb18c46628213198505be152825312da2294425809d03ba045e5ea868d1b9e08dc08b411b8986000c0bc816f0aae16ac37e818703ee0c3c1328547035a02dc2fc811b135a21f44b688a510962564020809d0d1a1a1c6e7411b82f2130c0b785570b561bf413281870a8e07dc18781ad0bf2046c444885f1176156c4b281dd14fd046e0bc84c300061934075816f0aae16ac37e824704ca061c2a381f7061e06b42fc831d016e1cfc35e84870d061b9c41a828910ea07740ba887901fe2214a4a888d0a5e046c2eb888a8dcf00b441b8845013a1a3434380a91b9e0684776468d9ba23bc40d08f1a8d0f08ec3dd431d90ee211c44f8955013a0c72341c6810c62121c35e873f0c0a20d443383e905551a060548d2d0342331a318cd311ab60684665460584762e622fcc003016e249c48c8481122621b432c8cf919fe08543f745ab8e7e242447788f310d620ec44986bd04b600b41f482ab0af2239a155c2ab03ba01040458cc70e1e332a2abc16f098605ac57c85651e96155c2ad854f114a212c02085791231156e42f88bb008215e44934557898605ac2b28af91e9605bc0bc8d651a7606842ab85791229155e261816b0aca2be40b28d5082df130c0bc855f0a222be430387af1e9635446b28d3b02de06842fc855b1742155c3f2888910ee492c11d81308ab735440bc896d123251540b085ab0d4a156c49a45f99aa205e44bc892528aa05842d586a51292156e1768a808aaf122441e45118abe061c47788f310d620ec53b890523c21fac37d949089f7052c95644c380b612f60108483891e4f2a1d8c02100064e9405e83b1025911ee2f580d900b62c849cc80030bda17ac20380b888bb1efc3bb889c8633184435a411b9116046c4334179818e016a0a5c3a114b104461e4834e816317d4041c5c10c5623b202dc0210006016c04180b1064605e4088849f0936125c0668351067e0b9412286390c6a18c2088c14b0106008419180b100b609ec20e811101ca0332088c05b0162052c13d841d010600841918319177a044218cc05b0162052c13d841d01060084191854108ba1a3411283190be911762a083190be1044602d80b1029609ec20e81790222020c010832308ba04bc0949443056a117402d80b1029609ec20e81790222020c01083230a8219d4269812f073e049a22ec1790296044402d80210a82117423d86710cea319c1e884d288f7016c058814b04f61074088808300420c8c001800705be299c9fb8145019a0f44038805d0fed1176088805b08ba0b7c535445d84560d4402d80b1029609ec20e81790222020c010832300061174250833f102a15941b285c1094e23bc47881fd11d91176041802107770c8c18cc499019905e60a5808300420c8c058805b0a82104c9b5849708f5052e0418021064611dc058805b0a8219342ab85fb0296100461f931708264dac770842b2036125c63c822b0c3a1ba41ea866b02ee05e44ee89650d0e0bc636182f1223d05e6115817913be257c4c58bd10546175c40092a50d0105e612d822b02f20c644ac87612546037c572845c8633175c4d789c306861b0c178c6e7202505e617887ff10021e9c952845d08b64a8c288850504c61a0c4e141778456220c444887510fa222c43f85d706861b0c88f414b8c9a016c058808300420c8c2ab81110a82000c0a5835124e631e41b7849d093613dc30e821900e2134c39f81790d7a05dc04d8a8d017a120c2e9883f1106220441a888511ae221a0bbc5410c9a016c058808300420c8c2ab814b06a2126c30e8111093a13dc1b7818724e61dac614836918f217ec25e85f509f60c640bb41798a82193402d80b101060084191855702960d4424d861d093a31e44448483097a0c644b2414b8c9a016c058808300420c8c2ab85fb022211dc2a0870905da319c3858621018205e404d814b0906125421f83bb0ab6130c4d6455b8f76151c0c385750c0a29da1ddc11100b61c2417685410c9a02c404180210646155c3858621018205e427e814b090610fc24a809b18ce17ec23b867509a60e041dd825b0f7603742a386fb030e20242ad89af11e62f443028959294a170a2adc5470a92153c482890b0b862f44a5288ec8777026c02f89dd135a156c06e86f30df21e4436b83bb0ed601c44a6885f07d200b487343bb935a270434383e10a0a0eea2adc2570dfa242227ec003051e))) (q (ReplayFast.packedGroup 6 0x124c246805d000604d402980b8826b016c05a848d0a8212442f88493091e119402e8071069e08ac09a86fd0aca020a09ac05b016a12342a084910be208ac13c8493091e045c1768465000614c4623847700ba01bc0bc80210c9a0c3c1238271030e151c09f8129051e11742738263026a2cf42188de9042a16b213cc0b500ba14c4a1442759dde10c45a2895c83f70174038811700b602d4176806f08d609e435a411b8d1a37a448e411780ba01c403785a300b602d424780030a62311c248817900fa07e42e185650fae1bf203ec5410c3e168c1a7855f0dba01f205ad33900b901f60c38393121e23bc4848a770bfe1ef202ec05b0186130c02d80210a82017403e82bb016a045c06c8491055617ac19193750ce20bb418c8c67011e0a6205ac2bb004202d4094822b0bde101a08bc07d00ba0aec08b8307000a089a08bc4c300fa07b402e82bb02f200842a081170f66187c9ba812b028a19c401f805f0aea044a08bc4c300fa07b402e82bb02f2016c010811708ca4e7c191812b028a00fc5f7805f0d6a0bec2ca8112822f130c03e81ed030e144c02d8021022e0c8c08d81fb07ee181c3ae41fb9c0e11cc9d5411b80060cfc010832303f6061c0bc88f314460fdc08d41fb830e1ebc6bb88f314ee4d5ca3741eda826275a08dc18710d623bc4848a7704b618146a841178006130c19f805d00fa0aec0bc805b08aa0084002822b044e504c08b812b080e19e42ba851115f2181c3d78db31a7636146d4841f0d9d045e003803f023e0514235805f0d6a044c2c982748227144457c860728aa465a03ec05d0986000c0bc805b004201f416181170f660bb408980bd07624e7c08d83a50646049c3528387030e09c414c81ab0b6607ec2888c5d069e1702093c46b2755046e17684910511044e02e81170f660bb403e82c3098605e402d92ad0226052c04d811b01b24e6208dc1270abe144457c8607287a046c4b241278b7e16ec1bb82988237157c2888af90f5e35f4a1e8d510d0e255208bc05b00fa01741618b4f2886045c50041138d1201f2088c86b0226242203ec05d0986016c0108541080e01f42468323022217cc06c811b0ce20bb463383190c22023c3248183174d046e01082df09fa299a088c05b0042123419184070a820444070866f0cea0bb427e40e1891a0382088c05b091a00842a0812714ce114c207867480fb000c02d80210a8202f42fb812914ce0c44187867103064e643a5405d8986000c0bc805b0a82001c03e803f00ba044405b81ed054e17dc2bc845d000602dc23d81d103de046a153c05b00421504246832307460fdc52c8aa50be6103406c866f24f218442b1864883db001c00193d700f9046e2b18003016e117426d886b11de2414479883b144609341f386c48223001c001807d00ba130c2bd805b02220aac0588117891a2a8a089c48b084d02c62a080030161044602d80210a82000c9ba8675074a0c8c3298491016302e42f8822a80fb016c01085410006045c0589375054e08aca4e848d064601f433a80e1881a146c591407d80b60084001811701620a9c115949d091a0c8c261811b01c205e42f582bd0aca089c18381450222044c28883a115f2181c2248d9300fa3d2c0d08d3a8227001c0f640b1898605e402d8003016e02c4089836508ba001423dc31b0abe05d41bbc18704e10c6e06c849106350d9600180b700b600842468323054e0e84229431ba82e192a153c0e103360c72089c05b00420a9c08942758b2a01ea089c0050a82044c16f82ed0aea19c2089c1170042001c0a28113064607b61f8807b0b6204ca089c05b01c2066c089817909860c6c22e8003016e1244232846903da05ac2b2937c83db117412693ef01ba1bd490d819b0eae000c05b868d067e07b40c385470d0e1fbc67d8eed1e163c24787821514e507b600180b70aca069e45888ec8163000c05b81170986016c0108541000e0c240a281a703ee07b403d83f11ea20c8c246849108ca159405841a7822e0c449bc831701c2066c2618003016e016c18e857d09f6000c05b805b0042150422e817509224e6497683230cee11c41c8827c82eb1bf42b2816f89b61f8a070c1170986000c02d80e102de05d405b830903de07cc0a28563034e3d441bf848d0922119400285c10fc503860898117098605e448a8003063a0384473811b016e11ea070c31d12321224126865900b6008400182750456026ca4e80e1091a1be41918a5f07ee2e84492431d80b6008434480050afa0a9e246923284eb246432c8003016e1204489847b09b633ec67f8cf9070618cc68741758226045c261800300b615040b781ad0d0a02dc182830f0d1e060c338867502ea4e641b28af90a2d05d602d8383000a124430883190ca62e9c3244113822e130c39f81790c9a21dc43e883510ce044c436816f10ea09241538175035a1a14187868f10f2060c44582c710d61aec13a81e126fd05d60e881ef03ce07cc435863d168e221a0b7c021000e0ae40d68309294a079c05d8145000a01ec21f8de4822721f441a83e910ce1cfc0208113023621ac57c824b02dd046e010800304ca1bf40c194a5017617b4a4e4113906a219c02081dd033621f41f480030e7e02dc43a817515f221ac08d8183060e0c3c06c814526f2222402f88790d7a021c36b811282370c440f493790c82) (q (ReplayFast.packedGroup 6 0x122446480f3128a198c2be4319826a09f4154800700ba01fc05a831909120c0c48d893911aa25bc0c781fd1c8a256c0768227057622a2181c8ab0606237c4f7892512f225240a4850d05a2093c14f81d326350c0e2c4891111922534498829f03be052428682d1049e07f41818539125e1c64438822b027602b40768898891326444998589130d0c6605a8e531d22399c769827f042a255c2be868f044d0bbe2a086dd0c3e394c7508e911cfa4f6476a42a9800e017403f805b0a82189c06c93990ce21b7433c8e531d423a447338ed304fe0aa213ec13500ba016c010806304f20c6413e80d909224e6432582ef0ac607d414c427d8632008402d813500ba018c13c80b50abe061c2af81e708f609f41d8831ba7f2032218cc0b50a3a0c44010805b026a0174031827903ce02d41d8831b061e0c442af818508f609f613e86450e7a43ea13ec933267e07f480c4135826a017402d802108ce0fe41fa83f70dba0b8418c828f184609f4188830f030904d6003805d00b604d4912840f072253e209ac4c3069e001c02e807f00b600840b7813500c612061fc84678646103e24980c8876324bc4ad806d119504d609a8e52855347c410a85df0e8d09e624791a883cf23344b7806d126105be63182091271045e2488322816b05bc02a80b4822719142a188f500da231205ac05d00b609e429884910926123c0898117016a159493c825f019102d600381af00ee061c3bc80b508f61914154411780ba001c08981af00ee016c13c848f092612441d685650a26079c08b8d65036a33b20f3c05b04f2124c24783ad0a2612442b28d51022f15e423d411380b609e4247849309221234298805d000e044c0f383ad022e159428983b11aa1079e0f385650a2612046a8411380b609e424784930a621244246816f007e0174207811303cf061c93c91b70abe0c1c2bb8133129e210449a893d10e224bc0168be2822715042b2848108ce079c54081c90b860b8c175805f0c3e044a240c565080e079c2e1847b8c0e29da207c05b04f2123c248805d000e0eb408b847b07630ec420386070b2e01e4207447b80b609e4249848f075a144c248856500ba001c233847b00f20f4c3a9447b83ce016c13c849300ba033c06444678aca144c003807702ff006c676411780b609e42478491075a159402e8007075e01e420788e902fe101c08b440f8a82045433d86a90aee166a203c935129a153c47443b191ea23a42cb8a76875b0e1c0c343939cb606dc72c421f9d2606dc73f42098412087a1c1c55f0ac6036493c4377803635421b2c8b700f10b7e53d869d11c217fc46642a99cf63b2c0db8e8e82f3001c03c81c90a8605e4388826884f32a8c0b741eb8a8219bc47b867082df01740108541000e15e42bd81eb02de09e419183ed00f2167c33d811484f305bc2bd84c30af2016c24684910926001413880b1294a31fa138c00300b6124c248848d017a09c20b7c1f117fe4ce463f82b902dd07aea2d81eb0af6130c02e805b00421504001800705be0fb413c838b0cde19d417086b5150201dc15441eb8af61504406923b03d619d216fc00700ba01e40e4857b098615e402d85410ac60aac06c84910c96192400286110bda07ac33742ab84fa02d2154c3ed07b60a9e233832284fb1584003807702f20a2447489050b1223d213ccc47075907ae02d827904fa31fc18486b50c360c6402e82bf17fe001c0f380770ed203ac0f781d10af2193440f84cf1876311405a8561000e01dc1a781eb0a3205fc2c488e90513181c08b427d8af61504337881f0ce109e602d816f04f215ec9a39339051203142bc856300ba0084003864d06460e841f6839100f2072413e868506120c5c9fb80e901d6040c04d866b00fa1b742a182a884fb017402d85410006001c33a8671020209f459180bf01d20c1c23886b4851315ec2bc805b0a8209ac40681ef0ce206b40c283050632157a13cc16f000602dc9a3857900ba016ca2d827101b249e42b186490c2a0322138c38303f7157c0c387e30a261ebc3038d7d28823d2c6b28db31a76354412b895912ca498c244860482df15e402d80030a6212342488493091e001405f855f08ba497c0c3816e80c705fc46a884f00c624e20d4c8cf1092018c499417982fe191449c41359da63afc7488a651ccd049e2f18cee822f1c4467640b58ac602d43038e09208d02d62b1800700ee231441d88e914ee19fa02ec05d016a045c1fc8092822f0174010943700ba015405a805d06f6017405a81790282240c02d846b091e04d408b80fb069e124c2cf857d2756049a0bcc531016a50cc02e413580ba50d4010805b00ba02d41f98323022e133c0bc4117816a017402d80210a82000c08b80eb026a0fcc5708323188e12342488493082a06a405c8469012e0deca2d81f50176157c2fa862b101d06a602e80b5026a0fcc029809282f311a4a64413580ba0084a1b805d016a045c09a8b2105da240c02d846b0d6a0dec2cf4135800e489408b805d00b6008400181350a5e0fe40298323255a31dc247833e826b0174010943700ba02d42a0867705be240c08b87b3016a016c0618469024f168c001805b091a02e4247857503521b74115845d1c7a007479f4117816a15040a28c6705be19da05ac05d00b601c403780b5022e04d42ba859f024d04d60fd805b016a) (ReplayFast.packedGroup 6 0x3b4246845306460fe41fb83a303f503b602d80c500823c740ab856501da23b4484886b11f202842ec81799e2a05d600f8f4081db016c0628f1d0042136c2e0845d273e510c09481eb061e149a043c003067e159422e84db184223b447988c5121e493447c8893287e1c341b08a230292143c53d84e524b5010602d80210a82000c020815703ce30f40438307062e097c130817501da07ac3378323016e194c23b848f08ba159426d85c30f8903b60ba8087062e0c1c0bc80ec8323256c2c7892e82f3071c02e805b000e05e403f92d482f30084570809701320e7c7a883d481db021c0108175062e0c1c0e3804104be016c61e81e702ae02d402e800700ee15d42b0817915c203b4138832282f3001c03b80630dba05e40c88e671da6085447641a783422aea0bac087062e0c1c0e3804104be016c0ab805d02ea0fe42ba83f507da0aaa0bac05d010e0c5c18381c7014a016c020815704be102c1308531061e30f40f380b500421504001800703d619c405b8a8f051e0244543844d08ba515c26d81a6810f016c0208c3d02ae01740108087061209142358323061216fc1fc83f518460fb40c387cf0555021e020805b00421504001817505320b6c3388677010e038413e823f1876293a13ec05b000610340628a8c847f14c4121847481c30c8c95684931519021e0ba80210a82010414c82db0ce219dc17181e700b6055c02e808709de04b42678007187615d402983a50abe01dc0c283d90555021e06281570042000c003810101c2117461d8575067e157c0c2808681c30384329421f8a1e04f20bac04103ce016c0ab802100060c1412280c508d611c4191821f058605d210fc041060a091402d802108d60c8c23880c503ce055c00181eb02eb02dc226845d07f20fd41fb817483cf016c2a094a504ba52c433082270c360af433841df80ba03220eec1e903060c1c0e341bda01206d47fa404180ba016c020802107da119a09ac01f047d03b61cf8c448083017402d8021000e01040e4848100f1021e26d8c2108f61c344764041816a0174003807f01da03ac09a81bd03be24444648939126221040a482d10a1a0f940ee813b0e2e31ec36b80870082226406481e7125e0a94124876517e22f9410a8bde83bf04d40768b2b00ba02d432681df04e6001c03f821f04f9077e003807f04fa0aa4075810103be079c06441df92ae256c46581df1225079e15d93f8837b04d40768b2b01d6001c02e807f016a016c010864d037a042408084a304f20d3c0b782df03ce09f216fc02104f224c449981fd125e529415d822704ca504c06c88e917ae0a220f3c02104f20d3c53082a903ce0b7c9b091d91ced0b7e53082ee83cf233448a896f12d6077e286829f031e44320dec05d01da04d4075828b03ce091c06c81df063606f210fc21f000e01fc1048a6123e9077e139800700ba01fc0768b2b026a29840ef8e5b04fa471a0efc1e701b204d4003805d00fe02d41548911119224e449881df129a4cfc152850d0d7a09ac29c88708553082410a821e837b001c02e807f016a24bc4ad88cb12aa244c4b2827d02920b4428681d30d7a4a8438b8c7b0e861d94156819f12ce06f4332858f12d1079e09a80ed01d6001c02e807f016a29e45bd81f503f206440f3821f04fa08544b1895b12aa218c476427d8726399a10fc21f1da5079e48888c9127224c449788e912920524168850d04920a9489c8c7b0275064672e8209267e24ba09ac0ed1656001c02e807f00b600840318135055205ba09ac05d03ce018c076800700fe04d413981fd02020ec411594a5023e024209ac05d03ce018c076800700fe02d409a88c9127224cc16882df03be09f40c88247049229e41d841df816a24440ef837b12910b7e02e893900c62cac02d8021076e0ed413c834f0d9a437a13ec91100c6001c03f82a50762529496a419180ba2324286814900b600843268f3512a638ec332866b0c2209e44a78945129a24d435d84df07c2121c3b7413580ba079c03180ed165602d402d80210c8a0b3c09a819111aa231c0e9827d118a058484f83b321260aa613c834e84fb02d402e88c700c619340fa8b7b048e0364135826511c221a41d886bd029a122c1528765052a490c92582df11ca38ec33285fb17a2238a0c8c64500ba079c03180ed000e01fc05a806d12360dec0c88b7b01b209f404b818707fa157a13ec8f50ac2058436d90ae8323191403181f5294a23d41d8816102b23fd209ac135119d03b6003805d00fe09f4076837b00c504d6036898681db09f409a800700ba01fc05a805b004203b472e82091c8e3a1448888c9126603cc0d089451b8a0e7c0b78b2309a60d3c1fd8b8481db04d4003805d00fe02d4010819105520c0c48888c9127224c428681fd125e0c6472280ed11320324202c2bb0dd90c661688149053e09fc7218e4117ba04ec119819d25f50c0e181827f036e390a181c05d00b611540038e931cb6391410a83030b1a298446a88dd01e60e5c7468e87083e1012181c0a91cb60164177c7c902c22bb2154c933130e163452881b71d2647d472d427d826a001c02e807f016a09f415482ef09860c6418181919ca63a447338ed304fe08541018917126647a40c891fc86071224181891b127225bc0c781fd0152256c0b0826511e9130e003805d00fe02d475082091c8e)))) (q (q (ReplayFast.packedGroup 6 0x26343a380210006035406bc483067d03562e98041004210ec61c85ed16f222144f489eb01ae035432889ed179a25dc19182c7297611d42fd862d0eb608f2347c5410006305c3b3841707421a3a3b3c0410042135a14bc7730e8e2a2c1428767052d1dce0208be91ff91dbe3a38041045a008468c8d5b1ae61db626b87028ed712c425b8fa08ed3007c7ce434b8eae1d1c020822b06961da44b084b1096e32ea1a5c7570e8e0104116821b219a1c0c1a547698e8e0104116898d12ae12dc3b3c21b1f4d1d8e3a38041045a15047cf90c7050a2634272944d08363cb4115912b0436255a3b0c22b008208b434e82f112ad1d7e3a38041045a3d7c7fe870320291d5e3a38041045a3b8c3818f1a82df168c0b747538a824dac23284f789ee032a3a3c04120f61cf600b8d7e8e1f4bcc9808455075e2e0216ec2dd038d1c2620f949e8df718745d786248deb353c6d481731a711bce1fd832285c30b8435946ed8506080a374c3c5064506ee37481bb03724172374ce77036e3a2a373d42501a11b6e36783f529591b56354843709d649aa367c4eb09e21042362c3230922125c41446bb8852114a34ec69d218a2f2c7c5469d8d6a1a7414291228d6b3e741408fc68d5310dc208469d850609fc874468f891a2fca276c5c919d613b420d468d98760cfa343c36b18651a1602092648d0705cc26f467f87360e44a7c8a5c8cf716ec9774677979a0734064467580724e545c54555a6022884601435b9bda37846fd8629198e11340be871f0fa215541aa835b1be20e841d384d306a119c62e7866f864a01042a2466b865601045af4665a58a229c81146638d6207142d145518ff21f442a8465984364102324ce9920bd18f66ad8ce3036a351a318c01721010f361e6927308d20e6c303461b802a34b2303d3cb069d17e61b592b88ab3152424385588bdf096c06f41ef83de52322f1d3d107a213ac5c584d48bbf005c6b745d588321cd22dcc7c123ee0d7c0be8763193516de00b8cce8b6b2a6c8e545b188aa205a2d5c03d11b9164654d853c8b1b010491c4589883e0d1a2bccc5315f915762b98aa102b5156e00694008aaf23ac474800a80ab01549a543358bee106419a454f806a4fea29cc3290da914d69c18039006a370a297c3b50372478a293c01921ed147e00f8f628a3b0a142c8451b802e3fca28ccfe70a2f005c69745119ff6005c6a144fd803641ea27dc56f1629139e2738ec689df147c95d930c86d30da45e244e7803642a2272c4e5226e12dc89244e5896612d489744e18fea016226fc23b148d134e2348322898b115498644c38476507225fc5710ae6455225ec0171b15129e5f390d8891305ac523448184364ea223cc57324e21b443c74467847605cca0e4453897e0c8a227c419000a10c2226c21506c11126020832724c90f562db85608797125496543b1900a1e0470082831c150e4e0088437067d0d860be815c82a70b5c0a94321890a0c8217fc14d05fd0c7623c87c68637453c0024085849a0212151c2a3104d0c6621f84c48297113c0a5416f87ba05ba185c5071581094612894bc860712145da42ef884631f2174c56f24ed023e20c808e85bf0f948c8421f85b2087a165cb25051d0aa60069252854b171481642a1892e51ea147c4eb1bc909f624a946a84eb171c725427187fa4b0a125ca6d0da24bfa124c325196108fe2b990a283f70ba417180c883d7093412d897c83cf11ec4798909120a096c1f38558837b226c3b6919a824b09fc092819881c3151c2a140b581b22ff2043d4df1ab9017632281bc808302d418e804080b7244c43680a11239010602e80e100b6021c1d68040811f023c65685d512c904de1e5813706c9077e246949a81c300840ef832280bb0174043804100b6008435486a5275a0384233414b845609d478d40e181c20c5c165818681c34eb462182cb0309021e05a805d00b6008404381e701c2089c15e80c909264a2419140ed8d761af44fc40e1810e079c02e8c2a810f016c25e8086811f176c6564087811e021c02e805b0042119a047c0e1062e0c2404380410afe02d402e805b0a820f7c2988ba70b72023c703864b08f60a8406480ed01d211d4a26814b03d607ec4aa8959108a00bca2a41fb854a50f4457891883d723b415288e68297230c0f588ef11da23cc46289091076215c12482d122990386020805b00420384249814b060a0c8c0fd83f9047d07ae23d81ea847f016c249805d0042001c1b2830a83f7038402d8493008200842d8832283d707ac125825912f907ae461877303d6486411f81fb28aa129c11b8239216507ee48a815912a907ae5d48c1a8297016c07084930042052c14c832300821aa40ef414b810e0384020805b0926381c01080d901c603b419184750296010405a8541082a077c33185b10af9077e02085b10ded03b62a08a3881c3077c043c0410afe017402d80210a82000c32681570aca3c740768305060e1aa417182db0ce216742d1867707e2038432980c5010e4a6c9cf808281db016c00180ed018a02f402d848d01da010402e80210006001c06280b703d6112420681fb048a0c8c1f682710b3e49a41fc807884e316c4020423f96c640aa0fdc00711ba010405a805b0042186c52b8b6706460b0c14785b1023e21cc2cd41eb80b6000c1d08c4681db016c0ab8021018a) (q (ReplayFast.packedGroup 6 0x1a3c46a42a18696163c0bd406588b2001c0329225072201b602080210a8213549b5832280cb010401084d7008208b435d84590042182c2498065064601b415086ad0d661844183830918460fdc1fc83f5030a0aaa150c0210926294c191406d800e000c46889870082072493485951bae0bac2bf89910c22240c45f899508161bcc4244065808208b44c3800700061aec468850d133201b416c81c924d213942bf859b12d60a84418871900c90a86020822d131a02742a086a1243e193c2fd823b0bfe265c906899505421052032c041045a087c032837b1091182e0038041045a000c35d88d101a2182c272806c8c171c0c020822d130e262c2a08417131a49cc2928343130a116435d80d104c2001c00188d10c26265430581c9297219cc067835d020a15fc42483d513221bce47880650e22152c4ff460b88b2010411689871316150420b898d24e614941a18985093a0bdc14b8021126606dc30586f30b3d1c0e22c86bb01a209840038041045a000c4688de7048a0b9c03646bb808208b43b3898d08b21a3c17b8c671332261c2a080c3018249cc4c5862512d6149430187030d764fc48cc47039caa0ecc7e546bb8e0612d48c0468f8a82030c20b4459808208b411e86510b2e168c22c89871266082c3b3898d2456182c88290ed096e3e4a305c041045a06d47298ebf0e063b5a2cbc1c903f6182a22cc651047a165c2d184588ca3010463385ed81962f340644597813a01042f680a90ca20a0c8798e97256a165a328cf8d1c8a19142cb45ed813a010413f82811f9a3e1472b81b70b2f0ed449c4459813a010422c827f05023f7a272c1c9297249a41ae859a80db010411689871266168c105806d1ca63afc76b87031d210c2e185896a897719147c94459813a01047c9828322090bde02082c708b23e62163d4cb00821fc214bc04109b20274116920d0152263413f8e4c847b01040108007244a08f426a427d8dba018c677423d8ea61e8a094c4db1a12340ca6e8d00813f027c450409d8082008409482f7035e027410482970b3e0fdc191875309a9027609480410fb60b1c2a081290042010417b81af09aa104c04e8219045a001c03d823d04fa0fe44c2898713160c8c1a1901b08561d8202dc05b035e063c3208483931202844ab443b8abe061c23d85131aed0bde003809d0cfe04a417b80210082119426a43b1a7820c8a17bc12905ee010404e80210a82135420984970f450bde020822d0762262c4998129004215044ca82f7189a29142ca84d524e6261c4c8841304fa26142af83430a92446a17bc041045a0ec44c589330252027401085410c3a228c21d881909aa0c8c20986bb1dc231e4889898505ee4f84890443b931649cc4c3834922410ec6163823c871718746f3434b93c60d0c4d94297852e04a217bc55f0aca165c0ee42c7808204a404e802109aa0e442328322852f01043ed423d808204a401084d50a82104c04e838b04fa1e8c02081290a82104c89a869d203610ac1158297254505ee49c8941068624d2094c09d0e8e0104116817b047a04a417b898d058e010411682f7131a1dcc04e8007244a1d1c0108f871ee60ec4491857b13d619444f68c1d189a0d2c4a283d1036a391a17bc041045a1d1c04e817b01ae001c912843b05ee15c44c58483035e31344cc864f132e15ec48b8b0f1f423d7c20181a1168637641d48f9a89070bdc04e80d70876001c9128747008208b44998483096a41c40db81b522660f4474e448385ee01041168933013a035c21d8f73036a06dc72385e31f490bde04e80d70876001c9128747008200843b986570caa0a147b983b105ee3074626834b07a2391c0da894f0af6244217bc2f713f90ec602081a1073e0ec221dc7471f0e12d4864434b82f601042a086ad0d661ff417382ed04d7127c064423d800e489402080210a82086450483510412072431b894512661ff432b86ad12a505ee04e800724061d1c020822d004205ec09482190c2e0a9c11e417b813a035c3a38041045a09ac0bd898d058f0a149ef417b896a4cda094c09d01ae1d1c020822d1f3a1a7488c84b51319035e2a0800702f6105a04ec747008208b42a0809d058e035c3b3812928720d2c7ce870321890d2e2a08415091a010401093d318060f1c11ec6ad041207244a989450cae24ca094c74701ae1dac04e83af0252476206bc2c70082008411e84d706950276020809d09b208f4241801f01ad08f602084d9045a3e7c11e84e51319035e3a38041045a00843b5898d0d3a0d3c939848f06460db40c380d70f5e240204ec09d0e8e04a4020822d0a821d9c20a82c7069610ec4c684b71f3a09f41a744838e8e01041168f730e0602a221dc541082a1064020869d0fbe0d3a1a5c541158a445a163c7670e8e0104116826b27be1c0c00f906e84d7007c7b9423d8e8e3e7c14290c6825315c42b790c6813b02743a38041045a00847cd910b0eda430a04ec0410042027480a84d70ec502763b78747008208b434784d90ed61d7c4c6809d24e6006434e40d7830e12ec480409d813a03541d0844281ab008400180d6813b1d1c3b5802106961d5c06a8961047a027445a812906220c3c15f818312460564480409d808208b404e888501862f04078826b1ee605c4480423d92c215044e585f50bee02840518bc72886219a06ac041045a) (ReplayFast.packedGroup 6 0x1b6020822d013e262c02a809d0006001c036807500e20b9449988490d6603040eb899910f61ae416b8089048a4eb406c825d11e2265445189570056072c1068d4081130104116809f1316000c003806d018221ec23f805500ea24cc17286b313320b5c28380711092075c02f80210a8217ec3fe8637130a0fa401680890dc20bfc92187a70d3e116c20084a509aa2632036c041045a027c02a80210a8201b497287fd0196127c3748c030ece50e4069c2971f922632036c041045a027c4c5800700062344284805500be15041628305060e0c2417382e3027a266449980a500ee31ec38c883101a6032c03685a9082e263447880dd0932127424f80e506a2159463585c081bb015402080210dd2300c14b82f70a4a039c0db845711223f3c25b917e81a7266435c898b0a12052402080210a8217ec3fe921f0b0e26448f780ef054a23c4113869303aa255c1318744816b001c03f82e30f9d027e020822d013e24cc0108a45133202d419180d3130e03741ff83fd132207742c288f10ac6150a06ec041045a034c4c3809f126629144cc805500be000c00380791092050c12a80c3026623c443d80d7932200ac2c280e113fd034e0108de5016b0104116809f126629144cc8003000e124c43d80b512d60b4c04240b5808208b404f893305c6031c06b87ce813f015402f8041045a000c00381af016a2f34063899900fe01dc46880d308ee124c246849110f626244ca825b01ae0c1410f87150ace1e5c04f80dc81af1244246849300422b8402a8041045a000c7a8846b08ca09149d6825d11e2159405e85c0816b06bc02a8041045a02d443c84930186034e01080a5064502d6020822d12d60b3c0d78055013a00842a080d3029a093406481430d66266435c8085064602d406b84d7047605844c688f10a02039c238861f05ee3d940db81b1243e20cc604829b033e07bc48b40e78082039c77481b7234a12dc7ee40e7a1e206dc8c44085813a0104116802108ee11a42358465091a124424784d501aa26544c2898d0bfe021409a80e71f6e457c25a9156826b3f148be84b522d5039e126835906ae1812042c08521120d6484b40d7808208b44cc81af00aa008405a84d7131a48ac1058587130e0fc44c840b5800e0f141fc807a80cb0f9c2a48b1e80ab035c27b80e700ca008402a83c109a5015606b806500420f0c57080e700aa0fcc1f884590a26158c23880b50269015603280d700aa03240a28309060e008457081a90ca2000c6238323289e0f6c246849103f616721e1c0d700aa03240a28309060e060a02ac06500422b8407380d700aa14c41f983f10782116423883c304be060c18493ac8787158c28993a7026b11ec3ae405580ca008457081a901ae1944020822d0a82000c191875308d211ac246849107b6167402a831704ba097c05e85f5012e1d2a02ac065004201041918491091a2b840018c47045a15041228305061207ec02a879703be08942fa81350ec107ee07380d70042000c0c185650a260e7c2ba93a5293a02c422e81288353039c06b8065004249a440c81fb028a0c8c06580c901e711ac12240e781ae019401080e709ee03c626983d681cf0fb403240d780ca035c63393a10182030c61480e70c160f741f8859c81cf035c633854100ca030c060862518524e84078802101e610140d4832301ce0e2e7e280191a5106a6020800724060f0c251801b1efe3e141638f830c8a12ba079c0d718ce150403280c3018218949d080f1013a02a47228f97071608ec1e184bb1261035e078806501e606a406b8e4507160f0400e8f8a8717008419180a9092612741a8830b803e3e2a0d4c0f300ca01040108541189a20641918493093e0e2a06bc0f301e2019420280d700360b1a06bc041045a008449981a9036a0fcc03680d7131a0c8c7bd849309320c2a202c0f100ca0274020822d0042395c7218281126606dc72983c300da0c8c06b898d09261264727830b9316100c4c442c7813a010472680a881e703cc03240f180ca03c4079c3ed0c1503c6032804101e21f6c06b40f1813a0b1c13f8065008208b4010854109aa11644c6832308ee124c24c849d093e262c4c48351132a100c1ed857f061603c4450840501e617d42ec84e686170274163827f008208b463380c106162662163c09d008208b4054840b0b1e1d9c163898d0506006c74b460b80420c8c1eb8493093a0d422c7c40b013a010401084590b1e0c8c249849d06a21a7400c94628b1f102c22c806d008208b4010898d0646102c020822d0926126424e8351131626242018e8d003a438222cc0410042001c26a920288170194010854126d63792079c957119603cc4b0434ba97249a4112423d80363e12032c065013a010411e827f05063a5c00a9462847b0d2c020823d00ca0274205858f0502395c22c8fcc8b1f08f403280411c8a3e3422cc3b325061a72205c23d052e4c1c04e8065008208f422c829686970084020823d09ae019404e89bb0696102c14b82f708b30a04911440b8042010411e84d7069626ec0328459013a150420a841726d60c8c2058a7d1f32395c7c281b512720724934858f0c86166c8eb8fdb02e623d22c7c021008208f426b8541082e11c46eb440b8082000c00386570caa271c4e18bcd16f250b40fe895a869726ec11e806508b2027413f80f305ee))) (q (ReplayFast.packedGroup 6 0x2a4c0694051808208b4030896b005617ec036857f00aa150400180071332189430f86b900a20b4c06c89330382070c14c829b00ca01bc0618075109221ec4c3859b244203bc478873f049a20cc0f08c0880cb0104116899900a224cc03085410056187c312849112d60b4c2fd806d0afe015402f80210006001c46883650a1e01cc90f898710621c64a494061805617ec036857f00aa017c020822d0006001c03282f500c226540428bcd018e2664468850f236901860158041045a184c0308998810b0194015806d008208b42a086270c3a02146268593126607644c84085808208b44c3802b00da1504313861d131611f403285fb0afe015402f8021000e090404f89850112021406594d9014b1274191408983a224cc2cf81d5031623c2042c06d00aa0104116859500de26440f2884880cb00ac2fd806d0afe01041168003000e02144cc8bcd0c26262c4ca8089018221ec12080650b3216544c3899107c62c7c2a3854b190623c2032c25b029a1af423e802b00da1aac2fd857f00aa017c020822d004224cc17d832300ca261c09c850505320a6c04f89851dc2125426a85e31312263414b840305ee116c0d98c090f61027e282834306021eb422f4065829a1af401585fb00da15fc02a8041045a0f442c980710ece2644424898d07d6019418e8985092a2622044c041045a00ac04289990c2626545e6898b08fa015403683530042150400380890196027c17d807f00ee0c8c2c985a926d6126424e80e5026a23c42b085c0813f00ac2fd806d0afe0154020822d000e16642ca898700f226442d483e311e2514c2a58b1a8113001c020822d0006234401580851332184c4ca86bd179a262c2fd806d0afe015402f809d048e098412e825f10f6255c478808905aa24cc2cc8595130e26441f1868a811314240a4813d0e2a31ec2b38765041e1fa2042c02b0bf601b42bf805500be010411685410006001c34a80610c3a031c468850f01090186015861500c1021616c91b480c31a540368055008200842a08061082e104c26b84970dd2296c229406180aa01b41a98041045a008426a898d27a253a2028c695005617ec036857f00aa010411680210006001c0d782d705f6168c2ce83d10ece0c8c4c68501243e20b492580510922036431b80ef0d8a127c24b86390c6a262c478887b13122a34a2e84030de90146020822d00da01541e88767131a008419183d3005617ec2a08003000e265430e8ae10926311c231898510f63ebc292835700c100ae0368055013a010411680210a8200ac0e6899900a224cc17d85a305ae0c8c1e8807108ee1d9c424898d029e075c042896b018e10744c59439048e036412e8f65132a228c06e8956810b0104116802b039a266403680510b4601541e88767131a140449980711092075c0a7802105f60c8c23b82d70b3a1ae42bf809d010a08ec1198161243e23c4416883301de07dc9258c09132a18bc3168547042206141328956810b0104116802b039a266403680510b4601541e88767131a140449980711092075c17d857f00be00840a982970bfe1b144ca4051808208b4015805500ea261c037884907ca017c001800700a2199c20e82af10f60364478899503c213ca028c041045a00ac02a8075130e07344cc806d0afe017c010896b00a20c8c5de8985010a262c3518b0906010216020822d005607344cc82d30006001c061808510f50146020802b039a015403a8a5b00d900ae020822d005626646eb8041045a00ac4cc8007000623440368055126601fc1e885930ece315c3588991131a0c1c18481d90a060104116896b12660b54036857f00aa017c09e87170e8606fc0b0818311e100ae0038041045a000c468806d0afe015402f80210d2a143c16c8089043e1c5c38c874310621a84015893300fe02942ce83d10ece0c8c4c6864f132e15dc48b81d3037e01444c580cb093e228a028c02100da01541918041045a0f443b3898d07a611947e4402b800e0104116800311a2015402f8089013e25ac10f87150ace1c6416c86b9029201b41718de7038209149d680c5061e036412e88f110f626544ab848b0bde094450a802b122e228442480510359027e0038041045a1a5403680550042180c2ff898b132a124409b83228113001c020822d0006234416c850f00da15fc02a805f236901b602a809f00da022405a80d08113010411680890d5a266404f898b01ae228c30180d9083a25aa06bc08900821ab404f806d24e608b44c3898b00aa050c06b834922ed035e4cc820b0b0a04cc4c840898bf60104116806d130e027c02a805f0a82000c00380891332189430e80b505ca030443d80e729d6529c099884901ae23c2073c041045a015403680891332027c4c589870a0a017c0108007126601ec10582d7243e20bc3c98301130a0ff4070c49b0645022602080070d662914410406d813e015402080210a8201b404487fd0c4a313435982ed014a09ac1914089808208b4036896b01c202240108de5013e127c06640e180820b1416986b313310226020822d00da26540448879013e262c4b58601049e11f402a809d0042034403a8071126621240a780e101ce075c06e86e9026a255a073c09f008208b42a0876728720a5c073898c826b12640728c6a81c33fe482781b72019037635e8215041a2cda044c09f1469) (q (ReplayFast.packedGroup 6 0x4449018323092e0cfc06c80cd083a18d431c8541082e03e4a24835102420afc15d94b90c56022a088c06501b2043c047802b0196033420e861328920d441eb83dd07e21bda087c065004218da06ec59d06be0d648b781bd157d02862ce856311e61cc42a1408f80ca127c1bf406f920223e441d890511fa053c415406580de0dfc032849306a20372039c08f01422572038c541018e1874157406580ca01cc1bf806f0056000c1bd815500e23d44a2480c9091a119454b809d0106017c574409d84be1bf2032c37f0a6201bc015809d092611a403286fd04be032409f83ad07b5022e4ae8957125e244c0c7843080cb0dfc04e846b00821194039806500de000c2498469091a50ec23b85650a26309c041805f01161d74203810f02c634b2087c7af00ea010442e8173135a26cc6ac8d570bfe162a045c5130aca23cc484886b107623a4487924d156e17bc1f481d705ae1be40e586d7011600fc0d2946711cd020e2b28541000617d405e8082813b01cc1bf84770a6201bc015854106a20374a2480cb019a1284a6483db028208c404e84190b261874157841d0a26014412e8397299a039e2b285410c3a0d4402080e71aa236dc6bb8d931b6a35946d4828114e9039e203863d01ce337469681b51a5d039e2b283510082039c42e817327862612073c8fd121221ac476890f148e08542fe842681bb0dfc037854100064dac24c80e50eb101ce1bf806f0a82000c2af80e708f6043c1a8807326d612640728135067e17d42e088f911da1c3459e4073821e01cc037802b28920372087c06f01ce01cc23d855f06fe0104249846b0876144c6db8d6528aa162a039c37f008201cc087849308d619da087c0730082043c62b81cd01a1043e037835100820dfc298802b0a82001c31087fd0486043c04b809306220a445c88053020d043e015804100421504003807128920f449b584d1288e0422039c37f0a8201cc235861c80e701bc073847b0abe0dfc01580410006043c0388c1500e63d44088944901921154a1d8231023a2afc39881bd1b6e18246da411d8a8636c48ad88fb22dd044623d855f0a824dac24c80e5026a17042fa88f9157e342a087c37f0a6201bc087849306a22e8c92a410f86fe03bc298809717460c242ce824507b611a406640ef8a620c5c04b40e780de1b9206ec55f030e11ec28980d782fe354203cc30906220a42037c02107de0c8c0108ae1005601042a0849d092a3b845de94490196050403c93ad04e217ec30e873f021e01bc16580d680df00ac0108ae1093a512403c8477092a032c5de825f04e205049d685fb0082150430e810f01a60274073806f01fe125424e8187030649e406e85470176220422e87ba81cf22ac24a849d005603e411480dd139a262449e8881123a0764164829f17f6148a06ecee1092a127402080210a82061c0c1854706e60c4405d85f50d2610c4047805b0b59034e455873f0056000c04d80b9151a03ec2e980d7084e220c44388851102034c41a40d7915627744e889ef13d2217c069c3eb063901e6015802115c212740658141177a125423b80410a82000c03c825d048a17ec30e87fd021e15fc02f8299044a089c0e8809b0172174c07d8111077209643168427100e221c52f854b0b4d02c602082b1052101e60108ae1177a00ac24e94490196050404e80410a8201e40288291109a0acc15b861d021e15f204ec0410a823134934861d048901e624a85410bea00ac0108ae1093a032c0a08bbd046251240208079021e187420e830f0d260216042809d0143023c65685d713a102762a0861d0bea000c05e809f0142022404e8921128102862a0861d0bea000c05e898b114621e42418f56813f3c948668213201502760c7809d20ee06d4751409d80820a0482a92af1eb102260209145234e0a04883408592be255c4ae892f11fe25a44b3808f0592138c1514079892a15042fa8003093a02f4015802115c2512477084771156158403c808510c224bc4ae8b3d185a10c40b985e4810b1254001849d017a00ac0108ae12892001c5b8810709b601d4114805a80f323c447c890510d623a447681d9029a094c164829d0142328a03ac2cd015101be0158041000e041c2558051281101b601085410761016e02d8641127a0284497402d926a21c4016884080cb164c356405180820c1c18782908057014400b802b013a0104a3194071a2d0186020859b0abe18e4358405f857a0aec0584055832225a2028c02b013a02a413f82c68057015402080210a8201b4015806100a21aac02f82fb064611ac3858b0280bf00ac03680510d560104116806100aa00842a08595038226440328b0301b21c2c191818311e2017c2a6807880bf0104116806100da01540e0802b00a21aac2a08065160603642ca899100ea01bc424805f0afe060c47880210e160c8c4ff802f00f30fd44c24075808208b403680510b32261c032898b0a0a00ac2a080610d562c0c4b5857f00aa017c0108003000e2344168813d0e2e1e4c1808985093653641914065808208b403680510b32261c2ca899107c61afc015806112d617ec2bf805500be008400180070c222654127806511a201e40a4850d05a209e44c28131090e1ffc404879118f61f0c1de813b070212a426b898c80cb0104116802b00a201b42cc80550042001c08e8c5f09aa) (ReplayFast.packedGroup 6 0x52942e1807c812f00ac0478121008203e4049c29105b60322047c0210646000c05c80b7013600c40ef843f085a10f404794b1025d023ea52849518f211dc20c820700a603b4015804100421504003861d279e0b9c330825d0d6604040838227246e134409f829b297200c42cf93e3073e0614256873f0a2601b42038087011e4cb4696408f80da101c32080db0ace023c3408713033a06cc12d8294811f246494e94f311cd01b666a8d3b1aca3614030c1a12539014e01580410042000c0038061011e047407783230d62014c080806d012602dc5bc80b88127008404780ef0646035424a8c79255a150402086b1279e2de40308007023a00ac029810100da041c04b832d0d6600c409f80d3026213449f1839f0aea024c04e8513087611ec0948d930d3634ea069c0310082008406940d580c2023c01080ef064601043588007023a00ac029810100da1acc018854108d6145409f805f0bea034e34994b90265017e02f822480db150424980c10c41014e010832300c201042a082c30d2601b40308021011e03bc19180410d620b0c34981310d6619e42a080d308324f3c9568495087e4f8c967839f0a2a0a642d9809d00a611ec289843b1b6e35946cf8da905022e0a069c0610042023c077832300821ac4161869308ee1acc2a085f508d617ec018802b0a82188412e82250532512406585b301a6167a04bc04101de023c35885fb00420c8c23b86b3023a0184018802b000e03cc04b810705861a4c2e9811b16f2035486d8225053204e42d9859f08d6034e48180d281ab010435885fb08ee1acc0188541048e0994133825d028e2c0c06a848f0cca23d4484886b11f223cc48083e10d7a18b40a684dd09fe2b6a08dc0210082023c08e802b000e025c08382c30d26018407783230d621acc01885410bea125422092ad279e31e49f1809d0cca518488488f0812f025c02080210236134204bc061011e03bc010832300821ac435980f300561504770846326d6406c09884a10d263eec2148311061e4f8c0c2813f012e1994189411b80c2023c07780210646010435886b301e600ac09f811b06220104018808f01de1acc0e281338aea167a08dc041011e03bc35980310056018401083230d6203cc07d854100061a4c1cb85750b3e04cc0e2890308d6503c05d81e907aa18842fa80c10796046a099c041011e03bc359802100c20c8c35880f3027e00aa08dc51308f63612079c11d006200ac02080210a82000c003811b02020b0c349813109a20e7c079940d02720c64110829882631504770846326d610ac25040f38042010416186930ba615fc23b80310a82000c003839f0c2e0e5c2ba940d0b3e0c640e280ad03a207a41ea83790cca079c43540ef8a820184077861f006204ec01080f30646124c015808f0262123c09f85970b460d3c08e8133027a050c00d8ed4828704ec079803100420c8c0158493027e165c2ba86dc827b425c00e8e80826700c42d18041021a082409e8133047602a414090bb0c8a3a0a09ec031008200844b7887712fa26044b9896d050e0f840f586bd0a160c8444f82c30af615d4349891512f2174c0e98558827704c42a0841301de01840188041004203341918135025e17d41618692826303bc01092ad077503be079808f023a0184018802b008200841188137061e097c130825d02621a4c20c92ad027e165c191844108ee125421580ef01cf144c07341378a820914063861c826301040108541061e09742fa869281e7023c08e8061005601040108541000e04041618693064604c495685f5026e09740794137881e04c2099c9950bfe2662098c5410c3a4b94068411d80820cba08dc02b0082001c081810905860a42047c021011e0c8a088c031050e24546e481a11d2104364a9894d0bfe24c2047c10f011e043424680ca821b043c047802100820c143498309060e0184018802b0a82000c2fa8225152e0444250811b012a060c0f68513023a0bac5e6806304d2043208ec3070612060c01880c905c6168c2e182aa8237023c001802b060a0c1c030802100821a4c2a085f5044a2a5c08783090062001c2994111891e032a087c1410055023e0108041060a1a4c03080210a820c8c036c499026a17d2032d3511cf9018644b85eb006200ac02080210a82000c0038693060a0c4416182b70582041c191849b0922127c24b92d108260cfc22e84d1073e15d408d806500c218e435781c70dba022c4118f5280cb00c41a78187013201b2018c02b0082008403280d9021e023c01883ed0646124408883512892032c066869307b652e420e86130aea1672088c74900c900c6088810f011e019406c802b0042000c01883ed0646124424b83512892032c066833f01720f6c0a0841d0c262e5c0d581150c7211742d0818700db144c094403187da0444087808f00ca036401580eb0042000c19184770922125c1a880cb019a01b405c841d0c7218d40c3862b0456256443a891312ce22744ae88ed08ba095c01882ad09c62db2088c021022201942488de48223043c047806501b200ac02080210a82000c00383510196033407c80fb083a184c20b85fb02220e0490183230c72125c31a833f023a2a3431582270d26061c4af895912ae259c4b0895d11da25a4100945904ee100c25c411d8006043c03280210056023c06580fb000e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc0608141018649cc02a831700be16fc074802f039a01b40e486dd00de016c85c8ed5220645dc0da817a80b700c40e486dd00a214c4074802b06ea01e413782090ac616a493c82a900b639f4733823b022101be1fa8050805f014401880410a8217ec31286210d660cec2cf9267022a0fd401582a9013600c4939805107be158c0c085d32916062403880ad015e03ec461806f0d7e01cc0a7802f12462474428891e80e701d401580eb10962124423884528b20a0410e402f80ea00c4939814f00e600bc8cd81a11e9501ce02883df1346269c18e899e80e3014401580410042001c083805d8722134202ac031018600ac0a080c1027e01440208541038a01543128a530d6501560158141027e071462c8031018649cc060805100820734038805500ba3a0473e8e831cea1a5c36e89c707f60a8202ec0c300b700c493982f880ab015402d807300f2432c0da805d0476359c0b888ee80f3254c7d8893080e736ec8818521209d016e018805b00a10156018805100aa016e1fb86dc80ab33bc76a8e671d4205c411d88ee80a739f400e909280a30144010805309320c8a029c0510042029402d8541082600c4939805100a60084191849f026a039440a85650be20152038c031005601040a0866280db00c4020859f0b3607346f3405b80420144249832280ab1704047405180aa017c02880d90306016a02fc04100f1016e02a805f00a2014c010805b0646124424b80cb0056010407c80ff183201c202dc0510042038202ac00700da00c402f805101b200842a0800300aa060c0c3927903d207d403d83230922125c31f9487082e2a3402d8bc280ab0084191806d00a2150424884170062126c1a784970056001c08480d90082000c56980cd179e107427286350c72168c546822b011e18ac02a854280db017c02880d900a600c401580210006045c03680fb0646126c24b8083017204bc20e86350c7208ac0c38071800602e42a085f708ba01c40478f1502e23bfa038c003017215042fb845d1a1901b60108051022e032a02fc0510042017c03685d300a20364029802b01d601040018a8d010608ac039896710ea257424284e3010a3d347908f2f0cfa0a044ab8087113a046438387a7011201c41268302811300c44ad80d902ae21344af85fb0a0a116a043c02b008203e404540858ba608ac042895d083e02240438f1b1e520e5c2b892771e59021e2e9822b010602144ae841f0112021c218839705d23c7a044c22b0082000c79d8f19067e063447681711a21021e36c808580823bbc7818b531de101ce028808301b2174c0018a8d00da014c0108073010e021477940878042000c10a8f29010b038419f40738ba601045ac832d083e052c4e980730e9a15c45a1407380823c0c2b88ac900823c0c0188007244a272c2588ef680db174c028805300620104003809b045601b422e808300e6257410b821b203a405c04290110bce1cbc80a408581b2000c19f849b04520cdc325407380a2174c04d806d010608ac21284230cb2014403980838042150408b841280e7014401083230062000c24d8491069e0cfc951914880e325544bf85db12e501b6010805f892e0c8a028c089010601c4029803100561504003813f018e49cc028824100da17c402f80731786117407d80f9244a025c0428041015242fa042cbc3006202146208213002e256c6788d970766368a042d11f003a3a8a036c04101060224172802b0a82031c028861d0d6609040108323006249cc09f807100a6106424a8085045602ec1a58195172e11042cf8661040e01040018007013a07b41bd8a8f0a2602540368087080e18f40da86812786245a042c08900a209042fd80210056020c19184770062031c939813f05ca01c402985410be605dc04994b912060d74082851308f6510404240938062022404180c724e601c402985410be605dc02082e50056014430e86b300420c8c23b813f0b3e024c047837b04ae2be406f94410df2256c49788450dae0b7a049c09d0111021601892a312b625944ac825b07c20d8a028c0210056020c1918089018e04fc118807100a600c40208541039a0abc20e8597062e014412e85a30be6021424a8565011e170c36e85428113020c0388053006200ac02080210a82001c09f80cd0646123423584690be20734115859700e6168c04980fb01f248940b78bc3012e022408680b7217e4ad48d140938a8217c4115807308ba05d41ce408380560104003808302060424045c2b50125020e0388053006200ac01085410006032c329868d291e0c8c2f8834f045601cc06480d308ba03f423584650452016c17193ad0105016e115808b00b6027a069c031069e05e205bc0a9045608ec140809f12a902a6054828120ed025e2418878811f08ac018927311da5184178407180a600ac2a08003011e01c407d80970be202f4a518a8c812f00ac047807101f6194c0654095808233846608ce319ba33d466f8ced034205cc2b8828105f901c6018802b012e001c084804100e20734010832308d61504029808f1486000c28a8a8d023e48940f140718056025c0038109021e023c08f80310042150456983230b2e11dc4fb80b7046204dc03880c7062e1bac12e80950832110c24a80e6816f00c42cb85a300420c8c0298541000603345de848d188e17c405e8a8d2826) (q (ReplayFast.packedGroup 6 0x8ec261821502d601649dc856b1a490196032931880974e44037805d009603141748fe48193005c69440c580de012c02e80c51f0a15bc0648b0b1eed032ea1883af26a61602064c56f0171031e22b8580818b01bc02580ad80ba0ba405640c386a2030622a8580817b06dc18640bb96263e5205cc457052502de2b78b1280f32c4c7b5404b80de012c7c18fd300f23e5c02e8fe50ade00aa056c0171a55012e037805d00963dec9c58f851ee23d6c05780a91f021b8c7b9404b80ba02b405b80af0a3e1f4c3a8830b0172007c35a8fc300963e7205cc23b0ed102de05780b5953e14f2015c53d23be4a0c23783af06a2282c1aa84a30c32106401540ad815a14dc001832b235502c600f8fc6815f15bc2b98f98815b02b40548fd51f1e162c7d040ad84763e84054c46f00c5029600b8d22812b000c2a24079803e3f12037c06f071601bc9c580790a3e14ec052801f1f863e7420f8094814b1004002831b04e6007c20c8f9d04764fac10240a18fa61c9c00f8fbf1f86481c7ce409d842a4f2203cc00316de14da037c32700de01e404e8f6d1f063edc7ec8fa9013e1a147f0409f82e601ea04ec327013a3df47ad8f751ee6027c3428f80813f107c10a91e5153a1fca04ec327013a3ecc7b081731f36130c3428fb4813b024c04e8173064e1a1404f823b1492085404b409f9f4e107c57b8d18813b0c9c3428fd724fe3e8c5028fd68127005c689407980f23f4c042c5cf08de530a03cc06f00ba02147d98f611eea05cc7cd823b148e3b947c4800302e615cc00d8b731c9201e46ed408580de0212048c18f02d102160018327010a2d7c7bd4085864e1a1402e8085012202742b987c923ee027c10a8092813f1f247d185b91a3102767c384671f21024ea0d92051a450246001832716be3f42042c003064e2d7c7b3406f80ba1124048806f1f6e3f8420f84511f2d01be9c8805d08920244037808481174a14502408580ba022c0498573013a3dfc7b98f810bc2021403d409d813e025a049cf7101263e5204ac23b042a4fb2049d27f012902160b5808481173d6c7b48f6b1eba15cc00d81ff1cd23902037c56b00de3ed47b08f7523fa47a45028f9a80df15ac04e809323fa47a403787cb0e5247f48f481b71576022c7d3809f883e2d0a04ec56b012647f48f4809d00df3dcc7c0821500de4b9a04ec56b23fa47a404a4097802e349a04acf95140a3e1a049c5911ed502463358f7b011f005c690408ba6c605649b34089802e3462043c419000902161aa93b881071f4c30c87270832057410391ae80fb000c2e28b9480f7107c10a8a9d143901e600691cc80eb0dac58e407380060c94537407195ae1f649b6406f83fe1804384406d80062e52033c00329e101962368461086a13b4a71405d80ba3de2031c5c929821c6a02fc4190fbd017600b8d1e80b71064251802a80ab000c5b793fd0b961a2431993cd0636329c2b285bd0cc20ac4132861f0d4e0a62029c0191a25014672080151a2501260018a6e80831a9413d84970df500c60dc86cc805f13e4024812a805b1034552402b88de1042010cdf706b637f2003c01d19bd000e02883f700a20fe402d802d00a200c401587fb03921b74010800307ea0e0a001c1c90062000c00381870a8620ec47a855700ce0192010c03100b600ac3fd81c9005a1b7402e8021030e0724020802f0abe33bc6a98d791ace36f406c81b50502060c02f8932805f01441b68d95003a33ba016c0410d660bb402a402180ba05ac02d803100561fec0e480410dba008476b8e911cce3a842b88281005a1b2c6e4402d8f560142010c03100b600ac3fd81c90dba01740c3802f00a214c40108607184603640c18311074a00b40208021000615f42f586930bd202f4096805308ba06d4791402d839201441fa802c80bb00bc028805d07ea144a02ec05b006200ac3fd81c900ba050402a827c80bb072401880410d661b746778d531a7a35e46b38dbd050206d4499933f016224ba02dc031008201442cd859f005e00ac1fa83f90ff6499c2b1851300b603345e7847b06ee01ba02dc05107f200bc1fa803100561fec2cf92670a26158c2cd80411bae184423d80d680ab00bc02085ec805f01441fb802f00a200ac001800707ea016c19f838f0746015448394b480b7016c03981c9005e00c402883f900c614c4010860707ea00ac003805d021219fc02a405d839200c4020805f05c2316436e8563014233bc06e8eac80ab016c03981c900aa03140178031008200842a0800309a24a0c2068471182e1ab436e805d00c628b202ec05100620ff403e80d9044609ba02dc055005e0144018802b0082166c2cf82eb0d6211c403880310b3601042cf82eb00a214c40158021000e071402f81090cfe134202ac05107ea00bc0688261006249cc020800700ba01542fd92e51bce01b462b830900fe1b7462c805b1cce3acc093946080bb0fdc0284055805e034402885310dce00c401580410042150400380550b3e01cc067805f02120404057841300b901ce0188051005601c61fc87fa80df11ec0189273051251847584055805e034413080510a621b9c0189273008202d40e4805504861acc36e8a2d00b700c403185a90ac6044c2a188e880ab00c405a81c90056010442692e518ae153c18486dd0122018c76a402f80a214c4018802b0082) (ReplayFast.packedGroup 6 0x7c8704037812631a401b80890126086429b4093873e048202bc0cf00ae0372044c39f003e02ac08c8329022e00ec04482191ec6133c1ca812c8113045c055808916560f3c97a4089822e024c05581191ec63d843998f690ada02245a141178156045a049c0ab0262024c099cb2b079e4002049c1190156024a098c0ab275d04b607080de81570e5c00f812d02422cac1e787e10156387c70c8e030ada2d0c20c841f000a3882055c121025a2cac1e7813127262cac1e787e10156068400b8abb1b2902ae194803b16560f3c267800b01ba02cc0559449000a115459990e48263048409684cf007604be09f94b4825b046468e82190243007c090412b802e3322090c119025600f4090930682570444095801b270104ae0d08abb002e03fc30b801b19dd04a600d93ba824332741e6801b1b82068455d8e52823b397c1e68e668233007c08c411b802e34c208cc119043200dc97a4119806e045e00b81138036337207dcdab009236b207cc58d1ad500de00f803681e7005c00d8ce4806f03ec10c80f9022603ec08b83cd01e607240c380370036005c1cc8ce4806f0f3400d9351006e006c3068329036e005c0058c7919da00340b98cdb08422af207cc0fb01f2045e08980fb04320f3400b801b19de069c660411381f60864088c01729b5043e3448334821b003400140fb873e0ca434280ff01f603cc9b98107021a05cc087821504fe1e92087c03b1c1a068455d810e821b38745b0911a81f70e7c194858d021a0ca4342809501f6044470f917521c645dc88e823b24c5044601d85af07a219a207dc3290d0a03cc1cb80fb190a31bc20f8a4b0ea2006c5028eb6821f043c1cb9392821f4dec1e885e70832107c00290e522e206845578d96821b005c6af81a7199d041e00b8d5e820b005c6c940ff8036280a07ec0171b5103ee00d8ea881f3288430640f381ae4d6c10c80f180362862077c447000902f614f879e816f10e4002402f8022062422380e107ea0df429480e5281e5274091802e8163108c18a40af82fa2cb203ac03300e902b6258856f0a7a47645a680a18692160204fc4c1264901561e3860680a715bc3c68a0a80970174029805500960ba47c24075801a002a025c0531ef6019c02540558096172c337807500a601540258f711eea01742b9809f1eee028459f8f80814301747ba809f1eee15cc2ea8004813f15cc19380490b223e0203ac0530096172c7bd866f00a63d6c02a804b1eea0cac02e80491f023dc42b98f73042a1f243aa8a4080ab014c7be804b0b9601d42e5805d013e01547c0841f012a0c9c7bb83470ae63dc202ac05d1ee215cc02a409f8cd63dea03ac66f1ee9014e03a805d016202b402980ef015a012c02e8017015e34aa041c5cb0cdd01e638e844c80eb01e402580751a3901e6025805d015a03bc03c80b101063d847dc8fb31f363ed42b787c923ee113468d408380ba020c05080af1f563f6c04f8fe28163012c07780ad00ba0ba403e80b08107100402e8f6f1eca02dc7b54079815a03bc025805d00f23d847dc856f1f36020c7da82150fa61c9ca0d8d1a8107020c7dc40af8efe50c2041c56f0a7a47045a68b7f0e5e160420c8455278e0a9433c86950cb501e607780ad009601e402e8083017a02ba05dc215083e2efa057c0b1096202bc29e91df196602ea05ec0af017a12c43e4853d23a6477c5808b1d075e0d545058ad71f2902f67d58fe3241201ea041c07900ba01f431980af017a4f8c0a3835502d6020a05ec0af017a3e4c98a8f8a80f3100402e8f650a3e3dbc2b7806d0b8a01e2029c053014302c42b780a081df02b402580f101dd02f68e091c5017903c602e80af25be3f547c78fa1285e14b42c540bd803e3f1c7e080bd1f3903be033853680a7014c7b140ed800a10645a140e98b9601b2073c00d01b102b6056804a8007000c29c40e18006092206fc00329a50376001947081b7000c1df40d98006473206bc00327fd035600193fc81a7000c5ad40d180064982067c0032501032600191d4818f000c60240b98006495a02fc00323b5002e001800a80ab001402f8054815b000c2e58b951a39022620c841f000a3daa037c6270bb901961038ca68097017403780651ef6012c7c2920d1f0615bc8fe879b09f6031c7bb404b80de4e2c0378d1500de012c7c180c51f0202247be8f5b02fa01747b9844d0e3e1c9c3e88c0f26da3dfc1aa92b906a24cf41a783a701e1019603780891eb6012c338938b00ca3e0468a805d1efa3e149da8727089a3dca044c06f1a2a01bc7c1804b00ba02b47bd80891f0a15bc38780b91eed022604483250d0a3e040678f7f0ad60322067c36b2572483a064c36b23fa1e6ca5b8351098a3b7a056c06f0112012c052c36b2655022600c8f7680df032403780ad012601bc025805d0112034402e80a5002e033c2b78d2a819f005c3e98751019e007c98540cf84763462052c05d019e023e192846f0da90226047806f0096024c044805d014a3472068cfd51fa23e8404ec56f0139029605294b7019f033c2b780171a32349c67b823b164d033e7d58d2b1dd608ec65f81711491029604786870fb64c0204bc00325d1022621a9319083613b426b406f8192012c049806f018a02940b9809709860222062c3250d0901be064804b0126017419286851a3a0dac04b80171a32))) (q (ReplayFast.packedGroup 6 0x6562b980ed0d8505c62b980ed19ad05a62e3810e825704140b9811702a6024c08385790256039c0a44105803e054c0b7809300ca045c0b48573029604140b880e7002e34220b8c06526e105be08b803702e205bc00f815302e6024c01b93f3030a039c00b8d050426108426f8b510cda36920b8c11702a60194049803722a2065471380e71b3e3d140b882130842137c5a8866d230905fe10984211509045e00f811702a605fc0a280f3028a05cc00b8d5f089201ec6b4417f80ca05140b44117803e05fc049803701162d9400b81a70e46363c6d091e90892317c08b4195803e458a0a9c01f02a5056e51b804a82a7056c041815282b7054c0328093006e05540ad81450126017c00b8cca82b744b488b912700be05cc707815b0e3e069c894835307a64ae4224845506aa154489541918ae62dca0c6c1450b6d062e37f9214830b005c66841538bbe054c01b8155029e15cc0c1c421168505fe032803702f3005c6cf4169802e35920a9c01702a6024c67f81691ae2039c665416980ca356c2b98d7701f305cc5b940eba6aa012a06fc45506aa154438f40dd802e3672059c0cf0166037205ec01f27e5022606e84f501bd0196335809300ca00e404480e1012601940448037017a007c07540bd9d32022405e801f00ca024c01b80eb81d6005c02f8175028a333a075c01702ea363a05ec01f01122ec407c809300ca03ac01b864d02d2041c2fc8017017905d60688039027e155426394b4817b33f45d98d670ad602f20b4cf1f1ac2437c0b892f308aa112427790ee81f302240aa815300ca034400b81451995022e01b814c8113024c0328037011205a400b808b1aba360c0ba80e7028a3332045c179003e022a072c0e52891022e0458d631b22039c0a28cd28117022c05d8215040e051407c817b9776039455140f9999e112466b408b9abe0c9c34280f9011635a20bccd9d1ac2007c6c794cf01ce33440d08abb1b420d4c95c868508aa0d5463a8da282d305a42ef4175803e36020b4d35d002e05a20b6c13f0ce905a60b4801f1ab605b46b84169806e35ca044c08902d200dc00b8d631b3a058c6834169a6ba02260448169003e019400b80931b0234041938a21284e11542398d8b04764aa43428d8882d302242ef416588e6205a044c01f011205942b98175029605a419380bb002e1a14a204175a6d2005c0b6c573064e1a142c88d7a82cb055408383270292304400b823b01f1022601b815302ca0c9c342858d01122e743938751022e05c4a0d807b045d05966c78f3d02e210843928afc817b084c3e491fd00b247dc8f4823704662bf40af820302da02f20b1c213017715cc0a14065803e058c5c3816301760c9c032803700961a1400b8d751ac629946d541638cd6058a0b0cd711b2a365c2b5816082c701949ad4161842a050a09dc7270da21f3205dc065006e4fcc00b8b871b3901960b180370096019405d8161027615cc532801f002e04846cb413b803e024c00b813b0bf2357a0b0c0c500c904ee6b3856b0242357a05dc06502c6007c01b80c5064a4fcc97994b708aa163400b8da31b4a341411d92a880cb007c0b28163006e012c09d8065023202ec5328ace817715cc13f84b3017648049aa917b0b5e32e4a0f9496823315cc08c800480cb15cc13f84b300ca05840ba878f15aa2b3a0bad1b12295058605d91b1240245d407491a080cb171c2b9827f23624804036917702861a24032413b82ca00dc02580930276058407984b302ea0d4c95c845506aa31d40bc4175a42643920b0c4b30b8e01b48698161000904ee09d8175094e434a0bac4b302ea15ac5898179802e35a20bac0171acd04ee2e984490966438c2b58afb083204ea0b2c01f02c600dc0b7817527e6059400b8da282cb085403d8a9b02ca4b720bac44927e5058e00f803700960554049817502c652dc0a7805f028a38320b1c0370096053c9b483270d0a177c259816282eb05d40a784b30ae603140908f2b1692447a0bbc00f29ad05d60a785df0ae612cc58980171af611246b8416f802e360a0b5c0171a0905a600b8d0282c7005c9098d7a82c310649084157803e4da20aac0171ab5054e01b814f802e35ca0a6c0171ac1052600b8cfc8223020c08b40f1801e0322049c01f022200dc078804b0252006c04985730292005c0a58cdb018e0c9c67341438fa6050c02c414b84262cb40b280588293005c6608145834215cc3e98b730da2058c5d541438e4e05940ae4141801a032209ec00d01a504ee00290e4821332540844139a66247e209bc2a527ea30ec9e64135802e3382078c01f002e006c078808519cd04c61958684813f173c04f4127898635a2078c01f01e101be037827a81ff08c4a63408b883e022a079c0171ab903c607880f3006e006c07f80830126112409387e7153204c400b8cf28263130c9dd412784da16bc090856b1d423b547698127098504861b592c0823310643b841179ae6368c5028da481e703cc08b80f10966484c00d8017242210640028cf0822f00dc00d8093802e33a2044c421083e3d1a02bc01f25e900de02b8c69003e00dc02b84c90b9e006c5628e5e80af00dc044801b1cc608648144037812600dc08b8329099e015a08bc117006e133c59591b901260f3c3f08089003e386c0d39168822f00dc2678b2b2372024c1e780890157) (q (ReplayFast.packedGroup 6 0x214237802b0b921c6ca458413274604fca1141bb8f9247f48fb91e90dda02967fd90b506c23562031c381010a00ac96f846f06a6018c51080a52506300c1d781bb009606fc845908525a642220dfd115221e444c03490c2837710cca1340638702018c0dd41bd8d920d840d08d44837711bc01583510d8e14a463c849d289220a20dac56b20c506ce7f5908714ca41620d6d18516ca38aa093c571047d027604e93be814f049c84f85692145021e04380a683472e3c6eb927a833f067c10981a2835715cc2b8912e834f0334801417982f232ca0b5c2852361047696f918e821f06ac936856d231502a61428c06805700ac08e83cd18b600ac08e83cd02d639842bf8e77250602a496f91ad1d8208ec10a8a49021e283a0b5c11d079a00ac00d8161802a353208ec11d02d605820c5c569036505ae000846f245e4cac0b584cb0316114a0d2cf711bd6031c782411d823a473c08e81a5035a397473880031b8a069c74241b180363fa20d6c11d034a021400d84fd0ad2036c7b98aff20ad04760d28085068206b40d8811d00363fd20d8c1b11cb2036c96f8e5b1c824b6473541b1a692006c06d92df1fce3d6c7fc93270a3906b60d28085035a06c473e8ed725be3a4456c8ed4836306c400d81b501b63dfa0dac46f0006418c6fc857103422e9456390b70426522c78941b1803642ea0d6c1a5010a06b40d8856901b6000c96f81b5033a39146578e94836b39bc7218dc3034229b4368927083633a0c06d92df1d2e4ad472b8edb0ada4bf20d6c1ad0ad206c40d9c281103506c600d9304835b069404280db036206b411e41b1803641a20d6c27f0061069601581a50056316c0d8802b035a39dc75f8dc7034e3a2a0d6c02b010a06b20d2c1a51cc106c60158c5b010a00ac0d88e771d8a3afc064856925be012c3e98ec3050601920d8c02b035b06b40d5802b0036427c82e81bb15e106b600d90a2835715c493641a99cee010473041a580363fba0d1c2171fed067e77682151e29067614091b0832b16bc136402b810a00aa0c9c5730ade43720c7c56b0ade46920b1c5730ad615bc88240cd8ae615bc807402b815200aa04ec56b0ade4142015d2df02c600ac04e818f1d4a3a7c7538e5d1d4605cc2b78193142102760b1802b00c6006c513802b26560d5404e8173019a08540ae871f23ee1f443e4936d0ade3b6a066ceaf019a3b6204ec02b1d9e3b4404e8ecc80c7018c995418f803600aa0c5c49d09ed06162b9856f20d105a61d78168830315cc2b790d08057021496f802b1d0200546ab40cd8ade016a015c185031600ac23787d30e4e03347388e731cb24c6466f844d1cfd033601587d30ea2062c0b18015015234b46a3818f1aaa08ac314846f042a4b9c1188beb019a07340c08b390c062cd20c7c46f1a920e4c3548b7124e5062e02d81858ade04aa02dc53d23be1dec237835125060d541d7833300b60e220bcd29f0f0d05c61b6867a82df00d42ad416ba4924a0a016c4e9005905a62b891468057058c0158e8f002a3592087c46f1442043c93941278ade15ac85d4069896e2c5a031c46f0db500ae09383810056012c237928300c60ebc034861b1cb101a6034812ba42e3a0a034c27f096e2c64577878b0e0247a407b91f100d239fa015c46f024e15cc0b18ff3216a0a04015908301a24c646fb812b216100ae2b9802a82c711bc1c08a212506043c0b0c46f245e0f64941412b8342068a093c127070239c4839907b076a06e4a2285cd0fba41e2093d283265611bc839907506de043e36783c681fb00e409540dd80824bd2059c0411021027e1e49302812700dc020808b802e34da032c75123fd0106032808b0082007c00b80fd010a364a020c01f01ba173c195804102e602cc0498037021e027c4fb8323002e363c562846f18061334935948b06ce0d3420c83551b06284c6d1410f8082043c01b816a81bb022c01b80dd0083007c0938085002e049c0b980b3008205846cc823b1492085405b8d9682c3005c0878d028083005c09385cf021e01945f784711a06522c020816082a705cc0a941278116005c6b18017003e043c0b980b30116019404980370ae6049c0a9d2010f961f4c394813b031e4d9a093c127009636b401c8d91025711cc58e9449245e127453880e1284d049e2b9827f05fa06846838d9101ce334a087c127021e054c093808b006e0372087c0b302e62bf439191e90d06084c0458093006e2ab4095801f22ca4ddc087412ba30245fc00f8c5f22c1049e093812b02a7007c00b80851abd04ae0b180b2824f02cc04581631d31043e531804a8167007c0874089899a4e7c0598088822f03e48984111a9b205b2087c10f010a4da2087c08b26b9041620c818b191902ee25991dc8117007c08281730176054c049808b021e15cc0a28b2d0286005c10a805f19ae03bc661410f820a02ec0a980171abe05cc0418449024e35aa045c0bb0126017c05d8105006e022c0c28b65002e1c8c6c7844923d20442082c0bb00ca024c01b817900be005c6b2814519a902ee0a98093022e05bc08281730176043c2b9801f002e2cb46668d8101ce3402087c0f30177007c0b7811702a6024c09585730176052c29e8017040e08543bd8171021e039c0b48d0c821f024c01981530ae614f43bd80bb042a081c00b8195001a002c29f810f1b2d) (ReplayFast.packedGroup 6 0x1966b2868319f9016614180650f1d00960208db702a635b2010c041271e33d2000c05b00020084012856f0ad6025c86090b90b8e0652012c0010042016c01192f32602009422a83af17024302012c0010702355c02d8021004652dc090804b002a05d47404021800200842b990668043008400090b302fa016c0118381064e14f459691df002a3c5c7408011019e056a010cd570003016c01292f326020ebc22a802100e2008c0c28b81004652dc979845526020ebca6b800f00020e04090801516ee012c74184a3025d009601080710046009400a818500b101de0d0933480b3084c1c0853d0fa606ec5968059169a1c9c025817d0462029473d85b10b010096010805b010a0614011853d169a032c1c083271d063c6400880cf01d50086010821300e2016c0118025084601dc2b98b27246a1804a4f40778046108c00a807725e64c0422a92350ad6300203bc01500ee15ac04d40258042084c038805b016a02bc2b98b2d0a7a009470a86ef010d02d698083af165215ac2248195216d02be062906480ef2cb40be90608043008410a807100b60e0403b857314ca1f24025801523ee057c06881a10a6a03846e740778042016c03b94b71e0901de03880770ad6021404dce6f20c2418c600844d2572037c1a94085802a01c203bc07920c10086038805b00ee0084a5b84491e2900862b98015064e112478a8e151cfe2dcc03a802080ff15cc2b78d6c80e301c4011938f1ab101c603885731a8901c63e491f723fa47a429e86ef00b601c41098b2d173601640af8203175a08d411c81db053e1cb46a281bd26860344663407180b601c46a287c923ee06840af8cfb01de2092038ccc700460e049aa80d10095016e02d802300e201fc00b804105d236fa03fc0170476008c608801b271e01046888cf501ce33640a28d6c80e3016c25e805b0082008c00b8193047636346ae84b1003607049458ce51cd2361a035c353257201a6210902480b7016c0348185016901a602d802300d201ac2b9844920ce419403d80290bc101ae05a805a80d305c46a2405ba0b215cc1c08d4900b6008c193806b21160a0400a8e7300d201d46f781a108f249740cb804b04621ce440b8b4d018101a6510802307023c2410982030e9e1d445a6878f0b0201a4025406ba0b215cc1c08d4900b60c9c34281b3210e012c10a91f500b209cc00a82311ce6205c5108ad300fe53e2034c455284d016e011805b00d201ac03885730a7a1dec0428df716e600a419840858ae61f2c3e887d30e4e05f41af8079258e154c5b98dfb033616949ee818e80e34184833814f02fa0d7c038807788924192035d0590cca06446f74069864e016c034802300d615cc03b853d010a084c04cc421004d021629e877b189e3c4203bc02307020c9c063804b0966160a035d06120ce05f41af807120ca05fc782803f064e026c07381a51cde0214224906880d341643328573165a3c2400a80751ce5016e6a281711a91000600094d6808b16bc36940238056008c69c80171fe1008e011806b00b602bc022801700d101160158df50342353c2b980151cf200e409f80e11e1e084c0af8721238a52cc0cb81af04e62e2c03b8c97079251ca011c06b00b602640578017005642046fa81a10aba00a40118044815f016c0358099002e00ac2b981411e1e02bc5108aa2815f00ac05790a4813315cc01583271a9e051466980c70296341a035c02b20be00ac74c405b8056016c7f8802b1021016e01583810096192402d80690ae630dc015809906d60ea46fa8ba5034242a40358ac6813300ac852817d0f922dcc8fb8015270a30340708f0e80d7084c0c48f0e80d300ac6a78041013a36ba02dc381009600ac3248573186e00ac1c0804b0c9209fc07d805b00d201ac00a85731cf202640738f0f0426080c3a7802700fa30b2035c02b0c6101a62b98c3700560c9c034868514ca42a2034c02b21560e04856920d00d2429c0358e7907a6068a035c27f0ae601aa02dc381009600ac32480fb00b6061c13f85730702299400b90a9214a03b40be84d9241a08b456640fb84fe15cc01583271a9e299490080fa814f108c053418f8ae637f43ce8dfe82e315cc29e91d10ef60ebc9278330829f0ba4834411d8342092a053c2170629026601580991be9016e86b908100b6456404ecb0d02ce162a04cc02b1fe2417c0d08a9f15cd023e00d8740810b0a0c2b784b300d747f48ec870100d603da03fc3270d0a05c2031c1b11cb9016e8408041204100ae237802b179201fc02d805d00b6018c0a7802b25be11bc1a9805b037e0214047903923124634559811c811f023c00b8da10ad2369a047d201002e0a0c6d3406380b641bc0df805b010a00ac23783532146029c7f78aab2141016e0158085011e018c237835300b615bc2b580171b79023e0318381010a00ac237835300fe023c8a1804b23821e24518873c811f023c03fc02b25be11bc193813f0072033ca24881704c2091418482e305b601fc03b862307920262047c0630702021401592df08de0d4c0e1931925e6023c04e818f002e51040a18d40813b0e0411d84e10ade15ac04e8f551c12137a0e1c3810096018c042802b25be11bc1a981c50386005c11d8d8a838b15bc2b5915c838747ac14180171b1907060db8af280c7018c237802b010a0d4c0b1805a837f)))) (q (q (ReplayFast.packedGroup 6 0x2a449e840dd807202d205dc3d127a202140b640b9978e4f8c0a88146816b04fc95c83d3022102ce2b885731e9100f6510803c81630f3c1c8816c815f064c25f90d48157005407e409f823e00d49434093823e00d434c921c80af0c9c067402f805e535402b802f0082024c059809f0ae63ff204fc02f008200dc02983250022033c02580bb0127024c0174057802200bc02b8041006e014c19280cf0096024c05783a7019a02ec036c5730ad6402202bc01f01ba00be02b805f005e015c21b802b00220c9403683a707420cfc07580cf293901b6017801107260bcc1b883a70645015e017802b022500be1cb802f025a02d4055402f872e00ba024c01f165d00be02b802f253203fc024832500ea01b404e81171c2101b68ca80f91c5d0126024809d1c6d0126058916d003a3b22017c05701fe05040248071025e0e9c036815302be02e4140814d013e00ba036d2770289012607f8057074e004419283a900da0124092814b0ae2054c140814d8f9248048fb81ac8297052c0af412585d215cc0ad8001029901b607f81410752015c1d3806d029e049405cc1530172057e71680f9230d053e0a781458ae6004419291dd096605140678dde82b7385c07c913c828303fc02b83a902b64f9c2b8814082b715cc0a0c01b028102e614080b882a7449c07c8e0e829f12c42c1414d803e051471240ff87420e9c07f409f86d2027c191414b819a04920a0c14101f2371c1748dca82833af41748ed0826f007c083412f864a01d2096c12d05d20532096c0171ad903fe00880fe824b007c8b34113803628ca036c35300da4cf415385d0819b4cf406f8c792379019600d811280af014c008832500ca033400883a700ae0c9402980cf00960494096903f02d64012096c12d271e400a096c285271e46c481a412587a64cf4a5740cd819a40ec0298011064a47740678f648227005c67a402f80220c9401740b1805602c205ac02b016904161928104815f00ac05740a38056028a042c5310109043e27584d501b61342082c0390259040625885710fa647f4a1886d1102605a2037d1fd246a1f54913845500dd03fe2219487064501161e6804500ab0eac510805480a301442b6856921b901fe03f8da70ae23582066c0cd034e15c481d40fd81fa3a442b88ed681fb15b42b48e9681f70c9406340f78b5e04da077c5711b7901de2b88076815315c405440a58e0247a40524077850201da076c571237602a2075c49d06f902963cd8087850612d464c8087040900f601e80a481bf0f1ca5740cb959612645dd40c3a52a313a060c4b3242502e63e991f50da22c1c71440b5a192008c87540b1a306008c89b400b806600344c7800a81530a0458340a3815e405a046c1810356431a038c163021d01a605f84e91435018e87d8571233d01468ae857121b1004e2bf8012804310843dc8bc88027008433580128043014c026851900260084038806900c601441c0804b04fe15b4193878f0da21d445e982030d0a067a038c0af006e3fc2028c21900a1018e2b680690042004c10c804b015e09fc04681210966020c03192d90c8d018e7768ff31ff2018c1d48005020a3782034c04d002600840348519280a02bc0388cf9145e34ca038c219015e0c9c34280171fd616d47fb4069807200840098219015e01c467c8d2d02ea34ec05c80fd1a820bbc0348d3e80e302d40108013043202bc0ba80a9007202e4041856d0a36005c7fc806300d30cf400240639fee067c05840519dee28bc80f40138a4e004c0159344802701a403180691d6a01a40098e6d00a201c46978cf901463372034c069009902a600b8eec80d3008403480a9015f008c81940a98a2201a405480c1011901a6288801300d2401499991b11fe101a601080a90a2215a40098069050612d41e7803b069e2f241aa8455193202bc3cc86ff238a03dc553819880d30f3c7b08edd069e01a45e440a9804202a40118397206502a62888021072e4e3c04640a3896a15a405481b90e721cdc0928b4d23d2102405186ec80a7014c038c015002e3962029c1131a59004e009802100a6018c0118511262212c4140852f144e01c2029c0210026014c02680230a22030628c8c550182005c5588d3281833bb42108fea80a70084009804d004a144428c802300b6014c69681c1047603f46a040538046016c258809f002e017c07e816d1ff20ebc02940138026018c9888e6d0502062c8d88e58816b005c7f340a5a4de183a009c0a500260232026cd31002e3fa2009c0b5079e00e405c804d002502d62939013206240040ce8fec815f3bbc8028c731ffd02960468527268a026e1e78399257e05b2046cd37002e3fba044c32b0111021e07f80f6809b0ca4067813f007a28343fd804d011a0b74080408587f20a3c3fd40719cb23fec258852e80a70a0434b8052805f033c01740658076002a02cc329018d009601290510ada403a012c5710ad24022010c05725e100060008041004200942b7805880b712c41b592930185008602d802106d60004020802b047600942b7856b012e17440c480171b7a344424493b8804b016c9898021800200940104059802e36fa012c56f0ae6005c0208d6c804300840008023002e01049c78dbe8043000400b802300b6000400d802104760e040128059009600e407080650382054c9598e691b61) (q (ReplayFast.packedGroup 6 0x20740198e77019a04a2019c033072e39ca06bc0070f91025e0948e7101ae036c73b809700fa207206dc0d7063e2c0206bce7100a600041cb8e76819b39c404bc5d3015e39cc066806d1cf2025c58085cb075e50c474140cd8002014a060c42101772a7405540af815e2072059ca9b015502be003806d0b2239e2019c00700da39e401981831c6902ae003853c8067337c01980071ce20f3473e810d1b86014c8e08e6f238a02a49d48e83042a112440e408f800e2d0a046c0070d9101c6003842523b20d1430c406d805604a2035c04100a5014613f8a94807700ac8384025883200146164007815600ec012806d0ae201c4028819301ae00ac00390a303164a62003c0ab00760094003807100a2064c06b802b011a065c00a806b0349023684d8041206501460368051007602cc06f81a680e30094057406d804a00ec0cb905c804b0094015803b000e19ac0dd4025819a001c2b98025002e4162012c007007606e40128573000e005c7b8800700da03340288573089e005400c801715d61e548e9833306aa02ac01d80bb25720692036c57300764a640d180412009014601d805100e2071c020806d200615b481a4051832e0234047803b018241746f981a100a1030601d8127011a066c06680250ae641647b880db0b5e19ac9ee81a30182419206dc573019a416401d8127011a066c003805120c205f41af8c4f0eea1df43e887270aa616949ee9065089a415a028c007002e00ec028408d8076036c01d8025019a012c046857301d601043359059034612cc077c187242103ae0cb8184811b00ec012804b000e023400b812720ba09fc07781930892035a047c08f0ae6001c0cb819320b6039c8e440af819a00ec057907f0082407a047c0070076023c00c80d782be02ea047c03b000e039c02981ab0082023a066c197019a00ec06b800681bf010477b857302d503361d083a70076033403883a70742033406f802f0082004c0b440df80760e9c1d081c7019b033406f8339143d036e0cb805081af006405dd08d0ae6416a055c197038e00ee0038019017602ac01d839f01d610041e68007002e062482d40bb81560f3401d80070032005474440ab8076001c055803b000e073401d80250736064c8bc84d50719016e00b8198807700dc00380bb01ae00ec02d40d7806e02ec46e815701ae0e5c91281330946179c9098419000a03f206bc0370176001c06d83cf00b502ee1e68037000e02ec9e881988177035c1cb800706521a141e68037094602ec00c908f242642520abd05f0ada429a099d0590ada421207ed0650ada42da02dc0fd0ada016a07ed1c9000d036e06d856d0381036e0c990928177055c003406383e24b6a028cfef0ae63f9a019c0191ce900960128051000e065c0e281270ae6006400a908d006606a2028c007004a06e4003802502d606d48e4816b000e00cc0d64025817606c4012839700a1009601280530a4e04ca028c0bb000e014401b81bf036501460e480bb0362064c003805122f2074401e80db21ea018c0bf818f001a005405880fc836302ec0038017036106ce01b81c0817706cc1e680bb037a00dc0e141bd836602ec1e681ca836706cc01b81bc83a3001c0e6c02b003245e20d9c1970365072e2b881931d7242620e4c08d0392065c0e540bb873e02ea0e5d0570ae241ea0e4c007006e415c00c81bd079a41b20e3c1c5036b06d482e41c58ada15cc84f41b9802e049a019c039027e02d402f8032811b02340dc8ffd0ae640520dcc0410371070e0cc8006838306b400341bfa80a47220dec0070ada0064849940500b506ce0d992c8837700648b341b9a0de15cc82b41b38ada15c485d41b1800e0f340d6c01920b5049e0c2812720b906ae00a81a4834f3c342b98f04834b39bc2b98e7683474ecc82f419f84ba30aa0cecb8b18ca4b6a0ccc019029d065e00b800683270064003418180263fd2077d06f23f6428203fc5cf00fe296420a407f8b9e10549569316800f001c03f8037008234dc003807f008215cc697407f80fe060400380ef079a1ada0c7cf230ad23c9a0c5c06b011d06062b88007030201c400f816322cd06062b8800701de0f34024406380c615a42b690fe81df32d42b680ee800f35142b980071a9903de35280f6800f062c0c781811a8a0ca42b88d590d0a35541e68d4b025a001a0c7c3971a91062e6a281810312353c6a285711ab231a40034189879a15c484c866b211d061e20c841f000a41920c0cd450ada354a0b5c0410a2d05a6020932882c7005c6a18065002e0f346d38d7f18be00020afd1670082409a04ec09d0ae20082011c02b0046426a0adc419083e051a0abc01920f9054e618908c82a31f4c378821308422cb45dc8618829f4d3473a414d8032001a0a5c53d0ef62e220a3d095000a42620a2c0151aa9050617c8129930639d2088d09901f300646ac405b802a39f202acd55002a39fa010c12902ae015402d8111004203e400b8ccb021a33fa07cc1410235015608d81110082005c6bf82e91ae500ce01992b906a60154a6c8c7080b7177c0ab805b0222046c0208399002e35fc9c78d7280b70e5c0ab811b0222010400b8ccb1afe35cc07c805b1aed0446088815682831f4c0d0813a825f0684947412d883e00eca014125870e11d208bc0171a7d044e2b79420822300ac9ae40eb8176) (ReplayFast.packedGroup 6 0xe5c0418011008e003c02c801500c60004849905b1a960664068803901c237c400693a880c7005402c8397008e003c008808320da41d46a3806320e61124136836b0b760d3ca5b817507b1018e6078727258e415c0d080f11bd9005602c80470022020c062801520da06546a3907301ae47dc1d492c71bda068482b401580b2011c33880c500420e5c00780110106000403181251a9601e405c801500f7512401940798022011c0418059072e003c00080c5004203fc031d09100f2352a02cc0470022020c3388fe900a63fc47f68ff9007203847768181018a065401080a71fe5011e017804100264ca4020811b008200bc9c6867101060314020806b0022011c8219053205e108c04c8352808f03140208117047604ba008c01f0022031401040118ce24c7c0a6808300320044211806d1aad004619280cf002233ea01ac02b27110036785821320d90026003906c800705ec0048003015e53e401a4009827a003400480cb021e00d6004921d0562024a004c003015e047c006800909d60c8c0ef80e50006002405784eb0646032c3f694a502dd00260bd809f243a0a3414580030552002414c822703f24f72004c003062e05ba001c003060a002490e828d01250026275805900060c14031828d0a9e0bb407d80090b8e31b2004c307060a04f4113809a8007002409e8035001a032402382b300f64874278800309a201ac0a040478012014c0cd807d008d018e09e8062808f0034064813d001204545658bbb019613c407183230532031c00181f307da167c023806b00c713440494047806602b404b4009806a002415c813f033e0a64023806280132b2c00484450196047c01a813f020602141914009827e0022057c3f90551026e5659259177501f6103808c80e703ac01040438086003c03e8f0500e64164210808e80e73f9c04d802100e6000482b409b86d6108c04c83508087010c6a2407d9fce01f4a5b905880fb003c015905f20ae0004047841f00fa008204cc4550219020620f808e80f7048c0068a69017d009e3a780271a950156109805516ba080c6f8874f01a2352c04c907c80ab008413982812132051c8fc8419094610243cc8789027100867fb8d55004242dc02a800f079a01ea02ac055210e3554832801902e2425202acd55028a00cc03d8021216e0e5c00790650bf238540c883a91bf500869cd90950042003c6aa8043802a00a610c803280433fdc6aa939b212a010c02e90a920ca12cc02a80211bf600a40909086805305e4014855c80434e6c84a80551fee355402e90a9002a00cc1938177210e01d461693bd217e16340104055a73642540218d5500ba42a400a803309660c9c02a8dfb024e0ea403a8c2c80ab385483281911fed010e7c08ff720ca015485f809b2736425456180811bf6068402180ae810300ac8548327210e031c6168a9c808700e407481af25b602048328ff7034229b40c286df04e6010c085869081d341947fb81a1217e21bc39d409b813600cc7fb906501a204746fd409ba17e3fdc832805f1bf64e6c84a802b2152026c007870f1c2a05aa034c1a10309002603a800d023e01a4004405581d201520c4c083000103a67c08ff727364254a02800f01d200860009076800f001c01040a7800e029a0a5c0070295061600391e68187001c0614183800e2c1a0bfc007186d01e600380788277001c09d4143800e050a090c007024105f600393d482d7001c5b94169800e471a0b0c0070e69057e0038b1082af001c64f4153800e0d1a0a8c00726a904ce0038770825f001c5934129800e47d2093c00715f5043600392348213001c5f040df800e47f206dc007238103660038384819b001c1c440c1800e197205ac0070cbd025600391ea80f7006484a405d80564e72007c0cd1fde0174007907e80bb054c05a8fef012a4284618908d024e01ec02e4095986242341938095000e41741938fef0b8e0434851805d01be031ca0c8df2816b030478640af849600ca007c16100663534007909d003242341d38554801f001c0078df320ba06846a6817d025e0bf40d78273015e01740b08033027e00e4070810906220672057c007034205f417e827f20dd003e0a98d4d001e0364057407b80f63c3405a80d101b641fa05ac07b1e1a35346f98015006600e405a909f0902417203dcd4d015e0c9c0638df320de0854015909b1a9a00e4070907f20ba107c03d81a100522d02093c0071a9a41bc00a803301ce37cc7f78ba520b904360038d4d021a428c2e390a120de41740938df3174a3fba093c53f00ea02ba086d06f014a1cdc6a680150066039c6f98fef20de02a482e40fd800e1f4a075c0070b11037e140906e81b73fbc0038d4d0056426c0a8906e819b426c0158152815f0054019409780660c9c19483dd012e24ea004c0090c7502b600e81cf2125025e04b908d076a424a04bc3b70766427a03bc00716d501be003929680db001c360403380da001c73c80331cee01dc7398e71012e3a0c056881d015e107c73a86c11d0201bc98a8e7c815b001c0568e75012e3a0c002841900da39e403b83471ce502b604b84491d05025e003806d1cf239c403b8e73006639dc2588097015e014c00085c51cde0a049e2920a812f39d40368e79006602b473b40778752033474180971c6a370c0298e71042601dc73740cd818a))) (q (ReplayFast.packedGroup 6 0x3fea005c0030016003c00ac05304324bc2005c00d000a000c0088ffb05023fc47f584b124260084397811308321e2c0ab91e90f36204c8df800b17b1000e001800d1021000e984800300a600740458381002a012c03b8018802b00540298039003e002495c835307a6015c247813f01ba1feca6c804f008a3a6a00ac0050702001c00a827f00960a0400b80111a8500560028381002a00ec0254015800a149c0048015036e4ca200ac005000e014c0848017046208ec0b28d408017160425886030169001628c8001002e002c0028001008235841748d6c800b001409b8000800b005400e801b000900769f2835500dd006e000801b02e603f4393801d15fa055200ec001005e052200dc397001600040208017026e35946b0870f1ad900660a88008802b000409a801b0001002e0068d63002e0002002c0f30001000e00f800880030004004800316750006001801d000a004400082e9001e0e5c82c801901863512001c01d0006002c00a8025001d000e00580290006002c1cf8ded03420f341259074800700140018281007d000e00583cd000a03f436887510306080c1098003006200a200ec00d000a417c838800b0022008c000828100390016006800520be41c47bd800b04fe008c00ec18503420e7c6fa4005800a00dc00e8033072e012a00ec037000a415c00e83a900d237b201bc005006e41ac82b8f73003a12d407e80db030a484c093870516fe068421080f524ea030201bc005006e012c7b8801d01fa1b440c1839f1ba900de0028033814a037a002c0010066010c007803720d600140408020800b415c00583cd000a035420c8127094609d201bc0010066010c0078037008e41640c380ab00b22a74004404784fe04a40108005083206140d0839f011e37ba01bc00100663dd405593e90832107c01b40338066010e1c0804b0086012402390568093062403b8008808712cc021804782a2002a021c0ef20b100f6006805f02da14ac26881048033010c8304015801e12cc258803f0095002e00480152712002c9af80ab169a03f43a880db238a1bfc00c817d008e0004054803d010e4e2a023c0090016005402c935e806f0014010400b801600ce1cb800e801700240058015801a2bd2005c3810012002c00c80770096331c068803d02fa3522005c00907024e1c005800100ee011a005c4b101521ce48ef8b4d0142282a004c03320b6036c8e28009009200cc82d8fed001600dc054827f0029012600580370066416c0348fec80674bd40198137031a002e00592f500a2002c020809d0091014609b800b801a002c019839f001d00ce01980bc806f16dc6f8400ba11e002c25884b3002900ce09b8017006e00ca023c011009500ae0b19050803b0a041428f72801b0074015800d20b600ac083400d80ce0074015800d008e19ac0288fed20622b648174051805619ac00e804700a242640768df080a30074023866b005601447128ad91c4501460d08035827603f2006c01d00564d1400e866b005600346a58033813a366a006c04700560cac00b805b000201d4006401d8a4e007c59d80350cd60004195801901fa2d4c368801d042602a40198cc700ea33ea006c00d16a5011e015842e800737e40018f12807b00f4663403f8022000201ec00319f5000607c803d1bfe3fec00080aa807b00f48458047022100f602f812a8003426483d803d0002003a01ed09920f600fc83481a1007a3e140288184807b02c401e4047805642b405d802b215a108478c80e7007b04ac0358064807705fc003402782a2012a012c15f0155000600091df0efe0362005c3a920fa01741cf905b075241f48368fed0ba6003c00580271eee009413f81012131009e00180551e15002e836905b2126174c0058f0b001a108402a8a3b1eed002e1c0905b20da10040018f77096609fc08c852f045a13640058e74804b009c7bb80250d0a00141948419007500961d4907d0042107c012803b8266003a012c12d029d00567bb80272131004602380150042009401d801101d64d7a00ac047002a011c9c3803b808e00f4008906b004e11240108081004b011c01d8061004a16ac98f4061808e19ac838403b808e009c01e803a808f0104023866b1021011e00b8041003e34d40208017005a11240598d3e805b005c02080111a65009e013906c804b00f4007804700c20094002841902a600940988af500790096008803d000600940398af5273e4ddc54184f5003a034c8f68032804b000c01e84a3099a00940109213004201c47874025899a00f457a80030022133401284a308121e643c48005098e112c24c802d007a03341d9807a80c300f4008935e80bb484c010405981d60084002841902a5011e007803d0022011c6f780591bea03ac98a80211bf2001420c806d02c237f407b8df680b300740448032808f003c008803d00b200540238020802b00f4008935f002a001202cc5270079011e10a814b011a068482c403d804e0c9c2c68027064e1a140108011008e2cac10c926f007a11a4029835101fa08541aa872702ba01bc3324047804e0c9c3428021001e000402380b30145011e0088fea804f3fb4008907d008e423c2e7939f099a106482d805900c237c40018f0b004e04c402e807f28be47c202cc215001a02dc0104047802241f4326815b011d005620c808e8023) (q (ReplayFast.packedGroup 2 0x4001c009072e000a004c0050006002c01780130a4e0024196809d007600ac016804a80170054006800300163fec293800900a63fc40079431075e00f4013400b801a3fc4293800900a608640078011004d000e02680031fd6014c0058017001e00749784017801a00147f88f5b0966484c01081190066) (ReplayFast.packedGroup 1 0x180070002001407e872b0012050c005815901220252005c0030002001c002814302ce07f40b440098002000c01a8004800f000400380048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42479 : (runProg 6 (evenMask 217) (s42479,get4 s42479 0) p42479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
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
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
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
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h73 h75 h82 h83 h85 h89 h102 h111 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u38 := (R u102 Z1924 102)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s42479 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R (R Z7503 u82 82) u85 85),(R u65 Z20 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4751,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨Z3009,(R (R Z6971 u85 85) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z353,Z4094,(R Z7590 u83 83),Z353⟩,⟨Z1484,Z5192,Z1484,Z1484⟩,⟨(R u48 Z2253 48),Z6560,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u54 54),(R Z7105 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z665 u73 73),Z4294,(R Z7682 u85 85),(R Z665 u73 73)⟩,⟨(R u32 Z1639 32),Z5541,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2404 48),(R Z6754 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3446,(R Z7213 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z1015,Z4510,Z7801,Z1015⟩,⟨Z1871,Z5836,Z1871,Z1871⟩,⟨Z2789,(R Z6839 u68 68),Z2789,Z2789⟩,⟨Z3656,(R Z7420 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3877,(R Z7524 u82 82),(R u3 Z146 3)⟩,⟨Z1349,Z4932,Z1349,Z1349⟩,⟨Z2145,(R Z6389 u82 82),Z2145,Z2145⟩,⟨(R Z3049 u115 115),Z7006,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z475,Z4146,(R Z7609 u83 83),Z475⟩,⟨(R u32 Z1522 32),Z5264,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,Z6641,Z2292,Z2292⟩,⟨Z3235,(R Z7124 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z703,Z4348,(R Z7703 u89 89),Z703⟩,⟨(R u96 Z1657 96),Z5580,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),(R Z6786 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3491,(R Z7231 u85 85),Z3491,Z3491⟩⟩,⟨⟨Z1101,Z4564,Z7849,Z1101⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z5960 u68 68),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R Z2838 u115 115),(R Z6859 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3708,(R Z7437 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z261,Z3994,(R Z7549 u82 82),Z261⟩,⟨(R u75 Z1396 75),Z5069,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2179,(R Z6448 u83 83),Z2179,Z2179⟩,⟨Z3093,(R Z7068 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u75 Z544 75),Z4186,(R Z7632 u83 83),(R u75 Z544 75)⟩,⟨(R u96 Z1560 96),Z5336,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R Z6713 u68 68),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7149,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z762 75),Z4398,(R Z7728 u89 89),(R u75 Z762 75)⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R (R Z6804 u68 68) u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3533,Z7262,Z3533,Z3533⟩⟩,⟨⟨Z1184,Z4638,Z1184,Z1184⟩,⟨Z2004,(R Z6005 u68 68),Z2004,Z2004⟩,⟨Z2885,Z6886,Z2885,Z2885⟩,⟨Z3761,Z7457,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4042,(R (R Z7572 u83 83) u85 85),(R u3 Z305 3)⟩,⟨(R u96 Z1445 96),Z5138,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R Z6504 u89 89),Z2217,Z2217⟩,⟨Z3132,(R Z7087 u82 82),Z3132,Z3132⟩⟩,⟨⟨Z591,Z4242,(R Z7653 u85 85),Z591⟩,⟨(R u96 Z1602 96),Z5417,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R (R Z6736 u68 68) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,(R Z7190 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z941,Z4450,Z7769,Z941⟩,⟨Z1837,Z5727,Z1837,Z1837⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6821 u68 68) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3595,(R Z7401 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u32 Z1218 32),Z4688,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z6120 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6946 u82 82) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3826,Z7486,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R (R Z7508 u82 82) u85 85),(R u65 Z30 65)⟩,⟨Z1309,Z4773,Z1309,Z1309⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6320,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6979 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4110,(R Z7595 u83 83),Z378⟩,⟨Z1490,Z5217,Z1490,Z1490⟩,⟨(R u48 Z2260 48),Z6580,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3189 118),(R Z7109 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z670 u73 73),Z4302,(R Z7688 u89 89),(R Z670 u73 73)⟩,⟨(R u96 Z1645 96),Z5550,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R Z6758 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,(R Z7217 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4526,Z7813,(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5859,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2797,(R Z6845 u68 68),Z2797,Z2797⟩,⟨Z3665,(R Z7424 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3881,(R Z7532 u82 82),(R u3 Z151 3)⟩,⟨(R Z1356 u89 89),Z5053,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2164,(R (R Z6401 u83 83) u85 85),Z2164,Z2164⟩,⟨Z3054,Z7013,Z3054,Z3054⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4158,(R Z7615 u83 83),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z5272,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2304,Z6664,Z2304,Z2304⟩,⟨Z3252,Z7128,Z3252,Z3252⟩⟩,⟨⟨Z720,Z4362,(R Z7708 u89 89),Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5597,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2477 112),(R Z6791 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,(R Z7238 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R u118 Z1137 118),Z4574,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R (R Z5977 u68 68) u83 83),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R Z2864 u54 54),(R Z6863 u68 68),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3718,(R Z7442 u89 89),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4006,(R Z7554 u82 82),(R u102 Z282 102)⟩,⟨(R u32 Z1414 32),Z5077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,(R Z6460 u85 85),Z2183,Z2183⟩,⟨Z3103,Z7072,Z3103,Z3103⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4198,(R (R Z7636 u85 85) u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z5362,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R (R Z6719 u68 68) u85 85),Z2338,Z2338⟩,⟨Z3318,Z7157,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4406,Z7734,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1783 3),Z5689,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2645,(R (R Z6808 u68 68) u83 83),Z2645,Z2645⟩,⟨Z3555,Z7271,Z3555,Z3555⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4650,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2010,(R Z6018 u68 68),Z2010,Z2010⟩,⟨(R u113 Z2927 113),Z6897,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3765,Z7465,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4054,(R (R Z7577 u83 83) u85 85),(R u3 Z317 3)⟩,⟨(R u96 Z1452 96),Z5144,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2224 75),(R Z6524 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3143,(R Z7092 u82 82),Z3143,Z3143⟩⟩,⟨⟨(R Z617 u68 68),Z4258,(R Z7659 u85 85),(R Z617 u68 68)⟩,⟨(R u96 Z1606 96),Z5508,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z6740 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,Z7199,Z3397,Z3397⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4466,Z7778,(R (R Z958 u17 17) u51 51)⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,⟨(R u49 Z2692 49),(R (R Z6826 u68 68) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3616,(R Z7407 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u96 Z1232 96),Z4698,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6132,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R Z6956 u82 82),Z2984,Z2984⟩,⟨Z3830,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3869,(R (R Z7512 u82 82) u89 89),(R u65 Z70 65)⟩,⟨Z1314,Z4860,Z1314,Z1314⟩,⟨(R Z2131 u73 73),Z6348,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3031,(R Z6985 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R Z400 u68 68),Z4124,(R Z7599 u83 83),(R Z400 u68 68)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5242,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6604,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3201 118),(R Z7114 u85 85),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z678,Z4314,(R Z7694 u89 89),Z678⟩,⟨(R u96 Z1649 96),Z5565,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z6763 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3460,(R Z7221 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z1046,Z4538,Z7819,Z1046⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5868,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R Z2813 u51 51),(R Z6849 u68 68),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3680,(R Z7428 u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z161,Z3885,(R Z7538 u82 82),Z161⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨Z2168,(R Z6412 u83 83),Z2168,Z2168⟩,⟨Z3078,Z7025,Z3078,Z3078⟩⟩,⟨⟨Z501,Z4166,(R Z7620 u83 83),Z501⟩,⟨(R u96 Z1546 96),Z5303,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z6692,Z2312,Z2312⟩,⟨(R Z3260 u111 111),Z7139,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z738,Z4374,(R Z7712 u89 89),Z738⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u38 38) u50 50),Z5606,(R (R (R (R Z1735 u2 2) u33 33) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u33 33) u38 38) u50 50)⟩,⟨(R u112 Z2481 112),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,(R Z7242 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z1149,Z4584,Z1149,Z1149⟩,⟨Z1989,(R (R Z5981 u68 68) u85 85),Z1989,Z1989⟩,⟨(R u118 Z2869 118),(R Z6870 u68 68),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3724,Z7446,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z287,Z4020,(R Z7563 u82 82),Z287⟩,⟨(R u32 Z1424 32),Z5100,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2187,(R Z6480 u85 85),Z2187,Z2187⟩,⟨Z3109,Z7076,Z3109,Z3109⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4212,(R (R Z7642 u85 85) u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z5370,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u111 111),(R Z6723 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4416,Z7742,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5700,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6812 u68 68) u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3561,Z7280,Z3561,Z3561⟩⟩,⟨⟨Z1201,Z4662,Z1201,Z1201⟩,⟨Z2019,(R Z6028 u68 68),Z2019,Z2019⟩,⟨(R Z2942 u89 89),(R Z6906 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3773,Z7471,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z335,Z4066,(R (R Z7581 u83 83) u89 89),Z335⟩,⟨Z1463,Z5152,Z1463,Z1463⟩,⟨(R u75 Z2231 75),(R Z6532 u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3153 u117 117),(R (R Z7096 u83 83) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z628,Z4270,(R Z7665 u85 85),Z628⟩,⟨(R u32 Z1627 32),Z5525,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z6745 u68 68),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3420,(R (R Z7204 u82 82) u89 89),Z3420,Z3420⟩⟩,⟨⟨Z992,Z4484,Z7784,Z992⟩,⟨Z1856,Z5765,Z1856,Z1856⟩,⟨(R u49 Z2699 49),(R (R Z6830 u68 68) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3620,(R (R Z7411 u83 83) u85 85),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z1241 96),Z4714,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6159,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2993 u114 114),(R Z6962 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3847,(R (R Z7494 u82 82) u83 83),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3873,(R (R Z7516 u82 82) u89 89),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1324,Z4904,Z1324,Z1324⟩,⟨Z2136,(R Z6372 u82 82),Z2136,Z2136⟩,⟨Z3041,Z6992,Z3041,Z3041⟩⟩,⟨⟨(R Z405 u68 68),Z4134,(R Z7604 u83 83),(R Z405 u68 68)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5260,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z6624,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3228,(R Z7119 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z694,Z4330,(R Z7698 u89 89),Z694⟩,⟨(R u96 Z1653 96),Z5576,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2460 48),(R (R Z6782 u68 68) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3465,(R Z7226 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4550,Z7832,(R (R Z1068 u5 5) u17 17)⟩,⟨(R u102 Z1957 102),(R Z5875 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2833,(R Z6854 u68 68),Z2833,Z2833⟩,⟨Z3701,(R Z7433 u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3982,(R Z7544 u82 82),(R u65 Z231 65)⟩,⟨Z1373,Z5065,Z1373,Z1373⟩,⟨Z2172,(R Z6425 u83 83),Z2172,Z2172⟩,⟨Z3086,Z7044,Z3086,Z3086⟩⟩,⟨⟨(R Z507 u73 73),Z4174,(R Z7628 u83 83),(R Z507 u73 73)⟩,⟨(R u96 Z1556 96),Z5309,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2316,Z6704,Z2316,Z2316⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7144,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z747 u11 11),Z4390,(R Z7720 u89 89),(R Z747 u11 11)⟩,⟨(R u102 Z1751 102),Z5651,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u112 Z2485 112),(R (R Z6799 u68 68) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3524,Z7254,Z3524,Z3524⟩⟩,⟨⟨Z1164,Z4626,Z1164,Z1164⟩,⟨Z1997,(R Z5994 u68 68),Z1997,Z1997⟩,⟨Z2876,(R Z6878 u68 68),Z2876,Z2876⟩,⟨Z3756,Z7452,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4030,(R (R Z7568 u83 83) u85 85),(R u102 Z292 102)⟩,⟨(R u32 Z1431 32),Z5122,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2211 u11 11),(R Z6489 u85 85),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3125,(R (R Z7082 u82 82) u83 83),Z3125,Z3125⟩⟩,⟨⟨(R Z586 u11 11),Z4230,(R Z7648 u85 85),(R Z586 u11 11)⟩,⟨(R u32 Z1582 32),Z5393,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2347 u111 111),(R Z6730 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3337,Z7171,Z3337,Z3337⟩⟩,⟨⟨Z894,Z4430,Z7753,Z894⟩,⟨Z1822,Z5706,Z1822,Z1822⟩,⟨Z2672,(R (R Z6817 u68 68) u83 83),Z2672,Z2672⟩,⟨Z3572,Z7291,Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1210 32),Z4678,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2027 u111 111),Z6088,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2962,(R Z6935 u89 89),Z2962,Z2962⟩,⟨Z3799,Z7477,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4078,(R (R Z7586 u83 83) u89 89),(R Z348 u67 67)⟩,⟨Z1478,Z5184,Z1478,Z1478⟩,⟨(R u48 Z2243 48),Z6544,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z7100 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z647,Z4286,(R Z7672 u85 85),Z647⟩,⟨(R u32 Z1632 32),Z5530,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z6750 u68 68) u82 82),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3436,(R Z7208 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z1001,Z4498,Z7793,Z1001⟩,⟨(R Z1867 u68 68),Z5788,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u118 (R u102 Z2776 102) 118),(R (R Z6835 u68 68) u89 89),(R u118 (R u102 Z2776 102) 118),(R u118 (R u102 Z2776 102) 118)⟩,⟨Z3637,(R Z7415 u83 83),Z3637,Z3637⟩⟩,⟨⟨(R u96 Z1247 96),Z4722,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6204,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R Z2998 u114 114),(R Z6967 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3852,(R (R Z7499 u82 82) u83 83),Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7504 u82 82) u85 85),(R u65 Z22 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4757,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6230,Z2084,Z2084⟩,⟨Z3018,(R Z6973 u85 85),Z3018,Z3018⟩⟩,⟨⟨Z354,Z4098,(R Z7591 u83 83),Z354⟩,⟨Z1485,Z5197,Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z6564,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z7106 u83 83),Z3181,Z3181⟩⟩,⟨⟨(R Z666 u73 73),Z4296,(R Z7683 u85 85),(R Z666 u73 73)⟩,⟨(R u32 Z1642 32),Z5543,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R Z6755 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3447,(R Z7214 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z4512,Z7802,(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5837,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2791,(R Z6840 u68 68),Z2791,Z2791⟩,⟨Z3658,(R Z7421 u83 83),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3878,(R Z7525 u82 82),(R u3 Z147 3)⟩,⟨Z1352,Z4945,Z1352,Z1352⟩,⟨Z2146,(R Z6391 u82 82),Z2146,Z2146⟩,⟨(R Z3050 u115 115),Z7007,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z478,Z4148,(R Z7611 u83 83),Z478⟩,⟨(R u32 Z1523 32),Z5265,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6648,Z2295,Z2295⟩,⟨Z3236,(R Z7125 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z714,Z4350,(R Z7704 u89 89),Z714⟩,⟨(R u96 Z1658 96),Z5581,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2468 48),(R Z6787 u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3493,(R Z7234 u85 85),Z3493,Z3493⟩⟩,⟨⟨Z1107,Z4566,Z7850,Z1107⟩,⟨(R u102 Z1963 102),(R Z5964 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6860 u68 68),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3710,(R Z7438 u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3996,(R Z7550 u82 82),(R (R Z268 u2 2) u5 5)⟩,⟨(R u75 Z1405 75),Z5070,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2180,(R (R Z6450 u85 85) u89 89),Z2180,Z2180⟩,⟨Z3094,(R Z7069 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R u75 Z545 75),Z4188,(R (R Z7633 u85 85) u89 89),(R u75 Z545 75)⟩,⟨(R u96 Z1561 96),Z5337,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,(R Z6714 u68 68),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7150,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z767 75),Z4400,(R Z7729 u89 89),(R u75 Z767 75)⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨(R u113 Z2520 113),(R (R Z6805 u68 68) u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3540,Z7265,Z3540,Z3540⟩⟩,⟨⟨Z1194,Z4642,Z1194,Z1194⟩,⟨Z2006,(R Z6008 u68 68),Z2006,Z2006⟩,⟨Z2891,(R Z6888 u83 83),Z2891,Z2891⟩,⟨Z3762,Z7458,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z308,Z4044,(R (R Z7574 u83 83) u85 85),Z308⟩,⟨(R u96 Z1446 96),Z5140,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,(R Z6508 u89 89),Z2218,Z2218⟩,⟨Z3134,(R Z7088 u82 82),Z3134,Z3134⟩⟩,⟨⟨(R u75 Z594 75),Z4246,(R Z7656 u85 85),(R u75 Z594 75)⟩,⟨(R u96 Z1603 96),Z5432,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R (R Z6737 u68 68) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R Z7191 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u3 Z942 3),Z4454,Z7770,(R u3 Z942 3)⟩,⟨Z1843,Z5733,Z1843,Z1843⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6822 u68 68) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3613,(R Z7402 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1219 32),Z4690,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6124 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6947 u82 82) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3827,Z7487,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3864,(R (R Z7509 u82 82) u85 85),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1310,Z4779,Z1310,Z1310⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6324,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R Z6981 u85 85),Z3026,Z3026⟩⟩,⟨⟨Z379,Z4114,(R Z7596 u83 83),Z379⟩,⟨Z1502,Z5224,Z1502,Z1502⟩,⟨(R u48 Z2261 48),Z6588,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3190,(R Z7110 u85 85),Z3190,Z3190⟩⟩,⟨⟨Z671,Z4306,(R Z7689 u89 89),Z671⟩,⟨(R u96 Z1646 96),Z5562,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),(R Z6760 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,(R Z7218 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4530,Z7814,(R (R Z1040 u68 68) u83 83)⟩,⟨(R u102 Z1899 102),Z5864,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2802,(R Z6846 u68 68),Z2802,Z2802⟩,⟨Z3666,(R Z7425 u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z158,Z3882,(R Z7533 u82 82),Z158⟩,⟨(R (R Z1357 u82 82) u89 89),Z5056,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2165,(R (R Z6402 u83 83) u85 85),Z2165,Z2165⟩,⟨Z3073,Z7014,Z3073,Z3073⟩⟩,⟨⟨Z496,Z4160,(R Z7616 u83 83),Z496⟩,⟨(R u32 Z1533 32),Z5287,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2307,Z6665,Z2307,Z2307⟩,⟨Z3255,Z7131,Z3255,Z3255⟩⟩,⟨⟨Z721,Z4364,(R Z7709 u89 89),Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5601,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2478 112),(R Z6792 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3506,(R Z7239 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R u118 Z1141 118),Z4576,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R (R Z5978 u68 68) u83 83),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z2865,(R Z6866 u68 68),Z2865,Z2865⟩,⟨Z3719,(R Z7443 u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u102 Z283 102),Z4010,(R Z7555 u82 82),(R u102 Z283 102)⟩,⟨(R u32 Z1418 32),Z5083,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2184,(R Z6464 u85 85),Z2184,Z2184⟩,⟨Z3104,Z7073,Z3104,Z3104⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4202,(R (R Z7639 u85 85) u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),Z5363,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,(R (R Z6720 u68 68) u89 89),Z2339,Z2339⟩,⟨Z3322,Z7159,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4408,Z7737,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z5692,Z1796,Z1796⟩,⟨Z2646,(R (R Z6809 u68 68) u83 83),Z2646,Z2646⟩,⟨Z3557,Z7275,Z3557,Z3557⟩⟩,⟨⟨(R Z1198 u85 85),Z4654,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2013,(R Z6022 u68 68),Z2013,Z2013⟩,⟨(R u113 Z2930 113),Z6900,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3767,Z7466,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4058,(R (R Z7578 u83 83) u89 89),(R u3 Z318 3)⟩,⟨(R u96 Z1456 96),Z5145,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2225 75),(R Z6525 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3147,(R Z7093 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z618,Z4260,(R Z7660 u85 85),Z618⟩,⟨(R u96 Z1607 96),Z5513,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z6741 u68 68),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3399,Z7201,Z3399,Z3399⟩⟩,⟨⟨Z989,Z4470,Z7780,Z989⟩,⟨Z1847,Z5746,Z1847,Z1847⟩,⟨(R u49 Z2693 49),(R (R Z6827 u68 68) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3617,(R Z7408 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u96 Z1235 96),Z4702,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6136,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R (R Z6959 u83 83) u85 85),Z2985,Z2985⟩,⟨Z3831,(R (R Z7491 u82 82) u83 83),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3870,(R (R Z7513 u82 82) u89 89),(R (R Z87 u68 68) u82 82)⟩,⟨Z1315,Z4863,Z1315,Z1315⟩,⟨(R Z2133 u73 73),(R (R Z6349 u82 82) u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3032,(R Z6988 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R Z401 u68 68),Z4126,(R Z7601 u83 83),(R Z401 u68 68)⟩,⟨(R Z1515 u89 89),Z5247,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),Z6608,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,(R Z7115 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z679,Z4318,(R Z7695 u89 89),Z679⟩,⟨(R u96 Z1650 96),Z5569,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z6779 u68 68) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3462,(R Z7223 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z1051,Z4540,Z7820,Z1051⟩,⟨(R u102 Z1954 102),Z5870,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2821,(R Z6850 u68 68),Z2821,Z2821⟩,⟨Z3684,(R Z7430 u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,(R Z7539 u82 82),(R u65 Z221 65)⟩,⟨Z1362,Z5060,Z1362,Z1362⟩,⟨Z2169,(R Z6414 u83 83),Z2169,Z2169⟩,⟨Z3080,Z7034,Z3080,Z3080⟩⟩,⟨⟨Z503,Z4168,(R Z7621 u83 83),Z503⟩,⟨(R u96 Z1547 96),Z5304,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z6696,Z2313,Z2313⟩,⟨(R Z3261 u111 111),Z7141,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z739,Z4378,(R Z7714 u89 89),Z739⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5628,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6796 u68 68) u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3519,(R Z7244 u89 89),Z3519,Z3519⟩⟩,⟨⟨Z1159,Z4586,Z1159,Z1159⟩,⟨Z1990,(R (R Z5983 u68 68) u85 85),Z1990,Z1990⟩,⟨(R u118 Z2870 118),(R Z6871 u68 68),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3733,Z7447,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4022,(R Z7564 u82 82),(R u102 Z288 102)⟩,⟨(R u32 Z1425 32),Z5104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2188,(R Z6482 u85 85),Z2188,Z2188⟩,⟨Z3113,Z7078,Z3113,Z3113⟩⟩,⟨⟨Z565,Z4214,(R Z7643 u85 85),Z565⟩,⟨(R u32 Z1579 32),Z5374,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2343 u111 111),(R Z6724 u68 68),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3331,Z7167,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4418,Z7746,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5701,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6814 u68 68) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3563,Z7287,Z3563,Z3563⟩⟩,⟨⟨(R u32 Z1203 32),Z4666,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2022,Z6034,Z2022,Z2022⟩,⟨Z2946,Z6914,Z2946,Z2946⟩,⟨Z3774,Z7472,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z336,Z4068,(R (R Z7582 u83 83) u89 89),Z336⟩,⟨Z1466,Z5167,Z1466,Z1466⟩,⟨(R u75 Z2235 75),Z6536,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3155 u117 117),(R Z7097 u83 83),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z634,Z4274,(R Z7666 u85 85),Z634⟩,⟨(R u32 Z1628 32),Z5526,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),(R Z6746 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,(R Z7205 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z993,Z4486,Z7785,Z993⟩,⟨Z1858,Z5767,Z1858,Z1858⟩,⟨(R u49 Z2700 49),(R (R Z6831 u68 68) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3632,(R (R Z7412 u83 83) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R u96 Z1242 96),Z4716,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z6168,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2994 u114 114),(R Z6963 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3848,(R (R Z7495 u82 82) u83 83),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3874,(R (R Z7519 u82 82) u89 89),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1327,Z4910,Z1327,Z1327⟩,⟨Z2138,(R Z6377 u82 82),Z2138,Z2138⟩,⟨Z3044,Z7002,Z3044,Z3044⟩⟩,⟨⟨Z459,Z4136,(R Z7605 u83 83),Z459⟩,⟨Z1519,Z5261,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z6628,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3232,(R Z7120 u89 89),Z3232,Z3232⟩⟩,⟨⟨Z695,Z4338,(R Z7699 u89 89),Z695⟩,⟨(R u96 Z1654 96),Z5577,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),(R Z6783 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3467,(R (R Z7227 u85 85) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1095,Z4558,Z7837,Z1095⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5943,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6855 u68 68),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3703,(R Z7434 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R Z7545 u82 82),(R u65 Z233 65)⟩,⟨Z1375,Z5066,Z1375,Z1375⟩,⟨Z2176,(R Z6428 u83 83),Z2176,Z2176⟩,⟨Z3087,Z7046,Z3087,Z3087⟩⟩,⟨⟨(R Z508 u73 73),Z4178,(R Z7629 u83 83),(R Z508 u73 73)⟩,⟨(R u96 Z1557 96),Z5330,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,Z6708,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7145,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z748,Z4392,(R Z7721 u89 89),Z748⟩,⟨Z1753,Z5652,Z1753,Z1753⟩,⟨(R u112 (R Z2487 u111 111) 112),(R (R Z6800 u68 68) u82 82),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3525,Z7256,Z3525,Z3525⟩⟩,⟨⟨Z1167,Z4630,Z1167,Z1167⟩,⟨Z1999,(R Z5996 u68 68),Z1999,Z1999⟩,⟨(R u118 Z2878 118),(R Z6879 u68 68),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3758,Z7453,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4034,(R (R Z7569 u83 83) u85 85),(R u102 Z293 102)⟩,⟨(R u32 Z1432 32),Z5127,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u11 11),(R Z6490 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3126 u57 57),(R (R Z7083 u82 82) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z587 u11 11),Z4234,(R Z7649 u85 85),(R Z587 u11 11)⟩,⟨(R u96 Z1599 96),Z5394,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,(R Z6731 u68 68),Z2348,Z2348⟩,⟨Z3339,Z7172,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4438,Z7755,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5707,Z1828,Z1828⟩,⟨Z2673,(R (R (R Z6818 u68 68) u85 85) u89 89),Z2673,Z2673⟩,⟨Z3579,(R (R Z7398 u82 82) u83 83),Z3579,Z3579⟩⟩,⟨⟨(R u32 Z1212 32),Z4680,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2028 u111 111),Z6098,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2965,Z6936,Z2965,Z2965⟩,⟨Z3820,Z7478,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4080,(R (R Z7587 u83 83) u89 89),(R Z349 u67 67)⟩,⟨Z1480,Z5185,Z1480,Z1480⟩,⟨(R u48 Z2247 48),Z6548,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3164,(R Z7101 u83 83),Z3164,Z3164⟩⟩,⟨⟨Z648,Z4288,(R Z7674 u85 85),Z648⟩,⟨(R u32 Z1633 32),Z5531,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),(R (R Z6751 u68 68) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,(R Z7209 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z1002,Z4500,Z7794,Z1002⟩,⟨(R Z1868 u68 68),Z5824,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u118 (R u102 Z2780 102) 118),(R (R Z6836 u68 68) u89 89),(R u118 (R u102 Z2780 102) 118),(R u118 (R u102 Z2780 102) 118)⟩,⟨Z3639,(R Z7416 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z1250,Z4726,Z1250,Z1250⟩,⟨(R u112 Z2073 112),Z6205,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,(R Z6968 u83 83),Z2999,Z2999⟩,⟨Z3854,(R (R Z7500 u82 82) u83 83),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7505 u82 82) u85 85),(R u65 Z23 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4763,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6232,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6974 u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z366,Z4102,(R Z7593 u83 83),Z366⟩,⟨Z1486,Z5203,Z1486,Z1486⟩,⟨(R u48 Z2255 48),Z6568,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),(R (R Z7107 u85 85) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z667 u73 73),Z4298,(R Z7684 u85 85),(R Z667 u73 73)⟩,⟨(R u96 Z1643 96),Z5547,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),(R Z6756 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3449,(R (R Z7215 u83 83) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4514,Z7806,(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u38 38),Z5849,(R (R (R Z1894 u5 5) u33 33) u38 38),(R (R (R Z1894 u5 5) u33 33) u38 38)⟩,⟨Z2795,(R Z6842 u68 68),Z2795,Z2795⟩,⟨Z3660,(R Z7422 u83 83),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3879,(R Z7528 u82 82),(R u3 Z149 3)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5001,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2156,(R Z6393 u82 82),Z2156,Z2156⟩,⟨(R Z3051 u115 115),Z7008,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4150,(R Z7612 u83 83),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5266,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2301,Z6652,Z2301,Z2301⟩,⟨Z3248,(R Z7126 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z715,Z4354,(R Z7705 u89 89),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5583,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2469 48),(R Z6789 u68 68),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3495,(R Z7235 u85 85),Z3495,Z3495⟩⟩,⟨⟨Z1112,Z4568,Z7851,Z1112⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z5970 u68 68),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨Z2840,(R Z6861 u68 68),Z2840,Z2840⟩,⟨Z3715,(R Z7440 u89 89),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z3998,(R Z7551 u82 82),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5071,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2181,(R (R Z6452 u85 85) u89 89),Z2181,Z2181⟩,⟨Z3099,(R Z7070 u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u75 Z548 75),Z4190,(R (R Z7634 u85 85) u89 89),(R u75 Z548 75)⟩,⟨Z1572,Z5338,Z1572,Z1572⟩,⟨Z2330,(R (R Z6717 u68 68) u82 82),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7151,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z774 u111 111),Z4402,(R Z7730 u89 89),(R Z774 u111 111)⟩,⟨(R u3 Z1772 3),Z5680,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R Z6806 u68 68) u83 83) u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3543,Z7266,Z3543,Z3543⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4644,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2007,(R Z6014 u68 68),Z2007,Z2007⟩,⟨(R u113 Z2921 113),(R Z6890 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3763,Z7459,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z309,Z4046,(R (R Z7575 u83 83) u85 85),Z309⟩,⟨(R u96 Z1450 96),Z5141,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2219 75),(R Z6512 u89 89),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3135,(R Z7089 u82 82),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z595 75),Z4250,(R Z7657 u85 85),(R u75 Z595 75)⟩,⟨(R u96 Z1604 96),Z5441,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R Z6738 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,Z7192,Z3394,Z3394⟩⟩,⟨⟨(R u3 Z944 3),Z4458,Z7774,(R u3 Z944 3)⟩,⟨Z1844,Z5743,Z1844,Z1844⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6823 u68 68) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3614,(R Z7403 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1221 32),Z4694,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6127 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,(R (R Z6948 u82 82) u89 89),Z2978,Z2978⟩,⟨Z3828,Z7488,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3866,(R (R Z7510 u82 82) u85 85),(R u65 Z66 65)⟩,⟨Z1312,Z4848,Z1312,Z1312⟩,⟨Z2110,Z6336,Z2110,Z2110⟩,⟨Z3028,(R Z6983 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z382,Z4118,(R Z7597 u83 83),Z382⟩,⟨Z1508,Z5230,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z6592,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,(R Z7111 u85 85),Z3191,Z3191⟩⟩,⟨⟨Z676,Z4308,(R Z7691 u89 89),Z676⟩,⟨(R u96 Z1647 96),Z5563,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R Z6761 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z7219 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4534,Z7815,(R (R Z1041 u68 68) u82 82)⟩,⟨(R Z1923 u117 117),Z5865,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2803,(R Z6847 u68 68),Z2803,Z2803⟩,⟨Z3668,(R Z7426 u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,Z3883,(R Z7536 u82 82),Z159⟩,⟨(R (R Z1358 u82 82) u89 89),Z5057,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2166,(R (R Z6403 u83 83) u85 85),Z2166,Z2166⟩,⟨Z3075,Z7015,Z3075,Z3075⟩⟩,⟨⟨Z497,Z4162,(R Z7617 u83 83),Z497⟩,⟨(R u32 Z1534 32),Z5293,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2308,Z6668,Z2308,Z2308⟩,⟨(R Z3258 u111 111),Z7133,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z723,Z4366,(R Z7710 u89 89),Z723⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u112 Z2479 112),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3510,(R Z7240 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4578,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u102 Z1972 102),(R (R Z5979 u68 68) u83 83),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2866 u54 54),(R Z6867 u68 68),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3721,Z7444,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z284,Z4012,(R Z7561 u82 82),Z284⟩,⟨(R u32 Z1419 32),Z5091,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2185,(R Z6468 u85 85),Z2185,Z2185⟩,⟨Z3105,Z7074,Z3105,Z3105⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4206,(R (R Z7640 u85 85) u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5368,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,(R Z6721 u68 68),Z2340,Z2340⟩,⟨Z3324,Z7160,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4410,Z7740,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1812 u115 115),Z5694,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2647,(R (R Z6810 u68 68) u83 83),Z2647,Z2647⟩,⟨Z3559,Z7277,Z3559,Z3559⟩⟩,⟨⟨(R Z1199 u83 83),Z4658,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2015,(R Z6024 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2933 113),(R Z6903 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3769,Z7467,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z320,Z4062,(R (R Z7579 u83 83) u89 89),Z320⟩,⟨(R u96 Z1457 96),Z5146,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,(R Z6528 u89 89),Z2229,Z2229⟩,⟨Z3150,(R Z7094 u82 82),Z3150,Z3150⟩⟩,⟨⟨Z621,Z4262,(R Z7663 u85 85),Z621⟩,⟨(R u96 Z1608 96),Z5522,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R Z6742 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,(R (R Z7202 u82 82) u83 83),Z3412,Z3412⟩⟩,⟨⟨Z990,Z4474,Z7781,Z990⟩,⟨Z1850,Z5749,Z1850,Z1850⟩,⟨(R u49 Z2694 49),(R (R Z6828 u68 68) u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3618,(R Z7409 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u96 Z1236 96),Z4706,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z6155,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z2988,(R (R Z6960 u83 83) u89 89),Z2988,Z2988⟩,⟨Z3832,(R (R Z7492 u82 82) u83 83),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3871,(R (R Z7514 u82 82) u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1316,Z4900,Z1316,Z1316⟩,⟨(R Z2134 u73 73),(R (R Z6352 u82 82) u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3035,(R Z6989 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z403,Z4130,(R Z7602 u83 83),Z403⟩,⟨(R Z1516 u85 85),Z5253,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),Z6616,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,(R Z7116 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z680,Z4322,(R Z7696 u89 89),Z680⟩,⟨(R u96 Z1651 96),Z5571,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R Z6780 u68 68) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3463,(R Z7224 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4542,Z7822,(R (R Z1065 u5 5) u17 17)⟩,⟨(R u102 Z1955 102),Z5871,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2822,(R Z6852 u68 68),Z2822,Z2822⟩,⟨Z3697,(R Z7431 u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3974,(R Z7542 u82 82),(R u65 Z225 65)⟩,⟨Z1364,Z5062,Z1364,Z1364⟩,⟨Z2170,(R Z6416 u83 83),Z2170,Z2170⟩,⟨Z3081,(R Z7040 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z504,Z4170,(R Z7622 u83 83),Z504⟩,⟨(R u96 Z1548 96),Z5305,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z6700,Z2314,Z2314⟩,⟨(R Z3262 u111 111),Z7142,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z740,Z4382,(R Z7715 u89 89),Z740⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u38 38) u50 50),Z5640,(R (R (R (R Z1737 u2 2) u33 33) u38 38) u50 50),(R (R (R (R Z1737 u2 2) u33 33) u38 38) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z6797 u68 68) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3521,(R Z7245 u89 89),Z3521,Z3521⟩⟩,⟨⟨Z1160,Z4622,Z1160,Z1160⟩,⟨Z1993,(R (R Z5984 u68 68) u85 85),Z1993,Z1993⟩,⟨Z2872,(R Z6872 u68 68),Z2872,Z2872⟩,⟨Z3735,Z7450,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4026,(R Z7565 u82 82),(R u102 Z289 102)⟩,⟨(R u32 Z1426 32),Z5110,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R Z6484 u85 85),Z2189,Z2189⟩,⟨Z3115,Z7080,Z3115,Z3115⟩⟩,⟨⟨Z579,Z4222,(R Z7644 u85 85),Z579⟩,⟨(R u32 Z1580 32),Z5378,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2344 u111 111),(R Z6725 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3333,Z7168,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4422,Z7747,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6815 u68 68) u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3564,Z7289,Z3564,Z3564⟩⟩,⟨⟨(R u32 Z1206 32),Z4670,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u111 111),Z6035,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2958,(R Z6933 u83 83),Z2958,Z2958⟩,⟨Z3793,Z7473,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z346,Z4070,(R (R Z7584 u83 83) u89 89),Z346⟩,⟨Z1476,Z5173,Z1476,Z1476⟩,⟨(R Z2236 u111 111),Z6540,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3156 u117 117),(R Z7098 u83 83),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4282,(R Z7669 u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),Z5528,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),(R Z6747 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,(R Z7206 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z996,Z4490,Z7791,Z996⟩,⟨Z1865,Z5785,Z1865,Z1865⟩,⟨(R u118 (R u102 Z2774 102) 118),(R (R Z6832 u68 68) u89 89),(R u118 (R u102 Z2774 102) 118),(R u118 (R u102 Z2774 102) 118)⟩,⟨Z3633,(R Z7413 u83 83),Z3633,Z3633⟩⟩,⟨⟨(R u96 Z1244 96),Z4718,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u102 Z2067 102) 112),Z6193,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R Z2996 u114 114),(R Z6964 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3849,(R (R Z7497 u82 82) u83 83),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3875,(R (R Z7521 u82 82) u89 89),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1330,Z4916,Z1330,Z1330⟩,⟨Z2141,(R Z6380 u82 82),Z2141,Z2141⟩,⟨(R Z3046 u115 115),Z7003,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z471,Z4138,(R Z7606 u83 83),Z471⟩,⟨(R u32 Z1520 32),Z5262,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6632,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3233,(R Z7121 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z697,Z4342,(R Z7701 u89 89),Z697⟩,⟨(R u96 Z1655 96),Z5578,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),(R Z6784 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3488,(R Z7228 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1096,Z4560,Z7838,Z1096⟩,⟨(R u102 Z1959 102),Z5951,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6856 u68 68),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3704,(R Z7435 u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3988,(R Z7546 u82 82),(R u65 Z238 65)⟩,⟨(R Z1383 u11 11),Z5067,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2177,(R Z6436 u83 83),Z2177,Z2177⟩,⟨Z3088,Z7049,Z3088,Z3088⟩⟩,⟨⟨(R Z509 u73 73),Z4182,(R Z7630 u83 83),(R Z509 u73 73)⟩,⟨(R u96 Z1558 96),Z5333,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,Z6710,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7146,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z749 u11 11),Z4394,(R Z7722 u89 89),(R Z749 u11 11)⟩,⟨(R u102 Z1756 102),Z5658,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6802 u68 68) u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3527,Z7257,Z3527,Z3527⟩⟩,⟨⟨Z1172,Z4634,Z1172,Z1172⟩,⟨Z2001,(R Z6000 u68 68),Z2001,Z2001⟩,⟨(R u118 Z2879 118),(R Z6880 u68 68),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3759,Z7454,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z294,Z4036,(R (R Z7570 u83 83) u85 85),Z294⟩,⟨(R u96 Z1440 96),Z5133,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2213 u11 11),(R Z6492 u85 85),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3130 u57 57),(R (R Z7084 u82 82) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z588 u11 11),Z4236,(R Z7651 u85 85),(R Z588 u11 11)⟩,⟨(R u96 Z1600 96),Z5414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R (R Z6734 u68 68) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,(R Z7188 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4442,Z7765,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨Z2674,(R (R Z6819 u68 68) u85 85),Z2674,Z2674⟩,⟨Z3589,(R (R Z7399 u82 82) u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u32 Z1215 32),Z4682,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2029 u111 111),Z6111,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6939,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3821,Z7484,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4082,(R Z7588 u83 83),(R Z351 u67 67)⟩,⟨Z1482,Z5186,Z1482,Z1482⟩,⟨(R u48 Z2248 48),Z6556,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3165,(R Z7103 u83 83),Z3165,Z3165⟩⟩,⟨⟨Z654,Z4290,(R Z7676 u85 85),Z654⟩,⟨(R u32 Z1636 32),Z5537,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R (R Z6752 u68 68) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,(R Z7211 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z1005,Z4502,Z7796,Z1005⟩,⟨(R Z1869 u68 68),Z5832,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6837 u68 68) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3641,(R Z7417 u83 83),Z3641,Z3641⟩⟩,⟨⟨Z1255,Z4730,Z1255,Z1255⟩,⟨(R u112 Z2074 112),Z6208,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R Z6969 u83 83),Z3005,Z3005⟩,⟨Z3855,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R (R Z7506 u82 82) u85 85),(R u65 Z29 65)⟩,⟨Z1307,Z4768,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6298 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6978 u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4106,(R Z7594 u83 83),Z377⟩,⟨Z1489,Z5211,Z1489,Z1489⟩,⟨(R u48 Z2259 48),Z6572,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),(R Z7108 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z669 u73 73),Z4300,(R Z7685 u85 85),(R Z669 u73 73)⟩,⟨(R u96 Z1644 96),Z5548,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z6757 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3451,(R (R Z7216 u83 83) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z4522,Z7807,(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u38 38),Z5852,(R (R (R Z1896 u5 5) u33 33) u38 38),(R (R (R Z1896 u5 5) u33 33) u38 38)⟩,⟨Z2796,(R Z6844 u68 68),Z2796,Z2796⟩,⟨Z3661,(R (R Z7423 u85 85) u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3880,(R Z7531 u82 82),(R u3 Z150 3)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5007,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2159,(R Z6396 u82 82),Z2159,Z2159⟩,⟨Z3052,Z7010,Z3052,Z3052⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4152,(R Z7614 u83 83),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5267,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2302,Z6660,Z2302,Z2302⟩,⟨Z3250,(R Z7127 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z719,Z4358,(R Z7706 u89 89),Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5585,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),(R Z6790 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,(R Z7237 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R Z1119 u54 54),Z4570,Z7852,(R Z1119 u54 54)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z5973 u68 68) u82 82),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R Z2862 u54 54),(R Z6862 u68 68),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3716,(R Z7441 u89 89),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4002,(R Z7553 u82 82),(R u102 Z277 102)⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨Z2182,(R Z6456 u85 85),Z2182,Z2182⟩,⟨Z3101,(R Z7071 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z557 75),Z4194,(R (R Z7635 u85 85) u89 89),(R u75 Z557 75)⟩,⟨(R u32 Z1573 32),Z5339,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,(R (R Z6718 u68 68) u83 83),Z2331,Z2331⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7155,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z4404,(R Z7731 u89 89),Z777⟩,⟨(R u3 Z1774 3),Z5681,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2628,(R (R (R Z6807 u68 68) u83 83) u89 89),Z2628,Z2628⟩,⟨Z3553,Z7269,Z3553,Z3553⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4646,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2009,(R Z6016 u68 68),Z2009,Z2009⟩,⟨(R u113 Z2924 113),Z6893,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3764,Z7460,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z310,Z4050,(R (R Z7576 u83 83) u85 85),Z310⟩,⟨(R u96 Z1451 96),Z5143,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R Z6520 u89 89),Z2223,Z2223⟩,⟨Z3141,(R Z7091 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z601 75),Z4254,(R Z7658 u85 85),(R u75 Z601 75)⟩,⟨(R u96 Z1605 96),Z5459,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z6739 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,Z7198,Z3395,Z3395⟩⟩,⟨⟨(R u3 Z953 3),Z4462,Z7775,(R u3 Z953 3)⟩,⟨Z1845,Z5744,Z1845,Z1845⟩,⟨(R Z2679 u115 115),(R (R Z6825 u68 68) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3615,(R Z7404 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u96 Z1229 96),Z4696,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z6130,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2982,(R Z6955 u82 82),Z2982,Z2982⟩,⟨Z3829,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z7511 u82 82) u85 85),(R u65 Z68 65)⟩,⟨Z1313,Z4854,Z1313,Z1313⟩,⟨Z2130,Z6344,Z2130,Z2130⟩,⟨Z3029,(R Z6984 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z389,Z4122,(R Z7598 u83 83),Z389⟩,⟨(R (R Z1513 u85 85) u89 89),Z5236,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6600,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3193 118),(R Z7112 u85 85),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z677,Z4310,(R Z7693 u89 89),Z677⟩,⟨(R u96 Z1648 96),Z5564,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),(R Z6762 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,(R Z7220 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z1044,Z4536,Z7817,Z1044⟩,⟨(R u102 Z1951 102),Z5867,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2807,(R Z6848 u68 68),Z2807,Z2807⟩,⟨Z3670,(R Z7427 u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,Z3884,(R Z7537 u82 82),Z160⟩,⟨(R Z1359 u82 82),Z5058,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2167,(R (R Z6404 u83 83) u85 85),Z2167,Z2167⟩,⟨Z3077,Z7021,Z3077,Z3077⟩⟩,⟨⟨Z498,Z4164,(R Z7619 u83 83),Z498⟩,⟨(R u32 Z1535 32),Z5298,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,Z6672,Z2311,Z2311⟩,⟨Z3259,Z7134,Z3259,Z3259⟩⟩,⟨⟨Z724,Z4370,(R Z7711 u89 89),Z724⟩,⟨(R (R (R Z1733 u33 33) u38 38) u50 50),Z5605,(R (R (R Z1733 u33 33) u38 38) u50 50),(R (R (R Z1733 u33 33) u38 38) u50 50)⟩,⟨(R u112 Z2480 112),(R (R (R Z6794 u68 68) u82 82) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3514,(R Z7241 u89 89),Z3514,Z3514⟩⟩,⟨⟨Z1148,Z4582,Z1148,Z1148⟩,⟨Z1977,(R (R Z5980 u68 68) u83 83),Z1977,Z1977⟩,⟨(R u118 Z2867 118),(R Z6868 u68 68),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3722,Z7445,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z285,Z4018,(R Z7562 u82 82),Z285⟩,⟨(R u32 Z1420 32),Z5097,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2186,(R Z6472 u85 85),Z2186,Z2186⟩,⟨Z3108,Z7075,Z3108,Z3108⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4210,(R (R Z7641 u85 85) u89 89),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1577 32),Z5369,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,(R Z6722 u68 68),Z2341,Z2341⟩,⟨Z3326,Z7161,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4414,Z7741,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5697,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2648,(R (R Z6811 u68 68) u83 83),Z2648,Z2648⟩,⟨Z3560,Z7279,Z3560,Z3560⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4660,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2016,(R Z6026 u68 68),Z2016,Z2016⟩,⟨(R u113 Z2936 113),(R Z6904 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3771,Z7470,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z334,Z4064,(R (R Z7580 u83 83) u89 89),Z334⟩,⟨(R u96 Z1458 96),Z5147,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2230 75),(R Z6530 u89 89),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3152 u117 117),(R (R Z7095 u83 83) u85 85),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z622,Z4266,(R Z7664 u85 85),Z622⟩,⟨Z1624,Z5524,Z1624,Z1624⟩,⟨(R u112 Z2378 112),(R Z6744 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3418,(R (R Z7203 u82 82) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z991,Z4482,Z7783,Z991⟩,⟨Z1852,Z5764,Z1852,Z1852⟩,⟨(R u49 Z2698 49),(R (R Z6829 u68 68) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3619,(R Z7410 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u96 Z1238 96),Z4710,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z6156,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,(R Z6961 u83 83),Z2991,Z2991⟩,⟨Z3842,(R (R Z7493 u82 82) u83 83),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3872,(R (R Z7515 u82 82) u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1317,Z4903,Z1317,Z1317⟩,⟨(R Z2135 u73 73),(R (R Z6356 u82 82) u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3037,(R Z6991 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z404 u68 68),Z4132,(R Z7603 u83 83),(R Z404 u68 68)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5258,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6620,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,(R Z7117 u85 85),Z3222,Z3222⟩⟩,⟨⟨Z692,Z4326,(R Z7697 u89 89),Z692⟩,⟨(R u96 Z1652 96),Z5574,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2459 48),(R (R Z6781 u68 68) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3464,(R Z7225 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4546,Z7829,(R (R Z1067 u5 5) u17 17)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5872,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2823,(R Z6853 u68 68),Z2823,Z2823⟩,⟨Z3699,(R Z7432 u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3978,(R Z7543 u82 82),(R u65 Z227 65)⟩,⟨Z1371,Z5063,Z1371,Z1371⟩,⟨Z2171,(R Z6420 u83 83),Z2171,Z2171⟩,⟨Z3082,(R Z7042 u89 89),Z3082,Z3082⟩⟩,⟨⟨(R Z506 u73 73),Z4172,(R Z7627 u83 83),(R Z506 u73 73)⟩,⟨(R u96 Z1549 96),Z5306,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z6703,Z2315,Z2315⟩,⟨Z3264,Z7143,Z3264,Z3264⟩⟩,⟨⟨(R Z746 u11 11),Z4384,(R Z7717 u89 89),(R Z746 u11 11)⟩,⟨(R u102 Z1749 102),Z5649,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u112 Z2484 112),(R (R Z6798 u68 68) u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3522,(R Z7247 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z1161,Z4624,Z1161,Z1161⟩,⟨Z1996,(R Z5992 u68 68),Z1996,Z1996⟩,⟨Z2873,(R Z6873 u68 68),Z2873,Z2873⟩,⟨Z3739,Z7451,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4028,(R (R (R Z7567 u83 83) u85 85) u89 89),(R u102 Z291 102)⟩,⟨(R u32 Z1430 32),Z5116,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,(R Z6488 u85 85),Z2203,Z2203⟩,⟨Z3121,Z7081,Z3121,Z3121⟩⟩,⟨⟨Z580,Z4226,(R Z7645 u85 85),Z580⟩,⟨(R u32 Z1581 32),Z5381,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2345 u111 111),(R Z6728 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3335,Z7169,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4426,Z7752,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,Z5704,Z1821,Z1821⟩,⟨Z2671,(R (R Z6816 u68 68) u83 83),Z2671,Z2671⟩,⟨Z3566,Z7290,Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1209 32),Z4674,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u111 111),Z6036,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2959,(R Z6934 u85 85),Z2959,Z2959⟩,⟨Z3794,Z7476,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4074,(R (R Z7585 u83 83) u89 89),(R Z347 u67 67)⟩,⟨Z1477,Z5183,Z1477,Z1477⟩,⟨Z2242,Z6541,Z2242,Z2242⟩,⟨(R Z3157 u117 117),(R Z7099 u83 83),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4284,(R Z7670 u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1630 32),Z5529,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6749 u68 68),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3434,(R Z7207 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z999,Z4494,Z7792,Z999⟩,⟨(R Z1866 u68 68),Z5787,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u118 Z2775 118),(R (R Z6833 u68 68) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3635,(R Z7414 u83 83),Z3635,Z3635⟩⟩,⟨⟨(R u96 Z1245 96),Z4720,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6202,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R Z2997 u114 114),(R Z6965 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3850,(R (R Z7498 u82 82) u83 83),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3876,(R Z7523 u82 82),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1333,Z4926,Z1333,Z1333⟩,⟨Z2144,(R Z6388 u82 82),Z2144,Z2144⟩,⟨(R Z3047 u115 115),Z7005,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z472,Z4142,(R Z7608 u83 83),Z472⟩,⟨(R u32 Z1521 32),Z5263,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6640,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,(R Z7122 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z702,Z4346,(R Z7702 u89 89),Z702⟩,⟨(R u96 Z1656 96),Z5579,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),(R Z6785 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3489,(R Z7230 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z1100,Z4562,Z7839,Z1100⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5955 u68 68),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6857 u68 68),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3706,(R Z7436 u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z247,Z3990,(R Z7548 u82 82),Z247⟩,⟨(R Z1385 u11 11),Z5068,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2178,(R Z6444 u83 83),Z2178,Z2178⟩,⟨Z3092,Z7050,Z3092,Z3092⟩⟩,⟨⟨(R Z510 u73 73),Z4184,(R Z7631 u83 83),(R Z510 u73 73)⟩,⟨(R u96 Z1559 96),Z5335,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,Z6712,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7148,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z761 75),Z4396,(R Z7727 u89 89),(R u75 Z761 75)⟩,⟨(R Z1762 u114 114),Z5661,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2518 113),(R (R Z6803 u68 68) u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,Z7261,Z3528,Z3528⟩⟩,⟨⟨Z1173,Z4636,Z1173,Z1173⟩,⟨Z2002,(R Z6004 u68 68),Z2002,Z2002⟩,⟨(R u118 Z2882 118),(R Z6883 u68 68),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨Z3760,Z7455,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z300,Z4038,(R (R Z7571 u83 83) u85 85),Z300⟩,⟨(R u96 Z1444 96),Z5137,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2214 u11 11),(R Z6496 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3131 u57 57),(R Z7086 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z590 u11 11),Z4238,(R Z7652 u85 85),(R Z590 u11 11)⟩,⟨(R u96 Z1601 96),Z5416,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),(R (R Z6735 u68 68) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3380,(R Z7189 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4446,Z7768,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5714,Z1834,Z1834⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6820 u68 68) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3591,(R (R Z7400 u82 82) u89 89),Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1216 32),Z4686,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R Z6115 u82 82),Z2030,Z2030⟩,⟨(R (R Z2968 u50 50) u57 57),Z6945,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3823,Z7485,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4090,(R Z7589 u83 83),(R Z352 u67 67)⟩,⟨Z1483,Z5189,Z1483,Z1483⟩,⟨(R u48 Z2249 48),Z6557,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u54 54),(R Z7104 u83 83),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z660,Z4292,(R Z7677 u85 85),Z660⟩,⟨(R u32 Z1638 32),Z5538,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),(R (R Z6753 u68 68) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3445,(R Z7212 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z1014,Z4506,Z7799,Z1014⟩,⟨(R Z1870 u68 68),Z5833,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2787,(R (R Z6838 u68 68) u89 89),Z2787,Z2787⟩,⟨Z3654,(R Z7419 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z4732,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2076 112),Z6221,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R Z6970 u83 83),Z3006,Z3006⟩,⟨Z3858,(R (R Z7502 u82 82) u85 85),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42479 ok42479)
