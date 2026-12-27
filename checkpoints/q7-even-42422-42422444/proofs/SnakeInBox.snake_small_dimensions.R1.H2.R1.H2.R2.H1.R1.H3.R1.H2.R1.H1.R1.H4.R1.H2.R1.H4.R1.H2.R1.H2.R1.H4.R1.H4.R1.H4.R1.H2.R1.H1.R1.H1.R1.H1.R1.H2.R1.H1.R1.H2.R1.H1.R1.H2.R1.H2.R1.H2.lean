import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s28763 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1116971880478695440) (lf 286731) (lf 286731)) (node (lf 1425580) (lf 8855274917277769089064) (lf 1425580) (lf 1425580)) (node (lf 50033618231379) (lf 945846092506480676) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943320) (lf 11140382740) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 43431850270731) (lf 918833285130903604) (lf 43431850270731) (lf 43431850270731)) (node (lf 34638307680295) (lf 9372080995515052818484) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 1157562559563251828) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 9002758795676143108132) (lf 3195139) (lf 3195139))) (node (node (lf 14564139161) (lf 9372062961325334003728) (lf 14564139161) (lf 14564139161)) (node (lf 4228309023) (lf 9298276019115222040654) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 78074720927756) (lf 1827025) (lf 1827025)) (node (lf 3457325) (lf 134154512400466) (lf 3457325) (lf 3457325))) (node (node (lf 1319071) (lf 9150566931048665137180) (lf 1319071) (lf 1319071)) (node (lf 126458200129735) (lf 1125988426924900364) (lf 126458200129735) (lf 126458200129735)) (node (lf 1648386739964330030) (lf 945833992576466958) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3211631))) (node (node (node (lf 1188989886728896521) (lf 819740898585133084) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702695) (lf 9298239969427482083368) (lf 11879702695) (lf 11879702695)) (node (lf 51132995624981) (lf 1157552658723962918) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 1098993765584617492) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 1117002666804314179) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9298239977124063477814) (lf 8120639513) (lf 8120639513)) (node (lf 16846119123) (lf 747672307484491784) (lf 16846119123) (lf 16846119123)) (node (lf 3178761) (lf 9002956954059747770404) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426501148682) (lf 7379517368183718068248) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 499761) (lf 9372081016405773746266) (lf 499761) (lf 499761)) (node (lf 1990885) (lf 7305604284502109274124) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 99517145063557) (lf 6862999530218191224862) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638143177) (lf 10805690382) (lf 15638143177) (lf 15638143177)) (node (lf 68727597867093) (lf 738668407570071566) (lf 68727597867093) (lf 68727597867093)) (lf 3277175))) (node (node (node (lf 900812294652559497) (lf 1080950779503992862) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 8043618181331607306286) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151174) (lf 945864784204152902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144052860663513306) (lf 7748371185964799000602) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1269907) (lf 1144052852273938499) (lf 1269907) (lf 1269907)) (node (lf 12685107355) (lf 8855419042361449857082) (lf 12685107355) (lf 12685107355)) (node (lf 16980353243) (lf 7748371176069194350600) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 8560235097389424853030) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025421) (lf 9371657643955939688476) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105521) (lf 141296371384328) (lf 2105521) (lf 2105521)) (node (lf 1908841) (lf 7305658327697637818380) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 127005875364007) (lf 7600959365160463040542) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810637) (lf 115459526115348) (lf 1810637) (lf 1810637)) (node (lf 9298276040563618382004) (lf 108861181181966) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3391869))) (node (node (node (lf 86321394720901) (lf 810743593928343587) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 9298276001523035996206) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 1157560358258262098) (lf 16577650887) (lf 16577650887)) (node (lf 140204578889951) (lf 9002902905366661087258) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 14429905049) (lf 7379481334988652527632) (lf 14429905049) (lf 14429905049)) (node (lf 8389107741) (lf 9150666034429723279432) (lf 8389107741) (lf 8389107741)) (node (lf 17114587355) (lf 108860778528776) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 16375513138) (lf 3178789) (lf 3178789))) (node (node (lf 10551960966121102983182) (lf 7896026204447548293148) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 125358017413252) (lf 1157515273583230988) (lf 125358017413252) (lf 125358017413252)) (node (lf 9150666052579048063144) (lf 115458116829196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539291)) (node (node (lf 101716168335497) (lf 6715398561528040243240) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965261) (lf 88521021210650) (lf 7583965261) (lf 7583965261)) (node (lf 136905775440055) (lf 945840589646282772) (lf 136905775440055) (lf 136905775440055)) (lf 774698303698001936)))) (node (node (node (node (lf 1196164) (lf 702645109250031640) (lf 1196164) (lf 1196164)) (node (lf 11068316686594672459788) (lf 8855337967672552390696) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410953392339) (lf 1098968479837356068) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 127550328553492) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 43433863667727) (lf 1135006070465912884) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577405111) (lf 9150485880549023481910) (lf 16577405111) (lf 16577405111)) (node (lf 16711884953) (lf 6051162634893771505672) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 945846087204618276) (lf 3260675) (lf 3260675))) (node (node (lf 17044376608779) (lf 6862891440528599253016) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325111) (lf 9372026969911710318676) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 693631310173995020) (lf 1810641) (lf 1810641)) (node (lf 3277107) (lf 137454523727976) (lf 3277107) (lf 3277107))) (node (node (lf 303139) (lf 9372062967922403770396) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 725164211931660302) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663492304) (lf 1107963581577723918) (lf 140753663492304) (lf 140753663492304)) (lf 3309935))) (node (node (node (lf 110510650499205) (lf 963856087936163868) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419407) (lf 9371765739143089799212) (lf 11745419407) (lf 11745419407)) (node (lf 14564368595) (lf 1157560355305472038) (lf 14564368595) (lf 14564368595)) (node (lf 68727732002907) (lf 1099005860212703252) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 26939175854089) (lf 1117005965339246659) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 9372080996614564446262) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 1044909887320129544) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 9003056033251550101540) (lf 3244301) (lf 3244301))) (node (node (lf 120407194820755) (lf 9372026936926361485336) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 9372081032898448162936) (lf 1564857) (lf 1564857)) (node (lf 1908965) (lf 9002704739286475030540) (lf 1908965) (lf 1908965)) (lf 3162439)) (node (node (lf 1026919682631073957) (lf 8043600158137004769310) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14698537165) (lf 1107974028549603342) (lf 14698537165) (lf 14698537165)) (node (lf 1675405039931916340) (lf 9002749776382260445198) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3408249))) (node (node (node (lf 1155085) (lf 819747495654899752) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 8855337970971087274030) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 17248600134) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052310303523002) (lf 7305658335394219212826) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 46731190542357) (lf 6641530507245635469328) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856923) (lf 9150666026733141884986) (lf 16845856923) (lf 16845856923)) (node (lf 16980353229) (lf 9224110701968642834440) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 135251071254566) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 8043537106642709839900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 1157552656710696968) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 945832893065084940) (lf 66527500509225) (lf 66527500509225)) (lf 3227987)) (node (node (lf 126456052433063) (lf 8855364983772758523934) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 270356) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 115458251046926) (lf 2023543) (lf 2023543)) (lf 3539325))) (node (node (node (lf 112710479126669) (lf 927837185984806947) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 9371765743541136310324) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 1157559260223012968) (lf 8120901719) (lf 8120901719)) (node (lf 1153061709118423230) (lf 115459056353306) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14429905055) (lf 7379517363785671557136) (lf 14429905055) (lf 14429905055)) (node (lf 16980091067) (lf 9372081006510169096264) (lf 16980091067) (lf 16980091067)) (node (lf 14967038111) (lf 9076743914961557405704) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 1126034055449444402) (lf 3326245) (lf 3326245))) (node (node (lf 12819095707) (lf 7822257242551085383708) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 141296639819788) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052578913616040) (lf 127552744914956) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440993)) (node (node (lf 128104984289445) (lf 8855220874082240544808) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965201) (lf 945844442769276954) (lf 7583965201) (lf 7583965201)) (node (lf 140204310323415) (lf 1107970178647539732) (lf 140204310323415) (lf 140204310323415)) (lf 810727102260609040)))) (node (node (node (node (lf 11074117765) (lf 1143997876692082712) (lf 11074117765) (lf 11074117765)) (node (lf 11879686309) (lf 8855364989270316662824) (lf 11879686309) (lf 11879686309)) (node (lf 133605361344659) (lf 1157562554194542628) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775456473) (lf 945864778902454292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 96217938927759) (lf 1116992771199623222) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 9150512902146787754038) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185298) (lf 639585915219591176) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3326211) (lf 7748524313849688014884) (lf 3326211) (lf 3326211))) (node (node (lf 50029725442059) (lf 6862900447727854010392) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292335) (lf 9150666042126304673878) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 945832893064839180) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 137455463252086) (lf 3424565) (lf 3424565))) (node (node (lf 10773132750418941878306) (lf 7379454321087469649950) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14564270279) (lf 88520215904270) (lf 14564270279) (lf 14564270279)) (node (lf 16577896691) (lf 693632411296284686) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 1134992876326379548) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719405) (lf 9372026947921477763116) (lf 3288719405) (lf 3288719405)) (node (lf 16443482325) (lf 141301337702450) (lf 16443482325) (lf 16443482325)) (node (lf 69827243630651) (lf 16509747220) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 82209907429036952849072136) (lf 1144030862041055299) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 7896134307331279798330) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 1125974681820758024) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 135250937036836) (lf 3211535) (lf 3211535))) (node (node (lf 981871590655615122) (lf 6715326497336932417564) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548473) (lf 1157502079175065608) (lf 1548473) (lf 1548473)) (node (lf 1876133) (lf 738667308058443788) (lf 1876133) (lf 1876133)) (lf 3293511)) (node (node (lf 1368103) (lf 7527109338470707314718) (lf 1368103) (lf 1368103)) (node (lf 1786062) (lf 90170758299668) (lf 1786062) (lf 1786062)) (node (lf 139104933028053) (lf 91268994875406) (lf 139104933028053) (lf 139104933028053)) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 1116985074618228776) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 9150512897748741242926) (lf 11879653521) (lf 11879653521)) (node (lf 16577667287) (lf 1126008769299300422) (lf 16577667287) (lf 16577667287)) (node (lf 14020102025499227422780) (lf 945840589646479386) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1243039678521868309) (lf 8043483056850111528976) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124077) (lf 9371864833728054919240) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 945830694041829384) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 13288128562) (lf 3244315) (lf 3244315))) (node (node (lf 990895282853224602) (lf 7822203199355556839452) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15369674953) (lf 1107974028146950152) (lf 15369674953) (lf 15369674953)) (node (lf 132506789404841) (lf 1107962482066341900) (lf 132506789404841) (lf 132506789404841)) (lf 3391829)) (node (node (lf 57727112241161) (lf 8043744273325080887326) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 134151224066068) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826975031351) (lf 127552879132686) (lf 69826975031351) (lf 69826975031351)) (lf 3506559))) (node (node (node (lf 112711552835717) (lf 1080959575597105187) (lf 112711552835717) (lf 112711552835717)) (node (lf 103366442524836) (lf 8855392017465150701620) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901705) (lf 16375881844) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 135250265948186) (lf 1056893) (lf 1056893))) (node (node (lf 117659959279768) (lf 7527172381168909221904) (lf 117659959279768) (lf 117659959279768)) (node (lf 12684992669) (lf 9372062994310682837068) (lf 12684992669) (lf 12684992669)) (node (lf 778333) (lf 137448081276936) (lf 778333) (lf 778333)) (node (lf 3260711) (lf 9003056051943247773766) (lf 3260711) (lf 3260711))) (node (node (lf 14966579343) (lf 9297996768450533867548) (lf 14966579343) (lf 14966579343)) (node (lf 1468220762757849154) (lf 1044923633632083980) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7584178223) (lf 135249326424076) (lf 7584178223) (lf 7584178223)) (lf 3162467)) (node (node (lf 6789194545579406164104) (lf 9371756729744811786280) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448465) (lf 17248239642) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363734) (lf 891802890870751252) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 927820693310300176)))) (node (node (node (node (lf 22541666230281) (lf 783712101566103580) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992653) (lf 8855401018067335692328) (lf 12684992653) (lf 12684992653)) (node (lf 1089990970819895442) (lf 1157533967026012198) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302812360888) (lf 1107994367903711252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 113260302041231) (lf 954865381221621818) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825639449) (lf 9150566945342316298294) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 8559928836122088685576) (lf 14832853147) (lf 14832853147)) (node (lf 3482023) (lf 9076689887159191650340) (lf 3482023) (lf 3482023))) (node (node (lf 50031738707979) (lf 7379481339386699038744) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325167) (lf 9372081014206750490710) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 1125976880844013580) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3350935)) (node (node (lf 1315079681447624741) (lf 7379481342685233922078) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119310502125705) (lf 945844441963970574) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880275) (lf 84671925010446) (lf 16577880275) (lf 16577880275)) (lf 3342709))) (node (node (node (lf 756688309946753156) (lf 900806791724818462) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288702993) (lf 7600869301964008489006) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254355) (lf 2105394) (lf 65426915254355) (lf 65426915254355)) (node (lf 13946306040904549089338) (lf 1126035154961088532) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7674566190327676371080) (lf 1144046255204073507) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33539064487963) (lf 9371900854828492554298) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755165) (lf 9002704737087451774984) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 1044926379994791974) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 8043492070646436053020) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 141296371138568) (lf 1515697) (lf 1515697)) (node (lf 16577781959) (lf 90169349013516) (lf 16577781959) (lf 16577781959)) (lf 3457353)) (node (node (lf 1324087980348203042) (lf 8855274911780210950174) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1495245659191222284) (lf 10804936724) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104664461493) (lf 9529868302) (lf 139104664461493) (lf 139104664461493)) (lf 3244411))) (node (node (node (lf 9887652997286160605194) (lf 837764093187670060) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11289668611578937106466) (lf 9150548926545760272430) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14430134471) (lf 17248698450) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609204125884) (lf 1107970178647736346) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282175635) (lf 7895918111459421437968) (lf 12282175635) (lf 12282175635)) (node (lf 4094074909) (lf 9371873840927309676616) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1107960283043086344) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 14093533234) (lf 3440925) (lf 3440925))) (node (node (lf 34636696870927) (lf 8043591149838238384156) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369609349) (lf 88520081440780) (lf 15369609349) (lf 15369609349)) (node (lf 136905372803241) (lf 108861046964236) (lf 136905372803241) (lf 136905372803241)) (lf 3424599)) (node (node (lf 97318121824421) (lf 9371927861033094037534) (lf 97318121824421) (lf 97318121824421)) (node (lf 122609439662223) (lf 137449758998548) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684415537855774774) (lf 137448483930126) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 702640711203520528))) (node (node (node (lf 918828891648401540) (lf 1135002771930857507) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134153036538020) (lf 9150666023434607001652) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384969) (lf 16778535034) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 7305658340891777351716) (lf 2105597) (lf 2105597))) (node (node (lf 10330573028833030774792) (lf 9150512881256066826256) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341807) (lf 9298122896727891165262) (lf 4228341807) (lf 4228341807)) (node (lf 729121) (lf 6124958620587021942796) (lf 729121) (lf 729121)) (node (lf 3457321) (lf 127557442535506) (lf 3457321) (lf 3457321))) (node (node (lf 270367) (lf 9371864809538799108124) (lf 270367) (lf 270367)) (node (lf 127008023109831) (lf 1098966829160628236) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523702351) (lf 693632409685622798) (lf 8523702351) (lf 8523702351)) (lf 3309923)) (node (node (lf 8560118009301034123400) (lf 9371765736944066543656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948553) (lf 1157562553523453978) (lf 16174948553) (lf 16174948553)) (node (lf 9372063017957162926262) (lf 1107975676205760532) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 963849490866397200))))) (node (node (node (node (node (lf 548875) (lf 1134986279256350736) (lf 548875) (lf 548875)) (node (lf 1523884) (lf 9150422822457658785832) (lf 1523884) (lf 1523884)) (node (lf 1522263958689046594) (lf 1044925282161328164) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 113643749955258445950943288) (lf 1098969576328445972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 25840603766799) (lf 927840484519862324) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 8043618185729653817398) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 1126035157578367094) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 9076545771971115532324) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007049) (lf 9372080975723843518480) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341879) (lf 9372062995410194464846) (lf 8523341879) (lf 8523341879)) (node (lf 2105567) (lf 9002650696090946486284) (lf 2105567) (lf 2105567)) (node (lf 3506477) (lf 135254024044626) (lf 3506477) (lf 3506477))) (node (node (lf 1319069) (lf 9298140883638609985564) (lf 1319069) (lf 1319069)) (node (lf 126458200178887) (lf 1157562552583929868) (lf 126458200178887) (lf 126458200178887)) (node (lf 1974385) (lf 1044913185855012878) (lf 1974385) (lf 1974385)) (lf 3244399))) (node (node (node (lf 1188989886728962057) (lf 837755297094647836) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702671) (lf 9372026945722454507560) (lf 11879702671) (lf 11879702671)) (node (lf 64327135158293) (lf 11141390374) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979499) (lf 1108000964973576212) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 9346855575561) (lf 954876376337989699) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 9372026953419035902006) (lf 12416639157) (lf 12416639157)) (node (lf 14698569883) (lf 74770146295816) (lf 14698569883) (lf 14698569883)) (node (lf 3293449) (lf 9076743930354720194596) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 9371765728147973521432) (lf 102814874558611) (lf 102814874558611)) (node (lf 466993) (lf 9298276037806919712880) (lf 466993) (lf 466993)) (node (lf 1990887) (lf 7748326142271943819276) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 125906229469349) (lf 7822230222052832739358) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270217) (lf 17248141326) (lf 14564270217) (lf 14564270217)) (node (lf 68727597867061) (lf 7305649321597894688782) (lf 68727597867061) (lf 68727597867061)) (lf 3309943))) (node (node (node (lf 1006739467) (lf 1080950779504255006) (lf 1006739467) (lf 1006739467)) (node (lf 11879702701) (lf 9297996778346138517550) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822162) (lf 1157540566243360838) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144052860663513274) (lf 8560027925209495666714) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1728659) (lf 5756068777307456864272) (lf 1728659) (lf 1728659)) (node (lf 16845873339) (lf 9150566947541339553850) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 90169080578056) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 115459861659686) (lf 3293461) (lf 3293461))) (node (node (lf 51129237069837) (lf 6641584557038233780252) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105505) (lf 1157533965012746248) (lf 2105505) (lf 2105505)) (node (lf 66528037642313) (lf 7748380185467472363532) (lf 66528037642313) (lf 66528037642313)) (lf 3490125)) (node (node (lf 100067236446375) (lf 8043681222930297585694) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679501) (lf 141301337702420) (lf 1679501) (lf 1679501)) (node (lf 9150688575524852891828) (lf 9002902898769591320590) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3416479))) (node (node (node (lf 95117487743109) (lf 819750793317302307) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 9372062977818008420398) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1126015366369067090) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889919) (lf 9076689881661633511450) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12282224787) (lf 7600842263873569800208) (lf 12282224787) (lf 12282224787)) (node (lf 12685107381) (lf 9298239987019668127816) (lf 12685107381) (lf 12685107381)) (node (lf 14967070879) (lf 9002902895471056437256) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 16509747250) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613844549658) (lf 8855256896282189807644) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125358554284164) (lf 747686058225090572) (lf 125358554284164) (lf 125358554284164)) (node (lf 8855486620552901755048) (lf 9002956940865608237068) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163)) (node (node (lf 128105521160359) (lf 7379481348182792060968) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448785) (lf 141297579343898) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 1044919782924828692) (lf 136905775308983) (lf 136905775308983)) (lf 783705503086960656)))) (node (node (node (node (lf 9463472261) (lf 783709902542848024) (lf 9463472261) (lf 9463472261)) (node (lf 1351112876781576228) (lf 9371846801737359360040) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 118211795902611) (lf 1157559255659610148) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554793) (lf 409620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9961593097067841052682) (lf 1144013269854871604) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819292327) (lf 9371846809433940754486) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 1044925280483164196) (lf 3285391) (lf 3285391))) (node (node (lf 32437673631771) (lf 7600761203478323494936) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 9372081013107238862932) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 738667307118788620) (lf 2105565) (lf 2105565)) (node (lf 3309875) (lf 9224480049914646020200) (lf 3309875) (lf 3309875))) (node (node (lf 319523) (lf 9372080982320913285148) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 738678859104550926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140753663492272) (lf 1125977980355641358) (lf 140753663492272) (lf 140753663492272)) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 981870486713819164) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226767) (lf 8043618180232095678508) (lf 12819226767) (lf 12819226767)) (node (lf 14832804051) (lf 1157562554328760358) (lf 14832804051) (lf 14832804051)) (node (lf 68727732002875) (lf 1108013059601661972) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 26939175837705) (lf 1135020364117164099) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 8043681238323460374586) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 9126969352) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 9076843009546522525732) (lf 3260685) (lf 3260685))) (node (node (lf 120409073901723) (lf 9372080980121890029592) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 10805583892) (lf 1564849) (lf 1564849)) (node (lf 15638241445) (lf 9076491715581447454732) (lf 15638241445) (lf 15638241445)) (lf 3211591)) (node (node (lf 1026915284316102788) (lf 9150404802561591132190) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14631420108) (lf 1157560353694859278) (lf 14631420108) (lf 14631420108)) (node (lf 1675407238955171892) (lf 9076536752677232869390) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3424633))) (node (node (node (lf 15944059559947) (lf 900812289283219496) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686313) (lf 9150485876150976970798) (lf 11879686313) (lf 11879686313)) (node (lf 14564384979) (lf 1098987171535028294) (lf 14564384979) (lf 14564384979)) (node (lf 2072701) (lf 7748380193164053757978) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 6862891436130552741904) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 9372026955618059157562) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738461) (lf 7748380183268449107976) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 137450094542886) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736230924) (lf 8043555121041219354652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295867593) (lf 17248092168) (lf 14295867593) (lf 14295867593)) (node (lf 1621357445551554600) (lf 1044912086343630860) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3277139)) (node (node (lf 1384489) (lf 9150512888952648220702) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 1318932) (lf 5302181903) (lf 5302181903)) (node (lf 69827109511255) (lf 9002956941965119864846) (lf 69827109511255) (lf 69827109511255)) (lf 3359103))) (node (node (node (lf 112711552868493) (lf 963865983540641827) (lf 112711552868493) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 8043618184630142189620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401625) (lf 1108013062487457896) (lf 5973401625) (lf 5973401625)) (node (lf 1153061708849987774) (lf 127553684439066) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 100066162573458) (lf 9371765723749927010320) (lf 100066162573458) (lf 100066162573458)) (node (lf 12685058221) (lf 9150666036628746534988) (lf 12685058221) (lf 12685058221)) (node (lf 17114587343) (lf 127552476479496) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 115462009143366) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 8043618171436002656284) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512367419458) (lf 891801246301208588) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1007723) (lf 9076842996352382992396) (lf 1007723) (lf 1007723)) (lf 3490145)) (node (node (lf 101716168319113) (lf 9150368779262130241576) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448525) (lf 1044923634571608090) (lf 14027448525) (lf 14027448525)) (node (lf 140204310323383) (lf 1125984577425457172) (lf 140204310323383) (lf 140204310323383)) (lf 819734300642795536)))) (node (node (node (node (lf 1155205) (lf 711654507528044572) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 9150512894450206359592) (lf 11879686285) (lf 11879686285)) (node (lf 1089990970954121427) (lf 91270270042150) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641238745) (lf 1044943972181000212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 113811198713999) (lf 1135007169977540662) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655861) (lf 9371873831031705026614) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844770185242) (lf 6051171642093026263048) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 8043492068447412797464) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 9372026971011221946454) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 9395404812) (lf 1777825) (lf 1777825)) (lf 3359031)) (node (node (lf 1315075283132653602) (lf 8043537107742221467678) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 15638012103) (lf 141296774037518) (lf 15638012103) (lf 15638012103)) (node (lf 16846332147) (lf 7305604285601620901902) (lf 16846332147) (lf 16846332147)) (lf 3178869))) (node (node (node (lf 110511187435657) (lf 1144000075715338268) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 9298276000423524368428) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 127554154201138) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 16778215444) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 82209907429036952849055752) (lf 1144034160575987747) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 8043708259921224646714) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 693629112761401352) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 137449960325156) (lf 3244303) (lf 3244303))) (node (node (lf 981886983952629915) (lf 6862900449926877265948) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 725157614459142152) (lf 1548465) (lf 1548465)) (node (lf 16577798375) (lf 7305649320498383061004) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 10846928735012546469922) (lf 7822257243650597011486) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1679437) (lf 141298250317844) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 891790796242960398) (lf 139104933028021) (lf 139104933028021)) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 1144006672785104936) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9298086850338686091310) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631495) (lf 1157562556476244038) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025498824769596) (lf 1044919782925025306) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1243039680132481045) (lf 9371648630159615164432) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124061) (lf 8855365006862502707272) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 1044909887320375304) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 1098987168514752562) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939724) (lf 6715425576528734748700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295834757) (lf 1157560353292206088) (lf 14295834757) (lf 14295834757)) (node (lf 136904835915977) (lf 1125976880844259340) (lf 136904835915977) (lf 136904835915977)) (lf 3539285)) (node (node (lf 57727112224777) (lf 8855419026968287068190) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 141303619682324) (lf 14966972615) (lf 14966972615)) (node (lf 1684415537923154006) (lf 9076842997451894620174) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 1080959575597277230) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675520925860) (lf 9298113875234985246772) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 17248977012) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 137449289236506) (lf 1056889) (lf 1056889))) (node (node (lf 117659959279762) (lf 7600959357463881646096) (lf 117659959279762) (lf 117659959279762)) (node (lf 16980091053) (lf 9372081008709192351820) (lf 16980091053) (lf 16980091053)) (node (lf 778329) (lf 9224479997138087886856) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 134153707094086) (lf 3309863) (lf 3309863))) (node (node (lf 122608365592719) (lf 9371783744745506291740) (lf 122608365592719) (lf 122608365592719)) (node (lf 118211393167559) (lf 1157552656979132428) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523751503) (lf 137448349712396) (lf 8523751503) (lf 8523751503)) (lf 3195235)) (node (node (lf 8560118009301034123428) (lf 7379517376979811090472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432137) (lf 1098966830100152346) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363702) (lf 945846087204503572) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 927820693310562320)))) (node (node (node (node (lf 40133852274697) (lf 810733698323603484) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 9150548923247225389096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1089990970954113170) (lf 945847192018108454) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9445854497302812229816) (lf 1126008766681628692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 113261375783055) (lf 1116994970222878778) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639541) (lf 9298140897932261146678) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 78074452492296) (lf 14967070931) (lf 14967070931)) (node (lf 3514795) (lf 9224263839749136498724) (lf 3514795) (lf 3514795))) (node (node (lf 10404224882845128286218) (lf 7600842268271616311320) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325151) (lf 9298239996915272777818) (lf 17114325151) (lf 17114325151)) (node (lf 876611) (lf 6051225687487578062860) (lf 876611) (lf 876611)) (lf 3375425)) (node (node (lf 99517413531813) (lf 7600842271570151194654) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 1157540562485264398) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846315731) (lf 9002704740385986658318) (lf 16846315731) (lf 16846315731)) (lf 3162487))) (node (node (node (lf 900803498022609028) (lf 927828389891694622) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703085) (lf 7600878309163263246382) (lf 7583703085) (lf 7583703085)) (node (lf 52232641470535) (lf 141303619682354) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067032763) (lf 6125057707475405668378) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674638256168252850316) (lf 1144046255204073539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576115739) (lf 8043744288718243676218) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389369885) (lf 6125057697579801018376) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 11140481062) (lf 3522833) (lf 3522833))) (node (node (lf 15944730714125) (lf 8855148809891132719132) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 725164211529007112) (lf 1515681) (lf 1515681)) (node (lf 16577781927) (lf 9002749775282748817420) (lf 16577781927) (lf 16577781927)) (lf 3490121)) (node (node (lf 100617059377319) (lf 9150422816960100646942) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495245659191222284) (lf 17247387668) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104664330421) (lf 1098956382189010958) (lf 139104664330421) (lf 139104664330421)) (lf 3277179))) (node (node (node (lf 9887797112474236461066) (lf 918828887084392492) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1378131176279400482) (lf 9371909855430677545006) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16577650899) (lf 1098993768604794962) (lf 16577650899) (lf 16577650899)) (node (lf 8523833463) (lf 7748524308352129875994) (lf 8523833463) (lf 8523833463))) (node (node (lf 14429659283) (lf 8043492064049366286352) (lf 14429659283) (lf 14429659283)) (node (lf 8389107765) (lf 8855401035659521736776) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1125974681821003784) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 15570108466) (lf 3359007) (lf 3359007))) (node (node (lf 52228882915343) (lf 9150395794262824747036) (lf 52228882915343) (lf 52228882915343)) (node (lf 15369674885) (lf 141296639574028) (lf 15369674885) (lf 15369674885)) (node (lf 132506789159081) (lf 9002902897670079692812) (lf 132506789159081) (lf 132506789159081)) (lf 3359067)) (node (node (lf 101716168335525) (lf 9372026940224896368670) (lf 101716168335525) (lf 101716168335525)) (node (lf 999913480378695822) (lf 738678859909857306) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204444672215) (lf 9076897040647423164430) (lf 140204444672215) (lf 140204444672215)) (lf 711647908310794256))) (node (node (node (lf 918828892453707908) (lf 1144009971319816227) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675520925860) (lf 9298239976024551850036) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 17249026170) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 7748380198661611896868) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107194376) (lf 9371873810140984098832) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 9371909873022863589454) (lf 4228341791) (lf 4228341791)) (node (lf 106390194915959185433296928) (lf 639588116256112652) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375405) (lf 9003056058540317540434) (lf 3375405) (lf 3375405))) (node (node (lf 270365) (lf 8043735265026314502172) (lf 270365) (lf 270365)) (node (lf 1035945575865450695) (lf 1157559254048997388) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8523702319) (lf 738668406630416398) (lf 8523702319) (lf 8523702319)) (lf 3342691)) (node (node (lf 8560118009301034107016) (lf 7379535391378320605224) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027399313) (lf 90170758414372) (lf 14027399313) (lf 14027399313)) (node (lf 9372058511608756486326) (lf 891803990382395412) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1080943082922598416))))) (node (node (node (node (node (lf 141841429446666) (lf 1134986279256612880) (lf 141841429446666) (lf 141841429446666)) (node (lf 1523886) (lf 7600959370658021179432) (lf 1523886) (lf 1523886)) (node (lf 1522266157712302146) (lf 1157552658589745188) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955258445950812216) (lf 108856349179924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 43432789811215) (lf 1080962874132160564) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544570728486) (lf 9297996782744185028662) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885001) (lf 1157562559697469558) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 9224119724561060380708) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320454280) (lf 5829873772398985314328) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228243487) (lf 9372081009808703979598) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 9076437672385918910476) (lf 1826977) (lf 1826977)) (node (lf 3162419) (lf 137453047332946) (lf 3162419) (lf 3162419))) (node (node (lf 1319065) (lf 9371927859933582409756) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 88520215658510) (lf 1646665) (lf 1646665)) (node (lf 13577380161131920359472) (lf 9529622542) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3260783))) (node (node (node (lf 84122371432581) (lf 918820090991370268) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524477583) (lf 9372062974519473537064) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400632852) (lf 17248337958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979483) (lf 1126015363751493652) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 26939175854093) (lf 963883575726948419) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 9298276005921082507318) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855771) (lf 891787497707831304) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326217) (lf 9224317882944665042980) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 8043618169236979400728) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788214909369626001440) (lf 9372063014101892137072) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16242229476) (lf 8559982881516640485388) (lf 16242229476) (lf 16242229476)) (lf 3522881)) (node (node (lf 125905424130181) (lf 8043591150937750011934) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012041) (lf 1098966829294845966) (lf 15638012041) (lf 15638012041)) (node (lf 66528305913909) (lf 7748371179367729233934) (lf 66528305913909) (lf 66528305913909)) (lf 3342711))) (node (node (node (lf 1812045835) (lf 1144001175226966046) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 9371783754641110941742) (lf 11879702697) (lf 11879702697)) (node (lf 12618104422856315822150) (lf 1157552660871446598) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144052860663316666) (lf 90170288537626) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14161240211) (lf 6420151563962208682000) (lf 14161240211) (lf 14161240211)) (node (lf 12819325083) (lf 9298140900131284402234) (lf 12819325083) (lf 12819325083)) (node (lf 14832804045) (lf 9002749773083725561864) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 127554489745446) (lf 3326229) (lf 3326229))) (node (node (lf 33537050976269) (lf 6862945485923151052828) (lf 33537050976269) (lf 33537050976269)) (node (lf 9445588753034933305504) (lf 945844441561317384) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642281) (lf 91268860657676) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 126455515512999) (lf 9371864810638310735902) (lf 126455515512999) (lf 126455515512999)) (node (lf 14832738445) (lf 127554154201108) (lf 14832738445) (lf 14832738445)) (node (lf 9298262528114529304756) (lf 9224263827654508593166) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3473789))) (node (node (node (lf 112709673787525) (lf 900815587818102830) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 9372080992216517935150) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 1157562557281550418) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118619870) (lf 9224263834251578359834) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14429708435) (lf 8855220860888101011472) (lf 14429708435) (lf 14429708435)) (node (lf 12685107373) (lf 9372026963314640552008) (lf 12685107373) (lf 12685107373)) (node (lf 14967038159) (lf 8560235080896750436360) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 16778215474) (lf 3260709) (lf 3260709))) (node (node (lf 10551960982613844549646) (lf 9150404801462079504412) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125358554316932) (lf 1157516373094875148) (lf 125358554316932) (lf 125358554316932)) (node (lf 9150634525732254580904) (lf 9076743917160580661260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375457)) (node (node (lf 128104447402121) (lf 7600842277067709333544) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965257) (lf 891801247240732698) (lf 7583965257) (lf 7583965257)) (node (lf 140204310421719) (lf 10334978068) (lf 140204310421719) (lf 140204310421719)) (lf 783705504496336912)))) (node (node (node (node (lf 11074084997) (lf 837753098071392280) (lf 11074084997) (lf 11074084997)) (node (lf 1351112876781576204) (lf 9371864816135868874792) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 120410819158163) (lf 1157560355171254308) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554777) (lf 135247849472020) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9961593105863934074890) (lf 927841584031490102) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16577388711) (lf 9371864823832450269238) (lf 16577388711) (lf 16577388711)) (node (lf 52232909905947) (lf 7748263089678137262088) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 11006263332) (lf 3293443) (lf 3293443))) (node (node (lf 50029859676187) (lf 7895909108658213191704) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 9298140915524447191126) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 76969169551372) (lf 1810593) (lf 1810593)) (node (lf 3326259) (lf 135256305746036) (lf 3326259) (lf 3326259))) (node (node (lf 417827) (lf 6641584558137745408030) (lf 417827) (lf 417827)) (node (lf 12101532535098593320968) (lf 747686058359308302) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 140753663295664) (lf 6051225688587089690638) (lf 140753663295664) (lf 140753663295664)) (lf 3408241))) (node (node (node (lf 110511187370117) (lf 981870486714081308) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015105872015) (lf 9371864818334892130348) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443416787) (lf 108862456250418) (lf 16443416787) (lf 16443416787)) (node (lf 68727731871803) (lf 1126027458379579412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 44531361882121) (lf 1144027563506122819) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 8855337977568157040698) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 1098953083653881864) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 9224416962136467374116) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 6346391615862070296604) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564833) (lf 2105377) (lf 1564833) (lf 1564833)) (node (lf 2007269) (lf 9224065668171392303116) (lf 2007269) (lf 2007269)) (lf 3227975)) (node (node (lf 1026919682362613892) (lf 9371765731446508404766) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1687756) (lf 1157562552718147598) (lf 1687756) (lf 1687756)) (node (lf 136905641320661) (lf 9224110705267177717774) (lf 136905641320661) (lf 136905641320661)) (lf 3449251))) (node (node (node (lf 42332338626571) (lf 918826688061136936) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686289) (lf 7896134300734210031662) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 1157559257941311558) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227619388) (lf 91269800181786) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 46732801187861) (lf 7379400270195359711248) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 9372062984415078187066) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 91268592222216) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 945864778902454322) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413228684) (lf 9371720694350722990108) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369609417) (lf 1098966828892192776) (lf 15369609417) (lf 15369609417)) (node (lf 1621361843598065704) (lf 9395650572) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293523)) (node (node (lf 22542605918217) (lf 9371873817837565493278) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 1056788) (lf 14027448519) (lf 14027448519)) (node (lf 69827109511223) (lf 9076743918260092289038) (lf 69827109511223) (lf 69827109511223)) (lf 3383707))) (node (node (node (lf 95118293049477) (lf 963865983540813870) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 7822320306140008218676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901717) (lf 1157560359734657128) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 9076843004048964386842) (lf 2105473) (lf 2105473))) (node (node (lf 117658348617874) (lf 8043618164838932889616) (lf 117658348617874) (lf 117658348617874)) (node (lf 12685058205) (lf 9372026965513663807564) (lf 12685058205) (lf 12685058205)) (node (lf 14966972575) (lf 134149546344456) (lf 14966972575) (lf 14966972575)) (node (lf 3211559) (lf 9224317901636362715206) (lf 3211559) (lf 3211559))) (node (node (lf 122608365592731) (lf 8855274910680699322396) (lf 122608365592731) (lf 122608365592731)) (node (lf 1468216364308684866) (lf 945844441829752844) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523751531) (lf 9224416948942327840780) (lf 8523751531) (lf 8523751531)) (lf 3514795)) (node (node (lf 128105521160357) (lf 9371729708147047514152) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448521) (lf 1157552657918656538) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 747687700647411732) (lf 140204310192311) (lf 140204310192311)) (lf 900799095143424016)))) (node (node (node (node (lf 1351813) (lf 756690503801831452) (lf 1351813) (lf 1351813)) (node (lf 12684992677) (lf 9298086847040151207976) (lf 12684992677) (lf 12684992677)) (node (lf 981902380739747986) (lf 141298384650278) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905641107641) (lf 13288128532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 113811198828687) (lf 1144014369366392867) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655833) (lf 9371900852629469298742) (lf 3825655833) (lf 3825655833)) (node (lf 14832853203) (lf 7305550239107557474312) (lf 14832853203) (lf 14832853203)) (node (lf 3416479) (lf 108862657576996) (lf 3416479) (lf 3416479))) (node (node (lf 50029859659787) (lf 6420223625954293252120) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325175) (lf 9298276023513268551766) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 1098955282677137420) (lf 2105553) (lf 2105553)) (lf 3522871)) (node (node (lf 1315079681179164706) (lf 6862963501421172195358) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 13490512009) (lf 891801246435426318) (lf 13490512009) (lf 13490512009)) (node (lf 16443662547) (lf 7748326143371455447054) (lf 16443662547) (lf 16443662547)) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 783713199668355102) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 9372062976718496792620) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 141302814277682) (lf 1761367) (lf 1761367)) (node (lf 67627146502203) (lf 1108019656671526932) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 79724190736521) (lf 1117024657037197379) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 9150512904345811009594) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 8559982879317617229832) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 9076897052742051069988) (lf 3440913) (lf 3440913))) (node (node (lf 981886983818403986) (lf 7822131141761518780444) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548449) (lf 1157503178686709768) (lf 1548449) (lf 1548449)) (node (lf 15638257863) (lf 7748371178268217606156) (lf 15638257863) (lf 15638257863)) (lf 3375433)) (node (node (lf 1324083581899038754) (lf 7896044219945569435678) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 182525104881741) (lf 91270269943828) (lf 182525104881741) (lf 182525104881741)) (node (lf 136905641074869) (lf 945833992576712718) (lf 136905641074869) (lf 136905641074869)) (lf 3187075))) (node (node (node (lf 42334217707533) (lf 783720897659125804) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 9371873826633658515502) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068499) (lf 1044950573076250706) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153060609606975708) (lf 10335174682) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1243039680132513813) (lf 6862900443329807499280) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107771) (lf 9150512912042392404040) (lf 8389107771) (lf 8389107771)) (node (lf 8523604055) (lf 9127215112) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 1126008766681628722) (lf 3293467) (lf 3293467))) (node (node (lf 990895282853224588) (lf 7379508363183486566428) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15369674957) (lf 1125988426656464904) (lf 15369674957) (lf 15369674957)) (node (lf 128108474212521) (lf 7748524300655548481548) (lf 128108474212521) (lf 128108474212521)) (lf 3359063)) (node (node (lf 57727649128457) (lf 9150566932148176764958) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165199) (lf 135250735710228) (lf 13893165199) (lf 13893165199)) (node (lf 1684415537923153974) (lf 134149948997646) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 684626310546522128))) (node (node (node (lf 774704907479523460) (lf 1116988373152940067) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134153036562613) (lf 9371900851529957670964) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 16510099574) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 9076897047244492931098) (lf 1056881) (lf 1056881))) (node (node (lf 1253401) (lf 9371864802941729341456) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 8855401038958056620110) (lf 1564735) (lf 1564735)) (node (lf 761945) (lf 639588114242846732) (lf 761945) (lf 761945)) (node (lf 3326247) (lf 135253218738246) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140627843104910) (lf 7527172387765978988572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486189767) (lf 10805673996) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523751471) (lf 9076897039547911536652) (lf 8523751471) (lf 8523751471)) (lf 3228003)) (node (node (lf 8560081976655523119240) (lf 8855256902879259574312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948557) (lf 1157559254988521498) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968232630) (lf 1044925280483049492) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 954842291477438480)))) (node (node (node (node (lf 40134926016521) (lf 810733699330375708) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 9371909852132142661672) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1157540564095877158) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 1044950569250865172) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 927837191354318991) (lf 1135009369000796218) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 9371927874227233570870) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 693629111150739464) (lf 16846151899) (lf 16846151899)) (node (lf 3547567) (lf 8560235096289913225252) (lf 3547567) (lf 3547567))) (node (node (lf 10404368998033204142090) (lf 6715425574329711493144) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516153) (lf 9372026973210245202010) (lf 516153) (lf 516153)) (node (lf 194620672196642) (lf 6125012663782550487052) (lf 194620672196642) (lf 194620672196642)) (lf 3408193)) (node (node (lf 95119098552453) (lf 8043564129339985739806) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077641) (lf 1044923633766301710) (lf 15638077641) (lf 15638077641)) (node (lf 1126035163149394130) (lf 9076491716680959082510) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3211639))) (node (node (node (lf 900812294115631236) (lf 963857187447529502) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3288670225) (lf 7896026214343152943150) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907539) (lf 141303753916466) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204578660539) (lf 738675004639838234) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252850312) (lf 1144050653250650179) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 9298122885732774887482) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853205) (lf 738665109035188232) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 7748524314949199642662) (lf 3178773) (lf 3178773))) (node (node (lf 33537051025429) (lf 9150296715071022415900) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105529) (lf 747686057956655112) (lf 2105529) (lf 2105529)) (node (lf 15503777959) (lf 9076536751577721241612) (lf 15503777959) (lf 15503777959)) (lf 3539273)) (node (node (lf 127005338443943) (lf 9297996769550045495326) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712333) (lf 108862456250388) (lf 1712333) (lf 1712333)) (node (lf 9298276040563618513108) (lf 7748524301755060109326) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3309947))) (node (node (node (lf 9887797121270329483274) (lf 954857684640227372) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1378133375302656034) (lf 9150666020136072118318) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 135804653068487) (lf 1157559258746617938) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800671) (lf 8560181047596826542106) (lf 8523800671) (lf 8523800671))) (node (node (lf 12282224793) (lf 6420223621556246741008) (lf 12282224793) (lf 12282224793)) (node (lf 4094009373) (lf 9150548940839411433544) (lf 4094009373) (lf 4094009373)) (node (lf 14967070935) (lf 7748524298456525225992) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 1099005860212703282) (lf 3408159) (lf 3408159))) (node (node (lf 52231030431771) (lf 9371756723147742019612) (lf 52231030431771) (lf 52231030431771)) (node (lf 125358554317000) (lf 725164211797442572) (lf 125358554317000) (lf 125358554317000)) (node (lf 136904835670185) (lf 9224263826554996965388) (lf 136904835670185) (lf 136904835670185)) (lf 3391835)) (node (node (lf 92919941079177) (lf 9372062969021915398174) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465169) (lf 747686059164614682) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 84665750994964) (lf 140204444672183) (lf 140204444672183)) (lf 756683904920084496))) (node (node (node (lf 7527046286980976582788) (lf 1144009971319988270) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1499191) (lf 9372026952319524274228) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 1108019659557224564) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 8560036937906308562980) (lf 2105585) (lf 2105585))) (node (node (lf 12416393353) (lf 9372026932528314974224) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 9150666037728258162766) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 7305550241306580729868) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 9076843034835289964626) (lf 3391789) (lf 3391789))) (node (node (lf 270361) (lf 9150548916650155622428) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 1107974028415385612) (lf 117661570236615) (lf 117661570236615)) (node (lf 8523472943) (lf 78068681179150) (lf 8523472943) (lf 8523472943)) (lf 3309929)) (node (node (lf 12550791341) (lf 7600896320263237877800) (lf 12550791341) (lf 12550791341)) (node (lf 16174948497) (lf 141298250432548) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 945847186716147732) (lf 2039929) (lf 2039929)) (lf 1080943082922860560))))) (node (node (node (node (node (lf 1204357) (lf 1143993478645571600) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 7896107275837910876200) (lf 1417261) (lf 1417261)) (node (lf 1522266157846519874) (lf 17248321572) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 113643749955258445145505848) (lf 115454224252948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 43433863553039) (lf 1116991671687872547) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 8855337975369133785142) (lf 12416639143) (lf 12416639143)) (node (lf 14564270233) (lf 5239505895649074839560) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 891802890870865956) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 6641530511643681980440) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 9298239993616737894484) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 9224011624975863758860) (lf 1810649) (lf 1810649)) (node (lf 3195187) (lf 134155988795496) (lf 3195187) (lf 3195187))) (node (node (lf 1319057) (lf 9372026939125384740892) (lf 1319057) (lf 1319057)) (node (lf 44535120453641) (lf 141296773791758) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789224625) (lf 1098956382188765198) (lf 132506789224625) (lf 132506789224625)) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 954848888547205148) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819226791) (lf 9372080988917983051816) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262711230484) (lf 1157559255793827878) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827377979451) (lf 15570108436) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 44531361898509) (lf 1080977167783411779) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 9372062982216054931510) (lf 12416639129) (lf 12416639129)) (node (lf 16846119067) (lf 945830694041583624) (lf 16846119067) (lf 16846119067)) (node (lf 3178765) (lf 127554355527716) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 9371864807339775852568) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564861) (lf 9372081028500401651824) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 84671790792716) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 810742502202318980) (lf 6863008537417445982238) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8560262142083443769480) (lf 1157559254183215118) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727329169461) (lf 90169483231246) (lf 68727329169461) (lf 68727329169461)) (lf 3375481))) (node (node (node (lf 1812062219) (lf 783718698635870248) (lf 1812062219) (lf 1812062219)) (node (lf 11879702673) (lf 7600959373956556062766) (lf 11879702673) (lf 11879702673)) (node (lf 12618104422856248672326) (lf 13288874054) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135045111048782010) (lf 9076536759274302636058) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 29139004497941) (lf 5829873768000938803216) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845889723) (lf 9371927876426256826426) (lf 16845889723) (lf 16845889723)) (node (lf 16980353237) (lf 9076536749378697986056) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 134151559610406) (lf 3408153) (lf 3408153))) (node (node (lf 51129237020685) (lf 7379454319987958022172) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 1044923633363648520) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 891789696731332620) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 126456052383911) (lf 7896134291938117009438) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027432077) (lf 141302814277652) (lf 14027432077) (lf 14027432077)) (node (lf 9298276040562678857908) (lf 8560235084195285319694) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3506557))) (node (node (node (lf 95118293082253) (lf 918829986596020270) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 7822239241346715402292) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 17248878696) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099733975230) (lf 8560235090792355086362) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429905043) (lf 7822230214356251344912) (lf 14429905043) (lf 14429905043)) (node (lf 12685107357) (lf 9372062992111659581512) (lf 12685107357) (lf 12685107357)) (node (lf 17114587351) (lf 115457848393736) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 1108019656671526962) (lf 3309861) (lf 3309861))) (node (node (lf 10671579279) (lf 9371765730346996776988) (lf 10671579279) (lf 10671579279)) (node (lf 1630279) (lf 88520081686540) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 9224317869750525509644) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408225)) (node (node (lf 97318121808009) (lf 7895990182247599030312) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416017) (lf 1157533966220705818) (lf 5436416017) (lf 5436416017)) (node (lf 135805995245751) (lf 1098962979258581012) (lf 135805995245751) (lf 135805995245751)) (lf 810727101253836816)))) (node (node (node (node (lf 1122437) (lf 1134990677303123992) (lf 1122437) (lf 1122437)) (node (lf 11068316686594672459788) (lf 7896134297435675148328) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 133605361377491) (lf 1125990077601628196) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554745) (lf 137447141163028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9961593105864873598986) (lf 1080963973643788342) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1107989974287311014) (lf 7896134305132256542774) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072694811) (lf 76974940848136) (lf 67626072694811) (lf 67626072694811)) (node (lf 3318163) (lf 1107975676205875236) (lf 3318163) (lf 3318163))) (node (node (lf 32437539397643) (lf 8043483061248158040088) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325179) (lf 9371927891819419615318) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 891789696731086860) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 137455329034356) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 6862945487022662680606) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1157516373229092878) (lf 14027399367) (lf 14027399367)) (node (lf 1153054011328954544) (lf 6125012664882062114830) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3441009))) (node (node (node (lf 110512261111941) (lf 1116978477548462108) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780697969049742) (lf 9150666019036560490540) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443449557) (lf 141300532297778) (lf 16443449557) (lf 16443449557)) (node (lf 69827243630683) (lf 16375513108) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 82209907429036952849072140) (lf 1135023662652096579) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 9150485882748046737466) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 1107960283042840584) (lf 8389369947) (lf 8389369947)) (node (lf 3326221) (lf 134151425392676) (lf 3326221) (lf 3326221))) (node (node (lf 837756402579759250) (lf 6641539521041959993372) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105535) (lf 725156514947497992) (lf 2105535) (lf 2105535)) (node (lf 16443547813) (lf 6125057699778824273932) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 1026919682631049348) (lf 7379535385880762466334) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1786060) (lf 88521021014036) (lf 1786060) (lf 1786060)) (node (lf 139104664576213) (lf 7748380186566983991310) (lf 139104664576213) (lf 139104664576213)) (lf 3473785))) (node (node (node (lf 42333143932939) (lf 1080956277062393896) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686381) (lf 8855364992568851546158) (lf 16174686381) (lf 16174686381)) (node (lf 14564384967) (lf 1157560357452955718) (lf 14564384967) (lf 14564384967)) (node (lf 114852675792889672658288700) (lf 891797393312727066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1243022086335823893) (lf 7822122127965194256400) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124085) (lf 9372080998813587701818) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 891787497708077064) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 1044943972181000242) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084556) (lf 6862972507520915324956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758963845) (lf 1157559253780561928) (lf 13758963845) (lf 13758963845)) (node (lf 132506789404873) (lf 1098955282677383180) (lf 132506789404873) (lf 132506789404873)) (lf 3342675)) (node (node (lf 57727112241189) (lf 8043735266125826129950) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448463) (lf 2105364) (lf 14027448463) (lf 14027448463)) (node (lf 66528440148023) (lf 9224317870850037137422) (lf 66528440148023) (lf 66528440148023)) (lf 3441023))) (node (node (node (lf 112710479093893) (lf 981880382318559267) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 9371864822732938641460) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385241) (lf 1157562558757945448) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 134150754304026) (lf 1056895) (lf 1056895))) (node (node (lf 117659959230610) (lf 9371783738148436525072) (lf 117659959230610) (lf 117659959230610)) (node (lf 16980091061) (lf 9298276018015710412876) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 135249057988616) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 127556637229126) (lf 3227943) (lf 3227943))) (node (node (lf 12819095695) (lf 9150422815860589019164) (lf 12819095695) (lf 12819095695)) (node (lf 1468220762355195970) (lf 1157540562351046668) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 7584178255) (lf 134149814779916) (lf 7584178255) (lf 7584178255)) (lf 3539297)) (node (node (lf 128104447385737) (lf 7822230227550390878248) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948559) (lf 10805788698) (lf 16174948559) (lf 16174948559)) (node (lf 135805189939383) (lf 90163309215764) (lf 135805189939383) (lf 135805189939383)) (lf 900799095143686160)))) (node (node (node (node (lf 1122313) (lf 774704902311346204) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 9371873823335123632168) (lf 11611185293) (lf 11611185293)) (node (lf 1089988771796639890) (lf 891803996489564198) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445854497302812360920) (lf 1098987168514752532) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 95668115996815) (lf 1144014369366499382) (lf 95668115996815) (lf 95668115996815)) (node (lf 8120639543) (lf 8855401025763917086774) (lf 8120639543) (lf 8120639543)) (node (lf 16846135515) (lf 7748272096877392019464) (lf 16846135515) (lf 16846135515)) (node (lf 3449251) (lf 9002902910864219226148) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 6641584554839210524696) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 9372062999808240975958) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 1107962482066096140) (lf 1712289) (lf 1712289)) (lf 3522875)) (node (node (lf 1315079681447600162) (lf 8043555122140730982430) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 128107668906183) (lf 1157533965415399438) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846348531) (lf 8559982882616152113166) (lf 16846348531) (lf 16846348531)) (lf 3309941))) (node (node (node (lf 110512261243017) (lf 837756396606275614) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 9372080991117006307372) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587207) (lf 1318962) (lf 48934106587207) (lf 48934106587207)) (node (lf 13946297033705294348346) (lf 1126034055449444372) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 6493974569610265067656) (lf 1135039055815114819) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 8043735281518988918842) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 84671522357256) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 9224480012531250675748) (lf 3457297) (lf 3457297))) (node (node (lf 981886983952621714) (lf 7895918118056491204636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105533) (lf 88519813005320) (lf 2105533) (lf 2105533)) (node (lf 15638257831) (lf 8560027917512914272268) (lf 15638257831) (lf 15638257831)) (lf 3424585)) (node (node (lf 1324087979945549858) (lf 8043618172535514284062) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1495245659191222284) (lf 141298384551956) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104664461525) (lf 1044913185855258638) (lf 139104664461525) (lf 139104664461525)) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 810742495423397932) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 8855401021365870575662) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 1157552661676752978) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606779068) (lf 1098962979258777626) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10671562899) (lf 7379409277394614468624) (lf 10671562899) (lf 10671562899)) (node (lf 4094074925) (lf 9298086864632337252424) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1098953083654127624) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 1044950569250865202) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 7822230220953321111580) (lf 1302559) (lf 1302559)) (node (lf 14295867525) (lf 725157614727577612) (lf 14295867525) (lf 14295867525)) (node (lf 136905372803273) (lf 8560181039900245147660) (lf 136905372803273) (lf 136905372803273)) (lf 3408215)) (node (node (lf 89464347826477860678565896) (lf 9298140884738121613342) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972559) (lf 141303753916436) (lf 14966972559) (lf 14966972559)) (node (lf 1684412239320891446) (lf 135249460641806) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 702640709056036880))) (node (node (node (lf 918820095555379332) (lf 1116988373153112110) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134152768102564) (lf 9298122882434240004148) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384981) (lf 17248993398) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 747687701452734500) (lf 2105599) (lf 2105599))) (node (node (lf 10330573028833030774804) (lf 7896134284241535614992) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341815) (lf 9150548944137946316878) (lf 4228341815) (lf 4228341815)) (node (lf 1056857) (lf 6051171644292049518604) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 137452242026566) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 8043681221830785957916) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 17248124940) (lf 127008023060679) (lf 127008023060679)) (node (lf 7583948847) (lf 9224470992137856385036) (lf 7583948847) (lf 7583948847)) (lf 3260771)) (node (node (lf 8560118005452542083208) (lf 9150404808059149271080) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432081) (lf 1157560354500165658) (lf 14027432081) (lf 14027432081)) (node (lf 9150697582724241866934) (lf 11006148628) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963849490866135056)))) (node (node (node (node (lf 40134926082057) (lf 819740897712562204) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436111) (lf 9150666016837537234984) (lf 3154436111) (lf 3154436111)) (node (lf 48933972369429) (lf 1044926383820439590) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854496202495295672) (lf 14093533204) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 113261375897743) (lf 1080973869248479299) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639529) (lf 9150666024534118629430) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 738665108095533064) (lf 14967070875) (lf 14967070875)) (node (lf 3383707) (lf 115459727441956) (lf 3383707) (lf 3383707))) (node (node (lf 10404369013426366930954) (lf 9150395792063801491480) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516145) (lf 9298276025712291807322) (lf 516145) (lf 516145)) (node (lf 1892581) (lf 693631311784656908) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 125905692598437) (lf 8855220868584682405918) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399305) (lf 1157552657113350158) (lf 14027399305) (lf 14027399305)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157)) (lf 3252619))) (node (node (node (lf 900812294652502148) (lf 963857187447791646) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703081) (lf 9150404811357684154414) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 141304022384690) (lf 65426781003847) (lf 65426781003847)) (node (lf 138005018534075) (lf 7305649328194964455450) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 7674638256168252833928) (lf 1144052852273938467) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091610) (lf 9371909862027747311674) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853197) (lf 7305649318299359805448) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 108862791794726) (lf 3227925) (lf 3227925))) (node (node (lf 51129237069845) (lf 9297870667660967264284) (lf 51129237069845) (lf 51129237069845)) (node (lf 1450145) (lf 88519813251080) (lf 1450145) (lf 1450145)) (node (lf 1108013067185733798) (lf 9224110704167666089996) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3391821)) (node (node (lf 127005875314855) (lf 9371783745845017919518) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027432077) (lf 141300532297748) (lf 14027432077) (lf 14027432077)) (node (lf 9298276040563618513076) (lf 8560181040999756775438) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3375485))) (node (node (node (lf 9887797121271134789642) (lf 1135001672419401772) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1378133375436873762) (lf 9372026949020989390894) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14967038151) (lf 1108000967859552338) (lf 14967038151) (lf 14967038151)) (node (lf 115457138711704186634616894) (lf 108861986488346) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429708441) (lf 9371720687753653223440) (lf 14429708441) (lf 14429708441)) (node (lf 8389107757) (lf 9371909869724328706120) (lf 8389107757) (lf 8389107757)) (node (lf 14967070927) (lf 8560181037701221892104) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 1108013059601662002) (lf 3490079) (lf 3490079))) (node (node (lf 10551816850933027127310) (lf 6863008536317934354460) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 116561924391044) (lf 738678858970333196) (lf 116561924391044) (lf 116561924391044)) (node (lf 9150666052579048063176) (lf 8560235083095773691916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490139)) (node (node (lf 128104447402149) (lf 9372080983420424912926) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448841) (lf 1157516374034399258) (lf 5436448841) (lf 5436448841)) (node (lf 136905775440087) (lf 891797393312530452) (lf 136905775440087) (lf 136905775440087)) (lf 756683906732064784))) (node (node (node (lf 1171471) (lf 837768491234181172) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9372062981116543303732) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 1157560360539963508) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 91270471270436) (lf 3162371) (lf 3162371))) (node (node (lf 14563877001) (lf 9298275985030361579536) (lf 14563877001) (lf 14563877001)) (node (lf 4228309039) (lf 9298239990318203011150) (lf 4228309039) (lf 4228309039)) (node (lf 1827033) (lf 7748272099076415275020) (lf 1827033) (lf 1827033)) (node (lf 3440941) (lf 9224416987425234813010) (lf 3440941) (lf 3440941))) (node (node (lf 270353) (lf 8855419025868775440412) (lf 270353) (lf 270353)) (node (lf 126457663258823) (lf 1157560353560641548) (lf 126457663258823) (lf 126457663258823)) (node (lf 1648379043382935598) (lf 891790796242714638) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3342697)) (node (node (lf 12483674284) (lf 8043618178033072422952) (lf 12483674284) (lf 12483674284)) (node (lf 1728595) (lf 891802896977936420) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 1044926379994693652) (lf 66528440393833) (lf 66528440393833)) (lf 1116971880478433296))))))
set_option maxRecDepth 524288 in
private def p28763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae0c184cb00e6054a3a1c7c30ea11a6e34d876b09f51c0e25b820f07761c0c3b687429f1f1c043c887c49f1b1f343e54f8b8f861c3a7c4c4850c391b463cf86d0982314a41b14b618aba187a5afcb6116be0d12607cc0f18220d1236cc14b04da1b64388c7ad0e213e1e2cb852484e7066c1758272976f14dc2924bb5976a2edc1a24f85899219623dec6d50ec61ef27c1c6ef0d671e7c3594f818ce212ec192814b0e3a1f0c36b4f7f8f861e327bec7491ef71e7c3dc4f7987260dea7bbc21700e93d862978524888313ec22087650f9a1d5257fc88f03691a0e3418a038ee61472500c67d0cf219dc582857515fd18d606184a88c630d0419b80150026086a315c51506860d0403580ba8c4719e433b86230c5618c431a8b2093f719f433d8a0313f6150c500462f8b323d82311c6790cee188c5638629159d188e317862315893dd63b187308d271bd420386930e9d3dce7a786ea8d0b1a143684aa18cfa19ec5504f718d261bd27b7c6f506e23d9e34987329ebb1a0c1a3872b06e13d661a4868e8d631edc3584f5583163d740dc4f4383160a0c7ac89649e7b0d1c0c58f249e5b0d1c0c5867d0cf6157c2b0838503960db40da8f298e621d8c3794c4d8d1200125a7c00f00112c1e33e867b0a8e152454f49ab869226aa550c5470a922c4254cc0c3001126ae21f868f86e2101c28dc72b0f6e1d1a12cc6790cee096432286410b26165c2cd851a8cff19fc002451b98b20adc28d874d0d1e1c2c63b8c3912cb062c7aa451b92ca146c61c496586920adc19781b1067a0a3c0c58c7712ca100c6398423177619f433c825f0e0e1a0c3ce85d90bae16847a3856d1541259619b81b10a160d0c1d783b10786054c4d5896517e126ae33d86771532172c54e49658cfa19ec1a0832f08022c1c2e58a9f12ca15d40868a3f135602541174b078cee1444285843315291ba634986e89603004c1e18364880b0d24202425984b230e247fc0451e55224e19e833704e91c260028f2d032d1af63da86bc84b3128424586790cee09642918643056e23fc12d8c588d17011409d811e84b7148c28f818b0cf619e419e83370692096c2038405086a10742de8a7b04be1c1c38486830d161bb43bb8a7f174e224c2998c69036e072c79e81d1169e0034577c2750359224e1a481b1031619f433b833d065e0a3c63f843f189a0f5444985cb15462a4c2b7851c94ff062c7b34a7b8cf619dc13e82830bea31fa12dc3490a46147c0c5867b0cf219dc288850b0e8e1d34341868f0e561c2c12f825d04fa0a0c13085bf18fe14e429985f5189a31a421a836f070a0e2412d8b4e94c310fc7b54a358692168c2d0825d1ed21012480c7630e9923fe19b832f18b20d242cf851f091606c433e867b0cf219dc1a0833d11fe1c24385868b0d1e1ddc3a684051e52298453d8b25165215bc2b885a71606298c53f83a903fa08bc049827315e23d0c51a890100aa2dda53dca610b3e19e433b833d066e16942d08a7984ea2a02530c59f0cfa19e419e83370ada15e453085a50b4209d453d4a61883a167c33e867b0cf20cf419b8b2315fa169c1d48a7904e628ce00a836491ff0cbc15b848b0362062c33e867b0cf219dc1a0825d1e962c1c7b78f7116462ca42ba857314c22c040fe822f01260ea451988ff15de01545bb8f43180d3dc61a485a51ed93d967b2851c9edf0d242d38f6d8a3a10147b2c77718bb1e1c3a54b0784c219ec33b8b071eca15c47b68c5d14c53db62cf86790cee144428585a50b4610cc5854f658cfa19ec33c8677164a168c5934b078b3e19f433c85110a1615b42bd8f650b4a168c2198b069ecb098433e867b14ba31760fe8c07154b00540d7425b801e10cc1b14259894209642c985970c7e096c62c4897845e0812449c67d0cf619dc5538a9f0ae62a42448c3930abd096e639851b03620cbc19e828f0316122c12d868b0de2081410e81b884b70d2433d86790e121d2c12d8aa50809223e28e86ed0f6e1dca28dc28318ed0966250848b0cf619e433b8643056e149412c827d050617cc63b4259836219f433d86790cee0cf4197851b1eda0a3c7b28349111e224444988970aea14b412c85a318b93db60c5867b0cee17c423084351ed6310c1a38f469ed70d24203825f1ed31d343b1870a8a37062c33d86770a36097c385868f0e9a31642038f69086a17c27b4c18b04be1c2c347874d0e0e1a0c376851b080e10d40c58c77087e31241c183d517463d9e10f81b89ecb062c7a3c51d1e8e097a7b1c01300113d8633d86771ebf116c2f84aa58b4a169c5524f5d8dda1a0c383825e9eb704ec06a4259831609647acc1b91eaf3c5c3834f558506097a7a9c7770a393d463828f4f8f6a1b827a1c50b06860cdc00882171e853d367a58f470a393d2e132825c8d4f1ed43534f4984ce147412e8f478eee3d163c387088d0b1e7c3424f4382a201ea7a0c5d114c53cfe2e78b029e7b302c0e78c689e771a140024f398cf619dc22b85f09e6f03bc0048f35805a0412799c1b91e473c8c3764f318a3a1de4797c68f0d1a0012796c6e10f6a19fa795c13b00bd3ca60c5851c9e4f0dc4792c72b1e471a0c790c68100093c7e28e83711e3b1dcc78dc7b70e551a1e34387758eea147251cc67b0cf228e452885a314a53c663cf87749e2f1edc3764f15831606e2789c18d04b5) (q (ReplayFast.packedGroup 6 0xb840cd8a6f053613c4063892289e305ec36c40678a2a0d041a180bd00fe1e3c024818f0cee19e4579867d15da19b4285833700ce28b411d82df165a083c37d87010d3e1a6436d87c502a2194c08384f102c2059c4e2492781421e3c00889ac8f1f063c33d867715e219e4579867d15da14442858343067a0cdc54685430a8a2b445068c7f11ea1e3c0bf8fa5033629bc16d815512f23e2c08289271f6f031c5e74f8b8536005c01b892708ea031c07d826d1f161b1a7d2c6770cf62bc433e8aed151a150c5688545141a31fc47a850b06860cdc5168b7700a23e923c7c6770cf62bc433e8aed151a150c5688545141a31fc47a867915e6142c1a183370b4629bc0cd81a1145a1e3c7d24c7f8a2a0d0c1a08035017d2a3633b850b06860cdc63f8a8d1f4b05544bc4c7f98ce19dc33d867d0a2a14441a18341067a28342b483a5017e041447a892700322d2a5ebc6790cee0a0c6428b7b8c862a9e1648258951b19dc5468a6f18ce14541a18341033606840f78a2d017e1e3c47a4aa38a5619f433d853703be1582546cc670a5619ec33b8af10cf22bcc33e833d065e09842d18c730b7e30e429185910ac231dc0ef8a6994d23092545c33d065e14dc2998c2718fe29a61478a29850602423b8c7710a39259e062843292bb1b5c3e186c69247041449348eb867a0cdc2cf827a8f5f002c10d478f8272081c028873980fa2dda2b4c5690a3e159a2e3c609071a1ebc3c887388b83171c29085c08f1b032c064895c8d2f005400781fa87770d0419e81f303f2003400440918cfa19ec33b866d15462a9c0488a8b07ca11c42a183bb145208ec2c2878f0d2e1cdc1c6878d009219dc546892301222a2c28a83430682005c00d80bf11d51e3633b867d1546024454583e50cf62a9c2a1867915520eec514866d047616143c686950dfa259c63985a314d20b7c19e8337041e2a760c7827a8777259c1dd4a8d92ce2a341ddc3bb0a22142c2198a958c622a62546c9670cee19f4551867b154e024454585430cf22aa42888343067a0cdc6338c730b4629a413d810513f314a400781ef0355259e33b867d154619ec55380911516150c23883e50cf22aa4336850b0b3e27e4293855f0a4616fc5468a2904760b7c2c2878d0f1e1a5434b87c10f56194c30484bb095e0a844b38a9d12463e947e14a8d93f2149c33d86790cfa02442af85230b7e15a419e833717ad0eee33c8677155219ec5538a950b4202444fc83bb18e527e633b867d15460244545867b154e150c63343bb8cfa19ec33c85270b7a148c2af40918cee19ec553867915523f1c0488a950b4231cc190c67b0cf20cf419b852d0b8e0d9400a8270812314545bd80170a2202441d385410cee19f45518fc7151a0f8433c8aa9096e19ec553866d067a0cdc7e4804907761cfc3a086950d321e343e28585064208ec11f8653145227e42cf85a31f6d02461a986770cfa2a8c33c8aa91f8e2a3459683e1096e2dec00b867b154e19b41a0833d0726319c2a289f903f607e429e81c91f9201241dd8fbd0e7e1a543b384fb012226b610b8078812319dc28a8343068202f4049809113593f2633b8fc7151a2dec00b851506860d0405f8fcf11d53f1e5bd80170cee14442858343067a0cdc1a5834f152a2f3c08289230192259c0a88fc5818200227decb7b002e19dc33d8aa70a220d0c19e84751f792dee5a586770cfa2a8c33d8aa71f9215144fc8fc51f8e00dc01a892311d605f423a83e916f62a347e68fcf8cee2ddc0298fd096f719dc33e8aa30cf62a9c7e4854513f200d4475803712463f1c7e28fcf06960d345bb8b7b145201447e8cfb912cd2dee33b867d154619ec553854513f219e41a0833704362dec0cd85c69f9f19dc33e8aa307d219ec553847502fa3f360248fcb81661ad434b86c901f13f0e5a78fc29f932d2c1d28c669f8f0a7c15089f9006e248a7e2c23f048227e401a88ea9f8714441a1833d02093f0616d86529f7f1f0c3e04fbd820a248a7ddc51506860d0403580be884b10943a187a89f6f3edc5344b7b8cf219dc554867b154e2a542d08b7a9f6f066c13d46cf8d3a1b3a605c0731f712f5e0cd8270805f00bc0044a9397ae17fc5e349ad952613644d64bf58f6a1dc25bdc677067a0cdc5bd800917a60054605827b1f6d2dee5bd86771f722fd44b34fb98a160d0c19b815497eb03045fa813b17a53ede534826318753ed619b832f04b20b2a252c59b09491a2620380050e961e1c3444fb382ce04c2350c7b50d413d9e44781b880c3001c2858343066e04c40308154894b19e433b8641094a096237ac6f51ece0dba7d8c45907051f2e06280088eab09a40cb471b8cee13ac28c444388d2135c33985cb060e0c9438d869f0db61d543e581630886123c32f4faf8496066c0f84fad8ce611a426784fa85ff11a4339829705fe173c19286071f221c7a7d5c50307b53ea6197850302e9048e09180089f4f060c0a84f8d89f6197c7c687649f4b0bb40c1812502a13e860c184c31f413e8e2c985249f43137c28c4f9f88fe10ca7cec3ed09be3e6428c83a908fe0d922c7c67d07f2163a7cdc67d0b1d3e6625e84bf06c9270638e8324933327040438085133127064e08083148d3e5e0f881fb0a6e07227cac19b03f517d62fa85230bf13e4e34e876e9f231a5c3d54209864a082438e87c30df9) (ReplayFast.packedGroup 6 0x11b4213867d0cee14441a1833d0192035a06fc6770cfa14541a0834301ca02fc47e8511067a2cc400d80d7820a24a2054c34b00ce014c1f183b6805b19e433b867d164e0b840bd80e50cf62c9428a834306821b1c3d480a914fa00b44948475054203e407b8017019202fc58488fd0032006c5118ae501ae063c0cd8a3100a208e41a5806707c61c0a06bc66d06820cf419b827b03f6167c2a08608805b1ea407286770cf619f4592866d0a2a0d0c1a080df162611a401688fd017e1a7c0188033144615a414f8b73178e181c09d8160805b19dc33d867d164a037c589802d053e035c511402d8cee19f40548a7d01be2c4c33b867d0cda1ea433d8b2508d214441a1833d066e0414091800d005a09ec2cf860882470cf433b867b0cfa2c94234866d066e00240a482750b3e181206bc343067a144408286770cf619f459284690ece19e459384bb02f619b401b802b15ca0f9c27d84d713b6035c00440df8cee19f438e8679164e0b840bd867b164a19b406f80db01c2276c048829706020c9433b867d0dba05ec072867b164a1454288834306820cf40828123050a23f401880bb0d3e15a403f8bc716e604ec0af42858cfa19dc11e8a2300560022091c67d0cee00cc01b88fd047a288a054c71d0dba1b1c33c86770cfa2c9c170817b01ca19ec592866d0a2a0d0c1a0829b024624a414284f308d22c4c06f80e113b60244180832502ca01fc05d88fd015219f433b831f014a059406f89da815319dc33e867b164a0a142388ae508d22c4c27986c7024624a414d871d0dba19e459382e102f6039433680df01c2276c0488301064a059411e80a9144600dc598469f806200cc47a41618ece1b7433c86770cfa2c9c25d817b01ca19ec592866d0a2a0d0c1a085cf012203744ed84d709f6058403f80a7017623f20a4c6770cf619f40a48b24850b19dc33d867d164a0a6c33c8b270b4619b43d486050c121b1c09189290a220d0c19e8105005a00240a4c0db01b22c4c2e78090805b00b401588f482470a6c0bd8475018e03da072c6790cee19f4593867b164a012445c892902fa11d4150814914fa0a1400986770cfa03944ed88b9125205f42858343066e054408381230e26002456587bf024a0bec34f8b1d0db6134c0b147138cf219dc33e8b270cf62c940a48a7d0b460b6c009866d024600245658125163a12bc316864e8df32a4c5e942098f221be20a4c14900260cf419b889304e214bc10b81aa8293004c33b867d01ca052445c85150a160d0c1a0833d066e09c413a818f0a5e07740cd8a3104121c4c0e480eb0182054403a822901791c7e33d8679085a16542de471381ca22e40a4867b0cf2144428185230a7a14ec2de842d0463118c07842098cf219dc33e8b2705be03944ed81490cf62c9445c8929054205f4024866d0376297c182823104111b263d686c881cb03940718f6281cb03940484285930e12ec063814b12ba03da0eac71f064903967b186770cf619f459281d50b9e039458941d5818205240d886770cf619f459288b912520a8423a8679164e19b42858343066e0cbc3c681510b3e261c30284bb05c21e9c3d4869f0d2a1c4c3e082850c9e0bdc31082cb1595052633e86770cf62c940098009018205244ed80e301ca024458985f50b9e2fdc6148c3d04b23ed464282bd1595052633c86770cfa2c9c19b801300120304285834302a2261c17088b912521e342cf867b164a0a8423a817d0cda0d0419e832f02921a54363871d0f5203e43048605002e15042e481f9051e288c04881d515e1052633c86770cfa2c9c19b801300120304285834302a2261c17084bb117224a43c6859f018605f4024866d0a061b5c3e081490c9e043431084a916391e3633c86770cfa2c9c33d8b250a22142c1a1833d066e030c06082750866054453e8b090f1a168c5e94fc18a52157a7dec17d01f602cc7d2c6c90f5a1ad245ccfa50e2b19f433b88b90cf22c9c33d8b250cda035c7c580db01b2030c06089db130e2c4c04885f508d2173c14b830117ee318461e810d021628d456586051f6a1ecc34ec2850d3a1c527d2c0091f2b14441a1833d001604127c5c50b06860cdc06081509eff1ec463fc76d0d991e3e2a3878e95e30c041924aed851a17ca0a5c2e10295249e2d18fc091eb19f433b88f50a86249a47ac67d0cee23d45724ad186820cf47ca45858a8a1612546ca6f0ec91da636487ad0ed129be3e686da94d31edc3ce4a2d857a3d1a506c189031a2ff2505c67b0cee11842f849c586820cdc03b821a935b312462c843f18ed25e661c8c77067a0cbc53449278a92288a491c52f035923d62a28a0a8f1f00745a447018cfa19ec2b48677164a24a45118ae50a92007c5a446fd866e0cbc0dd86fb81821b66165820489e30e941b040678cee0cdc0338c07067a2f3c2788c388d331a7435d458580322d22278c27104c629ba033c6770cf62bc433e8aed0f1e00440338a0d0a8a13c40d5852b18cd13c610b878e841f3c7428e40678f1e0044024818f0cee19ec578867915e619f4576866d00ce2b441f28543041e28b40cf8360841f08ec16f820f0b0a3dfc37e40678cee019c01a892711e9019e33b867b15e219e4579833d066e019c2cf85a304ea29ba033c78f002201240c7867b0cee2bc433c8af30a220d0c19e892711ea019c4bc807b0976))) (q (q (ReplayFast.packedGroup 6 0x3240638b0b150214c45bb805100a628dc579819b0696289c34a8122864300c433c867706861454288850b06820cf419b8321017a240c1f2810502aa24ac4c586b9018e29e235ccb5b1672028c5c3469f878601da1f2c6790cee1ae4024851506820d0c19080bd120619ec594802d0a220cf4082892b00260e3457483e50032289c03e869e87cb0c8459a83e516850e3623a83e9048205fc2a1801b01660e3435d87270e791ae67c58f628d3f2e1c1f28bbe8b8f00c433c867706861444285833d066e04140a8892b001203147cf82751616032c54043218cf219dc33d8b29005a005c2e385430a8a2ba4513823f006e00d4495890302fa0a8423a83e906423f2a03ec0310cf219dc19e8337131603240638b0b15020d2c13d819b00f90c8633b8679005a19ec59485c70a8a289c34f81dd06411a7e024802d0cee19e433d8b290b8e150c5748545144e00dc495869f006219e433b833d066e2f4c13d8bb3150209945dd469f806219e433b83430a160cf419b815504f618064c580c71501171e2e383a50c01180e5e3827b04d22a0211fc02d0cf219dc11f8241144e00d448145c78b8e18065cf8c4507cb19e433b85150a060f2c1f245c78cf619f42b481e5064314542818341065e0c8225ccc73180e09a45e743e587b62c12190c3db045e19e433b8b05064200b21dbc76d0d7102be12083e9015d0c862bb8a6481f305f407c403180620c841d283e4864319e433b867b16520d0c19e8511020a24ac23a82a10b3e00c42a0866d0c120f943d487c30e7e14542858341066e0c842e3834b15e60edc0aa80bf1316240c0298b76876f00b41f086790cee0d0c285833700923f140a8898b09720eda2e3c6790cee0f94190866d0b3e00c42a08343067a1444082892b0cf62ca434f852d0a160cdc58583650192262c0a880c10e010c861a783530641161633d86770a6617c21f2c67b006214b433e855f0a6614dc4bc403186860cdc285803102aa0544191c0131f890a6e0058fc483431614513416380160022018c6770cf20a6c540898b02f6167c33d8b29005a19b436b860315d20f942a18471178e315c0d080170b8e0e3418e8323052e0a7c15087350e761cdc5548a2712561f343b687ad00621b6c3d886b51206038406e860101662c644ef813b087a058a0d0c02d0cf219dc33d8b290a860d0c28a851106820cf40828b491256007c00d8a27120607ec56880bf03420f0c03d46038cee19e414d8a811316167c33d8b29005a19b41a185150a220cf43018105074e24ac07282a108ea012400983c315e601ec1f084b915a2289c2a286090f521f0c39f83b68c0719e433b867b1652180c14f82a1144e00dc4954603872a005c36b859f0cf219dc33d8b29005a19b4301892b08ea1c7c2a28a27006a240c12083e90d9a181439c8af306962c2c0648bc30e3a2efa39cc17b00a63f2a366c02d07d2090433c86770cf62ca423a817b0f561ec43d6876d0d6a1b3405980fb00a60324579834b16151c7e33c86770cf62ca4301892b08ea005c0bd859f0cda18243d8876d0d9a03e2301c395002e1b5c0bd852d0b3e19e433b867b165200b43368033006e240c513824107d2151462b8c450e3a31b430185910f5616f43d6834b0d6a2bcc02980b28e3b19e433b85110a06172421f846316310a6e33c86771316167c33d8b29005a19b41a18511067a098414d8fb71256041400b85c70e3a2ba22e3c3e50a8611c42e3471d86860cf42888105001e19e433d85c10cee262c1a58033006e2bcc481892300a6271439c471580262a62389c20700f51c3e2c8852702bf14cc29241238f1e2ba2072c12302be19dc28a850b06860d0419b815501821c040338b7701ca2d3c05f470388b203b2380c67b0cf20cf419b800906ae005413885c08dbb003c1ca83608daf14b438f46c780a6019a34fc17d054211d407b8f7f0c111a5633e867b0a6a1582329c395007d048e0af812309af00547e244698b2214920afc337065e057c16582590b260f8c29e8c2487c714b42924149829226144b981171281057e23483e302bd05260a489bf021a2b1a0afc50b066e0d0c0a9815f0cf219dc4c5898512e618b463d44698cf219dc2c9864287c714b428585030e3e12a2142cb7317da04ec5e3416187aa0ec20afcbf116ee04ec5e7414b872a00f20a4c11302162762091c341066e086a072c0e511a6015c46f40e580a601544a640df984231b41418c34805b19f433b850b06860cdc072802d02aa261a054c395007500b633b867d015200b434a87c10cf22c9c17084bb0cf62c9433689270ca623ac53e40d78a620d8a054c0a9001a19dc33e80d701be29f406389290e2a002206bc18f005a1a5438786790cee19f459382e10cf62c9406b8a7d01bf05242cf889281af168c14d826c815300b434a86770cfa02a409180e50cee19f428a8341068602fc47e8679164e12ec0bd802d0d2a1b5c054814b00a6019c06b834b161102a633e867701ae2c2428a83410686039405f88fd0e7e19e459384bb0152037a0a4c67d0cee00b434a87c10cf22c9c17084bb0cda194a06fc6770cfa0d0c19e8511020a24a40638a7d0a2a0d0407280bf11fa2b9438080df03360144518412395ca19dc33e851506820d0c07280bf11fa144419e81051672006c49440d78cee19f43a88679164e12ec33d8b250b42) (ReplayFast.packedGroup 6 0x1cde1a3828306e230fc398c72d0ad6196c3cf87830b011a3619b832f0596148c28f867b0cf219dc39b8c2b182a2f7c32d82bd00622b341d884090b7a2ae42d08a8a821f030c0048435065e0cf41478c2917ee062c08783c9012a259c07580451f2a2dfa087cc850ad60d1c5fb83ad00e22dfc0228f3080db0d1c197833d051e19f40488a230cb630ac5fc818b0372240c37987630e621a341b880050ae601140878b8300da258a511cc85185230f45fb82bd1ea9237e197833d051e0cdc10282cb018a237a50dc67b0cee14542818341066e0cbc5d68b8f172e2e4c0c58347138a08bc1ed82050ad60adc1658a1b173628844a68435130f261c2fa494d868e062c4a64a2189160ec250dc0c5143627262f789c8943b15d457e47ab8cfa19dc3d58a4c943719ec33b8a1988b617d24e2c9c51759284e10e8f54942319ec33b802d162e150c56f49f7951e173457b49f58cfa19ec58885cd152d261644989850aea23d633e88f493d3298462b473b912619f433d873b0c4e27ec564854915591cee33e867b0cf21cea47aca1915422b6a449c67b0cee00b447a88930a8e2b9a4f3c6391efa101a4c2c67d0cf626124efc5450a8e292a4edca5d13d215245244061894601824ecc6250d1d272629184a30835237e0b388df012d2716197833d051e2e3c5d58b93137f196c514499f8182059c079499b8cf619dc0168b170a8a28724c5c0c102ce04da4c3c27d1e8d261652c89e70a8a295a4b3c3471e4d1a0639587b70d01257621f894d9eca101a4a0c025017d23ae33e867b11d62c1c5438545151124ae3b189298e9a101a349c347190a30fc6328283087e1a4c0dc4927924e0a0c5fe800d1681249e606800d16a5240e6428f43187d23f661080df11e73d5461a48eb8cfa19ec4fa89f70a8627ca472c88f036d237e00488d38686144419e80eb004a041245cca111426150c50248938cf619dc47a8a248f83196c2c046958cf619dc34a47bf8cfa19ec5288a4f0a86291a3d5cafb0aea2bd234ac6950f5617342e58a3c8f5719dc33d86950122173c52d47a982ce027a3c0c7b70f011e3619e832f051e037c048477b8a86286a3b4c28318611d465868627161d1cf63bd851c8e772c8c510854915c51ce628a8511169e0e9a39bc28318711cd633c809115061894542471f8c6618b4018471d8a3e004c1b047018ae62394042899e8afb15f42bb802c8df3062c57f46f58cfa19dc4e689c90aea266a36dc3850a3a3c741b646d7948e2b642ba8ad28d9b266447946bb82f6032414e80fa8b5f16bc2db85248d73093405d46b789c219aa34aca3f1e822962342c3f3097e1462300c3fb0175171e33c82af0b66186a0aac18302a91616170865089e3165c0af44ad801e14a4278446d88f213941f6851887cb13ec5468164871b09941348e0482370014342811a847f0a8423a84fb0ed203da03ec5970c8500c603e80310cf219dc33d8b2906861454288850b06820cf419b800f002600540aa80bf04f604144c58903150224ac0638bd31672169400d8b0b06a62ba203ec07d0011068637a81b680fb01f401886790cee19ec594833d066e2f4c0d083e480fb01f433c86770686144419e823f074a041449581a1161603242e3898a834300c4288850b034108fe03e85290062144428583630343030c219407d80fa01fc01886790cee19ec594802d0a2a144419e833703420e34585846d0b0a150c2a28ae9144e0e9c01a8037002e08fc481892b02fe0fa405882a10d6e1e4436580fb019629e21c6c585034201f403f80310cf219dc33d8b29005a1454288850b0a8615145748a27074e0d2c1a98035002e08fc579800912060f840bf80b10d761c9c3b784330816103458c8b21095a3eb20d0c02d0cf219dc33d8b2903422ba42a180310a22142c1c6801501ae00244b3802d0cf219dc33d8b2915d2150c03e86011f6a308429e82290702180e07381c88c032fb461a807d0cf219dc56782bd18de09646108471845208120d0c39508e2005400480c1006219e433b83430a22142c19e8337020a06840a882750c0224aa2c2c03118d219e433b833d066e2f1c13a8c3504ce2a02238c6790cee19ec594802d06820cf40fd8a270a8a0e321c5c67d0cf614d4190c3931f8101f6190838b07260e2c03e83210cf219dc33d8b29005a0d0419e838d0a8a289c1ca81fa871701f433c86770cf62ca40168ae90a860e2c1c6c03118d2301433c8677067a0cdc301438b8cf60c8433e85351f810a7e5d38b9f0bfe2eaa142c5990b09048e14f81d680fb0c8401886790cee0d0c28a8341067a0cdc03e8903017a02ec00683950a620d840358275035d01f6190807d072a19e433b83370a160d0c03e800d024605544c5802d014219ec5948ae9007a150c0f78fc50509048e00b802d07d209040bf832106ce19e433b867b1652012405986bb0e4e1cf40918ae90a8611c41c54123872a0c8203ec3210cf219dc091804900220e34574807d072606821f2cb0b0b4a29e20d0c03117a619e433b867b16521444285833d066e1be429c82751502169458584330b323ce203ec6790cee01241c68ae906860cf4288810512560284190867b165200b42e3839300fa06821c6c6770cf20d0c19e8511020a24ac33d8b29071a00b2091c6770cf20d0c19e8511020a24ac190802d0a160cdc0aa86b91316)) (q (ReplayFast.packedGroup 6 0x276421a85f504fa00ac03f832f068208bc10282b70a660cdc16580c10e720eec51488f511e63082514c25b0a660eec39c8a2900552766015807f065e0d0411782050a4619e433b89d90c820b242458fb5183230744f48f5893b300ac03f832f0682096c11782050a0614541ed85330cf219dc19b82cb01821ce41dd8a3711ea31146378c57068e0f2c52a89d914a523d633d88f4946f00ac2998a29843e22e603f832f068208bc281851507b619f433d8c2113d22724449877b0ea315d43a8477b8cfa19ec45c425b805601fc1978341045e140c28a83db067a0a3c28884630cf619e433b8205056e1dec0878a2911a601b41e5818b043e1a5452a8a5114a630f4630862504b51dee015807f065e0d04117820505921dec7da89e8945301fc1978341045e140c28a83db0a22118c08783cb0f5527f625386408ebf1cec33d86790ebe189c4fe8545156901b6629806d1909234e4698c28944b2f5c61f49eb988a31b421f8c568ef7148c33c86770c820b242458fb518321dec61449e9879630624dfc67d0cee29344c2ca570ae6296a47ac9bf13be27ac2a189e291a7306421f8c1c80c319ec03088d28ef726ac60e406d887e3192030c67b11ea2a843bd402b8a4619e433b80610c82128403086770a4619e4321802b172601b429d8bab031a14f45cb83470c82122c15b851f0cf62e6c21f84070e9a1d8c385825d04c216fc5c38267174d00ae33b85230cf2018432084a100da289429e85370e7208a433b85230cf20184320848b0c860adc29d802b04fa06fc63b85110a06118c4f4818d185e30d4618843f130900ae281806d0a7614f42888463144a002411482010a6e0d0419e81c3033a07ec01580ee944b030c003806d0452080433b85230cf20184320848b0c860adc29e851f0cf60d0c28a8341067a0cdc514827d037e038c06c809f012e0f245128217035a02fc13a803f0b7a0e1420e8c39146e28f60c6825e946f1c2c3b1874d146e10146214a378e0e1edc3958a31868e0db2512c0610cee148c33c86430c8201b4114848b056e14ec29e85370a2a14445068a25074e31dc4f4ca31188a27a461a4a318a22140c23189ad130928a60368229038614f433b85230cf2018432082010a22001c29b851f068614541a08a2903ba085c1d380bf01360ea41b04a2980da148c33c82290402142c288851f0cf60cf419b82710b7e10cc28f8341066e2c0410d4a2580da08a41008341066e1bee04b80b5043501860368337065e2e8c11486fb040a00241658a2502ce018404b4a25866e0cbc0368ba30452081416586fb001214ec29e85110a06118c0b38a0781da1b1c04b47af833a1ebc0fd46fb80da0cdc19782290df5271606082ca91a723d456e8545140d1b860cb851d17ea1b82036c5230cf219dc512806d0a72148c51489c50012234c22c841706a60f541be48d3801214e4197833d051e142c28183d5076212a40b388d3013128a60368539138a0584061850b0a06030425447358e6a1c7c5144a2d891e2b1a514c67901221cd43138a9a944f19f433c802d1636189c560406d8a4619e433b806d144b190c511c2c9142b0964612475f942a151c56b44918922197c3af876d0fa1286e00a81aa943315d42b989da93f7018c10d49db868e3dbc78a49c98cfa19dc36b46878cf219dc343871f157e189455e4731868e1cc41b849738f3e1e0a3dcc65b0c711d462a48afc8d0f19e433b875115750dae31c86870f7101b650d806d06d6312246fc2b71e8d0dae33d8677068e0dac0608167001231ec46f85f501da09f434686c7025e025c15b821d12e630542b58963831a3d1a4a0c56b0a39237e060800902ce10d42f780eb0d8e02641e48c250ad6237a363cf95068614541a089408d1b3e547dc436b868e1b1c299867d0cf619dc2858503066e0cbc16584a90d1a09f42fa843518f6258c6108c15183a2f7c24782bd080e2b045618ac70e8e150c2b987b70e560daa4b1c6230e6e237e0c583471e3d1cde1e483b08d1b0cdc19782cb040a0874281850b09520d1c63d862312c630543468bde8d8f14cc33d86770e6e237c6298c2f188a0cdc19782cb17ce0af406186c68e6f19ec33b873711bf237c50c49bf8cfa19ec4ed4199839e066246fc0c513911cde299867b0cee0cdc19782cb040a087422d85f504fa030c7b188df12e6308460a873717bd25ce2b58963868e062c7b348ef857a2fb246fc34718562fe45c1818b008a3cca39bc2bd0d8f19ec1dd873913f61cec2a38545155d1a360c68a2c80db286c2888503067a0cbc147806d08c6267c288850308c6043c33b850b09521a3436388df050630ac60e873717bd237e281850b095219dc61f8be318621cde32d843f091e2c3a363c5030a1612a419b832f059619ec33c8c85185230f46308bf70316123c15e8ac51586096e51a825a8d1b0cdc19782cb040a087419e828f0d1a288a036c53f065e0cf4147806d018a0d0c288833d02ce002407586c700560412363c67d0cf60d0c288833d1e6a15a2036c10f065e0cf414783430a2201b406180ef0012003c082468d8122196c63d410f865e0cf41478c53189e30644df8c2e80db030c0048435066e0cbc165820311be087429f833d051e19dc1a1850b00da043c34683c9012a024c0758f9502a61cdc6158c1517be2d9432d82bd029225cc47783a90d8d) (ReplayFast.packedGroup 6 0x107433d867904c2170461385ff0b4e2c521b6c34706da0e245a78b5291f719e433b82c901be19123b4c43f0ed123e62d285a114ed23de15e848f11eb2b0c51a8ac48ebf00ac79685210ebd23ce792836c91df00ac3178c15031a30745ef8c210cf619e42858503066e0cbc1658c2b09520af424783af144e2b0c5628543146a2aac613834d069616442de419184ca06423afc02b0cf619dc2f985f104fa10d44ed45cf9f6a19ec33b82830ba2173c5f18989159a042c4ee475198de1d4461a46e186820cf412d8b4f03e10eee0c486e084b700ac33e867b0a521582030c0611125036e1a38349188500ae06d875f067a14f412d83410a6a07e40f9800d00120314197802b00fe08bc1dd82048f5f1a34075475f91de096c0de853701b60d0419e8337040208143af80c50f5e0022477c02b00fe140c28a83db01b62614197802b00fe0d04117875f040923ae4e6808311f51e3e4e5808311f11dee33d86770ef63cfc048477b8b96174454846f5868614541a080bd001602ea12dc0db005601fc28a850304b614dc29e83db0ef631145248c3511d61bd40e08985031a00ac03f83431f522fb402389670e7310d407946f584b614dc29e85030a2a00ac03f83db0ef614ec6368a4911d61ce433b8201040a27243af82c918de196c0168a1714aa00240e189bf11f6020c3c786f501ba0102475c0c301b51dee12d853d0a061454015807f07b614ec06d88eb189e0f2c3bd869491d7096c29e85030a2a00ac03f83db11d6224c34a8a230796196c62948eb84b6036c3bdc0c30e7314f429b873884b700ac03f8341065e08bc12d475191de23f2380c5ff0bad1a5633e877b0d2a15242a28ad28d2b19f433d8afd0a8e2b52030c8eb00c1096e06d802b00fe19f433d86770686080434a87510a6a14e46148c6d043e23d41ba88f7075a26143158fa90e02096a3a8c695005601fc28a85030ea228a4614853307b627a447b8c20917310d413e85f48ea31a54102802b147e306461483470a6627a445c838506da1cac3db8773182a1d7c0c688f28d2b1d444a086950b920cf4197828e8d2b036c22c869492831d442e4802b00fe1454281833d065e28a41ed89e9051e2502514c20501b600ac03f85150a063ed41ed898589460ec24a0ca3b0cf619dc52a85cd14a11d46102802b0cfa19ec3a885350ad20e1451f8c1913d230541a3836d031a1cac3db87730ebe23ce164894118551d7e19b832f14460b2a3a8c5c9040a036c015807f06860cf41978a29051e28fc610857d0ebe26143a882c906ee3ea406180f28ebf0dd4479875e947f087c0154a298b9214fa511c0db0a4627b633c867713b3128432049c7868e0dc42eb872f0f431e1c3d041978312065a3ddc7870f7523ae2e888ea937f0d0c28a834100c602ea47bc67d0cf627945288545149d1cee33d867714aa172c528425b805a298c2a289ec81b7036c21a802b00fe096c29e832f068208bc29c8535067a080447b873b03e607e40ce800906fa236401b899b851e03c239dc02b00fe096c29e832f068208bc1028a2304b614e4197853d067a0a3c39d802b00fe0d04117820501b610d41a18511066e0b2c0608f36930b19ec33b857d043e30846148c2b0cb600b45818545142d23de015807f04b614f41978341045e08141008535067a0dd439d81f3033a23dc004473b805601fc12d853d065e0d0411780db086a14e429a833d11e6087c47a873b18d923ce19e832f184230a444985d1051e23aa46cc3430a060cbc060817481bf129c12c40db805601fc12d853d065e0d0411785350686145419e8201040a236406f81f303f2085c0ce80bb0012261406d83c911e526161a18503065e049c0ba40df91b20f24015807f04b614f41978341045e081415b85390a6a26141bb857d11ea308462b83b10316122c61a80df1ed5261646c802b00fe096c29e832f068208bc33e86770afa261246cc25b1336236206dc37701b600ea4cdc02b00fe0d0429e832f045e14d419e81f303f20034004820511ef03041dd48d9805601fc12d853d065e0d0411782050a7214d433b875f0f560ddc3a88c2118da087c52a865b154e31ba3a8c9c90cfa19ec3a888928ebf00ac03f853d065e0d0411785390a6a0cf41ba837900c23084636821f0e770a3c34a425b8a22140c12d853b08c600ac03f85230cf219dc1a1873b0c860b247d489ad0ebd1d463bd87510f7d1d7e2818515005601fc1ed83ad0a7614dc3af81c1037a28a4524899b079615cc4fa8c4e8ebf00ac03f8201137e18ac46c89c7010623da39dc5030a2a00ac03f825b07b614ec29b89d9040a06f451f89eb00da291c06087390e76224c2b9875e948f140c28a802b00fe0f6c28584a9076128fe12d89d9040a06f428885030a76118c28a802b00fe0f6c29b850b147e12a452380c10e720184524c3cb1889291e33e867b0cf219dc5588af515f62bdc57c8a0f0a8a189c6374a3f8a061454015807f146f0f6c1d849f793ee2bea4ecc25b0a7626b419b832f05961444281825b0a76118c28a802b00fe0f6c4ec81c1076204b409580f2945319ec33b8afb15ee2a3c2e68c7693b30cdc19782cb0a22140c12d853b08c61454015807f07b608043d583ad076218ac09588f3937e2366043808911b1096e015807f065e0d0411782051446096a1ddcfb51849096e33b867b04b6)))) (q (q (q (ReplayFast.packedGroup 6 0x166c4ec425f81b20d440308337065e1a4c61540d984be0ec424585d701b231b462b8b9f079626aa06cc25f075a0ec424585d706a21a0439d85110a06118c1a3802b0cfa19ec06c83cb17262e6c5d5818d087e101c376874b0ae61e1c5888777053e1bec7d140d984be175c1a886810e76140c288846318ee0eb41d8802b06861454288834106da1a541d3834d069e0f0c2928009017618fc06c803903760812340c35100c21dec61545d784be0ec4288850308c60d44030802b0bae1dec34087690c7e14923bdc25f0762122c1d685110a06118c1a38061005619f433d8677184230a460a88d3183a1dec0c684070e961e1c3bb86fb0a4a164c61385ff0a3a2c442b68b168df70d3428e85791421175e2528c2a84bf14442818463068e00ac33c8515067a0f241ed877b0452043c0e28205040209f415b84a50df6164c139878d186a31b44f58c5718d2063412f87070e161edc3b1879d0e9a175c47c84028f1b144428184630a2a0f6c1e4877b094a08a410286fb0c7e0ebc2c9802b021e0adc1648201038a316463b8347087e09f433e87bf001227340ce8071142228343d4878c8f7f09f433e80e3012e01ac7dd80350f1a28440c687a99e8e15b42bd8a568df700ac281851507b60f243bd810f045208040e28341067a14940cf81fb169e0d0419b80e30df51e3619b83430a16054433d8c3b17c62eec5b485ff027625f2252c229040a0cdc19784a505951dee0308c2111fa305239dcbad07961dea34ac36d0cfa19ec34a873b03761eac3df85cb14391dee288850308c619f433d8c8518de01b41b68af70f562bd42a281bb141d1da60158341067a08a4087809f013608040e280e3033e002401381fa86db1dec33d867713ed0d4619b832f0c420db41a886938d260b2c54a82028e7719ec33b802d1606150c56c4681805608a4087809f01c61a02349c02b0a2a140c1a0833d018a26141ed8229021e129410081c5001203a40ce81fb004e025a340c02b068614541a08229013607fc0e2800900c618be01380be86db18841a385150a16140c1a8862f13d61a04102820304520f6c1d883ad09520304004834f00e20db432d843f11262e6c0dd83cb0ef51a061a8862f13d6144428184630c420d1c28a8337065e0b2c25280c107b600241d883ad0dea0d3c09580f301da3e54349836d987a2eac5bf818d0796010c002868106d91a4e33b865b087e224c5cd81bb079623ac39d462f86a214442818463068e14543178687040a122c11483db0d261bb633b8afb07962e8a317c5110a06118c31083470a2a0cdc19782b7059612941ed83b1091618bc349c65b18c22eac341c3cb0d1d18be2b583470cee2bec1e589e7173512960158229021e071437e8167140e00221a8c0611852083e32d8978837308a43d4410f84520722030c6790cee043c290820f00c22dec629406180c2083c3d78c7a80c30d1c107810f0a4206c40c5833d065e0a3c34984a5190a289404880c300c210d40dc87b70ee614742bc857b13b50186107810f094a31bc29081b106820cf420d841709460d447da80610406067c0f9425991f60962311c2c90409083e1078c488bf314743bc8f470ec61c7c494420f821e1484015867b0cee083c2fc41b9868e062c0dc45f9836217e4102821d0c4615ac4818c6d0cb61e32311c7690c4517e67da89c9018a128c31741b98e561bb41b8857d0371083e2f985f1086a09f41a3818b0ad6083c2fc8370841f15ac1a3818b041d0dae2b5865b06d518be0878521075e0d5420c45f98afa3d9a087c10f0bf200ac292859718f517e6624810f005614942cb81b10c5e036c285850306820cbc2fc8205045e1a0c1d884a90182059c4e54683840a08740c583c90d0517e6087802b0a4a18bc06d818b0cf619dc15b8fb5018215ac4b083b1091604ac4e5875107962e6c5c98f470bf225323a8c18b0cf619dc28e87730f6e1cac45c8371043e10d43a84961821e00ac3178fb50a4a036c1e489609397002404c86c78d8e249a4b0c0c10316145428183db02ce002449386c7012e0874341c8b90ad61a0a493c0eb0bce03b23d7c259059201f633c867700f91d464c38b92821f1a4c08780c503621454281833d065e0a3c4c284a307b6059c00487af0261043e7da81b104b2043c197833d051e1a4c015867d0cf614942ca8205043a1d44481856b187e321464082830bfe02442b68a9e92070d1c0c5851d0df21dcc0e781d10f6e1bb478a80c3124e00223b4c1b1065e0cf414785110a06118c1a089ca8d271444281846303620d0419e832f13920a3c31189cb0409188e0d8832f067a0a3c288850308c6036c0c5850b066e0964254810f040a08743a882030c4630fc5fc8c85120601b434983af0506044c3b589608c47140c2858259095206c4197833d051e19f433d86230d0e1cd43b48bf718c230f415e848f15862b042a286f893bb059c09780ed0d1a00224e6c34f0011272e4cf822e93933ed44e483b1025604b40d885110a06118c197833d051e03ca4e4c1b1065e0cf414785110a06118c28a899f1f5506460c68190937f00ac4a085249313122c1d745f984fa10d42fc48b98cf619dc39586ed06e222e478a49418a561b8247ecc29031a30641a386790cee14442818463183a234c1b8872b0f6e1c1c3a384070806122c47e825d056e1c7c3228c2a91fb) (ReplayFast.packedGroup 6 0x5f411f46d582f63e02369c18d14691aee23786ba8d8f27d40164653801e194a0a5c00f0295161633885848d8b19ec5b046098ce61822303c6730c0d197e337865e8c0b19cc302464d8ce219320c9c18903250dbe1a3836e832b06240ca40b382fe02ca07dc17d01f503de0be80f68c9f19c432746518ce21942361c7270e2d1b063b686de800b1c6400246b98e321c3235bc7190d891abe38c86ae8d4b1c6435246ad8ec61b52354c7630d851a8e3b186ac8d3f1d8c35146958f221d02349c7ad0eb11a463e1875c8d1f1f0c39f468d8f9a1d6a343c7870f291a0e3c386d28d031e1c360466b8f3e1aa2334c7b50f2514763bc851c89f71dbc27d46678ece13ea332c76509f50c9639183248cb31c8419240058d220012248c67109a21894257849088070d2420144078692101a058c17f0161195e0c68f4a84bb063412e41b7831606da0d9c18b036506d60c581b486e30d1c1b8416582f2059232ac6770d6d18fe33d8f888c5f061c35c4601830e1802315c0130d3d035e00a80d6815f05fc057461f83121d5230ec02b1415186e1558fae8c3300447bb46178cf23e1205fc187017d02e60c380b8816f061c05b40bd830e02f205dc1870175053e0c1814e829b060c0a641538306054a2c6c67d0b19162e33e858a8b1319f42c44105830a04122e7c6790cb115f633d861e8af319dc335456f8cf618722b3c67b0c35145633d8618894b19ec30b4175830205d2208c6770cd10d0e33b8666850b19dc33242738cf2195a12dc6790ca907963d686f682a30c9427d8f930e4903a619287270e49036e0b3809880c302d403c40298a3a3c643c1402780c200a4013845b0509009e013802900cb166c4f6402780c2019401485030a2a009c1ed83ad06822a8c19b832f130a0b2c101821b00e22a62048c56b0f81009e032802900c2030c004802b021e08a425280e9004d019601485150a060d0419b832f00ca0f6c11789850db101960148061066e0cbc03289850596080c061825b001206743704065865e0cf4147802900c200ac1a0833700ca128c1d482cb040a080c049809501b6002407580f31f2a103c048852481b700ac1a1850b06820cdc003841102a2149403b80918a56086a032c02900c200ac33e867b075e030c4a08065001101b610e820480c70d1c0314029805619ec33b802900da165c3d785f3051a3092036cc4900c201b45518a0d01b61454281827307b60ec42458091079603645cd895d1755024601485030a2a09cc1ed83b1091601840368aa3141a1444231809103ca31644d6827d005619f433d86790cee3dac3d582b70376190c290856083cb30f44d58c30812309cc281832f068600a428a83db0762129c0ba806d0a22118c030802b012207940e3427380520184036802b045211c410082730c7e0db6294852484e72a8c1a08337075e097e1e1821a83433c6c37140918686144419e810501e101b6014806d04b23062036c029065e0cf414785110a06118c28a806d07b60ec406f8c29171e0f2c1b6406d80520cbc19e828f0a22140c231899f142900a60148c4880c7062c0d0402980c200ac33e867b0cee1454285850300da00a403183db075a0ec4254828d018217cc004852100cb0d3c2af40638056097a014c06d00c200a46158063175a0f2c0484063805230ac036806100ca15bc1e4821d0ebd00a603680610e1e036c28a850b0a060d0419e832f00520f6c11783ad07620814100862b091612a415b812b04b6072c139856b00c60f2c2be86f9171d018e33d8751183a2e3c60a8c27031a28e45008a350f1d00a6036806100ca0f242bc80c102ce0024013821d0ebe3092013c02b0cfa19ec1a185150682080404b8063017e009c01485668af301b403283c900c21c3c33d86790a16140c19b832f09520b2c102821d0ebe307460a8c2717be063447b406580c20d0c28a850b0a060d041d683b1095203040b3800904b60264032862e8adf018419b832f040a0b2c0608167137e002436380968123087c3af406d8a2a142c281806d07b60eb41d884a900c200ac33e867b018200241a78fc080db14442818463094a144428184630cfa0cf4197828f0ade30ac61f8c8500da0a0c0488a19152d15be197833d051e1444281846300c2142c19b899f09520b2c1d7820504061a1c3b588d30762062c10e87350d0e267c015867b0cf20f2404a85cf1e5a318461e8bf70a42149c24782bd11ea29ea14fc2b7040e080a06cc5790ade00b2030cc4900c2036433d8677005616647af407d8452027a030c0d900c200ac33d86790cee0a7c2cb807d0c8217cc2f882b7091609f421a828d182a30742fcc18d1ed50a7e14f85f9086a140c28a83db068e1a0c6328bad07961a02341c5030a2a0f6c1a3856b0762122c341818d0a3a1dcc3bc87b70ec61cac3a683710796101c5cd4683868e30c43418b928bf317e406c867b0cee0a342fa45f98a06145414f83db01b20d1c0308341065e30ac60a8c1d045e2e3c2b583cb040a0adc2fc84350d03288434745f9831a19ec33b8986853f0364015825f053d175e1d8812b013d0a7e06c834700c223bc6158c15183a15ac0b380c1031a002414f843506a2249c346851d02621de4245892a86a30634015867b0cee17cc13e85f8853f0634060867b0cee17d44ee827d11bd097e146810e81b319e433b80d904be)) (q (ReplayFast.packedGroup 6 0x31641a483511406147478b890114fe18c45d1435184fa0d42107c20f18ed18c6013802b07aa288a2aac2b70409039601580e5039207142aa86fd0011155607286310401140e1a089d6865f04344b840e58452039400488d9065e030c62c432f866e0cbc4e28c390406155434784050e9e1ae406083ff18f600b433c850b0a062fc4254867b057a289c562865b141631da347cc3907fe10e463d86790a16140c0608bf1095219ec15e8a27158a196c2d08c770b2231ca2aacc7b0916123c1d78bf1181604ca072c43918f6039432d8c770b2216643478c3918e60e2c62c8c7b0cf21444285833d066e0adc5e782750866108c506862514e512e60218f2e8717099c5e740e584521bd40138677067a0cdc00980e5002a15541c5814b180e09ec25c8c671696074c4f8468f8c62080a33dcc7b17e20af45f88c7b0cee142c2818c59095228b2336ca43148a1894520461d879228c22e9c3c3095917360e581ac8b03136c1838f8c8aab0e2c34b44b7925a265c0898994887b0b241014439805a29221f0c18b11c90f7e0e881b48773108c5e743b5870a28c21adc461051d0d4633d8677141d0d06562810b1305069622c841a81bf1ac4046406180160182033cf4f032900a6014809080af3d4c018cf451e2500be10e8200805b1484015867b0cf219dc0178c7b0c82037c6128aed06b631640178c7b13fa2fc433b86790a42190432182b709162cb43368c77034a30e402b802d00620d041d4806707c212dc1a88439087a199c34783b486a300c462c84070e8e29a42e986d30a5a31ca1a0c027005603661d6834d06fd015e61c802701b20adc245802b0cfa19ec2b6857b00ae0e0c57e84350b9a17e202bcc7b1872009c06f8c25056e122c015867d0cf619e41d483d51746011c1a084070bf21d2413e85cd0da21b1c0e48aeb1646047c1b981fd096e16145708a2f0f8a0f7c02b869507710d0661c82b70cfa19ec33c85d10b9628f454f8a5d15d62c8c38581bb03fa12dc3568a1f145e047c11b82df00ae16147c7820c834b316463b834117e2122c1a48f5318ba101c4d681a50ba2258c61c4341831a30e20d2c031005a122c1a48b2d005619b43ba8f530da231742038405086a10e421e84b307060ea41ea806717460f840238667023e3efc2c2402f86b631641a485210cee142c28186210ad600bc5f884a9091e009c1d8861d079231dc32d88b306d6280c15b8781040a08742c0402f8ad60d6c62c83490a42030461c802f034a0d4463b41a5831a15ac1a4867b0cf2196c501873d1ea600c453486b918ba174c20384030b421c7c20e8c730f3a0972017cc39031a15ac62c83490a4200ac33d867706820cf421a85f118ee26b432d8a0312f20e041c180090f020f242c0821d038a00bc2aa81a503f5223e0c5888f14fd27f629086790cee27f236fc65b0dbd295625183ae94a7086c1014a5187860eb21adc35b08b2009a1adc0c30a42105c1ad8008949b3d743714a4b842e00440d54a4980561492523c00d03ba00fa51cc00d147128fe2cd852494171894313867b0cf2282c12e8c7304c216442df469786820cf434b4a3b839e06d251cc1dd035528d613481948e5b1cb45184a33886a09f41e489da941b283412e4a299ee606d24a6c1cb1299289e33d8679163e189c5614a258a360dc2511c383086a1da63b483b09443087c0da4a1d808e3cba50ccfbf0ccd285e0c6851c942b062c3ba472180861c82508c56d0a39283e23085f4941b3da42024a0b8c4e1b4a503c6e31e2e06da352c02114621a943994a0183ba07124fbc2a90add27d600a836093db09242c64317862e05d201bc037056204124f5c52d085e0e44009836293d30e142b149e7813e02644eec247017d276621f8370939b193c7df89c0939709f40e349c9850606da4dfc333067209d24c3c2eb04860d124becb6f16da0d120d9c283036525861418f1292bb093c2c6494d84c206b23d5c283036e072c3d581ac925314dc494494181d611f4231492b887e0dba494c1df0389240e0f688fd84de248a47dc41d0916101247cc51f06fd23de29a837e91eb0cac0fd4777874a1dda32ac6470c860c5432a48ef8c92190417485ce91d70bbc2e748df8552159a39fc4190826001c21a873e91a707440db48b98a520e4c1b048938a5a10b41b247cd8f6e10623e1c6470b9e0c9c2bc47c18a5a0d823dfc42d082e1ede00383648f6b166c20d47af8a6e078c3d6c287038d1eae1308f128f530fd42c6479f87de16323cec2610b811e562b385688f27108c20147918b26149c292478f801e00f23c6c41d08091e1e007839506c51e0e1c7837e8ef714d41c9837e8ef307340c94777801e30423b9c5350ee51b0636083248ee70e4c1c0476f876610741b2476d85661dae23d85668ed3122c203476784ca3c4a3b2c385083a0d8a3aac3850eaa0d8a3b1c1dd034d1d7e2ff85a88ddb1bb428e475d86c20d941c2875b883a0dbc28dc51b08051d663858f128eab1074201475184de076c491474d84ce3c4a3a5c53115491d061fb80bc8e7f0d8c39dc38506dd1cd60e981928e571c94709472785e6173a392c2630e2d1c8e2018f691e251c860518f3b0cd6017238cc2650e2f3c4c7a881968e1b164c1f146fb8a620d9237bc53114651bb648084028dc3164c7b046df8692279a221c17908851b660c68f48847f) (ReplayFast.packedGroup 6 0x17f44e341a3838e0c44151802682a714c40d6408794ba25e404381a30dea2a341198153055a00540d6415394ba068c16081c70a7a25e452e8235044208a40d186f5010e2a34101821704760874000818d02a636e46a68cd51da2028c1e5838905fe02320a9ca5d046a08841148979010e080c10b81a30dea2a3411d80b7043a0e2c000818d1a9636dc6698ecf0146054c1e5808d070a0bfe359872c858329744bc80870dea0a1c546423394ba25e404386f504662a3211dc00d05820ab4153823b03590bd610b8202858300e43008a468347297411a8227044225e437a81db0376068c0164293863613bc0ba4235810e08120cfc4c104e5021e52e89790dea021c1108227045207f411a802d05c60b9c1608763148a02dc0cf818d1b723534705879d1ca909ae15181c6846b25e413587e1046729744bc81db0a3e1eb20cfc18d19a9021e4bc8a5d010e076c0cec2870385054e05187d50fda007c3ee4087840229744bc86f5042a0844016830903861bd44bc8215042200b418482c7061a0b14187819f042e0e2c52e81dd033606740048087122e1bf405f83f100f9021e2c58a5d145e1bd401682f500fe02dc04382ff09fa140426684ff09ca137c1398153074e08d4119808310f221ec431886110ea21c4435886f05260b6c1208442846720d44208839107a119c11942ff94ba28bc03f808707b614241f58635075d021e17f883b010e1f6a17fc2ff0fc602243f842ff8106021c4344233846605fc1f482ff0aea22fa17fc51505fe0b8416d881a8a2b12ec257882a85ff19d40a882930aea2252149c293052e221a11ac7fb0fc61fac3eb87ed10061ffc3fb823502f60b842a182fe833f29744bc82150716283c0cf819b0392148c29d856f0a2a141c24082730b89283e0e18a5c871729744bc86f50a56077c29b8a0f0ac22984546838b14ae08021c5c22103fa0e2a546c203040a085410882270059283e4bc8a5d0dea283c295838b042a295c1028227005a29844f683f91259298629b81df0552071a52bc1fd12510e2e0ef82010406295c1c5822705462982166c21705992a2e1f78588951314ac2784a8795021042234c52f08d10b361008203067a0b3253ac4c914e92a16123809301752a0618c830f040929f6242848101ad236618888d894f70c645214a798c8a29de32485930b9d207e00a8531103d29d62888a4904e50c5627583150685299653283ac94e71374032847908ee035a538c25909ca035c23b806494cb005429886fb075e27d423f84df097a0fb40324a63875a0ec41bf838313df13744f747e787ee02fa274c4e9062d021e043808510690b36008821714960b343f381ae94c30b8c0164a199432193a40fc203040206ac0d787e105c6207a3f3c2e30fcd297e164813494b3080c100881f86161f9e122802c8997132c0aa47e1835e0aac0d542cd842e004452582ab035d068e4bc82150346207c135c01512f1082e00681dd14b1068e4bc851f14ba071c0d1852b0666162c10a826b021e0b340c6820305ce0b0452280b71caa36e466a8d4d01461f843eb87e70ff604ec1054a5d831a062c75d4a5b898a019252cc1ab05d606b252bc1df0a6e071a524c2e90405207e0d786ff85c6080a135ca3903ba08ee28f81c6841706240c6823b04161bfc388881f052609aa3b1c00d0ec5291630c801100f6069c1fb81dd0179207e40f80510fd5290e275857883c307840e14a2f8a7a072201bc487006d28b62ae81fa944f14dc3c84a2389421ed250fc20505ca0802507c221049e0802505c4eb082127f6160812f13f70bc410149f18cb617624f7c47904ed27361618202938b0f041c88064932f14f44cb49ad84020c241528986932f07141528205061226561028201130f092c172802c92f306340c48e8c925b077c29b85648d6f101435b874e922f06346dc48e58386236618482048f8b084410046f58f8a135c37a48b3802a00223e2c18d0316304c37a8749167e060c0c3861916ce2ee45f0813b0e3e1f5c0518b908e93061c0c2800d0e911e7609d80a30fad1d260ee80388e3f061c0c086fd8452025a21cc53908711bd60c6818917f51b4e1f7824984923e6a363c53d06fd1b161fc85888d2f11dc34ac4e500c9018612689fa801702d400580610d1f01dc342c2f11f4d19f605f867b848e080233cc5e311bd19de23d856e89f313d427b84f90c4e0bf44e646318186116c2cc84168adb0acc362454f89ce0c542f683428a33081410082e5049a086a288c2f304e50ad624482b50209095612a80be8a17122423e85f488db3e6c139854f0f22173a21cc46107050ee648b89ef0192250a1c5c52b03510d461d08564868b12841d7433d84020c2c1014337897e131420c427980f601dc12680bc804f009c4c34277804e1a1212cc02708d9083e0138f9c8323009c7d04065804e1462016c027068900ae13c833104ed009e013806518b200ac01680270a4a06442cb8c768323009c015802d0a4a164c6398c39077219e40138677041e0adc322848b0406081c0158259080a1d143a78f4f0cd21ae4612838b1e261d7c13e8c67038e2a8c0e58191180d083e0c68349004e00ac01685250b26019433e86770a22142c19e8337086609d41c58bcf04ba108c7a28a7514e215b47a940e589161cda013c0e518f6009c2b58439187230940c6820f0b32))) (q (q (ReplayFast.packedGroup 6 0x1ecc304859f0b4609d44ac46078c960a8423a8a930c8a19c40c1818711a214140bb8517067e0cb47cd897f048203a43d9864d152a181a326c7c90c96140c32685ff18ea2a6e2cb8646952f1c7454ac5c90af12a4e2818c789377145c19f858c847308e4120894b12ba25fa1a1c64b0a060d0c4b7c64518f10d0e32585130a0a0cec196896f0686159c2c9864692df06040c285dd0bb603c2281c505065a188420885029227061c0c088d5048226e2488c181030626ec086896e865f06040c1832e921306040c181851212043448846c1815e04ec07b466d821612ec4eb46258302060c0c289130216243a2acc517067e15647cd45038a1a0cd431082730302060c0a485030c4a145c19f858d158215d4360866c82cb29bc0b246c18a1a0cd431082730a06189428b833f0b1a2b042b985750cb6143419a862104e6140c3128ab3030e23b428b833f0b1a2b041208181136e060c4b58ac505c2136c1838185124a19bc282817715260f6c03f82290d82308c7aa8c368d830a5436081649527060419f832d030a0f541178c750c67118414680f08a0706040c186330c4e140a312c18103061894197c32f13792a460c38183066a0cfc10d801300ed2a3e1e1801314a20ebc1078360950b10fc3c94a6193221ccc5184a5d88ce019252bc0e50809294e18c822f0a7615e2523c24304351a162618684948b08a40e24a3380e6132a157c2af0b6a15f2507c24d017d27ce0238004938f10bc21880649323062c002497987020fb41c1497585d609c24a3c3af07d60ec2490c00f06bd245e1f78f9a91e331343408f4501aa23a6089825c919b0e541c048bf800e3eca44ac22b044600b2443c3c3075521ee1318879832e21d614f825c90e30adc101469787220d8a19bc3eb0b360cdc2cd87b50d2e1062437c429182120d6299836c90070c9c1638a8114f11bee1a48f6c8ac714d41c985290ac508c60038076800300041ff85130a1a122c41a83c9075208c437d841d100610143a38f1b086614b41da83609007122c0008835100608c237dc83504620f24000848b0df620d41d486f7030e060c315823106ce144c28b835f06ca14a41d3887110f221ba438c33b030e060419f88610dfa07ca401c3c90df51ffe0c08185000e03b237dc181030a001c3ff8f5884631bec401871f10de135c37d88030e3e21d440186fb0e3e21c4000886f046206040c181850916098c43c8007025e0adc12e870b12021ffc2034879866a0cfc004812d14a521c619d8335067e0cb45af804317151bee37d88350752110c19f832d045e200c438487596b2010c5c246fb9006305c0c3818103061bec5b5804517ca30b443a8b6b008a03045f24875825e0adc04b8181030a08740278f5490e30814437812d06b70cec0c0832d030a03ac1ad80ec90df21bc021804716b921be5ab8045171120d641e8835174121a678a8a3d108308742aa4835830e060c315804316e91ffe21a80ec8dbf15ac36f47fb83020614060828d01d51bee5b5804317291b6e13e80f084632d9c0218b90809b072c2b24001830e060437d809904620134299880306760cd419f832d00021ffc4be400187520f2437d883b009a1fec0008003008a206c41a8be9094e318c2b585290db6144c286843306b920d6118804d0a661ffe2cc836c8df71bec022804310691bee4018b57008e1ffa026c7fb10060cec0c381810a1a0cfc0c288410ffe010c41a86fd009a218404c81f307520034004803b0df610347cf404d9082200c3ff8043106a20ec40d81870302144c28b83a700991fee11888030a26061c0c085170e1e21043ff8043106a20ec43483a71036013643787fb009921be43584a317d60e2459d481b90363102026c18703060134478804b12e921ae5a2838918a921a60c3818104621c3c42088030ffe010c41a86fd10760cec19f818510c2025c04c81cb03e608741e483a9001a002401d83850df610346208c1b036a218e7948a309083200c19d818703020cfc0c28047008a2d5c41d86fd16d62d8c41e83c9012e08744208861039607cc0da800d0de600ec7ba83b490c3061c0c2800f007121060228b6316d62dc4289833b0302060c28b833f165e07e41d381d10712251c0848990907b061c0c080988463200c19d818703020cd419f832d0462011c0228b5712fa1bf42508b8116c62df40c38181030a025c04c821d079202443c58f711e2a09f406180ea8463200c0c38181030a1ffc021883510761bf411884a317ca2f7404b80c301d6026410e8a3301d908c6620833b065a0a3c118483b830e060441cc3d5013108c62898505030206141b38230906b2e642518b8890570e1401d481b89462f92401c187030618aa3ffc33b066a0cfc196897d09462d723fdc3a901311c0e0c0818501861c0a3fbc0f70fe31b240ea47ed8302060c25181308fd70b8432747e38a4e182c2b2445b88b60a3a3f0c187030a27cc490801911d1013e13e80ea809b061c0c1804d009e23323eec2a7038d0aae1f88a8484d70aac13547db891e101a3ebc167131603043eac12f0f5b130c0aa479d87360dfa058c2a108ea03e47d280b08ec7020c18281648e5b0a9412281bb03f11c7615086048c6b123c202451587861c72233c47f08ee0e02221c3d507590e2e1b98a7113ea131406b42ff8a763e1a160c6a1004108d614581c88467) (ReplayFast.packedGroup 6 0x1c607489130302048c07d818711aa0cd4286833f030a15042ae898f00320a7405986b503ca075c0c7820314f20ebc10d8b5500e200e209ec181030e23540c1893300a60d2c4d840e98a2e0cfc07440fb8302061c46a8517067e0fa41f389b9135e03a62ab8f9a815f01240c0818300fe24cc25881770d36199c3e38743009206040c1807f126612c44848503066a143405780b18b3e173c2c2832e815f06040c18933066a14343f589bd0b9e16c421389b280ff01fc28683350c9a01fc281896e80ff060c024810d0a2e0cfc03f858d12d901fe024810d030601fc4a781871196134c4848505066a14341968579082203a42e48597122211d407d84af12e2173c2cf871d0f4e29bc3b1407f815e0124269810d121214140c183350a1a0cfc1968579082217242cb80e9122211d407d84af12e2173c2cf80b10e3a294c3d3807f02c903ee024890908ea0a840c38183021a232c1f4867509a605dc19a850d0d361ec4302859f0b9e191a074c181030a0be409180f08163060c19a850d095e12ac4b889690b5e173a057c1870306012408688cb1212060418f830702b20c141808149129e257c4dd82f912da24441f480b100321b244a240498092145c19f80fb030a012449280e9158611d415081d5030625ac0c388ed030226dc19d8177066a143419f824107d202bc1a082730b9e164c0ad813f05b20b7409e814114d628ac7de85b9002e00644ff819b0c362edc0fd415b830a24940c388ed030226dc0c1830702b20c141808149016229045418343002e006439689fe827f056c1f4824102a20c9409f8c7f01ed056e120815a815f090423a82a105c202bc0adc15d02b60c941db8c7f0d8102be17084bb07d2090423a82a102a213ec0ac8699015e04ec11f40e983aa01240c28925030625ac0c388ed030226dc2818513067605dc19a850d047203a414e8295053227fc5418a6b0ab20be4560814907d2136c13685cf0ace15b41a085c9155612ec239858084db0614492818312d606044db81770b3e16d42d98ab7068212d42378a1883ab012428b833f0cea03ee2c68ac081d30124136823901d20614492818312d6061c4768181136e140c0bb83350a1a0c944e08c7f1f7e07544ff80190d762adc07d85cf06820ae625d858483ab0124136823901d2140c0ea426d830226dc0c183070602052417c8a828473060c024896b030226dc19a850d05b20b84535865d068107560c28925030625ac0c388ed030226dc2898177064a270463f8fbf03aa2aac2b680fb156e11bc06480f683ab31fc1db847305f503ee2cf85b1068212ec32740e9830e23b411e824113fe156456040498a06061c0c081770306189411c810b05a6236c02484f309ee13d4237846b08e611d44e789d11386275407d81230292075413680e9047a09044c9846d13a509b62898181053a0a644c989a50b6a15b20eac513067606043e987c90cbe17242b3859f0b6209b2091c505065a176c2bc40fb8302060c17b82fd13520be40a44049830208e4085818711b60b4c312833b02ee060c19a81d51326006411e829d057205244dd89d30cea0fa416782f713520be44ea854500923ef405980c70d6a26947c881e50c12048c2cf8a9c80930a7411e80190302060c19a833f0092014409d84b701f6086c365818f0412048a167c29d047a006419282d1076e0b3a15cc625053a061c0c0810b11b608f400c82d302ee145c19f866f05fa0b44192813b076e02cc1f485a283ab060411c810b030e236c312850302ee060c19a850d0572075418e829505420a644d489d5134a15644e983e905f205242ee85c90bc6274426a865f0fa21a6c336865d8b66173a2eec1810306042c17c8149030e236c1f482d30a2605dc2e388df0cda275c322859f1906193c3e3865d0d350be6282832d0bba15e20eac239021606040c181d505f20bdc17e899d13520524364c6c90b77141419685ba8d9306ec282833b066a143419f832d04e6173c1a181f30af217ac37045bb8af22a6c20841d58472042c0c3818111b6145c19f81d50482168e2c689d284db193c4eb41d58472042c0c081d5134a18940bb82b905a603a43a987c9066a14342d185cf0b3e16ec4e784b5084d07560bb823902160ae416981d50d921894063826d01f5109e06484268b4708e40858503030219b42c289d688db145c19f855b1f350bee00d83e701f60b3e09d80b28573060433a867313a615644ea426d830208e4085818711b6189419a85170a1a0cfc00d89c304da19d433889d308da275a136c2390c4a031c16981770fed08e6312833b030e06040bb8183066a143419f893911a20bec11c89830b9e167c15c85b30b6225644bd82cf0532032c2378b2b05a225242ac897f04820754364871101f609b400b801b031e28b44bb42d1803208f43f880fa8573143419a81830472260c13985cf0b26060449c82fb0c4a145c19f89810b463e6c4bf8a770f660b4416782b9129625642dc8525152625242a28c3295270cec19f819b03e606f410247b38306061c468824108ea0a84339859f0a0a05dc19680e90f662a5a53bc1830472260c28683350c9b29dc13946078b2619222d1c50d066a09cc2e785930c920d0e282832d0e1e15e211cc181030624e417d818711a2189428b82d5068626043038541047211d4150867103060cec0bb833501d2)) (q (ReplayFast.packedGroup 6 0x21ea33ec1c9054a071233cc52d0a5238a2336c34713e5199e0608ddc8cbb072c4e445f9891617e2072c34712ce039418e4659860a193e399874f096919360608e3c8c4b03046f2461b8182378a2b6c3cb14610ed638f851f0452043c52289ad08e10bc637486b910f1024e114815a80d3072c01c400b8a5a002a033ce8b03a239da005c06700d2002c04982f10a520ed40618f00876b0eb41e480c31db209942b68ef885e30ebc1d683c9010e001c74f8345081a0d1c1af838514623c6c50181398ad63aca049c3ad05e2024c67683af198614a40438cd504ca0eb41e48347000e147c09c805714061dc413e8f1b1e9e072430d840d0769186e6728ca71996073c51a41398ad6339c1a28cf080cf14b400583af09160eb41e4861b0c4a14a409c8ee11e0e0e240e98e2f1462098c033413982720eb41e482f11c4e02841c481d30d491896676813919550ed61da835e8c37186c518872f18ba101475784231bed186e66183890b7714a475344f78dd213da2b6c1d3071215b2034c00b0786001c1d783ad05e20fc405e82790666049403444db851a071a033c0670e510bc600384db00f201dc17885ba80170304005460584ce034a094c3a90252026226dc007075e049403b400b8016001c52883c3075e137c30284db0c13066c1ed44db94a20f0c1d784df000e136a302c0071522161226dc495081a136c03283a31241130e00288f10e9e1012005c3c3016a001c1d784c3001517ae0cd83af0bcb12741ed45dd83a6134617d84d082233cbc06a81110809130e26180768273108c1d7848b080a1d1435e8f4f000e09a409c45db822203522ddcfa700e616ea034cfa700d216ee26183ae8b73084c10145b7886a0a522d9c45907010d461a88065079a0eb22d7c3b1075a137425f84a88b470f4c1a8407580ea1d0403d45858306061c03a4581810e1dc22b7c2eb0dfd15b60ca81a1834228c22b0cf6908050efe399836e86a30efc1a844db877e0eb41f884da8ab3148428f85588abb0b9c7d345598892119c20b4557848a07ea2a8c3b1128e1a52263c4c71b0e098c6dd4031832a00c437244118632104228dc6e90d7213ea288c26509f5140e373870b09f706540e589cb1e2513e63a2874f1e9e13de35c887a89eb062439e86e9039a1de424686f889e715ac6ec44db8d1e01e226ac497075d134e1cb844f070113463738194898f09946dc44bb897a13141d744b79eea240425ac37107921da2255c1cd0ef206d4246c207005d11ce1e4826c866f12841a28337076111be7a787050cad0e6e1cd838088db11841c0442785921922212c2f90e790ff67b8896307cf210478a43b79e9e3d1443c438f8bfa17da1c5c62d0b55086610c89cc86a30f140324343895201221a0c2bd091e2832197c9ef07610c9624583b3075d04e606a861f02721c4a02bc18d00ad0c7e1a486ec824705fc091431d831a1a22183c1891e990c160c689f28477077411d43038a620e2a17ec38f13890bee0c48f2e83370fac0cd41778b2a05da17cc34713210b8611388e485bb283c33e42db932e28ba16cc52906a10b4e11087c483ef14b43df407f8a6601fa038c53300e107d60fb833903e90b461d0886e859f11d438e41a581860692157c52b12590a7618c857885330bc451942958a7a0e0a136c5350f39095629e8380848311ec33c423f87fa095211ec4c90a2108e629889f4841324ac21f851a83cb0fc405d41d785e6131c13941d58a7a14920cdc5090a1e0fb41b0835f0a5a10ca0bbc42d082e001c1b1416588461bea0aec9730ddd056e29d828d039105261298551122d04fe28f83bd06c204f61f683ac824708f400c829d0cb208240eb41139eae06da07dcf5b0d7a19fa074c53b0a49031e32386450b2e290a059c6c30f9102c65ae80a3167502be257862d092501fe293860b0abd01c6293860b0ac101260c0818302662fbc0c081850a0a0cb402480710af217a42f580f080e3140c19a850d14f231e2024c503066a143402485cf12de143419a85cf0b75012603f8183009201c408b81870302044c46389bb12760fa41208675030a241428181770b3e02bc49f84af05aa193c3e3869b08de11ac23a8935126e24f42da8123125e052414c84f8815f0cd428682730b2602bc2dc8524815f012403881170226060c0c0892f030a24142d7893501962f2a03fc04900e2045c0c18181022606144828505066a143419684cf09a224dc0a48579082217b42f285e91262149432385cf0b6e16e449a892f0196095c5dc4071830e060428b833f00fe235403883e90b1a26e2038c517067e16340248181030601fc49980710292044441b86f513723cbc508407180922424038891108ea0a840598181030601fc49984b10a0614140bb83350a1a0cb4057869b0f621f1c2bc85c901621812057c04900e224440c0818300fe24cc2588909099e12344da84750302060c4998505066a14341968579082217242f485e50c8e14942e785b90b3e16dc4d0871d1366031c21240718166060403f8049030603ec03880af099e13444da8123029102ce0c0807f03060cd428b850d067e19d43378671137205244de8f9b0686173a038c18100fe060c49980491212140c289833b08de11ac23989b3136a26bc091814901d2244c09e80710ade15f415785e30b6226844d3832f05b6031c14c83030da9) (ReplayFast.packedGroup 6 0x105a4d0c523075e106420d84c5132711dc2a848f3871223ca25ec4bd08ee1374032461593260d8a244c615091203bc0768313051d26764a3871b0761265e4f783c104b20ec24c9c36513de10624c7c1cb0061260e1b1836108ee296a49bc3c306c1062e0c58043126d26063798a7e92ff13b41ed4427884e1b0a234c53908d114261f6850892f70d1c797431d86920c722d1c34714c108ee19c823a82ef14b40bb40a9801e02a20fbc59503ed134e29a84d2873714d41cd446d8a7211b21a8c351093e168a1a8c5a309320d42166c011059925de1fc895c92e30f241d541a38a56068a38fc5370e3d25be0f7800d03591f461ea83828b07160c3e8496d81a2055c07a80f092d30f2451247ab8e5e1ccc7a28f710f55077e21f81de8fa33c6c78b8a310fa206d208cc119080d196621f86588e3f1c7c1148471148a080416381e3130d1c4e21f82830e26193a3a3c20b0e92077451c821112d10c7e043831e8aff1c4c39945618a8e15fa0efc56108061d1c3a78f170d722584130825703bd158621f856112c925ae1fa858c92d30b8401649638aca1636129858c92bf03046ef494f887e100a478c43f050623c236fc43f0dbd068e29b81a28c973d143dd825d0c9618da074c59101d1252e2b58ef6929310fc3ed4427884e188a4a2c56b1ce51a5678b8f4f0d2924fe12880bc850b139c142493d87aa1b0a3dfc7bf04051f460e589e887cf0f9c4b241b38fa2259415b8203040a081c10e81931ee606ca3e8c7070e0a3c5c7a787d103651ee62b587b890d315ac43445838b0615fa49dc0c11c8924e61418a7e926f3c8c53f493381822fba498c0c11ce124b62b58eca831b1bb40c68f2e925315ac7194925818239321a1c32d0a1a0cd41658342806f14e406080368683099c1a049178a723e1a489c44f06f919de154867692231ba427d48f1880623b6480829691cb030472c48db818237a2434cf530f4227c2284c5090a020fcc25483aa8b9b1184434426b8e9209aa197c83b07aa0cbc22145bf842e06ba1fec18b07f9075e2e181d70b7d09ae1058a0103ba28e40e381ad04860c44135802c83bf17340db41a39252077c0d681a3035523561358026861f0c3c2bc42cd859a085c2c2486f85060a5a35dc18b0d7500de01b815b10de10e427683168c97192c13085c491a3030c70848cb8182030c72d48c784ce3a5a43cc7050cd21d7a437c439006e02540ad43198632282a434c2930bf500de1468461006e11b241bc2b7147900de0e3803701e11fde2b58f048fe3099c02b46b5808e1ad2347c1d30d81062602381891e5e1a3a1ecc45d07b20e0a3f5c0871e61001604380048fa7129c1d74695839e1a523e8c48d0325109e53d84a7084d00a62b580288f931bcc0db47c78a3e1eca3e2c5a3093a125c1a847bf84020adc50945a38762168c1d7477990761de23d9c3d51076298a3d8c3b10f620eb23cec51f0f391ec61d486c713de0a523d3c44d07011e7625d8a5c8ef3110c1ea86c7065e0a523b8c0c31d111da60618ed88ec7108c202457d855215f22ddc18d0b751ad60c686b48ec3030c6fe475384ca0bc23a2c0c31be51d0e0618e1e8e23030c388474181863be2396c0c31d3d0afe74f80c51c8902ce05982be8e5314c469c471d808a34e2389cf710d7221a2072c52d1d5d002e06185310016039474f46c9808e348a005c0c301ca3b6400586c90e260114314471381ca1c460608e688c53098c0c483470c511bfe0618d108d9f1b0437186e51e2e3d1451d88410cad002e061800a8d93039470f46b59e5e1b2234ec52d0a523c1a005c0e500163582346c52d1e01199629685291df518a679786b481f7087404b40e581f6039430040fb81ca382c00580e50a5a35347708347084603ec07281e48c0314c474644c380863632249c2691dc103ee022818904d203ea0f2c0c11ca905360a682e713f5044612881e481f300e4300803e81cb14c407c84930c5203e40888df70a5a030407280451c8903960c683470a42147c17c8f21189a03943cc8f171e8a10d421f886904fa3abc2118267098616a41c78e46852f1bcc3858868822303e4290851f0a5a37dc757842304ce0a5c060866502223d6c1a0870b0f2e1af412e8f130ebe16ac2d48745056e09f432585fd0806101421a848b0bee191c75b46659c760ed46c6429784ce108c0c683470086130c0028c4d01ca1d3c3cc8f45087e10ec20285ab0b52097478980af052e0bdc34e87608c5303e40058d388b77011c26144f9818239aa258c24f1f35124e29885ba870f3d4412e417d8182342207cc0f9031a002c1a3852d02fa0e1c131811108463cbc0228d6e82232404354818d068e04421c3c18d00160d1c79780451a2505f629686890dfd03e60c7852d00561894131818d068e13dc34484f90f321cf435480c10e22108c202840301a603542d585a9091610dc21d817d096219c431482a1075e124c1aa834d0ec21a3453686cf0cca0e1c07c47118a5a39ba37fc6c91c5d1bd6125821a8ddf1ac4045400b8a620d9c1e1800a8ddb1c2c12e46d589420ec2365ca070d810ff61fe873c8d93099435a46c3894e0ec2360c26303291aee0238f308d6b1b9c38588788d4b1b8c3728f171e8a28ec420825c8d370d1c50e451d810e147234cc1cf0dce1bcc34ac193091a28ea347c2630a3e140a344c70b0dce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42414780f103fa2f545da80a906860a0c59b83790a6a02645e281f9045e2e140e8821f13c107f61a481090a5a10d4003833b030e060419f832d030a02a41a1837706f214d41b1809903f2107411784030e9e1ae40fe82318aaa09720fec26104c6248c5ed83051715042633481b6810706040c280eb02122ef402680750676060419a818504fa04542c880ed086a17bc2f180b1036e1b841388bff04c6020c20e852d0b85045628985050302061423180ec82171b344c04109809a01d40c0818506b603ac076827d086a0422058c181030602c2084c53d0302060c1a180b1825e04c415b85f8810706040c280eb01da09f421a8722809b01d4289833b066a1434219827501062ef40268baf016222cc1a4833b030e06040c1833f030a001c05486f70a62054c0738b37076606bc0fc82070c321bf45ac8721170902c65e88335067609d40c3818103060cfc0c28bb104ca02a459b80b1000e039c5e281fb03a626344a1819502120ae437340e787263042058c185030e02a459b8bd104ca06041ad80eb01da14f413e82410062072c0e98bc50726079a026cbd103020614060835b01d603b429e863304fa10d41208bd511662ec41328f130e0e29a43808bc500620e4c294804c8107020c058826304ce135c60440b1818201d40c08183030a03ac076827d086a3c4c3858901080e122c0984083866a0cec13a850d0a2610cc03a818701062f945f982670846239c0c38183030a20ec5c480a90c5602c2041c075030e060c073826304ce30246258083027618645bc408384ce098c604850d0a2610cc0c3818103060cfc196810b119e24d441d8619174a2de404180a312a22d343a4822e821b00143a7410b866a0cec13a850d0a2610cc0c3818103060cfc0c280cb1186241400a86f701ae14c40a989c1035e042c48783a91076242c0428ba4821714f40c281830302241408b8909080207f448686030011039e19a833b04ea143428984330692061c0c08183067e06140698423189602a45a680e7120e2324497801900360ee44aa8393138207ec37b810b022e04540c6410b8306256400083a90b6e0c72073c187030604ec3158b7881a706040c18957134604340858a0c80eb0cec0c3818103060cd419f81851882034c073827d01d6001c0608be9036e2f0433480a918b609d45a282670dfa2e641578b6d00ea186412f8230855f061c0c180a302762322073cbc1030a061c0548b4501a618cc19d818103060cd419f832d01ce03b421a82af0cd206dc7b1897d0dfa2e64004812f0086028c00a82b7180209c451e82630fd21b3438546698a5a14f47d142af98be14f4289833b18b6159c3a687070e0a29a47a7870118aa0e4c29482af0aca30040e58a3481cf034c29e80c101ce0d0e2968fa3036f14141a140e781a618cc62f85130676060c19a850d030a316c21982750ace1d3413387050cd206dc073877318aa17fc3af895b0192247a0dbc183030a06da069c513067606040c183350a1a0cb40c2835b1836001c0608be91782275c62f828f050603c442480d318b610cc13a8267036f299c48e80c912a5034e60d8283030a061c0548b4506760cfc2968363083a034c0e581f103f206dc29a86f11e8a28f415e86e118c5034e3f088d31e261c1c3858f170d5206dc00f80d291a7098413189d49093306c0c2818701522d1419d8181067e0e4c4e0837318aa02640e888d31732212437980470d99275e0c2818706b602a45a28bc1000e306c19d8181067e11b42308393138203c462a827d11a61bc47a2874d1e26316c13082630a5a27560d68c008b0b03045f480070b09018e0c38185001e00e401d83a500c50efe00283be905703045f4800700160bfc2c2c1870302306c4158b99107a025c1e4821d0db6274c000804500922db40fe85849057087c02383cb0db6274a319c181030a18ca031c33b030e0cfc0c281cb03f220ac03146db8302061478d8f1706e23c5421a86da918b007c00e88c4923728c4002873291c70cec19a800715dd1afe0c381851236238c00c89e483ab144c28b81d50d7d08c60c3818304611afe29b83a684bf0cd419f825e810f021c35f44b9810e12e215cc087057123ce04388f290d3021c4344425810e1092384c0870e111a6e043869a8cdb021c336497b810e25ea0b2c08702c91bee04386fa8053021c014436b810e0daa4e9c0871e4119fe043867e93a3021c79d49cf810e313239ec0870e79272e0438f528eeb021c3ba4999810e280a4b3c08712cd046e043811a8e43021c39048d78a0a0cb417f85788113061c0c080888d9b021c797408993321b34470808911ad1b360c381810d99271615b804892df14ac4b749c3849607e24e0c395072607e2176c4c50865079e2948564808314c400a81e705da01024dec1c7048a07224ddc47d0906105a05fc251017d0c4e18980ee8f831f0421949b98b2a17123e4c531035507fe10b81fe8d7f12e43e446b78cd61afa176c24d03550b7e176815485730d24797423788461adc7ad420d884628d430f8f5b01aa16ac11b82df041a3e3c15c434188460d0231cc0910cb618e24dbc1cd14520652474c8e9080926d652e83da82a700540a949938976264a4d9c3ef13d918e631c87bb0f0926c67cc84a8935f12a425f83ac935b08bc121820293532a0450549a78b2a10624d2c595085a) (ReplayFast.packedGroup 6 0x99470444938cd2098c24946699c16099471746598a46105a319c0ed01e6120c12f457982ce03b2277c00b0a490c6e277831b012615e2315c56b111d061621f800b000e1c1c3858f1b1202061230ccb0114a210744b446158c0632f46628267193d180e3018cd704d2328a301c26504c632b22fcc3eb073a0d822f7c4e506c20fac2f140018b2a10b420b80010c2917b600088d48bc700044c145df8002264a2dbc0011339154600085508b0b00044d044bd800212f22b6c001132d155600089b486a300041a841a38002068a28bc0010f61144e000879c8a1b00043e2433780020cda282c001138d116e0008a8e8867000454643e3800222521dfc00113dd0c0e000830286ef00044ca4375800229621b7c001130d0db60008a7286d30004538435b8002207a17ec00105f90d0e0008a6285b7000416d433f80022992013c001004d09de000827684b3000412c420f8002083a19dc0010e3501960008064805b00040164335877a0eb2196c00106fa12f41d8431d80d6283a14ec0bb0c5e19ea138c0ed04bf0a9c08242418a5a03a20fec5351ef107e628f837506c107562988a1a836f166c209418d8a6a0db20c3c78d06bd02260038088830b1d54495418382761f620c0c38501ad018e0228062825f011436641098d4219fa069c66d0e6615b202cc48d00b1020e1a38083036900060008c368037278c46e801b1229020e36686f280933c6c4cc40398d161b444e84001800200e438180c30302061404180eb051a09f40248be507fe206c0844049809222cc0694049856e0af402484a118a1034e0838187030628f438586ad01a618ac5de848b0d162daa041c03901860cec0c0832d030a020c07641158d9a1d62084c181030604c2031c347077d0006031800081f70f2c4b340d38306061c3158505066a143419f832d00920b2c10d859b04020a7420c842d11dd020e22d80ea800300e40618181066a0cb40c280eb001209f400a80830e16000402482cb075e166c044c357083100061a380010d99020e7898a3d056e0124250808304c62f6415e8bae81070cec19a833f065a303c15e8bda80eb14dc1b640638072030c3f6404d811a3e0c0da4039809a01d40418089183600e462d83470a260cec0c3818103060cd4286833f065a06142198bc100c6034c5f4861912fa011436682f90e161ccc3a6827d01e2035c21a873a81a700e403a8c5b1782099c02683470302060c060812f02620adc000818c80c700e403a8c5b1782099c19a833b04ea14342898433009a020c0448c1b0302061406980fb018203b4075843504fa018a07dc075009a020c0448c1b0a1a00e42898433066a0cec13a8bc118b6099c0698c0117d203ec0e5886081f7061c0c08a350dc61b9c78b869b01f5034e60080d3168902263fd8089036d034e19d8183067e06140d881cd03e20ee2058c1cd09a101d605880390a260cec19a850d00ea10cc13a8bcb0846099c069893280eb01340418181030a03ac03a81b701da17b413e8435124e00e41a3850d0212000447740758302061403a4109863a1b34245870b106e0122058c03918e102260c08185051a03ac00582fe810701341b3810901060d9c28281870302145c37e83da81070ec40268367030a0604289850508c603c408a80c1001609f4084803909160eb404182b7040a080c0dd88e304bd020e0c381830c560cec19a833f065a28f438586ad1202020c5f4897d0d162f02041c407080a10fc63e842317a900e602683670072030408a80390b2203040c0818501d603b42f783e280eb03ac076843504fa02c201cc04d036e020c0c28181011203c421a80eb03aa14b47d185df0a76001c2c9818700ea00e401d81cb06de07e43998c1b1ee2288407dc1b501f62e620fcc52d06de1d74397834b1e8a31742e1840704c2122c4e2825c80eb14b47d18533000e0d9c289851700ea0e9c3ad836283ab14b47d185330a76001c0c38181030a0e1401d836300ea10740fc8389144a0f2404c81d483f3100c3a78347183e264451280010e6d07561e58b328113020c146827d009a0d1c19d818703060cfc0c28089001e00e401d83a503e600242c28619184624cc5ba81bf852e011415c40898a2e0cfc0448f9b037e020a044c0830a5a06dc2c9804d06ce144c0c381810a2e06fc1d38089107a025c10e83c9051a09f429285ef0ffe0d841d48049056e28f438386db184502260418089037f06dc299870c81130cec041828d067e07e4289804d06ce145c1d38505065a08bc1ed81fd009a0224599838917390226026886b0a2e0d9c28283db067e0cb4041828d045e14b40db870d06760a3419f81f90a260d9c28b83a70bc217bc3ff8363083a09c41b4808907121afc10f8c1e81130cec19f81f9168e2cf410f89e513be293a041c52d036e164c02683670a2614140c381810a2e0cfc0c2846302121ffc0788343010606fc46b81c110c23e6c04b81d506c61074044886b04822d4459982af887e09c61e58a2484830d1c1c48c6b17d619645ce40898a2e0d9c28283db0a26118c0448b99175210fc36b8adb0ae62b7a0fec089171a2ccc5ce81d11412278c2bb8a048213144c282833b03020cb40c284631335020e29b8fa280eb0d1c415404d809a020c06081b7188e01d429c870c80eb311c03a80830182013419d818703020cd419f832d030a)) (q (ReplayFast.packedGroup 6 0xa0c1c78e150c4a147c37186e70dca3c5c4808f450cae0adc15e8e33040a08741ef83e50916101c21a88cd19550f9629685210c8e0f9430b83ae871f0994290851f08461b0437386e512021a1c47487930b520e3c498446785e2119c29484f90d1a389c1a082650ebe0c1433f87990d7a3d3c10642f18a52062417887408d1b011c3af42f185e21a32233c34903121a341a485290e820bc60e786cf0e85062600582f108ce38540c483490a37030c775418980160ed46e080c10312397a233c4670a5a124c28f80d907920cd41e989590a3608743a7878b0f8209541a68391075e01944978495006e256c78280911e05256e296834912b63c340148f0e8f830cd41e9837308151ad6227806488cf030429683b508ce361471786b51bc91e5e28f8395119a102e3cb840a88cf0d243a1440b8a3e001c1af825508ce102c25d87c092c71b14545837e92b71d8c3c9848b086a0ebc1a6825492b3098c28f81c9038a09f44c74797889e0f04032475f8a52002c77787c71ba10bc6700852d0a52098c3cb8ec71d8a030c761875f1d920bc406c88d70e9e0ebc245876292af235c1d7479780163afa3afc4230ebe1e5c3cc80c10d52240435c85651c9925561a486cd0d11254e14181129233073c48c438784c60e1c360468d81861a323aac7550405254602189ce923324643604943843a0b6a1c7c435071d246617d86e68227044c3b348e98dca3d1437386a90846159647480d481b3147c06c455f8aca25ac2af48e183a22882462c9630abd006e00d88c511c2006448c491b86720cc410d87b70405194624a80648c5b099448d40b38c5a02cc328493f848a06ec0f84937851a03ca49ac19b0f05246e0e98194898313042e746db81861b6a43cc347123501261a38048907b085443c4837884620f20d3c339034d0cb61ea832c86db003c1b647bb8a521eea3f0c0c5106d1ec621687b084d7003c13545f98b361f822bcc0c10af117de009893686df0a941b7419f85d2067a1ecc53907b110961a384248b1b17dc27385f2806b0fec01a893e821b0d2408643f5800e079e29a85f880ff0d8429983f500fe182c280858d03cd233e00383f7813e026422683f713b9231e23d80648eaf0c34165447587f602e2226c8cf13cd0e361de82dc859f113403240f788ea03da150c8c71da60e3474340f7854203dc16746918d221d5a1fbc3f706c1231e463826304ca385a463c8c71be124561a482b9142d0c3e273830e8d4312741d8467b8cf624543504933897e1374032492f89be125c1e6806481ef3dfc07b4049879615ac024837086db0e8c06b848300750da619f83bd07820db41b483b0924f12841d546398ad618e248fc00708060e0220dc5990835247629e81c491e70d1c47946458406191426487268bf30e4c2fc40018a5a000248ac1cd03a637fa487cea104ce3a22486c1d30cd105d607880ef018205d233dcca90cf6327a0d4c9bf035118ee6f98e2104ca381a0cfc63b033d09de24e8276834700540d1490b877a019241dca51126e2c041f6883a92130ad4077490786921602482c42d134d23e61a3851c866b0f3419a48e788a6238e215806491bb011401c48d787820ef41e982fd0a721e9c032468580ee1a1403c48d58a5e165421686f701ae16f4242827681cf005407348d38a3e148c2e148cf87da0fec04c43f586c601fc1fa85049193122c37d48c3879e0eb22fcc52907020dfc2fc852908050226296842d0b2a0d74044836282ab1d644c582e702a922fe0e58152912b002c00441c18a4614840e381ad038a07040d54891845a08d2377c04301461bbc4e9488f808a0d1c01c473982ae1ce218dc56b0a390a4e18d829290f30844540802c8bc7091419c832b06ed100e27285e284db14a4007839b0eee1b741368477098a13942fc806484d714c4135410d821a100a435c0f110c3055c08e484988be0f4c1be483d84ce21e44b0483b8a0a0d2c24e83ae844b08940e14181883a060241bc4a307860ef41e0842900ca04c42f0c4ed130904c609b813105ce132a1bac2a90bc2154c31f41c183820dd2415c53d038d02de12880b68f9f200c3a441a18712068439a46938d261f3a40fc6c704aa0fac181481b862e03ca05fc097017e027a3ffc221050e00b23fdc4a714bd1fb624f816b02611f8625084188fb30f0c1d747cd869201144e747c9856207c23e2c6dd072a23e2123c24701751eee1c9877b0ee6134c27283cd0a0a01941e0835c8f6f0b2c18582008f6314b42ca87cc8d970a0c365479d86be0d74003852108311dae20984150a421eda3aec5291122158c159876b0ee50dbe184836e8eb70b942c7c2c70059156e129855b0b1d13661d08c1087cb0bcc52443dd89c605d20bcc17907ba021426c83e48eb322fc7e2431d87ee0c7222ac59908aa106a3aac2e3061600b231bcf4518ba1eec12e84050b4e18da2f6c0150a7a07140e381530f920dd618885ec834f08441ba81a68e931b0c25382c9018d1cee58084bd110d1cde1d68723841e0eba38dc3c3067d1c0e1a38049125502fe1f880be89870114261470182de059c370c095040a287c16546db8b0a251c22c83d507a6105425d85548daf0fb403246bf82ce03aa356c1cd03a20a0c755406780ce07340e98eb88d4337b40e88df48cf7073c6504313862605d2334c66904c609a476e46699c52) (ReplayFast.packedGroup 6 0x15422a5c7f50b4a16843f488eb100913561e084d48a270d941df8362873f0e7c03244f986920d1c25fc44d1dd51296003800b06c511be205842b124e1b5c1b04467913222742d0889a833f067c226c0c3066d02263d8856d0111108629680131075067e0cf841f868e0d24775419f883e27ac0cf83790e19067e23b847b08f2164c29680d70b7a0ec40cf82050212080a20fc45f081b101c205c3c11215101e1d6892f075d0fd6245897087cf0eb41d783cd06750f962a085ff094a22f2028c3e500a2014c42d43e5904a015440b413d827a0d7216fc8b10196032444582df10650ee609d8818872f110c25f8160871f0f5442483bd0d6a0df218fc31f0eca1c0a0d2c1a508b2148c1c142d78a6a25e416b8380869b128c2c2433b89361942198c93307610c5602180471a110c06357874e85e3243430142ed83a2152a16bc39700c907660ec81db00590aee33a86710ce62c8a158c36305da0d82157c4fd04e612743244223897611fc0324027844608ac01387548413011c67c419989ca0262036c06d1a9906162b58d7280db1ca41048c8f055e35140cc82b7030a09940e681950dc63c5c2948d6900da28ea157c20903320adc0c2851f0e52063c1018205040e090c5238719066209f40e3852903f508260058b4e833306643828f4f030a002c39482650a5206546b481d3169e323a0ccc185033209720dfc00d036b002c004419984ce344a0c2c52d1add05e62a783150705048e21f864e823b002c0b141138dce1bcc255410d80260f1c1af410985e6291a068c2a5127d02f652883cf04ed023e237862c80c7002c22d40398016001c01c85f707861c8c5284039800e044c08480bd0016023c1c2810d083a0d941d98123084606640688c031a6e3a2c022813b083e10841a4806310f2273c33f84010d061a9c01c811d00b60aec0bc40d1817a0424089808f021a10740918423033214dc1d28007027e002c1b283c1074201942998385030a34f4022887901a20f246d58171089906161a4843f030a24ac32780630e5e34bc6988c5d132204644b241999d2634cc0cc8e970a66154c4698e9904c21f347a289611d0d048e05e8df1011e0e140898df50a6614dc6f68def071e37e42bf892a821b044c1a48109017a048c7498d33033214cc0868e9905060ee2091c08f070a044c1048113021206d429985371a7a3a0c0228122836b044c0848d371d56011429d8e7d02470be42d1874f14ad03461e58878811f044c1a48109017a002c003836106c60ecc20e81bf1b4e023c7498d33033214cc74c818b05063a1a047c04706920ac415781b5180634dc7558951027604bc1e5853b0d02274c33f80d101aa1bcc73e86b10d4e29fc510821f011a023c02f830105ae048a0dac047000e14cc29b8d3d1d06254409d812f043e0f2c340887901a21bcc0da80f50396007c01f8cc685630abc6fa85331bf106fe003800b06c610740898109017a0ac4178834d0a660cec74c8283037e34ca1dcc12f052d0cee003800b06c6107415882f1069a14cc089813f02120ee419d88f11a790cee20e8349008a0be44e7874f0d02253c2028f5b0916099c1d8833b1d690ee6089800700160d8c20e838f07720f24512843f1bf10ee61d8848b11da10121c7c2831bf10d3669b8df50212011405e8e9302261074003813f06920be44e7874f0d0210147ad848b04ce0ec4754833b87ae1412178cea70a6e39fa158c113021202f4745810d8a663a1c747843f1a620114086411382261dc213bc00b160217dc52884bb08fe08de1eb80648227044c0618e9d0a6e39ea0ccce930a6e39e2089c0bd0226030c74841138212002c1a381990506044c14b8f75046e04bc69a42378bee29441c2861c8227044c0cc89c9039608dc0848523017a002c003813f04ee0d941b18b01078215b4209848b0942126c03283a11bea3ab469b82bd111d09de003813f03620a0c0838523085a1034214842b07620ebc19d88ef07860d2c29f87bf123625743ca4199833208de29980c31d39044e1a3810900161bcc08981990a663a740978d3716020f0c20683ae8333030c7514113821202f43788f4512ca0af414185c9036214fc3788f450de63dd41a38745025e1d340898385074228c41e483b1075a294413b8d3e8227002c003851506c634d42168d3a82130afc05e80c11c7e390c29985371c8e38ec21f864f030a3dc432680e585060f9a05ec3f51d4d002e05e85311bee14c405e800b1d2a03943e38da681cb02f429880e502121cb4211860104ce0d242dd4109817a14c449d40bd8016044c05e8ed080470424011419187860d7a0c4c3910f4d02f63e381131b7202f408985291db614b40898ee102263aec08981cf043e28ec3758f4f146a382a06cc2b10fb902f628f80c3000e24d41da82db044206240838199017a14c4296802b0a52044c06c83d30a260bc41a68391075e122c342892f0322246c0fd8105071e3b7470486691dae08dc6a5438f8926382c1dc81d319a90bc606c83d3081609520ccc51f072a23341bf84e50f2d06260f28113822606c40c441138a5a14a400581131d8e3c1c77981cf033233b41ca846d1c5e1b2c78641998a5a002c77985291e0e1f1c6ea88e10dd61bc47a78f4510f638ba089c2f108ce062413281130332081c438825d0e0e3c5c0178a3a8227002c0e7811304fa))) (q (q (ReplayFast.packedGroup 6 0x14a40f183610026091213ac04d047a07dc12c83ac84e7001c005836084e301341a2425b8e6e0d8211ec495075d07f636e851f1199067e02683ac82ff10a41c884a50ab20d72068c27101e502fe29188d301a216f2054c00f0f9502161f9837c809b013405f80a9010a0d2c1be411788520cea06bc16109c60fda064c23d04e60bbc3a54085815202fc026837d072a032c27f84cd077a0d240fe858907860ec406484e109c6127453a82dd1072035c0cf81170b92372412d808504ea1fca042c66f06920d1c0bf8085114e228c1f484b308ca110208bc349022e0562042c085071d096e3fc88a5010a20fa08bc25b022e229a12dc25b04eb15cc3fe425b810a045c42141599b9e196c6e6411786923c0c2b988a50ba2172c44689f71151035e1a488ad108a201c0428dc881970bf41be40c989360bf41bd84a50cb102a61e083bd0786013405f8347083e261436a80cb029e0ec453a849b067610a40ac82b704060a1416c80c9150e20cc05488c11162121c08b80d704b6222a088c00b0a4903261a380c91062189c77b40c9868e0b6408882a90c4e15bc13a88af055a032440742d99c36377c15e8e0485530d1c0888627115e0334444415988521b544c2834702b2217440b885910be1edc2b78857022e14b44dc415988520ec424d86d5130a0a140ac82e505960cac18683090436035c24380f082b3056441142858a5a23542ca85c504b7246c4ba4159913222741a3811710fe15bc015827514fa0ab4233880d0192385a08bc0cd0b4e385a068c2ef04e5032e103804d083e1b544c283c3068e0d6c10187b705ce15bc6ac83471da2385472f8e950276098c40e404d87860b641eb84ed09d613fc26684fd009a0ea405f8349068e0efc098814f04b635546de8e111cb604ec4098833105220b40ac81171046034431083ab05d2173c19085c9050a17442e385b11042207441389f70552032c3bb810510110c861a483470769034609d8813105a045c411883306920d1c776865b01a20cc212dc0bf0752013416c84fd07860efc2768131029e0f5c27584ff068e0b7c511841b04b60d5472f8347064235621aac3471c290c86190813b066220cc1aa8828877f01341a483470a350ed622386930cbd0eae09d88291066190419885970b260d5614285d111be2082198c13b0692204c419882d106205642484321868e370216fc42d0b2a104a16cc04d075202fc1a4834708163bac21480c3082904466ae813b1cc901361d486db009902a616f8810809b0f4c05f804d05fa0952026c3d308160f541e9834907d602fc1e182fd0ee62a2c02680b9000629f405481111b920d2467380a31ac104463fe87ef0a862002054c3491df101365a784a50906194c08880a880070f24001834905b2371c6af8ec119ca3a7410f80a3039a013216cc349017207d46738dc91d86358405181d10fbd0b3e1a48f04850b20a441985cb105d092610f8f42833f0c8445b40bf877a0f0405f8259077e0ec2086c3c3018a04c205fc0bf06aa0d5c20184bd076103461748272817f067c08683b1067611ec1e0824901a201d405f424984920cec2a8424980ea11ec2b489ed12ba08020cfc10d06920d1c0cf877b1dd5067e1e0810d01ae0cc41a483471dd611f423d807503220d2436382cf0ca60a142c4819f1dfe339474e8efd1d82196c0e68852821b0434272840b08f601d41a483471dd60de42bf8963033e3be2086c3c109ca0194224847b094a01d41d4858505b202fe08683470402092405f410d868e12c405fc19f1ddd01d605f807509ca0434225840a821b02fc03a84e5021a0ed41d5847906760eba1dac47711c50eae11c835d124214a40fa810d00ea139405f80d1076a0f6a086c075017e06441f683eb04720eac3ce835d021a248425185291236155c12243ab80ea0fac05f8409075d01d61d5847908ee01d425283ad06b20022122c3770402287c195821a80eb02fc1d5850f08f211dc1d8840f0946035c0c885130e76003c292807503ea06f448d88f506ed01d61d58477017e143c23c83b10a26103c251873b001e035c0c88075123607c4195824506ed0eae1d683bd06610c86460857311550346224845308160344229844908160f341b988e706761e72068c33506760eaa05fc19106920d1c190845708be3bb41b4834706923a4426a8e5b1196059c7b18b4f017e091406887c901d513560e58349068e3b3470882bd070d117e190844f08be0f5420583ac88af0c841b48457017a3d8a22bc2290402287c37a4321883e0644227846108be102c22b8321050a02dc1a483e59e06196c78240b78692372477c83e50a5a1b74673845d016e3584051880688bb018c7b143e586923c0c1f28f008643118429a83210f761db222bc2530ab61e7c47b858a869b03141a6438f8ae6210a187c79f0f520eb20cfc19f116a22842a38850833f067c4258543109d067e2a48545113d064627c819f09aa06442cd845308ae1284477830f0f85064626a84f9066a154c27c84d5065e117419a82cf033e15b42bf847908ee12945a7838f002606421c7c34901720e3c1a48efb1b8e357c67280a30a950e3e78185ff1e010cbe221832f071d117627c84d50ada0cd42bf8589116a117403284e509ce22a42b988bc88bb113c27c42cf88ba0b3a2bfc535072614a4462456d866a11ec2a9c06509ba) (ReplayFast.packedGroup 6 0xaac1598f4512210e3e15986e905563d1428843838a0a16f21bfc9ad040901ee10f807a86f708fc37641df874a077a1b9cc5d0f1a192a1b5cc5d059d0d5611f86f286a709ac13d402384f61a5415440038006008a1a4c00312310d1e00189508663000c26843218006177218fc00311b90c6e001831a8633000c3774317800618aa08ac003022904be001812e810f000c0434313800612e2188c00307f9062e001818a8613000c434430780061aea182c0030fe10c0e001870885f7000c1824029800600a2177c00314290bae001836a85d3000c17d42e78006274a172c0030cfd0b5e00189d0859f000c4e742b380061cf2155c00313950aa60018580854b000c3ba42858006147213dc00313310016001800484ef000c390427580060eea08dc003023509c600186d884d71e042c1425f883a1bea128c00f119a0e542f7837e8163000c0584247800613d211fc0030d9908c6001830682ff07340bf422381d613a40774037806e00220fcc81f047107de29d85f30b1a10440ad41f5887e0c7a0f8c16f012d078e35286c083bf003c01f80ff05610756372821d1e8a08c20ddc39308d9067e00a853103031eac00a853103be0604495419180060a0c08a86cd04c21bcc32e8922830710d41cd417f80060f820afc5990a56057a0bcc53b09dd015e00180568217000c08541598a5e0b320a7c3a3073d0536241847f007504de2cd842d085216dc47740e189ba231a05cc4ff020902de23d860d091101ee00186f880eb1f5409b4055862603b2028c3130c6501362cc84190bbe106a01ac38910c60f7a015c0030fd5007e0018637139500662f8857d0bf5000e028834706923bac0268443066a007c001845d0171000e02683ad0056007c00c804d00f60d240288773006a000c29e8a2f137a095418c839104ee07ec15985f507ca02da01ac0191056000e13b802b0ee6007c19a805108ba000a015c01f0032013419a834900a200ac03a845d06e60c0c41580030ac615fc4d9895d056a219c3f2801b10aa0154646401f809a003c3e281fd03f201d40a7814a8033013400f807b00a20064167401f801e06d436e4019806a01ec028801f0a7a053422e8179017200640dd85ed02fe27b42b180e10cee0562070c34901c2201c32d8f0282ff06ec2f6853d02f20d2412a82950ee60e4436989f702b203843fc88010ffa201c3ef85450b963bf20acc3490322339442988bb0a8a22f2070c34902fe028c6e3815901c236920bfc3491aca357c69a865b01c3074c4294019803e14f40a6845d017200d403d817906920144015867d003221f43f282550ee621b40ac8191014618fc6b285cb10ed007e026833f006a007c188822f06720a3a00fc05100560d2400c81830a3e14d422d833503ea02e442387e5047e05fc0518d4303a2357a00cc03500f60d24028802b00ea11742a780e1108e21f440581910032007c3f2847510c9064632d8ce8806b14e41468035033e052c13b818308ba179c028804d075a063419a8002830700d40cf82770296014402681911172060c18883ad045e0cd4001821300f106460288013029a1dcc0018382830700d401587e5033e211c13b814b0692014402688b902fe007400c886510160e4412f417f999633940e78cc0806b01340a78075054a00d412881fd047207c20a7c45d029a091c31781d50a3105361e6878282931184079407b809a0eb41e6807b0322014402686f703fa1dcc22e800304aa0e44203407b809a1f4c0c883ad079a0f4c111807b062e01340fe82730c6501ee0288191009a1f4c1d684bb079a0f4c015822310ca0ebc497848110ee1174015834905ae155403d8d5f1cce053c1dc8e1c80f700ac2a1854910e60524423405180a201340bf4053866608ba028c04d075e12541d680510a5a10b40fb825906b9014602683af092a29541d6834700a60804101855d00f60aac72f8d591c2a01440c1407b802601ea029c271009a29541a38207067e3a547798ef71cbe3854134861f0dca3d14768802f857a0972015c04d068e08740f1826b04ee00ac00982751d2a3bcc70a8d5904d2080428c8a55029a09ec3f4881d00a62202015c1e304d609c413b802f009a0d1c4498e951de63854134802b110a15dc2ba88831352222a13ac26b009a14b4216827506b909ee175827b0672086a11bc3cf046d09de026833e84d7078c20f41a384721bdc13581a304a711fc1d3424f84ee3d8a0f1c04d02fe078a11fcdaf192e07446e341e383c6087448e804d0692110c6e4821f1d85078e4a1819e82ff05fc1f3419f809a01d40fe8773067e07d2017c04d005e156c139823904a601d40f1858b095a1f240f882a501dd00be0f1804d005e004c0078015047e093c1a98285033e0b9411e82a904b2126c3b542e586920d1c66e8e911d7a0d1c1a48d55043a01340e683af109a1f7c50f80530f5a2052154c24f07f2013411e806507421b12142c2e5049f013412783ad07de0a141c085890a520d7425e83ae850b14d42c4424f849e1e7c0cf424f809a093c294835d005e001c19c8587083e10b42158429022e01942c284550ace2312127c04d055100be026828506c214a42c5824f005d0a1614282e587261b12142c04d050a0fe420f8117075d078e10e804d03c6071429b82a995160eb2142c3650a521b120f1c04d0ab608e4129821d0b16)) (q (ReplayFast.packedGroup 6 0x646c88043000a0efc729852909e2048c72c40518032014403c808c814303045a7408f89a600f2046c08d011e00f426983911a12349423681cf0d9634aa047c08d011e00f426983911af2365c23681cf0d963672047c08d00860b7c1df803d09a6113c1c883e1070102366908d9300860b7c0d983bf1cc639843878e5c80a301e400c8e4f0032364468f804300a20ec41d783d30816134c1df8e5280a30cd424b849d00ca113c1c8837d07020ea428f835d03fa09cc241805080f303043e984a7026205a4311843d02121d2200ec043000900661ff801903e60072036c38905d901a61418310803b00ec0348d39003a01b401d808f0b2e20d4022823f052e09f417c864f00f2011411f86f31bee330c088884107bd01e613e8435008a0b3c3408079011a37d2047c01d00da046401d8eb0811b03bc09d811101ea095c0674069803a00ec69c8019169e002c036803b008a0be411f864f052e37dc13e8045059e1a04007813b022201a412b8410803b006401d80b11d290066047836700da00ec0d8801d041e094c00983c314a21c341d783c9091626ac7ac8435011a36ac2cb8018811b011c17d8186803b023c01d8da700760ed416b86b30796032c10f8879011a072c1c280a1003a1e3c6614111827610d417286bd111e046c200896c811f01b401d8111020e086474a850d00c62d3c04743e588162622088c03b076a0ae474a833505be0ff414b829d022236ac236839105fa101a088c2df05ae1acc01d821f0196072c0a583e507d2165c29c811087d300241f285970a7214940c48359080d0f9669e8cc70d5a028c3bd83c901190ed6022804719ed01a616b866b00be016c10380a10402273410e83e3010603f4034439991f20e5e4808f75087e12d21b0c3b31e550d1629a87b280f300e4277406d9d1a00ee226806d03e6113401d806c80330ebc24e83db0a1e0fc400c8079150218f41098896807700ec1b38013078617ac528424f8bb61d8a0f9c01314a2066c127418790f21d3c1c2818680db00ec0f9839706c20d9c0d8806d1ac212842cd8337068a022427783c1027e0f9429f406d873201b42268d6487330a0c3df820707320cdc39286fe87331c94688439783e600ec1b08119072e344c13181e31ad10e5e29484f11ae1046608c82de83c7073c0f14119824610fc141886f0d7228f4480811886c307cc6a6426d8692352a0f9c03b008a09b40f983bf1db206cc16f86651e0613c477c41f380760114167868105ae1b4400282b9077e0d8476d82970c9e09f421a81f31c4d0d86022800502460ae41b0852909e21c2c373887b1c610d8629484f11dc509b619b800b04d90d56141811484db3cf413643499aa21c3c6a7432f90de3dd4480814884f319b4091426d8942166c1a2813f0e7d07ce131813b1eb6033c20080f510d506ce11f870b04ca0ed432b406d80da13c20a4c94f0eca24aa09fc4c5094204da08ec4e711dd023e287850700260f0c7d382788077117404780b10076023c01ec3fd081900ee047803b0292134c08e813f0a723e1c01e804500d904fe09f8045190e33ec68281cd036504fe1df8db705be374a08ec04707d20d546754103808a340201ec3bf0572044c64c403b811e02c404783fd081a023c0d8850f07320a74136800f007600f408185e303e5032e02383488163058424e839707aa110c19780ca811f04fc04780b1023a002c7b1411d88063e1c1f740b1827e0d84058800b0e1a2d3c77781cf1da20fac13281950dc61b9478b8f450cae0adc102821d07be3382058c361027e3e1c7d18ed107d63bbc0e789531de9023e1b0813f07f2116c38683f7023a02c41f48db3192a09940478841136d02c66df8ecf19be011c13280b087f30d841fc840887d7356c1f58ef087ef370c1f48ef086c30fdc107c013078629441d78529041e0d821fbc3f70b2e20d21fbc14908320fda208c76f01a904fe09f8411083301146ac44118812052429983f6881f1c94652436b86d61012204c3bf1ddd0fe6022804719f90fde15c8ed110de3bd209fc3f90a3e0fdc09f8403817a058a1fcc3f71dde0fa46e043f78a66174c1f7ced119c2073477a86cb1c2905260a4844d097e14d429c825307de0fe41fb43fd87a61a821fcc1cf1e061b2c70f43f79abe3bf41f9c04505bd0fbe76b83eb1a91094e28f845a827f14545808013027e094a16fc23f10dd022604482de87cb23bc2f48412829305241f283f31dd61ecc7c3879107de0fdc1fc8dcb19fe099402280b104da325a1fcc04706aa08fc379893904da33a21fbcdb5008e09b41aa8cd087e714a40a443ef89a614320a4c3e51dd61ecc0a48f8707de371c6e68db5039e1b2c6c043ef9f0e14942c9821f07de28ec3798047047d0fbe77e8ed71df60a0c49c8f570ecd05263d981491b910fae02283be8293011c10f8149023a0fac51d82e90de50fae0238ce506ab07341a4c3551441052610f8047001614840a48a3b0de60c4c6a483491a21052602387b3020e3b5c085827d05063bf42e6814887d3011c1df43e5947e002c19b43e19cba14e473643bf847e1a621ddc87b1bc509d615583bb04e90c1614183048123087c04843b78552098c1db82aa87773d1443a41f78b2207da1dcc0d903f50ed614f830283ef182c0fb436f821e08a4522847106de08021d5c265073f0ba4281439b84c6) (ReplayFast.packedGroup 6 0x304261802a8067002c0038367017a036c060891b00660f3c38083d713620ebc53a840b007214fc277859d0a0a12941d1863f05ba170401380968073002c003854109b20e8401c84810abd00ce05e80db0182246c09c83b10b5e26bc24584e307f2027c04c822b051e03c4019825f0949036e11484710a32025c04d8127061a1b8202cc0191cfd015e16e80da806b016401a801900ae165c41a805100322d3c223815b197638ec73e8d9f008e23ca0adc53b051a056c1f489bd0772088a02bc0931cfd00d602c80571d4a15ac5a78cc1006a36941e5826b1cf60bb474e85290a6609ca135c15b043a3d8c0958d34806b2d3c6608ea50ad6024c7b18e7b1be603bc1e483cf0e020b7404b821d006a3a7429485330e1e09ac4878707005e097472082b706a503be7b18b4f02d60d8202bc05901de015c5a784471ec605a2113c327066608bc50f41699cfe330c6d38d39043e04ae02180de81db05a4095837e80af03bc02b40d18a5a1644306838280af2d3c7b1822706c20f241e7870107ae0b7404b838d086a18cc07980d101da09f41448507056a009c25483af027229d42e0831100ad0e3610e82271ec62d3c3278a251eb21ae420e848b075e246c53a840b004e114407980ed04fa0ad478989db0b820c2a1b0c3b10b5e26bc27f84e301a1089e7b18b4f02ce27f40b583c9079e0f5c16e809707c60a244cf843508a20f947ac416b875a0e3406d40ef81de03fe0498b4f0a760a340ad822301b2041427f8a870a1503be07f8b4f04820a347b18227086a24dc077816b056a2a1c2fa422787960dc44b3872f0086317469d87931a1503fe0498b4f048236b46d4828d02b615ac1138d7b084603fc1e48a0b144a10d448485f481ff23241d8405980b203fa1a9cf6306a5016600c80591d0611b473d405988622d3c7b18475198234d46f9804502760b5c33583611b4a0f2c051805901bd0d86022822908e21c7c10082b71d3a081c1b083f488eb3ac421f864f0e3a0012028c05100f110c67b180791c8906e60dc83d7086103fe07f8f6308523a9420dc41b1a6910a62148eb71bf2112469e4429887e193c00280451a7e066624782bd0dbd03fe07f8e411d463a940cc8e7b01d60a0c0728da50f4a10a44f8419981423d8c69a8199008636940dc846f82ce118e1e7846283330c6c75240ff81fe0664722446d872e21bc73f41999ec60662231c2dd0df906661b38eb11a723acc21f83970332010c32d87a309fe369c2ec827d086106660ae83c91356122c1d7840b02d604c20aec3ad0762127c20540ff800a193c21f8eb081d724e40ae809080df01bc251816702622952037c4a300de2952012c0eb01e603fc012819908c5117e21f845e8863059c4a0899e81bf028c06f82e6885f10bc2188505046e1a820cdc19b03e61792224c2bd0891119e296850f0742184c46241f7851a07da232c43f13e1118606284a3120901fe2998529001e0e94256807f0abe1844158445f8796087c39840918796024218fcdf91c8e0c7c69e4459879627621fac8f307ea0c7a0a4c74f0291115e02282ce88ab006409c44538a5a07d200eceb1087e1864327801d1a711126247831e888f0f2c6d34441825e23e2176c3cb043e00d2041c1d107120be42d180830efe15dc176439f84c60e7a21ec2e90e1621d41814429886a0a9a20bc3e30409021e043894d022902160618459010a0f543e8844306fa148c1a58416854f15e44cf82a711b20a3a20fcd3703a2322220dc0450635103600582cc881300442df405780ae0c2e20482630819014e10082030616014c3db441980860c6a209c04300550f9e0e880ca852b095414a83d305f906960398a22810b2a640038459034a148c1a68585082e126c02a848307ce0cec1d48084880f0b6c2098342834b001c22c89790b663ec41e981a50946101c19d4413843a0f24014441184c600ba206c2671d0110266f682651c0509c615e827086ab06b44e181ae84c30d544e48261117d101e243805488071a9c1724401885211ba059c4af016502fe28f80be87f3002c46743f78016247a0d2c6db03490fbe29a875c827b0ef409e40c989920322086c4a30219069e19981a687d706fc3a3423d878208f20c4c53903110fa629d84da87c3063c00c43d18a6a1d742bf879f0672159a18dc23f06350eee1e8878286f3183c2e1435382ce27f43eb42c1847e1a2209fc26306f501c609f897700e101fe29383a5001e01fa139c21f07960d4a12cc2631c29095e0d98ce283fb18cc20b40e59ee21ae407241e3886a09f407941878982190a03dc1cf00f504fe29987e2823709f439c411984c61592039c59b094204fa00cc019018601ca088c4e506f20f6a039c337003100ee16082e4803300ec00c8e9e807700ec08c84a70fa61b0c03980788077113400c803b023606c40888e68827f0ec41d7813f0782129412c8412823701e408cc03b003202562268e6880e70b24311843d012a01cc099406f9f8a01bc3ac41118fa60f1425382c90c46200c2dc822e80a31f4c3fd80730879006622e80790032391403c801900a204442cb88351bca395413181e31cd5044672a87131ce1014600c80510162397a046c26303c5014603c80510032349a028c079011a014400c811100863662088c23f077e1b9c38583bb047e1c4c29484f10d1237a2046c07900a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac29e80b50136036a06ec2db02d20d0a04dc53d08ba0b6c1a1821d079204ac6b9856b0736026a06dc53d05b60d0c10e83c919e200a42b58cef071e090467640b5801e06d4128403b814600ea02dc29f00b501ae03580b51da101ae027806b01b6002c003844d04b60f0c6e08d591dd6010c4aa8e1481b714f419a8343007a0e441fb406b809e01ac05ac2350079026e689812b1955026602186c880d7370412c8b4f00a201ac72f80470132083c51381b31ab5026604c842119160c846ab406b969e01ac1608ca50642384c29b870d0366385a04cc257064206cc778406b808601140288d9280c315ac1594025804a113400d4025849a006e3bc8099045200941008a1f0012018404d83c900361c7c00e82071ec62d3c10d85e3044a09f40358ed719a20684766406b8e4a387a00dc0990126006c77a802501261c7c02682290402287c004806101360f241b7820704a62d3c10d85e3044a09f403581a119b21c94657406b9dbe1c94715401b803601ac1148201143e0dbc103825304360a8474a85e3044a09f438b8ed0803701ac11480250402287c004806101360f3c23886fd02e20dbc10382b70e3e10845a7850504360ce42f1822512ea09f406e88d30bfa0dd474a80b501b61754096801b0e6a3d3c2bd82a8825b103c66740db8f361e947a786b90e6a28f466740b58e563b3a035c0250e3e013405a843f0452080450f800900c2026c1e48207169e293403540b5887e08a41008a1f0012018404d83cf07921bf40b8836f0842141410d83390bc608944ba827d0466234a035c19305e2065a012c02501b608a450f8201040a084c03582cb06522364170830d016a3e5a035c22904020814093812d0dfa01ac1d7401d803a3a42012c7790049047e287861101970e8446240678a020f5c4f3405987aa037c22e83f8809f013c02c8067001e0e5406f833508ba002401e829d029a129202cc0cb00ce013c02c8da7198614f416d834308ba08741e4812b1a71032e03380b1009d01be042806e809f013402780851d29013e03380cb009e037c08b822700a60cd422e891b148e0a74122814a822f145c1e680ed8a7a0e541fb8b4e81bf1ecc28f811681973a3406f804f019637cc7528cc11b4a390402382bd059e0b5c3418f450cd600bc487805b1a6a14b422d405b808e04ec051868b064a016a034c047057a123c17d82b9059e1d3c385868300d218d2065c04f00ce037c076811f026a117409c8d7b1bda032c086867a82730d0409a82bd091e11241158d2f19ee34ec16f80cb063e1c3c20f4135857a123c16d851708ba08741e48639026a327c6bd812b1a1504d61a082bd091e112418f82411a75047e0278e4481db36b4664816b04aa3a1206fc067009e03361ea87b302c2110c2d7851f135e0df41a58b01069e035a05bc68b0f7a1ee2034c11f019a00ba027c0a1009d019e0268e94809f013c09c8069197a36840dd8e7708ba087c69880430626037c37983c914420574269806680d304e402781bb08ba01a465d8c931912010c16f8cc7087203b44ab406984be15ac11380c108ba002413883c907a603b41d7840b0262235c53a82fd06b20d5c22781570702148c05b8069026a0c6469e40b7816e16f2076c27107a6030419a849901da0ea40328391089e0e04319851f06b904d61d781310996055c09a8319056e0924697427182ba0e44489425f9b5a3a146648255821a11747568d3f11c20c4c37941bb8a7a0d0c1e9833503760ebc24c8065046b0e44227825483770a54227840a82d714f46d68cc908ba0b6c1a18d3f02d308741e4812a8273013c077c3d508ba05aa027c04d1d3632fc0278da301de127c0aa81391a650556009860914a104e602684191b4503be1d783b107660f0c1e48d33008609dc24680de809f013474381391cf2055424c80c101de3d8c0b38353079e08dc4fe82b705ba025c10e83e31eaa04040274155875e0f041e18154827308a41b7847104a611bc2eb4117872a1e1c19a832c821b0cd43bd87bb0376134c1e8404d803a1134026407d88c601f207fc3f105b901a66d08dab1b5235ec1828d9e809b01a4086801d009a030c5a7871501fe111c0b4410d80d2043400e404d818a128c026410d818618c40268009022e0d5c461406980d20d9c00e806f02721c5411a406f8946261452a894707b6178408640698272007412f806900de38f40618f63088234c2034c06f04d601a475b8e471bf209c475a426b818614b42168905134a08f409e849b08960192037c0c500dd097e00e8e7f049b11c4114836f0402287c1a6853705960ca419582e1061a07ec10d80b5816a1bf2125c043122908d6115802a82b708740ad422b876a130c68d41b9887e01220adc7af0a6e08d41bb81c4804b08a450f820108e2009446c8287059600b40b3824d0df900961b785370452287c1008471012600240dc81c30596092c194830d004a07ea00ec01d1d1900d60ab89368067181c322401d806a002c00e803300320bfc73f40338016001c12d83c30272056c005800704b60f0c019415b9a6a0a1409782be806724ec7598df7089234e200ece9f0066016404c800b003a369a04cc0bd0452080428c8a1f012e086c2f1803981c6070a019c00b000e00cc75282bf04b60f0c20d40338016001c019825b078604e401c80c10852104c68d403999ee) (ReplayFast.packedGroup 6 0x39a2082c59709fa127433088ee820708440f481a881f7340464782ed1ad1026604c811081f335c40758d7281ef13fc1eb815c81eb01142124027804e0802074c04300c103861ec853903120eec03240db841e340206cc53103de077a06bced308be3b9a069c20504220b1401640d18a66047a066c085019902ce16a80b2819f13fc06840038476000a05fc01b1cf5009601280028153063c001401b8036000a051c2690419022e1eb80d681131654296842d0112149409e823d067602fc24280e102ed01be15e8964806b1fdc015403189e6010c0c240038062013400180351b7101ae21584a1034a0474200405b808e016a030c00500dd000e00180a1000601840078a9880c3018401880350482041408d8e5080c300d40018031001e002444a806300c201ac17f80631a9a3b84021897b0dce0fa40e58a35125101ae142802b0d36016a030c1051ca900d601a826b00c200d406c844d09e5018600180350152000c007803504d61134004806300c204b201ac06b006a000c14d807909e60edc6c2406b8006015401a8dc9006a000c0188d990206003c44a825b07663614131868900d61a8c3548d011e5604ec10380cf040203d411081bd01f101ae34483b7120213cc38682ff1baa2a146eb4035800600d402ac00f02c60f0c005825a806b00d40508002806b00c401a806112f601543fb828480c3011c021831501b634b202ac005087a099413181231c5e090471840358062000c0078035013210f41318e1e806b2254035812305fe38c41318689087a1a6c0218d2a8007000c01a8db880a315ac7724035806a0154230803500060154018805100c101be399814880c30904030806f0056010c22e8d4907323542037c7f708ba353402180f700de3b6c1e4853708ce0572037c967087e0482030ccd119b606e466c4051826e00d601a806f00a9012626c840a806b000c76c803100aa000c66a8135020e3b9422e80490ad60f2c6a68435087e0a9402180a31dc6079435980350115000e0018d850006034c018805500c2000c028859301a5000e030800308c20152040c04301f5000e09c80610062000c015804302aa03a4040870f029611746b2414b82ae0f2c0ad4081850a010c7ba869f01020532074c04301d21c3c14283b7072e117468b40e98086167c14283b71eea1a7c1cb8081029619e4074415582aa1174646415b82b600a20aac285076e0e5c1208cae800700c40308003008605520abc45d1acd05562b5845d1ae5053622e8d5e829711746b5400380061c3c3fb8005024604862b58f10800710f41318121000a167c091814b00061a74074856b1e15052e00281230ad60904679408183a60e240108081146104e603081378b2600c402a805180a205e4213400385ce3c6c4bd877d0dce000a09ac055025701e43e983c50d86129c10c82c91006173c063406180c201540958dd50ea613cc159406180aa04ac09a826508ba1d4c21e804300c235ca09ac45d1ade010c096c493087904ae3e983c300f1046e29682411cb210fc0918619000a016e0218d1e80ab015472a805b00aa36e202dc05b00aa00c41358241020b3b6413c8ee280b700c402a8cd508ba011c34d82cf05ca1b9c34186a71c163b846a6805b0c3d03de1c4811a80071a3c1c481d312560e242a680f7000500be132802e81b3131c13a40d389e60eda04ac0431a4d015604a80551bca011c022845d19e9015618d8054812b036c02ac03100aa02546c58cb11bd60bec39980470796034c07d88f3070a10d47168537075638dc0bb8e2508b207dc71c409580aa02546ec8043008e117469640958c5200c202ac0551b0a01540188095020a0d9c06c8dc8822336540228cfe820b37242cd84ef066d025602a8d9900aa00c404a853b05820114344839704a6341204ac39f008a041402a870d012a018c681410584c6108c344809b8d52240412740959ec6340a02ac09b012a026c0188047022204ac29185370242030c07d843503fa1ed427183dd00aa0ca44dd81048243329c0908e1c825706cc226870d1c410446096803081b312841d8894707b6044427e8137036d026e01880d9013614ec6f282630d1210f41cb804304a634aa04dcde502560adc1018207073e1a243928043072e09f404d800b1f0e018c695412b9bca098c12e87051e9e098c36081970396081c17081c5038e27343ff40d9808e19b439980d90a7614dc095812d8d361a2206cc12d056e1a6c38586e70cda1ccc023839f09f6099406c8287051a0a2c1018205044200b41798e2f0b261952096c69b0e1619b4399804704ba28f432b826304fa036429d8537025711647158caf02430f2c47940d98136002c17f8fa308b238d204dc1c90446036408284ff08fa206a035c4f7062a0012018c04f00623b440358031013635fc06d8dc4822f030c0b1409b88ba026a076c3c314a20ebc26f81548137026c0188d5881b7098c06d409b8832026a06dc56b04e9026e018806b1c36357402182c08063026c0188db8813700c422e811719aa036c6a6403180d6026c076810d0a7a0cd422e801705b60d0c11083d31bb2101c6eb81890482235c03283af0932246c0fd882b04fa131c01881d31ba103b619a853d068603b464d40dd857a123c3ed80dd1479046e0e9803a81bb046c090403b808600ea06dc53d01b902d62b58cf08137)) (q (ReplayFast.packedGroup 6 0x3532041c49f02da0b140994065846e05cc1f1809e80830cfc1de80c9019e0d6c10a821106d200542978041074e09bc1b1883d005a16d446c85f480bf14140394001802a000404440418b2214bc0d7804106a900fe4fc81ef12de1ddc1d2895d007d012e4fe83e28083183c0eb403f8b6a15a2010c0210422178c0d540218042009e10a81228043009c0d7401f83d623f2008c1b1003e00840088217059a0cf4100851f0095008600f8085004214c400a833f06b601041d9831d040e01a46898cab04ee361200fc71b004238540108e2f06b6084410a8207067e0f041d9801500420194705819f1c62017400f8105024200fc016401f8142379471982bd091e24a400f405d979a2f246898cab04ee36147e280ff1bca0a4402282b905f20b5c14b864f0cd60a0421b843b00ba017c05680ab028605040a84065802a0084032403f81fa00fa032c7430011012e3d9822f137e069a010c71b009600840428531002a0cfc1ad804107660c7410380691ade375413b8cec809700840258065004214c400a833f06b60f041d982070e4e020c043842304ce02bc045811f122e39ac41b8e708117108c13380af1f8a0352043c267084603e448b8d69106e35c2041c0210a62005419f808500820d6c18e806907821c9c10383b31a9a055408f805100db104c6dc4069810a05841ea80b10012022c09489ae80cb00840a6804b8a56040c187852b010a03441f7402180963bcc1ad833f07821c9c10383b30096008406d842300ca3b4413380af00d2047c72f406988460d6c103833f07663b4413380af1cbe14ac081830f01663b44036856b08263702033c1151c9d01966ac804b81b60ffc0108015067e0d6c1e083b3040e012c034811501061c4c0338e7501b214cc65c827700ca366a033c3ff067e0ecc1ad8207022a020c38983c10e4e005429580bb02061ea4059806700860be417280870e66193c353828104fe052421d843700be01740ae817b028e051405380a514fa0aec0a840678a56040c19f87a90166376c299806681070d6c19f83c10e4e081c1d983ff0a56040c72b811f1dd21ea40598dbb01ae09dc03f8cd680d30cfc1e0801501b60ffc6a78139151214cc06c8d7700ce34a403480651a05019e19f835b05320f0400a808280970d6c103833f07660f0400a802101b60ffc211809b022a03ac13387130096032c29980d9196e09dc6cc806580ce0192025c33f07fe005429580bb02061ea4059810100860be41b58733009504062958103067e0d6c1e087a901660a6400a811d0a66020a075c33f07660d6c10381150a56040c1ff8e550f5202cc6dc827701b23352059c35b042a0cfc07b80d3081607b453e83a10ad1026e19f835b05320f0400a83ff1a9a1c4c6b88a890a6635cc1a08d27010703043f6806480430084041833f06b60ecc1038115002a3f14737402181b6020c04d802104ce108c19f835b0766081c05784d71cbd02be47f86b71eb501b66e28043015d008606d80830136135c1ad8211042a0cfc1e0842304ce04b41ff80d5022239ac05981050242102c0168101007e32dc0e88389004201b206ac267084639cc2b582b30556059435c868701d5012e24581490761008634f86a90042012c06a409b8106005419f835b0766081c08a8fc51ca9020e6b780db1a9a099c211833f06b60f0439380f9023e356438980cb067e0f041ad87270846099c07c811f042208540828121081600b41338d691a4e040401f8c8f0106026c036c6f30efa0a141ef857100d9026e211809a807f00540f5814f007d03e60c286fb05660aac35c86871ae603ae1c5825c81b7036c7808d6f06d20cfc1ad80c50766081c08a8e6e81b7053406d8015067e0d6c1d982071ac204547e28e6881b7036c768815f002a0da419f835b05a20ecc1de80c5040e102c19d8ef507620a0c1eb874d0e161a8c6ac831311fe364a06dc137029604dc0af801506d20cfc1ad823d05a20ecc1de80c5040e0cec1d8823701b604547398e7101d6366206dc0f901b5052e0af801506d20cfc11e82d1077a031419d83b1046e36e47718ee502961e24048414d829a3be41b4833f06b60ecc06282071ad20454735414d829a3b640ab8d61067e0d6c1e083b3040e1c9c08a811f1cd1055e13387f7055609ec1428f451e2e097415b8205043a0f7c6b0812f19ce1c445a74137826e00020aac1151ca9047e25387ce822b011420188fe818b031425187e1082902ce17c837b022a0dac3cc82f7016502be2118267025a0b3c1bd811f06d61a0462e86870c0a1e4c2d5846b099e02bc3488444816702cc2d5414d802a2a620a5cd4d025e3952000c5310001034600a80d107260ac2065cd71025a39c2032c52b0176019453e80ca82930f241ed8a3109fe052201ac099006902ee287839d056101060068531066a0e5406f878705620db42418041017505261c282b0825b04b422b413d90921412039c36506c60e8c2054071891e0dca035c1ef00e227e202cc00900b23f140b889b102c1000603980010b3601cc03585f88273356c6b1819f1ae9019e0b88066826f001c19b4135894e262a096c6811eb503fe1f1802d02de025a069c3e301a5025e04f80ff012d034e069820082471d6c20b41218b2e0b1c33181870c91047e1738f1704c104766eb819f1b91046e3ad883d093a00ca088ce71033e) (ReplayFast.packedGroup 6 0x82c00683eb0f96000c23882e10595014e000806f009e014c032804700421fdc15c89290d120142032c065004213ca029c065004213cc2b5807100a6008408b818480a701ec03780650ad600840428107004a013c029820700ce030c023811506060ecc13183af1daa122c0238347027601cc341886080f7009403cc021125901be2b5806e806b009401a804e80e7042c0f1808080df01bc038c02119e101be00780211f8a39ca036c2bd008a04fa032c0210ad63b9402b856b00ca01b402780670182098c0b1816713fa1f5c15b825d0e0a3d3c0cb820704020f8c07e86bf04fa1efa036c025004201b2032c56b004a0084032806d803e3a12032c56b00423b9402b8055004215ac02781851ce601141df81b305be3c240328f0e80cf00844944057816a008601080250e36015a02fc2290339015e013802080870b4c033402785a600541ad833f077a002402182dd004e00e43ad84328073005429882ff06d20ca40ed87510382054c21382a3055a03c40ba829300bd009e169802704521bf40ed80388087077402b83eb02a608a415181e0804301a40218ccd00420b24726806b8e36351402e8e00804301a417a844d1d8638046a28203040e0034298833f00420ecc245849d094e01cc726841d11fe0c04202406980020062033c4330586163a02bc1bf07d60b340014013802611740868011066a019c1ea80df00ae0332033c0671ada01ec683406788263762009c067002624a2033c10d0022073c7844013821a0214033806900221ecc3fb8f090d320efc480803100260f0c1d788fb06bd01a6033810d0f6600441c884f31e120efc018804706a239ca033c53900223c44365805080cb1c3c788405f89fa1274477405d86b60cfc103804987660452021c0190067007c0274021840a090c1d883c30782200c01980c714f61c9c084822f01c2008200fc01f0082024c05440419d7600d601a8621031e11347618e0109ee1a243a787990d5201040958ec71c9a108c0518f510231010621080791a8a04bc7264035925a00d201fc04501b9007e00f818f004a3aea00fc18f004a007c01ac27504c63802016c04305d1007e0c780251d76063c012801f125a1134761401f803e063c01283ff005a24b40098a5103361f62016c18f004a24b46a280791c9a38040978688803f063c0128ebb08ba063c012801f005a109c0588db11c9a011c1608e00805b063c012892c803f063c01285230f6614840c78251125a3e8c095808f0616007c0168d8f00863472016c0450411007e0c7823f06621a2433d4011809e00060088159002214bc000809d006a007c000801108d238c41418d130316361416f802d127a01146f24035803e382a000c03f002214bc0068035003e000470f8e0b1c2a0604718403f803e004400a833f06b600041d982070422085470f8e0b00ba385201ac01f002214bc0d88591006a01ac7058e151c4e09ac010805f1c3e361471989290796087c0508de5007a1cbc378878514621584510403d857a01c201ac01f002206c43878e151c4e32ac17680211b0900b622180cd0192022a00fc035005a007c01e80110a5e005419a809d067e0d6c16e83b3040e01a408a803f0506062c7e28d98807f33bc13b8dd6806b007c008852f002a0cd404e833f010e0b740348d691a02323c1f38fc51a4d00b6033801f807a00440d8801f000200d40168011067e03241ad82070766005401f80411cbe022c77a8dc100860642020c8ff0d563d1477a806f1ded00fe19f835b040e0ecc08a84d7022100d61ad8211067e00542978fa30a7e240c08d8048805b0044000801f002a00f42978d591ac20cbc6b8401f802206c42c8833f06b620d41d983bd040e0a64010803f003e026c02f8115005a32dc72f82ed1b3100b665a82771b2d007e01f833f077a0d6c0d880110042164414c82150422081c1d98001106a005401e80410192007c067802d0816020c01a81151ce636642b5824a807f06c400880210b2220d46ac803f01f6017e1ad821504220cfc1de80150a5e007c41e875b0c860abc02f403f867e00442c8883506b635641de81b100420a6410a8211002a061402080c9003e033c016840b01060a14680869b1a4d00861ad821504220cfc1e083bd0b2220d400a80210082032400f80cf005a0194205403d807e00442978015066a01b41fe803d0a0a1a5a036c0110a5e027419a8015067e0b74034805100da353204ec3350f0e0e5409e4087831a039c2d6857e80cf11a4008403f810e004400a833f06b6240c1e08211042a00b4024803f093a200a01fc01106b60cfc14c82150422021c00a8903005a01240418207076600fc04e80671a8d02760088001002a1c3c297809d022a394472c80e91b2101261de850500910276008859f069233ec6a4845f1aa500fe1ad821504220054481802d067e0f041de83e3007e081418e830d013a0f5c11b850509b1021e768835b040e0cfc1d98011000200540d880870a7e1c3402880c91a9a3b6408a809f011601b204fc4531cb1022e1ad8215067e0ef407b80d30a0a102c1378a7d0b81021e1ad8207067e0a641de83b30022022c010808701370b2436184a712fe04ca010c591067e0ef400a852f085e0084137837881170d6c10a8211040e0cfc14c83bd0766004400a81b10192033c2058041003e00b4041808782aa))) (q (q (ReplayFast.packedGroup 6 0x3200ec00907c237ac00483e100723c5c0188f4f095632c402a8d1900e6008400dcd8b068a386a008c00f00160024000804f1c3a004438780090002381c31d80528023003c0048001009e00247118e0705060f84712800101020c5c1848ca71b0210d402a8d11000e0fcc6f0400f80120004027826b1532003c00d80111959006e0048001009e021454c800f003a0f8402f806512e63d143d08011003632bc00483e119620004651802f050632744f88435000d00760058599106a389a00dccaf194a32c40488c90802300ac004400b80220026004871b006500260058009003600b47ba80851d7e012c726401b8016008a001c003007d00660018074802f000c098401580062d3a009c00313f9003600180f280130024761800b800622cc01240098012000c1ff88b30035002675d8003116600d2003c025054d0016014884105d5000e0618007000a002405f80030182392c3b0835b067e018c10383b3022a350a004c0030082001e0618007000a03040008009003a002c0418de08017030c002800700020074004806300d2002c4688eed00da3552005c063000a002c01086fe8017020c004c0050ed1001e00280c30182018c00380990031001e061800b000e02c402c4005800a1c6c004804e800b00240278005040e0d6a002c00d000a000c6a28005000600240278e0100920cfa006c0050029002600f8005800a000400480c30016001c0348059009e004c0f380c100a21ae400680170822361200bc001009e35e40468d96801b00240168051000a0004003804f00c6079c06082fb06263494046817c800b0024061800b000e01a402c8063018201446dc805b00090026004801f001a013400480170006002c166802380863512004c00d00020134004800d002e018c04183e10e26008468c82bd00de002c01080651a2e00f468a4009802e0034004806300423432004c3e10012122c24783af078600846a9400980e201ec010803900d63c6c20e84a5070a28c41e48a51001209b200bc00d002a00040278057002a030400b866711b6014c00482650c361c3c6f34017802a002400b80230182030c015808300fe32ca011c08311c9005e06080831ca500560018924801b000c060800d1c92257c7278001010638fa006c003001a00046fd835b042e01746a0400d809e01dc76880831afe02f40218d0e8007030c00d8007002e009c00680370a7a00542f683850396008c02280c30036000c060806100fa021c0238d6119ce00ec6e440879ae6376401d8cf080fb32ac6c2803b1a25018666a8db900763532023c2bd091e011c6eb80b71a01003601380170186006c006800b1dee3bac70a8ed1059a11246ac40458186103400d40238186006c001800b0452043c44880e303b201f420482e303fd005e061801b00060034060800b1cbe32dc29e80150bda0e140e582cd1a4e00ec6cc807d01c6043a006c0c3003603041b38027008a011c00684711b310036061801b002e0d6c10a800300460cfc16987e706d20304005800705960c3419488d9001a03c405c8086808b030c1b3802700460224061801b0182011c1ad833f040e0ecc0228d61022a387a022c0451a9a340404981991ae101160058007008a04546c28061012638c2044c0c3004e0d9c011801b01820d6c19f8207076639cc71981151ae500f62c8803c804f030c00d871b004d000e00580890005008e00d82530016001c1e185f70346008c28483ed024a221a044c1dd14950046004801080f7001c005807a810f26c451b40478a620b3400c8047012901de023801880470f1c03b83fb047100260048022807b002401e408380120eda040c00902fd01ee00481f480f30024483407380120c1a038c00902c901be004823080d7002437d406780120bba032c0090555017e00482a480af00241cc4053801209d2028c0090565010e02280188073002413d403180120aa2016c009050900ae00482468043002407a4019801200aa00ac08503f2006a006c22d03e1002600a800d004a002401c8042802f143c280840b067d005600680250012010c0ed805e801b00240068015059204d200ac00d003200240588ebf1c9a005400f804c802b0064035400d8032003400f804f0e360d6c19f8d45040e0ecc13b8db08013006449680250042251400680170a62005419f835b059a0ecc18e8207030a09dc27986fd08e2049c0044021820e00640068017125a0094298833f06b60b341d98207042a0c740c2827709e611c43ab86fc80330084000801900a10086018800d004200b40e680010032014c0448e6f1e1e0af41c38e2e80a7003401081cd04ca26dc0ea8194806300340108113006200b47ba804b930a29541e48371086a0312018c02d010a000400c894a805b00c400680210226000400c80170fee00b44a282b9008e13cc066894a805b000400c8031001a005c01680ef129500b60008019001a008408984f3064600b40c24031801a0084089800100320d9c3fb8053047e12dc21a8945009603b4018404b818206c4006801708ba059c4cf82a7012e0a240254053801a0084089800100321fdc15c869b008a13cc0f981848043000422a400d801a008401282cd037e015a006c00d0043014c03c400d8042006c02b800383ba06fc1f5800d035a000c151822903850086029802100f624b402b81dd037e) (ReplayFast.packedGroup 3 0x146578de91c1a01540018d16800b001c00480391e3601943d08c5d00ce3dec0068535068a0d0c1e480050052123c10f8d78801b0034247894905b21ee2003c00900723c5c03287a100ce25cc02880070026383c38989390035001e0168009000232bc02a8d17062636241a280071c3210d425b40138012004c0728ca2802700240098017050635f410f8091005211cc702401788ca29fc18481831afd004e02a81670026006415b82eb0916005c1d7401f8012000402783e1001638b47158e0900ca00e41418f451e2e28f453f8309057a360c21a80071bc500366f48ddf087e11941b8827d07920ec42d789af09c6)) (q (ReplayFast.packedGroup 2 0x20c01880391e9e3c5c255801519a9000e008800f00160024000804f00060014704807900723d3c78b84ab00fe328a002c0090002013c01580030016001438780090056000400a861500a5001600a8ca88007004400780090002013c00f800907c2019c018806500721b447a78f4518ba3c5c2558007003a) (ReplayFast.packedGroup 0 0x12000c000804f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28763 : (runProg 6 (evenMask 217) (s28763,get4 s28763 0) p28763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h54 h55 h57 h67 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28763 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4039,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5369,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2084,Z6374,Z2084,Z2084⟩,⟨Z3073,(R (R (R Z7222 u54 54) u74 74) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z304,Z4435,Z304,Z304⟩,⟨Z1371,Z5652,Z1371,Z1371⟩,⟨(R u112 Z2280 112),Z6708,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,Z7498,Z3319,Z3319⟩⟩,⟨⟨(R u75 Z601 75),Z4902,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1578 32),Z5835,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R (R Z6896 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3531,(R (R Z7824 u54 54) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5184,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6098,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7046 u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4143,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1175 85),Z5413,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2143,Z6428,Z2143,Z2143⟩,⟨Z3105,(R Z7275 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z353,Z4579,Z353,Z353⟩,⟨(R u32 Z1432 32),Z5703,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2338 101),(R Z6751 u74 74),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3351,Z7549,Z3351,Z3351⟩⟩,⟨⟨(R Z644 u9 9),Z4992,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1633 32),Z5868,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2508 113),Z6937,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨Z923,Z5236,Z923,Z923⟩,⟨(R u98 Z1858 98),(R (R Z6150 u54 54) u118 118),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2958,(R Z7084 u89 89),Z2958,Z2958⟩,Z3855⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4237,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),Z5537,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2210,Z6574,Z2210,Z2210⟩,⟨(R Z3152 u117 117),Z7404,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4731,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u85 Z1500 85),Z5743,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2377 112),Z6799,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3417,Z7612,Z3417,Z3417⟩⟩,⟨⟨Z679,Z5072,Z679,Z679⟩,⟨(R u96 Z1656 96),(R Z5988 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2628,Z6962,Z2628,Z2628⟩,Z3675⟩,⟨⟨Z980,Z5269,Z980,Z980⟩,⟨(R u101 (R u98 Z1955 98) 101),(R Z6206 u74 74),(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,⟨Z2995,(R (R Z7140 u54 54) u118 118),Z2995,Z2995⟩,Z3874⟩⟩,⟨⟨⟨Z284,Z4369,Z284,Z284⟩,⟨Z1307,Z5584,Z1307,Z1307⟩,⟨(R u75 Z2235 75),Z6648,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3249,Z7458,Z3249,Z3249⟩⟩,⟨⟨(R u75 Z548 75),Z4816,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1535 32),Z5783,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2430 112),(R (R Z6851 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z746 u11 11),Z5132,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6048,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2676,(R (R Z7017 u54 54) u118 118),Z2676,Z2676⟩,Z3741⟩,⟨⟨Z1023,Z5328,Z1023,Z1023⟩,⟨(R u48 Z2044 48),(R Z6306 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3034,(R Z7195 u74 74),Z3034,Z3034⟩,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4051,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R Z1116 u21 21),Z5378,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2110,Z6390,Z2110,Z2110⟩,⟨Z3078,(R (R Z7242 u74 74) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z320,Z4463,Z320,Z320⟩,⟨(R u75 Z1396 75),Z5669,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2287 112),Z6717,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,(R Z7515 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z620,Z4910,Z620,Z620⟩,⟨(R u96 Z1599 96),Z5849,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z6902 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3559,(R (R Z7836 u54 54) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5191,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z6110,Z1828,Z1828⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7051 u74 74),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3824⟩⟩,⟨⟨⟨Z180,Z4167,Z180,Z180⟩,⟨(R u85 Z1186 85),Z5453,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z2164 98),Z6444,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3113,(R Z7280 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z359,Z4639,Z359,Z359⟩,⟨(R u96 Z1446 96),Z5707,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2344,(R Z6758 u74 74),Z2344,Z2344⟩,⟨Z3375,Z7554,Z3375,Z3375⟩⟩,⟨⟨Z657,Z5053,Z657,Z657⟩,⟨(R u96 Z1644 96),Z5872,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6943,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3642⟩,⟨⟨(R Z931 u81 81),Z5253,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u101 Z1899 101),Z6162,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7092,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3859⟩⟩,⟨⟨⟨Z247,Z4267,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5547,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2217,(R (R Z6584 u54 54) u118 118),Z2217,Z2217⟩,⟨(R Z3157 u117 117),Z7414,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z472,Z4755,Z472,Z472⟩,⟨(R u85 Z1512 85),Z5747,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2388 112),Z6805,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,(R (R Z7625 u54 54) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z695,Z5083,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2648,(R Z6985 u89 89),Z2648,Z2648⟩,Z3701⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5288,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1977,(R (R (R Z6213 u54 54) u74 74) u118 118),Z1977,Z1977⟩,⟨Z2999,(R (R Z7153 u54 54) u118 118),Z2999,Z2999⟩,Z3879⟩⟩,⟨⟨⟨Z288,Z4389,Z288,Z288⟩,⟨Z1327,Z5597,Z1327,Z1327⟩,⟨(R u48 Z2248 48),Z6664,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3261 u119 119),(R (R Z7469 u54 54) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u75 Z557 75),Z4839,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1549 96),Z5788,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2434 112),Z6867,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3496,(R Z7731 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u75 Z762 75),Z5141,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1770,(R Z6060 u89 89),Z1770,Z1770⟩,⟨Z2680,(R (R Z7022 u54 54) u118 118),Z2680,Z2680⟩,Z3760⟩,⟨⟨Z1028,Z5336,Z1028,Z1028⟩,⟨(R u48 Z2050 48),Z6322,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3042,(R Z7200 u74 74),Z3042,Z3042⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1122 85),Z5393,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2128,Z6400,Z2128,Z2128⟩,⟨Z3086,(R Z7258 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z334,Z4503,Z334,Z334⟩,⟨Z1413,Z5684,Z1413,Z1413⟩,⟨(R Z2316 u37 37),(R Z6731 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3327,Z7532,Z3327,Z3327⟩⟩,⟨⟨Z627,Z4926,Z627,Z627⟩,⟨(R u96 Z1603 96),Z5857,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R Z6910 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,(R (R Z7848 u54 54) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R Z905 u50 50),Z5198,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u98 Z1846 98),(R Z6126 u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2921 113),(R Z7071 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3830⟩⟩,⟨⟨⟨Z184,Z4183,Z184,Z184⟩,⟨(R u32 Z1203 32),Z5505,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z2179 98),(R Z6508 u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3120,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3120,Z3120⟩⟩,⟨⟨Z378,Z4671,Z378,Z378⟩,⟨(R u96 Z1456 96),Z5726,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),(R Z6763 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3384,(R (R Z7559 u54 54) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R Z666 u69 69),Z5061,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1648 96),Z5956,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6948 u89 89),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3649⟩,⟨⟨Z936,Z5259,Z936,Z936⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6178 u74 74),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2984,(R (R Z7102 u54 54) u118 118),Z2984,Z2984⟩,Z3863⟩⟩,⟨⟨⟨Z261,Z4303,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5563,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u75 Z2225 75),Z6598,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3182 u54 54),(R Z7437 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4763,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z5760,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R Z6832 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3445,(R (R (R Z7700 u54 54) u89 89) u118 118),Z3445,Z3445⟩⟩,⟨⟨(R Z720 u74 74),Z5108,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 Z1752 98),Z6022,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2661,(R Z6990 u89 89),Z2661,Z2661⟩,Z3708⟩,⟨⟨Z999,Z5298,Z999,Z999⟩,⟨Z2010,(R Z6222 u74 74),Z2010,Z2010⟩,⟨Z3018,(R (R Z7158 u54 54) u118 118),Z3018,Z3018⟩,Z3885⟩⟩,⟨⟨⟨Z292,Z4405,Z292,Z292⟩,⟨(R (R Z1354 u74 74) u89 89),Z5634,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z6678 u54 54) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7481 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4859,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1559 96),Z5815,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2456 48),(R (R Z6877 u54 54) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3503,Z7784,Z3503,Z3503⟩⟩,⟨⟨(R u75 Z768 75),Z5146,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6078,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u55 Z2791 55),(R (R Z7029 u54 54) u118 118),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3765⟩,⟨⟨Z1036,Z5351,Z1036,Z1036⟩,⟨(R u112 Z2065 112),(R (R Z6332 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3046,(R Z7206 u74 74),Z3046,Z3046⟩,Z4017⟩⟩⟩,⟨⟨⟨⟨Z158,Z4135,Z158,Z158⟩,⟨(R u85 Z1129 85),Z5404,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2134 u97 97),Z6416,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3100,(R Z7263 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4527,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),Z5699,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2330 101),Z6742,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3335,Z7537,Z3335,Z3335⟩⟩,⟨⟨Z638,Z4969,Z638,Z638⟩,⟨(R u96 Z1607 96),Z5862,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),(R Z6916 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3613⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5225,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1853,Z6142,Z1853,Z1853⟩,⟨(R u113 Z2933 113),(R (R Z7077 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3849⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4213,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1215 32),Z5513,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2192,(R (R (R Z6516 u54 54) u89 89) u118 118),Z2192,Z2192⟩,⟨(R Z3131 u57 57),(R Z7292 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z401,Z4717,Z401,Z401⟩,⟨Z1472,Z5737,Z1472,Z1472⟩,⟨(R u48 Z2363 48),Z6790,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R Z7582 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z671,Z5068,Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z5964 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2615 113),(R (R Z6954 u54 54) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3656⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5264,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z6190 u74 74) u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2990,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2990,Z2990⟩,Z3869⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4327,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1275 u9 9),Z5574,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u75 Z2230 75),(R (R Z6636 u54 54) u118 118),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3210 u118 118),(R Z7442 u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u75 Z541 75),Z4778,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1531 32),Z5767,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2410 48),(R Z6837 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z738,Z5122,Z738,Z738⟩,⟨(R u98 Z1757 98),(R Z6034 u74 74),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2672,(R (R Z7004 u54 54) u118 118),Z2672,Z2672⟩,Z3719⟩,⟨⟨Z1016,Z5306,Z1016,Z1016⟩,⟨Z2021,(R Z6230 u74 74),Z2021,Z2021⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7166 u54 54) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3979⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4413,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5647,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6686 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7492,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z590 u11 11),Z4880,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1574 32),Z5826,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2467 48),Z6888,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3512,(R (R Z7818 u54 54) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5164,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1808,Z6090,Z1808,Z1808⟩,⟨(R u55 Z2801 55),(R Z7038 u74 74),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3773⟩,⟨⟨Z1040,Z5362,Z1040,Z1040⟩,⟨(R u112 Z2073 112),Z6348,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3050,(R Z7213 u74 74),Z3050,Z3050⟩,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4041,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5370,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6379,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3074,(R Z7224 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z308,Z4439,Z308,Z308⟩,⟨Z1375,Z5658,Z1375,Z1375⟩,⟨(R u112 Z2281 112),Z6710,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,Z7499,Z3320,Z3320⟩⟩,⟨⟨Z611,Z4903,Z611,Z611⟩,⟨(R u32 Z1579 32),Z5836,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2475 112),Z6898,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3533,(R (R Z7825 u54 54) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5185,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6100,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2840,(R Z7047 u74 74),Z2840,Z2840⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4147,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1177 85),Z5414,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2146,(R (R Z6430 u54 54) u118 118),Z2146,Z2146⟩,⟨Z3107,(R Z7276 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z354,Z4623,Z354,Z354⟩,⟨(R u96 Z1440 96),Z5704,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u101 Z2339 101),(R (R Z6753 u74 74) u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3357,Z7550,Z3357,Z3357⟩⟩,⟨⟨Z650,Z5001,Z650,Z650⟩,⟨(R u32 Z1636 32),Z5869,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2512 113),Z6939,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩,⟨⟨Z924,Z5240,Z924,Z924⟩,⟨(R u98 Z1859 98),(R (R Z6152 u54 54) u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2959,Z7086,Z2959,Z2959⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4239,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1229 96),Z5540,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2212 u11 11),Z6576,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3153 u117 117),Z7405,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4733,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u85 Z1501 85),Z5744,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2378 112),(R (R Z6801 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3418,(R (R Z7613 u54 54) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z680,Z5075,Z680,Z680⟩,⟨(R u96 Z1657 96),Z5996,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2645,Z6964,Z2645,Z2645⟩,Z3677⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5272,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u101 (R u98 Z1957 98) 101),(R Z6208 u74 74),(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,⟨Z2996,Z7142,Z2996,Z2996⟩,Z3875⟩⟩,⟨⟨⟨Z285,Z4373,Z285,Z285⟩,⟨Z1315,Z5585,Z1315,Z1315⟩,⟨Z2236,Z6650,Z2236,Z2236⟩,⟨Z3250,Z7459,Z3250,Z3250⟩⟩,⟨⟨(R u75 Z550 75),Z4818,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1546 96),Z5784,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2431 112),Z6853,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3489,(R (R (R Z7725 u54 54) u89 89) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R Z747 u11 11),Z5134,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6050,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2677,Z7019,Z2677,Z2677⟩,Z3756⟩,⟨⟨Z1024,Z5330,Z1024,Z1024⟩,⟨(R u48 Z2045 48),(R Z6308 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,(R Z7196 u74 74),Z3035,Z3035⟩,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4067,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5381,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z2113,Z6392,Z2113,Z2113⟩,⟨Z3080,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R Z322 u3 3),Z4467,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u75 Z1403 75),Z5671,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨Z3324,(R Z7516 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z621,Z4913,Z621,Z621⟩,⟨(R u96 Z1600 96),Z5852,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R Z6903 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3560,Z7842,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5192,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1843,Z6114,Z1843,Z1843⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7052 u74 74),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3825⟩⟩,⟨⟨⟨Z181,Z4169,Z181,Z181⟩,⟨(R u85 Z1188 85),Z5459,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z2167 98),Z6448,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3114,(R Z7281 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z365,Z4643,Z365,Z365⟩,⟨(R u96 Z1450 96),Z5712,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3376,Z7555,Z3376,Z3376⟩⟩,⟨⟨Z660,Z5056,Z660,Z660⟩,⟨(R u96 Z1645 96),(R Z5887 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2552 113),Z6944,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩,⟨⟨(R Z932 u81 81),Z5255,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6164,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7093,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3860⟩⟩,⟨⟨⟨Z249,Z4275,Z249,Z249⟩,⟨(R u96 Z1238 96),Z5548,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2219 75),Z6590,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3158,Z7416,Z3158,Z3158⟩⟩,⟨⟨Z475,Z4757,Z475,Z475⟩,⟨(R Z1515 u89 89),Z5749,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2389 112),Z6811,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,(R (R Z7626 u54 54) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z697,Z5097,Z697,Z697⟩,⟨(R u98 Z1749 98),(R (R Z6012 u54 54) u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6986 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3703⟩,⟨⟨Z989,Z5289,Z989,Z989⟩,⟨(R u55 Z1996 55),(R (R (R Z6214 u54 54) u74 74) u118 118),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3005,Z7155,Z3005,Z3005⟩,Z3880⟩⟩,⟨⟨⟨Z289,Z4397,Z289,Z289⟩,⟨Z1328,Z5603,Z1328,Z1328⟩,⟨(R u48 Z2249 48),Z6666,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3262 u119 119),(R (R Z7474 u54 54) u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4848,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1556 96),Z5811,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2435 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3498,(R (R Z7777 u54 54) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u75 Z763 75),Z5143,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1786 u51 51),Z6066,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7025,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3762⟩,⟨⟨Z1029,Z5337,Z1029,Z1029⟩,⟨(R u112 Z2058 112),Z6326,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3043,(R Z7201 u74 74),Z3043,Z3043⟩,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4123,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1124 85),Z5394,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2130 u97 97),(R Z6406 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3092,(R Z7259 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z336,Z4507,Z336,Z336⟩,⟨(R u32 Z1414 32),Z5686,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2319 u37 37),Z6734,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3328,Z7533,Z3328,Z3328⟩⟩,⟨⟨Z628,Z4932,Z628,Z628⟩,⟨(R u96 Z1604 96),Z5859,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z6912 u54 54) u74 74) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3572⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5203,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u98 Z1847 98),(R Z6128 u89 89),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2924 113),Z7073,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3842⟩⟩,⟨⟨⟨Z185,Z4187,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5506,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2185 u74 74),(R Z6510 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3121,(R (R (R Z7286 u54 54) u74 74) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z379,Z4705,Z379,Z379⟩,⟨(R u96 Z1457 96),Z5727,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2360 48),(R Z6782 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3385,(R (R Z7560 u54 54) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R Z668 u69 69),Z5062,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1649 96),Z5958,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2603 113),Z6950,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩,⟨⟨(R Z958 u51 51),Z5261,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1924,(R Z6180 u74 74),Z1924,Z1924⟩,⟨Z2985,(R Z7119 u89 89),Z2985,Z2985⟩,Z3864⟩⟩,⟨⟨⟨Z262,Z4311,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5564,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2226,Z6600,Z2226,Z2226⟩,⟨(R Z3184 u54 54),(R Z7438 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4767,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5764,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R Z6833 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3446,(R Z7702 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z721,Z5115,Z721,Z721⟩,⟨(R u98 Z1753 98),Z6024,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2662,(R Z6991 u89 89),Z2662,Z2662⟩,Z3715⟩,⟨⟨Z1005,Z5303,Z1005,Z1005⟩,⟨(R u101 Z2014 101),(R Z6224 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7161,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3886⟩⟩,⟨⟨⟨Z293,Z4407,Z293,Z293⟩,⟨(R Z1355 u89 89),Z5636,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7482 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4860,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1560 96),Z5816,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2457 48),Z6883,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R (R Z7788 u54 54) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z770,Z5147,Z770,Z770⟩,⟨Z1796,Z6080,Z1796,Z1796⟩,⟨(R u55 Z2795 55),(R (R Z7030 u54 54) u118 118),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3767⟩,⟨⟨Z1037,Z5353,Z1037,Z1037⟩,⟨(R u112 Z2067 112),Z6338,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3047,(R Z7208 u74 74),Z3047,Z3047⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨Z159,Z4137,Z159,Z159⟩,⟨(R Z1147 u118 118),Z5405,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2135 u97 97),Z6422,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3101,(R Z7264 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4543,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5700,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2332 101),(R (R Z6743 u54 54) u118 118),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3337,Z7538,Z3337,Z3337⟩⟩,⟨⟨(R Z639 u9 9),Z4971,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1608 96),Z5864,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2500 49),Z6932,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3614⟩,⟨⟨Z920,Z5227,Z920,Z920⟩,⟨Z1854,Z6144,Z1854,Z1854⟩,⟨(R u113 Z2936 113),Z7079,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3850⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4221,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1216 32),Z5524,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2200,(R Z6524 u89 89),Z2200,Z2200⟩,⟨Z3141,Z7398,Z3141,Z3141⟩⟩,⟨⟨Z403,Z4719,Z403,Z403⟩,⟨Z1478,Z5738,Z1478,Z1478⟩,⟨(R u48 Z2364 48),Z6793,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z676,Z5069,Z676,Z676⟩,⟨(R u96 Z1653 96),Z5970,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2616 113),Z6956,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3658⟩,⟨⟨Z967,Z5265,Z967,Z967⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z6192 u74 74) u89 89),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2991,(R Z7125 u89 89),Z2991,Z2991⟩,Z3870⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4335,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5576,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u75 Z2231 75),Z6642,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u55 Z3222 55),Z7454,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u75 Z542 75),Z4779,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1532 32),Z5775,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2411 48),(R Z6838 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z739,Z5124,Z739,Z739⟩,⟨(R u98 Z1758 98),(R Z6036 u74 74),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2673,Z7006,Z2673,Z2673⟩,Z3733⟩,⟨⟨Z1017,Z5309,Z1017,Z1017⟩,⟨(R Z2028 u119 119),Z6294,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3031,Z7170,Z3031,Z3031⟩,Z3981⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4417,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1359 u74 74),Z5648,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2274 112),(R (R Z6688 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7494,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z591,Z4882,Z591,Z591⟩,⟨(R u32 Z1575 32),Z5827,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2471 48),(R Z6890 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3527,Z7820,Z3527,Z3527⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5173,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1812 u97 97),Z6092,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u55 Z2802 55),(R Z7039 u74 74),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3774⟩,⟨⟨Z1041,Z5363,Z1041,Z1041⟩,⟨(R u112 Z2074 112),(R Z6358 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3051,(R Z7218 u74 74),Z3051,Z3051⟩,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4043,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5374,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6380,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3075,(R (R Z7239 u74 74) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z309,Z4455,Z309,Z309⟩,⟨(R Z1385 u11 11),Z5661,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2285 112),Z6712,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,Z7500,Z3321,Z3321⟩⟩,⟨⟨(R Z617 u74 74),Z4904,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1580 32),Z5837,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2476 112),Z6899,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3553,(R (R Z7826 u54 54) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5186,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,(R Z6102 u74 74),Z1818,Z1818⟩,⟨(R Z2866 u54 54),(R (R (R Z7048 u54 54) u74 74) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3822⟩⟩,⟨⟨⟨Z178,Z4155,Z178,Z178⟩,⟨Z1180,Z5416,Z1180,Z1180⟩,⟨Z2159,(R (R Z6432 u54 54) u118 118),Z2159,Z2159⟩,⟨Z3108,(R Z7277 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z356,Z4627,Z356,Z356⟩,⟨(R u96 Z1444 96),Z5705,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2340,(R Z6755 u74 74),Z2340,Z2340⟩,⟨Z3359,Z7551,Z3359,Z3359⟩⟩,⟨⟨Z651,Z5007,Z651,Z651⟩,⟨(R u32 Z1642 32),Z5870,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6940,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3619⟩,⟨⟨Z925,Z5242,Z925,Z925⟩,⟨(R u98 Z1860 98),Z6158,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2962,Z7088,Z2962,Z2962⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4251,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1232 96),Z5541,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2214 u11 11),Z6580,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3155 u117 117),(R (R Z7406 u54 54) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u65 Z450 65),Z4737,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1506 85),Z5745,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2385 112),Z6803,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3420,(R (R Z7618 u54 54) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z688,Z5077,Z688,Z688⟩,⟨(R u96 Z1658 96),Z6002,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2646,(R (R Z6966 u54 54) u118 118),Z2646,Z2646⟩,Z3697⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5284,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u101 Z1959 101),(R Z6210 u74 74),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2997,Z7144,Z2997,Z2997⟩,Z3877⟩⟩,⟨⟨⟨Z286,Z4383,Z286,Z286⟩,⟨Z1316,Z5586,Z1316,Z1316⟩,⟨(R u48 Z2243 48),Z6652,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3258 u119 119),Z7460,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u75 Z551 75),Z4822,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1547 96),Z5785,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2432 112),Z6863,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z749 u11 11),Z5135,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6052,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2678,Z7020,Z2678,Z2678⟩,Z3758⟩,⟨⟨Z1025,Z5332,Z1025,Z1025⟩,⟨(R u48 Z2047 48),Z6314,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3037,(R (R (R Z7197 u54 54) u74 74) u118 118),Z3037,Z3037⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5389,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2116,Z6396,Z2116,Z2116⟩,⟨Z3081,(R (R Z7246 u74 74) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z323 u3 3),Z4483,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u75 Z1406 75),Z5679,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2308,Z6724,Z2308,Z2308⟩,⟨Z3325,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z622,Z4915,Z622,Z622⟩,⟨(R u96 Z1601 96),Z5855,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3561,(R (R Z7846 u54 54) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5195,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1844 u34 34),Z6118,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7068,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3827⟩⟩,⟨⟨⟨Z182,Z4171,Z182,Z182⟩,⟨Z1191,Z5480,Z1191,Z1191⟩,⟨(R u98 Z2170 98),(R Z6498 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3115,(R Z7282 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z366,Z4647,Z366,Z366⟩,⟨(R u96 Z1451 96),Z5713,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2350 48),(R Z6761 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3378,Z7556,Z3378,Z3378⟩⟩,⟨⟨Z663,Z5058,Z663,Z663⟩,⟨(R u96 Z1646 96),(R (R Z5934 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6945,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3645⟩,⟨⟨(R Z933 u81 81),Z5257,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6168,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2975,Z7094,Z2975,Z2975⟩,Z3861⟩⟩,⟨⟨⟨Z251,Z4279,Z251,Z251⟩,⟨(R u96 Z1241 96),Z5560,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2223,Z6592,Z2223,Z2223⟩,⟨(R Z3180 u54 54),(R (R Z7418 u54 54) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z478,Z4758,Z478,Z478⟩,⟨Z1519,Z5751,Z1519,Z1519⟩,⟨Z2401,(R (R Z6813 u54 54) u118 118),Z2401,Z2401⟩,⟨Z3437,(R Z7698 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R Z718 u74 74),Z5101,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u98 Z1750 98),Z6018,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6987 u54 54) u89 89) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3704⟩,⟨⟨Z992,Z5291,Z992,Z992⟩,⟨(R u101 Z2004 101),(R (R (R Z6215 u54 54) u74 74) u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3006,Z7156,Z3006,Z3006⟩,Z3881⟩⟩,⟨⟨⟨Z290,Z4399,Z290,Z290⟩,⟨Z1333,Z5610,Z1333,Z1333⟩,⟨(R u48 Z2254 48),Z6668,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,Z7477,Z3264,Z3264⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4854,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1557 96),Z5813,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2436 112),(R (R Z6875 u54 54) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3500,Z7781,Z3500,Z3500⟩⟩,⟨⟨Z766,Z5144,Z766,Z766⟩,⟨(R (R Z1788 u3 3) u51 51),Z6074,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u55 Z2789 55),Z7026,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3763⟩,⟨⟨Z1030,Z5339,Z1030,Z1030⟩,⟨(R u112 Z2061 112),Z6328,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,(R Z7202 u74 74),Z3044,Z3044⟩,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4127,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1126 85),Z5395,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2131 u97 97),(R Z6408 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3094,(R (R (R Z7260 u54 54) u74 74) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z346,Z4509,Z346,Z346⟩,⟨(R u32 Z1419 32),Z5692,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u101 Z2326 101),Z6739,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3331,(R (R Z7534 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z633,Z4938,Z633,Z633⟩,⟨(R u96 Z1605 96),Z5860,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),(R Z6914 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3579⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5211,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u98 Z1848 98),Z6134,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2927 113),Z7075,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3847⟩⟩,⟨⟨⟨Z186,Z4197,Z186,Z186⟩,⟨(R u32 Z1210 32),Z5507,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R Z6512 u89 89),Z2189,Z2189⟩,⟨Z3125,(R Z7290 u74 74),Z3125,Z3125⟩⟩,⟨⟨Z380,Z4711,Z380,Z380⟩,⟨(R u96 Z1458 96),Z5729,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2361 48),Z6787,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,Z7564,Z3394,Z3394⟩⟩,⟨⟨(R Z669 u69 69),Z5066,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1650 96),Z5960,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2604 113),Z6952,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5262,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),(R Z6182 u74 74),(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨Z2988,(R Z7121 u89 89),Z2988,Z2988⟩,Z3866⟩⟩,⟨⟨⟨Z263,Z4315,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5565,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2227,Z6630,Z2227,Z2227⟩,⟨(R Z3205 u118 118),(R (R (R Z7439 u54 54) u89 89) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4773,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5765,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6834 u54 54) u89 89) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,(R Z7704 u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z723 u74 74),Z5117,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 Z1755 98),Z6026,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2670,Z7002,Z2670,Z2670⟩,Z3716⟩,⟨⟨Z1008,Z5304,Z1008,Z1008⟩,⟨(R u101 Z2016 101),(R Z6226 u74 74),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7164 u54 54) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3973⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4409,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5637,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z6682 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7486,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z565,Z4875,Z565,Z565⟩,⟨Z1572,Z5824,Z1572,Z1572⟩,⟨(R u48 Z2461 48),(R Z6884 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,(R (R Z7789 u54 54) u118 118),Z3506,Z3506⟩⟩,⟨⟨Z774,Z5148,Z774,Z774⟩,⟨Z1797,(R (R Z6082 u54 54) u118 118),Z1797,Z1797⟩,⟨(R u55 Z2796 55),Z7034,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3769⟩,⟨⟨Z1038,Z5359,Z1038,Z1038⟩,⟨(R u112 Z2070 112),Z6340,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3048,(R Z7209 u74 74),Z3048,Z3048⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨Z160,Z4139,Z160,Z160⟩,⟨Z1148,Z5407,Z1148,Z1148⟩,⟨Z2136,Z6424,Z2136,Z2136⟩,⟨Z3103,(R Z7272 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R Z350 u69 69),Z4547,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1430 32),Z5701,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2335 101),(R Z6749 u74 74),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3339,Z7546,Z3339,Z3339⟩⟩,⟨⟨(R Z640 u9 9),Z4979,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1628 32),Z5865,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6933,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3615⟩,⟨⟨Z921,Z5230,Z921,Z921⟩,⟨(R u98 Z1856 98),Z6146,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2942 u89 89),Z7080,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3852⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4229,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1218 32),Z5526,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2201,(R Z6528 u89 89),Z2201,Z2201⟩,⟨Z3147,(R Z7400 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z404,Z4727,Z404,Z404⟩,⟨Z1485,Z5741,Z1485,Z1485⟩,⟨(R u112 Z2375 112),(R Z6795 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3412,Z7598,Z3412,Z3412⟩⟩,⟨⟨Z677,Z5070,Z677,Z677⟩,⟨(R u96 Z1654 96),Z5978,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2617 113),Z6957,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3660⟩,⟨⟨Z969,Z5266,Z969,Z969⟩,⟨(R u101 (R u98 Z1951 98) 101),(R Z6198 u74 74),(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,⟨Z2993,Z7138,Z2993,Z2993⟩,Z3871⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4343,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5581,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2232,Z6644,Z2232,Z2232⟩,⟨(R u55 Z3228 55),Z7455,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u75 Z544 75),Z4785,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1533 32),Z5776,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2428 112),Z6849,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R Z7720 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z740,Z5126,Z740,Z740⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6042,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2674,Z7008,Z2674,Z2674⟩,Z3735⟩,⟨⟨Z1018,Z5311,Z1018,Z1018⟩,⟨(R u48 Z2039 48),Z6298,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R (R Z7191 u74 74) u89 89),Z3032,Z3032⟩,Z3985⟩⟩,⟨⟨⟨Z299,Z4419,Z299,Z299⟩,⟨Z1360,Z5649,Z1360,Z1360⟩,⟨(R u112 Z2275 112),Z6702,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7495,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u75 Z599 75),Z4900,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1576 32),Z5832,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2472 112),Z6892,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3528,Z7821,Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5180,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6094,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u55 Z2807 55),(R (R Z7042 u74 74) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3799⟩,⟨⟨(R u85 Z1070 85),Z5365,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2076 112),(R Z6360 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,(R Z7220 u74 74),Z3052,Z3052⟩,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5376,Z1095,Z1095⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6384 u54 54) u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3077,(R (R Z7241 u74 74) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z310,Z4457,Z310,Z310⟩,⟨(R u75 Z1394 75),Z5668,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2286 112),Z6713,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3322,(R Z7513 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z618,Z4908,Z618,Z618⟩,⟨(R u32 Z1582 32),Z5848,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),Z6900,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3555,(R (R Z7834 u54 54) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5189,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1825,(R Z6104 u74 74),Z1825,Z1825⟩,⟨Z2885,(R Z7050 u74 74),Z2885,Z2885⟩,Z3823⟩⟩,⟨⟨⟨Z179,Z4163,Z179,Z179⟩,⟨(R u85 Z1185 85),Z5417,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2162 u34 34),Z6440,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3109,(R (R (R Z7278 u54 54) u74 74) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z357,Z4635,Z357,Z357⟩,⟨(R u96 Z1445 96),Z5706,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u101 Z2341 101),(R Z6757 u74 74),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3372,(R (R Z7552 u54 54) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z656,Z5028,Z656,Z656⟩,⟨(R u96 Z1643 96),Z5871,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2550 113),(R (R Z6941 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨(R Z930 u81 81),Z5247,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1869,Z6160,Z1869,Z1869⟩,⟨Z2965,(R (R Z7090 u54 54) u118 118),Z2965,Z2965⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4259,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1235 96),Z5543,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2215 u11 11),(R (R Z6582 u54 54) u118 118),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R Z3156 u117 117),Z7409,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z471,Z4751,Z471,Z471⟩,⟨(R u85 Z1507 85),Z5746,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2386 112),Z6804,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,(R (R Z7624 u54 54) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z689,Z5078,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6006,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6983 u89 89),Z2647,Z2647⟩,Z3699⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5286,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u98 Z1963 98),(R Z6212 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2998,Z7152,Z2998,Z2998⟩,Z3878⟩⟩,⟨⟨⟨Z287,Z4387,Z287,Z287⟩,⟨Z1317,Z5591,Z1317,Z1317⟩,⟨(R u48 Z2247 48),(R (R Z6656 u54 54) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3260,Z7468,Z3260,Z3260⟩⟩,⟨⟨(R u75 Z554 75),Z4831,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1548 96),Z5787,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2433 112),(R (R Z6864 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,(R Z7730 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R u75 Z761 75),Z5137,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1765,(R Z6058 u89 89),Z1765,Z1765⟩,⟨Z2679,Z7021,Z2679,Z2679⟩,Z3759⟩,⟨⟨Z1027,Z5334,Z1027,Z1027⟩,⟨(R u48 Z2048 48),Z6316,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3041,(R Z7199 u74 74),Z3041,Z3041⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4115,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1121 u54 54),Z5391,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2121,Z6398,Z2121,Z2121⟩,⟨Z3082,(R (R Z7247 u74 74) u89 89),Z3082,Z3082⟩⟩,⟨⟨(R Z326 u3 3),Z4499,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1408 u89 89),Z5681,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2314,(R (R Z6726 u54 54) u118 118),Z2314,Z2314⟩,⟨Z3326,(R Z7520 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z626,Z4916,Z626,Z626⟩,⟨(R u96 Z1602 96),Z5856,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R Z6908 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,(R (R Z7847 u54 54) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z883,Z5197,Z883,Z883⟩,⟨(R u98 Z1845 98),Z6120,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2892 u118 118),Z7069,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3828⟩⟩,⟨⟨⟨Z183,Z4179,Z183,Z183⟩,⟨(R Z1199 u119 119),Z5503,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u98 Z2176 98),(R Z6500 u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3119,(R (R (R Z7284 u54 54) u74 74) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z377,Z4667,Z377,Z377⟩,⟨(R u96 Z1452 96),Z5714,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),(R Z6762 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3380,(R (R Z7558 u54 54) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z665 u69 69),Z5060,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1647 96),Z5954,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2557 113),Z6946,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨(R Z934 u81 81),Z5258,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6174 u74 74),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2978,Z7100,Z2978,Z2978⟩,Z3862⟩⟩,⟨⟨⟨Z256,Z4299,Z256,Z256⟩,⟨(R u96 Z1242 96),Z5562,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u75 Z2224 75),Z6596,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3181,(R Z7435 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4761,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),Z5752,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),(R Z6830 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,(R Z7699 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z719 u74 74),Z5104,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 Z1751 98),Z6020,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2660,(R Z6989 u89 89),Z2660,Z2660⟩,Z3706⟩,⟨⟨Z993,Z5293,Z993,Z993⟩,⟨(R u101 Z2007 101),(R (R (R Z6216 u54 54) u74 74) u118 118),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3009,Z7157,Z3009,Z3009⟩,Z3883⟩⟩,⟨⟨⟨Z291,Z4401,Z291,Z291⟩,⟨Z1348,Z5624,Z1348,Z1348⟩,⟨(R u48 Z2255 48),Z6672,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7480 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4858,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1558 96),Z5814,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2437 112),(R (R Z6876 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3501,(R (R Z7782 u54 54) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u75 Z767 75),Z5145,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6076,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u55 Z2790 55),(R (R Z7028 u54 54) u118 118),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3764⟩,⟨⟨Z1031,Z5345,Z1031,Z1031⟩,⟨(R u112 Z2064 112),(R (R Z6330 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3045,(R (R Z7204 u74 74) u89 89),Z3045,Z3045⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨Z141,Z4131,Z141,Z141⟩,⟨(R u85 Z1127 85),Z5396,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2133 u97 97),Z6414,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3099,(R Z7262 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4511,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1420 32),Z5694,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2329 101),Z6741,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3333,Z7536,Z3333,Z3333⟩⟩,⟨⟨Z634,Z4939,Z634,Z634⟩,⟨(R u96 Z1606 96),Z5861,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R Z6915 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3596⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5217,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1852,Z6136,Z1852,Z1852⟩,⟨(R u113 Z2930 113),Z7076,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3848⟩⟩,⟨⟨⟨Z187,Z4211,Z187,Z187⟩,⟨(R u32 Z1212 32),Z5508,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2191,(R (R (R Z6514 u54 54) u89 89) u118 118),Z2191,Z2191⟩,⟨(R Z3130 u57 57),(R Z7291 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z400,Z4715,Z400,Z400⟩,⟨Z1466,Z5733,Z1466,Z1466⟩,⟨(R u48 Z2362 48),(R (R Z6788 u54 54) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,Z7566,Z3395,Z3395⟩⟩,⟨⟨(R Z670 u69 69),Z5067,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1651 96),(R Z5962 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2605 113),Z6953,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5263,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z6184 u74 74),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2989,(R Z7122 u89 89),Z2989,Z2989⟩,Z3868⟩⟩,⟨⟨⟨Z267,Z4319,Z267,Z267⟩,⟨Z1255,Z5573,Z1255,Z1255⟩,⟨Z2229,Z6632,Z2229,Z2229⟩,⟨(R Z3208 u118 118),(R Z7441 u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u75 Z539 75),Z4774,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1530 32),Z5766,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2408 48),(R Z6836 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,(R Z7712 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z724,Z5120,Z724,Z724⟩,⟨(R u98 Z1756 98),Z6030,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2671,Z7003,Z2671,Z2671⟩,Z3718⟩,⟨⟨Z1015,Z5305,Z1015,Z1015⟩,⟨(R u101 Z2018 101),(R Z6228 u74 74),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7165 u54 54) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3977⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4411,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5641,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6684 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7490 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z588 u11 11),Z4877,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1573 32),Z5825,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2466 48),Z6887,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,(R (R Z7790 u54 54) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z777,Z5152,Z777,Z777⟩,⟨Z1799,(R (R Z6084 u54 54) u118 118),Z1799,Z1799⟩,⟨(R u55 Z2797 55),Z7035,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3771⟩,⟨⟨Z1039,Z5360,Z1039,Z1039⟩,⟨(R u112 Z2071 112),Z6344,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3049,(R (R (R Z7210 u54 54) u74 74) u118 118),Z3049,Z3049⟩,Z4025⟩⟩⟩,⟨⟨⟨⟨Z161,Z4141,Z161,Z161⟩,⟨(R u55 Z1167 55),Z5412,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2140,Z6426,Z2140,Z2140⟩,⟨Z3104,(R (R (R Z7273 u54 54) u74 74) u118 118),Z3104,Z3104⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4575,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5702,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2336 101),(R Z6750 u74 74),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3341,(R (R Z7547 u54 54) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R Z643 u9 9),Z4988,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1629 32),Z5866,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2506 113),(R Z6935 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩,⟨⟨Z922,Z5231,Z922,Z922⟩,⟨(R u98 Z1857 98),Z6148,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2946,Z7082,Z2946,Z2946⟩,Z3854⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4231,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1219 32),Z5529,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R Z6532 u89 89),Z2203,Z2203⟩,⟨Z3150,Z7402,Z3150,Z3150⟩⟩,⟨⟨Z405,Z4729,Z405,Z405⟩,⟨(R Z1490 u21 21),Z5742,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2376 112),Z6797,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3415,(R (R Z7600 u54 54) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z678,Z5071,Z678,Z678⟩,⟨(R u96 Z1655 96),(R Z5986 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2626 u119 119),Z6958,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3672⟩,⟨⟨Z971,Z5267,Z971,Z971⟩,⟨(R u101 Z1954 101),(R Z6200 u74 74),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2994,Z7139,Z2994,Z2994⟩,Z3873⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4363,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5583,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u75 Z2233 75),Z6646,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3234,(R (R Z7456 u54 54) u118 118),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z545 75),Z4812,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1534 32),Z5778,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2429 112),Z6850,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,(R Z7721 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R Z745 u11 11),Z5127,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6046,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2675,Z7016,Z2675,Z2675⟩,Z3739⟩,⟨⟨Z1019,Z5312,Z1019,Z1019⟩,⟨(R u48 Z2041 48),Z6300,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3033,(R Z7193 u74 74),Z3033,Z3033⟩,Z3987⟩⟩,⟨⟨⟨Z300,Z4427,Z300,Z300⟩,⟨Z1362,Z5651,Z1362,Z1362⟩,⟨(R u112 Z2279 112),Z6704,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R (R Z7496 u54 54) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u75 Z600 75),Z4901,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1577 32),Z5833,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2473 112),Z6894,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3530,Z7822,Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5183,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6096,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7044 u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3800⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5368,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨Z3054,(R Z7221 u74 74),Z3054,Z3054⟩,Z4037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28763 ok28763)
