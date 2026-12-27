import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22925 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 963869287243235380) (lf 548875) (lf 548875)) (node (lf 3825541145) (lf 134155988795496) (lf 3825541145) (lf 3825541145)) (lf 16980353237) (lf 3473729)) (node (node (lf 25840603766799) (lf 981902377450422358) (lf 25840603766799) (lf 25840603766799)) (lf 12819292319) (lf 69826572574767) (lf 3252619)) (node (node (lf 10268885128) (lf 7305550239107557474312) (lf 10268885128) (lf 10268885128)) (lf 1679437) (lf 140204444672183) (lf 878297595049787416)) (node (node (lf 1342130966965370890) (lf 134149948997646) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 134705007206611) (lf 3162371) (lf 1134993975838007326))) (node (node (node (lf 22541666230281) (lf 1135007172595253302) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228341787) (lf 135253218738246) (lf 4228341787) (lf 4228341787)) (lf 778321) (lf 3391821)) (node (node (lf 927837190414786698) (lf 6198808653873847435288) (lf 927837190414786698) (lf 927837190414786698)) (lf 565315) (lf 1657386792662138960) (lf 3506557)) (node (node (lf 8043618171440365453450) (lf 135249057988616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 100949364644900102929432590) (lf 136905641238713) (lf 1116982327987077144)) (node (node (lf 104465417232526) (lf 108861718052886) (lf 104465417232526) (lf 104465417232526)) (lf 135804116164807) (lf 3293449) (lf 954870334661230632))) (node (node (node (lf 1138699) (lf 963880282359513160) (lf 1138699) (lf 1138699)) (lf 4094074925) (lf 66527500509225) (lf 3391835)) (node (node (lf 936845489248256136) (lf 6641602571436743295004) (lf 936845489248256136) (lf 936845489248256136)) (lf 954875284410613892) (lf 16443662547) (lf 774708755769425936)) (node (node (lf 105014031999119) (lf 8559928838321111941132) (lf 105014031999119) (lf 105014031999119)) (lf 5436448785) (lf 140204578660539) (lf 900805692213452828)) (node (node (lf 11879702673) (lf 9076743922658138800150) (lf 11879702673) (lf 11879702673)) (lf 8120901705) (lf 3424537) (lf 954870334929666092))) (node (node (node (lf 9887797121271134789642) (lf 1144026466477916236) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1564735) (lf 1958123) (lf 3211625)) (node (node (lf 1252047979033067543) (lf 9371864816135868874792) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 99135754527527676485877768) (lf 1135043461982863572) (lf 1080953530431176720)) (node (node (lf 335881) (lf 134149814779916) (lf 335881) (lf 335881)) (lf 50033618231379) (lf 16980353213) (lf 783715955963707422)) (node (node (lf 4228309015) (lf 134153572876356) (lf 4228309015) (lf 4228309015)) (lf 120960977617050) (lf 3326245) (lf 963865988708352046)))) (node (node (node (node (lf 1335429) (lf 1116991671687995444) (lf 1335429) (lf 1335429)) (node (lf 12416639145) (lf 135256305746036) (lf 12416639145) (lf 12416639145)) (lf 16980353181) (lf 3178821)) (node (node (lf 43432789794827) (lf 1144031964036055126) (lf 43432789794827) (lf 43432789794827)) (lf 17114325151) (lf 13503584176538449985582) (lf 3424633)) (node (node (lf 1269787) (lf 7231799291609604079624) (lf 1269787) (lf 1269787)) (lf 12249052440094493409292) (lf 1144050661371822262) (lf 837759151089598488)) (node (node (lf 368653) (lf 8781541969884674048014) (lf 368653) (lf 368653)) (lf 120960574963908) (lf 3227907) (lf 783718705078321192))) (node (node (node (lf 1188989886728896521) (lf 927843788759089210) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 138001394393243) (lf 127557442535506) (lf 138001394393243) (lf 138001394393243)) (lf 1802448) (lf 3359055)) (node (node (lf 10035389073414974177288) (lf 6641584554839210524696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1630403) (lf 1657386792259289136) (lf 3441023)) (node (node (lf 10478164998020038606860) (lf 8560181037701221892104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 131405532684431) (lf 136905574121656) (lf 756694358065217564)) (node (node (lf 1450033) (lf 130851950936086) (lf 1450033) (lf 1450033)) (lf 135254360342726) (lf 3244303) (lf 1116985077504344104))) (node (node (node (lf 122891) (lf 1135017068199903304) (lf 122891) (lf 122891)) (lf 8389107757) (lf 136905372803273) (lf 3408225)) (node (node (lf 14161240211) (lf 7527082315773431414812) (lf 14161240211) (lf 14161240211)) (lf 1468220762355195970) (lf 2007157) (lf 819744752043212816)) (node (node (lf 104464276177038) (lf 84671790792716) (lf 104464276177038) (lf 104464276177038)) (lf 14027448525) (lf 9298289549712696230074) (lf 954852741669879836)) (node (node (lf 16174686381) (lf 1261594) (lf 16174686381) (lf 16174686381)) (lf 1794139) (lf 3473693) (lf 1116987276527599660))) (node (node (node (lf 95118293082253) (lf 981897979403911246) (lf 95118293082253) (lf 95118293082253)) (lf 8523341883) (lf 16980467885) (lf 3285391)) (node (node (lf 118209782161559) (lf 6863008549512073887796) (lf 118209782161559) (lf 118209782161559)) (lf 110514274869385) (lf 2023543) (lf 1134986279256612880)) (node (node (lf 128104984289417) (lf 9076842996352382992396) (lf 128104984289417) (lf 128104984289417)) (lf 133605092925651) (lf 14093884496544902529118) (lf 878304192522305566)) (node (node (lf 135802505322647) (lf 127556637229126) (lf 135802505322647) (lf 135802505322647)) (lf 6241869901) (lf 3309863) (lf 1116988376039227438)))) (node (node (node (node (lf 1597579) (lf 900819991971561526) (lf 1597579) (lf 1597579)) (node (lf 12416622745) (lf 115461874925636) (lf 12416622745) (lf 12416622745)) (lf 6376087583) (lf 3162439)) (node (node (lf 9961593105863934074890) (lf 1135026963804553306) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1564861) (lf 140203773485263) (lf 3539321)) (node (node (lf 50031738724379) (lf 8781325793804024987656) (lf 50031738724379) (lf 50031738724379)) (lf 14832738501) (lf 66528440393833) (lf 918817891968114712)) (node (node (lf 1433647) (lf 130851414065166) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 3326211) (lf 819747502097350696))) (node (node (node (lf 110511187435657) (lf 1080966176089964602) (lf 110511187435657) (lf 110511187435657)) (node (lf 1126004373065261210) (lf 130857453863016) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1990851) (lf 3195219)) (node (node (lf 79724190736521) (lf 7822194189957278826520) (lf 79724190736521) (lf 79724190736521)) (lf 1459208065542299714) (lf 132507192074417) (lf 102265520676922)) (node (node (lf 120958896808076) (lf 130851011411976) (lf 120958896808076) (lf 120958896808076)) (lf 130855776862350) (lf 68727731871803) (lf 878296495806578716)) (node (node (lf 3288703017) (lf 7305793441184017317910) (lf 3288703017) (lf 3288703017)) (lf 1108003719927611542) (lf 3457297) (lf 810742501865848876))) (node (node (node (lf 10403045515) (lf 963882481382768716) (lf 10403045515) (lf 10403045515)) (lf 12685107357) (lf 136355549880520) (lf 3514795)) (node (node (lf 5704687645) (lf 9371756723147742019612) (lf 5704687645) (lf 5704687645)) (lf 113263121064130) (lf 68727329169461) (lf 918823943845543952)) (node (node (lf 19596214316) (lf 1146892) (lf 19596214316) (lf 19596214316)) (lf 14027432137) (lf 1711436586065559612) (lf 1080953531236483100)) (node (node (lf 1482805) (lf 137449289236506) (lf 1482805) (lf 1482805)) (lf 12765696389844770185298) (lf 3440927) (lf 810743594935025710))) (node (node (node (lf 112711552966797) (lf 1135020366734786638) (lf 112711552966797) (lf 112711552966797)) (lf 4228243487) (lf 16980222125) (lf 3441009)) (node (node (lf 963870386017198226) (lf 9371900851529957670964) (lf 963870386017198226) (lf 963870386017198226)) (lf 128107132035269) (lf 69826975031351) (lf 702645109250031640)) (node (node (lf 127555698237576) (lf 7748308128972945932302) (lf 127555698237576) (lf 127555698237576)) (lf 8929206032956583854226) (lf 14093884494345342271550) (lf 954852741804097566)) (node (node (lf 135252682399894) (lf 1900648) (lf 135252682399894) (lf 135252682399894)) (lf 8389369933) (lf 3309867) (lf 837768497676632116)))) (node (node (node (node (lf 9463472261) (lf 963870386754863158) (lf 9463472261) (lf 9463472261)) (node (lf 16711622809) (lf 8781695121958818873412) (lf 16711622809) (lf 16711622809)) (lf 8523604047) (lf 3424585)) (node (node (lf 113811198713999) (lf 1144046257687216240) (lf 113811198713999) (lf 113811198713999)) (lf 1548465) (lf 1144046262788374702) (lf 3391869)) (node (node (lf 120409073885339) (lf 115457848393736) (lf 120409073885339) (lf 120409073885339)) (lf 990906280989720716) (lf 13872496542763149099064) (lf 963859940656201752)) (node (node (lf 909359) (lf 9003083042754686468110) (lf 909359) (lf 909359)) (lf 65427317907527) (lf 3514795) (lf 918826693899681832))) (node (node (node (lf 900803498022609028) (lf 918844286085726280) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4094124085) (lf 135256305746036) (lf 4094124085) (lf 4094124085)) (lf 1908841) (lf 3359063)) (node (node (lf 114908697043081) (lf 9371756720948718764056) (lf 114908697043081) (lf 114908697043081)) (lf 117111747289221) (lf 16174948529) (lf 702640711203520528)) (node (node (lf 10551960982613777367054) (lf 8781695088973470040072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 7583965263) (lf 140204713140411) (lf 878300893853155356)) (node (node (lf 7583703081) (lf 115458787917846) (lf 7583703081) (lf 7583703081)) (lf 5973401625) (lf 3293461) (lf 900814494413422636))) (node (node (node (lf 24740957921293) (lf 1117004868713644108) (lf 24740957921293) (lf 24740957921293)) (lf 16980091061) (lf 1925227) (lf 3228003)) (node (node (lf 30238650343447) (lf 7822230227550390878248) (lf 30238650343447) (lf 30238650343447)) (lf 57729259987013) (lf 139104933028053) (lf 954842291477438480)) (node (node (lf 19730448430) (lf 107761535320076) (lf 19730448430) (lf 19730448430)) (lf 14027399313) (lf 139105067245757) (lf 1144003926019784732)) (node (node (lf 134153036562613) (lf 108864805060676) (lf 134153036562613) (lf 134153036562613)) (lf 121510733439131) (lf 3178789) (lf 918829992434565166))) (node (node (node (lf 7527046286980976582794) (lf 1080980469741125716) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12819325103) (lf 138554170245292) (lf 3539313)) (node (node (lf 1677910025) (lf 8559919828922833928200) (lf 1677910025) (lf 1677910025)) (lf 1044949476249747652) (lf 140204444672243) (lf 774708756306296856)) (node (node (lf 7181017099) (lf 84671925010446) (lf 7181017099) (lf 7181017099)) (lf 5704933445) (lf 140204511772910) (lf 1080953531370700830)) (node (node (lf 3825655833) (lf 2048122) (lf 3825655833) (lf 3825655833)) (lf 14832853197) (lf 3350935) (lf 918841538447507508))))) (node (node (node (node (node (lf 17314627594) (lf 981883685752750132) (lf 17314627594) (lf 17314627594)) (node (lf 8120639529) (lf 135255500439656) (lf 8120639529) (lf 8120639529)) (lf 14832803997) (lf 3506497)) (node (node (lf 43432789811215) (lf 1080981569252753494) (lf 43432789811215) (lf 43432789811215)) (lf 17114325175) (lf 62129856700463) (lf 3277175)) (node (node (lf 12349284502) (lf 8559928836122088685576) (lf 12349284502) (lf 12349284502)) (lf 1495245659191222340) (lf 136905775308983) (lf 810737553325326360)) (node (node (lf 1417261) (lf 107761669537806) (lf 1417261) (lf 1417261)) (lf 134704470319301) (lf 3187075) (lf 1144003926154002462))) (node (node (node (lf 40133852274697) (lf 1144014371850010678) (lf 40133852274697) (lf 40133852274697)) (node (lf 8254906427) (lf 8560235114981610897478) (lf 8254906427) (lf 8254906427)) (lf 761937) (lf 3440973)) (node (node (lf 927837191354310794) (lf 6346382606463792283672) (lf 927837191354310794) (lf 927837191354310794)) (lf 581699) (lf 1657386792662138928) (lf 3539325)) (node (node (lf 8043618172539877081226) (lf 137448081276936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 131405666967751) (lf 136905708437736) (lf 1134996726496591896)) (node (node (lf 130854635831471) (lf 1228822) (lf 130854635831471) (lf 130854635831471)) (lf 118211661586583) (lf 3326217) (lf 963862690173468712))) (node (node (node (lf 1812045835) (lf 981894680869027912) (lf 1812045835) (lf 1812045835)) (lf 4094074909) (lf 1621361844068098120) (lf 3440987)) (node (node (lf 936845489248239752) (lf 7527046286976412385308) (lf 936845489248239752) (lf 936845489248239752)) (lf 1630279) (lf 16846348531) (lf 774698305241579536)) (node (node (lf 87421510402190) (lf 8781289767206029213708) (lf 87421510402190) (lf 87421510402190)) (lf 7583965257) (lf 9372081034555501134042) (lf 918823944650850332)) (node (node (lf 16174686383) (lf 9076843001849941131286) (lf 16174686383) (lf 16174686383)) (lf 5973286937) (lf 3522841) (lf 963864889196724268))) (node (node (node (lf 95117487743115) (lf 1144026463994478659) (lf 95117487743115) (lf 95117487743115)) (lf 4228341815) (lf 2056427) (lf 3309929)) (node (node (lf 1252047979033116695) (lf 7527082324569524437036) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 99135754527527676485861384) (lf 1135043461982863540) (lf 1116982327450206224)) (node (node (lf 860201) (lf 135249326424076) (lf 860201) (lf 860201)) (lf 1522263958689046594) (lf 1139548161054572732) (lf 810737553727979550)) (node (node (lf 7986405399) (lf 135253084520516) (lf 7986405399) (lf 7986405399)) (lf 137453719216282) (lf 3162407) (lf 963877534318641198)))) (node (node (node (node (lf 1597573) (lf 1135006073083625524) (lf 1597573) (lf 1597573)) (node (lf 12416639129) (lf 137455329034356) (lf 12416639129) (lf 12416639129)) (lf 6376087639) (lf 3195205)) (node (node (lf 43433863536651) (lf 1080983768276009050) (lf 43433863536651) (lf 43433863536651)) (lf 9371806279240076607646) (lf 140203907735759) (lf 3449251)) (node (node (lf 32437673631771) (lf 7305586267904576503816) (lf 32437673631771) (lf 32437673631771)) (lf 14027432133) (lf 1117028513516011702) (lf 878304192119652376)) (node (node (lf 11879686285) (lf 9076689875064563744782) (lf 11879686285) (lf 11879686285)) (lf 134155184283858) (lf 3260675) (lf 783718698635870248))) (node (node (node (lf 1188989886728962057) (lf 954865386523361338) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 138001528610971) (lf 130855977467986) (lf 138001528610971) (lf 138001528610971)) (lf 23757406274) (lf 3440975)) (node (node (lf 10035389090457605750796) (lf 7379454317788934766616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1728707) (lf 16175194345) (lf 3473791)) (node (node (lf 120956816408716) (lf 8781541966586139164680) (lf 120956816408716) (lf 120956816408716)) (lf 130855844044998) (lf 2056315) (lf 878294296783290396)) (node (node (lf 3288719401) (lf 134150485868566) (lf 3288719401) (lf 3288719401)) (lf 118211594469526) (lf 3375377) (lf 1134999476013858856))) (node (node (node (lf 221195) (lf 1144024267454660680) (lf 221195) (lf 221195)) (lf 8389107741) (lf 136905372803241) (lf 3440993)) (node (node (lf 3557007385) (lf 7822230220953321111580) (lf 3557007385) (lf 3557007385)) (lf 1468220762757849154) (lf 68727597867093) (lf 837759150552727568)) (node (node (lf 3557138473) (lf 84671790792716) (lf 3557138473) (lf 3557138473)) (lf 14027448521) (lf 9372076526007534436538) (lf 963859940924637212)) (node (node (lf 11879653521) (lf 115459056353306) (lf 11879653521) (lf 11879653521)) (lf 51133398278171) (lf 3490077) (lf 1135001675037114412))) (node (node (node (lf 112710479126669) (lf 1080977171206242382) (lf 112710479126669) (lf 112710479126669)) (lf 4228309039) (lf 16980517069) (lf 3342703)) (node (node (lf 118209782210711) (lf 7822338320538517733428) (lf 118209782210711) (lf 118209782210711)) (lf 128107132035271) (lf 69827109511255) (lf 1144003925214478352)) (node (node (lf 101166882300040) (lf 9076897039547911536652) (lf 101166882300040) (lf 101166882300040)) (lf 8929206034056162730178) (lf 14093884496544902529086) (lf 900809546275553310)) (node (node (lf 104465954168982) (lf 130855172161606) (lf 104465954168982) (lf 104465954168982)) (lf 8389369947) (lf 3326247) (lf 1135002774548742190)))) (node (node (node (node (lf 1335443) (lf 918834390481076278) (lf 1335443) (lf 1335443)) (node (lf 16711622837) (lf 130855037943876) (lf 16711622837) (lf 16711622837)) (lf 6376054863) (lf 3211591)) (node (node (lf 9961593105864873598986) (lf 1144034163059310682) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564857) (lf 131407411798191) (lf 3187075)) (node (node (lf 50031738740763) (lf 107761266884616) (lf 50031738740763) (lf 50031738740763)) (lf 121509793800333) (lf 66528306077785) (lf 927831143637172248)) (node (node (lf 3288719375) (lf 8781596013080202592270) (lf 3288719375) (lf 3288719375)) (lf 65426781003847) (lf 3350935) (lf 837761900606865448))) (node (node (node (lf 110512261177481) (lf 1116994973108994106) (lf 110512261177481) (lf 110512261177481)) (node (lf 137451571470490) (lf 134155988795496) (lf 137451571470490) (lf 137451571470490)) (lf 1990819) (lf 3277139)) (node (node (lf 114908697059469) (lf 6862999526919656341528) (lf 114908697059469) (lf 114908697059469)) (lf 1459212463588810818) (lf 132507191877809) (lf 734170311808974864)) (node (node (lf 1302559) (lf 134149546344456) (lf 1302559) (lf 1302559)) (lf 1712209) (lf 69827243499579) (lf 783715955829489692)) (node (node (lf 3288702993) (lf 108861718052886) (lf 3288702993) (lf 3288702993)) (lf 5973401685) (lf 3490065) (lf 878300894926897196))) (node (node (node (lf 1155085) (lf 981896879892283468) (lf 1155085) (lf 1155085)) (lf 16980091067) (lf 136355549880488) (lf 3539297)) (node (node (lf 151738242203672) (lf 7527091322972686172188) (lf 151738242203672) (lf 151738242203672)) (lf 117661167575234) (lf 1675405039931916340) (lf 918813493921603600)) (node (node (lf 3691372585) (lf 130851279847436) (lf 3691372585) (lf 3691372585)) (lf 16174948557) (lf 1711436585662906428) (lf 1116982328255512604)) (node (node (lf 958517) (lf 107762474844186) (lf 958517) (lf 958517)) (lf 104576584825608357357961242) (lf 3473695) (lf 819750800632234030))) (node (node (node (lf 6346382602072256233604) (lf 1144027565989544014) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8523341871) (lf 138554573144268) (lf 3457393)) (node (node (lf 963870386419859607) (lf 7896161326730020814902) (lf 963870386419859607) (lf 963870386419859607)) (lf 114912455598217) (lf 1684415537923154006) (lf 734173610880778264)) (node (node (lf 3959808045) (lf 8781325797102559870990) (lf 3959808045) (lf 3959808045)) (lf 8929206034056095482002) (lf 140204578889967) (lf 954849988058832926)) (node (node (lf 1515577) (lf 1949806) (lf 1515577) (lf 1515577)) (lf 6241755165) (lf 3326251) (lf 900818892459933748)))) (node (node (node (node (lf 13221568645) (lf 981884785264377910) (lf 13221568645) (lf 13221568645)) (node (lf 9150418326558640242840) (lf 9076843027138708570180) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6375989279) (lf 3457353)) (node (node (lf 113811198828687) (lf 1135043456478969976) (lf 113811198828687) (lf 113811198828687)) (lf 1515697) (lf 1080995317913600174) (lf 3416479)) (node (node (lf 120409073901723) (lf 127552476479496) (lf 120409073901723) (lf 120409073901723)) (lf 1695823) (lf 136905775554793) (lf 981874339165716504)) (node (node (lf 7449468943) (lf 9076870019049658892302) (lf 7449468943) (lf 7449468943)) (lf 65426780905495) (lf 3547567) (lf 918826688061136936))) (node (node (node (lf 900812294115631236) (lf 918844280247222339) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4094124077) (lf 9076870068527682142312) (lf 4094124077) (lf 4094124077)) (lf 66528037642313) (lf 3424599)) (node (node (lf 114910844559501) (lf 6641584557038233780252) (lf 114910844559501) (lf 114910844559501)) (lf 954875284611965122) (lf 1085498367650955440) (lf 734173610343907344)) (node (node (lf 87421577519247) (lf 9076842994153359736840) (lf 87421577519247) (lf 87421577519247)) (lf 5436465169) (lf 139105067229371) (lf 819744752848519196)) (node (node (lf 7583703057) (lf 127553416003606) (lf 7583703057) (lf 7583703057)) (lf 5973385289) (lf 3211543) (lf 918828892922937388))) (node (node (node (lf 42333143965709) (lf 1117004865827602499) (lf 42333143965709) (lf 42333143965709)) (lf 12684992669) (lf 8255299691) (lf 3260771)) (node (node (lf 47830836387863) (lf 7527091329569755938856) (lf 47830836387863) (lf 47830836387863)) (lf 40136939708425) (lf 139104933028021) (lf 963859940119330832)) (node (node (lf 1384489) (lf 8781541968785162420236) (lf 1384489) (lf 1384489)) (lf 16174948497) (lf 16980599005) (lf 1144000075715338268)) (node (node (lf 16376070325) (lf 1605700) (lf 16376070325) (lf 16376070325)) (lf 138003542139035) (lf 3195173) (lf 927837191689322542))) (node (node (node (lf 7527046286980775231620) (lf 1117009266760155220) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12819325087) (lf 138554572898476) (lf 3277173)) (node (node (lf 5972893705) (lf 5534662808028219293704) (lf 5972893705) (lf 5972893705)) (lf 1044945627757707400) (lf 136905775538391) (lf 878296495538143256)) (node (node (lf 7181033483) (lf 8559982882616152113166) (lf 7181033483) (lf 7181033483)) (lf 7852433491) (lf 140204511772862) (lf 1116982328389730334)) (node (node (lf 8120639543) (lf 134154512400466) (lf 8120639543) (lf 8120639543)) (lf 16980353243) (lf 3375425) (lf 927840490224205876))))) (node (node (node (node (node (lf 1138821) (lf 1080962877555081268) (lf 1138821) (lf 1138821)) (node (lf 8120639513) (lf 135255903092846) (lf 8120639513) (lf 8120639513)) (lf 16980353229) (lf 3522881)) (node (node (lf 43433863553039) (lf 1117010366271782998) (lf 43433863553039) (lf 43433863553039)) (lf 12819226783) (lf 69826438094895) (lf 3375481)) (node (node (lf 101165338640520) (lf 8781289765007005958152) (lf 101165338640520) (lf 101165338640520)) (lf 12249052440094493409292) (lf 140204310192311) (lf 810731500307120152)) (node (node (lf 401453) (lf 8781532962685419290638) (lf 401453) (lf 401453)) (lf 134705007206597) (lf 3195139) (lf 774711505823563816))) (node (node (node (lf 40134926016521) (lf 900822190994817082) (lf 40134926016521) (lf 40134926016521)) (node (lf 8254873627) (lf 8781695123058330501190) (lf 8254873627) (lf 8254873627)) (lf 1585318752055656528) (lf 3457357)) (node (node (lf 1187857) (lf 6641530511643681980440) (lf 1187857) (lf 1187857)) (lf 680003) (lf 1657386792661942320) (lf 3359103)) (node (node (lf 1286173) (lf 8560172030501967134728) (lf 1286173) (lf 1286173)) (lf 114912858267791) (lf 136905708437688) (lf 1144003925751349272)) (node (node (lf 130853696299150) (lf 115458787917846) (lf 130853696299150) (lf 130853696299150)) (lf 135804116164759) (lf 3293453) (lf 981877088682983464))) (node (node (node (lf 106507) (lf 1080973872671359048) (lf 106507) (lf 106507)) (lf 8389107765) (lf 1621357445551554600) (lf 3318163)) (node (node (lf 10403111059) (lf 7822194192156302082076) (lf 10403111059) (lf 10403111059)) (lf 47834058006599) (lf 16577880275) (lf 783715955024183312)) (node (node (lf 104464276209814) (lf 82472767504396) (lf 104464276209814) (lf 104464276209814)) (lf 5436416017) (lf 9372081034555501134010) (lf 918820090991370268)) (node (node (lf 11879686313) (lf 9003083047152732979222) (lf 11879686313) (lf 11879686313)) (lf 8120901657) (lf 3375389) (lf 981879287706239020))) (node (node (node (lf 86321394720901) (lf 954876381639639118) (lf 86321394720901) (lf 86321394720901)) (lf 4228341807) (lf 16846282987) (lf 3342697)) (node (node (lf 100615985504407) (lf 7822230229749414133804) (lf 100615985504407) (lf 100615985504407)) (lf 114912455614661) (lf 1117027414004367540) (lf 1116971880478695440)) (node (node (lf 7046766601) (lf 137448349712396) (lf 7046766601) (lf 7046766601)) (lf 1522266157712302146) (lf 2089087) (lf 819744752982736926)) (node (node (lf 11437512784544570728470) (lf 1622086) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1810525) (lf 3211559) (lf 981880387217866798)))) (node (node (node (node (lf 1204363) (lf 1144013272338382900) (lf 1204363) (lf 1204363)) (node (lf 16711622839) (lf 108864805060676) (lf 16711622839) (lf 16711622839)) (lf 6376087631) (lf 3293509)) (node (node (lf 43433863667727) (lf 1117012565295038554) (lf 43433863667727) (lf 43433863667727)) (lf 516157) (lf 140203907735727) (lf 3473785)) (node (node (lf 50029859676187) (lf 82472499068936) (lf 50029859676187) (lf 50029859676187)) (lf 114912724033677) (lf 1144050111280234678) (lf 900809545872900120)) (node (node (lf 12684992653) (lf 115458251046926) (lf 12684992653) (lf 12684992653)) (lf 134154714497220) (lf 3293443) (lf 878297596123529256))) (node (node (node (lf 84122371432581) (lf 963872585778118714) (lf 84122371432581) (lf 84122371432581)) (node (lf 104466222637210) (lf 134154512400466) (lf 104466222637210) (lf 104466222637210)) (lf 1990891) (lf 3457359)) (node (node (lf 10035389090457605750792) (lf 7822176175558769311768) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1613893) (lf 16175194321) (lf 3506559)) (node (node (lf 120958896808090) (lf 115457848393736) (lf 120958896808090) (lf 120958896808090)) (lf 114363102445710) (lf 69827377979483) (lf 774708756574732316)) (node (node (lf 3288719377) (lf 135249997512726) (lf 3288719377) (lf 3288719377)) (lf 135254360342678) (lf 3408145) (lf 1144006675268616232))) (node (node (node (lf 9597722763) (lf 927853684363739212) (lf 9597722763) (lf 9597722763)) (lf 12685107381) (lf 132506789159081) (lf 3473761)) (node (node (lf 5704491033) (lf 7896017197248293535772) (lf 5704491033) (lf 5704491033)) (lf 118211393167559) (lf 68727597867061) (lf 837748700024881168)) (node (node (lf 19596148776) (lf 9224065668171392303116) (lf 19596148776) (lf 19596148776)) (lf 16174948559) (lf 1711436586065756252) (lf 981874339434151964)) (node (node (lf 16174686377) (lf 134150754304026) (lf 16174686377) (lf 16174686377)) (lf 67626341195859) (lf 3359007) (lf 1144008874291871788))) (node (node (node (lf 112711552868493) (lf 1117005968225271886) (lf 112711552868493) (lf 112711552868493)) (lf 4228309023) (lf 16980517037) (lf 3375473)) (node (node (lf 819742003801809042) (lf 9371864822732938641460) (lf 819742003801809042) (lf 819742003801809042)) (lf 114912455614601) (lf 69827109511223) (lf 1143993478645571600)) (node (node (lf 127555698294953) (lf 7305586271203111387150) (lf 127555698294953) (lf 127555698294953)) (lf 8043744303020015894674) (lf 14093884496544902398014) (lf 918823944785068062)) (node (node (lf 135252682408119) (lf 135253218738246) (lf 135252682408119) (lf 135252682408119)) (lf 6241820749) (lf 3195179) (lf 1144009973803499566)))) (node (node (node (node (lf 1597587) (lf 927841589735833654) (lf 1597587) (lf 1597587)) (node (lf 12416524441) (lf 134153572876356) (lf 12416524441) (lf 12416524441)) (lf 8523604055) (lf 3293511)) (node (node (lf 96217938927759) (lf 1117024659922944112) (lf 96217938927759) (lf 96217938927759)) (lf 1564849) (lf 140203773255855) (lf 3219847)) (node (node (lf 102815008792731) (lf 108860778528776) (lf 102815008792731) (lf 102815008792731)) (lf 13758931085) (lf 13872496543863466033208) (lf 927825091357073432)) (node (node (lf 516143) (lf 8781695092272004923406) (lf 516143) (lf 516143)) (lf 47834326425623) (lf 3449251) (lf 900812295390167080))) (node (node (node (lf 110512261243017) (lf 1135009371618508858) (lf 110512261243017) (lf 110512261243017)) (node (lf 137451705688218) (lf 135255500439656) (lf 137451705688218) (lf 137451705688218)) (lf 1597603) (lf 3293523)) (node (node (lf 114908697059465) (lf 7527082313574408159256) (lf 114908697059465) (lf 114908697059465)) (lf 1459212463857246274) (lf 16175145169) (lf 684626312694005776)) (node (node (lf 10551960982613777399830) (lf 135249057988616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5436465229) (lf 140204713140467) (lf 783712101566103580)) (node (node (lf 7583703085) (lf 7748524306153106620438) (lf 7583703085) (lf 7583703085)) (lf 5973401673) (lf 3522833) (lf 819749701120606252))) (node (node (node (lf 24740152582155) (lf 981896874993221699) (lf 24740152582155) (lf 24740152582155)) (lf 12685058221) (lf 131957033337000) (lf 3162467)) (node (node (lf 151738242203676) (lf 7896125283639350624284) (lf 151738242203676) (lf 151738242203676)) (lf 117661570228418) (lf 139104933028083) (lf 927831143100301328)) (node (node (lf 19730382888) (lf 134149814779916) (lf 19730382888) (lf 19730382888)) (lf 14027432081) (lf 16980599029) (lf 1134996726765027356)) (node (node (lf 12617973941) (lf 115459056353306) (lf 12617973941) (lf 12617973941)) (lf 12765696389844770185242) (lf 3490079) (lf 837765199141748782))) (node (node (node (lf 7526974222789667537028) (lf 963886879429279828) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 8523341855) (lf 138554573144236) (lf 3482023)) (node (node (lf 963870386419851410) (lf 76974940848136) (lf 963870386419851410) (lf 963870386419851410)) (lf 128106595131529) (lf 1684412239320891446) (lf 756694357796782104)) (node (node (lf 3154485259) (lf 9076473702282449567758) (lf 3154485259) (lf 3154485259)) (lf 1744981) (lf 140204578889919) (lf 963859941058854942)) (node (node (lf 3825655861) (lf 1998964) (lf 3825655861) (lf 3825655861)) (lf 8389369885) (lf 3359031) (lf 900827139937992756)))) (node (node (node (node (lf 13221601413) (lf 1080963977066709046) (lf 13221601413) (lf 13221601413)) (node (lf 1531963) (lf 9003083072441500418116) (lf 1531963) (lf 1531963)) (lf 8523603999) (lf 3539273)) (node (node (lf 783713206245908618) (lf 1144050655733727352) (lf 783713206245908618) (lf 783713206245908618)) (lf 104466222612656) (lf 1144045712696787118) (lf 3441021)) (node (node (lf 6862900449933387776138) (lf 130851011411976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 61028197523471) (lf 136905775554745) (lf 981868287690825752)) (node (node (lf 7449468943) (lf 84672461881366) (lf 7449468943) (lf 7449468943)) (lf 103367511432038939215151126) (lf 3178761) (lf 927833893154439208))) (node (node (node (lf 900812294652502148) (lf 927851485340483656) (lf 900812294652502148) (lf 900812294652502148)) (lf 4094124061) (lf 66528037642281) (lf 3293529)) (node (node (lf 114910844559497) (lf 7527028272577902870556) (lf 114910844559497) (lf 114910844559497)) (lf 918844288368394372) (lf 16577896691) (lf 756694357259911184)) (node (node (lf 105014032031895) (lf 7305550241306580729868) (lf 105014032031895) (lf 105014032031895)) (lf 5436448841) (lf 139105067032763) (lf 837759151358033948)) (node (node (lf 11879702701) (lf 134150485868566) (lf 11879702701) (lf 11879702701)) (lf 8120901717) (lf 3277079) (lf 918828887084392492))) (node (node (node (lf 42334217707533) (lf 1135019267223158860) (lf 42334217707533) (lf 42334217707533)) (lf 16980091053) (lf 909419) (lf 3309923)) (node (node (lf 47832447000599) (lf 7822338313941447966760) (lf 47832447000599) (lf 47832447000599)) (lf 57729259986953) (lf 136905641074869) (lf 981874338628845584)) (node (node (lf 401449) (lf 115458116829196) (lf 401449) (lf 401449)) (lf 8855378520966094717072) (lf 16980598973) (lf 756694358199435294)) (node (node (lf 16376103093) (lf 115461874925636) (lf 16376103093) (lf 16376103093)) (lf 138003407855771) (lf 3260709) (lf 954858789453594670))) (node (node (node (lf 7527046286980976582788) (lf 1135023665269669972) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 17114325179) (lf 1957999) (lf 3342709)) (node (node (lf 10330573028832560988168) (lf 78074452492296) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1044949476249747592) (lf 136905775538359) (lf 783715955561054232)) (node (node (lf 1342130966160048138) (lf 1163278) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 7852433477) (lf 140204511707326) (lf 1116979577060089886)) (node (node (lf 3825639465) (lf 135254024044626) (lf 3825639465) (lf 3825639465)) (lf 14832853149) (lf 3408193) (lf 954862087988478004))))) (node (node (node (node (node (lf 1204357) (lf 1116991674574110772) (lf 1204357) (lf 1204357)) (node (lf 12416639157) (lf 137454926381166) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3547567)) (node (node (lf 25840603750411) (lf 1135024764781297750) (lf 25840603750411) (lf 25840603750411)) (lf 17114325167) (lf 13503521126143666798638) (lf 3408249)) (node (node (lf 12349284488) (lf 82472499068936) (lf 12349284488) (lf 12349284488)) (lf 1495245659191222284) (lf 1144050661371822294) (lf 819744752580083736)) (node (node (lf 499757) (lf 8560181040999756775438) (lf 499757) (lf 499757)) (lf 1098999269653364932) (lf 3219847) (lf 774711499381112872))) (node (node (node (lf 40134926082057) (lf 918836589504331834) (lf 40134926082057) (lf 40134926082057)) (node (lf 11585104751533025091610) (lf 9076843028238220197958) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1810641) (lf 3490125)) (node (node (lf 9346855575561) (lf 6346436649659320827928) (lf 9346855575561) (lf 9346855575561)) (lf 1614019) (lf 13577312605488242360368) (lf 3383707)) (node (node (lf 1946378253) (lf 8781532959386884407304) (lf 1946378253) (lf 1946378253)) (lf 131405666967695) (lf 136905708339384) (lf 734173611149213724)) (node (node (lf 130854635823246) (lf 127553416003606) (lf 130854635823246) (lf 130854635823246)) (lf 135804116066455) (lf 3211535) (lf 1080956280485314600))) (node (node (node (lf 1812062219) (lf 1117002669690388552) (lf 1812062219) (lf 1812062219)) (lf 4094009373) (lf 1621361843598065704) (lf 3375457)) (node (node (lf 14161207443) (lf 6715425576528734748700) (lf 14161207443) (lf 14161207443)) (lf 1468216364308684866) (lf 16846315731) (lf 810737552788455440)) (node (node (lf 104464276209806) (lf 82472767504396) (lf 104464276209806) (lf 104464276209806)) (lf 7583965201) (lf 9372081034554964132026) (lf 927831143905607708)) (node (node (lf 11879686289) (lf 108861986488346) (lf 11879686289) (lf 11879686289)) (lf 103972048106303450790821912) (lf 3391773) (lf 1080958479508570156))) (node (node (node (lf 95117487743109) (lf 963883580894396494) (lf 95117487743109) (lf 95117487743109)) (lf 4228341791) (lf 16980517099) (lf 3211631)) (node (node (lf 118208171548823) (lf 9371864818334892130348) (lf 118208171548823) (lf 118208171548823)) (lf 128106595147973) (lf 1135041812513849524) (lf 1134996725959720976)) (node (node (lf 7046766601) (lf 9076743917160580661260) (lf 7046766601) (lf 7046766601)) (lf 120410953392339) (lf 69827243729007) (lf 837759151492251678)) (node (node (lf 135802102669463) (lf 115462009143366) (lf 135802102669463) (lf 135802102669463)) (lf 6241869909) (lf 3260711) (lf 1080959579020197934)))) (node (node (node (node (lf 1335435) (lf 837769597188259894) (lf 1335435) (lf 1335435)) (node (lf 12416622761) (lf 8560181070686570725444) (lf 12416622761) (lf 12416622761)) (lf 8523604059) (lf 3342661)) (node (node (lf 9961593097067841052682) (lf 1117012562409111619) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1441185969646010416) (lf 132507191861423) (lf 3506553)) (node (node (lf 50029725442059) (lf 8559964864919107715080) (lf 50029725442059) (lf 50029725442059)) (lf 14027432077) (lf 2039929) (lf 918823944382414872)) (node (node (lf 103365905588364) (lf 127552879132686) (lf 103365905588364) (lf 103365905588364)) (lf 134155184283844) (lf 3318163) (lf 810740302842593320))) (node (node (node (lf 92919001391241) (lf 981886984287633466) (lf 92919001391241) (lf 92919001391241)) (node (lf 137451705696443) (lf 135254024044626) (lf 137451705696443) (lf 137451705696443)) (lf 1925283) (lf 3162451)) (node (node (lf 10035389090457605734408) (lf 6641602569237720039448) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 46734412161093) (lf 132507192074449) (lf 3539327)) (node (node (lf 990895282651873420) (lf 127552476479496) (lf 990895282651873420) (lf 990895282651873420)) (lf 130855844044942) (lf 69827377979451) (lf 774704902311346204)) (node (node (lf 7583703087) (lf 137449020801046) (lf 7583703087) (lf 7583703087)) (lf 135254360244374) (lf 3440913) (lf 783720904101576748))) (node (node (node (lf 10403029131) (lf 954875282128011340) (lf 10403029131) (lf 10403029131)) (lf 12685107373) (lf 136904835670185) (lf 3490145)) (node (node (lf 5704687641) (lf 8043591149838238384156) (lf 5704687641) (lf 5704687641)) (lf 963883583378350274) (lf 66528305913909) (lf 900809545336029200)) (node (node (lf 19596214312) (lf 107761535320076) (lf 19596214312) (lf 19596214312)) (lf 14027448465) (lf 14020088513050675216444) (lf 981870486714081308)) (node (node (lf 16174686353) (lf 135250265948186) (lf 16174686353) (lf 16174686353)) (lf 67626072694811) (lf 3408159) (lf 810743601377476654))) (node (node (node (lf 95118293049477) (lf 1117005965339246659) (lf 95118293049477) (lf 95118293049477)) (lf 8523341879) (lf 16174915757) (lf 3408241)) (node (node (lf 963857191877664914) (lf 8043735278220454035508) (lf 963857191877664914) (lf 963857191877664914)) (lf 128106595147913) (lf 66528440148023) (lf 734172511369134104)) (node (node (lf 127555161366664) (lf 82472901722126) (lf 127555161366664) (lf 127555161366664)) (lf 8929188018558074372242) (lf 14093884496544365527102) (lf 927831144039825438)) (node (node (lf 135252279746710) (lf 1720402) (lf 135252279746710) (lf 135252279746710)) (lf 8389369941) (lf 3244331) (lf 819754099167117364)))) (node (node (node (node (lf 873787397950750852) (lf 954863187500105782) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16711622825) (lf 137452107808836) (lf 16711622825) (lf 16711622825)) (lf 6376054815) (lf 3342663)) (node (node (lf 113810124972175) (lf 1135039058432458864) (lf 113810124972175) (lf 113810124972175)) (lf 1548473) (lf 1144046262788374734) (lf 3375485)) (node (node (lf 120407194837147) (lf 1114120) (lf 120407194837147) (lf 120407194837147)) (lf 14832738445) (lf 13872496543862660726840) (lf 954852741401444376)) (node (node (lf 385039) (lf 9076842997451894620174) (lf 385039) (lf 385039)) (lf 65426781003799) (lf 3482023) (lf 900827139132686376))) (node (node (node (lf 756688309946753156) (lf 1144016570873266234) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1548349) (lf 135255903092846) (lf 1548349) (lf 1548349)) (lf 133056612024482) (lf 3342675)) (node (node (lf 114910844559503) (lf 8043591147639215128600) (lf 114910844559503) (lf 114910844559503)) (lf 117111478853765) (lf 16175145137) (lf 734172510832263184)) (node (node (lf 10551960982613777399822) (lf 137448081276936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 5436465225) (lf 140204713140443) (lf 810737553593761820)) (node (node (lf 3288670225) (lf 8560181045397803286550) (lf 3288670225) (lf 3288670225)) (lf 8120901719) (lf 3277077) (lf 837764099630121004))) (node (node (node (lf 42334217674763) (lf 1080976071694614604) (lf 42334217674763) (lf 42334217674763)) (lf 12685058205) (lf 136355079848104) (lf 3195235)) (node (node (lf 1237015) (lf 7527082322370501181480) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 139104664576213) (lf 954852740864573456)) (node (node (lf 19730448424) (lf 137448349712396) (lf 19730448424) (lf 19730448424)) (lf 16174948553) (lf 139105067245789) (lf 1134992876326379548)) (node (node (lf 134153036562613) (lf 130852219371546) (lf 134153036562613) (lf 134153036562613)) (lf 138003542139091) (lf 3522847) (lf 900815593925050414))) (node (node (node (lf 7527046280383705464964) (lf 981901277938794580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12819325111) (lf 131957100478636) (lf 3506545)) (node (node (lf 1253401) (lf 76974940848136) (lf 1253401) (lf 1253401)) (lf 128107132035209) (lf 1684415537855774774) (lf 756688304778575896)) (node (node (lf 7181033517) (lf 84671925010446) (lf 7181033517) (lf 7181033517)) (lf 64327135158341) (lf 140204578824383) (lf 981874339568369694)) (node (node (lf 3825655849) (lf 2015350) (lf 3825655849) (lf 3825655849)) (lf 14832853205) (lf 3391803) (lf 918833290969448500)))) (node (node (node (node (lf 1122313) (lf 1116992774085738550) (lf 1122313) (lf 1122313)) (node (lf 8254890043) (lf 127556637229126) (lf 8254890043) (lf 8254890043)) (lf 778333) (lf 3375437)) (node (node (lf 927828394321764490) (lf 1144052854756982908) (lf 927828394321764490) (lf 927828394321764490)) (lf 1597507) (lf 1974385) (lf 3473789)) (node (node (lf 8043492070650799079562) (lf 134149546344456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12322920488879407095822) (lf 136905775456441) (lf 1080953530968047640)) (node (node (lf 131403519221903) (lf 107762206408726) (lf 131403519221903) (lf 131403519221903)) (lf 103367511432038939215052822) (lf 3211529) (lf 954855490918711336))) (node (node (node (lf 900812294652559497) (lf 954873083104755784) (lf 900812294652559497) (lf 900812294652559497)) (lf 8389107771) (lf 62129453998121) (lf 3359067)) (node (node (lf 936845489248256140) (lf 7822176177757792567324) (lf 936845489248256140) (lf 936845489248256140)) (lf 954873085387358340) (lf 16846332147) (lf 756683906732064784)) (node (node (lf 105014032031887) (lf 78074720927756) (lf 105014032031887) (lf 105014032031887)) (lf 7583965261) (lf 140204578857147) (lf 900809546141335580)) (node (node (lf 11879702697) (lf 135249997512726) (lf 11879702697) (lf 11879702697)) (lf 5973385241) (lf 3326231) (lf 927836092177694764))) (node (node (node (lf 42334217805837) (lf 1135019264605519939) (lf 42334217805837) (lf 42334217805837)) (lf 16980091037) (lf 1007723) (lf 3342691)) (node (node (lf 47832447049751) (lf 7896125290236420390952) (lf 47832447049751) (lf 47832447049751)) (lf 57729259970569) (lf 139104664330421) (lf 981863889644314640)) (node (node (lf 466985) (lf 130851279847436) (lf 466985) (lf 466985)) (lf 1728595) (lf 16980549853) (lf 774708756708950046)) (node (node (lf 1499191) (lf 127556503011396) (lf 1499191) (lf 1499191)) (lf 137453719216338) (lf 3309861) (lf 954858784151855150))) (node (node (node (lf 1171471) (lf 1144030864524427348) (lf 1171471) (lf 1171471)) (lf 12819292335) (lf 69826572574799) (lf 3211639)) (node (node (lf 101715094462601) (lf 7231763262812585050120) (lf 101715094462601) (lf 101715094462601)) (lf 1044949476249731208) (lf 140204444672215) (lf 783709902542848024)) (node (node (lf 1342130966965354506) (lf 130851414065166) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 121510330785989) (lf 140204243271870) (lf 1134996726899245086)) (node (node (lf 8120639541) (lf 130857453863016) (lf 8120639541) (lf 8120639541)) (lf 14832804045) (lf 3440961) (lf 954870335466537012))))))
set_option maxRecDepth 524288 in
private def p22925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5325a5c20d0a492d261918b4785d60b425a2cab7029907c640c81ef83e20a4c0f74b4387060afa5a0c16502ad2cfe59a837087af0f5c2144b3d803a0af259dca5f16492ce61c18b3786de2cd600382c09667131c1b94b3194b60ac2597c4650ce92cb61bd83629657078c071460584721812594c1c103452c9e17282d0964b05840a64b2380360afa590c197163f078c0ac4b1d8b2a1aa258dc19702b118b6316864696330b9c1694b17803a2c5615f82bd07fe10a2589c45508a22c4610b8524961f082c0774b0d85ae0dd415f4b0b82c229d2584c19702f92c1e058803a95c30b741644adf8a22134a330c66108552b5e3098362952308a4115829c8d4f102412f813086270c4c160469b85b60b2234ac15b02991a2e31a85de8cf712fc2ab85488ceb0a9c54c4669854a000a330c63506c519762c28a490591194e2b284f28ca309bc548464d83722b5a322c3ed15c117e610481ea856b0a8415a42b385420aca158c2a105610b2615182c88bab19442ea40038bf2000a2dfc5f90b7d168e2fc85a2878f19141e345b98c8a16e22d2c6450b49168632285a08c5b19d431646258cea189231dc68b0c75186634586188c831a6c32046218d3618822fbc69b0bed18fe353863e8c9719a433d45b78cd216da324c6950cc1167e34a859e8857197421544258ca61092323c64d084918f632584248c07192421246018c8e10921e3c63d078d0a3e301828e8b23180414740038b22000a1b1c2a506c5049e153812685970a8c165406f80de2bd2562c24515bd0af615382bc85830a9c160436f85560dba1b6c2ab06d90dae155836a85770a9c15d42d385520b4a168c2a905a10dc6155837086e70aac1b94689854e2b12327c25b0c9d181614784250d12181232ac42b0bb219522fdc5fb051d181e14786070c092c1609d809e96070ca416a4b01809a02c403b4a6f818a04ec31941a780a229ba0d2c1a5052a069a244c45b091117ae15185ea949b29242ed42fd80360bf2163ca4d058d2bfe28884f48d0719a4341469385460b1a32fc2a30cbd176634985d902992bf651f860a95f70e242704af9872a293a57bc0c5027603d2527c2a3149d159e2f281568913159c2444a6f8276028a333c6950ccd197e53781588c3b197c21545c38c3a170a26bc4d7086d2bd612d813095e70d6c0e780c095e30d241964aef86a22bb61fc842895d706bc2524ae989be2b9e200856295cb092c2a84ac580362b12571c0e90416040a224c449089600ea570c2af067a0c222d8c4250b6204e256fc3ef09a2154a2f5c5eb02ad16d62da861d8c0e187256ec6770b6719442d94adb83760d1c055430587d20c1256cc2a900360ba415e4a458d42172e32885ca8baf0aa406384c11489166e2cd85d695af10f41018ad594f212a22a3c4630a8d2afe0288abe809f013c00b45ff851e03f42ff85c18d161702569c5ff051d2b462308496954f2a9c1474acf8b821a2c2d745f58d4e17d22e3c5c702512b360d784a8959703a40824ab9899a2ae22d8c5cd0c8d165e2cb85b0959319b42e6c6a70b9919fe34a867e958f11440b6406380c6005a562c2f505792b0e32a842a8ce7165c339461b8d1a19d430d4ac18c321a2c3384abf818a005a55eca5b0c212aee0dd834709512ae612285528d0f1a1c34cc69b0d312ade2ef860d8c8a1832304c42b0c121a4c32a463380a2048a2c5c0030c6619a42c54ab58276047a536c5e30b3b1a4c2ce45eb8bd629b41644ab387460b52558c0c900a2005a557c1d302a12ab62258528955707140b54aa9851e145c553c5950bfd0b5615482d4954b013c03b4aa1884a2a842b64aa3884a15c4550ca8f0c8d2a7e1fe84288d4b1a943538696952b2a541f04a9d85362a6e14981a0953312fc21b45fd8bfa0a3a521c42b148605f254bc34b08512a561b6836f098e0f8a15fc2a7057d2a4e26185068d13166c32945958b2a1a222e3c4250b8e1a6c324464f880e01c409745998b32193c21246278ca2189a548c1f509e20a3c2b885fb151f1a9c35245bb8d2a16ea546c46308f12a2e22785289513071412a818e950f130c21b4a8584aa075a541c463086d25662e5828f0b32180a340c2a712b116a634085a8950315cc2864a7f88ca10da167c2a9059d29f634d85c694f7129c53cc28f0ce619d430046398d4e18e253bc66d0c531a9c3144a758bca055232bc657085529ce2f385bd8cd216f230ac6450c2917ce52f85e2824f013409345938b2617ca2f8c58d0be129c62c985ea94df17ac1658a6d8b26185a2d3c6950b4d29ae1d180f494d3185432285e8948f162c00146138c261a543184583856a18242c185818b02000a2f0c5930bc118be22e8a4686cb0a941b2406194b618ba021c04300c1294e0018a5302a118d632286348cb710ac1b2865b14cf19a43194a6585ce11422f2c42b0bca1a5432b4a63833a0562093c01d002d035609380d48b0f161c2f2815694c3196c2154a5f8d26176252ec0b1009a02822c4c5890005296e349860894b30564525ca4b0bc9163e215865d0b1b163c2c6800294af053c52ac00314a71764349858080c3049c0304a51809a005a527c2cb149b184c525c5870b0b16140014a498d2a184a523c42b148606022f7c6810bdd196632c842a948b0e8c1b94a438bde1a0432c4a418bda28fe34a85e4947b0d0c0dc843f094d) (ReplayFast.packedGroup 6 0xea65ac277053932ce176803899630a4c0a44caf84a204b25f2c14917c932b622e89909957109c1c74ca980ea096c03b4ca386de328c1b94ca7850a0522652c1c1018126060e9898099470fdc1c74ca1849e01e2325c2870af906360c6818b0539134e32584d2993f15cc2844c9d83322e6a64dc2db05652d6e16b8c9705a52bfe0b181e302ae2d6c57f4b3196620aca64cc2a114ea18742c785e102ea053264bc3910cc1325617782d28cc30a9433045c787e6171a637c26318dd2f3e11c8bce99030d246404c7d837631f2636c1af18d9324e1518002992311945434bcd84922f325d7c019175d0c1619a830498bf136c63b4205878a0812611c34718bd05c61fa8c2282df05c414d816e985311946144c0d878a30325dfc461177d2f2e1058bca978711845e14a8189862a025f0c4c317c12b961fa8ae4955b085c55645f984fe17e2620c2811881323e144857a991b0a240a44c8b843214a246cc35b11b1322610c810280df100c0374bdd97ba111a56bcb5907262b5a643c2df0565321610a8102990712ac2294c8186960af263fc295053607aa63ec34701562b7462f4c7b86f6196a63cc297053205b263bc2130a5131d61fd856298e706f40d04c71835e129a637c23903ea1642636c483094d31ae0df8c6984fe0682633c29b05320752102c2050a2d319611d81b30c0d17fe1e282050bfd318e245857c96130fd42a94ad583760d1c56a4a4387d6153232cc45d148517be32c85ef161114d623184ab086e318429a847298c31184255849898bf06ec2524c5d8aa6316e522812898b3119c21b4bb98a361142554c205078a2aa22fac41d177107962fd85f503c9315e31e8c558c760e72629c6070cf21292628c3f90cf5313e1fe812c989b0b4416a806185ae0e440304c4b87fa2f62624c18902992c260248b08988f08440834487833611742434c45822e310e1fe812e988303ac0a24c3f838e030a61ec04700050e161c284289877012c0014c3985a60d2c16a4c3784aa075261ac25d037a063a619c463097e15542a44c318c92176a55ac007000a2ad2617c45d08550c4e00e831282a3062406a81510b6f16dc2ee4c2d8032294232dc2a50cb530ae1738454985315cc24b4c278a36138a569c5c115a5309620e8275026d308e125854e94bf296c52f82b3019e053a5d9c3f717653086028813b14de031460fc11d183b0ff40984c1b85de0b4260cc03d006e305e1ac8428982b06ec1a384a698270a14246857e959f08141e280fd159e02b2608c2ab05520ea2607c2a906960cb2606c2050a29302e1e7836480c30d8c03082b298130a0c282857e95d309645744c0797ea12ec1ad803a980b15542a24c03872a0d8a600c97d13e60c744f24bff8512051a5fec4cd13552fee0e1847496fb0a1c5be4bf9850615ea5fbc31505fd2fd61ab84ba93bf27a416d89de97e70d241974bf18a5214222d1c5a30c1d2fbe07c802a97db0a04075814897d70b341964be98c6e0d8a5f3c04900052f96117811c967705840aa8b3b0bc52f8e1a6848f038612ea222c2d9088a1a4c30a86628b7f038c16585bf0c2d2f862b9850697bf001c524859f147e0b240158157072203dc0ef80f097bb28fc52482c909de055a5edc04d01620064580807517b3096c0964bd78a062d2a5eac36707592f4e2328a9897a3031c1d284c506dd2a2e10b8a8a979f098c0fa85fc979b0fd402f8129148a15425e5c0e502052f260ff84cd0a292f1e14185050af52f1610c810691b3073c06148bb8206041c344838d071e031c1d284c507ee0dca454c8a911b2033445d4b3d862a2cf25e1c4ab177e2f061438496977f12ac24d423587f20ffc1b84233895611da0eec233052208d20edc1dd052e076a5bfcb7f094d2ef618d869297770a842c74aa1883a09d45504bb984ea15ba5dbca8f0add2ed606483dd023d2ece1b383e0976310bc2198543023615125d7c0b1007117260948adb0b2e17225d6c205078a145c25386730d192eae0b28154964b129c56e80ac8b2704b403a417f8b2605fa52aca5516492ea60288b049603006458045b58b6a0b825d3c43d168b2d141594091809202425d2c1330322028a5d1c2a30b1d171e123805f0b8d2e8609a859b08492e7e0d68b9e960f00645834b9f826e02b45cec5970ba52e6e0b181549733040c01c45f182da00ea0bec5f102f92e5e0e9814e8be7058c0a685f302a92e56230843697272b5c16544f38a2213ca5c8c45d02f90ac618082b0971f06740aa4b8d808e1632304c60905652e2e3d387ad09021e225c4c7ed08fe1f9a5c3c19902a92e1634c860295772aec56e8ada970706640ac45878b0e176a5c0c5a30c2d290e0cc8a4296ff19cc355417d808a05f232ac1890ca9184616c861096632af434946118d262cc43084b7d892a15fa5bdc3f707c52de6142814696ef00d410a810696eb131c1ee80c906e12dce13f8b71841607b25b7c39305952db634c85fc96d709ec1164b6983c6055a5b3c37506dd2d961ee80c916652d8e116854a83b30a6414d81d896c309341164ab185562ac25afc3dd0a952d761908a77094d2d6e34185e696570e5c5954b5987260b225abc36305ae0e441694b5587220b2a591c39109ed0bd617a8b2296a70e8c55982d3069601f61eb8b3280f301f4002807896a3131c1eb8370969f0c8c5934b4d94aa)) (q (ReplayFast.packedGroup 6 0x1d343aa86ef0e521d4c39d8d9b078a290c34e85950b82303428c84e909de10e4220874b0e7e0eb417f80d7003e03f2087c4c9084e0f942198013001e10bc6d0867b10ba224444d83c5021e08b41178109023e14ac6cf8542821f20843d5889107ca20d4087823d04c604a40ae89588cf713241f2842f0496154c34e86a10b2a172c0948109045a19ec087881b111a303427484ed0af6224a087c111021e1ac45294da180260024007871b0e46092c2a986a10b9604a40848111045a1c2a6cfcd9d10e2025c245832e9b3b103419a8d549b3714ac298822f0e790e06009838103b53666213838503b5365e217840107fe11e25b0c27b16c132ce0048cb29b2b080c21e85169b2706ec0564d91987210a26c0c0ef1b0203d26c7c13b01dd363608f8251045d362e0ac8a7301c53626204825f0259247e0e9891e99c3130c2328ce09b0f0d2417882bc9afb0af41a48b149a6713041c18d329a7b0aac6be4b17861a2c5a177c2ef007532ce1768d3d196529a60aa8a69059536161a583571851360e004800b086d2e960e48bf496572cac5d28b1e987f01b461f404f8032013a6c0c20b020d35fe1748cc08573001c15c461386ea184a6bec4c7150535ee15080028ceb118c33a4d798636293a6bbc2a31497292c0aa48c5811a293a460ca6d0bd1228e46088a3019e23126bac1a109391976151865c85730ae41b84d73891e068a6b8ca6d0bbd35be08e83e09adb13145ca4d6b854217ba6b4c16b08a92ade0cb85f2955f2abc1be8ab70569359e0e580c29acb051c148812c9ac710042144d61850203c40a14d5f81e205126aec50b0af5356e29c857a9ab308440814d57857a0e222dac3c1004a11042da80ac9aab0fa4320c6030c820f52170c2c505c1354e16283208e0303940a446fb8e161bec00b86f902e61bf237dc6fb02e61c02385c7090e16005a6a8c25b031d353e0e2818e999709fc6654d4d838e063a6a3c1730ec11da63b38769002d33f6128822c959707040d046878d0e146205fc35b017d184612b81d4888b096c14e81c5038e00da1c0c3811a8d0b1e1058aca80af058c16c8611088a1a4c598861707da29c40aa82c700ae0cfc18386270cee06645754cb584e204da5a0c207196929b6152858c942f30cc1fb83e093a72d040b28a6d19f900fe05e816905ee00fa333c9d314220f3c50b43e387f20f8a244c6670911352611c8d489a970d6c25d4d4983fa17ea52fc299025902fe0e780be8b3b16740b08a5f0055351e26083709a8b09fc0e1829c9a87041c0764ae788ee11cc12e8ae69a8313041c1836e9a7f0fdc2144d3d869e0b42699cd33057d34ee1ab84729a730a040f64cdb89c6142c12b8cda9a6f0774117827b023d34d612681d49a670b0457783709a631fcc3fd82c5100134be0cc897e8ca310543284d2985461632163c2a3058d31b619c8c6c9673130459c4d158422075a528c2a914a1309e127822c97d315542a1406186522c0c03082d08cc312f4613438d8cc20e346754a8d8aaa2a32479c4ab08a119861bc8d2f009634a45dd845d1a0e324c1c98be88c13155423a4459830611e21d8c4bf1a290e361bc86611a5e0e5400980151a52116454389f706be182406b83b1055a34c4264838d03de078c4794d318026005454c89f49a5327e46948ceb08be19861bc8d2f072a1982697c60913c9330e16b8cc29a5334a44fc4d2d87260d8a695c6990aa534a60258d2788be2eea678c55508e5313623189f88c133134304845d13e531361508c4d19e20ca45f3897c9a4b12ac22a4d2383aa084c2704d21841207b268fc2890afd2e0e22e8b829a3b00f401c81cb02d9346e00a80131a33118c54c4d17830611da68ac55509cd298e5258a6281c303e40704d09897a3422689c045127d34461fd84728303066c0c04b5786ee2d5a2dbc639073d053e2db814e9a13146c68484e308020e22687c4e104b20752686c5710272342e2cd86ae989b0de46264d098a361392683c015002627dc64889f28aaf13942718557071134161948c1a9707195c0f18a3f1705340e13e857e9a03139c27082130a4d0ac616b82b08cd30de464386690c1d33ee0b18cfa99ff0a1c24a857c99e30de4678461b8a2e186c1704317861e0c5a069c0f901a533f616f8bee99f7292c5c74cf9864a10a267bc5e5163533d6022895099e715f428445838542160a678c6370c1e2d5a5adc60d0c6a2d5a304c37905422d6c3044cef87c2152a676c9a3018e27ba675c9a3018a2722674c20d0a512d360b18b4c99cf27bc672c0c913912ef6314831e8c47189432342e385c61864311460986f21822102c595040929765de8a5c99c701140c48a5296ab0c6c5aa4ce18ae6152a66fc1631891300e0c48aae82a3074c0a846139986184c6014cdd8c7e0f522c3c587029d336e10381d48b5301242c740938b52024a664c31b19912e361518b8c99b3064458f4c3d854630f266bc0b100e533561bb8b448b6f16dc0694cd38bc22e5a55ec379157933460588007175e333e642803a999b109c19545a18b422e5a665c1c10539168e1bc816701f20b7c64385a3005533260c88a5c98f7117463d4cc7850a0512662c37905b22af61598abd19870e541644317862e10a25abcb57056533061d182d2997f07240e780768b4316842ef4cbd849a075a65dcc3b1973117430e4cb785ee) (q (ReplayFast.packedGroup 6 0x128e0ca8033080a17f41ff810f0e6e128c0e684330012003c217816d02de0a4c10b847909c60e0403a80b1034226040cb87328bfb1d540e6810f0e6e0f9421984e70e922ab43a983bd044210e40b682150ac3033c3774405832a00cc25180130012003c1fd840508da01ec396855b0312206c09089570e79128e0e6810f0e6e0f9414b816d0872112c22687530e7e0f0411085610ea908860ff8ab9099a1a1a019c10f0e6e0654219842f00661d54239847507fe0fe418b81c509ce1d243a6818f09a2093c2a4873d0a62282a019c1950ab6002420084050582043c00983fb0e9a10bc007843306e21cdc0ad85610abe11dc40d8183038a04840c7866700ea290c0a680a50e7e176c019859f0052247a0cac10f0026003c0ca83fb080a087439b87290e86156c0a581fd0e5a097440d81210e7a08e40ae8163044211b43a88a79067e12a210ec21d0abe0f3e0e989f4843b002420084050582043c009800f07f610cc1b887fd1006087409087f10ab6199c2af8376843b0fec129855b10350656087842f079e0ffc1fb87cb043a202c39b878f049605740af81630bfa0654124c24910350656087880b07ca10cc217852b0a86154413e869f0d4619cc30381950f9e068c23e848d094620122fec10f0e6e0a5414c881b079b08b408483cc843b1f2c1e783f707fe10bc1f2821d02ba057c0b1847908660024007842f049e0e0440d805300ea14ac2a181c704fa08b4084842f08e60f944158755048a154434c89f10956068c2fe8732905710bc23982430252172c53e86a115ca20ac25589f09057068c3f585fd832a17f210ec433085e1eac3948245043a3664127881b0a56150c2a8827d0d4208b42e581090251206e009800f1a6d08760298189043a1e123e5c3cf07ee10cc009800f085e152409087cb0f561ca43c989490f491f2e21783ff08f20ffc1fb815d02be1f2c0078013024210bc219854910361d5441a88910222272240dc00f00260fdc09083ff021e0f9440d824b10561fc44018949822214c44e8482b82c6057c0ae81d30aa61a5c34f86a30c5219cc3038195044220bc41387d50a5e31cc0de847d00fe128c4188d7310520c7e2068223866a0c7a110c2210446274240dc3f70e7a1d3429889f88f97043c1f2826105220e0402987cb10361cdc12281d316da154a40dc10f07ca092c2fe869914fa154c572812903a608943f847cb821e0f944058755106a2244121811112b204a233dc00906220b021e7c3cf021e10cc27381d310161cdc3fe84cb019a0dec1be88070e062f146458c8904320bd42928bd113b90f3e08783cf07a31e3c39480d10f3d0f3e087815d02be058c1e783d10b8b202c068887c87a3043c1f2824b0aa61a7c35186730c0e09840ca85330866139c2178a0107a2068c2978bfa8a671f3c06887dc8a5f06f40d143d188fa12ac251880501a221e21e7c16302c2057c0ae810f002610cc273842f0e6e1d543a4814b048a247c562872d14021a8c17a860713c209840ca83790e6627ec0de81a3046a12ac23943cd821e1fdc405824b07ca14ac1148bcd15ca1ec435083810b96014c0944249849e11e210ec24f0701043e219842f021e294c0ed84e10426366c628824903120872124c00f0026365c6cd83f91b46048410e8433046a294c08781db09c20f94124875510fa20d44488247022204a44e583cf0b8a0f341b085330b9a221c44f84ff075a15ec64780d704c204d43bf42499b2e366c1fc8da3021e0f44124882b10ee044429883ce87a3003c0098d971b360fe46d181210e7a0c5c4ab43cf801e004c6cb8d9b07f2368c09083171299092610e82491b360fe42198a53021e076c270821307ca0f441e781d5052219ec298852f0eee224c133810b0af604a427f85010b8a220440d85cd082e037c09a467b8866294c08781db09c2084c1e883cf03aa0a4410e82491b2e366c1fc8da307ca20bc3b3852d0822043441b81290af6171427484ff0a0218e4416880f06c2037c1d9839c879f0f446cb8d9b07f2368c1e7867b0a62033438d467b8026002400780cd0e150f3e00780131b2e366c1fc8da3024210cc529810f03b6138410981d50522051c10e8249099219ec1f281070f96317421983d1001e004c6cb8d9b07f2368c0908235129220bc1e7895c87a30874124800f0026365c6cd83f91b4604842198a53021e076c2708213099219ec1f281710d2e1a8431f85cb025203340ea829107a220bc38d810b020e1ddc0a389570f9700240078cd687a3004c004800f0222043438587691912039c416840b06c20f4210ecd9b07f2365c529867b0f96369410e4a45948a05c26d1c013001e368a6d2ca531b3610cc08781db09c2084c2178c519a6a314210ec013001e08743db8da3849a34da10ec7c50e5a004c007821d1b3f0444298812113a1366e529867b1b3310bc23c495792ae252611289489b2f10cc529810f03b613841098610939b02043994377822227341bb89ca9a4720d441984cb1055273608889cc94a7157c0ed4a438e920abc3a146b1806a05aa34ec05900b61eea33dc1db0abe095408784331a450e062178380821f10bc1ff8401021e014c6cb8255070311cc0e4818e821f0fdc1c08d99080610041ff842f001e0744213800903b611e423984c909ba060c61b825503920a4c0f9820f0422081c0c78075021e) (ReplayFast.packedGroup 6 0xbfc21485210f3a1064209840d0f5a1e8c3d2857b0a6e139c1b383a9164e0e22290c521129a154e0b08a4288b30d9c27343bf907a0d6436a4309804a1c3217fc21704320bfc37a89570e261acc19d83090e1e25342908a4300660094302870c8613086435982170dea084c381820d0e0e253429084c903e60a5c1498309077e052c37c43bf80260024007846d0aaa1c7c117870b04c608e4521816715a90c2635981b703e60a5c14d8723048a0fc418486f9031e014c2a9869f0d46165c30380ab04d601fc54e86fc86130c04217845885ff255c4a685210992085c109829705362464184878f0f3a1af419d83bf031e1e1450e879900ba29f426c82fe943b00cc302c35108510efe10b83090f3a255c35e833b1232253429083bf17ee1e621dfc053042e1af4109878f041a1e444a685210992002400781f3052e0a4c180807705fe13642aa846d0f3e08bc3d383bf07da1e4c0dd860485ff0c04217847305fe1eaa184ca1d1232255c4a6852109920024007842f042608340f9829705360a4c01086c90d8e1b5462e805317ee1b4403b833519ae1364373847305ff09141f883570aa60bfc34f82ad0c4a0c2266bc6c70866139c36b855508da0efc1f6822f0dc21b2c0dc860584c618125fbc35117ed3176363818f02961b0250ec919129a148410b8213143a13645218a7d8f1e294e067879e943b10bc41c83511a7524664ab894d0a3a148410b8a7d143a294c48c8027158b008c35e491985a2248448a891914860e4c1d487a294fb0b444ab894d0a42085c5628bfb0d7a008c53e4c5192260b6448a4ac5929a148410b8a538f2a290c4e5c021004e1b3a4abc94d0a4200cc10b82191396255c50e8a530dea2b1426c8bcd979a10a25fdc9df14852f362178b7386b62d0e1aa8472958b255c38680330e2e10a41ad83550e3e1c3c21f82af02c22492529c21304320a5c14d8a53031e01a40368ac509b21d243a6c7370e9a1ff2562c033085e11cc55cc35b0851294e10982170a4225344e5895705a22874529878f0fe6009c5214a5394a61e544ef8a7d9226245416c891a93bf277c4ecc2dd05be2762529ca43004e052c3dc4a4382c6246a50ec00916852856085899c939700cc4e589dd86aa10a24e8c791004e20424e5c94d0a3a14840198009042e084c1068219052e255c15e82d11aae0ea44e5870d0e1e1c5c38c8713055e0b144ec49cb85a2002415e801301e2272c4e889dd0fe527464d88a0b004e24524e5c0331a6227744e58959026201a44e84a0b8f2203743d14a018f7e0b143e149dd819e20fa4e8c9d1058a1e740a587be93a31e8c0a587c2936f26dc40c80d90ee926de06d80dd0ec926c64d889b705be242a4e5c9cb058a033443249cb819a21d24acc73f0e960b143a34749819e032c3a449578066305a4a6c0330012085c10c8c189293305c01e4839806610a2415c6f502a61bf240dc34d08511fc609a8d0b0ad917ee0dc85fa8f97105c20e88888a2b133c0ff851483bb004c00781dd04f23632343c03319f119ee105828303d9158629b8472889b10bc1eb8aef095a11cc29b8496880f00cc16883f7864610a21e7c01301de2dcc07a43cd82c235da0bec18902f90d061a083f10156154434c85ac86ef05bc0198009001e00bc10a816d085207141a48076849303442b042358866076c1088d0e843b0d441a98450832b1e9c3d4843b0f29061643682c5108d05766b08146821f094c1174033821e10cc00980090066100c20383fd0812139c1608371079e1ff40ae8a2d06f228520aec033080e043c1f28403081210cc273842f08f211cc0e48d5100a601a41e787f70d8e0d043fe880b0996201c556878f02ba058405785ad0c420df41844033849200cc10e842f030a0ffc1fb8479032a10cc217824f1036150c13e83cc832b043c1248033043a10bc0c283f71006003c405843300261fc42a48d9e830b00cc10e810f0492202c0ca8433085e139c33d87fd030a0714343818f0e7a0a4414b816d046a11cc3fb8aad089a12ac40387f30346132c15787cf0332287211ac10f0866004c11a83f906ed1a1e08787fd062e1a1c3a64185821e09243fe8033030a1d3606687028e7b07143334185821e09240ca8b770fe60854083802f0d8e0d1400f87fd086600cc10e84e71016092c1f2842f08ea1ec45568189030a201c05784cb1a5616b2333c24f031d0dde40184330026003c21787f10a9204841bb8666849300cc10e810f086610bc124847307fe139c1e74687842a0024007807b00ea07142fec02f02d510160e28474849300cc10e8195021e10cc004800f039a09242fe821502d605b4017844b0dce138c0e980d110fa0ffc42e8075080917f6019821d0492032c3914249832a0734019821d049210e40b68293052e08541f2842f03a6032c068871707fe0fdc23c8da100a60e02124c195039a00cc10e810f086609240b6821709c6128e0e98a00849306540e68033043a043c219844b089a138c251884704921a7c31285fd10b20ffc068887a8bfb109c1f2833d060e014c02d86e31ace00bc0658720849310bc5628ae510f614ac1ff83f7111a14c4124883289470f94004800f099a08841e083c5077a1c3441f821507fe05ac41c802f00ea1b3c202c05b12a900ce0ca810f07ca1cdc01984050eaa128c21c844b089a1d4c39f83c10441)))) (q (q (ReplayFast.packedGroup 6 0x135612c84da88cf20343fd87630f9e103e1388a76877303dc38583b8819f20e4067426f839a05b2123c4d90a45086610c8526842f085c0b6423187da0eec32386250c8904a616c8908821f05840b18938819f119c06784c318b1033e2338c59097a13ec27c84fd019e0a5c29440cf89aa12ec2368c8b18be158c2008409155a14a406788af1145033e2b184010812043c4548129117e033c450412981a2032c456410f88d611b463a856307ca1004204865108fa06c4458814b09d2043c46788cd11962294463840f07660d8413780dd0ae2366c1ce410f83e60a4c274824700be043c0948109046223a42e58607019a1abc477840f0ae1172e45b81111165043e0f982930b960a3c08788e89163052c47888d1019a22e2328c65111c223b40a588e68ca311f432888e31162230a328c8bd11ae22d446488d50ca2234a45ac14b11d6033445a48d791be235c46d86518482194245ec1b111ae237406888bc89ab0a6c294446788ce10dc26a8522976f09a45db8d4891d309a413788e889b7084c26d81d6967f09d42b64a45948a2cfa58bcaef162d2b7e1a984288cfb074c56f816319a619f2167c32505ca0b3a6e0c2d90f292fa625f846317d136fe13e857c9b7b0dfc2144c4b80ea312c03b4459898214f422c4dbb86960d6404f4db985a2361c58a42b98706130415d82b9057d29be6508a6f04a204c26dbcbc50a1536d60198d90994b0d3c6524db388ca30a424e81c318d101e603c8479154a36226d8caf3018236be1aa847694ff131c1558a7e9b5b001c6d5c3a106e60dbc61c8d3e979f08e45e78da98bee089a5cec0ab173a35ca5a0c24d1681369e1a484289b4b006c17a8ad918360ffc6c384289b470b9c1d082d28b17162c1b14da185220a640d0418180920602652c09919492a6e0df8a9b02d52e460cc8b909b3f081c0f6829103ad366e31d86a8970307940f3850a80572e040154d9985ee00e2618c11f1a560482510cc31088d26ce4d989bf074628824d9c3a1074a26ca6b0c0b5013d2c8e24e82d50aca2c8a2a3c28902890ff66c4812d07fa151a686c4151ac133360e6820905392e7e2b984650931108e0408271083e108c5cf4c2b868a356a568c33715a12d762678d9294ef107404684851a19255e636808d04e2255a19cc33916b90c8619c848318da29dc1904b1d881e09bc276856d163a145a59fc3f5049604a259ac26d083604e217ec2870af5030e1bf82bb1622109c166831305822cfc17e8005003610b426384c5199a030c2478ac988e630d423b48d9984a2b2460a40c3884e0b34666832d166a23640618499052a15ea59ac09d191e3182588cb3506d929965328b1118550bf616082fd0575147e60a8add0a3d2c160088b049b2f085c14e4b0984962c226c9c1ff0a31363626c85289aef0abc1814d7384ce04da6b0c4eb0ad9239626c8524915f22c445780cd11c922c606880cb1161356e04081ad0159354e06c81f901f914561de85149a6f0cec0418d369a770d842058c569a6f106c2d84d3184320412695c27b0291343e072814499432ad455f4c3f86aa30fa5dec25119412c9610c8524867f0cfc2524ad18826354a4e8c4ff0a4923ee13e8d5a8a3f0d1c6c942ff86922a7a106c4ab15a1079647d8033042e083410c81e50e0e2a5c4e88213041a07943f7821905fe002410b851e83cb23ec0f282ff0066085c109821908520ccc1a7834b069a29f4184891f0d8e2014592843f0fe52c960db8b2517790c264e583090d6527fe0b189fe924324844834d0b8fb621ac240887299af300443446fb8026002400786fa9243078c4904c5d902a054c3ed482b90561c1a47dc8fb10712fde24681a292af2b2409c48fb92ae0864109821714fa23ec5fb820d0fde079414d8293177a068c5058a4297ef0864109821714fa23ec381820d0fde0ccc0f282ff002610bc14d829306b20d5c3638805036e2ef40d18b25092e10e429184ff01e2200406e8388977b054c3e74b2585360a4c54e81a300fe11f45924a7d801200dc1ac803c941712bc22a495782c207924a6c6fd00421b124a4c42f095e126a28fc03d123d079610b80330012086428f894903ca084c10b878f11f70bfc48f451f842e0794109878f05fe002410c8037123d0ee635e8009006e1e7437a87910026003c076875d013e036404188fa83cb085c10c86f504261e3c106879103e60a5c14d829310721c3c3ce894d09d2147c4ab835906a20d5c35e87990f4e06ec53e84ff0f46282c1dc8ac50f26098c11c81e4958b08b41178541021214ac6ce87a494fb1e9c35e879d001e10bc3d6849708fe068c3c480a1134b02144bf49578dea1c3c00482d10f2a008c35e8355057a277a4a6c21704321bd441c870f04261e3c10682ff05360a4c291894d0346255c22a879506b62b124abc79d001e0d6417580a1180125364a684390f22004c2178297052611f45a484af09360ebc3d38b13153a03b41ac813b0d7a08b40dd8c150f2619cc637494d88721e7419986f50f22004c217829301e21e8c5058413135a13c43d6857f08fa12bc24d87a716262a741ac807f0d7a30545de866c923326841c989a48e1f0d3c1a5870b8d7a1486011879485ff00cc2148521042e084c3c782190dea0bfc217834d069211cc26c8a528a3b10bc23b438982c6243a17fc51d006610cc10b82130526) (q (ReplayFast.packedGroup 6 0x2a4c0f284330a1a13a40198435002614ac005827f03d6035c20f839f081e369c210887f152a04243f84421802603bc0f284d911763632207c4e90866143454981e505f2002c009827f03d6107c1cf80d7006610bc295854b0e72094c11681090fe2103a20fc033066610a21cfc4330a1a2a4c0f2800b04fe07ac06b82f909d210bc295839f0a96094c11681090fe2222444983b307ce34ea1cfc01308660dd41b78a930a1a0794005827f03d6035c3e5832105f213a4019852b0a7a369c1f081090fe2232c444883707da0ecc1338ba080170c84007841f15260be4005839f013a0d3c195400b973e0d34255800a883f0c84019845a881f21fc26c838a873f0cc4190434380120af4430884b10fe0cde15788b686432a4c17c81e508661434274800f085e14ac16a83210a96094c13b822d03d6042406b8337093a028c1a187f1180221ca1a1c00f014610bc24e82d518021dba19bc00f1996351404f8c2903490c8654982f909aa10cc28684e900260024007852b0a7a0e7c130829504fe028c19087690eea1e0c3b787630ec210542b684850d5619cc19b875d03562eda19bc1e502da10e42258c6d0ef10c86217849d03ca1f2c207816b02da007c21c844f089623241908b3f0d521aac30c8673066e1f6c41e886b068631c219bc41f0fc21f5c1da833705c10c863e5888910e61fb44258899011a0c82207c7cb085e127426a840f106e21cc40687ad0fda06ac0468d490b9a35cc084810b1b121d62207cb3f151e103c20f87cf0f1217ec0dc81b10fce11b43d7441f811a12144bf440f90521fec3ce87db035635221cfc2f90a7a2a4c26a81e508661434274852b03d6035c1cf841f0f9610842b88275167e1ab454785d5027201fc6d981a50a9a119c12f829d035217ec20788291a921e722fdc7d51a921e222b8c837101a1d643d682670472097c0fe85fb08da35142b845fb90e630a444c85fb0b9a04e403f808d034a1fb2210c41f05f22a4c0f2852b084220dc3ac825f053a07140df85718f9a05cc3f644218f9610cc28681e503d6035c27487f104ea2cfc08486ad0baa04e403f8c6b1b12153220fca9305f213540f284e900260024007852b0ed21dd43c187270ec609a420a825f0ada0a74547841f0eba07140df8d470ebd107e0d482691a910e7e00984330a1a2a4c0f281eb01de035c17c853d09d20024007852b073e107c35884150ae21084274852b04ea2cfc08586ad1052175420781390faa01fc6d981a48ae314ac27480d70d6210541cf801301de2a4c219850d0012003c3f884218ed209a42b686ab0b2e1dbc0078bc516ee007c018875d0d76027c19d81b71b66069405680850ec1107e17c87830a7a20dc08582670a5608f4219850d152607940f580d71112105c09a8da90b9d0e7e20f88890f0620dc439884b082e099c08582c5076a04d41cf863b0ba1107e20f86b1084220942b8876a8d631dd4416857182161fc2210c0130012003c1da84210ed21dbc13482c50ae215b2210c3b50fe22cfc08586a9105218ec162839e85f32a4c0f284330a1a13a4019842f0a5615142a1827703d6035c45e8da70d620464577841f08420be442488870efe21c41da82c50ae22cfa210c7270e96107c4ac873f167e0ed42b84119823233f220fc41f08410be63588033085e10cc2a188bd1b4e13a429583f515de0be4210c421082a1064433884085f32a4c21784330a8a150c286827703ca07ac45e80331b4e2bbc1fa824b0d62035c274852b113e0be459f489f8eea1dbc2db876a8d6300cc21784330a862a4c009850d03ca151413b81eb01de22f46d380d709d222243c1889f10e6105c466822d184e0a6412682510f9a20343ac83f50b6e212c358814b0f5916de1da82c5066e16da466c0331b4e21cc08c8aef08521d64425833307ea0ed416285b78b6e1802465c76d10c21fc63e582750fe123266858b89090a120c44c486790ce1dbc43983b5154122f62178a9303ca10cc2a2850d04ee22f423c48c78d761bac20783be91870bdc5e248bf864e10a245ec24f031a0e0245cc6e108761b8a45bc16102c6249245ac28704f21512459c27b0236051a458c1b909510c861628320915f09dc0f648ad88261a641d848a986120e22452c1190c9d228e0408994914304cc1c889b701be1c1a2a6c7590e66103c3a344fd839212ea25fc6990a990ec61da84fc8427155425f84e10762084c61b87a08fff118c2aa84bf03922a4414e85490a8a15d41ed8429096a149a3fcc27703d51fd61cb81e310311f06546855515be11d23d9c3f907c11e8654684630aaa11d41a984bf09c20ec4576821317d230cc13e824d18ce0a722f6c01914a112262808bf888b72a5c169418188b606040cd84890bd91ce626283728e6306fc13f81a28e572e1c5208b908d5f0b9c6dc46a58aaa0af45468ba508e51a0604f8cc7014119461558d6c8b97059c25145718d5218ec1cf40f381e603c40628146842f0fb410b44fd868a180a27cc2c50106262a204c2c513610be63528550842f0cf46bb40cf84521512008c09516f1002e067846d054e11ac21484090556100426a821705520be400584f90f420344395400b8022002c03d87f50ffe1fe43d98739055e017c34044f9819e0a9c155840108521024236814b0f820344398440189b210041c34217839a085a26dc1d31355) (ReplayFast.packedGroup 6 0x9a6134827502c21e8a13ac299085e33340e2816f043a11da134c2990fc230e40ef8775001e09a40ad8ccd039605bc36d809d08a2020416b85eb120109a63f084b9047b1e8c442888308a610f40cc893884770ccc0ef800f0322069439881a3038201fc6dd809f0f4606a436d88410636197c2da41f18016004c06c80f5050603bc10581ed0ae605cc3f081930363065c6974193801e08ea0b9c1b1034503663ba800b086607c40c9857503d6206428580d902e508ee05a809c836302f4004800f034a06fc6dd803a82e707c400581930aea07ac40c85730eea05cc4168267135206643f081a30a5e06fc0e081c30f861e8c36d8883030e07dc0b18ad48327064c44289a303de108206cc0d907ad064e0f7881902e6002c11d81b10a6e064a0d8c50f03de20642198887047a200427184cd036108f63ba81ef103203646ac8718847707c40b9882d0eea002c009800f047614dc11e8611023a28543a5423d910e143c2198269100108ee0f78193103107c63ba8173105a099c005800905260a6c14b81f303ca22140f8871904ea2004103820f136e1e8c1cf82f9047a08ec11f874b0f86221c0c7806908da00dc2298552873f06ac0dc87e117ee220a17cc3c50c0e17fc348801f0aa610e40ed84c90a3109d60f8871903ca221414d82930eea05cc4168267001608e413a81ef041213a42b987a303461f840d58aa9087210f4220888317ea210213ac1d103e21c640f2888502e6002c2198819136e142c0c98537110e09a62718bfc83e307944428173001610cc10582111032142c40081930a6e221c27184cd135606c60f18a08832720b43ba8013001e22040918113139e078c4ce4173801614e4443826902e60be44db8719032607941088274832709a40058539110e05cc17c89b703e105ce3ba800b04fa1504440839f082214e444383eb0a56064c44281e503d620641368d35100209140fa8172832709a43ba800b04fa1504440839f082214e444383eb0a56113c40c89b704da07ec38c81b102e608dc12281d5100105ce2a786970d4617343038137035201fc0c981728363084410a88010f4609142a786970d4617343038137035606c403f87e118e61f0a227c539110e09f40f78c7f03d6082427485731682068c0f9820b0f4620043f08719048a09c40d58aa7181910864db83d799121c6217cc1ef18fe14045a08275910a133440042698eea002c13e854111020e7c29c888704ea0be440c84c904d10e7e084810d045a09443a5426984da10441f5852b04d10be626d81db100109d62a088810a72221c1f5827d086614ac0f78c7f03d614042b98b41034607cc442880109c61f84266824504e2153c4e286a30332181c3f081a9034509a609a84bf0b9d05ce14e8da10fc101561ba821280170e7c005801300aa05cc1c9826901ea03bc10588af04ea0be46cf83d713f6074c40684eb100d0f5e009800b073e01540b9826901ea0be4077820b085e10cc457854b07ae10cc00980091946360417983d386160af217cc00b073e01540b98269002603bc07a820b115e10bc2198c0484eb10bc21982f90a8909a61cd89a2846b13ac2778822844f2274278881e82e736d44f24055873e002c2198013085e015411383cf01ea03bc3f0820b115e15144168db502e606643e1826913d5089e01981ef1032364409cc1e31341015609c800b079e268c0058139079e07bc40c8055153a08d406c81f182061c6209cc889073e08d43e5800b0a561f8409c8087044d04e613a81990bea1ab42ea813901ae078c0f84227846a23143f0405587a601fc11a888904ea0e7c3e5800b086610bc295804b184a173c2e985d50bee165c356856f08fa107c1e781ef103213b44428055034609e445a882d09aa089c11c880080ab07040de81c30db61f0c441805515b5107e019800f01460274207c34f08510f4e00783d31af2028a1e9c235111209d41cf87cb001610cc217852b079e07bc40c84ed110a079429284c90aaa084c5f48545110e22d426e811910021d2c0fa824316121a5c3518a8f0c0e15bc0d4847d03450e7e00589f686c300cc657423580161e0c11a877503de1d9427889f68643137c0ed4235846a1dc43c18775001610cc0098009001e10bc1e780f501de1d8410588af0a8a1da4472877b09d606640b98a050ebe09a62368498846b1e0c3ba800b0866004c217837506de09a411a854b0eee0d8419081ef161e22ba190c7750eca13c44fe42698f061dd40058433085e15143bf826903ca22bc3b284f1064213242688cbd0ec50c861ba8433141234d427342698efe0dd43ba843309c21dec26584eb141108d6009843306ea0dbc3ba878300160024007852b0a7a1da413483210ef613ac68686a90b2a14543b1823501de1bcc0f789b7181a0dec4e0423586ea08d2190c78300261dd4005839f09e20c843b2439f802610cc1ba836f0eea002c1cf80f5135a27f44db83950de627b410c8c951a610e7e009800b064307bc07782f98aaa2c92005c43300260024007852b09d2143454981e505f20c8400587750f0610541cf877107660f4c29e876904d215b435680331b4e10a43b6833307da16621e9c3b30f061054219842f0a56152c3bb825304ee08b41f3836103d604241e980d718aa190a1cfc32105f22a4c26c80330012369c54b8429057a32aa005c32105f2))) (q (ReplayFast.packedGroup 6 0x9bc3b78439058a186a0d5c1ef04ea0f2c24281ab0eca1dec1f581a5091a1de4138c43d140506ae00f827501be207c1db841703561f4c14381a503422df423e848d0382205440e86c9087a020c28f41ab803e00240c881ab046e09c42bf8295180e207421e8197132d09c6004842f0aee0a7425980bd09360d2c01d41ab835609c410183330b22181c2cb86911ab63654364835b1039105e149829b052e084454e857f0fde105c3e9448583de0f2c082829305360a5c1088a9d0afe0fbc06f87d3103e1fbc20bc271082e052c3da4417866610bc0c7830f095a11cc40e85390c9a08e440743ef8eca0fae0a987608443049441c800b001e10bc09a828704420c9c246809f06aa13c21e5c79101be1d721d9c125027220e4005800f076636ec09a828704422f84193848d013e114405a89c304d205bc0ca43b3824a04e441c800b07660a1c0d281a117c212540df81c112ea09d44e181630eba1e7404186bc8767049409c89ad024a20e400584330aea15cc28581eb0412082c13a8a7d04d20c360d88788844310cc2bf81a318fe142a09ac00f013a0d3c0514125827220e461c833301b2002c0198433002610bc06b80f501de0a0c10581ed0ae6140409283730442152409a8d3509c60c343bb888d1006105c1db8bc90d1e16641f7838b10ed0c3619983cb076e0ecc18643cb87d6102c019863d1a7616541868bc907161ff2186c033071621ea110c42f001e0a0c2958539079608841a6834f06620274146c52f08ed08861e5800f0026048c1998009073e028c110835b06ae11b403b828d0eee21a442186dd10a61f14162808300ba24f2146c00f01460a34268842506190886146800f0026048c199822106b212141db888d0ef620cc3f4886d112a044c24189d6890b003c0518013024612143bb882f10d2222c36e87e510a6099c24180831a6e264c65683ed0cb5121600780a3061a1dbc3bc86bb0ec2120c4d24221801e028c1468013024610942428221061a13463b6876b0ede0fa42db430d861a20a4426811304ce0fa45d0430d861a1f543ec81131aa9121600780a3111a1dec3f4830d10d90f2e199834906a20d4c1aa821d073e0f2c212c3b7076a211a1e5c00f01460a340098123084a22343bd83cb10d9109600780a3051a004c0918221084a1dac3b787790d761d8421d82c5010a261a212c3cb10521b543ed886b107a044c040843b12f50f2e18687d50d8a044c0418978861b09c404685b112f20f2c4c642218eee21a4421888b04421f9209ac333086610bc2a48891113634d420583b709c604d41a4835106a60e7c2684135806621741f48d3b071621f2092c00b002603d414180ef041607b4280857301ae04e441c80d90066003c29585370a820c342428425026a04946b74425884a0ccc577834906a60d541cf828d09a2153428a84db10f61384436454d8ee20fbc44f44db8a2a136c43c84e110d5145641f87d7107a1b3c1f782711a6d136e21d84db0fba1f6c270c3ef0b6d136e138895710ca1b541f780810b6113463bf889b109221c444b87eb044310ec4ab4135884a004c07a80ef04160ccc09a877f10fa1d5444d885d082e0fb4308863d1016165428a4135884a004c07a80ef0416134409a8417051a1dec393834d069618443bc876b0ec610ec1104135802603d4077820b01ae0ccc019813502120f8209ac43309c210bc09a8a8508f110961db83b310f50a3620b84130edd04d626884250c7a16642cd85950d4204d43bd8bc90ec504d609a828d04ce348c2a744d187de0fc44274485806610cc009800f07c2047466d838a861b002c2a08537002603d414180ef041607b4280857301ae04e441c80d90a560d7c5b28bd1090a134418687270eaa105c3a9833300120e7431c86851792180439b83f1188e319c3a18aef06aa08742f8430d802600cc2198009001e336c6c0812b195602e41868c4a89a300cc004800f076e0ed43a9884706b20d44625812a890b035c61c83330026121426884170216099c09a85cf0ba21a6431d839d076e0ed444d884702e2360426482f319551346199877b0efe0edc1fa8c5708261dbc1a4834d06960d3c198876d0ef21dac35d807f0876016c55d44858ece20cc41a8417076e0fd462b41398016004c274813901ea19ec077413989d220e461c80d90016004c0f7848516ca2ccc2a089a305f20e6c2688139138e1d94407810b0e7513466278297020512fe2178349069a11ca242c4e903de20e461c80d90016003c217845b0eca121425f839309a2205426d809f01460d541ad84f181662b2226dc96d032e020c3e986c9050e2b2a268c1ef001e2df41a787d3013a065c4b644bf83de003c4da84bf10220b1440a8b7d069e1f4c04e819712e112fe3b2800f1b760d641a584bf12e1121641c8c39090a036225fc6c901062052242c7f50736279a233c2db0f29116e0f18918889f24644df4421839605aa1ebc19912e50e7e00781a3034a070404f43898012347217cc8a1136e1bca11ec10f047a09a60b08388847b066411dc76101b61bf20f8c43309ca002415f8bfb0fe6172c48f40d9806610a4005801301b203d414180ef041607b42b981f10eea0a0c0f68501110a08ec3f08271066609a414e816b046e1e8c101839f0b22165c13a82f902c208f217ccd4b17ea1b6c42080251ab509d622b835708a5) (q (ReplayFast.packedGroup 6 0x9a201ac00b1a3e11f414480130a5607b401a84af047a09c426480d917fe357c03f8327028a0a740928559076610e4199835108aa05ac00f81290c9e05c62178474825304a412086b70dce1b5436783f502e2104c1da8b848483147c3a8889710d621141fa88ad02e103660058d1f006a0a24257823d085e09041a48351043a126c22a81bf034204ec06c42418016347c01a8271051212bc217824107ae0a742ac847287af06f40e289490696282a1d9c8c306b90e66409882701be1fda120c00b1a3e090401a4271895e10bc2928b1308a604941a581bf09350906257851c847b10bc1a781f9012a126a0fdc81510521fec06fc263179d00d6005828903da004c00480df191a03c401a835b06ae09bc0c2c03b020d052e3d1879d0f321ca43c284130b8d00d6009800b051207b406f8c8d01e22ffc5b281090a4e347c61c83330a5600d40fc814b103a225437081fb09de0edc0c28b7d034231cc43581bf0f8e104c3d3823d108a0d4442b8d9d0b8e222c08b8750847b0edc16280250882186a0c2c527085e126c3f3818502a61e9a0c2c34910ae00241a582bd112a00cc219816d06ee07146338d570aae1f1c402887900ba133c4aa414b83f2149c0f6842f0296207c0c2849b0fd20d2428e81530f5207140b641858dc600245be81a118e606fc3d4851d06a2211c0c2803b087e009449441f9885e0d3c565849a8297149c217814b087a07e40ca816d038a06fc101c49b03ff0d2423b41f9885e0d2c1a8849b038331cc23b414b83da11f41998009085e07043648c150ce219cc2ca814b09360d241a582bd102620440fc81ff04061fbc3c88c6702d907e61db80330a32145c2648387102e0fb415786470732283a0a5c3b70342368463981bf0f6a1e4410185190992075c0a587ee83830edc0fd84ef132e145c0cb868d0ce6305425386c50352068201ac01300163234078847d1032221444181fb03821e8c0b7816d038a00d401781a9037e1f0c63388410db61f84400843b182a09ac1208a78838307ec441847d066610f40dc84a70382054c3f041c18cde1a6433c800b17fe0a240d08c7303821f0c36d81f9105a098c63241f9801614ac29c8115110e2b943a540df8a4e037c005828903da347c23e8c3900fe0c9c0a2816d053a08dc0cf8c13012a08f40fc88850f46220c1f586da83f30ecc0fc889504e21b8a1cec673184509c60b183d683f309c40fc83eb10d509c636486e109de09c20fcc33303f20d441ce83eb10890e760db82c50b6907e60fc83eb10ad07e620983b7066600cc2958223081214dc1f0835f073a13bc0fc8820873b0edc62b839d07e218e444b86851b29102644583eb887a0f5e0b0851e87670ccc29587910f521e741db84ef08260ecc1a8879903f21eac11185370f49088e11183e90c590ece3ca8195058a289a11ec07f0a4e30e40058b650276113c44287a311061b6c134843d003e147a0cfc327001e10bc050835b09350516193800f033d037e0058d1f051230e400780d7028a323419380df047a0a740cfc19f016e028211ec00b16ca0a240f6829902da08f440c87a303c60e6e0b18a02847b04e44f6839513f904e606b87f50736116c51181630f21037e193800b129202540cf829d01be0492094c8830db6221c60a874b0cde1a640b84125895e114c22882f702d5037e06b84af085e14942ac80d901b70d4423940d9801211540b58c890071002e06c8139024a036c00581ef137e322417c40a5801e06fc0b58d610341002e06d81e5024a20e461c80d9001615d42b9850101be08f409480a507660f2e0df81a2876704d419841f987e22e142a840a5873e04d41d9876f0fb621ac0d780a50daa02041eb40a5902a1f6c13580a503960efc0b5829d076a007c01782370e26354c0fc8ad287670e7c09a833312de08841ac81cb02d605b414e801f005e10e411b83b3011a1f4c3eb86fd076a0b842e18d5287671d943b087790de609ac0d7848303f229ea110c2210ec2021435d4221811a020c3624129824a036c41c80d91872002c2b9850101be08f40948c8914f904a60048d3102520d641aa834f08aa0af4134879508121e72094c00f025236ec1a581a504420ecc415890d0042253436a84830dc10ece0b08910844306943ae86bd0f4e1e743c48483010625ca094c00908aa22a437a86bd0f2a08840118349121e242c15e8128847b0d341ad835702e634c40c9822106122432110c3b90de9064e0f2823c82e70d6c0f280090356112413740df8016036c28085730aea079409288391872036417c8d31003e05cc0c98221006a00bc06f823d889609ba06fc0df0ec21dac35d877906621dbc24182c5010a262206fc0df0fa6207440886c9010230ac2d58629047a0cc440a423d89062b42110c01f066600241e581ab07de037c3e9881d044200ec408834f076a10fc40a82e1158231b2110c35906961b2440a80810906058c28f41ab80120d6c1ab803a81b7049441c80d9001610cc1d98221035615d42b9850b034a07ac104820b04ea29f41f580db047a1d721f5ca7d04ea08f437a41ab84420ecc0928139107230e406c800b03de0be40d58215020a007c01a802f07d6037c40886c9082e0d3427c8814882f204440f8451103a05b421d81bf132e065c3e943eb884a1d943bd876b03f60fac22887790876280a1f5c333069a) (ReplayFast.packedGroup 6 0x14dc29c812088131cb43d880cb0df10bc6079803501b604e42b9800b051230e421782f106960d4417d80dd03d6039453e840182da0ede0e2847687630f441db872c85e300d406d85010272002c2198013085e0bc45b28b330a8e14dc0da83b109c630dc23a43b18866004c65142f181e600d406d8501001630e401982f1070e076c1b9c009179600e40b781f10d7a1e543c786f50046247a178c03501b614042198557006a036c280820703aa00cc219855915f503ce0798537027204462178b4281e704e41aa842f08e6004c01a800b0512003c29c81210a8e2ffc0da80b70aba0a7206dc03500160a242198013001e142c0f280db0a6e14e4200812117fe357c1d8800b0512004c00780db0a6e14e420081211abe2ffc21980350a1613540f281390ae6002429582f1022214bc12e80a1053a0d2c079411186e614741a487470daa20a440a88690ff606cc08843738f8e1ed439687b70d821ec43e281bb0223098c0888bce85e3002c1448013001e036c29b8539080204846af8bff08660dcc01a850b03ca04e42b98009063602840d1852f037e0bc4083803b05ee10221e8c41700b20f4220bc6b700ba1d0a200c0db086600d428584d50a7207942b9800b051230e4295825f053a06a42008bff0662042460081fa8827103405783990b560fa466e44098f4214a2202c331180221aa200c433006a142c0f2800b0512036c12f829d006602dc1eb813087eb1e443c98c6f0f1d0f5e004842f061e063403c42f183ca00246c684011b0e0bc4185835c866f002416086d10d9e0cdc36b40db806a15cc005828901b60ecc5ff83d700660fd4059812a87eb00cc004800f07da01dc09543ed8066003c1a483eb81420f9e52f81a287af002c1d9803317b10ece219842f022e0eca1e8c6d1076f1a7402f86c0876302d408340f3838a061206dc139085e036c25f80f283cf1b0401186f881e704e42178b4301e5070e0e585fc81e7002c0078289006a15cc09c81c301422ffc5b284330a1607941998033001214ac079801f00760ec40b684390a36076c1c581e7076d0b861da82e0877b02bc0dd81ad0fcd0ede35b87470ea21ccc04284830a3d079e2e28ae507ea1a7c34c86730a662b3444186e110d6079c42243b1801200ec217840483cf104c1d841c3885e14bc23a40f3886600d428581e500160a2400780a1191a041c0794139806a15cc0058289187210cc007834d06b604940508bff16ca323425c81b50272142c0798173020d04e6007835b069a0a242b98125014214043808138836b10cc5c0413986b600241ab803906a60af40198433085e0a740b582750aba11e412a825b09c60e1c0f883d0824b070c0d140dd8512003c14d81e7034603660508c8c806b002c68f84ad00160a2468f80dd01b200d40f2829b187200cc004842f036a049403f8bff03422d9424d83490696114415e839b070e00ec3d481db03e1049601a81e5036a225409c82970536002c68f847d024a1f240c7824180a631f2092c03503ca06d444a813900160a2468f80dd08fa08f442c812506a2087460a8847073628f40ca423d80ba31f20dac00b0512347c06e8013047a0c041eb832706ba06d42268b32836b00d409c81b50cee16cc11e83d700fe0ef40058d1f033e0c9c180828901ba036423e8333076e0f9c0298adb10d60904209822287cf0c042178ac8877b0a5c14d888315b6014c02e818f0f850ede01983b7077a0e2c43a43d7847a0c040da86710b2a002c1448d1f01ba036401a81e5053630e40198009085e2ffc0d08b6509360d2c22882bd07360e1c01d81db07ae07c41db87a287af11440ed81f10f1e06545ae879e847b06d433b8139006a002c1448d1f01ba036419980330866004c2178125047a21441db84730a6e0dcc429840b0b320f9c1c5884e847b19dc2d9866d0c52079423e8333085e0d241a8821d09362a7403f823d07360f5c3d1439b80120e6a11ec297053606dc05580ad00a600940c787b8824b19dc2d9866d0c5204e40058d1f006a079414b847d18720ccc0198433002610bc0c181b3047a0d241a8821d09362a7403f80ab015a014c02c801f02de11d429b837307d6049409d812f0e52009439f43eb908200943d1412583de05bc09283d78f3a2b443ca43b3822a15220dac1390016347c23e81b51846220a0dac13900160a2468f80dd006a0a5c14d847d076e06d41d983d7031e0c5c611885687af1f1c3dd8c1506a210ec3dc43b388fa06cc61181e506660024217885706920d4410e849b10d6211454e82c500fe16d43d3839b842a09a601c816e836b04e401a800b1a3e0a5c14d847d036a0c046118241885e1584445423d885e345a0dac301066610bc20583e90c8e189468b83e90666308c3e3818f00a60c1a09cc03503ca002c1448d1f01ba0a5c14d847d066610bc36d86e10dc60edc09c86c1031e0c5c23986d10a6e1b7420583e9036a19dc57584a10d8a10ec54e8b7d077e01fc11141b583ca1b8c1db83330b3104e6370847d066610bc0c181b508ee12941a483510cda126c36a86cf0c522a7403f8ad081bb0d6c11e40d98aaa00d40f2800b051230e4219801309c6081c108820f14fa357c13a8b6501b203743d187190253008452140dd802603c409287a90f221bd427780dd137d049613481390735036600980f10db61b2435e86b301ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1af4011891a822310cc2aa84e28017002c41c403f84921d2438b4035879628ea010c1d312a9002e004802106a60d5c15e800f069a0d6c01a8c390666002c0198433096a12e425680db08da15542ae8077007e322c2838227037234540888293042a068c0d580a1028e28d40848b65022a0e1c1d881c303e225ac289814a822300d401084b500160d341ad84ad01b6155401f8c8b0866141c11381b900120d4c007846d00ee157425c842f04de0a740d5827b020a152c09e8c430762258a01fc00b006a00841a6835b095a036c2ae85550972004c007803f03ae0a4c10381a301e202840a440db886610bc2a2827b067100fe01084b506b600241ab803902de12b425c8353057a0d3461c800b0066004c0078555007e0a4c0f281a3043602840ae8b65070e0dca01fc00900420d4c007835b08da01dc2ae8555096a12b425c842f069a00d40058433002614a414e8507050209ec14281b901e2152c0508a3702860f246228b65076225ac63d8966804310bc01081e5007e0d641aa811101b611540e5816b017211dc2ae818e81b700d4005802103ca036a088c111007f002c01a802103ca00fc21c80db81b614a21e8c1151b110ce6219800f085e15142a1811b11662dac05082990345036e21783ed07d6182201fc00b006a008403981e518720ccc219800f085e14ac1e8834906a20c3c1f383eb08ea15542ae85250a5213a42868455050207ac07280f3053a00fc46480a103520ce421d86eb0dc2036c36a443b8876256402c8952887724ac4ad80a713110ce619c86c087d710cc21784710a8a150c13d811b184d0f9e1a48035001600cc007811507ce02846b243e7801600d408a807300660a141f3433991921f343e187c70f7e1ee43d7841503762804042833887a300d401081e508660fac28683ed0a490ec61e883b10f7510060198433085e0454097855904a215121f5c02103ca002c004828103d6039428e83eb069600e455584550a520fb62178cf087d7002c01a807305021474297839d919227ca06dc41901b508d63a386d500b6213208ac433085e045c08a854a80e710bc24c8497064e0a141a481c0804300d4005842f0042126424b8327050a0d24639851c804300d400584330a0e008411381b9085e28dc11a88c9050a14bc039813986a211da094c86d087a21aa039c00b006a10cc2838021044e06e40948a37046a23240798453050a068c14d852f034a0024007835d0076041457b83ed00e60e741e581950272227423f8894879724ec4b4816103121caa1cec00f001201cc3a386d5107a21b443587bf00b210ec4b442358866141c1138349069608d2134c84b108a12043eb4235846a11440dc84330a0e280a11ac451085e058c0ca82150801089e1408b70837306e41138884838730044364129869e08044648129042a070a094c35908a204a40da8a308253114421985070469008621980350a0e002c217802106b20d3c2288497025229f410088c9021e08d63d687a90f4606542758a3a84030a145944129802604a40e5816f01e205b405a8cb0804310cc01a85070016004c004842f004204a4078823500720bdc1a5849701e608040a48293052a05b211ac42f02de11441a5849701e608040a48293052a05aa0dcc235111213b440c412985023482079c2850795036e5bf8568804300d42958a7d01b60d2c07980210f5a1af43d387a30f3a1054275847f0ad203761ce86aa804329f422980210dc204a438f4021806a29f406d834b01e610bc24b82d708a610cc283843d04d2008439280dd03721c4a010c021123509a637586db077e13ac0dcc47f147503ce217849708a6227444a87a910da11fc08740db94fa00d406d80f3036b04e444a843f108d04e621e8441108903ce01a8a7d01b60c24229891a81bb1c6439284eb0e41036e22984330a0e1eb43d486bd0f461bd40ca879509d6008c49d4035801600cc0078289006a13a42b9813901b6140407980dd0a8e2ffc68780d7036a09a40dc831b089e0faa212c309148509a6398820106b2072c56342018012003c050834b08a209a20dcc44500fe0ccc007844f040202840dc87a90d7a1e9c38781bb159d080601983e6837301fc199800f01420d2c4e582010dc61b8436788b9037210945d6444f816602dc6a88448884b01fc199800f01420d2c4e5820103321b12100c201036e02b456785af110a170421280fc888b0024389834b069e026c22880390dfa05bc37a8199021d0376079803501b604e42b9800b051230e45b283b3088a01fc09d81eb18fe113c105820914fa14042298207022a045c2b98033001235440298069186603746408387069607c435e87a7032a2aea227c25f00660024007844901ba0d2403b8130889b0d2428e4449885e36ba222c0f300160ecc12f8b65027200d406d85010ae60a2461c8033001232343808331036a0a7422481c708e211140e2835d08a60bec160838b0012114c21786a488971ea437a87990f4a0f146ce444981e6002c1d9825f051200d464681b5053a002422480bb062e2a92224c0f300160ecc12f8033026103ce01a80db0a0204e421780f3043a09d422882f70412105e555847685e3004c007841681e703cc09c80350ae6002c14480130012003c21782f1089214bc1858473057a14dc29c834b024202845ff444985e204e4185851c882f) (q (ReplayFast.packedGroup 6 0x35341ad844881b7004c007829d15220f9c09040cb8016036c06580e7190a04b6004803b020104ae0548abb0b5a211443c88570c42191208ac4ff075d032e06581150256095c019812d03b6137c1d9412b87d6045606580db01d6002c019812b04be075408a828903ea089c5ba81f30852002401c83d703ce086c125c451073507ce14481f283eb04ac06d8d6303ea11120f3c4b9096a079c14e41f58aaa04aa0eac0cb1b1204ae06580db001200e40058033086610bc1d981d5085204ac27181e506c215141448bff075a13fc0a2852702d6282a095c3b3006610cc004842f025632bc1c78549162e0af20eac0090072002c0198433085e139c0968caf05320a5c2a2816b13a20e1a065c00f0012032c03a8033061e10a2065c1d50196076a0eac1d5007d079e0b7821a8223079408841d58012036c019842901960f4c1c741119ad214a2065c0cb0306046a065c0cb01b6075408882950392051c1e580f3806610a41a480f283ab046c0ed8408823700cc21787c08223046c06d80090072002c219842f03aa063c3338291052e15740b585450a9204444e8833906121c2a088c00b0222084c27f83ad1a7e282c293411b8196036c004803901d614ac38386b30dde046c37c81d50e0607d412181e7031e199c14b855d0e1205ac39182630dea2b940db8b6c83cf07140de882a83ab0954633818e82371acc37780090072046c0ea86f506120e720eac20f18ce05aa08dc6b30dde01640d981830e1a0d1400480390e060f1418486f5023605ac1498297028e2dac03f87090156165c637411b853206fc5b586fa8197036c004803901d6046c0f281d501961c1c35986ef0e0607d412181e7078a0c2437a819302d605bc0df871f08721bf41358ad483cf002406d811b03aa00e40f340cb8012036c08d81d50072032c0f3c24b176215540f28009007214a40f3846d155611520f3c00900721ee43d881e7123d092e00580330852079406d842f09fe0a241d682f10a4e282c2578aab08e9075600581e503b613540ea84dd17620a445ba81f389fe0eb420383a881970794004803901961fcc39b86c708420e72065c009007207cc1e2802301961ada0f9c0cb0e7d046e08480db001200e429583070732092c21e820f02361c3439f80cb0fe5046e06d852b02120c1c1cc824b001200e421e820f02361c843a980cb100d046e07580db001200e42958109060e0e64125843d03e6083c0b78439039a0a5c0c7840907a20f041e283d50d6610ec38181b301be1c2408d871b163a1c941788321099a1c8a1eac0230d6e032c36343d18e0e1cec06587ee878b062447a424b801200e43ca86f50d7a1ca4011839d04961e121cec05911e9092e236846f0f561e641f8824b15ca016c62d439981b6002401c815b08ae1092183c0db048f002401c814b88a21094004803908a205bc0a540f3885e11cc1f684770aba063c0ec803f088a358a06dc00b0066004c004800f085e14ac54b842906ae0d4412380e7073a03cc06d830707320424090847308ee2b2429c873d0936232460c8275021e112a1ccc0db01e600cc2148357085e003c54b835108660f145b5854b07322ffa1e2c03308520d441ab8a97001e10bc148814707332b24050430781e6089e019812b07ce04c206dc42f006610a41a883570ac200cc214835106ae10bc23b803300162a5c217842906ae125c06d80f3073a116c12380e704ba063c61a8111188a0a540e283cb028e0f741c582270e9903ce217800f006610a41a88357001201d423983d10012003c005803308520d4403b818b06ae10bc239807504b6014c1ce845b048e039c1998a9701d614ac14485390a6e0a7410d8307028e01fc05080f308fa0e641e28c7d112a1c7c435822310ad0f1637186b30daa1b44111c3c5081a088a1ccc6dd18fa222a183c289085e042409d8c73093615fc1d38cd7080a0c1c0d7c1af03761b12183c39903f60fa4206830707aa18fc30f439d848e003c019842906a20d5c004839d00ee12060f2800b006610cc21783ed031a14944e8827b027a0e94677439d83ca002c2178033152e10a41a8835707da2b244e8849b0739116e019842906a20d5c1f681da848f00cc2148351048e2a5c14a814907960d5c28e403f807e1d321d6c4ff0afd091e005803308520d441ab8a97001e10bc22d83af075a0bb4175848101421a04142844f092e091c47d84728897112c3ce43218e462914377424780160eb45ba83dd02de03ac2198013001e10bc2a48121048e0f9c14e81010642086a240c433085e050c6468d2b16bd116e019842906a20d5c54b8009001e361422780a1028632340a4811511920a4403a818f0762254a227c285034503ae0058033001e03ac5f6828118fe07bc2278a97085236141ac81a30141113e0058c4101d607bc14081eb040e00cc2818bed085211041d58b750222111600483d31955110619282d0849307c4124878e887b05ac0b781cd08a1108600f802700461e3c21086c6849305bc00482bf0492247a1e4c42f0792126221dc6ef0df2016435943eb8426076a1f3c25f07650f2e00781c7037a0282067c433085e156406743c9886610bc23681c9152215121c3c33906e70c2435e85210de90ce622b891f14861e3a124c9df02c21e52113c453094626040b181970f11070e22b8009007a052e37a8795032a) (ReplayFast.packedGroup 6 0x10cc004842f0a56098414985770932125c2aa847104f209fc54b85290a96142401d8407036a10a41d4833306ce0cdc1a181b702521aac2cb8673015e22c40128844825317d42b5877b09da1d92088c0df08da020c02986bd0f4e06ec09481bd0aaa11c4088879908fa0cfc63e867300fe31cc54e8c6904f22a141fa41298f4e0d1c0dd80110eba14ac3c48081015616ac54785cd025214e429b87930f4a10440898cb482532e2c2fa87ac823306644ca411181be11b43d386bd00221d7404180530066003c0c5855502221e2429781a5052601fc04f852915762a5c0ca41118f4e1af4019800901022aec63e84830f3a2a5c01d81110329037e0418053002200cc004800f0a5610a406f8353197e0d341ab8075013e096c25684b5034a046409482930736040c60380eb0f321ea43ca879d025e0f04562414182c6032a097c75d0d7a1e243d587990f2606b4040823f068104a606f80090106003c019842906a601d4008834d013e32fc25681a5096a014c295861102da301c075875d0d7a1e243d587990f1e06b40408245068103ae007809f034a043c09480ea823300cc21484b5085e002c21981e50a4e14a427f82130ffe2ecc2a140df81be020a081c433085e150c08c854481e7114c4ff40df885e0c5c2394083802200cc219800f085e020c237847101be03cc21484bf013e126c45a8c7281bf03cc06f8083143a00cc004812f0692040a06fc08308e210cc217873d1512037c2a4412f801e004404f81a5010611c450e846f001610cc2178455012a07942948527042613fc26e80df0a85025604a810b801200ec229800f013a04a408587890f4e120c3ce4103962a0c6206fc00b0106037c0818d51052a15fc28283ad0022096c6a6800f037a02743278109038a06a4237852b114a2bbc5f98095001200ec229800f013a0b440fd84050442120c3c4810b836a032a081c08308e210cc2178543114a151206fc0df010611c450e800901e6040c01d810b0cce043614d81068217004400584330026003c21785490a8a04743d9810702020a4c1d2857e8207020c238846f001610cc21782150e7a07142a2818f02da0a441d6845081e7020c01989dc81bf020c50e80330012037c4ee803881bf020c2388a1d08de004400580330866004c2178c3f0296079455584550a52149c6d382130a0613fc16880ed0a860d9c1d540dd8386033e1b98a428107020c23681c90702199c6a88291052e095421784330a8a1524008800f00260474005803307c22ecc067857f095a10a2067c3a5020600fa05bc2210ede1b5404087da810700cc21483ed085e11cc12e818f03b2071414d81a9052a0044564800f016e02740198333019e309c097808301ba03ac086810b01be1aec36286e10d8e099c0cd81d481bf0044110803301be099c04087330f9e1f9c3ed824303fa2a5c56a843f0fad037e008800b006614ac3b1876f152e03cc06f82c70ec9042e08581410ef21d843b1819b04ca07560fe823918a5042e35d810b0d6d050608589cc821b1d9c36580810fa903ae0b088fc81bb1d7435e87890f321e9c3c787930e52020411c810b07e6016c2e440838022003c04e8033001200ec1768a9705ee14a406e875d0d7a1e743c987290106042c4bc40dd885e126c0078011013a002c06e85370afe14141f7840519ae03ac08681298442066c3ed410d821a04a411a8940821b120c4bc810d0e6503ae217849b13fd0376217849b119227fa067c3ed085e11cc12e818f038a0a6c0088ac9016e002c019852b006a0f240678a971192037407582f713fd03ae0198a97001e0274087827517ae03ac1108c5c81d7058448240dd91921d7435e87ad0f4e03742fa40cf801e0274004803b08aa14a404a8b8b036a032c0cd87d70d8a009448d40cb82c2240a04ac455001200ec0878455001e02743ae86bd0f12065445140358022004c00785390a6e048a008c033085e032c01a8011017e10a41aa8095017702dc2394095885e032c0198035002210a41aa80bf08ed004601a80cf1166032c0198009001e10a41aa801100f6045c0a38bff05220ff2008c141019600cc214835506b202e41ad803501d602ec0a1801117fe120404a40bb81960504005803308520d6416880bb019e03ac21983dd07560ea409e81d50a6e097428481e50539075606580331799050606580db8066103a067c0330196103c0658033085e033c5b98428819f033c06d82f107ce00cc09880db019600d421780330852033c17880bb017201a46d840db885e033c01a80cb01d600cc219854b04f62b2c214835906b6036c05d80b91522079404a40db81960d6c1aa842f016e11da067c035086610bc0a38bff04f6152a05bc25d1a9902562198509085e127422888c902de043c3c887a9032a1eb42768a3a806b032c04a809701d600cc219842f08520d641ad80b7016602d40cf80db119200d40f281110802033c14e827b0282151469884d50243136401f40cf801600cc219842f0ab2033c2a28543049a11641f0403588661144284816f021e1eb43c887a9032a13b401a40db885e032c005803308520d541ac8095033e110405a80b3016e0d6c2198289075a347c22880db074a04ec1f0812116c2152412c8d4d08ed04860b78009057a00cc21985571aae092206dc0cb001600cc21482890756151c1ee80db052e))) (q (ReplayFast.packedGroup 6 0xac5704025854a162a008c0070d5d002e00580250235002e0128033085e00d401f80c100f6002c21481cd0405002e01f80350022002c01985770ae601aa060c03f037e00d4008800b0066030403d857700d701ac21440c1806a15cc03dc033020610a2035cd210066004c007842f00f60854076806b080e0eba03dc27102d900fe0ed803e80d72a5c60b8429013e0d5c0d0849a807f00fc0198025085e10a41a8806a807f20e4060829b052a00fc01a8011002604446a1807a818300d401980c101be0a4414b8429020e0446004803b0356042e05a81f881bf00cc06f829d085200d42bb810281bf00fc01a800b080e00cc0f280df08520ea42228013006a00942198371020614dc2568170820700d4012842f095a07fc24b40df8866327a060c03f00f2004c00880ed00f700d400580330866101c21483af141615cc5f8407983ca086a01fc00b17ae00cc0048ae3007a00fc1c782bd08520d541a9814a807f00240058ae3007a00d45eb8457007e1e3c52986f4807f101c0f84035907200fc14d8293034600d4105820900162f5c0128011085e29f413a813500f201c403d8477069a03ac186407b88d60d441a4809480f3004401f8293001600d41058297181201ec0198433001e10bc0818545045a2ed4060403f801600d46048bd7004a0044019803f18fe03a42148295001210bc25c807108ee0d4410e8039069205bc1cf809480d70d5c23b403f81be00cc2178433006a0a7413b85450a9609fc03d800b17ae00940088009007e04c4035847700f20d6c60b8d4b08ae05ac058832f183601b2035c00f15de11ac035830f08a202740b6832f012900fe5718013001e04745d9803e81bf00d40058011006610cc009800f085e0a440f581ed074a037c129825f1ade152a06fc035052207b400581eb00660e94074807b020603061c5803e80f7002c219842f03b2081c6cf8b4103ae141412c8544806b01ec01a80250066206c28e40ab837e05ac14981a28107103c01d407b806a00cc6d34035804a0044019800f085e00d40d2809f085201c61ad8dae806b00940088035021201c403d80830f5e1d843ed87d30d8a09b420d833b036602ac09b40838022020a055c5d30b2e0624055407b801e0044051803300f502fe0cc89848107003c05181b080f701b460b82d0806b0044019807b006a2ae405b403580f600d400780110146002c0198013036225dc3b087d502261f940368bb307c20b441ab8b5080f700d40078011014601c401b800f0022028c012842f12fe06c44bb807b0ec2044c3f2853708e901ee41887d5090620a2038c033002202dc60b82d1001e028c036403580220094217803508ee003c051800906c201ec05f80b7076224fa01ac0350022002c019842906aa0d441a988c904fa0eb4116821d18f2042a01ac035001e004405180331322277405b4035801e00440518025001210bc23b836100f602fc05b83b1128500960198025182e020c0128035017220e2036cc0103621f6a01ac06d004a329401a8083004a02cc41c4035806a0692036c0090106009403682bd038e060c008800b072210bc0888af30182037c0798455069e126c09487d70fce1e2421f8071021d04a60cd810f0f3a02343ae41118022107a06fc00900da0af40e38183085e2bcc060834f05a2126c06f819901e61e2422a814081e705bc55581e508a1037e4828985131205840a68a4d0d35032e0da8194806b10cc2178c73116a15dc2368496804b004400583910066003c06f846d004a00d409480cb032231cc5e1831b152e101c22a815b01e5032e019842f09362e7c54b842916260d241f640358016037c2368025006600d454b845108aa15545eb81e513a2020c0c68009001e10a41a4807502b600cc219842f0222032c2a541118066002c18d8011072214f41458191034a33e4079ca6913c9032e1158cae806f23244bf403581be11b40198429006a11c41ae4035801e00cc06f84290022027c0d280b7004a11b4041805305d60b5c21c8405157606a2012c0df08da020c0298011001600cc2198013001e10bc2958025038a05bc0b68209003e0a4c0f2839b042a083c2aa847105ae2a5c076809f18e6126c05b80350a1214e429b842906660bb420281a919ae06bc63e80370906104c3b081130fa900de3b78829022607ea01ac42f09360e4401a857f119100d64ca899912e62bfc4cd402581be09742368083006600240888025006e0a4c2aa8529006a2a5c01d81b502c2246a038c161019500d60088009001e027c07581a5007600d446480f2806f009408880df04ba020c0c180110866004c004800f085e14bc09780eb007600d401b807115de047c5b14037804a14bc0c18111025e0044075803308520024041852f01be11b412e803b006a0044029800b0a560bcc01b81ad07da32aa0d6c009001e10cc0098b7518960dc20d4cc01077d00de004803b05da0ccc46482d7006e007c1d583a915c6035c27483ef035216ac1de88c70d8906a654785cd0bea208c4398221166900d60198009001e00d421483510b2504be008803300122a5c01d8429021e0d240b08009057a003c04e81630197032c492845d1ad5009606f825d08da020c00880330012003c2178025025231cc24d8499006a10a41a48592825322fc04f402588fa044406f846d0106014c008800b0066) (q (ReplayFast.packedGroup 6 0x1f5c019819f0dfa103c01383c303ee01fc03e800b001e0274362813f068a06dc05685af0b66170407e81e112460a3c11b821f045e1f5204cc16707220c6c0198009013229a40ad803b033e0c24214834d039b115452141a383ca05aa0cfc2c7001600cc2198d31020a10a467c83af05260c9c679419580160a4c14b822e830300cc00482c7041610a405a834d158e00ea0b3c68713c905763d387ad08fe1e7207dc00f069a03ea0a6c19f0851028e00780a304fe0e7a0a1c9b705f21c62099cbc701d9047e11d87e081df31fc63440d58fb21f7415787d681a71f6c3f082c50fad01f6000807d08be187461d89c881a310bc24e806c819b0574077407d801627e2006c397001a29242dd8a3f05960c6c595405b8b1e0006150800113b500162838ce90a190006103800105aa016c00280d5019a109c1bf80c307f6000458c8b37085a01f427e847880fb03540028001019a0dfc16082bb084e01f2066c00108520b94169405b80b60fdc069405b81aa00141bf842701a6030c1fd8a9f00b6123c249847280bf041c080820b00bd016e06a8ad900b61f7c39a80d1019a1f4462386fe80fb2ce400382b700fa2cdc588842d08ee11cc12e8c7481f70d6c050405b83320a8402d8a1301f6065c4c140fb85420a8c0998a0c80bf031c535405b80b6081a02ec00b14fd016e0a680fb00b60b946de80d500022c4459b842d1a2210a202dc05b0266047c06a8001059e13f425d81cd039e2b6408787870f361afc02e895f003a013465f405b829a047c4f98b4f01f60ba4579897d01aa10a41bf800116722c441ec83fb00be016c0638d81028e0574149810680b7050c02d405f80d60b0202dc52313ea017c040805a829b0a945158133054a065c4c6413380022c0a053c0c9014e181206ac2a101aa276a08fc0011631035606a8349044103ee00082d281ab0a8c4f280d380020b52053c3f907fe0db204bc6190c55023e1c184c106d501e604b803880b7016c3b9405f80be1b62037c37f0625017e37284cb0dd1016e3be84cb0f0101660058a988053002c69e400180020a844ed40018426081c56c800105760b9c172800507460e8421480290982157c68040298576148c08082c1003a0b5c014805902ce28cc4dd81d301f2080a02cc935126624bc0e9851103b62022014c029126a24cc02d892e805300a402c89bd1376016e10d8b9680b303e45f787110dee167c6b385db0d6a05345cb805d12c100a615189b3147216845f74005854a27ba000c207000a0af41728dbd070a00a40298207000a0af41728d3f05ce000456c829f054a0e444968a29145a016402d8c8b17ae148c63b8529151613ec149829b00f2059c5ca81a3145606643c5405b854a0b9c5148ad9125a014c16b83750542223c437885b07d2103419a83050c42180c0b384470cc603ec1e34059840e001415e82e7054a28a456c892d05ca34fc00082a10a26144451783a7137210a41f2810101f21c54388871d066a0652014c207000a0af417282e705ae2b641ba829f054a10a4019837f12ba24b45148a2d02ce074c5cb85db0bbe167c2dc802917de035405389b9157e2752002c001040e0adc1684001840e0b3415e82bb00120004213800506ce0f7c33a838a800b081c16682bd167a0aec000834d00de0d3c199842715b20a8415280d3000a1b4c35c83f30606189c350805912ba23dc1d18101128e03e435a40598012017c04786c3071611a41b48d82800b034c10382cd057a2cf415d8001069a01bc1928323000e001418d8ad9014e0e8c1d083691862360c2348463023e04cc02c805b0f7904ce3a2805d0e5d034e10382cd057a2cf415d8001069a01bc1a7832506460ccc2138007000a0c6c56c847308c6034c05383a30742060408085790e821d6c3a7875702661bc2053c2a512ba24b4053898c83030e8c1d08101186215e408f805b10c6215441d885f0e2204ce2968023126d047e4a5896512c6257c0c0893e81a7081c15086d30dbe1ae437483e90606189c3508b0915ca1324296853107161bb436683a11a05023e264829f00be2c2436186e908d2135a000c207059a0aec1ba8b3d057a0c6c56c82a51a7e0e14214837f080625744968a2d03a6300c003800500020a942ed85df0b4e16e406980d51372275408f8ab502662634053808e84430c44214421b8a222882109c311061610a2037c06f0d4e11ea103c2a313c9080e0ed870483ff0e0c10941fd854e07ee0058a8283eb0bcc15e41f388c22efc2558ac883e329d456181750bb1079e2bd8d7483b3078c4e941d78cfe192428884f30886159424f849683ab065c47e41c9838a365a0e3c37d0cf9070e1c9837b004906f60058c90836b062452a40678f1a1e2400b40638dea229c033806281c71184119408b8092065c5254089808a163a043c2a3010e362c07185bf0b7a022c52340878546021c30b82cb011a022452c408794e2324c0438158830308940c0416582ca2e1a0d9c04912f906b65cb868b1659066e0bb8b9a832b1034311830482fb23045cd4171854a32ea05fc197017d052e00582a917a505062588452826f0d9c6ab412f80360ba458a8c81164d04a6022817c8237285c109406d866201b2089c34d0899040e4ec8c5081bf03146c740c1818e2d4a03dc32905a101ae2628dac807f0fe46d34035818a03ba015c2dd02ca) (ReplayFast.packedGroup 6 0xf7c03b40d180f2004c6c040bd83322622041c027016e003c04f82d50026002407580670332036a03cc079021a01e407380e5086636dc03e813d02760684073800b191e009c16a80d080f3009c073807d027a039409d8839086603fc041850d017a068403c80fd037208640b982f7119225fc01382d513d6009c0cb80d281fb009c41c8a05119203760d584b504dd02f6219850d1072009c21784b9092e0694464809b043206e4502409b907202f40048169196d020e0138839001610cc2178d5d0afa05cc24d81a118e606fc09c811080f3009c03e800b085e04f40f3407783ba048a039c073004e09e4227839e80e7002c06e406984b601a46a6403d8f3e1e541578798804f00cc2148113007a01e4013808300e61354005803304ba04842b14073897e20e2013c027006610a41a4834d085e047a013c03d00f200240198073010610a41a7803906920d340f2802700fa004c007813100ee03cc22a85270a0603b409e818c80e7020c0f2803d00f2009c03e8035002603c469c850101be0b4c1968331069a01ca03cc02700fa002c01980130012003c21780fd01ce10a41a68349069e01e403a811d097e11dc129809a80f300cc2148349069a10bc03c811f84b611da03cc03300f204c2074c42f09320b7c16d8a2502c22e2a040c42f093211543ca8269021d01e62178033010603f4214834d069211dc074802701ce0d3c199800903ca014c0c58107003e00ec0b6843901021b3c36b86d1077601e2040c00b010233fc08f81bb095204ae56e80ae823f21e444c88450ef2215c20e8230810304ac096877901021f9a07ec0330852047c00480fd069e00ec1a482bd069a0ccc013801f0106035c03e8109001600cc2198013085e12fc23b80e904be1a9c26a836f0ac6072402983771a12098409e8439079e03d4141812d1106226442287790fce1b841da84150102108c2d8412d835e12a433b85b30c4e02bc36786d70c8a1b4208fc00901fa0d3c01d8349069a003c2178075097e11dc12e8d4e81fb2f1404140e986920d34041800b085e12fc26c8ae681b702fc0878099120a0b7c3ca40d580120afc009800f00ce035445b4099821e24e450c84671449020e01e802700fa002c01984330012020c09e8429069a0d241a782bd048e039c07282d31aba142c0dc8099042a009c01e803300fa020c214834d08a20d3c123800906920af407382d308660394285813d001635740dc809902da10bc1db409988a20024065803b1436289c49d816108cd020e01e802700fa002c0198433002600240078083052e065408e812308520bfc1a6834f048e082c10880f5026e13942b184be810700f403e8033002600240078083023a10a41a6834f08a2026401d8107048d026601e8033087a05b41c4829906ee04c2041c03d004e002c0198013010610a41a68349069e114404c80ed01b605b406ec295053208ba06dc0090309026e3338295045d0266228800b001203a413b8039045e05bc128824f177a032c1b983b111f1020e013800b0066004c07a8277045e094c25f8428807b0d2c41c402780662a5c0138c85007901e610b82af05c500f60138101006600240414027807a02640138839069a0d3c12540278132009c01e82d3001210f41c4803908a20d3c03c4099807a002421781e5032620e41a4834f0072105a03cc4ab065500f601e80790132059c0f2883903d609fc09a4099807a01e403e8033027e07ac0f280dc807b036c01e811f08a900f61b98079004e01f400580330866003c04c809d027e00f407e850c807b0dcc004803d1242290c3c8409980f2002401e8027001610cc67f809b17c614340a18921039e243a03cc009007a009c005843300f20dcc04c81a519fe03bc247850d08aa24840e7891a8133026408fc34d10710266004803d00f20dcc01382d308aa091c48d81e510720d2429382bd013204b40f5828103aa047a096c4330a1a32340a1409986e6002401e88a9121637044844079804e0b4c1a7832c804f00cc2148027001201f40058013001e0d241a7807900ea044c25f825d031e0a545f2407980f20d3c0048d7d004e0d341a4812d06e600ec22a833300fa003c04c805319522a940c18181097e002c019814d0ac5060647f8ab7124905361b980090076115452184c906e6002c3ca86f50f4e1e6435e83c303760abc057879f0b5e2ba426c85950f1e032c6c987a8813300cc57a811280f33214013800900fa002c0198013001e10a41a68349069e00e40b780f308a201dc0f2816b052a0a640a4822f183e048a011c7d70dfa008c362402780fa004c004800f004e07bc63f8503013206040cf820902d607ac03c8baf0299067e01381ef0a0631fc0c08167806603762148457001200f41a6834f01b905361488c1f0c65009e0198429004e0534004834f1731009e0b3814d004e00246be8033085e067c0db84ff085233e4193834d06920d3c20b845506e6246c0e78455123606440a989150f2a2e2c16c8926839f20443c8843f103906de0b3814d004e06442198509087a115c0db81cf0196246a0e7c00b01f6122c25d829518c506de0a6843d033e00cc2078372829b05340b3c03308520c941d7414d83ca0a4c0138191001600cc219850901fb05342be4099832a1fe2013c16707220c6c019800914d2056c04183910636059c534865f0132)))) (q (q (ReplayFast.packedGroup 6 0x14c018803b0522063c0c487ae8077009c41c8353085e126c1aa80310d8a1f9c017801f0046002c0a4857d016e232428f4037805e008c41c802700160024007842f006600f41a88355007200ec10a816d052a06fc050849b029215f405b8036807b00f40298031085e2b243ec403d80a600bc41c8027001e10bc180803d010a0d7456482ed0142126c036403d8602147201ac1a517820682017c839005e12b4017847d10720ccc013807d00160024007842f0936125c17e84e9006a05bc54d81bf087200f403f816b03ca087422883591b76019c0298075022e01a403884a118fa19c435982050dc501c641c8333004e1c7c43588950446222a034c85718fa1b42033c839085e08745644035804e10bc017849709360a1c41c803506aa13c40fc403580460404013842f005e125c24d8287004620e401a8ca701de31cc03480670dea01cc1dc4069804e10bc24d80231072329c1b983510179019e013842f005e125c24d8287006a31cc41c8139039900d601a8161006a20e40e68351148620e40178145004e10bc24d8497050e0024007845303ca0a7465481f2806b20e4017807f004e10bc24d847d06661e9c35e81bb006a02b42d98677094900d635e87a7107210bc1b9835104822b22017c839004e01f4007842f005e019c01a845506b20d4403481a5013e04fc1464069801e009c41c802f00ce00d422a835900c60284036403580ce00bc01e8439107202ac01a835900d100d601887e70046009c03e81090016003c01a86c5014205242be8761016e232446c87ec80cf00bc25a8838805f00c441c8027001e05bc017835706b60b4403387db0f1202840b180d280cf20e41ad802700fa003c0d28125027e027a017c16f0062008c41c802700fa004c004800f00e201e408780670d7a1e9c0d2807f013e04fc227852f05361e14082823d0f320d44017407982de00c4013800b00260024007807900ce192c0ae407980e205bc0118839004e03ac03b844f0536041403c8351019d01e60138077034a113c1e5851c80ef008c013800f01b22322038c16f006220e4217835900e20352018c839004e003c2178191006203ec050807181660292018c1911072009c0188949036101a641c835b0396068c22840639072009c5a3403d804620e40828d31042a09d2018c191004e10bc0188033093606c2019c83900120d5c1ad81ab007208541374031832220e401381d5006200f41ac8033016e34ba019c839007a0d441ac819103aa00cc0188023004e10bc0a48c8d05262324082807908ed00f60c881d5006600c40b780231072009c01e835506e6041469882930292025201ec02705a206440ea8033006205bc0118009057a023405f8c8d01d20202019c03102de008c41c807d001610cc0098009001e0d5c1ad835306e60af40828d310526065410581490afa048c284808317aa00f2018c16f004620e4013842f09360d5c1ad810106e5008e41c8023095a009c03e883900460d6c5d4835700ed00be1b98930804700bc41c8333004e01f421a8013001200cc018802306b20d5416882bd01a2028c0d388c900e2060c0348085017205bc08780990102035403187290f321e743d680cb07860fcc20c827303ca149c2748aa280e3008c21780711071028e0118033005e009c00981a50402028c07640d1885e20e41ac845508a2072c0f2816b017702e4052c071010b20e41aa842f0175008e0198031005e20e4013807d17520694464802300f20214175806c810b002401c80f308a901e60d28027002600240078079007205bc08783730d7a1e740338085120901e60d280130012003c03c816f021e06c40334079804e20e416b8333003e29f465981c502da0a5c0c784050352014c0dd812b0949008e013803300fa2ea40d28031119200bc011800900f200e448e4079907201ce2178138806b20e40048293052a05ac6cc816c8063002c2be82890061008e019802700fa2ea40d288c912fe009c019807d175200bc0cb81a5107210bc09c80228067009c03e842f092e126c1438031006604ec0e04033804e002c41c842f092e00bc009835106aa00cc0788489048d00ce41c8355005e0d44013842f0936125c00582fd09fe091a018c02f00fa002c0098133006900be41c8027001210bc03c807301fe00bc1a8835306aa00ec018849709360a1c0524031907200bc1aa8079004e003c04f81a5016e0d4c019402f80e620e400481f500f201cc07f80d1001e009c41c802f1b7600c405e81a5016e00ce01b807900fa002c0198013001e15e42be8dbf03d2048c07a83a507bd02f6013807d0016004c004800f085e125c24d8da1050e08bc6398123023a2a9460e402f804e10bc41c835d016a00bc046849709360a1c088408d88aa009c06a80bf011a21ac41e879d087e065c08c408d81aa115401382d101a6058c3ca875d05b2023405e40d5834a115401382d10fb61f9c3eb8789087e034e4c78a31063a287a068c0dd107101ce03c80d100e500f6013800f013e002415e80eb01aa00f405f40d190720d6c1ab84ad001e009c04f807785a20694036407380f201f4009800f00e6048c0ca810680e701dc03981a5004e002c01983df156601b2039c0791072009c03e81a717520e7c03980b30522308203bc0d100f2009c03e800b0066004c007842f092e126c143857b074a) (q (ReplayFast.packedGroup 6 0x27ca030c9db13ca0de4049806113e5024e0498091122d024e22e8379192e3252048c1610221011e1bc8d7b14da160c30785df06020acc08d8b008077276c03b8950801f054400789f4804b0e4c012400b95ae34b41c982d70c622e4c33f831b001500664be803b008e0064673804713920064024838d018a0054003800300da17a404986af002a14ac62680bd0121024e4cf8b2108c60452048c0f113c9022e1c689da810f155433040718c1a18d415a82b306c60d9420583e9076a0cf43204019803225f401dc0fd13e100be15380f2803300a44be8019008e272401789ee804b0de4012402f809200bc25580710076268a038c08715f2078c18d8c2913ed00ee232819700920b0c255809103be2c6c2f4860d00760a9c4ed808b173e07a46358c7300e1022e0ef8b1b0bce1a0c2f48615032e27dc1c9808b04fe041a01dc1bd0136024c635803a812312ac04880e3086202a42b98ce10a1a30a41ed8391152e0c6c692815b14d102a64fb8393020e02a41428c1101e902a6255846518e6068430480a8820f30443f140e3837a026c03340a9837e0a6c292814081272efc57880a8812312ac232822b045202440fd809301c611d429c855b1b4e0832049cc730126303c5df40918956119429f853b18c231cc23a402f805e27ca045c1df07262dbc5ac84f709ea0c6c16b85650a1e125c24e84571b423332043c395010d00664be801913e62794154809b13ea06f42328b490956299421489db0ab611cc23a830103062aba00cc9e5033a11f4024845d019e022c048801912a103c61c686370c2e001c4ed811713ed03b61c689ee81330b6c001865d0c1e0e445b38c9a80b3047c08340478052011a00cc15b0031011e4f7897d008e016404c40b993e227cc0b180f081332e3404c405980b2011a033c9f7038627d202ccc3d0c2e2e342f4802f01162c6c0ad81df00b227cc2558d25150230a46c28bea80b327cc4fb839300ce0b2200cc01918360bbc05c832e808f27bc4be8059008e29b404cc5e9032e2e6c4f84059808e279404c846305520164023808314ce023452d89db16ae27d2059c4c303f9026623182a71b4a016405e8a65095602460488916812734940e488f2812303b44f9408582ea0552017c31d08ba066402480b5010a0264045808f016600bc0c3826d0cd6057c2d3848715aa0242042c049032e024c042411f8526051a08ec31b032229a208dc2d703061a545834119872a293c664817c821f066408741179a5a2c345ac4115817a278a089cc93011e19945ee4111809629b42f48b86821f1174067410d973605dc02d410b898607ea082c189015d040604c80ba81c311740cc80e081fb058c04540fb88ba03e6025805a81db05840768b8e8027062400940f38036005a078ca3f149215cc232815702aa077c0c88a8116aa1272077c0f9020222aa076c06d0bd1034e0cc80d2800300040f840eb80021952044c001011103a60008a548117000404540e78002295a072c00119ed03860008b0a81bb00042f240db800206d2004c0090bd90366004865081ab002453740d3800218ba068c009165d033e000812881970024650404f8012013a05fc00914a102f60048a868177000465c40b780022e0a05ac0010bdd02ce0008cfa815f00045a640ad8002338a055c001187502a60048534814b002461640a380122e52050c001185d026e0048bd2813300045f3409780122ac204ac009157d023e0008584811b00042c0408580021622041c001148d0206000861c80ff0004530407d800210aa03cc0010cad000e000800280ef002409340178012005a02bc0570be501d61c182b907c60aea039c5e9163d01c669282b101c501b6000858c80d30b5c583406785ae3492031c0091a3100f600085a880772d2c641403986f6074c5cb81ad0b0e177427784d2806f0e5c0f180e114e62da201ac0010acd00ce0048436805703e40154031811e2ce401f82d4805f00045314027990e2bf45d54023898a36aa00fc3a31605004e0008658801f002469e84c30aaa146c5dc811b0cc2115c25b8b41049a083c28485750539002e479820d0a1e194a004c02f1072002c1a8800906aa00e40118cce8017002c0138033085e00c424d8497050e00bc08588388017009c019842f0062126c24b8287001e00bc011883900fa002c219801300120d7416b82f705e60bb401d818318e6027c564818d00ea079408b80371aba0eac1b88375003e1b8437189db174e27c200fc07d004e003c019842f0062126c24b8287007631cc04f8009159201d408b847d006a01fc034802f003e20e419980a918fa16ac435888b0c520c7a01bc02f004620e410585f914f900c6019802f1072009c007842f0062069405a809f050a0a32018c033006a00bc00f803110720ccc3f380370d8a06bc05785b30cee129401887e7035e1b1401387db006a20e4199807d0212002c46480771b7e1d8405b87d508362e7201dc0330a3900de019842f005e02ec41c4033805e20e425a8032806b20e401b8035096a00f201ac02f107200dc17b809b00c610e400f80230666009c007842f06a60d5410e803500fe028404f844f08fa125c08a80670a3e1b3c36a803b0db5019e017883905ee10e400f8333004e2114435888300772b4404b82e0806b20e41a9802f006e026c013842f006a00bc01b809b0872) (ReplayFast.packedGroup 6 0x29246618b06801b01e401a8a49147e056c0ac8b0703220b5c52e400b805a008400589db1a820e44018800d001201d416b89e519ea1972006c0311a82130400783ae80170aac00589e101021784601801702c22e5a005c2ab006e006c01380a5001627244a88189001a008c344830100fa1694021403793ca00a6023891680472e8c4f4400f804e0144007813b07b236041b38429005236ec15d40218012276c06c8021003a006c01b402181b2008418a806f0046025c5ed4021812e27244a88021019e08940cc8a06806f016c02288f701c2257a008c01100d100ce51f8a490d26019c0aa401399ea2e8a005c013012e002a007c0c5001d002e0248d128007000c30b800a800b001448b4031803a34ca00ccceb000e2e8c0228951062a2cf400c82c0804301140c48020805b03e4672400f8556003c1b8402986aa00fc5d4401985ae184a005c637022d001600289ef0052002c4e482a9009e00644a84029871a04bc4ed4019801200940c4810f13e600344f88d05016a25f2005c04b001200ca002c019000a002c1d18b03004727cc07089168033002c063802300320e8c64a8d7f13b627dc4fa81c713e10066154800500160e8c06380230052006426085d716f60dba014c13b00a2025406f8af701fe00b40f6827f01390066060800b800a00641d08b0300d6025c005402182fe020200cc9f713460064002802900620ca40104033804a016a018c0b713e500865df82fd0419007e009805a803300141af82c3003211f4010801e804b117c4fc402193ee0064002802113f2117c194846103c601fc040868314e233645914021898e014a005c00b13e5006615480191352269c01080c9017629c40b28907009e043c4a240219352267402580d3044a00244d7401993e6117405b8a0301ba3272005c0fb139100164be8021000a27dc010800b1346078c00c800913f10086010897d00920092015c08912a100964ed805d1a4e27e2010c97d020227ca00cc45f01c9001626283a10552368c0188c3905aa00cc00c800480172acc66080c7074635fc00580cd00b2017a00cc491065d00464fa84bd13ed002e1d180a7152e0f640614009801627c4004801113de03244e4804b015e01b42f4810c8013006401080090075005e4a780a51225002601080370556002416180170016006415689f102c60b644a880a502de0bec48b80d701dd002601b8063002e006401089e50012254405f807700d6276c0ec89f6804301540314017802233b44d18037055600ac00c806302c60094015803700c6015400c8065009601540b1801905560b0c010804d00ee029400b81030072244a010c04b129e039c0ff802080cb012c26382ab12a20294048402593920f745b28b7507220092030c0a5122d00de00889ee80570044030401f93de268c4f2801f13e5004603181630022006401b8065072a00ac02a891712a2015c08c4065871a001c4ed8ceb0156044430b8637022e341a01bc01100c6058c032808b00e200dc05989f680e30044031808b0032019406b89e5122e01541748cd112a101961c689db19d62794025806500da03a42f4819b00f90196097891680c7002c4f8405782c600040bc817b0be50046008800b00320ab44f8805500750046008800b0032276c4f88055198a168c0044055808a0412029c2a9014500e65ef808e80230044005801913e201dc4a880451ae2337a008c0110586002c00c89a313e2276c0b182d900722544029805502de0bec48b8797012a2f7c1bc860b1935015609d804d014a02c4582809d0636064402b4053801627c40b189c9009605c40478113017227da01cc9db031233545a2805513e9004e02589c88023004405980110016006429589f713ca27c403b816312a2312462680450bb6004c4f98b03065201ec0a5839105ae075c4fa402780a200ba008c9db001600641bc89e513e2058c01380110011009e66f8b5b0bbd004616f80270cd205d45a2400d82c603aa004c009122d002e005800d002a042c4fb400d801613a40298011001a018c4f2400d8016014c00884e900ca00641af89e500720bd41ba8d2d0c6218dc00680ab19d5014e005808b00a5018e031805d13dd014e014805280cb346c005406399ce27cc0258ced13ee0664694807280a703b4508403993de245c4fa89f702c200e2005c02900150096028813b012a032c0078065013a047404f400f8196100c06a400b801600640078051005e0ab401280530075009648b802512a1011e0388046804b011406d400b93de276c0058063004901c60b0800102f605e459d406386f2245c0b082db0b3a2d142f180850119009600589e5122e0aa40b0846300c602f44fa803913ed002e4f789db0a56003c0848019012600941bc808703a2074c4fa8d0913ee002c03880a113e5021e1bc8951009e02c404382d7157a2cc44d1831b1609021e5d78b0701ee056c0a7402593de276c022802513ee02b40e881d3010e27d2049c0930013254400489e48127043c4f28d0513e5003e014800e8123026448b4069814627ca023c04700b5019e0ad8068801f003c4f7406193de279406089a2808f03a40bb83cc801f272400c8061001e0a9c025817113e603440de8066801f012c649860f13b60de40128c9b056627dc48b82d7008e003c4a840619392006403089e51b4a0b9c48b807b0122))) (q (ReplayFast.packedGroup 2 0x54c5d4831b0065001e0018007001706cc5dd400785560d7c0408089008e02ac4a88ce700c1000e01e897d13b6279400580170032000c0b889f28007012c00380090006005423e89f90096020c5338c0b06f6004200cc00b0032005a005c00b13dd005e4ed89e50102324c020802f0051003e000807902b6) (q (ReplayFast.packedGroup 1 0x60018001000a058464c400393b60004015801d0d5e016c02b89f08003279400180070016004c00f8079008e2eec4f789170002003c058800d1346) (ReplayFast.packedGroup 0 0x80090049))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22925 : (runProg 6 (evenMask 217) (s22925,get4 s22925 0) p22925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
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
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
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
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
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
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h108 h111 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6501 u25 25) u37 37) u89 89) u101 101)
  have u80 := (R (R (R (R Z6502 u25 25) u37 37) u89 89) u101 101)
  have u64 := (R (R (R (R Z6503 u25 25) u37 37) u89 89) u101 101)
  have u128 := (R (R (R (R Z6504 u25 25) u37 37) u89 89) u101 101)
  have u10 := (R (R (R (R (R Z7240 u25 25) u37 37) u74 74) u89 89) u101 101)
  have u18 := (R (R (R (R (R Z7514 u25 25) u37 37) u82 82) u89 89) u101 101)
  have u19 := (R (R (R (R (R Z7580 u25 25) u37 37) u83 83) u89 89) u101 101)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s22925 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4446,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1430 32),(R (R Z7720 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2386 112),Z3617⟩,⟨⟨Z308,Z4674,Z308,Z308⟩,(R u96 Z1604 96),Z2796,Z3854⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z6739,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z1924,Z3032,Z4068⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z7125 u25 25) u89 89),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,Z2168,Z3317,Z4247⟩⟩,⟨⟨⟨Z158,Z4506,Z158,Z158⟩,⟨(R u21 Z1480 21),(R (R Z7774 u37 37) u101 101),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2458 48),Z3672⟩,⟨⟨(R Z349 u67 67),Z4905,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2861 u54 54) u64 64),Z3878⟩,⟨⟨Z669,(R (R Z6837 u25 25) u89 89),Z669,Z669⟩,Z2002,Z3093,Z4110⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7344 u25 25) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2229,Z3357,Z4288⟩⟩,⟨⟨⟨Z194,Z4566,Z194,Z194⟩,(R u32 Z1530 32),Z2648,Z3735⟩,⟨⟨(R Z404 u80 80),Z5089,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1763 u114 114),(R u113 Z2927 113),Z3990⟩,⟨⟨Z767,Z6895,Z767,Z767⟩,(R u48 Z2045 48),Z3147,Z4151⟩,⟨⟨(R u96 Z1235 96),Z7381,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2259 48),Z3434,Z4344⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4618,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1572,(R u118 (R u113 Z2708 113) 118),Z3794⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5389,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1843,(R Z2993 u114 114),Z4034⟩,⟨⟨(R u19 (R u18 Z992 18) 19),(R (R Z7013 u37 37) u101 101),(R u19 (R u18 Z992 18) 19),(R u19 (R u18 Z992 18) 19)⟩,Z2084,(R u118 Z3204 118),Z4198⟩,⟨⟨(R u19 Z1377 19),(R (R Z7694 u25 25) u89 89),(R u19 Z1377 19),(R u19 Z1377 19)⟩,(R (R Z2343 u101 101) u111 111),Z3496,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4459,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1444 96),(R (R Z7730 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2390 112),Z3632⟩,⟨⟨Z315,Z4690,Z315,Z315⟩,(R u96 Z1608 96),(R Z2813 u51 51),Z3860⟩,⟨⟨Z618,Z6769,Z618,Z618⟩,(R Z1950 u54 54),(R Z3047 u115 115),Z4078⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),Z7141,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,(R (R Z2184 u74 74) u108 108),Z3321,Z4258⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4522,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1502,(R (R Z7797 u37 37) u101 101),Z1502,Z1502⟩,(R (R u112 (R (R (R Z2487 u80 80) u108 108) u111 111) 112) u128 128),Z3680⟩,⟨⟨(R Z375 u16 16),Z4939,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2866 u54 54) u64 64),Z3883⟩,⟨⟨(R Z695 u16 16),Z6850,(R Z695 u16 16),(R Z695 u16 16)⟩,Z2022,(R (R Z3104 u108 108) u128 128),Z4126⟩,⟨⟨Z1201,(R (R Z7349 u25 25) u89 89),Z1201,Z1201⟩,(R (R Z2236 u108 108) u111 111),Z3385,Z4302⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4582,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u32 Z1534 32),Z2671,Z3759⟩,⟨⟨(R u65 Z450 65),Z5118,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1789 u3 3) u51 51),Z2946,Z4002⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6935 u25 25) u89 89),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u112 Z2058 112),Z3156,Z4162⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z7436 u25 25) u37 37) u89 89) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2295,Z3455,Z4358⟩⟩,⟨⟨⟨Z287,Z4630,Z287,Z287⟩,(R u32 Z1576 32),(R u118 Z2769 118),Z3823⟩,⟨⟨Z548,Z5587,Z548,Z548⟩,Z1848,Z2999,Z4043⟩,⟨⟨Z1034,Z7025,Z1034,Z1034⟩,Z2112,(R Z3232 u64 64),Z4212⟩,⟨⟨Z1405,(R (R Z7699 u25 25) u89 89),Z1405,Z1405⟩,(R u48 Z2350 48),Z3505,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4474,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1451 96),(R (R Z7741 u37 37) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2405 48),Z3642⟩,⟨⟨(R Z323 u3 3),Z4702,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1643 96),Z2827,Z3864⟩,⟨⟨Z628,Z6775,Z628,Z628⟩,(R u118 Z1967 118),Z3054,Z4087⟩,⟨⟨Z1148,(R (R Z7148 u37 37) u101 101),Z1148,Z1148⟩,Z2189,Z3327,Z4266⟩⟩,⟨⟨⟨Z185,Z4538,Z185,Z185⟩,⟨(R Z1515 u89 89),(R (R Z7804 u37 37) u101 101),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u113 Z2518 113),Z3699⟩,⟨⟨Z380,Z4959,Z380,Z380⟩,(R (R Z1735 u2 2) u50 50),Z2873,Z3931⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z6859 u37 37) u101 101),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R (R Z2029 u101 101) u111 111),Z3115,Z4132⟩,⟨⟨(R u32 Z1212 32),Z7353,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z2241 u111 111),Z3395,Z4318⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4598,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1548 96),(R (R Z2675 u114 114) u115 115),Z3763⟩,⟨⟨(R u10 Z478 10),Z5126,(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R Z1814 u67 67) u115 115),Z2965,Z4014⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R (R (R Z6984 u25 25) u37 37) u89 89) u101 101),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,(R u112 Z2067 112),(R (R Z3182 u54 54) u64 64),Z4174⟩,⟨⟨Z1307,(R (R Z7443 u25 25) u89 89),Z1307,Z1307⟩,(R Z2316 u37 37),Z3463,Z4371⟩⟩,⟨⟨⟨Z293,Z4642,Z293,Z293⟩,(R u32 Z1580 32),(R u118 Z2780 118),Z3828⟩,⟨⟨(R Z562 u67 67),Z5637,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1856,Z3018,Z4051⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z7061,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,Z2134,(R Z3236 u64 64),Z4226⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R (R (R Z7706 u25 25) u37 37) u89 89) u101 101),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 Z2362 48),Z3524,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1458 96),Z7755,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2409 48),Z3654⟩,⟨⟨Z336,Z4718,Z336,Z336⟩,(R u96 Z1649 96),(R Z2835 u115 115),Z3874⟩,⟨⟨Z654,(R (R Z6832 u25 25) u89 89),Z654,Z654⟩,(R Z1972 u101 101),(R Z3078 u64 64),Z4098⟩,⟨⟨(R u21 (R u19 Z1161 19) 21),Z7167,(R u21 (R u19 Z1161 19) 21),(R u21 (R u19 Z1161 19) 21)⟩,Z2206,Z3337,Z4278⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4554,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1520 32),(R (R Z7815 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2628,Z3716⟩,⟨⟨Z392,Z4990,Z392,Z392⟩,Z1756,(R u118 Z2882 118),Z3979⟩,⟨⟨(R Z749 u16 16),Z6870,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u48 Z2038 48),Z3135,Z4140⟩,⟨⟨(R u32 Z1219 32),(R (R Z7370 u37 37) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2249 48),Z3418,Z4330⟩⟩,⟨⟨⟨Z261,Z4610,Z261,Z261⟩,(R u96 Z1558 96),Z2681,Z3769⟩,⟨⟨Z518,Z5345,Z518,Z518⟩,Z1821,Z2984,Z4023⟩,⟨⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R Z6993 u37 37) u101 101),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,(R u112 Z2074 112),Z3191,Z4186⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7688 u25 25) u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2328,Z3488,Z4386⟩⟩,⟨⟨⟨Z297,Z4658,Z297,Z297⟩,(R u96 Z1600 96),(R u118 (R Z2785 u114 114) 118),Z3832⟩,⟨⟨(R u10 Z567 10),Z6725,(R u10 Z567 10),(R u10 Z567 10)⟩,(R Z1865 u108 108),Z3026,Z4062⟩,⟨⟨(R u21 Z1052 21),(R (R Z7074 u37 37) u101 101),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u10 Z2145 10),(R (R Z3258 u111 111) u128 128),Z4238⟩,⟨⟨(R u32 Z1419 32),(R (R (R (R Z7711 u25 25) u37 37) u89 89) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2376 112),Z3613,Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4450,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1431 32),(R (R Z7721 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2387 112),Z3618⟩,⟨⟨Z309,Z4678,Z309,Z309⟩,(R u96 Z1605 96),Z2797,Z3855⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z6742,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,(R (R Z1945 u37 37) u54 54),Z3035,Z4070⟩,⟨⟨Z1095,(R (R Z7129 u37 37) u101 101),Z1095,Z1095⟩,Z2170,Z3318,Z4250⟩⟩,⟨⟨⟨Z159,Z4510,Z159,Z159⟩,⟨(R u21 Z1481 21),Z7776,(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u48 Z2462 48),Z3674⟩,⟨⟨(R Z352 u67 67),Z4906,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2862 u54 54) u64 64),Z3879⟩,⟨⟨Z670,(R (R Z6838 u25 25) u89 89),Z670,Z670⟩,Z2009,(R (R Z3099 u108 108) u128 128),Z4114⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R (R (R Z7345 u25 25) u37 37) u89 89) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2230,Z3359,Z4290⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4570,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1531 32),(R (R Z2649 u50 50) u51 51),Z3737⟩,⟨⟨(R Z405 u80 80),Z5093,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1765,(R u113 Z2930 113),Z3991⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6897,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u48 Z2047 48),Z3152,Z4154⟩,⟨⟨(R u96 Z1236 96),Z7386,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2260 48),Z3439,Z4346⟩⟩,⟨⟨⟨Z276,Z4619,Z276,Z276⟩,(R u32 Z1573 32),(R u118 (R u113 Z2712 113) 118),Z3799⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5434,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1844,(R Z2994 u114 114),Z4038⟩,⟨⟨(R u19 (R u18 Z993 18) 19),(R (R Z7014 u37 37) u101 101),(R u19 (R u18 Z993 18) 19),(R u19 (R u18 Z993 18) 19)⟩,(R (R Z2107 u9 9) u57 57),(R Z3207 u128 128),Z4202⟩,⟨⟨(R u19 Z1380 19),(R (R Z7695 u25 25) u89 89),(R u19 Z1380 19),(R u19 Z1380 19)⟩,(R (R Z2345 u101 101) u111 111),Z3498,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1445 96),(R (R Z7731 u25 25) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2402 48),Z3633⟩,⟨⟨Z316,Z4694,Z316,Z316⟩,Z1624,Z2821,Z3861⟩,⟨⟨Z621,Z6770,Z621,Z621⟩,(R u118 Z1962 118),(R Z3049 u115 115),Z4080⟩,⟨⟨(R u118 Z1137 118),Z7143,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R (R Z2185 u74 74) u108 108),Z3323,Z4259⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4526,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1508,(R (R Z7799 u37 37) u101 101),Z1508,Z1508⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3683⟩,⟨⟨(R Z377 u16 16),Z4942,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u113 (R u65 Z1705 65) 113),(R u118 Z2867 118),Z3884⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z6852,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R (R Z2024 u101 101) u111 111),Z3105,Z4128⟩,⟨⟨(R u32 Z1206 32),(R (R Z7350 u25 25) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R Z2237 u108 108) u111 111),Z3392,Z4306⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4586,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u32 Z1535 32),Z2672,Z3760⟩,⟨⟨(R u10 Z471 10),Z5120,(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R Z1791 u3 3) u51 51),Z2958,Z4006⟩,⟨⟨(R u18 Z894 18),(R (R Z6938 u37 37) u101 101),(R u18 Z894 18),(R u18 Z894 18)⟩,(R u112 Z2061 112),Z3157,Z4166⟩,⟨⟨(R u96 Z1244 96),(R (R Z7437 u25 25) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2302,Z3456,Z4362⟩⟩,⟨⟨⟨Z288,Z4634,Z288,Z288⟩,(R u32 Z1577 32),(R u118 Z2774 118),Z3825⟩,⟨⟨Z557,Z5618,Z557,Z557⟩,Z1850,Z3005,Z4046⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7034,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2130,(R Z3233 u64 64),Z4214⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R (R Z7701 u25 25) u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u48 Z2351 48),Z3506,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4478,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1452 96),(R (R Z7744 u37 37) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2406 48),Z3644⟩,⟨⟨(R Z326 u3 3),Z4706,(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1644 96),Z2829,Z3866⟩,⟨⟨Z634,(R (R Z6829 u25 25) u89 89),Z634,Z634⟩,Z1968,Z3066,Z4090⟩,⟨⟨(R u21 Z1151 21),Z7154,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2203,Z3328,Z4270⟩⟩,⟨⟨⟨Z186,Z4542,Z186,Z186⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7805 u37 37) u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u113 Z2519 113),Z3703⟩,⟨⟨Z383,Z4980,Z383,Z383⟩,(R (R Z1736 u2 2) u50 50),Z2876,Z3974⟩,⟨⟨Z724,(R (R Z6860 u37 37) u101 101),Z724,Z724⟩,Z2030,Z3121,Z4134⟩,⟨⟨(R u32 Z1215 32),(R (R Z7362 u37 37) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2243 48),Z3397,Z4320⟩⟩,⟨⟨⟨Z247,Z4602,Z247,Z247⟩,(R u96 Z1549 96),(R (R Z2676 u114 114) u115 115),Z3764⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5129,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R (R Z1815 u67 67) u115 115),(R (R Z2970 u50 50) u57 57),Z4015⟩,⟨⟨(R u19 Z941 19),(R (R Z6988 u25 25) u89 89),(R u19 Z941 19),(R u19 Z941 19)⟩,(R u112 Z2070 112),(R (R Z3184 u54 54) u64 64),Z4178⟩,⟨⟨(R u18 (R u10 Z1327 10) 18),(R (R Z7445 u37 37) u101 101),(R u18 (R u10 Z1327 10) 18),(R u18 (R u10 Z1327 10) 18)⟩,Z2318,Z3464,Z4374⟩⟩,⟨⟨⟨Z294,Z4646,Z294,Z294⟩,(R u32 Z1581 32),(R u118 (R Z2781 u114 114) 118),Z3829⟩,⟨⟨(R Z563 u67 67),Z5687,(R Z563 u67 67),(R Z563 u67 67)⟩,Z1857,(R (R Z3020 u51 51) u57 57),Z4054⟩,⟨⟨(R u21 Z1044 21),Z7064,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2135,Z3248,Z4227⟩,⟨⟨Z1413,(R (R (R (R Z7708 u25 25) u37 37) u89 89) u101 101),Z1413,Z1413⟩,(R u48 Z2363 48),Z3525,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4494,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1463,Z7757,Z1463,Z1463⟩,(R u48 Z2410 48),Z3656⟩,⟨⟨Z346,Z4722,Z346,Z346⟩,(R u96 Z1652 96),(R Z2836 u115 115),Z3875⟩,⟨⟨Z660,(R (R Z6833 u25 25) u89 89),Z660,Z660⟩,Z1977,Z3080,Z4102⟩,⟨⟨(R u21 Z1164 21),Z7168,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2209,Z3339,Z4279⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4555,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1521 32),Z7838,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2645,Z3719⟩,⟨⟨Z395,Z5075,Z395,Z395⟩,(R Z1759 u114 114),(R Z2891 u128 128),Z3982⟩,⟨⟨Z761,Z6872,Z761,Z761⟩,(R u48 Z2039 48),Z3138,Z4142⟩,⟨⟨(R u32 Z1221 32),(R (R Z7371 u37 37) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2253 48),Z3424,Z4334⟩⟩,⟨⟨⟨Z262,Z4611,Z262,Z262⟩,(R u96 Z1559 96),(R u49 Z2692 49),Z3771⟩,⟨⟨Z519,Z5354,Z519,Z519⟩,Z1822,Z2985,Z4026⟩,⟨⟨Z989,Z7005,Z989,Z989⟩,(R u112 Z2076 112),(R u118 Z3192 118),Z4187⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R (R Z7689 u25 25) u37 37) u89 89) u101 101),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,Z2331,Z3489,Z4390⟩⟩,⟨⟨⟨Z298,Z4662,Z298,Z298⟩,(R u96 Z1601 96),(R u118 (R Z2786 u114 114) 118),Z3847⟩,⟨⟨(R u10 Z580 10),Z6732,(R u10 Z580 10),(R u10 Z580 10)⟩,(R Z1868 u108 108),Z3028,Z4064⟩,⟨⟨(R u21 Z1058 21),Z7076,(R u21 Z1058 21),(R u21 Z1058 21)⟩,(R u10 Z2146 10),(R (R Z3260 u111 111) u128 128),Z4242⟩,⟨⟨(R u32 Z1420 32),(R (R Z7715 u25 25) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2377 112),Z3614,Z4438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1432 32),(R (R Z7728 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2388 112),Z3619⟩,⟨⟨Z310,Z4682,Z310,Z310⟩,(R u96 Z1606 96),Z2807,Z3858⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6744,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R Z1946 u37 37),Z3044,Z4071⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z7133,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,Z2179,Z3319,Z4254⟩⟩,⟨⟨⟨Z160,Z4514,Z160,Z160⟩,⟨(R u21 Z1486 21),Z7783,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3675⟩,⟨⟨Z353,Z4908,Z353,Z353⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2864 u54 54) u64 64),Z3880⟩,⟨⟨Z671,Z6842,Z671,Z671⟩,Z2010,(R (R Z3101 u108 108) u128 128),Z4118⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z7346 u25 25) u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2231,Z3378,Z4294⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4574,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u32 Z1532 32),(R (R Z2651 u50 50) u51 51),Z3756⟩,⟨⟨(R u65 Z443 65),Z5095,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1770,(R u113 Z2933 113),Z3994⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z6921 u25 25) u89 89),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u48 Z2048 48),Z3153,Z4155⟩,⟨⟨(R u96 Z1238 96),Z7392,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2261 48),Z3451,Z4350⟩⟩,⟨⟨⟨Z284,Z4622,Z284,Z284⟩,(R u32 Z1574 32),(R u113 Z2718 113),Z3800⟩,⟨⟨Z544,Z5436,Z544,Z544⟩,Z1845,(R Z2996 u114 114),Z4039⟩,⟨⟨(R u19 Z999 19),(R (R Z7015 u37 37) u101 101),(R u19 Z999 19),(R u19 Z999 19)⟩,(R (R Z2108 u9 9) u57 57),Z3211,Z4206⟩,⟨⟨(R Z1383 u25 25),(R (R (R (R Z7697 u25 25) u37 37) u89 89) u101 101),(R Z1383 u25 25),(R Z1383 u25 25)⟩,Z2348,Z3500,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4466,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1446 96),(R (R Z7733 u37 37) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2403 48),Z3639⟩,⟨⟨Z320,Z4698,Z320,Z320⟩,(R u32 Z1627 32),Z2822,Z3862⟩,⟨⟨Z622,(R (R Z6771 u37 37) u101 101),Z622,Z622⟩,Z1963,(R Z3051 u115 115),Z4082⟩,⟨⟨(R u118 Z1141 118),(R (R Z7145 u37 37) u101 101),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R (R Z2186 u74 74) u108 108),Z3325,Z4260⟩⟩,⟨⟨⟨Z178,Z4530,Z178,Z178⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7800 u37 37) u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u113 Z2515 113),Z3684⟩,⟨⟨(R Z378 u16 16),Z4945,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1712,(R u118 Z2869 118),Z3885⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z6856 u37 37) u101 101),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R (R Z2025 u101 101) u111 111),Z3108,Z4130⟩,⟨⟨(R u32 Z1209 32),(R (R Z7351 u25 25) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2238 u108 108) u111 111),Z3393,Z4310⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4590,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1546 96),Z2673,Z3761⟩,⟨⟨(R u10 Z472 10),Z5121,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1796,Z2959,Z4007⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),Z6945,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,(R u112 Z2064 112),(R (R Z3179 u54 54) u64 64),Z4170⟩,⟨⟨(R u96 Z1245 96),(R (R Z7441 u25 25) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2307,Z3460,Z4366⟩⟩,⟨⟨⟨Z289,Z4638,Z289,Z289⟩,(R u32 Z1578 32),(R u118 Z2775 118),Z3826⟩,⟨⟨(R Z559 u67 67),Z5624,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1851,Z3006,Z4047⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z7059,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z2131,(R Z3234 u64 64),Z4218⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7703 u25 25) u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2359 48),Z3519,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4482,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1456 96),(R (R Z7745 u37 37) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2407 48),Z3649⟩,⟨⟨Z334,Z4710,Z334,Z334⟩,(R u96 Z1645 96),Z2833,Z3868⟩,⟨⟨Z647,(R (R Z6830 u25 25) u89 89),Z647,Z647⟩,(R u118 Z1969 118),(R Z3075 u64 64),Z4091⟩,⟨⟨(R u21 (R u19 Z1159 19) 21),Z7159,(R u21 (R u19 Z1159 19) 21),(R u21 (R u19 Z1159 19) 21)⟩,Z2204,Z3333,Z4274⟩⟩,⟨⟨⟨Z187,Z4546,Z187,Z187⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7806 u37 37) u101 101),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u113 Z2520 113),Z3704⟩,⟨⟨Z386,Z4982,Z386,Z386⟩,(R (R Z1737 u2 2) u50 50),(R u118 Z2878 118),Z3975⟩,⟨⟨(R Z747 u16 16),(R (R Z6861 u37 37) u101 101),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u48 Z2032 48),Z3132,Z4135⟩,⟨⟨(R u32 Z1216 32),Z7363,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2247 48),Z3399,Z4322⟩⟩,⟨⟨⟨Z250,Z4603,Z250,Z250⟩,(R u96 Z1556 96),(R (R Z2677 u114 114) u115 115),Z3765⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5159,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R (R Z1817 u67 67) u115 115),Z2973,Z4018⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R Z6989 u25 25) u89 89),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,(R u112 Z2071 112),(R u118 Z3189 118),Z4182⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7461 u37 37) u101 101),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R Z2319 u37 37),Z3465,Z4378⟩⟩,⟨⟨⟨Z295,Z4650,Z295,Z295⟩,(R u32 Z1582 32),(R u118 (R Z2782 u114 114) 118),Z3830⟩,⟨⟨(R Z564 u67 67),(R (R Z6720 u25 25) u89 89),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1860,(R (R Z3023 u51 51) u57 57),Z4058⟩,⟨⟨(R u21 Z1045 21),Z7066,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z2136,Z3250,Z4230⟩,⟨⟨(R u32 Z1414 32),(R (R (R (R Z7709 u25 25) u37 37) u89 89) u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2364 48),Z3572,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1466,Z7763,Z1466,Z1466⟩,(R u48 Z2411 48),Z3660⟩,⟨⟨(R Z347 u67 67),Z4726,(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2839 u115 115),Z3876⟩,⟨⟨Z665,(R (R Z6835 u25 25) u89 89),Z665,Z665⟩,Z1996,Z3082,Z4103⟩,⟨⟨(R u19 Z1167 19),(R (R Z7296 u25 25) u89 89),(R u19 Z1167 19),(R u19 Z1167 19)⟩,Z2212,Z3351,Z4282⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4558,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1522 32),Z2646,Z3730⟩,⟨⟨Z398,Z5079,Z398,Z398⟩,(R Z1761 u114 114),(R u113 Z2921 113),Z3986⟩,⟨⟨Z762,Z6892,Z762,Z762⟩,(R u48 Z2041 48),Z3141,Z4146⟩,⟨⟨(R u96 Z1229 96),(R (R Z7374 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2254 48),Z3427,Z4335⟩⟩,⟨⟨⟨Z263,Z4614,Z263,Z263⟩,(R u96 Z1560 96),(R u49 (R u21 Z2694 21) 49),Z3773⟩,⟨⟨Z522,Z5383,Z522,Z522⟩,Z1828,Z2988,Z4030⟩,⟨⟨(R u19 (R u18 Z990 18) 19),(R (R Z7009 u37 37) u101 101),(R u19 (R u18 Z990 18) 19),(R u19 (R u18 Z990 18) 19)⟩,Z2079,(R u118 Z3193 118),Z4190⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z7690 u25 25) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,Z2340,Z3493,Z4394⟩⟩,⟨⟨⟨Z299,Z4666,Z299,Z299⟩,(R u96 Z1602 96),Z2787,Z3849⟩,⟨⟨(R Z590 u16 16),(R (R Z6737 u25 25) u89 89),(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1869 u108 108),Z3029,Z4066⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R (R (R Z7120 u25 25) u37 37) u89 89) u101 101),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,(R u10 Z2156 10),(R (R Z3261 u111 111) u128 128),Z4243⟩,⟨⟨(R u32 Z1424 32),(R (R Z7716 u25 25) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2378 112),Z3615,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1440 96),(R (R Z7729 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2389 112),Z3620⟩,⟨⟨Z314,Z4686,Z314,Z314⟩,(R u96 Z1607 96),(R Z2810 u51 51),Z3859⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z6768 u25 25) u89 89),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,(R (R Z1948 u37 37) u54 54),(R Z3046 u115 115),Z4074⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z7139,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,(R Z2183 u108 108),Z3320,Z4255⟩⟩,⟨⟨⟨Z161,Z4518,Z161,Z161⟩,⟨(R Z1489 u25 25),Z7785,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2478 112),Z3677⟩,⟨⟨Z354,Z4937,Z354,Z354⟩,(R u113 (R u65 Z1695 65) 113),(R Z2865 u64 64),Z3881⟩,⟨⟨(R u10 Z676 10),Z6844,(R u10 Z676 10),(R u10 Z676 10)⟩,Z2013,(R (R Z3103 u108 108) u128 128),Z4122⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7347 u25 25) u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z2235,Z3384,Z4298⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4578,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1533 32),(R (R Z2652 u50 50) u51 51),Z3758⟩,⟨⟨(R u65 Z447 65),Z5115,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1788 u3 3) u51 51),(R u113 Z2936 113),Z3998⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z6924 u37 37) u101 101),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u48 Z2050 48),Z3155,Z4158⟩,⟨⟨(R u96 Z1241 96),(R (R Z7435 u25 25) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2266,Z3452,Z4354⟩⟩,⟨⟨⟨Z285,Z4626,Z285,Z285⟩,(R u32 Z1575 32),(R u118 Z2762 118),Z3820⟩,⟨⟨Z545,Z5480,Z545,Z545⟩,Z1847,(R Z2997 u114 114),Z4042⟩,⟨⟨(R u18 Z1005 18),Z7020,(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2110,Z3222,Z4210⟩,⟨⟨Z1396,(R (R Z7698 u25 25) u89 89),Z1396,Z1396⟩,(R u48 Z2349 48),Z3503,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4470,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1450 96),Z7735,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2404 48),Z3641⟩,⟨⟨(R Z322 u3 3),Z4699,(R Z322 u3 3),(R Z322 u3 3)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2823,Z3863⟩,⟨⟨Z627,Z6773,Z627,Z627⟩,(R u118 Z1966 118),Z3052,Z4086⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7146 u37 37) u101 101),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R (R Z2188 u74 74) u108 108),Z3326,Z4262⟩⟩,⟨⟨⟨Z184,Z4534,Z184,Z184⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7801 u37 37) u101 101),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2517 113),Z3697⟩,⟨⟨(R Z379 u16 16),Z4953,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1723,Z2872,Z3886⟩,⟨⟨(R Z721 u80 80),(R (R Z6857 u37 37) u101 101),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z2027 u101 101) u111 111),Z3109,Z4131⟩,⟨⟨(R u32 Z1210 32),(R (R Z7352 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2240 u108 108) u111 111),Z3394,Z4314⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4594,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1547 96),Z2674,Z3762⟩,⟨⟨(R u10 Z475 10),Z5122,(R u10 Z475 10),(R u10 Z475 10)⟩,(R Z1812 u115 115),Z2962,Z4010⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R Z6982 u25 25) u89 89),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,(R u112 Z2065 112),(R Z3181 u64 64),Z4171⟩,⟨⟨(R u96 Z1247 96),(R (R Z7442 u25 25) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2314,Z3462,Z4370⟩⟩,⟨⟨⟨Z290,Z4639,Z290,Z290⟩,(R u32 Z1579 32),(R u118 Z2776 118),Z3827⟩,⟨⟨(R Z560 u67 67),Z5633,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1854,Z3009,Z4050⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R (R Z7060 u37 37) u101 101),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,Z2133,(R Z3235 u64 64),Z4222⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R (R (R Z7705 u25 25) u37 37) u89 89) u101 101),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2360 48),Z3521,Z4422⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4486,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z7747 u37 37) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2408 48),Z3651⟩,⟨⟨Z335,Z4714,Z335,Z335⟩,(R u96 Z1648 96),(R Z2834 u115 115),Z3873⟩,⟨⟨Z648,(R (R (R (R Z6831 u25 25) u37 37) u89 89) u101 101),Z648,Z648⟩,(R u118 Z1970 118),(R Z3077 u64 64),Z4094⟩,⟨⟨(R u21 (R u19 Z1160 19) 21),Z7161,(R u21 (R u19 Z1160 19) 21),(R u21 (R u19 Z1160 19) 21)⟩,Z2205,Z3335,Z4276⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4550,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1519,(R (R Z7813 u37 37) u101 101),Z1519,Z1519⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3706⟩,⟨⟨Z389,Z4986,Z389,Z389⟩,Z1753,(R u118 Z2879 118),Z3978⟩,⟨⟨(R Z748 u16 16),(R (R Z6862 u37 37) u101 101),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u48 Z2035 48),Z3134,Z4138⟩,⟨⟨(R u32 Z1218 32),Z7364,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2248 48),Z3417,Z4326⟩⟩,⟨⟨⟨Z257,Z4606,Z257,Z257⟩,(R u96 Z1557 96),(R (R Z2678 u114 114) u115 115),Z3767⟩,⟨⟨Z512,Z5343,Z512,Z512⟩,Z1818,Z2978,Z4022⟩,⟨⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R Z6991 u25 25) u89 89),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,(R u112 Z2073 112),Z3190,Z4183⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7464 u37 37) u101 101),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2327,Z3467,Z4382⟩⟩,⟨⟨⟨Z296,Z4654,Z296,Z296⟩,(R u96 Z1599 96),(R u118 (R Z2783 u114 114) 118),Z3831⟩,⟨⟨Z565,(R (R Z6723 u37 37) u101 101),Z565,Z565⟩,Z1863,(R (R Z3025 u51 51) u57 57),Z4059⟩,⟨⟨(R u21 Z1046 21),(R (R Z7071 u25 25) u89 89),(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z2144,Z3252,Z4234⟩,⟨⟨(R u32 Z1418 32),(R (R (R (R Z7710 u25 25) u37 37) u89 89) u101 101),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2375 112),Z3591,Z4434⟩⟩⟩,⟨⟨⟨⟨Z141,Z4502,Z141,Z141⟩,⟨(R u21 Z1475 21),(R (R Z7770 u37 37) u101 101),(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u48 Z2456 48),Z3671⟩,⟨⟨(R Z348 u67 67),Z4730,(R Z348 u67 67),(R Z348 u67 67)⟩,Z1659,Z2840,Z3877⟩,⟨⟨Z666,(R (R Z6836 u25 25) u89 89),Z666,Z666⟩,(R Z2001 u37 37),Z3087,Z4106⟩,⟨⟨Z1184,(R (R Z7343 u25 25) u89 89),Z1184,Z1184⟩,Z2214,Z3352,Z4286⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4562,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1523 32),Z2647,Z3733⟩,⟨⟨(R Z403 u80 80),Z5081,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1762 u114 114),(R u113 Z2924 113),Z3987⟩,⟨⟨Z764,(R (R Z6893 u37 37) u101 101),Z764,Z764⟩,(R u48 Z2044 48),Z3144,Z4150⟩,⟨⟨(R u96 Z1232 96),(R (R Z7375 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2255 48),Z3430,Z4338⟩⟩,⟨⟨⟨Z267,Z4615,Z267,Z267⟩,(R u96 Z1561 96),(R u49 (R u21 Z2699 21) 49),Z3774⟩,⟨⟨Z531,Z5384,Z531,Z531⟩,Z1834,Z2991,Z4031⟩,⟨⟨(R u19 (R u18 Z991 18) 19),(R (R Z7012 u37 37) u101 101),(R u19 (R u18 Z991 18) 19),(R u19 (R u18 Z991 18) 19)⟩,Z2083,(R u118 Z3201 118),Z4194⟩,⟨⟨Z1360,(R (R Z7691 u25 25) u89 89),Z1360,Z1360⟩,(R (R Z2342 u101 101) u111 111),Z3495,Z4395⟩⟩,⟨⟨⟨Z300,Z4670,Z300,Z300⟩,(R u96 Z1603 96),Z2795,Z3852⟩,⟨⟨Z599,Z6738,Z599,Z599⟩,(R Z1870 u108 108),Z3031,Z4067⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R Z7124 u25 25) u89 89),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,Z2167,(R (R Z3262 u111 111) u128 128),Z4246⟩,⟨⟨(R u32 Z1426 32),(R (R Z7719 u25 25) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2385 112),Z3616,Z4444⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22925 ok22925)
