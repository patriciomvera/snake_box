import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s27446 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 711654507528044572) (lf 286731) (lf 286731)) (node (lf 89464347826477860678582308) (lf 9372080983420424912926) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 113813078204559) (lf 945864784204152902) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105067032763) (lf 91267250044948) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 95117487743109) (lf 1116991671687995444) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405011) (lf 9298140900131284402234) (lf 12282405011) (lf 12282405011)) (node (lf 135804653068499) (lf 909811796251197448) (lf 135804653068499) (lf 135804653068499)) (node (lf 3293455) (lf 891797393312612378) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 7379472327789397770256) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845856923) (lf 725164211797442572) (lf 16845856923) (lf 16845856923)) (node (lf 14832853149) (lf 693631315676971020) (lf 14832853149) (lf 14832853149)) (node (lf 3440961) (lf 135247850012708) (lf 3440961) (lf 3440961))) (node (node (lf 33537051025429) (lf 7379472334386467536924) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758963845) (lf 891801246972297238) (lf 13758963845) (lf 13758963845)) (node (lf 13429734148749316948012) (lf 747675606019506190) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3228023) (lf 135247849947240) (lf 3228023) (lf 3228023)))) (node (node (node (lf 13355835527) (lf 756691603313459230) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8855401018067335692328) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 17248632940) (lf 5436416017) (lf 5436416017)) (node (lf 140754468946108) (lf 1126015363751493652) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 43433863553039) (lf 1135019264605519907) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437260579666835849238) (lf 9372026966613175435342) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901717) (lf 909835985507368968) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 891797395863027738) (lf 3408153) (lf 3408153))) (node (node (lf 118209782210711) (lf 6641530511643681980440) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1125988426924900364) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 9224119711366920847372) (lf 8523603999) (lf 8523603999)) (node (lf 3359055) (lf 945847188998209574) (lf 3359055) (lf 3359055))) (node (node (lf 52228882915343) (lf 9371783744745506291740) (lf 52228882915343) (lf 52228882915343)) (node (lf 113812943986823) (lf 1157533966220705818) (lf 113812943986823) (lf 113812943986823)) (node (lf 16174948529) (lf 891790798524825614) (lf 16174948529) (lf 16174948529)) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 783718698635870248) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702671) (lf 7822320306140008218676) (lf 11879702671) (lf 11879702671)) (node (lf 1522266157846519874) (lf 141303753916520) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1056889) (lf 82470620135446) (lf 1056889) (lf 1056889))) (node (node (lf 927828394321764486) (lf 1117024657037197379) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825655833) (lf 9372081032898448162936) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978075) (lf 1125974681821478920) (lf 67626206978075) (lf 67626206978075)) (node (lf 3195173) (lf 1125984577426096154) (lf 3195173) (lf 3195173))) (node (node (lf 84628054252200188107194376) (lf 8043537104443686584344) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 88520216346638) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 9224317869750525509644) (lf 1827025) (lf 1827025)) (node (lf 3408225) (lf 945864780378947654) (lf 3408225) (lf 3408225))) (node (node (lf 270361) (lf 9372080982320913285148) (lf 270361) (lf 270361)) (node (lf 13490512009) (lf 108862456250404) (lf 13490512009) (lf 13490512009)) (node (lf 1684412239320891446) (lf 1125977980356329486) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 756683906732064784))) (node (node (node (lf 7379454317793297612932) (lf 981879282806915107) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702993) (lf 9371900852629469298742) (lf 3288702993) (lf 3288702993)) (node (lf 14832804051) (lf 7748272096877392019464) (lf 14832804051) (lf 14832804051)) (node (lf 3449251) (lf 111060741685270) (lf 3449251) (lf 3449251))) (node (node (lf 114908697059465) (lf 6420169578360718196752) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 111061480046600) (lf 16711622825) (lf 16711622825)) (node (lf 138003407790235) (lf 111060069810188) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408175) (lf 108858899480612) (lf 3408175) (lf 3408175))) (node (node (lf 10404224882845128286218) (lf 6420178592157042720796) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105535) (lf 13557047316) (lf 2105535) (lf 2105535)) (node (lf 66528037642313) (lf 5682272792713718054926) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342697) (lf 13556875368) (lf 3342697) (lf 3342697))) (node (node (lf 1324087979945549858) (lf 7896044219945569435678) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14027432077) (lf 141300801519654) (lf 14027432077) (lf 14027432077)) (node (lf 140754200477912) (lf 84669374873620) (lf 140754200477912) (lf 140754200477912)) (lf 711652306357305368)))) (node (node (node (node (lf 1204357) (lf 837755297094647836) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 7896026211044618059816) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 122609439662223) (lf 108858899480609) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144052860663316666) (lf 108858631045140) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 112711552835717) (lf 1135007169977540662) (lf 112711552835717) (lf 112711552835717)) (node (lf 12483739828) (lf 9372080998813587701818) (lf 12483739828) (lf 12483739828)) (node (lf 135804116164759) (lf 9224065665972369047560) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490065) (lf 84669643391002) (lf 3490065) (lf 3490065))) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 747686058225090572) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 891789696731217932) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 891803992932794406) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736230924) (lf 9297969746852769595420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1745101) (lf 1157540563022135318) (lf 1745101) (lf 1745101)) (node (lf 16174932143) (lf 78072305188878) (lf 16174932143) (lf 16174932143)) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 819741997224189982) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686285) (lf 9298239969427482083368) (lf 11879686285) (lf 11879686285)) (node (lf 16174948559) (lf 141304023040122) (lf 16174948559) (lf 16174948559)) (node (lf 2089087) (lf 6125012669280108625942) (lf 2089087) (lf 2089087))) (node (node (lf 43433863667727) (lf 981901273039798307) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577405111) (lf 9298140915524447191126) (lf 16577405111) (lf 16577405111)) (node (lf 8120901657) (lf 9224263824355973709832) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 111061010022426) (lf 3522841) (lf 3522841))) (node (node (lf 7896026205551489900690) (lf 7895909108658213191704) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228341807) (lf 725162012908371982) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 891789699281633292) (lf 14967070879) (lf 14967070879)) (node (lf 3195219) (lf 91267250585638) (lf 3195219) (lf 3195219))) (node (node (lf 86441664369572614550798358) (lf 8043699236229295472668) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 963883583378350214) (lf 88521021653018) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528305913909) (lf 945866981952339982) (lf 66528305913909) (lf 66528305913909)) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 954855485616971816) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419407) (lf 9150539922645040398388) (lf 11745419407) (lf 11745419407)) (node (lf 119861130461395) (lf 17247928428) (lf 119861130461395) (lf 119861130461395)) (node (lf 2105593) (lf 909818394260586518) (lf 2105593) (lf 2105593))) (node (node (lf 1187857) (lf 1144046255204073539) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 1157502079175065608) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 6124958620587021942796) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326245) (lf 9224480007033692536858) (lf 3326245) (lf 3326245))) (node (node (lf 972878685320454294) (lf 9150395792063801491480) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819226783) (lf 1125988427059118094) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 76973599457292) (lf 1810641) (lf 1810641)) (node (lf 3514795) (lf 9224317901636362715206) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 7895963155152276619294) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 10805379108) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905775308983) (lf 747680004065902612) (lf 136905775308983) (lf 136905775308983)) (lf 837748700024881168))) (node (node (node (lf 1812045835) (lf 1135001672419213347) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 9150666024534118629430) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 9224011622776840503304) (lf 65426781003847) (lf 65426781003847)) (node (lf 3383707) (lf 945838392368316438) (lf 3383707) (lf 3383707))) (node (node (lf 7674638256168252850316) (lf 7600761199080276983824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 141296371826696) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029609626) (lf 1125976880844013580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 115462277578788) (lf 3391797) (lf 3391797))) (node (node (lf 102814874558611) (lf 7822131141761518780444) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105533) (lf 10805411860) (lf 2105533) (lf 2105533)) (node (lf 1621361844068098088) (lf 675618016679084046) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3309933) (lf 13556940908) (lf 3309933) (lf 3309933))) (node (node (lf 819750800968704134) (lf 9297996769550045495326) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535523106831) (lf 141298385092646) (lf 44535523106831) (lf 44535523106831)) (node (lf 69827377979499) (lf 108856349065236) (lf 69827377979499) (lf 69827377979499)) (lf 783709902542848024)))) (node (node (node (node (lf 1122437) (lf 954848888546943004) (lf 1122437) (lf 1122437)) (node (lf 828759099802173576) (lf 7379535391378320605224) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1712209) (lf 1107994370789785670) (lf 1712209) (lf 1712209)) (node (lf 68727732084845) (lf 13556842516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 918828891648401540) (lf 981894675969933347) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 8855419050058031251528) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 74774038741000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277077) (lf 909818394529021978) (lf 3277077) (lf 3277077))) (node (node (lf 47832447049751) (lf 9298059812248247402512) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 945844441829752844) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 76973061996556) (lf 6376087639) (lf 6376087639)) (node (lf 3260743) (lf 945866983562952742) (lf 3260743) (lf 3260743))) (node (node (lf 990895282853224602) (lf 9371765730346996776988) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 116561924391044) (lf 88520753315862) (lf 116561924391044) (lf 116561924391044)) (node (lf 16107815086) (lf 1125977980355772430) (lf 16107815086) (lf 16107815086)) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 954849988058832926) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189316623) (lf 9372080988917983051816) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 1108000967859552338) (lf 14027432081) (lf 14027432081)) (node (lf 14093889002893308837950) (lf 693636813235109910) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 9961593105864873598986) (lf 981902372551442467) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12282290327) (lf 9372081014206750490710) (lf 12282290327) (lf 12282290327)) (node (lf 14564384921) (lf 111059802161160) (lf 14564384921) (lf 14564384921)) (node (lf 3277083) (lf 1126010967852793882) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 7379409281792660979736) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 88520215789582) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 111060070498316) (lf 17114587343) (lf 17114587343)) (node (lf 3342675) (lf 1125991174495895590) (lf 3342675) (lf 3342675))) (node (node (lf 7010483411371519295630) (lf 9298122869240100470812) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1646665) (lf 1107974029354909722) (lf 1646665) (lf 1646665)) (node (lf 1675405039931916340) (lf 1107996568537972750) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506559))) (node (node (node (lf 110512261111941) (lf 1116985074618228776) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433743) (lf 9372026952319524274228) (lf 1433743) (lf 1433743)) (node (lf 119861130453138) (lf 1157562559697469558) (lf 119861130453138) (lf 119861130453138)) (node (lf 3219847) (lf 9224119716864478986262) (lf 3219847) (lf 3219847))) (node (node (lf 26939175837705) (lf 6862873421732043227152) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 141296371138568) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 639588120148426764) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 91266444738596) (lf 3260711) (lf 3260711))) (node (node (lf 17044376608779) (lf 7600959361861928157208) (lf 17044376608779) (lf 17044376608779)) (node (lf 516153) (lf 141297579147284) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 747675606019375118) (lf 2105561) (lf 2105561)) (node (lf 3228003) (lf 108859436662854) (lf 3228003) (lf 3228003))) (node (node (lf 29140078370853) (lf 8043564129339985739806) (lf 29140078370853) (lf 29140078370853)) (node (lf 14631420107) (lf 10805477412) (lf 14631420107) (lf 14631420107)) (node (lf 136356019486902) (lf 82470620020756) (lf 136356019486902) (lf 136356019486902)) (lf 927820693310300176))) (node (node (node (lf 24740957921293) (lf 927837185984806947) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 8855337977568157040698) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 111059801374728) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 82471157563414) (lf 3326217) (lf 3326217))) (node (node (lf 1237139) (lf 6198817656675055681552) (lf 1237139) (lf 1237139)) (node (lf 1548475) (lf 1157560353292206088) (lf 1548475) (lf 1548475)) (node (lf 6241869901) (lf 7748308127873434304524) (lf 6241869901) (lf 6241869901)) (node (lf 3473719) (lf 135253487173668) (lf 3473719) (lf 3473719))) (node (node (lf 120409073901723) (lf 9150296715071022415900) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 141303753916436) (lf 1450145) (lf 1450145)) (node (lf 68727060930667) (lf 693632410356760590) (lf 68727060930667) (lf 68727060930667)) (node (lf 3482023) (lf 115455969525842) (lf 3482023) (lf 3482023))) (node (node (lf 100067236438150) (lf 9371864810638310735902) (lf 100067236438150) (lf 100067236438150)) (node (lf 12322848423588720590862) (lf 141298385190950) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727731871803) (lf 7248052244) (lf 68727731871803) (lf 68727731871803)) (lf 954846689523949592)))) (node (node (node (node (lf 11208302727) (lf 1080949679992627228) (lf 11208302727) (lf 11208302727)) (node (lf 12483674284) (lf 7896107275837910876200) (lf 12483674284) (lf 12483674284)) (node (lf 5436465169) (lf 115462277578785) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672658288700) (lf 137452510461972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17043571204107) (lf 981896874993221667) (lf 17043571204107) (lf 17043571204107)) (node (lf 12617973941) (lf 9372081006510169096264) (lf 12617973941) (lf 12617973941)) (node (lf 9076798001593970114710) (lf 7748380183268449107976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 9224119719063502241818) (lf 3277079) (lf 3277079))) (node (node (lf 118207768879251) (lf 9372080975723843518480) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091067) (lf 141296640294924) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 909818393589497868) (lf 6376054863) (lf 6376054863)) (node (lf 3457353) (lf 1107996570148585510) (lf 3457353) (lf 3457353))) (node (node (lf 17044242358287) (lf 8043618171436002656284) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468216364308684866) (lf 88521021095962) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 62129722695761) (lf 747675611254013966) (lf 62129722695761) (lf 62129722695761)) (lf 3219847))) (node (node (node (lf 1188989886728896521) (lf 1116979577060089886) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1360113478899384334) (lf 9372026947921477763116) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1728595) (lf 17247862888) (lf 1728595) (lf 1728595)) (node (lf 9445881521099733975230) (lf 891795194289356822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 113811198713999) (lf 1117012562409111587) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076653869361651826838) (lf 9372081016405773746266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 945830696323792904) (lf 16711885001) (lf 16711885001)) (node (lf 3359007) (lf 9076743924857162055706) (lf 3359007) (lf 3359007))) (node (node (lf 31337759285257) (lf 6715371531134182948888) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 1157533965415399438) (lf 8523341855) (lf 8523341855)) (node (lf 1056857) (lf 1126010966913269772) (lf 1056857) (lf 1056857)) (node (lf 3424599) (lf 111063962845254) (lf 3424599) (lf 3424599))) (node (node (lf 8191210140627843072142) (lf 9298140883638609985564) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 91262015537185) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69827109511223) (lf 945833994858676238) (lf 69827109511223) (lf 69827109511223)) (lf 702640711203520528))) (node (node (node (lf 110512261243017) (lf 918828887084204067) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 8855337975369133785142) (lf 3288719401) (lf 3288719401)) (node (lf 12544200349672429731860) (lf 630578721870413832) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3318163) (lf 891795196839772182) (lf 3318163) (lf 3318163))) (node (node (lf 82209907429036952849072140) (lf 7895891089861657165840) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 141296371269640) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 693631310173995020) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506473) (lf 1125991174495322148) (lf 3506473) (lf 3506473))) (node (node (lf 50031738724379) (lf 8043744270026546003992) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 141298384551956) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 78072305057806) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178857) (lf 115462277791826) (lf 3178857) (lf 3178857))) (node (node (lf 1315079681447600162) (lf 8043600158137004769310) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 114912724082829) (lf 141304022384676) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528306077785) (lf 747682203089190932) (lf 66528306077785) (lf 66528306077785)) (lf 1080943082922860560))) (node (node (node (lf 9887652997286160605194) (lf 1116988373153112110) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879653521) (lf 9298122885732774887482) (lf 11879653521) (lf 11879653521)) (node (lf 135804250415315) (lf 7305586267904576503816) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293453) (lf 1107967979625021462) (lf 3293453) (lf 3293453))) (node (node (lf 1728659) (lf 9371657637358869921808) (lf 1728659) (lf 1728659)) (node (lf 16845889723) (lf 88520081440780) (lf 16845889723) (lf 16845889723)) (node (lf 8389369885) (lf 6125012663782550487052) (lf 8389369885) (lf 8389369885)) (node (lf 3506491) (lf 115456506216484) (lf 3506491) (lf 3506491))) (node (node (lf 981886983818403986) (lf 6862945485923151052828) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 581699) (lf 1157509776696098838) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 7748326143371455447054) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277173) (lf 1108000964973789266) (lf 3277173) (lf 3277173))) (node (node (lf 31338833174537) (lf 9150566932148176764958) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448519) (lf 1157562554328760358) (lf 14027448519) (lf 14027448519)) (node (lf 13946306041455445885018) (lf 111061814788116) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 1116976278525206552))))) (node (node (node (node (node (lf 548875) (lf 774704902311346204) (lf 548875) (lf 548875)) (node (lf 89464347826477860678565896) (lf 7379508369780556333096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972619) (lf 1157540566243360838) (lf 14966972619) (lf 14966972619)) (node (lf 140204578660539) (lf 1125991174495322132) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 95118293082253) (lf 1135006070465912884) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550840467) (lf 9371927876426256826426) (lf 12550840467) (lf 12550840467)) (node (lf 122609976631447) (lf 693629116385280008) (lf 122609976631447) (lf 122609976631447)) (node (lf 3408145) (lf 111061009465370) (lf 3408145) (lf 3408145))) (node (node (lf 1243039678521868309) (lf 7822230214356251344912) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124085) (lf 1157509776025010188) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 693631316213841932) (lf 14832804045) (lf 14832804045)) (node (lf 3473729) (lf 909835987520634918) (lf 3473729) (lf 3473729))) (node (node (lf 51129237069845) (lf 6862972507520915324956) (lf 51129237069845) (lf 51129237069845)) (node (lf 1745097) (lf 1157533965952270358) (lf 1745097) (lf 1745097)) (node (lf 13429788191944845393964) (lf 891790796242845710) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3252619) (lf 1126035154961088616) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 783713199668355102) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 9150548923247225389096) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 17248632948) (lf 7583965201) (lf 7583965201)) (node (lf 1153060609606779068) (lf 7248609300) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 25840603750411) (lf 1135019264605519939) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437512784544570728486) (lf 9372081009808703979598) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973385241) (lf 7748524298456525225992) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 891797396399898650) (lf 3424537) (lf 3424537))) (node (node (lf 118209782145159) (lf 6862891440528599253016) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 1157562552583929868) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 909835985775804428) (lf 14967070935) (lf 14967070935)) (node (lf 3457359) (lf 9076743931454231822374) (lf 3457359) (lf 3457359))) (node (node (lf 52231030431771) (lf 7527172387765978988572) (lf 52231030431771) (lf 52231030431771)) (node (lf 118210990497927) (lf 111061480194074) (lf 118210990497927) (lf 118210990497927)) (node (lf 140753663295664) (lf 891790798793261070) (lf 140753663295664) (lf 140753663295664)) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 900812289283219496) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450159) (lf 9371864822732938641460) (lf 1450159) (lf 1450159)) (node (lf 120410953392339) (lf 137449758998632) (lf 120410953392339) (lf 120410953392339)) (node (lf 1056881) (lf 82471157006358) (lf 1056881) (lf 1056881))) (node (node (lf 927837190414786694) (lf 1135039055815114787) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8120639543) (lf 88520753422358) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195803) (lf 1107960283043627016) (lf 67626341195803) (lf 67626341195803)) (node (lf 3227941) (lf 84670180851738) (lf 3227941) (lf 3227941))) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 141296774479886) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 76973062553612) (lf 2105567) (lf 2105567)) (node (lf 3440993) (lf 945864780647383110) (lf 3440993) (lf 3440993))) (node (node (lf 270353) (lf 6715371534432717832222) (lf 270353) (lf 270353)) (node (lf 14027399305) (lf 141300532297764) (lf 14027399305) (lf 14027399305)) (node (lf 1684415537855774774) (lf 1125977980356427790) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 774698305241579536))) (node (node (node (lf 7379454317793767399558) (lf 1080958476085461027) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703085) (lf 8043744286519220420662) (lf 7583703085) (lf 7583703085)) (node (lf 120960776315090) (lf 639585920856735752) (lf 120960776315090) (lf 120960776315090)) (node (lf 3482023) (lf 1107996569074843670) (lf 3482023) (lf 3482023))) (node (node (lf 114908697043081) (lf 6641530507245635469328) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 945844441561317384) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 945832893064839180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440943) (lf 108859436351524) (lf 3440943) (lf 3440943))) (node (node (lf 10404368998033204142090) (lf 6862900449926877265948) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548473) (lf 115459526115348) (lf 1548473) (lf 1548473)) (node (lf 66528037642281) (lf 675618011847245838) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178861) (lf 13556940904) (lf 3178861) (lf 3178861))) (node (node (lf 1324087980348203042) (lf 8043618172535514284062) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14832738445) (lf 945847192018108454) (lf 14832738445) (lf 14832738445)) (node (lf 1153058410315055288) (lf 84669643309076) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 711652308504789016)))) (node (node (node (node (lf 1204359) (lf 900805692213452828) (lf 1204359) (lf 1204359)) (node (lf 101166882300070) (lf 8855256902879259574312) (lf 101166882300070) (lf 101166882300070)) (node (lf 13893165199) (lf 108862456561734) (lf 13893165199) (lf 13893165199)) (node (lf 138555311210682) (lf 108858899480596) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 112711552966797) (lf 954865381221548067) (lf 112711552966797) (lf 112711552966797)) (node (lf 12215287954) (lf 9371864833728054919240) (lf 12215287954) (lf 12215287954)) (node (lf 135804653068487) (lf 747672307484622856) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522833) (lf 84670180261914) (lf 3522833) (lf 3522833))) (node (node (lf 30238650343447) (lf 7527172381168909221904) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 891801246301208588) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 111060069941260) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 891803993469665318) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230797) (lf 6863008536317934354460) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867525) (lf 88520753217558) (lf 14295867525) (lf 14295867525)) (node (lf 17114456239) (lf 78072573624334) (lf 17114456239) (lf 17114456239)) (lf 3424633))) (node (node (node (lf 1122313) (lf 918821190502735902) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 9372026945722454507560) (lf 12684992653) (lf 12684992653)) (node (lf 14027448465) (lf 115459526295634) (lf 14027448465) (lf 14027448465)) (node (lf 14093889002893577470046) (lf 7305604289999667413014) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 9961448981879765196810) (lf 1080980466318344259) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101717107859607) (lf 9371927891819419615318) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 945866981549686792) (lf 14564384981) (lf 14564384981)) (node (lf 3162395) (lf 111061010055194) (lf 3162395) (lf 3162395))) (node (node (lf 7896026202252887867526) (lf 8043483061248158040088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341791) (lf 1157507577135939598) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 891789699818504204) (lf 14967038159) (lf 14967038159)) (node (lf 3227987) (lf 1125991174495862822) (lf 3227987) (lf 3227987))) (node (node (lf 86441664369572614550765582) (lf 9371864809538799108124) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263121064070) (lf 141297579786266) (lf 113263121064070) (lf 113263121064070)) (node (lf 68727329169461) (lf 111060204716046) (lf 68727329169461) (lf 68727329169461)) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 963862685005930536) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433767) (lf 9298113875234985246772) (lf 1433767) (lf 1433767)) (node (lf 981902380739747986) (lf 141303753916524) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2105585) (lf 7748380190965030502422) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 1135043453861691459) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 725157614459142152) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439131) (lf 7305550241306580729868) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162407) (lf 891803990382395428) (lf 3162407) (lf 3162407))) (node (node (lf 7969822190145161576584) (lf 9297969744653746339864) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325167) (lf 1157562552718147598) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 1107962482066817036) (lf 2105565) (lf 2105565)) (node (lf 3539297) (lf 108858899759174) (lf 3539297) (lf 3539297))) (node (node (lf 1319057) (lf 8043537107742221467678) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 17247830052) (lf 119860593524939) (lf 119860593524939)) (node (lf 140204310192311) (lf 111060740915220) (lf 140204310192311) (lf 140204310192311)) (lf 900799095143424016))) (node (node (node (lf 1812062219) (lf 1135001672419401772) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 9372026953419035902006) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 693629111150739464) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 945838392905187350) (lf 3178761) (lf 3178761))) (node (node (lf 7674638256168252850312) (lf 7822122127965194256400) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624193450011) (lf 88519813726216) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224362949183415074970) (lf 5682272791614206427148) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424565) (lf 13556842532) (lf 3424565) (lf 3424565))) (node (node (lf 120407060603027) (lf 7895918118056491204636) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 17247862804) (lf 1515697) (lf 1515697)) (node (lf 1621357445551554600) (lf 675618017215954958) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3285391) (lf 135253487173740) (lf 3285391) (lf 3285391))) (node (node (lf 100067236446375) (lf 9371783745845017919518) (lf 100067236446375) (lf 100067236446375)) (node (lf 52232104501263) (lf 91270270517286) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827377979483) (lf 13556285460) (lf 69827377979483) (lf 69827377979483)) (lf 900803493190197272)))) (node (node (node (node (lf 1155205) (lf 963856087935901724) (lf 1155205) (lf 1155205)) (node (lf 101166882300040) (lf 8855274917277769089064) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465229) (lf 1157560357452955718) (lf 5436465229) (lf 5436465229)) (node (lf 68727732084797) (lf 13556875284) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 918828892453707908) (lf 1080973869248479299) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 9298239987019668127816) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 74774575611912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293461) (lf 7748380193164053757978) (lf 3293461) (lf 3293461))) (node (node (lf 1252047977422454807) (lf 9371864802941729341456) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107381) (lf 1157540562351046668) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 76973598867468) (lf 6376087631) (lf 6376087631)) (node (lf 3293511) (lf 111061815328806) (lf 3293511) (lf 3293511))) (node (node (lf 8117414157133615939724) (lf 7379535384781250838556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1157560354231730198) (lf 1630279) (lf 1630279)) (node (lf 139654084542638) (lf 909818393723715598) (lf 139654084542638) (lf 139654084542638)) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 963857187447529502) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 9371765739143089799212) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 1157560358258262098) (lf 16174948553) (lf 16174948553)) (node (lf 17114816759) (lf 693636813771980822) (lf 17114816759) (lf 17114816759))) (node (node (lf 96216999387271) (lf 1117010363385823299) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577388711) (lf 9150666044325327929434) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 1107996568135319560) (lf 14564368585) (lf 14564368585)) (node (lf 3293467) (lf 945840591123136538) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 7895918115857467949080) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341879) (lf 747686058359308302) (lf 8523341879) (lf 8523341879)) (node (lf 14966972575) (lf 111060070531084) (lf 14966972575) (lf 14966972575)) (node (lf 3391829) (lf 9224480013630762303526) (lf 3391829) (lf 3391829))) (node (node (lf 8191075032088930599054) (lf 9371909845535072895004) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57730333745223) (lf 1157560354500165658) (lf 57730333745223) (lf 57730333745223)) (node (lf 1675407238955171892) (lf 1126010967047487502) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 1134999473396146216) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 9298276004821570879540) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 5682227753418909384712) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 909835986446893078) (lf 3227907) (lf 3227907))) (node (node (lf 44531361882121) (lf 7379382255796850196496) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 725162012505718792) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 639588120685297676) (lf 138003676356819) (lf 138003676356819)) (node (lf 3309863) (lf 91266713174052) (lf 3309863) (lf 3309863))) (node (node (lf 32437673631771) (lf 7822320290746845429784) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 10804822036) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 891790796242714638) (lf 1777825) (lf 1777825)) (node (lf 3260771) (lf 1107994367904022598) (lf 3260771) (lf 3260771))) (node (node (lf 10773132750418941878306) (lf 7822230222052832739358) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1679437) (lf 17247928356) (lf 1679437) (lf 1679437)) (node (lf 139654554370230) (lf 1107967979624251412) (lf 139654554370230) (lf 139654554370230)) (lf 954842291477438480))) (node (node (node (lf 42333143965709) (lf 954858784151855150) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 8043699252721969889338) (lf 11879686313) (lf 11879686313)) (node (lf 103366625961301253300994070) (lf 945830694041583624) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3178765) (lf 1125982378402840598) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 6862900443329807499280) (lf 14161207443) (lf 14161207443)) (node (lf 16845873339) (lf 1125988426656464904) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 675616917167456268) (lf 8389369947) (lf 8389369947)) (node (lf 3522871) (lf 137452510461988) (lf 3522871) (lf 3522871))) (node (node (lf 837756402579759250) (lf 9297870667660967264284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105521) (lf 137449758998548) (lf 2105521) (lf 2105521)) (node (lf 62129722712109) (lf 6125012664882062114830) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506545) (lf 115456506396754) (lf 3506545) (lf 3506545))) (node (node (lf 1384489) (lf 8043744273325080887326) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 1107976778603741222) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827243630683) (lf 7784923156) (lf 69827243630683) (lf 69827243630683)) (lf 963853888912646168)))) (node (node (node (node (lf 13355786375) (lf 1116978477548462108) (lf 13355786375) (lf 13355786375)) (node (lf 1425580) (lf 8043681228427855724584) (lf 1425580) (lf 1425580)) (node (lf 7583965261) (lf 115462278226002) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672121417788) (lf 115455700910100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 43431850270731) (lf 1080976068271767587) (lf 43431850270731) (lf 43431850270731)) (node (lf 1499191) (lf 9372026965513663807564) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 747672312182259720) (lf 5973401673) (lf 5973401673)) (node (lf 3293463) (lf 909835986715328538) (lf 3293463) (lf 3293463))) (node (node (lf 118208171548823) (lf 5829873772398985314328) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 88520082227212) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 7748380185467472363532) (lf 8523604055) (lf 8523604055)) (node (lf 3490121) (lf 1126010968658100262) (lf 3490121) (lf 3490121))) (node (node (lf 34636696870935) (lf 8855274910680699322396) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762355195970) (lf 747686059164614682) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13577380161132188794928) (lf 9224119712466432475150) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3244411))) (node (node (node (lf 1188989886728962057) (lf 1134993975838007326) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11142112670088899641358) (lf 9372080991117006307372) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12470404365078758056002) (lf 10805477480) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2105473) (lf 111060741029910) (lf 2105473) (lf 2105473))) (node (node (lf 113811198697607) (lf 1135026961187029027) (lf 113811198697607) (lf 113811198697607)) (node (lf 1515577) (lf 9298276037806919712880) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 9224317867551502254088) (lf 14564270233) (lf 14564270233)) (node (lf 3408159) (lf 9224317877447106904090) (lf 3408159) (lf 3408159))) (node (node (lf 48929945329673) (lf 6862945483724127797272) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325111) (lf 111061480095758) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 945832894541742092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539287) (lf 111063962910790) (lf 3539287) (lf 3539287))) (node (node (lf 1318945) (lf 9371927859933582409756) (lf 1318945) (lf 1318945)) (node (lf 12101532535098593320968) (lf 91270269943844) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528440148023) (lf 9224317870850037137422) (lf 66528440148023) (lf 66528440148023)) (lf 711647908310794256))) (node (node (node (lf 6198790635083801870468) (lf 918828887084392492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 9150485880549023481910) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 9224002615577585745928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326211) (lf 945866982489210902) (lf 3326211) (lf 3326211))) (node (node (lf 82209907429036952849072136) (lf 8043465042451602014224) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 747686057956655112) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 76968230027276) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522857) (lf 111063962533924) (lf 3522857) (lf 3522857))) (node (node (lf 50029859659787) (lf 9372026936926361485336) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564857) (lf 108862456250388) (lf 1564857) (lf 1564857)) (node (lf 876611) (lf 78072573493262) (lf 876611) (lf 876611)) (node (lf 3211625) (lf 115462277857362) (lf 3211625) (lf 3211625))) (node (node (lf 1368103) (lf 9371765731446508404766) (lf 1368103) (lf 1368103)) (node (lf 14832738507) (lf 891803996489564198) (lf 14832738507) (lf 14832738507)) (node (lf 113643749955258445950812216) (lf 891797393312530452) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116971880478695440))) (node (node (node (lf 9887797112474236461066) (lf 1135002771931029550) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686377) (lf 9371909862027747311674) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 909809597227909128) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 1125982378402938902) (lf 3162383) (lf 3162383))) (node (node (lf 29139004497941) (lf 7379454313390888255504) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532059) (lf 141296639574028) (lf 1532059) (lf 1532059)) (node (lf 14832853205) (lf 7305604284502109274124) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 1126015363751493668) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952621714) (lf 7379454319987958022172) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 680003) (lf 88520752660502) (lf 680003) (lf 680003)) (node (lf 62129722466349) (lf 693632414920163342) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309941) (lf 1108000964973854802) (lf 3309941) (lf 3309941))) (node (node (lf 57727112241161) (lf 9298140884738121613342) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 111063962533921) (lf 114912858267791) (lf 114912858267791)) (node (lf 13946306041455445884986) (lf 945847186716147732) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 1134990677302861848))))) (node (node (node (node (node (lf 141841429446666) (lf 783712101566103580) (lf 141841429446666) (lf 141841429446666)) (node (lf 97318121824393) (lf 7822230227550390878248) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893197967) (lf 108862456528966) (lf 13893197967) (lf 13893197967)) (node (lf 139654890217690) (lf 111063962533908) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 112710479126669) (lf 963870381587218467) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856851) (lf 9150666026733141884986) (lf 12550856851) (lf 12550856851)) (node (lf 135804116164807) (lf 693629116653715464) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440913) (lf 945840589646364698) (lf 3440913) (lf 3440913))) (node (node (lf 1243039680132481045) (lf 9297969740255699828752) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124061) (lf 88520081571852) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 9224065668171392303116) (lf 16980353237) (lf 16980353237)) (node (lf 3506497) (lf 7748524314949199642662) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663781805736280084) (lf 7822230220953321111580) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295834757) (lf 111061480161302) (lf 14295834757) (lf 14295834757)) (node (lf 17114734799) (lf 111060204158990) (lf 17114734799) (lf 17114734799)) (lf 3277175))) (node (node (node (lf 13355901063) (lf 783713201077731358) (lf 13355901063) (lf 13355901063)) (node (lf 11068316686594672459788) (lf 8855419032465845207080) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 135253487526006) (lf 14027448525) (lf 14027448525)) (node (lf 1153060609606779068) (lf 137447141605396) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 43432789794827) (lf 981897974504865827) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416639143) (lf 9372026969911710318676) (lf 12416639143) (lf 12416639143)) (node (lf 8120901705) (lf 891787499989942280) (lf 8120901705) (lf 8120901705)) (node (lf 3473689) (lf 9224263834251578359834) (lf 3473689) (lf 3473689))) (node (node (lf 6715326495144419672198) (lf 7379400274593406222360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091037) (lf 88520215658510) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 7748524300655548481548) (lf 14967070927) (lf 14967070927)) (node (lf 3490127) (lf 9224317884044176670758) (lf 3490127) (lf 3490127))) (node (node (lf 34636696838159) (lf 7822320292945868685340) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393151111) (lf 945844442769276954) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727597867093) (lf 891790799330131982) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 918826688061136936) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702695) (lf 7896161325630509187124) (lf 11879702695) (lf 11879702695)) (node (lf 118211795902611) (lf 141304022384744) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105599) (lf 1107967979624366102) (lf 2105599) (lf 2105599))) (node (node (lf 927837191354318991) (lf 1135039055815114819) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639465) (lf 17247830049) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694811) (lf 9224479997138087886856) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260709) (lf 1107970178648211482) (lf 3260709) (lf 3260709))) (node (node (lf 828750302635278472) (lf 7527046284777389129752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292319) (lf 1107974028549603342) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 76973599424524) (lf 1826977) (lf 1826977)) (node (lf 3473761) (lf 945864781184254022) (lf 3473761) (lf 3473761))) (node (node (lf 1319071) (lf 6862945487022662680606) (lf 1319071) (lf 1319071)) (node (lf 14564270217) (lf 13557309476) (lf 14564270217) (lf 14564270217)) (node (lf 140204444672215) (lf 693636807732150292) (lf 140204444672215) (lf 140204444672215)) (lf 783705503086960656))) (node (node (node (lf 7379454317793767399556) (lf 1080958476085649452) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288670225) (lf 8855401025763917086774) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 639585921125171208) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 1126010967584358422) (lf 3514795) (lf 3514795))) (node (node (lf 6493974569610265067656) (lf 6862891436130552741904) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9150418326558640242840) (lf 1157540562082611208) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8191345281055680184474) (lf 76972793430028) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457327) (lf 1107994367903711268) (lf 3457327) (lf 3457327))) (node (node (lf 10404369013426366930954) (lf 7379409283991684235292) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548465) (lf 10805379092) (lf 1548465) (lf 1548465)) (node (lf 62129453998121) (lf 909809597630562318) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244397) (lf 135253487173736) (lf 3244397) (lf 3244397))) (node (node (lf 100617059377319) (lf 8855274911780210950174) (lf 100617059377319) (lf 100617059377319)) (node (lf 990906280989769868) (lf 1157540564095877158) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200232120) (lf 1125984577425457172) (lf 140754200232120) (lf 140754200232120)) (lf 756688304778575896)))) (node (node (node (node (lf 9798992004) (lf 918820090991370268) (lf 9798992004) (lf 9798992004)) (node (lf 96768366002312) (lf 9150404808059149271080) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972559) (lf 141300532609094) (lf 14966972559) (lf 14966972559)) (node (lf 139654822838458) (lf 1126008766681628692) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 774704907479523460) (lf 981886979388424227) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12483723410) (lf 8855401035659521736776) (lf 12483723410) (lf 12483723410)) (node (lf 135804116066455) (lf 111059801505800) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178773) (lf 1125984577425539098) (lf 3178773) (lf 3178773))) (node (node (lf 47830836387863) (lf 7600959357463881646096) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 1157533965281181708) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 945832893064970252) (lf 16980353181) (lf 16980353181)) (node (lf 3211591) (lf 9076689888258703278118) (lf 3211591) (lf 3211591))) (node (node (lf 846764701413228684) (lf 7896026204447548293148) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679493) (lf 141297311350806) (lf 1679493) (lf 1679493)) (node (lf 17047617742) (lf 78073110495246) (lf 17047617742) (lf 17047617742)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 927828389891694622) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365905588364) (lf 9298275998224501112872) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432137) (lf 141301337882706) (lf 14027432137) (lf 14027432137)) (node (lf 115457138711704186634616894) (lf 909811797190721558) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 9961593097067841052682) (lf 1117009263874179139) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 135802102669479) (lf 9150666042126304673878) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 111059802062856) (lf 14564384969) (lf 14564384969)) (node (lf 3195163) (lf 111061010120730) (lf 3195163) (lf 3195163))) (node (node (lf 7896026205551489900678) (lf 6198817661073102192664) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341883) (lf 725164211931660302) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 9224263826554996965388) (lf 17114587351) (lf 17114587351)) (node (lf 3277139) (lf 91267250618406) (lf 3277139) (lf 3277139))) (node (node (lf 87421577519247) (lf 8043735265026314502172) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661167575174) (lf 88521021685786) (lf 117661167575174) (lf 117661167575174)) (node (lf 1675407239156768852) (lf 111060204748814) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 981877083783626787) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226767) (lf 9371900851529957670964) (lf 12819226767) (lf 12819226767)) (node (lf 117661972979858) (lf 137449758998636) (lf 117661972979858) (lf 117661972979858)) (node (lf 3162371) (lf 747680008763654166) (lf 3162371) (lf 3162371))) (node (node (lf 26939175854093) (lf 5756068777307456864272) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 1157503178686709768) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139083) (lf 7748272099076415275020) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211559) (lf 111061814788132) (lf 3211559) (lf 3211559))) (node (node (lf 972878685320454280) (lf 9371765728147973521432) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 88520752545812) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 1125976880844734476) (lf 1810593) (lf 1810593)) (node (lf 3162467) (lf 108859436630086) (lf 3162467) (lf 3162467))) (node (node (lf 303139) (lf 9297915704756752678942) (lf 303139) (lf 303139)) (node (lf 13826097355) (lf 10805411876) (lf 13826097355) (lf 13826097355)) (node (lf 139654621749462) (lf 945838390622994452) (lf 139654621749462) (lf 139654621749462)) (lf 900799095143686160))) (node (node (node (lf 1155085) (lf 810743594935025710) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 9372062982216054931510) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 74769206771720) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211529) (lf 9224317875248083648534) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252833928) (lf 8043483056850111528976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414164371881811994) (lf 141296371925000) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 9224371956382669815962) (lf 675616912335618060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359031) (lf 13556875300) (lf 3359031) (lf 3359031))) (node (node (lf 120409073885339) (lf 8043492070646436053020) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 17247928340) (lf 1515681) (lf 1515681)) (node (lf 1621361843598065704) (lf 9076473702282449567758) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375473) (lf 137452510462068) (lf 3375473) (lf 3375473))) (node (node (lf 95668787273862) (lf 9150485867354883948574) (lf 95668787273862) (lf 95668787273862)) (node (lf 1504253957957607494) (lf 141298385125414) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 69827377979451) (lf 115454224138260) (lf 69827377979451) (lf 69827377979451)) (lf 918817891968114712)))) (node (node (node (node (lf 9597689991) (lf 963856087936163868) (lf 9597689991) (lf 9597689991)) (node (lf 12550791341) (lf 9150422822457658785832) (lf 12550791341) (lf 12550791341)) (node (lf 5436465225) (lf 1126008769299300422) (lf 5436465225) (lf 5436465225)) (node (lf 68727732019261) (lf 13556940820) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7527046286980976582788) (lf 1117002666804314179) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11363464596172608667668) (lf 9372026963314640552008) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9076770979996205891734) (lf 1125974681820889096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326229) (lf 747682207786909722) (lf 3326229) (lf 3326229))) (node (node (lf 1252047979033116695) (lf 8043744265628499492880) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107373) (lf 88520082128908) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 1125976880844144652) (lf 8523604059) (lf 8523604059)) (node (lf 3342663) (lf 111061815361574) (lf 3342663) (lf 3342663))) (node (node (lf 990895282853224588) (lf 7600896313666168111132) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 47834058006599) (lf 1125988427595989014) (lf 47834058006599) (lf 47834058006599)) (node (lf 17047339182) (lf 7748380186566983991310) (lf 17047339182) (lf 17047339182)) (lf 3162491))) (node (node (node (lf 1188972293469110281) (lf 981871586225446942) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11142112670088899641358) (lf 7527172396562072010796) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027399313) (lf 1157562557281550418) (lf 14027399313) (lf 14027399313)) (node (lf 17114816735) (lf 9224065673668950442006) (lf 17114816735) (lf 17114816735))) (node (node (lf 113809185431687) (lf 1135024762163740739) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577388695) (lf 9372026973210245202010) (lf 16577388695) (lf 16577388695)) (node (lf 16711885013) (lf 1126010966644834312) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 945840591391571994) (lf 3391773) (lf 3391773))) (node (node (lf 31337759301653) (lf 8043492068447412797464) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 1157516373229092878) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 111060070596620) (lf 17114587295) (lf 17114587295)) (node (lf 3424597) (lf 945866985710436422) (lf 3424597) (lf 3424597))) (node (node (lf 8191210140627843104918) (lf 8855419025868775440412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1125988427864424474) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 945833994053369870) (lf 2023543) (lf 2023543)) (lf 684626310546522128))) (node (node (node (lf 110511187435657) (lf 783720897659125804) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745419407) (lf 9372080995515052818484) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045651) (lf 6124949611188743929864) (lf 64327672045651) (lf 64327672045651)) (node (lf 3260675) (lf 7748524306153106620438) (lf 3260675) (lf 3260675))) (node (node (lf 44533509398537) (lf 7526956208386795044880) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639129) (lf 725164211529007112) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 9224011624975863758860) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 91267250044964) (lf 3326247) (lf 3326247))) (node (node (lf 50029859676187) (lf 9371864807339775852568) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056831) (lf 17247272980) (lf 1056831) (lf 1056831)) (node (lf 2105553) (lf 111060204027918) (lf 2105553) (lf 2105553)) (node (lf 3309923) (lf 1126008766681940038) (lf 3309923) (lf 3309923))) (node (node (lf 1315075283132653602) (lf 6863008537417445982238) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1495245659191222284) (lf 141303753916452) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2039929) (lf 1125982378402168852) (lf 2039929) (lf 2039929)) (lf 981863889644052496))) (node (node (node (lf 42334217707533) (lf 981880382318559267) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 9371864826031473524794) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 74773770174472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 82471157596182) (lf 3244301) (lf 3244301))) (node (node (lf 1269907) (lf 7895918111459421437968) (lf 1269907) (lf 1269907)) (node (lf 12685107355) (lf 725157614727577612) (lf 12685107355) (lf 12685107355)) (node (lf 6241869853) (lf 675616917704327180) (lf 6241869853) (lf 6241869853)) (node (lf 3359035) (lf 115455700910116) (lf 3359035) (lf 3359035))) (node (node (lf 981871590655615122) (lf 9371657643955939688476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2105505) (lf 141304022384660) (lf 2105505) (lf 2105505)) (node (lf 68726792478765) (lf 7305604285601620901902) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539313) (lf 1126015363751673938) (lf 3539313) (lf 3539313))) (node (node (lf 22542605918217) (lf 9298122870339612098590) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 1157560355305472038) (lf 14027448523) (lf 14027448523)) (node (lf 69827243499579) (lf 137447141048340) (lf 69827243499579) (lf 69827243499579)) (lf 981868287690563608)))) (node (node (node (node (lf 10134610055) (lf 1134992876326379548) (lf 10134610055) (lf 10134610055)) (node (lf 1523884) (lf 9371846801737359360040) (lf 1523884) (lf 1523884)) (node (lf 5436448785) (lf 115462277963858) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792886373586534460) (lf 115455969345556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 25840603766799) (lf 1080976068271767619) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161687) (lf 9372062994310682837068) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901719) (lf 747672312719130632) (lf 8120901719) (lf 8120901719)) (node (lf 3326231) (lf 7748524308352129875994) (lf 3326231) (lf 3326231))) (node (node (lf 118209782161559) (lf 6198808653873847435288) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 141296640360460) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 747674511205515276) (lf 6376054815) (lf 6376054815)) (node (lf 3539273) (lf 945847188192903206) (lf 3539273) (lf 3539273))) (node (node (lf 52228882915351) (lf 9150422815860589019164) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468220762757849154) (lf 1157516374034399258) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13577380161131920359472) (lf 909835985910022158) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3277179))) (node (node (node (lf 84122371432583) (lf 1144001175226703902) (lf 84122371432583) (lf 84122371432583)) (node (lf 1360121175480778766) (lf 9371765743541136310324) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1522263958689046594) (lf 17247928424) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1056895) (lf 945838390623109142) (lf 1056895) (lf 1056895))) (node (node (lf 113811198828687) (lf 1135026961187029059) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 9372063014101892137072) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 74774039298056) (lf 16711884953) (lf 16711884953)) (node (lf 3440927) (lf 84669643948058) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107210772) (lf 7379454317788934766616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 945844441963970574) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 945832894810177548) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 1107996572296069190) (lf 3318163) (lf 3318163))) (node (node (lf 270367) (lf 9372026939125384740892) (lf 270367) (lf 270367)) (node (lf 14027399367) (lf 91268122460196) (lf 14027399367) (lf 14027399367)) (node (lf 69826975031351) (lf 78072574181390) (lf 69826975031351) (lf 69826975031351)) (lf 711647910458277904))) (node (node (node (lf 7379382255801213173892) (lf 927836086473351212) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703087) (lf 9371846809433940754486) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262711230484) (lf 639585916293333000) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3350935) (lf 111060741586966) (lf 3350935) (lf 3350935))) (node (node (lf 82209907429036952849055752) (lf 5829873768000938803216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 891801246032773128) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 747674506507747340) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 945864778902454308) (lf 3391789) (lf 3391789))) (node (node (lf 50031738740763) (lf 9372080980121890029592) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 141300532297748) (lf 1564849) (lf 1564849)) (node (lf 876579) (lf 1107963581577723918) (lf 876579) (lf 876579)) (node (lf 3260777) (lf 1108000970611015762) (lf 3260777) (lf 3260777))) (node (node (lf 10846928735012546469922) (lf 7379535385880762466334) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 13758980237) (lf 1157533967026012198) (lf 13758980237) (lf 13758980237)) (node (lf 113643749955258445145505848) (lf 111061009383444) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1134986279256612880))) (node (node (node (lf 9887797121270329483274) (lf 954862082686738484) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 8855419042361449857082) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 7748308125674411048968) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 9224480004834669281302) (lf 3211535) (lf 3211535))) (node (node (lf 46731190542357) (lf 8043537100045640073232) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056379) (lf 725162012774154252) (lf 2056379) (lf 2056379)) (node (lf 14832853197) (lf 7748326142271943819276) (lf 14832853197) (lf 14832853197)) (node (lf 3375425) (lf 137447141605412) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 9297915703657241051164) (lf 1286173) (lf 1286173)) (node (lf 14295867593) (lf 141297310793750) (lf 14295867593) (lf 14295867593)) (node (lf 68726792233005) (lf 693632415188598798) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342709) (lf 1126015363751772242) (lf 3342709) (lf 3342709))) (node (node (lf 57727112224777) (lf 9371927861033094037534) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609439695047) (lf 111063963279430) (lf 122609439695047) (lf 122609439695047)) (node (lf 13946297033705294348346) (lf 91266444738580) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1134990677303123992))))) (node (node (node (node (node (lf 1106053) (lf 810733699330375708) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 7379517376979811090472) (lf 101716168335497) (lf 101716168335497)) (node (lf 14966972615) (lf 141300532576326) (lf 14966972615) (lf 14966972615)) (node (lf 139654890217658) (lf 945864778902454292) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 112711552868493) (lf 981884780365135907) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266796671122) (lf 9372026955618059157562) (lf 102266796671122) (lf 102266796671122)) (node (lf 118211661586583) (lf 693629117190586376) (lf 118211661586583) (lf 118211661586583)) (node (lf 3457297) (lf 84669374955546) (lf 3457297) (lf 3457297))) (node (node (lf 1243039680132513813) (lf 9371765723749927010320) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107771) (lf 141296639705100) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 747674506507878412) (lf 14832803997) (lf 14832803997)) (node (lf 3522881) (lf 891803992664358950) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280076) (lf 9150395794262824747036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646725) (lf 945844442500841494) (lf 1646725) (lf 1646725)) (node (lf 17114734767) (lf 945833992576598030) (lf 17114734767) (lf 17114734767)) (lf 3375481))) (node (node (node (lf 13356032135) (lf 810734798842003486) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865974057410596) (lf 9150566937645734903848) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027448521) (lf 137452510781562) (lf 14027448521) (lf 14027448521)) (node (lf 140754468700348) (lf 693636808403271702) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 43433863536651) (lf 1135020364117164099) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639127) (lf 9372081013107238862932) (lf 12416639127) (lf 12416639127)) (node (lf 5973286937) (lf 891787500258377736) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 945866982757646362) (lf 3490073) (lf 3490073))) (node (node (lf 7895918115861830975622) (lf 7526974227183351070744) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341815) (lf 141296773791758) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 891789699013197836) (lf 17114587355) (lf 17114587355)) (node (lf 3162451) (lf 91266713714726) (lf 3162451) (lf 3162451))) (node (node (lf 52231030431767) (lf 8043681221830785957916) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661570236615) (lf 1157540563290570778) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727597867061) (lf 9224263827654508593166) (lf 68727597867061) (lf 68727597867061)) (lf 3441021))) (node (node (node (lf 110512261111943) (lf 927833887450095656) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 8855392017465150701620) (lf 12819226791) (lf 12819226791)) (node (lf 120410819158163) (lf 10805477484) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105597) (lf 1125982378402283542) (lf 2105597) (lf 2105597))) (node (node (lf 927837191354310790) (lf 1144046255204073507) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825639449) (lf 725156514947497992) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439179) (lf 639588115316588556) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309861) (lf 1125984577426194458) (lf 3309861) (lf 3309861))) (node (node (lf 972865490711134344) (lf 7822230218754297856024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325175) (lf 1157560353694859278) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 1125976880844701708) (lf 1810649) (lf 1810649)) (node (lf 3490145) (lf 9076743949046417866822) (lf 3490145) (lf 3490145))) (node (node (lf 1319069) (lf 7379454321087469649950) (lf 1319069) (lf 1319069)) (node (lf 972891882211819656) (lf 17248632868) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140204444672183) (lf 82465788182548) (lf 140204444672183) (lf 140204444672183)) (lf 810727102260609040))) (node (node (node (lf 1006739467) (lf 1116987273641484332) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 9150548930943806783542) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 639585921662042120) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 945838392099880982) (lf 3547567) (lf 3547567))) (node (node (lf 7674566190327676371080) (lf 7379400270195359711248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1531963) (lf 88519813693448) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 76973061865484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506479) (lf 1126008766681628708) (lf 3506479) (lf 3506479))) (node (node (lf 10404369013426501148682) (lf 7600770212876601507868) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548449) (lf 17247830036) (lf 1548449) (lf 1548449)) (node (lf 66527500509225) (lf 7748308128972945932302) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260781) (lf 137452510462056) (lf 3260781) (lf 3260781))) (node (node (lf 96218610196615) (lf 9150422816960100646942) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 91270270484518) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 91262015537172) (lf 2056315) (lf 2056315)) (lf 774702703288090648)))) (node (node (node (node (lf 9463472261) (lf 927827290380328988) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 9371765736944066543656) (lf 101166412513416) (lf 101166412513416)) (node (lf 8191291231262545068174) (lf 141300532674630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072701) (lf 115462277578772) (lf 2072701) (lf 2072701))) (node (node (lf 918820095555379332) (lf 954873077803057219) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12483739794) (lf 9150548940839411433544) (lf 12483739794) (lf 12483739794)) (node (lf 9076798002144061571270) (lf 945830694041714696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195157) (lf 7305658335394219212826) (lf 3195157) (lf 3195157))) (node (node (lf 47832447000599) (lf 9150485859658302554128) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 111061480079372) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 76972793561100) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 9224263840848648126502) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084556) (lf 8043600157037493141532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1745029) (lf 88520753250326) (lf 1745029) (lf 1745029)) (node (lf 17047617710) (lf 1107963581577854990) (lf 17047617710) (lf 17047617710)) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 954849988058570782) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9372062974519473537064) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 115459526393938) (lf 16174948557) (lf 16174948557)) (node (lf 14093889002893577273406) (lf 7748326147769501958166) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 9961593105863934074890) (lf 1135023662652096579) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819292327) (lf 9372026971011221946454) (lf 12819292327) (lf 12819292327)) (node (lf 16711885015) (lf 111059802095624) (lf 16711885015) (lf 16711885015)) (node (lf 3244315) (lf 1107996569343279130) (lf 3244315) (lf 3244315))) (node (node (lf 7896026205551422750854) (lf 6862900447727854010392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 1157509776159227918) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 945866981818122252) (lf 14967038111) (lf 14967038111)) (node (lf 3293523) (lf 1107976775717978150) (lf 3293523) (lf 3293523))) (node (node (lf 122606218043535) (lf 8043744272225569259548) (lf 122606218043535) (lf 122606218043535)) (node (lf 117661570228358) (lf 88521021751322) (lf 117661570228358) (lf 117661570228358)) (node (lf 1675407239156768820) (lf 111060204814350) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3473791))) (node (node (node (lf 110511187370117) (lf 1080956277062393896) (lf 110511187370117) (lf 110511187370117)) (node (lf 1564847) (lf 8043744285419708792884) (lf 1564847) (lf 1564847)) (node (lf 119860996235410) (lf 1126035157578367094) (lf 119860996235410) (lf 119860996235410)) (node (lf 3195139) (lf 747680009300525078) (lf 3195139) (lf 3195139))) (node (node (lf 26939175854089) (lf 5829855753602429288464) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 88519813005320) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 639588119879991308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 945847186716147748) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 8043618169236979400728) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 88521021014036) (lf 516157) (lf 516157)) (node (lf 1777873) (lf 78067741655054) (lf 1777873) (lf 1777873)) (node (lf 3195235) (lf 1126008766681907270) (lf 3195235) (lf 3195235))) (node (node (lf 319523) (lf 7895990176750040891422) (lf 319523) (lf 319523)) (node (lf 14631403723) (lf 17247862820) (lf 14631403723) (lf 14631403723)) (node (lf 139654621749430) (lf 82470351585300) (lf 139654621749430) (lf 139654621749430)) (lf 918813493921603600))) (node (node (node (lf 15944059559947) (lf 918829986596020270) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702673) (lf 9372080996614564446262) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 747672307484491784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 82470620692502) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 9371648630159615164432) (lf 10403111059) (lf 10403111059)) (node (lf 1414197357364871227) (lf 1107974028146950152) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1810525) (lf 909809597496344588) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 13556940836) (lf 3424567) (lf 3424567))) (node (node (lf 102815008776339) (lf 8855148809891132719132) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105529) (lf 135250735710228) (lf 2105529) (lf 2105529)) (node (lf 8255283307) (lf 9224047654872394416142) (lf 8255283307) (lf 8255283307)) (node (lf 3457393) (lf 1126035160329830518) (lf 3457393) (lf 3457393))) (node (node (lf 100066833784966) (lf 8043699237328807100446) (lf 100066833784966) (lf 100066833784966)) (node (lf 12322848423588720590862) (lf 91270270582822) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727732002907) (lf 6979616788) (lf 68727732002907) (lf 68727732002907)) (lf 927825091357073432)))) (node (node (node (node (lf 10134560903) (lf 981870486713819164) (lf 10134560903) (lf 10134560903)) (node (lf 12483674284) (lf 7600959370658021179432) (lf 12483674284) (lf 12483674284)) (node (lf 7583965263) (lf 1157562556476244038) (lf 7583965263) (lf 7583965263)) (node (lf 68727329366109) (lf 135253487173652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171471) (lf 1135017065582231619) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741415444) (lf 9372062992111659581512) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9076798002144061472918) (lf 909818393321062408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211543) (lf 747682208323780634) (lf 3211543) (lf 3211543))) (node (node (lf 100615582834835) (lf 9372026932528314974224) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107357) (lf 88520082161676) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 7305658327697637818380) (lf 6376087583) (lf 6376087583)) (node (lf 3424585) (lf 111061815427110) (lf 3424585) (lf 3424585))) (node (node (lf 1302559) (lf 7896044218846057807900) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419458) (lf 1157562553255018518) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1974385) (lf 747675610717143054) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 1188989885655154697) (lf 1116979577059827742) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1360121175547961382) (lf 9371864818334892130348) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 16174948497) (lf 10805411944) (lf 16174948497) (lf 16174948497)) (node (lf 17114783967) (lf 747680004066017302) (lf 17114783967) (lf 17114783967))) (node (node (lf 96217938927759) (lf 1080983764853276707) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968320663) (lf 9298276025712291807322) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 945830695518486536) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 945840591928442906) (lf 3440925) (lf 3440925))) (node (node (lf 48929945346069) (lf 6641584554839210524696) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341871) (lf 891801246435426318) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 1107996568403755020) (lf 778329) (lf 778329)) (node (lf 3359063) (lf 111063962812486) (lf 3359063) (lf 3359063))) (node (node (lf 8191210140627843104910) (lf 9150566931048665137180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12101460473106039095304) (lf 1157562553523453978) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69827109511255) (lf 945833994321805326) (lf 69827109511255) (lf 69827109511255)) (lf 684626312694005776))) (node (node (node (lf 110512261177481) (lf 900814488306475052) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 8043618185729653817398) (lf 1450033) (lf 1450033)) (node (lf 64327135158293) (lf 630578721601978376) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293443) (lf 891795196571336726) (lf 3293443) (lf 3293443))) (node (node (lf 82208726765350394861289480) (lf 7822104113566684741648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 88519813136392) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 675616911396077580) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424553) (lf 1107976775717404708) (lf 3424553) (lf 3424553))) (node (node (lf 50029725442059) (lf 7896134288639582126104) (lf 50029725442059) (lf 50029725442059)) (node (lf 96718788214909369626001440) (lf 91270269943828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 945833992576466958) (lf 1712289) (lf 1712289)) (node (lf 3342691) (lf 115462277759058) (lf 3342691) (lf 3342691))) (node (node (lf 1315079681179164706) (lf 7896026205547059920926) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14027432139) (lf 137449758998564) (lf 14027432139) (lf 14027432139)) (node (lf 66528440393833) (lf 84664811470868) (lf 66528440393833) (lf 66528440393833)) (lf 981863889644314640))) (node (node (node (lf 42334217805837) (lf 1080959575597277230) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 8043744288718243676218) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 1125974681820758024) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 1107967979624955926) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 8043492064049366286352) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 1157503178955145228) (lf 1564859) (lf 1564859)) (node (lf 8389369933) (lf 693631310845132812) (lf 8389369933) (lf 8389369933)) (node (lf 3391803) (lf 115455969345572) (lf 3391803) (lf 3391803))) (node (node (lf 981886983952629915) (lf 6641584557038233780252) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9445588753034933305504) (lf 725164212468531222) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930637) (lf 909811796653850638) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178869) (lf 115456506429522) (lf 3178869) (lf 3178869))) (node (node (lf 57727112241189) (lf 8855419026968287068190) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 1125991177113255974) (lf 114912858300559) (lf 114912858300559)) (node (lf 67627146502203) (lf 891803990382395412) (lf 67627146502203) (lf 67627146502203)) (lf 1080947480969371672)))) (node (node (node (node (lf 11208351879) (lf 1144000075715338268) (lf 11208351879) (lf 11208351879)) (node (lf 1523886) (lf 9371864816135868874792) (lf 1523886) (lf 1523886)) (node (lf 7583965257) (lf 17248632936) (lf 7583965257) (lf 7583965257)) (node (lf 140754468946140) (lf 115456506216468) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 43432789811215) (lf 1117004865827602499) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 9372081008709192351820) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 9224119709167897591816) (lf 5973401625) (lf 5973401625)) (node (lf 3375385) (lf 891797395594592282) (lf 3375385) (lf 3375385))) (node (node (lf 118208171532435) (lf 6346382606463792283672) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 1107974028415385612) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 747674511742386188) (lf 8523604047) (lf 8523604047)) (node (lf 3440973) (lf 945847188461338662) (lf 3440973) (lf 3440973))) (node (node (lf 34636696870927) (lf 9297996768450533867548) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 891801247240732698) (lf 118211393167559) (lf 118211393167559)) (node (lf 111225898279994892218925104) (lf 7748524301755060109326) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309947))) (node (node (node (lf 92918464454791) (lf 774711499381112872) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702695) (lf 8043618184630142189620) (lf 11879702695) (lf 11879702695)) (node (lf 1522266157712302146) (lf 135250735710312) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1056893) (lf 82470351699990) (lf 1056893) (lf 1056893))) (node (node (lf 783713206245908614) (lf 1144034160575987747) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655849) (lf 9372081028500401651824) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1125974681821446152) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 84670180818970) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107210760) (lf 7895963151853741735960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 1157540562485264398) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 945832895347048460) (lf 1827033) (lf 1827033)) (node (lf 3375457) (lf 1126010970805583942) (lf 3375457) (lf 3375457))) (node (node (lf 270365) (lf 9298275991627431346204) (lf 270365) (lf 270365)) (node (lf 14564270279) (lf 141298384551972) (lf 14564270279) (lf 14564270279)) (node (lf 1684415537923154006) (lf 78073111052302) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 756683904920084496))) (node (node (node (lf 7379454313395251101828) (lf 954857684640227372) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703017) (lf 9371864823832450269238) (lf 3288703017) (lf 3288703017)) (node (lf 14564368595) (lf 909805199181332488) (lf 14564368595) (lf 14564368595)) (node (lf 3416479) (lf 111060741619734) (lf 3416479) (lf 3416479))) (node (node (lf 79724190736521) (lf 6198808649475800924176) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 1157533965012746248) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855771) (lf 891789696731086860) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359023) (lf 108858631045156) (lf 3359023) (lf 3359023))) (node (node (lf 50031738707979) (lf 6198817663272125448220) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564833) (lf 13556260884) (lf 1564833) (lf 1564833)) (node (lf 194620672196642) (lf 1125977980355641358) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309929) (lf 1126015369120530514) (lf 3309929) (lf 3309929))) (node (node (lf 1324083581899038754) (lf 7600896314765679738910) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 121509793849485) (lf 111061815795750) (lf 121509793849485) (lf 121509793849485)) (node (lf 113643749955257345633878072) (lf 945840589646282772) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 702645109250031640))) (node (node (node (lf 9887797121271134789642) (lf 981883680853491747) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12550856885) (lf 9150566947541339553850) (lf 12550856885) (lf 12550856885)) (node (lf 122609976631495) (lf 6125012661583527231496) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244303) (lf 747682203089272858) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 9297915697060171284496) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856923) (lf 1157507577001721868) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 693631315408535564) (lf 16980353243) (lf 16980353243)) (node (lf 3408193) (lf 7785512996) (lf 3408193) (lf 3408193))) (node (node (lf 15944730714125) (lf 6641602571436743295004) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679561) (lf 1157516373765963798) (lf 1679561) (lf 1679561)) (node (lf 13429788193594314407980) (lf 9224065669270903930894) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162487) (lf 7785513064) (lf 3162487) (lf 3162487))) (node (node (lf 89462576903014139050622984) (lf 9372026940224896368670) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13893198023) (lf 111063963017286) (lf 13893198023) (lf 13893198023)) (node (lf 13946306040904549089338) (lf 91266713174036) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 711654505380560924))))))
set_option maxRecDepth 524288 in
private def p27446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26ac5d580f120822e340da805d13e2283e06f8199168526ae04a837306de084c105801906d208b4007899181ea00324a6c36906e608b4007800d0a960dd402b808f122703d40c840958c8a192454e8647153e192c54d837306de28dc2bc8c390ac2158c5458a1f0426015c0288913012a26ac0489036920f15542a8837306de011c5ec474d8e9a157a38cc6490c8a2a743238a9f06de0da42d3829914851c0e35a87a50d4102560be82210af201c404a8b188d070eec331c78f0ee21c620c3c6450c9629ac3248a6d0c8e29bc0c38a330af231242d38a3d034f0dbc1b48298830f19143258a6b0c9229b40d38a5d0ac2191c537904b0c8a19245368a0f129a0b3c0e081a714ba12943258a6b083e3f2c81f806d0116021c4c8890704d2412434186850d0e197c33086630d6a1a8c3818745030e04fa81fc37306d208b27e5c645141e25340d38a5d005600bc81f8906941f410c50785510a960dd41b78463029240e45098fcaa08719143258a6b0c9229b40d38a5d0ac2191c5378a330af230e2820c55106ea0dbc0a4903914c303c40064a5f81e23f22507c6450c9629ac3248a6d034e29742b0864714de29842d28c3c834f19143258a6b0c8e29bc8208a5f0aee069c015864914da0dcc1b78c390ac6084c50750418c8a192c5359041141e069c015864714de15441ba836f209e15e48218a32a0a30094006504f8c8a1924536864b14d64104507856318714136077800ca083069c01585550aa20dcc1b783c70422276e0138665849607c20d3c6450c9229b43258a6b06e60dbc8208563141e084c322864b14d6192453690410ac6283c3238a6f0c76413c02c8057129a241c0e0842306fe297c2bb81a700da037434486650ee6166a0d3c6450c9629ac3238a6f0aee2c6403990371321061e08486470c8a29bc31d854306ea0d8427c83110a76061c1ab81a7029e06d44ed5041a082413482950418c8a1924536855106ea0dbc16790512081414e57486450c9229b453084a10c8e29bc2d2863b0bbe1e2c33086850c9629ac61c857714be15e4519837306d2413c116904980da021c48381c32091414616682cf141e01644a6504f84ce09a45078057120d4136322864b14d6191c537837d2097297c2bb8c38a093108c06e461d86161872823c789208b1e943d15043a07e241c0169041829a253281fc55506ea0dcc04380eca07b199c3544b7196e2175c5b3503b8f2e1d3281cc55106ea0dbc0a48017029940de2a5837506d2065281ac1f7145540ce0d681748cd71e5c33550318daa3f5e7eb839aa05f121c1d7502d81ee0032815c29303b140a61398208a04f190424e85110a754096322858ea0470d842a181b682d305a40065021838e064280fc53b1fe61eac39f501b838e140480d501d889a139280dc5250ab1168e32584330b4540662a1854506ed405e32585a296ab2d545a98376a02b0f242075013884e404c2ac5009a0120d5a809c3bf081d40461d0800ca01f199c3a546dd8f4a1b7214ac327052940360e3850b0116064a805c7a50e651d1e33287470a75402637e87ab8f5a1eaa374c3c909c91a5e35683038f321a5a14ac303057a0d5c374829497b3084401383c68dd31ba43d286fe8e57059c39586af8f061aba583cb07160a0dda5ebcbd717b20dda803c1c91ffe15441bb46eb8f1a1baa802c31b04e60dda0a2c1c9028906c60e281b096b32d5c5ac8376a00714243135001838a072449644bb839212ec0a54fff8392052a7fdc1c5067e06c2387c0b11ff61c3a7fec0b10d9f1b3c7fdc7830cfd3fe611786309fef18cc2e94ff58f5a1bd26f6c0f91bd918c617e821e8a3f18f428f86309fe718f43184ff18c8616747f7c3570ede1dc4381479b8f061e6a39bc7ad0e6d3fb63b68feb8f5a1c823b1c7970ec53fa67db81de8e9f1d3c2af4fe781f2338a7f2c6d10d331dac34c4fe38a96150c07c80f509cd3f2600b8fcc942b13147e44a1386e60da4009822c9423192c3248a15142215845094a898bde2a227e1c6470c8a3f0a7e7cfcf07313f8639e87129fbf00540604fdd9f5a1b2a7edc6530d5d2ab632586491559197632e86d49fb31b541ce8fd78cba1c52328c65106f21c341ce4fc786f63f1a7eac19902ce02c4356867d8f3219f27e9c487004a04ba7e8c1cf1f2d3f3e389873d0da5195632a80049f9b00440064a698c9619242b2856714d13f261bd8fc8955b15942b38aac9f9703cc0064fc988d23f1e1ce84411f8b1c343cc87288c9b193400246c98cba1b227e1c2fd0c0d10fe1bd843e9f8301a47ce4f9f800a3e7c0ec46ab80d205fc0b281070d561a363cb868c9f7f01a40bf81649f7b005c0064fbb802e08427dcc73d0e5d1d4e2af843f0ea61cb63b5872c9f6f157c36687990e9d3ed60fb81e09f67004c0064fb182fe041a7d7c7530abd3eb63cb86be8ce71e5c33946538f06194a7d5c04101d5307e06f801501852f1e5e381f7183d3ea6010800c9f4f194c0024fa581f20a3a7cacf950d9919662af87550caf196432b80049f4703c400e800c9f4300147cfc6bf0f2e19327cec17f00fd3e6e00a800c9f330e747cbc70d1f2b1944327c64f00093e4e3a78f918f321c323a8c7510abd3e3e2e682b509213e363cc86cc9f17192c322824b0b1d3e260e781e288770dec21d4f87883e099c2b2859c9f0b0dcc1b781e50415) (q (ReplayFast.packedGroup 6 0x1d040d38015003e03b48038209122e256c5158a6f1355069e32386450c962afc27c81bf016623244638649157a18ec2aa837506e603a448b8419000a14ec1f7865b093a12947eb41a58c8a192c0598647157e192455e837306d206941168a39034e29442d38bd304462c720d2c6470c8a192c0d440d78216256a026c1a5009a197c059864b0c8a0b2457f830b1f92045c06b8aa506fa2a52185c0b301e22bfa164c2c90c8a192c059836906e608b451c855506ea01c4111891716fa297c07642c98c8a192c026865f0f46191c0d4cabf09f2192455e863b0c3a013a0d2c0b30c9619141b98369012a08b451c895500ee2c620c4c4e7079d05a620283cc823700b451541198c8a192c2aa837306ea02cc07689170aa20dbc0a68ad1005e256a08bc6450c961ccc3238abf09f2192455e85a509421174067c64b0c8a15441ba836f01fa033a06bc6450c9615541b98375016603b448b855106de2b2401780cf829a256a026c6450c960134027c1a714a1013637f86bb0d42191c322864b157e0c440df80b30c922af431d855506ea0dcc16480d712b6013429b849d094a2abc54a8a6b023604744ff818706620d5c0d5809701d2245c027864b0c8a15441b7835304ca033451581ab00b227fc08d8ffe809f19143258649157a01342528a95093a2abc29b86a101ae256c16486ff0d76191c55f8311037e02cc31d8aff023604744ff818706620d5c0d58265019e28ac02c8ac8809b1914324864b157a0b243238abf0b4e18ec3c485db0bbe1a8406b895b0aa20dd41b7814d029201340b48119022e2abc2dd8186809b013c0268a1c82d340e400640d7859206fc25480fb027902ce32386450c962afc3248abd00da1bcc4ad81c109520b3c0d28a5101ae062406b80130c8a192c3c389ff01661bcc4ad81c10a960dd41b48191029e05a4185800d150e1e840b5832b0cd22ad435c851703510c2e32386450c962afc3248abd034a29442d3830b002602cc31d8169001a2a1c0b58ab509e617c430c40d78c961914379895b0f0e27fc0868aaf0212004c06b80b30aa2150c507894d09250696322864b002602cc379895b01ae283c00680f101f20a040d2878b030d2a2e5b88b6c941f192432282b30b9d1e2e32286490c962af42a885431726124c50746a38f1a1a8a3c3c0b31f66150c1ba836101e203d40da4189937a13e407d81890e0604f237acaed02662db206bc0b300262984322864b0de6256c06b80b3002600343238abf0c922af42a5837506d2069452885a716da03ec07a81911379069632586450a860dd41b0828101ea061c0da810b13fd035e322864b16fe0dcc1b78b8d041640d45be40b38c8a192c379895b01ae02cc32286490c962af416784a90c7615542a1837506e60d84075801700360064020803f037228744ff8b8d16862a2c0d281990b6a2eac2ee87870cd21bd432386450c962afc17d8a87060e0bb206bc0d70f16006453ac37306de082a3c5c0d70c960dcc1b7821103ce4092342c37306de009c10840d78c8a192c48b800b000e1bcc4ad81c100da28ac01682650f1626ac53786610d0a037406b8419012e2a848088a7494df00b432286490c962af416784a9038215542a886a3027e04241e3800b000e192c322854306ea0d84808802115422b340dc809f13fd1e2e322864b122e28ac13286f312b600b400580070c922af416784a9038201b43238abf0c7615442a5854306ea0da41b08015002e006c00c8065037227fc53780dd0d0a1984351878b027e2a2c086810b0b6a2abc0c385db092216942d38aa514a20df4221827f011e05ec0c84a6f8c8a192c2aa8a6e97b3241c5154a9d8382050406e8a9b8d461e343424a8b8c9619142a8854306de0d8424b82b9155e043c0c34a758c8a192c2aa837306ea03ac48b8a6f8a86106420e8aa1012a29b61ee840e8de740e453580f114d9199e33386f294db29b400646ed8f5a1bb2536c55106ea0dbc007814c94d70dd41b78551029128ce2358aae8d4f1d243534a1f8aca287a0c4c311031118762d3861c943b192c3228a1d0ac228ca50ec64b0c8a287454a4a5d93e21cfa521c55506ea0dcc05a80e8947b14ec51dc6a30f1a1d0a4f8c7ad0d71255632586470c8a25544f88abe946f03b448b4a338ace28aa50ec5631439287e0188ae8941f16ec55749f18af628ea059c0b3016a164a4aac64b0c8a25524d5c64b0c92191455e895b14562a542b3803315d125562bb857d1471253607c800c8e33199c345409586e60da404a822d002619243228a9d0c962a6c4a68a1f0ac62d9c4d58bcb001a41044aa89f1171a1c64099801515d127c600b802315d207d45f447198c8a191c54f8649153a192c54d894d143e158c4d5800d141e2eac17d8a75060e41044aa84a9059a18ec2a1837506c206e44f887190656177c1768ff50f0d283e3248645153a192c54d894d143e158c5e5854306ea0d840a78a3317d207d45748017002a283a519c6490c8a2a743258a9b129a287c2b18bab0a860dd41b08023003e283e5c681b5168606644f849ab801219243228a9d0c962a6c4a68a1f0ac602541b48373045a152c2a1837506c203d4078904116ce06445d58b8d036a2554047813313e2283c574494d812a0da41b9822d0c8a192454e864b1536150c1ba836f06c2084c1058019001e00344a68a8b0ac2) (ReplayFast.packedGroup 6 0xdd42aa854306e6069c2ce8423082e106c48c8aa3153e29b407441a780a630f408d802b0c8e19143248ac106de0da43b787750ee21c2436d81a712ba016451882cd040606a65b38299052629520d3c6a50f1e2b1460386470c8a1924560863b0aa2150c16784a90bba04fc2da84710212069a08dc04d0c8e191413382691462015c48c40538056191c32286491582013431d8a99083e129408d895d07761c6c3a487730b3a3e1c1348a3100a6246208dc11b0212191c322864915822a64252804d083e00ac0e082cf027e1aa4384871d0775046e3238645153200ac1ba854306c206e45008a6b12ba06fc5c6404598922f3c1498b6a807b191c32286491582013431d83750aa2150c1b080451532107c2b084a5023600ac00d8017037228046038b8d037e257401e8043123228c413482cd0b3a1dbc3b8878f035217720dfc6470c8a192456084a5009a158420f863b0aa2150c167810d1562125c2da86830bb906a62da8471034d046e02686470c8a19245608045153215841ba85550aa20dcc1b780eb1232046c012814b12ba00bc574411b8c8a191c2aa837306ea03ac08d8918808b15542a8830b07420f1c18583a1009a191432381bf1232108c13481c30c922b0431d83750aa2150c1b0802b002e011c02281b9146225745008563059a12a42ce876f0ee21e3c35285dd027e16d40d4445d95be032c586430b8c8a191c2aa855115460c2c22e8025078d1176323864515460c2c0df891906ea15442a1836f06c2052c0dc895d1402027c566802d120e28c2185c04d082e191432381bf123209a40e18649158218ec1ba854306c200ac00b8047037228c45008563013e167406d877305931d2434441bf86ea15541b98faa81b309a421180d8835304340d3c49715610696222800c830f003c00641858442024a08dc04d0c8e19142aa855106e60dbc10983c71462287c54c4117890e049a069c3c100c1013e02789bb134205744ba404f809e27ac0aa8a82819f0ffc1e640b38ac60b347f7859e812b0f0402f404f82b2054c4fe404d8c9619142a5837506d202cc02681951379013632286490c962af41b4836f0c8e2afc02685a705322942026c6450c960dcc1b0836906de0134084804f200e1bd44ad404f8c8e19143258abf09f20c440158095154a034c0d4895b0c922af425482cf019e03ec02740cf837e033a069c04d0212192c32285510a860dd41b78361029e06d44ff815302aa2a1c0d38ab4812b025402681090c8e19143258abf062213e43248abd0c7615442a5854306ea0dbc1b085a50942034c0a781b513fe055455a84e909ca179c21c86190f4e198439a845b01fa0692069c6450c92192c55e8647157e0134084831109f215441ba836f034a12840df82cf01fa033e0a087030309025604a80cf0c9619140698ab509ba013408b81090c9619142a8854306ea0dbc1b08011001a005400d81b9092227fc557810d0349045e2708fe2812b033c325864501a62ad42708fe30c961914067814f022e02545524119870a003208bc6450c92192c55e837306c20da41b7804d0212401c4ad84a90c8e2afc18884f9037e169407e81850d6e198439a845c812b1914325837306c20da41b7804d0212401c4ad855506ea02cc0768917019e034c55a84dd022e003408c8095005a2f6204ac6450c9615541b98375016603b448b8ac900e60df404a41198c8a192c1b9836106d20dbc084900712b615541ba80b301da245c2a88543152a26ac017868515ca12445198ade822f1914325837306c20da41b7804d0212401c4ad855506ea02cc0768917070a2a540178ac900e6046404a40d3897e033c0be80d301af03d40bc40d385f6033e02681090166192c32386450a860dd41b081b513fe033c55a81550a2e2c0c0d4895b0216061c06980fb14a2035c5db827f0c11035e32386450c962afc2f8827f150d034e32286490c962af416784a90c8e2afc18884f9037e02cc31d855506ea0dcc0c286b50cbe1a843a081410a7600ac0698a36819f013408486450c9615441ba836f034a033c322864b06c2150c026810906ea06d44ff86470a960434557811701ae2a94221860709cd045e322864b019e045c55280d781fa2d42067c0d7019e046a0d4c04d021229aa0d3c117034b05244ad411b8236003208bc6450c960d842a1804d02120dd40da89ff0c8e2afc3248abd0c7615442a584a9059e04340858aaf030e110c24984e70b6a179c08b85a704fe294208bc31109f2186482385da81af191432583610a8601340848375036a27fc0a980d7150d033e322864b06c2150c026810906ea06d44ff8153150e066c08b8aa50022033a08bc6450c960d842a1810906ea06d44ff85510a960dbc0a4895b021a2abc22180d185fa139a067c6450c92192c55e837506de013408485510292256c167855506e602cc07689170c8e2afc18881bf0c76045c067865f15f62b4437f80d106ad0466325864500220e041c58a95154a033c08c40d78212192c322855106ea0dbc14281870292035a08dc6450c960d842a1804d02120dd40da89ff033202cc1b9836f06d2069404a83cd1486245c0398af7002a007c8038ac90412046c4ad41a58c9619141e48aa10c8a192c1b08543009a04241ba81b513fe05440ce8199016615541b9836f06d206943d087a30f4e19a432f86610e42))) (q (q (ReplayFast.packedGroup 6 0x3f0c1ba902307ce113423286a88d6b1914325858f039e16347e1822f07ce0a2c14d81e30e361b5460b872118191aa632383750aa20dbc1b486a9000e243c0088013029a0a64092829b0e362ce460b8c0f1786303422e8b5d0c220a4c48246a98aaa15440d383c707211a2e07c85430c3a0e2422746858c8a192c2c685430b1e09441c080f91f8608bc1f38f8b0aa2125c342844c8d1311c41ce468586ea408c342838314ea244c2a18551092e231c3238c07188a2eac5c68c3d18720664238861113e91a161b7836105722cd45a181cf0d510e0632486450aa2150c1c08f8f0b9d0e067c586450c9616341f3858f045e0dd412890231f861e1c34485550a86103c2a584e7079e0dcc1b786850d1630cc5fa8c4118a22ecc26286b5034e0e045ea820b03ee1bd235acc4117ea15542a8837306de08441e38af103f61bd2345c22f0d1215442a1848f0d6a1a2c3818bdc8d170a6c2a1854b09ce245c11781cf03c61cd436986d50e7a1bec389872f0eae1a2c3b78f850c92191c1bf855f009a17a42f985b7156d1ad62aa855106e60dbc097801704220f1c39a86b500991a262a88543091e152c27386f30d1230cc6288b93176606643d1478796722cbc59f8b4b142a2d1a344c6f306de0d8415c85510a8612443c386890e071c0c5fc478797422e0c3c3819913ad1a2638d87890d111a167c5836f06e6082c342491786f20dec601468b873a300c60b8ba1098a1102342c0f10de615442a184911f16191c32286850c0e0dbc1b082b90a96150c273803d18a23114344868a8d0b03c43798f8b0c8a192c2c683e70b1e09442a8854309221554207854b05fa139c1e7837f122e1a146204917918e1cd2489cbf518262ecc5c981cf06f201960358064921f0dd42aa837301d6003c074490780323f322e0c5d70b8123264f6809f121d231e02685510a860dbc1b0849705721ad635a86848f4f13741e847858ed61e120ecc1cd03b11e763b5879c8e3b1c7461c46b58b7a1ad23d1c4c513e51e8605080a911e91a2e32586490d151dbe60b876f18a11cce3998bf48f1f077c2b78fb68f17301c620846918591bd632486f5144e158450d473397ba11a45f246858c921a143994789853e2e2450a8b788f0f2f7414f8b828edf11a461a468997f20a7c5cb46858c921a2455686848e6b301c6228bab142a30b21ccc37907310206040822c8e671a24547856314311afe0ec855f20761afa390c6fb0ade19fa38ec56f0abd1c6e1bc8fd91f111a0e1bc8fcf1f1100f632386450d0600f453d85eb14f11c0e5f28a1517391bfe5db8b751f7e2c8a341c6470c8a1a0c53b46f58c9619245488ab30ace2892379c6f30dfe304a379c6f50de51bfe601846d17051bd6234847117111a2632586888cd3013432586490cd217b45088a850ace29c2334c64b0c92191c33446f3986611ac5c9468994422ab4546404d8c9219140268a1d0d12159454b46db8f321ca422046bb89ba114235cc0ef035a05ea35bc3791f311ad632586490d6a29a452c856314b51ad63258649141628342b08a068d532ce41bc8b470c9619242a885431656125c14f847114ce29942b1856100a11a967db81e08d172994504856314cd1a263248645143a28ba343c01d035a031a342c56114451a0e55485ed155519fe3ab855e8cd32aec51485671525198600a8fcc807b17d42f8803c8ca7073c7f440b19f260e62032c19901620014329867e80c70194003806280a705041dc80530d51197e13a80e8829705ec228852f0371010e021814a8c7710dc13e80ea8c4b0c94312461d884a4052304c42d09fa15622cec6430b3906560e381948bbf03e422845a7823a0b540d4459f8a7a15041f2449d895a14ac2138558888b007405f43bb8a7629740d543a1800a3f6c0b04385859e12a429d8a3b027906a62588148834f005c530411b803a4132028d03103c100f601e80970c8e19143248ac1009a0dd42aa85510a960da40d48385154e12840d385610ac62a6451883c7008e015c02880590056046c006891912ba070c21180db059e1a1c3b886a5028203f448989c0870b069c0d4803d012e191c3228649158201342aa85510a9615842b18a9914620f1c1be8385008e015c015811b153e003448c841b0386036c34587090e96118c222844715622ae4278902686170f941c841a9809a191c322864915820c2c0d441bf8492087a01ec1bf007a0c2e32386450c922b04026837306de069c2b18a310782084a0dfc6470c8a1924560804d03532a642b081a7987a2f2c323864506de0da40d4403d834e1914323855506e60dd401e80eb123215441b7814d12ba06fc57d8ad101962c9a101c3dd011d069e323864500da15541b98375007a03ac48c8649158201342a8836f029a25740d383c71531069e254842304d2070c2b0802f01ba0eec34580538e121c7201ec03d0c8e19143248ac1009a0dd42a8854b0a860da41b0802b00a615842b18a991462046c02c805700a2257448c81c1059e12a4211820301ba2a7434387710d4a04fc08481b9140204345588491034e40b40c841a78c8e19141b78369034d080e036804d0c8a191c3248ac100a6158454c8563146201644ae837306de082c0df86470c8a19245608a0f151506fe323864506ea152c1b78369032a069e14c89c101f62952029c0530236013432386450c76) (ReplayFast.packedGroup 6 0xbec10e4a2d856204922a1c00f0a8515fe379857e945715940ea4a29845e086a34bc19900d6059c34b8114944f03d417d817a944b00548164a239f5a0762510c0190019287e0358fd4943b13741e749d593c22754087892e94370f741e64a19804e0eb2509c01307c91d663ac8582812b006c04a4a1183ee077a507c29303ad28361f3871a941707dc0ea8fdd03bd281e148828a830f006c0c3403d940e00f23a0c74107a116fe2eb85be940f192c32283ff0b192806035865693ff006c1d649fd80360032399c0670e6527d60ea89ed8d8227ae7c681e093831b7c2b649bd9f2a07824ddc399135719c438a49a1803207b24bac4fb09d1257601381f092b70d240db45698bae15a24aacb8d17160dda48cc4b10299245e14f81e09227137c07b8450921f06d40634905863609ac1bb47718c1a181c27f8770918f2c4c58883768f5b2e9c5d283768df31bec37c47a58bae16ba3d1c42f202d1b463c286d08e9311b43a4479988d20e6a3cbc42907551e3e804862e8f1b09f4061478b8862197a3c4c027004236023c3c44f089a11dc3ad478387f21d123bccfa103a91dde30686050632189a030c00f00c11dc618f86268edf0b5c2f1476b81f20a323b2c46507351d8e0fd81e08eb7132426985588eb31d8c3a647579f5a1d0a3aac45708791d2e008805e8e930a7c08a4745877a0eaa3a1c1f503a91c0614f8f888dab1c0436a4741897e110239fc3b507351cf62eb85b08e1b1c342af4739886203aa39ac50d064a065231ac6350b191cce065807c8e5f11a42368e388e4b10a413d90168e4707f40ea47219f721b1a38ec3230c4d1c5e11785970b211c4e1bd80048e1f03d4146470d9f7210f2384c3c100360172383c0f1051d1c162e184410c5212fc3064053894e014a059c26701650e160e0838480870b7c02140d38022034a04ac01101291c0e16c90048bbb19042ee462d8c7a18b2317c63d0c5d18ae31e862a8bb719042ed41d5839a07521cbc379072d0e6e1bc839a83af07340eb41d3839a074a06ec1c301b905060e08140827b070409e413f838204fa30cc63f0c31186e31f861a8b37190c2cd46fb8e921c92002c6fb00091a7637d869c8d2b1bec34a46718df619c2359c73d0d651a6e39e869a8d271cf434946798e7a19e2337c73d0cdd1c063b887228dcb1dc437246ff8f1a1ce237ec78d0e2d1bbe3c686ee8def1e9437b46f58ed61de2358c76b0d611a463b586908de71e0c3b246758f0619d236fc7990eb519b63cc866c8db71e5c3bb46d78f2e1d622afc7550abd14ee3a5853a8dab1d1429d46cd8e8614ea35fc7410a75196e39f853a86af1c141ab40058cb6001221ec37b087911061bd844081b7070c06d41e1839e07820eec1cf03b9077e0e781de873b0de41ce41ab837a06aa30ec5250c39189632386248cbf072c32f42038026080a0d4c1c9035103660e180d88d77073481546b5804a40ba354c2d920511a2e323900281db072c07640e78396039a072c1cb01c903ae0e580ea81d3072c074418f838e063a0c6c1c70319064e0e38192837307140dc41b5838a06d2324c6431f0d05360e4814c828f07240a3414983920522313c6470c4d179632485e48bc719242f145e18c9217820d9c1c5036506de0e281b68c73191431c46238c8e188a310c6470c41187e323861e8c77072c31d45a78392169a342c32120191a061ab87010cd31e3436b45e986ae14ec80787068aab1bf41ab455186ae1c24383454b881600841d7454381be024222ec1cf1f69046608c844c80a30de402843818f5a1b7a1bacf910d8101460e7805086d30b9c110821c86c3059c38687990d59078e124801f018d064617d821e82970f440b880c68113022400640458492007c0f8403d8c9619142aa85430b1a163c128840f008a00f40c8837506c203dc26e82fb051e0ad40a54191807a011432486450aa2150c17d80f51f1e0a3a01ec6450c96163c1288f8b032201142aa858d0a86103c1f3837506c23f0c17d80f517f200f426e828f08a2052c090817a807b2f741bc85510a86123c5f28733073a00f438684bf0db506462aa86450c9616342a1858f04a2103c02282fb043a3f0c11783e71f16088407a81cf06de0d84147828d05360ae41488a750322301c5e181f703c63f740e9419181ea0a34148828f0536073c38d8f890d06119436687990d821aec1d882210f161dbc1da8669142615940d381d315b10116322864b0b1a163c128822f07ce3e2c32480450b9e173414d82b508ca064459a8bdd16fe2e741bc839d00d606643874191839e1c6c59c8ba1170601ac0cc8ffd03c5013639e8680808b1914325858f1f8608bc7c5804517ea304c6288c4106f2073c5ea8c4b03ee1e3a022c6450c9616347e183e71f1601145ee804d17f102c60e686be809b0de45f4864b0c92191c1b9836f17e2082c5df8bed0bae18440e6856f157628b42af8565016101162aa86450c9616342a1858f04a2103c1c086a9070608bc342868b079e110c0e784bf01f23f0c1ba902307ce152c1b9836f06d20e3c0d3904103220a640758129051a080c14d82e703c61b4c36a873d0df61a0435987570dfe01141bc800316721174057404586de0da414c8f8b06e6082c0e786490c8e1ad438e855f009a15bc2f485b7008a294a354c6450c96163c128858d045e0e04342868b01f2)) (q (ReplayFast.packedGroup 6 0x2bd657a806700d62c0257acaf500d22cb2587cb6d161d2d9e319858c961f072c0e38203161e072c0e3820316cd2dfe125859096fb11940934b79824a04a4012848e96cf019c5b34b0f95ea01a45874b75803a03025b3c06b152e2c02587ca9716592a3e0e581c51fbd24c6587893116ea2a3c0338b6d16cd2dd6587893100d601a45b68af496e3072c0e4801100b52db60e581c504a210140624b6b83960714010840101812d9e59e84dd16592c3e4988b078396071c1014aa18762017254bc0f5152d2a4e308829312952a3e1b6836706e20d7c46384dd160124c64988c1b167601ac5d180f7152d24c60e581c51262280e12880be822f07140e480f3022d24c6003801f002a008400e8a03126224f6128821e9263072c0e281c7174601a4587808d0442085406283e706da0dc41048bdf15c22ff45c28bc5127a24c2501c00b152d24f60fa8a8f0d811d66308875892632f7c57087431789234e1b683710426006410540998022004c563835f06e20db41b38b07013207cc0fa8b67161102660088013158e2be404c8133000e00240e481c500262bf4092829b00221f841b68371145a2a845018209108626f204cc01100262b1c00387e106da072c0e2837103921fac469893d1262082401d866d0c9e02645498af496cf004c1af837106da0d9c58381db0012001c5b381fd16292d9e57c81c9127a04cc5504a038012001c1b681c5038e0d9c1b8835f0392004c583820915f22b1c58481f512f6271c49e8151026603ec5808afd140605cc13f812496bb0bcc3034b1988562c625a8c2d905a207ba5a5c4c508812d1e6a781991bad236647a810b11b12a6e13484230b39126616784a9027e2a6c06d4495893214fc24a4b43895a123a59fc09d066a06aa59cc53503712cd600b812e965f03e459a828f1ff60cfc0db8483165d2cd607c8345155e06dc597c52908a12cae262843e964f12cc25583ac9647140427347978b461e5c80b4871895e1782416c66b0071208e235843c8fa310d407547cb85a200f23e2c34d0a6a06da3dfc4ff0c451ed606587b50f9600cc3df47bb8f8a20b441187ba8f8b21c43e280a90fa121c604e882310e12c76284861e963309bc05c80e89627149c3018638961b1634581c59515ff09c480b4afb879a0f4457bc3ab075e2aee2918aba95e314bc4ad48238142027c4114aed843a086c19e826d06ed2ba62858194946328c439e4ae5804e0eaa461c0cb00712286246812a9137009c1d7486984962b42431c31304392166431889b10b215e4450486390c615ec2bb886890c7218c2be88c295bf04cc01d4ab38492007c55981be95b3136c2284ad1843e0c5410d4acd847e09dc10d4ac98496086a17ac2f5158b05cc560c32104392afe13e90168d0307340e7802d05961a040ff4abd8c06172a55dc4ad0c112ae612581ec956f101c1d74ab587b60efc2ac4ab1804e2ac2559c1ed04360cec1698aa6956307b4169821f06762aa6554821e955f0d140908aad8a5e06e2155c24b155a2a3419f81b90436008c0f881ed05562a9a556c5330a6a1652555c247043d2aa610d8aa784e60c541bb4aa58492007c0f64aa38d2a1cc254ec01f15252a661cf840e8fc307340e78a990012002c07a80f117760db40e581c5038e0d9c1b8835f0392073454a8a9d16f62d4c5cc8b3115ae066402e87ff0fc205fc07e8b07105e0df40474a9d839a2dec54a81c5039207345a98b99153a2cc2550cb09145a2bf254fcb9b02fe2d5a54cca97038a07240e681cf17762d4c5cc8a99003e008c00c8b3116f62b5c54ec19902661f8254cc00d039a2a5c5cc8b53039e2eec1b681c5038e0d9c1b8835f0392001c54a8b31145a2dec0cc87ff0fc205fc0998b07001e2b5a516c1c5039228b254bc1c5038e0bec0b94a9583960714549c249017d2a462358fc68eaf07d40ef87570d952a3e0e281c91f223e341ce81e1021e04444964957839607140e4895711b2027c499475f9fc21d7a546c24b043d2a2e29781b2950f04541ce869d0e292a162558a838a56156253dc6330b991c962c785950e4a07b253cc009000e3e443368f8d073600ec0f0846502620a6c0954a75867e14a40b881b4810309d40404a739f1a3e441cd85bb03c1150e06f800f0a8629c60478a6f86424082536c0ed14d709bc10d4a698b921dba533c4af0bc5299618d83150ed6124a530c0f30912113252ec2e10bc9172e29683470b9618e252dc21f04360c5413a822c94b30c8c3114981897a0b8c0a64901930201cc03b89009303260403a88e694ab12f40a44a05804a12341d74977897a1792096c937140a03f44bb41298252002c0964a5389b60f3a528c4fd0a06113a482c093011e09d4075403d807a24123c3c03d0f0d1d6e01e875a8c1300f4304449d807a1272525c03d20351c0e01e8702948700f48094559807a15621bbc03d06ed28ee25f83d093130dcc4fd494b9496252c07e8988947305544cf4a3780ce195a519c5b3087e28c67dc877a94131c8421f49ef8a420ce42f4492992d6042c49449a9935227bc0a98a729387037c02e493986020872352c1cf0d49192e0fd81de8c8f270c504810d127119161d8839886e72a040a989b886df0094243811982320eb201ecfc3007a3084614856f184618447c5803d0c9619142c7822f0c8e0dcc1b78be104162f1c4298652945f) (ReplayFast.packedGroup 6 0x9a4321880902b6145c3ba87e1037612a40ee87470cb61b9c3b989f10476167459f8563021626f20d1c19b033a072c0e3815511ca108c32185170eea06ec2c58995013e07740d1899d0b8e13044c589970216127c1dd41a38952068a0eec1c706ce15342798627133d068e0e581c711ca108c13486430aa606ec2ab87470cb614ec3b98feb0e3216741f880db0ac20e4c01583c71325066e0e581c7033a0554472880902b61dd406a87e1038a0d4c19c819f03360cd4198804f1306262c2c385c7133626742118499005a195c4bc86d3098607940ee8bf70c6617aa0cec2cb0aae0dc460681c90596253c1748a7f06aa071c4cc81cb121207144f181bb06ce15341a8826909520b3c1888373034606840ce835705921a9c1754373862213e4211826909520b3c2f4853b033e066c38c80d902fe0e121aac2cb0aae0dc43218c0c86a3189c1b942cb81aa072c0e281bb038e17d41aa8153060a23dc1a885370a72127c25489f313f21284260804f0a360b2c23a85508597154c0e282cb14ba272a28dc55306da1ecc31685b50bc513062a9836d0b8a178a250c1c5038e0c9c19689d90b8e013a1a8c1c506aa054c0e588f70bea03540dd81c706ce153425084c106a20b0416789d913f226244fb84230b8e013c2ed85b50b9227cc28d862d0f621d1c31389348bb7154c1b685e28b8f154c1b685c70bc513061aa8153038a03540e384c106520cb44e8804f0986162c2ed85eb8a8a0d7c30586388bb718cc1e88c2689870d9c2a6862689830d540a981cb038a23dc260847584d211d2260c35502a606ec25083050aaa3fd41aa830501aa0bba210c02f084203760a0817f01b912860e2864308eb26244fb4355838e0d9c2a683550c4e26e21aac1c5038e25b419585f5060e0ba44db82cf06aa183c30543558c7e071c0e588ed038a25b406a85450376155c1b8835f06aa18e40278521202e26d4134878e86ab16d406a8c4d0c7e071c0e588ed038a06ec2ab8371202e310c4da82690ac215dc2a889a713521e4c250837d13590ba62a9836d0bc903562a281c5038e0d9c2a6835f0392179c31185eb0c720ba42e385c50252035426085f506aa054c1b989af08ea263a1aac1c5039204a42a683670bce188c4fd89d913e6043c1aa44c1838a0724094854d06ce179c31189e3150229dc52b847582220d565c78611172103562f3854506be18e42da854d06ce188c0e281bb0392130426284c306aa1dd4497863f01aa055449189d513c2127c36686ff08e9035631f81c5039204a40e581bb038e258c472898b132e042c1608331093e11d45c7873b0e6e185481e85550cb6035409f4355838a071c2ed42e98bd615341b385e70c4607140e382e906aa176e0ae81590be225ca1aac5e70a8a0d7c31c85b50396071c4ce83550bb6248c0aa88e5084610644cd85851329176e3ba84a9059e15341b385e70c4624bc31f84c30982072c0dd81c70aae0dc43a38791202e176c30985e9125605544728269133524ae0e581c511e609a44f243558a9a0d9c2f38623125e1dd42a2835f0c7216d44958354933b07140e389e702aa2672497c1c5038e27a2495c1cb038e248c0aa833511ca260c21185871335248e0e581c511e6108c20c89e50b0a277a3bac1c5038e07244918155125d0d561a9835106aa130c26081c50376071c2ab837109521d1c3c88773202e176c308859b13ca05544cd42e98bce15141af85eb0c7216d42a683670c46072c0e281bb0aae0dc40e4901712560ba44f189091502253c53f8a7d0c7e0c4416784a904d2108c3ba8719207a15440cf819b05d703640bf813c85d3072c0e281bb05d20bac2fa815313f227ec47b8a3913ed24ae0e581bb038e07244cc89b9136e23b449589b505d20bac51cc63f059e12a413484230aa21dd63c987750bb618442cd493582a613e44fd45f5838a071c0e4893502a624aa2f5c54d06ce179c31181cb038a071c2ab8371009e17d42f58909147209a46064a39838e26642a683670bce188c54084f9062207144f18521067218f40dd855706e228e42a887b31fe616d451f8c0da02e29f251fc1bb0392253c0e589090aa60db421185e90952178c53f4a398392253c2a982cf058e29fc5e18a3e9313155c1b890168beb07140e385f50bda26222f5c1c5038e17ac4f4ca3913d1301e0e581c706ce0dc41168013011d2fe615982e18c66173c603828b001607bc1708bf8980f0acc601c6330b9e3fdc5fac2dd17e92fe615986330b9e3fdc5fac4af0bc92fc616882b897db11a43aa4be997661c541cc4be584d608b25a3cb471b8d29be2808a6e97c303c407a8533036a0d641ad8345067e0a641444bdd85e208725ecc52309212f56357816297a70b6c25b814c979f083410982d30089128625085a50bb52f2e29781b480c303a403080ea978f022c5744bc385ba17925dfc27501d92ede03580049767073c0024bab875a109c1d74ba7839a1aec149855f0aea16ca395cb4b098a1caa5d0c3cf084a0f425cec01107212e5e27e83e493ff0f044ff4b93801240ca120c24d04820dda5c6c0f5051a0b441474a85884a29442288a85089d2e2e34886c49713003c7cd475386f61d4a587c021018124c6587854d0a8a24c421c8a9709c9194632887289707088c0ea497f83b23f747c4443b873a3f1421d4943838e07244a180fd12fd)))) (q (q (ReplayFast.packedGroup 6 0x12fc1b6836b01f2002c144821f05360b54169822f00c20ec41e28559099a26dc4de85dd0d06270e6cb856f1b3526f61bd867f0cba3e244dccd9905d635424dbcd950d06367a21dcd8d1b0e360c6a78d6307ba11ac22b843a931f03d4004898f011b02344da83dd0125263e4d682990406072c13a89b706ee263c14449ada042022c4d649b785ee0dda4dad021010a26b628083ce935308ac5ee49a78a7a151c248408d811a02442859020933f12445ec852b07a126761bb90190aa612424cdc52512e926661d884651431265e24383ac932b07dc0fa8c6293270bdc147898f8686087a4c5c3d1079a148c27e84e68e73023439c809293130b6c2588ffe9307071c0e5808c92f30c4c7d24977849607aa4b9c4030c7125c633786c692df0acc0f548638636218a29dc29905060c6c10e41bd837a14ea4b6c6110bf925ae0ec858312cf1bcc361496586ea0e624b1c3430079258638a839a8b8b002c434824b045207c410f833b06ed0f661ec85c48eb30f641e6842b0eb1257e18b90208633180418c495d88ee2c9c22643198632188a4a7c3d117422a0a49ac6330c0924be0dc834d06921652495cdc30526357a491c2d50291246e0478321012124261a481b891ef09bc07548f389fe187a472c40f0a4a14ac2ef45fb8c5217ea3c7c0f90f1d1ec637a85b08f572cec288c24b0a211ea612586308f27368c2358d688f2311ac6b6478f85660a2a3bac3ff15f5194e0e6867f0d9207d43a1861b0ca51dce07c828a8eb329c40484747899a0f3a3a0c6c703ad1cee27d8503079d1c660fb870e8be317c439e470f853e078436885c08e1b11dc22646ff8a4e1632366c3f507b20f32353c4bf1f8d1a867f08fb90d030e74321c3e70e81190617e876a8c5f3e3410d822f03bd18b60078fbc8c57003c0d3443b879e0f3425f83e7087518960fa874303be186e1108a288c33136c5298615950a0f42309c2fb0e1d17de01283ac8beb145c33f45f18dea1b122f5cdb30ade36b22eecda70ade368a2edcd5f0ade356a2e4cdbb0ade36da2e3c3e70cfe157c364865d1fc207641ce822108ca086c117858b1f120a6c2e945c587be15622cec53f09cd061608386bb02fa06122b8c63305fa181c2b8821c845308a4121821a8ae318342a8c4ff0e3914ee31e89ee8a730dec386435380460d4a0e0c1c30d01014e0e08052816719040594537877a2ad228dc1cd0cad0d4621283508a2f0de45d94515977e29b2288cab112b913e621b8abe89eb003c4e1420f86f21a22106c20f06d60832279cab3008913b60788a2c8557071415544eb84961652021c1c90085034e00d80d284d3008c134423b81e208ea261c321178d130625a8bc2822f009408b434d869a2ce2250c4b914b91266171897688eb12bc534442181f211321ddc2e314a90e5e1a08b12870b142452c43738a1a18921abca730ad90d5616f814886a70ac41a98b5106610d4e15880f106620a3c189829886a315242a7842708c60e421a7c2f104810cc6078828a865b13b429e84ea85d7115c3a942e980460b2e12281f0856f11c41cd4269856e07c211dc2b50515077625285610bb9068e80586a0834309a421181a10a761c6406d41a18332068451e813e833b3ec4346864c83371b6c2d94177838a07240038009024d057e319860c82b717dc2f98a8882b3121422840dd880a0f42027c1c5038e05dc0278ba3079e0f4c10e8221043e0f440e281c702ee013c5d687e10b160ffc3068b9f176a0de45d780d58ade1d62027c55306da072c0e281bb038e0d9c2a681c901aa067406e815d02b2246c46e898912de190c211815b02be013c306832d0c4618bc4b987ab09e6196c25485e512e1057e0ce80dd02ba05640ad81c7038a26244b7815f01aa066c0e381cb038a2374211864310021f840dd83670a9a195c313897309e60c1c2af86bf0ae2411430d419b838e07140e4891b093e12a44b584c112e1056e0e3819d01ba05640ae81c506ce15340ad83070c4e25ca0adc0dd033a05740ac81c5038e1454027851312ce162c4b083290392246c288896b098225c416781cb11ba26244b7842304d220040af80d50aa606ec2ab8ff10ac2158c4b2895f073e0f1c0ee80470b9630540f883971fa22fda06ec1cb038a155c1b8815b11e6068c4c4819d0eea0ba44ce84a9037607140e3815b12c613d40cd80dd009e14543a387730f521ec40e588f301aa0d9c2a689e515361834317862b0c460d3c2eb8619125d03762ab8371202e07140ad82cb13be066c0ce877505d2267425481c712c613d40dd823b0a7640f438c865b1fd60b3c0e588f30aa6155c495842101ba277401583c707260fb2165c19b033a1dd4174899d095207140e3815b12c613d40dd823b0a761d1c3b982cf039623cc1b683710b0a2794495859d0ac6271406e802b0425037681e871901b908ee0ce81c502b6144c4ef858b043d07761b3854d0c4e182a0cdc1c502b6155c1b886430335068e211819ba02e27920adc1cb038e06740aa88e51312266c21181c502b6013c31e819b0a2e1dd406a855306da06ec1b3854d0c5e1ec43068623125e13cc3a384a90bca26720adc1c7033a05542ab837102b6405c4cd415b8336071c0ce81550eea03542a9836d038a07240d1815b133a171c260898b0252042c5ca86330bc5056e0e581c702aa23944c1809d0846) (q (ReplayFast.packedGroup 6 0x3b524ecc04519a11e4613b90168e53115c41146899a3e01146694651849621a410d81ed088f09cc116418587ba19444ec8097030a03dc22387908ae303d46ef418586f206144ec857114360f741f38651011a1a240358ecf01e2073c3948e3d0c9e03240cc867d01591a261ee8651143627640468379030a15c434489ed00d60f9c0e686b70ea6196478f856f01e227bc2388e4a93db3bd407881cd1c36399c149861a8d1327b477c8f73039e1d4a2b8c18514360f741e7852507ce19441bc800901ea3acc74280f1011a38bc74989e31fc20e6434483b11d720e442b8873b09cd280607a8eb693f70acc0f749f989b60f4230dc61b00d606641f38fa71f3e0f443578221097e0874173816693ef11c408a49f18da63e224f7cf230ae23c924f6cc2f011a3c8230dc06b0c3527a64f681d68c373e7c30d806493cf01ac32c49e583e6032402f47538c8a278a0c2c0f1030919161bc8a008877101449e825107a2180c2ca42ad820e055c32b41858c8a0f7421d82ad1c82061473a42ad8c8a0f7421d89e5079e12fc50d83e7072601547e384690ca20de4046875308ae061421f82ad1c8a1cb40e78faf0ade15c47234753897e0de47278e43039e1d4c4f186570ade01ac73d84e11c65279671f81851ce1278e0fb86c70da627860ea861b1421277e4e889b892cf115c5d346458872286c1ee843b07ce0f3c25f8fc708d219146e3475386f200243a787531f22114c4b3464581ea07341ee83cf1436100c1f38379001237446e985711baa139c2b7873b0e9e0e447c8864493bb11ac7f08fb90c86135a4ecc39300a926d60058405136a0f424eac279135527461bc8bb6938b18cc2c745c5898a15bc3a942ad9c6e2dec722800b0b8a092c15681f08283044c08a82c1028126ee00289b98e2a1cc4340475988d61d6414049b782620412279ca9509e526d649e8251135b29d406349ab83da07c4169821292cf19141c8496592ce16023c8c009079e0f34394842b01d624141b2816b13691d667e284408e53002439487418122023c19089ac85cb0a4c22b82e48e5300241e7816b011d111e50d83dd079e149400484468ca300242e3cc071305111e26384470eb215642b9c3c51739150e21f875314661c9c2ba8a22849b08842b780b080ab015401b8103849a03e40818f3489eb07f41efc51b0e81040e078824d02063b6c7028ca11ca63cec79b835582660a4c22b81fd05cb04145c58a0e820703d407880df89ea037a01bc055049a03d4078803701be040c07c80f112ca3d6c7078cab1cb60f7c7ab410381e203d402a824d006e037c0f1810285071b2450741e3839a0de407a80f103c631ec7168e611b960a4c22b8e5d03fa283c36386931f72195c0838157087d078e0e6837903c631c47088e1303fa0ed4140870b1f223eb436b874f0e4615cc2b541e383c626e47b183b50f2226ac14041e388d607341bc80f519623204570829308ae26dc41181310e521c9c39883030d1a3eb436d8005020e283c35d85b102a207cc11085d5022a087410d829b05060b941a7410381ea03c464683791bd638ec7418eef08d604cc22b843d0e521c9c39883030d1a044c081819702a2078c5d98ecc81bf171c29e853f0a860dfc06f800b00120d5201bc03707ce093407880f90ca225944e28e0f1cb63d5c1da89bb0f21271607c8caa937b08844b8c2fd0439259607c8ee88ca32f844b84037806e0f9c12680f501e22f844b88651137a372c72e8e6103fa0ed44b28a0e937b26f42358ddd1f8e13141a88e18937b26e47b187911356135a328cc7b18e232c422b8650937304cc4dbc4570526208c551810489eb25c429981b5067e02f410f403797c209344b880f107ce32345f0800b04a208a405f8bcf01922a9471d84d70e1619ac77583b5006e00e409981fb1bcd0d5627a835500bd25c600580df14050f7e0fe879112e2283a126c0f501f2002c20283d1079a09341ef84e70a520944063498f83ee07f464c424d879a09341e845c78016171a495ca2b0b011e4e3198b0316cd1e461da81fd15bd135e235839c830b115c1e784bf087e1c9c3468fad00120a4c0c2424d89ae0932353c157020d194623586511045093607a80f100160bf4318824d043a06d404380c08d0703e40e780451d9d171e06f8c1f0a7703041a481b4837f101450d4045837e0a14022443b88d6286c1ee83e70d4e0f3a1a8c2510c61015607c80551b5201546ce80f100aa0d440e6853b0b8e3594235843a8b8f1ea42f5453b81e2359423581cd1b5610ec2f58d5505fa18c410e822f044236bc6c986bb1fba284221dc5391b5e115c6aa435180aa3612140c46b07350236005824b0b8a018615281f080ab0154564805500160184152866480c30f7460385c500ab015407a800900c20d8c04640619352263a02ac0f901e210ec030822114360f741f383cf097e015414882830502087c29d858b05ba173c3b880b10b9217747e384690f2101564d480f901e203d421d83dd079e002450d8351131e26b41018055120901861bc837b1b3d01561b5842b202e149425f83e7039a03d407880f90012018417382fd042a139c2c7873b0c520e5c1c8805700aa171c2e485dd1f8e1e4c235856f1add171e0e686830b8e36e46da8d5703ee04b6149812c8b8f07341bd8faf0f3a17fc49585c71b4d1a0e4dc8d9480c3) (ReplayFast.packedGroup 6 0x3d474849dd81ea39fa0c5c18b120905be0058b530eea37aa08fc11f02dd27560e789e6937703c407a8e2a849b03e4126499f81f2396a4b3c48d0ba1198e5d787751d59047e005840b04a2152c08f80c68773198c1dc4823961a1e4c2968492833b03d4749416f82de0672409c133020902ae1108071043608bc05547ff890a0eba204c40907f61562081cda5020634aa3bcc4ff09c91d4e2458ab68d0713841e745c583ee27822b8c9710c6214ee110822f1415115615283768803073c0e68eca87d703d46ed42558816095455283eb13aa030a1f5c40b04aa2a94061805707550ece358816682df002c49e8251081605bc063428188022dac57d41e388da14e20cec00b081624f42a58251018e0cfc5e54185876a00ee09981fb0075023607c8e0e808b03c471d4037808a00dc0c28eec808b00dc02280f1030a397a022c037030a011407c8f58808b073401b8185011a06747098f690e521cc47dc89d113c601120cec185006e3d82046c18501ea3aaa01bc185006e03c40468e3a8193115c21f408d81ea00dc0c283931d060234034806b00aa342a046c185006e03e47748deb1dde1ca43988bc50a2e15c201bc185006e023407c80f11cb502360648037011a03c40e6818507260de4730829308ae259c34986451f62015467740c9806e03c40c28dca811b03d407881851c5900de01b877901f207340c2839306f23d6c7ab8e0f0526023402a85c51a5d02360e681850ea6023201bc0370ef206141c98379033a032402a8683039a06141bc800b001236bc69a81e300d2088c0bf82810cae19341d886c70ce607544f28078819311ac0e6837900d619140cc89d105021954327873107620ed434c867d1696044c0988967001600246588f6d00ba03247fc80aa833b061470a8b6116be00dc3bc81cd07260de40ce805519c201a411186570d8e14ec0ea419d88d60de4035819913a21adc14086550e620fac1f483b3076a1a644118455028100de3bc81cd030a0e4c1bc8f631c22115c394819d0e6200dc6984779830a186c07a818506f219443418eac8e3f0b5c2f246fd83ee1de201bc9d1006d1a0e3948fb912cd194607a8ddc8c3703e407a8ea6811b306c0468f108ae3023476645438dfa1c7a22ac455147902360468650808b3c540228dac85030de47cb82808a7735540fb80451bf10da62b78e18830b03e40c2424d81e2399a0c6c53b01850616126818d030a343407a8e8500d23bdc1b48d870d0609340c683790cb215bc21d8efa86d306341268ded030a03d47428d0d02fe03c471e8199049a063477b81851a1a01a41bc86511d9e073c32a83a10cb21ac4173856f02c6087410f85431df50ab60cc89f6849b03e4156818d049a15c403481cd06f20da432b86c701e237345168e688ae303c407a8e2e86d3063412680f11cd50ab6126818d030a03e40788cf0849b03e40e68379049a06140c6857106d203d415680690cae278c3ff81cd00d219347d68293145a186c78f80451b6d1ffe1bc8185031a09342b8836901ea073415680690cae278c3288dfa855b073400582ad0d821b1c7c6865700ce35e40228e93142208bc52d80bf17c2030a1b4c379031a09342b881cd001628047bb80690446387c326865706d23eb44f1847103aa3c847bd81f313f515c607c81cd1ee63dc407a82231c363acc14980691f3d09360c6818506f203e43ff8571039a34fc69e8fe70526186c66680451a3607dc50786c11f1a28441178631043609346a047ff81f234ea2e2c06904463e7a156ceb5145a0ab22b8c0f501f233f2156c0f90ae106360c2818d01e20ab467680f506f2371c7138e4300d2115c2e281cf0ca238da2e2c0f11c8203d471380050b8a1cc4723843f0c620bf44b88543897e28fa156c0f501e206340c282ad0a8601a40e683790cae1ffc5148a2b13c619446e447ff839a0de432b8e7113c619447274543830a063407880f5055a07341bc8e331b8a38c414984570446150c7cf84bf00ce0f442028d60855b07341bc8ceb19ea33cc1568a388d130f6c3bb42ad8526259c22b85430d260ab21b4c17f00d20de47d386b70cea1abc1f383d1079a12fc1e98fbf06d201fa0c6c68913be27744dd87ff039e03d42358109087206141c9818d13de05fc22b8813102212ac4cf49ef8ca2379a4eec7ff0d1203d44ef89dd030a0de46eb8e8908ae208c39889ef039e194473f49ef8abe00144f789ed80ce35c23ffc689030a03d44ef846b1d1626ec0e781091be63b540c689ed02fe01140cc881315161ffa4efc18501ea33dc689818519b6344422b89df039e194468349df88d606144ef85c5144528a622b819c8d13073407a8185001627743638689137628a452a8ec31bc6278c50786bb1d2a07cc11081ef050a087252ac22303aa07dc07a8a55145a19446ec4a558ca23a5a514cebf13b337845168ebc8d130de44ee80f508d6061452a81cd030a0de44f186891452340468e89df13b128a64b38a288d13061468189df0d11259e3bd86c712cd29563bd86c719ca35144b38d42937711ac1bc89ba9257088c49549bb80d226ea51fcbe50646182a0cec069039a0a4c0ce416b82d6063a51cc0f119ad28b611186ba945703c46e74a298ca233720c6c18d062e2b02511cd150876331a328c00b0ca127be2b7843b1d19052e49e8251080a052a4f6cd8d008a))) (q (q (ReplayFast.packedGroup 6 0x177c4588ecf033e0ddc1788ac101ad067e0e681cf054e0aa471b846d1dad035e06b81930362256c15a85330a69020e06680d90fc207340e78197144e28a40cc819f14ae38dc04182a706ee0bc44468153102e0c741464083839a073c5de8bb9019a00fc0c980d90fc2221c04182f105fa08541bb88610576085c0e1c6ed0aaa0c3c18688bb102e14343114083839a073c04140cd832607340e782f706920d0c1238a27106a3604514819901071c1c71b403f8326093c01f87d504ca21340c9826110c20854041888d01b21f840e681cf0e060ddc190822b102e070c14381e51b02033468341c3839a03d407881b1106a054c6b880cd19ed020e0e6835b06c60b7c16c82d30fea21fc14380f501e206c441a8b4701f603fc40b88a90093141c810403f838622dc131826710c221340c982150fc200fc0f282470e060a2201fc0d9039a073c01f80e504121aa404182df10fe205c3fa80fb1bcd00fe0e681cf1b02064c01f8049034e264471b8a29033220d41a481b08387064c0e681cf049616243fd419390ea064c12e825b116e08943ea419390ea089c06c87e1039a073c0c987d5046e20d404e82350dc619a437781c305e20bdc1bb82bb042e221c16982d5109a1fd401681fe842f0aec0e782a10546044408585b511621fd417188b90b7222fc2968ab0838721d40e7822703261f5411b8835013a08d437086f70702070c06c86310fc2223410b881705860dcc45d863f060e155415d82c106ed0b0e1908218858321d41138237106a073c0c987d5013a08d437086f7111a085c40b8381038618c419488870e0e22341b988bb0c7e0c1c2aa82c3058222e41dd87f4865321d411381930faa08dc41a809d039a073c1578d80846f21d411381930faa08dc10f42ed839e0d6c15d81b102120a9c37d4237844e03643f081cf05f60bc417b8ffb06ee06dc08482bb054e14cc44388a50542028437886e50469089e19b8329066a22fc446883505f61f120c9c875039e064c11b422581b222120c9c63107021db406c821b032603a4043822b113213e445b83810eda106c2cd85770c4222ea10bc153060a0bb20c9c549082210c421b8899116e166c2bb8a591175036612b8365048603643ea827d04ea085c0c98835121e1f1429985928327085c4308875039a073c19a82370dc2064c36e806d044a25c4187830d11760dcc40b4193916e21840e686e10dba064c40b830d044a089c03b857911321a2c45d419390c207340c9850b0a1a22ec42c830f044d0366121887506ca095c0e78419109a09cc13d8861042e22dc1f88835013a0cd411a86e705920364036807100ea205c44c850b032510661ae8891156606e41a68419117d2ace1b588910f5e07cc1218875039a073c41a809d1b02268462e47af805a1ebc3fa489183e6090c0e681cf0a1e36041218875013a20d40c883f08a1f008c15881e887e3090c43a835d165e1f140db88bf0a1e14cc29788a507e222c23d7c02b006212ec44846fb8542221a20cc50f0a6614bc45285df11620fc4121887487e3106412b81cd039e028419b82370dce1b9437d87af07e2147c2348d868c6f18dc767490f86ba09bc13a81b7042f0bec10b47f3849e1eee0d381b88a6b0f4429f81cf0a6a0aac29788bf11623c642da85b70b7a22e43b7888688ab0bec22a87c50b2918de234840088ab07340e784550fe61eec31b4885886e405a3ddc2f70fc2002c10d890f056607ac381828a88ab07340e784550046005c6c0863b0f75115607882f705e21f840e681cf08aa36043dd827d0c760ddc0a182a702491fce0e681cf0fe618de22a8d810f7609f421b80e90c6e086a22ac2f705e21f8456684550cc91fce17b82f10fc2073410d827706ee243c27c84eb004e0a943dd8ab11b0607ac6b18d8f0a5a11c416f87f3110a042c419490f84ee07340e78d810f7610dc0748637810e0f3476645858b0a07340e78637072e1fee1e88ecc8c6f0bdc17887e1043609dc1bb858505fa0bec17381cd0002073c31b82a9121e0b6c16e8de71db2174423287fb018e065c0da872b09123b3a3fdc1cf039a0bf476c8ed505e2005400e8c8b1c6e04cc51586210c221fea487c2f705f60a2c198800b121d2ac617b82fd0c712a961a1827106ed241625c85e08c6b101c31a40b5811e10ac05a8904954729ec38f8ff68c2b18541e74a9b8956253a54ac4fb0956148c2ac4a89898a0eca542c4c302e52a0e1bc8be8838309940e04713839e1c4a384c0110e1113b601184ec8343070c0d04a818ef62e9a53fc40307a129f612183768ef31de43034a7784f61e5a539c5cb0e4929c61ff83aa93eb07dc4fa46ff87fe0f441e684fd0dfe139c2178637161929b61288405043616441e682770f4529a61ff83ae8eb313143ac44f3803e13ca12ac02704a90a06010828094af073c0e680f11c6d295607a8e9e8e9303d4747469d8d3a19743a4496d8ade25b237fc3c90dfe139a51fc4c51e7d28f62348b4a94733e347d685c49457073c0e68ed29453073c0e68e7e944709e40754a0181e237424fdc06b1b5127de0cc816692cb088404841d592ca07524f7c0f11c95279e32e86c90b892786035819913c219521d9c06b03320ecc32a49e581e23922445c0f11b911d263a4870101460012408c0f51bb10576417888b02ba054c4548b231021278634c811493bf) (ReplayFast.packedGroup 6 0x12ac282855884830d1409581b2847b005c092423985e60a3211bce9b147e3cd2042c431010a142c1f242358a1a189a115c18f032a0c5c5624225863a0652100c37b0cad07a6168897112c618c20e6c11f0019070e27d85270ab1070603589f6833f093c53e40838b160f42000c19f0106000425f82fd0c1a18c42c583d103d1067e1258631010700043f081cd033e020c0e18217044a1dcc7d282f704020702112c1cd0002067c0e18217097e03e422885cb01060acc15882af054a035c25587e1040213ac112852b06ee0bc45328218842f3a0c77984c51dd10796397846b1dc9070e0f282170456020c0e787e10c720acc0e1828a8457020c00084bf1742089c12590170b1d089e11f8225959a163a10bc001097e29fa0f2c1e50016020c14286648403092c04141e5951a020a0e7c2f71555070e12581c183d61c0c10d4083833e000425f87e1039a073c5148ed9098a3b340418ece833f03d417d8001097e05e40e681cf043a130c1e78a8d1d99064e23080d682bb3c4478d84c51d21035e07c844e810703e430a403f8e762a6a000c03f01060bec17e815d03ca02dc07c82f7038206dc0cf81cd039e360476c8a2905e20b9c3f08001072e064c0e1824306ee0a9c14580d705b20b6c00b8129191611ec76683cd15760f6468380e50f69070e22a85928327073c0e68ed71c6e066441e81c305360ae416b819283870a2c41485bd0b7220cc41b82dd14cd000607c87e1039a00040e7855d03fe38dc0cc81670d661e7c2ff86290b1a165413883770552070c14541ff81f208020f2c08305f605740e0819f039a073c6c082fd1db228a4173803f07ce07a40ff8e3703ca0ffc76b8401042e11942448fc71d9d085e0cf81cd039e07fc71b803f01060b9c0ae82fb14520bf476c81c11b0207a40f28ed704760a4415a855d0ba6174431485d50bfe3b543ca86db145618442d7420f856a174a100ca6109120ad411d8b3517a604a20ffc03f01060b9c17d82fd02ba067c0e081e907920bdc0db81cd039e3604514819910563b642ae800102ce1acc3cf85fd09ee0f9c50f85ff066e1ab433e80ad083a3e445de8bb907fe10041ce820f08de119c80f41e9839a073c76641e587ce1f840e68001039e0ffc1fa8401142a3b3c263855903ca38dc0cc8361041d079607c847b08be11320e0c251033e07042ca808305f6067c0e08a290b0a164205bc0b7065907060e681cf0381070e16e85ce83831014766419f833e020c17b803f0fc20e5c12582b303d607c40058aa905b20a2a0cfc24b09d6163c2148acd202d064e34b8199107a16dc41b415d807e149c2928541161903660128774810700fc10f8083127a2a3406c80f1049e090c3f0815d06ee218c146415d807e087c041893d151a067c06c80f10bce07340e782a71f4a0a1c7678ed5171a0b6c51481291bce036c291845702b903660e681cf1b02064c12780d9043906d67d28bf10ed503663f080d90519064e0e681cf1c6e064c76a419f843e07340e78a8d0fc23b640cf80f10e0e0a341a182d1007a25c20cfc1cd039e2a3476a8a8d007e087c041893d039a073c6c081cd039e38dc3f08243049e064c147828d05a20ae41bb8633063e2d720c9c1cd039e002c07c80f51bce3b3c22b81cf039a3b3c5148199105e13ec231853f09561394534883308d610020a2c32317b9048674486111d15036e27d859d08c503663e5828e81af0a9c16d8124810724f404140cd892a124c25683aa816f139c27e83cc8107087c1a4803f0a521f844ad821d171a00f4309403f807e094405b808304fe21fc17b82f1007e025c3f080cd056a0aa41bb821b04ae1f840e681cf154e09d413b884d0faa22dc16287af084607fc06d82c90db1033643a80b7010609fc43f82f705e2033401f80970fc207340e78ed70436035c1bb82b904ea111409085df1162152c31b40d7839a073c15d82a705ae0b541698e3711721fd4426825904721b8c33486eb03fe080409985d7052d0336279803e816f00fc27981cf039a02dc3b98ecf007e03343188ed90c260cc41448a291c6e0b9c06b85b508da22c404b81cd0002073c21c872b092a065c3c4840b018d035e44380cd10ea0cbc05b887f057a073c06c82a2819b094401f40b7910e00fc0e681cf028a09245dc8bbd019a22347d283271d9e035c16c80b71099035e0a2803f0fc2218c12040b7839a073c01f8249177a0a4416d87f51daa379c22b8a33087e0c1c39381c10d1a1f5408380b7144e20d40a98a28819b00fc3f082f105fa035c1a7821505760b6c16c88610fea2134066825f0385051601f814505b21f8410f82f7155105164438875065e025c0e681cf109a096415f82350dc619a437781ff0542064c0a282db033d0516084802b039a073c0a2819f9bce04cc3fa4193803e07a206cc6f10dca00fc04b81cf04a208f443a40d7807e0cbc1288874819b0bdc17d81cf042e0a8441a8109021e06d429788b0810724f401fc193039a073c01f824b1b0100fe01f824b032500fe066819301b21f84041883501ae221c01f8377033e0a3c17d8af112b61f144588533117e229419985bd05da147c33387b2833f03d407881b0807f0bc406b8ac1102e0874178888d06c6221c0e681cf177a2ee4066803f03261f8401e822b10fe0a1c683829502fe277206bc0cd01b21f840e681cf155e)) (q (ReplayFast.packedGroup 6 0x130c094828f1802007423282fd166e305403581f8837703c40128fb2830301ac29f405b80a20604009805a8303014407881811f922b720c0c0f1152e072c0e281c9022e009409384650302026457a8709037507e626285f483772a5c56a8ae30bea12fc26282a3009d02660e281c901e20094093811703960afc222839f01322dac2858215071a16720c0c0f120a1016e078800d034e009456e405188ce016c0e281c900a20a6c094846507360cdc38a405b838a072407880510536049400e850d0aa615145bc8007047a2b2c2768b33025211941cd870b1f5a1dcc148867f130618fc59840518c8a13b40288be30a1a2fcc233855306da072c0e28669166601ac19b850f0e2a11941cc842107ce2f7c1e6837d17de178c5f385d71191014602d864506f203c40e281c900a21194093801d03022cf42ef893106623e343b18b40830307240e280f100a21194093805b0056119c28683930aa6155c21187150732060432a83c716ca07ec2de418187d214640e481c50a8a072c0dd835f068a1b4c7c481e1045e08c411980a9014207e431884f7119e18e40c18181093e23e431e85e8884701ac28b405180b601440fa84230cae2cc202dc6450a1a0e4c28f867d01e213b40e281c900b62b2c56d801d16fa108a02dc0f109da07140e48017024e119402d800f0cfe19a4599467f952e108c57a850e80b707240e280f1002e049c23284ed1f36016c599451f81e2154c2a281c50392123c28f8ae28cfb03c40e281c90cae11940bb81270842005c56784ed15b6119c03583790cfa2b1c14a817f0da62a0c7c480a1045e13da33ec1cb038e0e24047465787361c5419b846789da03c454b81c503922e6c32b8ad5002e08f4093829b08ca119a32bc645152e2e9407881cb038a071c1b381c90cae1194094812708420a6c00e8b2d0cfa1b4c7f0839907ce2e8c1e68ad906fa2ed41018b01175a18845d780cb0c22244233ec4ed152e19fc5cd46578cae2a5c276867d173519fe3b18ba88caf2a5c2768b9b08462cb41cd870b1f5a19ac3228ba501e207140e4829b0ee6049414880070d3a2c0406586570071108e07881c503920074211829b02491916286839301e213b454b85530a8a07140e48439091e2de4093829b002e19145cd8ad5176211a433ec0510caf07d45cc4645839207140788553072615142868439091e049c00e8b7905360de4276867d0cfe11a43228bf300d60cc47c687630cad19fe0e481c501e2154c1c985450a1a10e42478127003a2de414d84ed07361c4438a872d0f0a197434582fd0c621c141178f8917e519f60e481c501e2154c1c985450a1a10e42478127002e2de414d84ed15b62bbc23487990e221c54396865d16963e247fc8af28a1b03c454b81c5039216d415a8129047a0a3c23282fd0cfa1c44396867f15aa14345a58af28cff07140ff80f10cfa1c54261801d152e0db41b3837106be19fc3d6833716791aa60fa81d68cff07140ff81c9056a04a423280f1051e0bf433e87110e5a19fc3858fad1f221c54261801d000e08ec1488379152e1a2c34e8af506611a7654b8983173218fe110863e8d172d2c19b8b488cff13b454b8b9b17c62d2c5fb467d838a0ad40e48765025119a60e581c504a21112333cb9f0cb32d6c0bf8b0a8cab0db41b880231f750a8632a82a117cd195e6028c3f08d230aa2afcbdb0abe2b6a32ac1f503f62f22327c6b11f7d19367d8868d065d19165a28469166d18fe0fa81d28beb0dec2fa4637852a27c2211c01d039607142228423018118567c882c48beb14fc22045c19f7e1abc19445bd8396071447d809f138d16e60e581c9121a25440168a16883b072c0e4841c8b6f02642cec1cb038e24044d1890b00e228d22cdc1c5038e05d2287c3790a1d16161c5844e8abf0ed45f340af815e1b3c0ef455d85ce25b22aac9eb066114fe00287308a73072c0e380cb02fe238a29ac98701fa252202dc1cb0392016c02e81f307620142233c1cb03920044233805a8a3f005c093450f800a2582286caef09122b8a285c0090a8a07140e3854d009e05cc27244c3838a072426144f7839607140e388e101522372275c46b08e230c2261c2b5024911be2a9836d0396071c2ab8371039208441e38add11ce2494016897a88cf0db40e58371039207cc1088aa100a111562e087850619108e1178a0c883b005c02e4419839607142058b0e88030dec60d43f186f22ff21ecc2950d8d00060008a368403000410043bb80021a721d9c0010be9078e00081e2874300044f0438180021bf21b0c001176d0d3e0008f9e868b0004322433780022742175c00105d5035600080d4866b000432c4333800214e2198c0010c9d0cbe000864c865300047d3432780021952187c0010cfd0c360008fae85e700043a642ed80021d42164c0010abd0b16000874e800b0004002406580020192161c0010d6d0b0600083a0857f072c0e28b74857b00041d942bb85fa013a151c2fd15e50a860fe81fb17750a5e0008a88852b000432b4289804e29c2143c4bf05ce013a13ac025114106a616f81a884e312dc0a34267876a15b43af839a84cb0acc4bc878e84c7143c0f581ed0566009c24b42618c42189c264850501ad097637a875c84b7009c12281ed04f6164212cc58f080e18e212bc2db0ee5092625884b7089903b613c80ec848f) (ReplayFast.packedGroup 6 0x1440e581c703c2014405f8b87005a01a45c281ab16ed00b654b805103f22d3409f8b29034200b4229864d16ed06ae07b84dd0b350686028837917022dac5c2413f80a22d340e98097034200b42298051169a071c09f8afd152e2ddc7d8817f0d22201c193413f80a2071c0e58203170900b602880bf170e2d3409f802c8343014459481cb038e019c0f0413f838e1dac3b9842101ae11d409f81a10b5204042d589be8343071c0e4894b0b4a14d209fc3670a9a1804311402d80a22d340fc81c9128e07144e9887d0376068405f8b870ed61dcc21080d7157a11d44988a4d1492148419c82cf095206ac35e86a3027e00b41978fad141e2dea0fcc05103a62d320ddc1bb00a202fc5c38b4d039607140e3820315fa07e40bf8b7701ee13740ba41f980a207240e58b4d0342032c56987091702019c05f8b87038a071c4b4809f0586119421040bf80a22d342a981cb038e15341bd843908ae118c05f81a10376080c57e8067065e3eb40fc81d3130907e602881c70396080c57e80710d762dea0f0cafd040606ea0d0c1cb038e072448188eb01f6235a05fc54d0aa610e42318051169a115c59480bf03762dac1b8835f06da01441b3895515a6154c0e3855703922e041e383b5134a290407d8952817f0144594854d0aa610e42318b4d08ae0db40e5836706e20d7c0e48709002200544ce899116ee0054028836d0aa617940158ac30396071454780bf0b1206840e9c29316f506860e581c5038e07244c289d31206251c5228a49148e060c28e849f059e06820dec1cb038e0d9c1b88203045906ee0288b8482ef0a544f141518aa6155c1e3413b87ce0b0a091c2fd051d045e17e8fa4813301445bb8471176101ee0e581c51405016e23589b880a3016c0788a970a8a07142a681c900a20ad40ff8275025208f41478ae315ba119456a82fd09ce2bcc26281bb1f8d014604c805b00a2048c09d82fd0e0e0a6c078828d052225c43188221045e25fc56b405180a20ec403d837b06f2016c56e811715c5048e02d8051076203c40e281c9024605dc0948127083a0a6c00e8af3159606f40a88ace837b01441d88177083a016c0e481c501e2049c00e8acb004a2b745778a9715aa072c2ef851f098a285423489f3013e24520a8c05b152e01441d8841d15aa01ac04c85450a9a12fc27482950da63e24117821f05ce2c1c2e08ac68247016c54b85530a8a11940a88007004a007400b812315ba123c5658ad50ee63e94035829105ce2b3c0de8ac713062b5c110834e837b2b2c03585c1058612fc0ddc3e707a22b820a8c099038a072407881250536016c54b81cb02762b545798151052a1b4c7c4822f017e2bac565856f13a9054602d8a9715aa01ac5708b6d159504ee02883b100f504e67d68a0e81a301a414a409980b601441d884ed15b601ee008841c80b701442768a970a8a072c0e281c70a9a072402d8b9b00f600c401988cd119e05540a98a9f11b6234404c8b0880f701441b884ed06da00ac104813b152e016c5cd8bbb03962d5c54f8b0901a200bc07d87c100f60f7a068c051027613b454b8b9b0a8a072c0e281c70a9a0724496815502a6250449d809985fa080c274405b80b6014454b8099173e0ed45d44099952e01441d8802514e22e8a02dc02b00a203c40e281c900b6045c01281250536026409c813b01a200bc49687e502a2155209dc1cb038e072446f802f123904e6276836d06e20822068c05b022e02640e281c901e20094092829b005613b41b681cb06e2034410488f081a32a5c2a281cb0a9a05440aa815303c21b4c14a87c901a21f5a04cc051152e15140e581c5038e15340e4803100662334467815502a6236c06888d080b7016c0288bc1076a2f2202dc02b00a213b41b681c706e207240fa820900b624c403d802f123a055c4a0407b9262072c0e388df02ae23f202dc05103ea0dc4276836d005608240e5807b005e1f0402d407b83921f9402dc29501e2154c2a281c503921b1c36981e103be0a6c117821b0442074c148823b0ee62de2028c0f109da2a5c0e281c90376014408b8025024e119402d807b15ea2cf45968b330e261cc42fa8b4b097e0aec5a4407b80a2009407880990019016e0e281c901e20144012812708ca045c0dd84ed152e025c57a805b17362e945a787130e6210f422b8bae80b706ec54b809715ea07240e280f100a200940938465022e016c5b185f5097e131402782fd16e5016e0dd8a97012e2bd40e281c901e2014401281250536049c232811709da0db41b3837106be016c4638b09040217d43698f89098a08bc3188b2080b7016c0e281c901e2009409281270986045c54b85450396071c2a680cb02fe1ee446e88cd11ce0cbc09c813b073e19ac33988e9007201e403d841304be0f4c1e684e5009e23b4558827f09e223bc29c8309037901460dd805b005601442768a9716162e7c5ad817f08dd06ee02d805101e213b454b81bb173e2f6c5e081f503f208cc009800d003a2cdc03582a30396071c5e080f1001a260c09182210ee60a4410183f1069d0a8e04b805b0396071c0288bc109da2f6c0fa837106da00ac10481770bbe1084047861d06fa16f42dc423389da2f6c54b8b9f01e2154c2a281c5039230042478b79024e0a6c00e81e1166e1b4c118c06b040107e654b8b9f01e207140e482b503fe))))) (q (q (q (ReplayFast.packedGroup 6 0x154c0288545092e15342738c31027e0f44262806e80ff071c0e5820300fe04b4044855300a215140888497005a07140e381c90cce1f7c400810d102904b60968111038e072c101807f161601a414a8111013201fc60a81e1181501fe016812d08e204ec16183e706f20a540e381cb040602641e883cd097e0f4c0a880990a9a0d9c31183290cea0a54044855300a215140888497038e06245b98c4d02fe01fc4d885750591062604c854d06ce188c14a818903c22da20c4c54506be022404c86390aa601440888497038e05fc2e089b30bda26c20a8cb2103c22c5a09dc1c70396080c04c80890aa601442a28111092e24c403481510bbe2c42096c1c70396080c0fc8111173e0de404c8bb5052a07845d64099811204440e581c70376080c0e9812d173e02640c4813b13f106260dd8089025a04445cf809906f2071c0e5820303a62e940a0c005137104b61a881c7039606ec10181d30112154c02885450222125c01681c5050e066414b812d0282196440041418112154c02885450222125c0dd81c70396080c0e98287052e06f4096c02d0332179c0e281c906f20cdc238818906621cc4161850f074224cc18183e7053a27e41e884bf057a05040bf80fd087a04b20a0c305038a072c47a81c9126600bc253802d02821a7c7fa82ee852f071c0e581bb0406074c044811118220de41044287805a071c0e581bb0406074c0448111166e2d141bc8471000a0b0c1f389f913722cf20ddc1bb00260d4459d8089184a04441f88ba300d60cc418183610e2a15142ab840f0112154c028849717fa00b40e581c503920ab423882b7053e23644ab83b117be00bc570801900b9082658f8b4516de05fc0c441bb8376074c104845302222ff4044802d09d604441f883270e5a10f460d420984120aea142c02d09d6143a104c11107e202242a980510a8a125c01685570a9a24c480e800906160ec41a881bd06623e4415b8c24837b04445cf866703122cda088c1c903961c2404480510aa615141b68371050a124c0de8209050e0a5c088802c837b07240e5870906e206f2143c54500a2154c24981c903961c241b6837106be0ae41048287052f0a845738ad703ee2b6a143c02d038a07243234111850e04440879000850f00b40e281c9127e042c4e4428586da0d9c14c81c903961c24044805106da0dc41af8773057206f6013824b135506ee1b6836705321902044c55306da0d9c04481bd050a12142ef82990ed6180c0dd4285811206f414285570f250a1612f855706a2239212fc4db0467035c1c483ce837b022402885530a8a155c0de8633050e2c320e9c35115e906f604485450a9a139415d41ab8c2a135a0a8c02d08d6072c0e3820307a22c841f384c51f8d04b61b681cb038e0d9c1b8835f1836080c4634089805a0db40e581c706ce072404480070016234c0968203037a06ac0a88299097e1dac145878f05ce0a6c10d822f03a61c24119801506fe0e0c1e6844d07ce119412f871b166e1a5c5cf425f805a2e6c50f8b3283a70db41b3829906e20d7c15182bf04be2e6c5f58bbb17de2d64111829312861aaa0d5c12d037a0224005800700a215141b683670a9a139c09f83d106fe086c11980bb05320a2c15983ff005104b62a2854d09d20544200812c82a30224469800b000e0db40e581c706ce035c2ef829907120e0c242828b0f1e023c603823305360a8c15f859d04be157a096c5450a9a13a4027808911a6002c003855306da179402881cb038a0d9c1b8835f03562a740108f9b133a05442e8829b04fe0944231821b072208841e9812d179a2f5c06a8bd0825b0d9c2a6862706da071c1b8835f039204b44fa8beb17de2fdc5498b58825b071c0e48c3b15ce2d94150812c835715142a684e9009e0b9c0d540898aa60db42f280510a8a074c02782e7011203e414285d10922106437f84010355022614b8013130602242e3429786da0dc41b3829905160acc105829b06be00b40e581c703920a5c38482a3057e097c5dd8bef16b22b6c54f82930266248212fc3670a9a189c1b681c706e20d7c12f8bcd17322f5c5e88b550ade01a4308817f103a0cd215fc36d06e2082c1b3854d0c4e071c61d8c3718862ea45738b650c220a840bf897c84bf0db41b38299005a07244fa81f70446097c5b48c4702660a4c49b42a386da0dc41058367053200b40e482be852f0d9c1b8836d05320a2c159820b0536074c5b88151052e0a8a15fcaf9162a2c245828b1b158e0a4c0fb8133126d0a8e151813f071a0032151c54d0aa6118c1b6837104162dc41b3822d0aae100418583e50b6e086c03d855f045e2bd431b429781ae0e3c00641d3805a15141b681cb038e0d9c2a684e909ce080c0de80f905320a2c3c7829b001a086c008838d071e0e1c2db822f079a11341f383ff08ca157c38d8b0b0cce2b745ad813303a50a1e55183ff0921097e563822315d508f600485848467072c0e4806311a601720fccb6d15e901be016846b0396071c1e485f5135e01bc48a41e18ade0b220e9c1cb038e07240e9891f00ea23320c4c02d064e1ac40c441d3838e072449381cb0392251403888d4831306640b08287031106ee2f285cc83572e8c59d81a1983600b414b8c26831306645ea8328827f15142a68188805b01440168b90817f05fc3dc402d86da00b41b38298805b) (q (ReplayFast.packedGroup 6 0x60600589ff08ca072c00481cd0676182431f81811e2d18fe22b82930eaa18f439381f30d1a26dc069418181ea002c0e58009039a06043118ea90eaa3ee44f1418186f618fc7b18dab03021d5231fc37b03ee15c44f182951f7201ac0ab8b4b1b8518261bd8e111bf2355430486508c7b283c39087548c4f0f8c1c845e380d2178a06fc0371b42329406f8d268c47002c331432587b61d1a11ac3250469186621483cc8c1f115c06484bf0e7a16cc786860f0c2224d4787461595162adc0d9460980d605da300c1f702ad019600280650e620f9c51d80c88bd3002c0e541578526283c36386931f72115c064810702ae08022f1c223069d057e3a986330ef2057a2e3c4c702750d5e1da81fb0dbe0d5a2cfc4fd0b3e13a22e0c52b153116de2218462895314941b3844d0b6d0ade27d8b27056d128e0fe81d6827b128c09e441f81e212a20eec41f03b90dc628c8370839b00840e641e5821207922afc379061911d622b855e857f03dc23a42b7804e0ada151c2d9057d06b607882a281df03bc0d64051803601422aac40b0aa900fe07b803e86df03cc1b7436789660d9a18cc4ff063102660788098855713cc15540ab80ce02aa29ac6c715010ece1bc83b2886b10d402b8a22894b14d4104433b80160186332824b159207b4030833b043d077625281dc8b7b11f409d433f83121142167c529067e05c40db42bf84e6084a0d1c2bf03460b3a2dcc4fd0a4604ea2dbc4fd0a4a1ba22d5c485074d1676285859b89aa04ea165c78f05660b2a2c2c523092e151c2744117822e07a4320457580421ffa2afca090d75156607a82fb0571155e128821b0112030a2aac021075515362a0854c88b7009c0f642c786922ab20d1c1f503fa37f209ec0ff058e116c0d1813c8aa7179416bc2d7051515362018b0c841709ec10542bf98ea0afc63645459daa32740fe8f288a7303cc01182b10a6f0b2c14545358a82153c248452f85261cf40fb82830ef90fee1fd8021077a0ea2290c3d70275147e0fb89e88a3b12d4260876f051514461bd82f283570dec0d5450f8ee60b2e1658fa48a1b1344119433d86f20b22074c3f301d10b2e16581f116a20cf2285c451089e13de23f84ed88c204ea211c4230e7913ae03485c087ef023c5378090862f0fdc1e6411b82361ae418b8194866312fc1754303806e003215dc407057502e621580b882270cc4181811289b7094c392834703e1135e15985d0898714a44ad44b980d20de42e044b7875e2eac29284fb164e04ea254c48d056a17444c0827488e7196c39b8472894f15bc186879d12d9127e17e82b9851a0ae4147449d889e11342638479027511d626e83dd07ae0f6c22f813b02ea14cc3d3417582f605d418b8ae8817302e447b446f8bae270416242b985a2087c15c821c881f103c0ef40e584f20392233c63316ce2c342d087a284bb175c3d2825d0ad905e60ba836d02f111162c8834b0b1910f601283aa807f137401f845088471b6c179441d8832398c2438f3c883312142448e528827092c5398664807f137401f844e881f028401c440987ba0f3a200c5250016001c30e8391084e103c22684c702a10fc607882a3165e07fa137c26f0fa10fa613d82d302590f9621a804101d50d46256839f06a10ee600d83c1075505160a2862086970d2c31c437787220024227433b867606f20eec561077207721b8c39507dd0b8e17184bd1ffd0db619f81b882372e4c08d43678a0610b409d40898862022219ec313067a04b21afc45f02750d4621383c686530de430a8798861301a44f643058972109c09d42cf9bce07ec6f742bf83ee31ba15dc3f90275090612081b685730d0c01e42b791362eac292813a80df12dc03741ad803a06b409342a383fe122404c81710bbd0a860128996853b14a429785de840f3e247f28114840b0814103812c852f11344cd8450833f12ac247402d805a067a123c02d048d0a1e0168aa4807f00b401f4285805a253a0f4c02d03d108260168a9481b300b406c4203805a14420fcc02d0811074e0168618839700b43ba41c9805a2bda0e3c02d157507160168aa8838700b457641bd805a2a9a0ddc02d0a6d00f6016803c834300b43c34189805a1d6a0aac02d0c110546016849c828300b4381413f805a290a09dc02d0ab104b60168376822300b40e180fb8ba61c7c2e640e987ae0f3204cc2b5051d02260438bbe80ff03a432f8a6a80f7049c037c2d5029901461e08996809f0de40a0402d952e04440378bfd00de2e8c2a2854d013201bc27480890aa601440888497009e177c01684eb05ce0fc40d0807f00de04441f885450a9a026427480890aa6014424b835f009e177c17381a1005a13ac1b681cb038a071c0e48b3b153a0ae403d8929131901ee037811107e215142a6809909d202242a98051092e0d7c02785df05ce068459d807b002a072c0e28a9d17be0db415c802d09d607240ab8155050a275c49988f5005e0a7c577407f86be02642a2854d00de13a402780890aa601440888497005a0db40e581c5038e07244ac89f3135e042c53182b904fe2a7452780fb164901be04481c70396080c03f8b1f176201bc5b7817f00d20444608837904120ca4357855300a2151424b836d038a0d7c54e82b90bbe3e9425f82e702c901be04481c70396080c03f8b1f022230445d88099189e) (ReplayFast.packedGroup 6 0x23cc06581fb0c2223fa222c5b907a1033e067836787fe0f3424885e907fe11141d3842d07a213441b3849d049f093c586444589220ffc242847f08ee0f442dc842f0889033e1ff80cf07a114560dd852d0a99093e1a586390b220d743d140cf819e145426c81090bd20a0417d821d043e093c0dc8a848a2b033c27e849109ce1396293854c892317a424f4473853e245c36885c288cf019c0358cd887d707ec2b5439587fe149c1e841af88de266422a40c782d2037420284fd0d0e031c0d784e6868f03c424f42f985f23e943b583470ee108ae01d822a862700ec2ac849f09cd012e025851484ff01ac664423f8b1e16442988638819b08fc0f680cd014b00ec17880a4847f006433282af054a00ec13f828d047e0bc4096427f8032199415282af04fe00f410e425b84b6344215bc027056d0a3e01d828d051e06d416883590531096e6a18313007635242ac8d01072a0dec12d8d3d1a6603a41408cd1165e06641f58d4b0bae20e42f0851d0e190fae0ac848507d31344263835f08410e561ca8cd10ab2340401d8d33093e0ae46a682e707d21564680831301b20af46794275856a09d21f4c4bf098a08cc69e439586260a04699437589460dd439f4313872a0c4c01d8d4906a633cc6948d4b08e2350c2eb8267120e3162133c1fd04cd0f6600c82ca872b0714189cd1d1a860c4c22e86cb1f5a07dc6a48a0f19cd0c4e6a18d1d1a920a6c01d828b051e07dc189829906d608b46738a0f0c5e1b0212dc37906f6096c69e4381807627f216dc03b05b509d601d82750932259a19dc1f7053e27a212dccf306de34a211cc0f904c20c7c11c425985f624f2122c12d04b609140f683e904b10716125803b056625bc145828f05b20bdc0e24331804240b2180c46913710b6e2428118849b156474442078076061a102c29b140e075a100c6c70da618920f1c3d90e85072e11d82b51805067600983e10721060625885b8818f00740634087810e1e2a0b7c2db0299055e28c8395093611ca08ac2d305b21dca073c43101cd03162568490811303740b48405127a094453a821b01120312066c2051341029610c81410519028e1bc80a3040e04545438699014e0c9a051c37901461c541ce80a9014a18da051c65d0a2e028c7c4408d8c66119c3c985490a820f343bb84e50602181c38e893880cb0acc4ed40558d061384344404597ea173a01dc03b00aa00dc02280f11c71011600581cb00760154022403b80aa023401d816f00c9023607c808d0ade019408480550016072c77980f5019900ee07a803b00aa055c7414177877e11dc1d6403b8076015407c81571dd1033606684070301055e2f480648077019400581cb00aa3bac02a8eef02ae0dec03280550016115c7668333061e119433883ad13fe0ec401d8c8c82af019412a80551b0a01540ab84571ddd044e0cc806b0266044a0abc0551dde053c21c805502ae085c5fc81e31de1055e035837b0a7e0322032c055006e3b6c01b805501ea03e476e806502ae00dc02a8ee31bd203e476e806506620f3a0abc055006e0dec74083dd1a1201a419a406580aa00dc6f48ee301f23b741bd80f51d020424046856f1dce3b6c4da86311b0608bc035806481bf11944ff8c8c811b015401b8ee10016072c7764055811a00dc06f83eb1c1203e47058e0706f6055c02a8d5319be13cc0348223070237da0abc08d006e037c1f5806b01f2381c1bd8e09067605dc6fb4103880604ea06fc0df033a023401b815702060cec7854103806e023407c8f4506f6278c0bb80d100d6040a0abc0df0526146c0ab833b011a00dc07c8f0503ee15c44f38201028a15bc308830f10a6190444141578a36037c0ce833b02ae07dc21c845706f60a4c04680370a6a1a541b08fb100aa093229ac7310efa183a28dc0df033a023401b80f906763d0c3008f08849b345c3008d2484033c142b88f4881bf00dc0468f4d033a03c407c8f4102ae115c1bd82931e96053c19d8f0703ea178c06f806b040214d20cec08d006e295407a8037011a3a8c12681f70339093607c8e9d052626ec31e82e5021e147c0cec33b0e91057e035851a82bb27fc232863e819b1e0c1d783ab077e208a046c00b03961e0c07880f501f2023431882fd15fe057c31a8181019a0eba046c14506760234106800b01ea00240e680f10c2a03e40e585450c1205740ce8f711d6609346da8f75196e18440cc81f513990676078820d01f203d44c789e31d4e27ec14a8821133e06646d4415d865a3c746ca819d13de05744c786448a8b0cec00481cd0016072c04680f101ea185407c85450c1a3d9c311864706f6188c4f3830f0bd601ac758460d8a8a0dec19d8009039a002c0e5808d01e203d430a80f90c1a188c32389e7061e15bc2f5806b1d55191e6c9806b13bd188e1bd832d041a05dc002815d0e6203240d18d5110221914445460d81ea002c0e58009039a3aa41bd860d000a01ac6d5460d898a1cc40648e108a8b002c0e580f901ea0cb47b68f63011a002c07a8009039a03c430a81cb0676188c10684c50c1a393c6cc85450c8b06644e5460d898a07dc4e58daf033239820c0c63105fa162c3bc860c811b002c07a8009039a03c430a81cb06760604046860901f203c41498f111eae267c30d8da903ee27ec0cc8177104e2084320c86305b20a62304c0f91eb5))) (q (q (ReplayFast.packedGroup 6 0x10d425088a70fba0c5c05082c710f5067e1bc8ca11e723cfc79d861108c209c430f819f1c0904de1bc8141090a3ce40468f3f090211e479d861108321224036802b034a110c230813b0c3e38140d4841107c20f0c45e87fd1146225c09b84f1076e150c1ea41a586f23ce479f8f3b0c2207cc2ad8a5d0076113c76d84bf11e622bc46585a903ae1b0c3cd85f90c52173c14d89e907b23c0a071c141054606940718247090611ec07983791e7a3ce40468f3f1e7618441b1813b06ca0be448284ff08b3082c79b4363878609b217cc461089d091e1bc8f3d1e72023479f8279095a125c79b853d120a091a071c477090e11fc1e083650276038c0d48708834b05041bc8ca105f20692151c14100560a8c1b181a586ca083401381a486cb004c2308626834b004c23b847f027606940ce436385460be61d182d380260862151c02b011a0de479f8f391e7a3cdc13c84ad078e152443882479e76187c1234279828209b61bc8f371e7a3ce40468f3f10e23cec30885d7119623cc30f85050a120dda123c6110417175c46541c98c3e3cec7028611033f04cc3fe414186f20dec79a819f078205047ae8f571eb202347af8f5b10e218442eb88cb0c420d941b18212833f0dec0a08f5d1eae3d640468f5f1eb621c430885d71196187c282862106c60be20a0c37906f63cd423e848b091a3d640468f5f1eb6184452e819f0282009c1d2801b004208446d4836504da09e4310887b0fba02844534141811a0de41bd8f35091a122c23e8a5d033e1e0c0a08493041505061bc837b1e6a1e0c062847d14ba3d640468f5f1eb618440a088c111961424310889f064615ec433414186f20dec79a8783018a0234246848b08fa29740cf8f591ebe3d6c3088e5b1eae307460c85d9048e14741cf83c1097632ac0e484530281072627781c905a618820e4c37b118a22bc45388830ffa1664151813310d611642bd900b11461afc0e48513117914761bd8f59011a3d7c7ad86111eae07cc77481d70d8a1bd42d9845305f223142b0889685f314243108b9d05a70d94109424786f20dec79a80c51eb202347af86110b52091c1698561118a141445542d3912e1414447424786f20dec79a848d1cb6122c1e084bb195605060a087f1048e1ff20cfc37b1eb23d7c7ad86111cb63d5c1bc8f3506b60dac1b182d305be188444487fd1196042c41d81b900421e5c4628561112e0f0465581418266383a046c08d17f2067c1bd82f91eb6015404680271c1e14740f98ee9141e1b1437a86c10dbe0a4c26d8f571eb23d7443885d70f4a15a40a088808a3b015404684e1804e2ae2249d01715fe09ec22d41418af205044334325802600441ff408d86f6067c17c808d1eba01547ad846510e20dec7ab85d71e223ba438c81f71cb62144012820d0022086601d800c811b023417c837b033e3c447ab8ee9064a08bc4e2879105fa0862192c9bd1415023617c8055064a0fe404643258a9e150417c8055092600943c142f980aa11dc243847f090a0c9417c813a8993132446088950aca2142264c4c91086158442744c98ace158c44942f985f20bf40da80270f050c9602a803b090a11fc2a484c9034214143028ab10c150c5e0f6809f04131f6c2d287dc83db20e42d2883a83a70ef400d8b9d084a1d120cfc52100a9031624585bc80ab045c1bd83791e6a3d0c7a28055002634947038edd044628b414986c70d660c5c06284bf09c23a740c7817f1f7e201c40182e70a39031618b819f0eed01561bc837b1dba0de41bd8f431e6a067c00181d30d8e19e41048d2504460c5c0f680550eee3a7429184a5018a14fa18bc37906f60c9479a41ed833e1ddc01d837906f63cd42708e9d0a463d0c0e986c10412349411186c70cf219b40018f4103da3ef465181fd062e12b429fc39107a6123e7ce8e06862f0de41bd8f350276145418b83911b3e0ec4461420986f20dec79a8a1b07ba1d1c0a8839103db12ac23141d386f20dec79a81d314360f741e7874702a20e442528209007618b47a0842b1946259439141d386f20dec7a281ed1e85067e1bd83790ab61194314852d0c66074c79a8f43033e3d147a3848f168612bc76e8f410bae16fc44a87810efe1bcc7d6853f07220f4c1ee892b1a4914fe1bc837b002607b66928a2d1c0d074e01d86330c520de423281d31e763cf479b88711db616fc3bf8fad0db638141bc8f370bae3ce41498a0f0d76128c3d281f303ee15e46508f03118200642c381ec8a3b0c6c28e453586f23a6c7028d23031e14c60bf88008a430dec067451d97ca087a28dc55b044607dc0ea451587b6148212bc199104905264918257029114066598cb1195a175c45687f901fa206c248c50101ad0e562eb81330ff101d63ef83950fd901ce6708d0b1a62346469b852f1a6901c603a807100e6216a03ac80d00ea200a1ffc37b1a5e32ac0658da887d7064c09d439580e61eda15bc46d0526115c51887548503113415b8450849f056424282b7089906ee1ff83d107fe0f3427283db07fe03a40dd813b074e11f424883ff050210bc12742898c961c5c1f5428189220ffc2c8858d072a0d2a067c367019d036626885c6819f0ffc1e683ff019e0e9c21683d10376149c58640cf819e12441ff828101b239b46b38e69143614547338cf105120eac725801b07a2039c63e820d1cd6) (ReplayFast.packedGroup 6 0x12f4043806286e7006426d87ba815b14840a883c907ba145413c837b06f23d046928f4307a602b46518edd02eb0dec1bc82230e461b1c33c8733080a367a056c52102a20f241ee83db0a2a09e41bd83791a4a004401d800d002e00540ba8e5480fb000c1bd8379019602b433d867300fa0c6e1118edc833b05fc70341759b3e381c0ba8e9d031e0672166c37b06f207dc0fe8f05120e328a163c7d90f9a15843ed40af819607d4057427988be00ec225425d875a17dc0058179036509560cc883a844b0de442988a7112e0fb47f6864882171ff4085888882a30f5c1ed803302a2071c1e841dd87ba03dc0ba41c39092214c42887e50b4a0c6a062c37f0065014e0fe8ee880670e24019822500760f4c0298ae5018a2e5c227837b1dd23d647ab8f111a5e146c1118597141606061178590818b08940298ae5006600ec046837b08ca0f8c06283ab087a006c0c0844f1dd23d5c7888f5d1eb6396c4c7870e8303148c27184770b71014e019803b06f60de479a844f04da11e42dc4033844a0f4c0f6808d07ba0f6c12a81c307a2137406c8181095e063c0ee83790066086c57f84c91dbe349c1118f4a80670de442e883f10be215c43387e7100610541668567006603f4029425587ba08941e98255088907561bd837903a909560f6837b06f212bc29081d59e86075476e422586f60de4112825504ba033c76e425d8a561454257825d07ba0f4c0f6837b019e07561bd83790ab634947a082230992165c3c881d510ae159c433425d86f60de40678f4284ab08941bd8f59011a3d7c774852b03da3d6c30882550276187c2578853112e232c2b38f5684ab0f4c1bd855b07c634bc111896b0526383a112c22509fa035a123cef31c7632347778deb02661ff43088eec844b14ac09d847708f2089413641dd86f2156c110879109923d3c7a58e091e9a3b7c30881dc844b0f2411941f9895613b20f6c13701d907262bb8864838711dc23f8515037a11fc23b851507e60e7c27b80d906ed06f607480d9079503b6070837b019e03b20d2c03b002600341d28a1a833f269c1ee801314360f3c0a884a5072103b6070837906f607cc76e8f4301da269c04680030ab23a744c5852b09ce0f3c1e983dd1a4a2e0c11186c70cf2123a076c37b06f203b40cf81bd1e0a008c0d241bd86f20dec0d4cd251e8607cc76e8b830d823e340ef822f04362b4422341a5811a104a0cfc2d30283008c00b820c826f03e4072c0e5057103b629080e081cb045417882f7037a070a070c14101c211dc23c84ad04f1038e0f6883081c3038c07081a904aa0832070c14101c211842a4853d0352039404683791e7e3ce465081a501da00ec2278f3b026e0f1c47986110719038607083790282038c0d4819f1ca63284072808d06f23ce40e48f3e833f11fc01081f90e8a04ea08dc3631cc103fe1bc819f1ca503860718141011a0de424380f3003a3cfc79c80e10886118479d861f1c0a18447d98d2302363a6c0c7824681c3038c00e814101e603842a48fb306f205042438f39011a3cfc0728f3b0c3e18443fe88af1c0a03f407f881d044a220a070c37903520504243808d1e7e042420e8483034a381479d83791e7207cc6918edb17061b1437a861105261e9479b405d802200541e180e100b906a600880e3026b00ec7cd40e585be12c40a6814103521224072805904d9039624381a881c7050412e8477090e0b1c27b81a901c61c2421583b881c709740a08477058e13dc1de848703520234230861f026a038c072835105460dcc105838d06c604cc438830b0ff2175c7b786111ed50e363fe802f112d082e0468cb5195e18446598871041632b21b9c7dd0f6e0d8c0998cb50c2232ba1b1ce5f0c2239921a8cdaf196234d418d80cb0f6d0c5e0e380d6841308243e942a39c2638646708c711aaa184415142c784ba0b1c0a083a314ee038c139835116fe0832163c13504ba0504071827301ca0b1c0a084870352001c01d808d071a0eac2278871041a23cc18b842909250c5e17c830b062e1fe43f585610fed0c5e18d8317112a1f6c44f88c1005e15dc65743178b4a0c5a18dce61196204cc70a431791561584447430b9ece3d843088f6285f31ff446587dd112e2314017856119590b1e01d8273072208345288ae5084a0c2a139c0110782074c01d839114a20c2a12ec135028207cc1bc8f3d04e60b1c79b82d91e7609b443885d70762016445687f904ba03fc70242d986f23ce404682d91e7d0b1e139837901c6348c6ce8f39011a3cfc65080e501960b1c3ee82d98c223cea163c7d3011a0de41b987b91c0a040407e87c70f6e0b6448c4273826a09ca151c0cb0fb909ce1bc8f39011a3cfc0a08f3b0c22118430f826d06f23cec79e890508b10776149896a826b038c0a0808d06f216d42428481091211e420c8f3f1e72348c1398461033e3cec09d861f1c0a06a4015861107861ff444b813503e60de42ad8a5d1db6232c1118b8303ba15fc361427386f2038c0a084851a463ce40468f3f08f23cec52e86110076113c76d88f30446232c457886b0b5209cc116831b1105091e0bf881c833b0664298413786f23ce479f8f3b0c221f7447980d681c70504046837901c61214240848908f2106479f8f391b3a3cec3088137033e06942a4861f0339069609d83c706c90676457819d06a2)) (q (ReplayFast.packedGroup 6 0x87c3c8854108520db41068175108d00ce3c1837b045e010c7ab8797092609ec13e80951dd2263c11480328087008420587450f1a405a019c3ff0f8100c6021808706f600c41bc8f3513fe00c4043837b1eae02841f180a900660834021808706f601bc0188379010a3cd2019c031010e0dec1f1804306f23cd403780331e22021650c889b080e04fa019c08706f60de40188f351956014c42783e3010a010c0378da9045203ac0198ee9016e20fc505808b045e02742c8821f1042101c167813f04b902de1148031010e0dec7ac801300de08842bc8739046a214a054c0a1010a08a480b40a1810e0dec0188cab1eae01bc07383ff0066028413d87a28067021c1bd8031006502861bf806f01ce00c404383ff0fb20dec7ab804306f23cd450c87cd0aca08343e040858086021c1bd837900623cd4212818c8087021c1bd837900623cd403781ed018a0f8421880951eae32ac1ff803380a61f02018c085006600c421680c502ad00c6018803300de021c0a981ed090a03141f0842f086202546d78d3510e23d8c65880cb058d00c6019808501ee01bc043803101c2244c07f81571432028422f81510a8210942178431075216ac05b861f14ba009402182f9047a0d8c08a821106ba06e407780a882af03dc07f842d06fa0efc2cd844a8063055c04280f7006203fc1778033010e153c212842d085e16ac2f084c91ec100c60198087011a12140628031085a10bc43884c90615055e019808702ae054c0468485018a10b4217887102c5054e0a9808482c713247b34157810a179c308803102a70e240504151810a03dc07f82ee814303dc22640318066021c24280a1018a1524216843103a6187c44b87dd0062082a050c033090e11dc24280870a060df427b861f085e10c404a887104e20be2019c08501ee021c1bc80a11e76054404681ed02a63ce479f861101ae29441be861f006622f44538411085e144c11288c482a3177c050c08700de0de46ce808509fa187426a84df1e7e3cec0a882ef08420f84218838b1e7223cc6918611114e1f7406580a1013e328443d87f31075054604383791e76021426f8f3f03da071c79c88f3006618442178897118a214c2b28f36810b06d40b181b50bbe06d412a8151010e06a429484d3010e0de479f806f0c3a3cec74d8d9d17fe2fec1bd8e051e7223cc3088897116a229c41d8415013e06640ab87dd0306021440e41a989fa06a401d901c84ab0544043837907c2348c21884250a82152474d806f1b3a38140c7817f101e1ee404f80a10a6a256c40241b5810e01bc1bc81511b3a02340f681531e723cfc0da80330a9210c430f8f3b04f2184465087dd114e1d2c04f8017151620ea0dac37d062d05460a881b5085a03120dac06f010e06d40a88a8b090a07b404680330a9210bc438861f099236ac7548e5d061609520a9c06f010e10942e0803282a3058c0a940ef865603bc2eb815081df03bc459432b995a04cc708431b9cc639742eb8e6082a7054c2128407075a06a4183c00b0899054e0b183a682a332cc0998e16815301bc3f787e302a602a43db81510fd108f603780871aaa317c6d58db11aca0e546d741b58d6a03cc24385f706fa12a4225418d885a0e9a037c06f084a03140c6840d084206a6281835e831b01bc043837b06f2102c79a40ef821a20e2037c08706f60de40378f35004203bc21680c5075d03be043837b06f23cd41d4808706f60de40778f3482e3062422440ff89fa140c22540ef8f060312060c1330fc901be18d818d035210b403783fb15ca15d40108331090e030c060823d069205c40da406f831a075404383070842244c03780ef01fd0c1e0c681a9010e0de40ea8ca1085a0c6c07c8a5104f30de40468f3f03da3ce479d861f0c220d1a0d4c1d501f2294413c82ef1f460cc4183418d83520c6c04b841107c210b40c6837100aa0caa1b8c31b031a10b41f08541082203e45288097010e13a411e844f06e23e8c00a80fe831b15041fd8021090e06321b8c0f914a2021c1bc8f3b1e720cac04681ed1e7e187c02f861119420d1e3ee8897006300c4429432b810e0de479c8d231e763a6c5ff8bfb01f229442ef859f0472063c702817f101e2054405881d0a32126c1b886170da90c6e21881a984f225347d18021002a0c1c210845f03510c1e043808d006603fc18b42ef8bbe108426a835e84f303e45288087142507560088a248353021c2ef8421031203fa0bac0a901421ef2037c0f908422f4c037828a82d703e415c416386fa10820a9c7e3013e1fba0a8c43111ed02de00d83a8810f0dec0678086815b117c06c4087810e054405683d707d20f42056c3dd06f60de47a18d25063615641bd83791d3a02b425f8f4307b60f74043815107a6156c0b185e7016e2c74293852902d6160c435883b0ece1a143ce881d02a617f20b5c37b06f23a7469280031c0e063c0bf8f9d103e19dc2f6864e82c70de41bd84bf1a4a000c2ad8f49068e0bf424f8e5502d6381c0bf8f9d101e205440486770cf21464358876902c6160c2c0832b03320c1c20b82ef0df20fba056c3d1010f100c29083c902a20f4c1bd837907ba145413c8f431a4a3d0476e81751946004409a85150a420dec1bc8151084a0f241ee827907a63d0c6928f41015a3b740ba8ca3078a004411183731e0a07dc0d481d5107e) (ReplayFast.packedGroup 6 0x8408f81cd081609442aa87831f66012c0614003816e016402382150a4201c41bc837b1e8603a41358d2500620f341e783e70a4a162458c8edd045a0d6419080ed1d3a000c004801102e6328c0cb80bd1b3e032c03e87dd0aee1f62001c03b07ce0164038852106f20dec0238d250066000c0068173017624243dd8d9f0046328c0578f0481db03a4290807106f20dec7a1805900620f342c480b704d6011c116832101da067469240ed8062203440c8577103903a602c80b704d6011c191822c81c30c8c3df83ce816f01c4290837906f6011c69280b700ee1cd4038852106f20dec02c80311e8603942c483cc80ef00c403b40b780b2011c0188b1907990166038852106f20dec7a180710a420de41bd80471a4a00cc018805910ee3b7411188550c321e4202cc031006621bc2bb80e110f5011e366807106f20dec2908031008e1a0c7a480b709b2133c09d8f431e8a187c02c861101d212cc25a88971196286c7a085890ac22312074c52100e20de41bd8047016e13647a180310d063d24267813b1e8a184402c861f00260e4450d8305095a162c7a088cb0b9a175c7a340598a4201c41bc837b1e863d240198f450c3e184443d404780620f3c038837906f61484009803102d2286c76e8f430a4a016401d800d1e820b340748589008e211442785770af6214c2a8883e808f011c0f3820c81d301c41bd83790a42367c74e80331082050472a81b304ad0166038837906f6148450d85251dba00c40b48013006600ec1c884fb1e82139c05982cd00b202e4511884080e3148403840bf893a134422740b380260fda042c3f5020501c601883cd00e210a42c48791043501c6042814500620f3c2638a1d079a0de4059821b043a257c0498b1901ca3a846948e0b00e202fa072c03101c603942bc857d1139039601888a30af62312049c013012502ce0428145006228741bc822101d23b846048f511eaa3a8470582930d761b1c36186b30f3600c41e784bf0066000c2ad80f901ca05ac1738215062a059c0b285fd0bfe21bc43b884110da0ce4188841b01660a6416e887881d300c4019816b042a21bc43d857710ed039e01f80e7015a0fdc21583cc81cf117c23082850bbd038e018886b0392216a070c3cf0632087a060cf131c223bac6568e5d03ea0302069c08700220ee41e0801b00be00ec2158095072101de03887cf0f7201dc3e1408b80760462040c0f9050101be0798fd280af12cc0454033806601bc02b80d3045e02040188169079a0f3c2008219079a0fd41e7852515a2086c10f800900261274116839704ee163a040c03101a605a4117837b06f2367c6518f451dba0f3410d8ad107ea038400980811a4a08b470380cb06d60a4c14c87c681c300c41e783cd0a4a0e441e385470625034e1178631006208bc1e683cf03220fd405680da810b00c4529405781a601bc01980570062031202bc03100ae0f3c1178191006213945ce84fb09ce01642a7846280b301541bc837b002200c47a2803b1dba2e747a0813b096a381c0068a7b0526005c00c8f471caa0cec7824057806205a41bd83791b3e0f141e1803b07063d0c7a280b709ca04ec27f84cf099a3d24308885301da015c02c804714ba090404240d380de00cc11781f3134200c41bd8379018a3c147a081f71db9031606280a8819f131c0c940c588be15ca054c3cd079e0fd406c406f806608bc1bc806f1db60de41bd8f35018a381423084531e763cdc14980a9019e283c36286f50e7a16cc2d88f3d0baa29ec79f86111e71033e1bc81f3019d02a61bc8f3b011a07b479c8f3f0c3e02a2067c1f713423c0a062c37906f63cd40188f3b1e6e2e7476d83c5078600ec79c844f089a06240f68f3f11e602a64d086111e0607dc429406f80660de41bd8f35045e00c4650806f1db63cdc0fe80a906ee00ec2268f391e7602340f68f3f11e6184442940a983fa0dec1bc8f3508a6381479d8293141e1b1c36286930dea204c39e85b11ca63cf420e85d50ba209a414d851f1e0501be019806f078e10cc213818080df0dec1bc8f3508be01bc045c4ad084101be1bd83791e6a117c01d844d08f209b2019c22f00620dec019806f014203141df80cf0152148450c8ee90116263c2aa85f70b1e132442582e31cb60d343f2810d1041033e1df801b164e2e72062c06f00660314067803b070e08bc8088590819f27fc0508a19041a132401d8bc30aa5031603780a1006607b406283c101a6126426440c5845e01bc01980a8816f00c41e740a983da116c04680a10a4200c41bd8f591e2232ac0fd884f108a15dc2bd8853107e0c8c31040a186f6033c7ab406f806608bc037803b070611341cf8590813b051c12381c3034607f4280408b81c22864106406f8062021c0378033045e00ec0458007072202541fc8590812b118427b833f0b3a0a5c1d3408b86de00ec018808700de0eb416d808d03da11fc438845b099239747898f6506161e0c2c7829f0a1604ec2e584ff1111021e22f83bf00760e44003895c80df03a40de80d907fa0faa019c06f006501ee03d812e810b082404e80e280df08bc10d821f04ee1e442d18541085216541d385ab0682023431c4043804e00942d190170a8210a42ca83a70b56023431c8341051d00ce117837b0a423d5c0218da90066009400d80270c7632ac78881fb0436)))) (q (q (q (ReplayFast.packedGroup 6 0x4aa006c04b1d06003475381c51d223ab4029829b1d5207dc22e86cb1f5a0152029c5df0842174c293863312e9007e2ef8421056a07fc7fb801e8097012c7578e830c3601647568ea7001a10842298ddd05263aa42f884a280973a0c7578e91001a3a9c21084531d5a014c754400d801a11940258e9b1d4e3a0c754805d00be0dd46408071802200ec510405f85221e3a02ece831d5211940258e9b1d5e3ab42eb82671902003400c805d055e033202ecea70ee60a4407c800d08ca012c74d8e831d520dd402cc907190100367418e911d5200340fb845d0d963eb47568055941e3772006c0031d4e01547578489090211e414d8e910ee61194754861b00963a6c74181f717ea3ab41488fa50b9e3aac02c844f1bba052422981f9071e283c00686c107be32047c88f8d00ba0e7450880a71aed016600182e7097e180c2538eb080ab11947548e9100963a6c7418ead0e32175c716826714be3202025cea7009602040258ea91d4e11942428ead00063abc013817701f214dc14d84551d561e0c2b7850b03123ac2025cea71d22012c4ff8e83041a3a9c0258ead1d5227fc64081fb0842177c1b7845308be12dc7168ddd028e001c0998293001a24da025c4871c5a3aa4756804b1d05014e2978ddc8097119424287191d5d00366ee8291001a38b440986910d8a1aa2006cead1bba3a9c30d800d003a0fc4757852f1d510126001846908a9010e1f38288807b00444a640338c6629ec25a80fa80630a7c051402f8482049a010c0030669007e14e89748007010c1bc80031e7200bc02183790006007c79f8117004100be02183790006012c79d401f803e010c1bc80031e76184470284530b661dec3be86930d92041c0be8edb00860de40018f3b1c0a00c40ec8a2d0442024c691401f804200bc06b801f00660c7c3df4033803e010c00183790042108479c802f1e7e00cc0248fa505a20d0c01e80e5050e0c7479d8e050b4e18443fe88af01fa2072019c04300060084210803305b221ea024c04300060de401084211e72035c291802f05f6085427480e50a922bfa00fc01f0042108406b80f90086000c146831905b2220a00fc04300060de401084211e72035c29180f9005e3cfc00f803306f60a443b9828d0632184c024858509d221cc43d8109023a13bc308813d0fd1012601080d7084203e4148828d06321dcc024804300060de476d81d11e7200bc00f861305e208542c280e3054e0a1a024c04300060de4010842101ae07b407c8edb006621040248291051a0c6416c88528093000c019837903ae1b047c6824b03be3c0a017c04300420154210401f805e07b4021800306f23ce40468f3f1e761844010804710a6007c0248f02809738141498eda8093010c00183791db607dc79b40478c3e23cc0c9401f80860de4001802f011a3cfc79c802108f21064240848903da0b2c3c7826504c60acc00c801f04c23cec4c489090c22042c41d402f804203e4010844d08be11440888021007611342a7804300060de479b802f07863284023804306f2000c7028f3b0066135c78181fb0c961b2c7d68a0f1db500be021800306f23cdc229854f1c0a3cec0198edb0526011c01781f3141e1b047c68a1109ae3c0a017c04300060de476d8033099210dc0178131020a1a3c3488f8d0d8a28442518f031942004400c805e805f000c1bc8063194207f43e08843005e1f92023c5e509820b5a021c0210086011c1de83f90b55011e0108043090a00c4043803b02b20444226404380620084043805905761ad40188021010e016415d8043075e0c1c0218383074d010e0188021010e000c02980d3028e0164046847f02760ef41fc8783007615545728007072216dc2f0861f018224bc02584c90c76168402184530062011c038822b0092024410a817a80e3000c018808f17ca01dc0394047811a187c001803105ea246c0c7835100e6082c1518133008d016601880030042014c06980870a7a1524230805900e2152c2058555011a121c48281470182027431083590c722c32038c0590062008423085490006014c069808700e2064c0c484cb09fe292c03a84c300de01ec06085e1013901ee24380f3004a01ea037c14d028e0b5403740758062000c010805301a6021c019884110e620140d1810101fa21b40b787e880e30164018802108c2000c02980d3010e00cc35a814700e221043f48873034603f4248880480e3008423085490a7a00c4043807102e20d2c58640718a7a02341a58549161901662708053804207b44ff80810419012e001831b0236232a023c03100e90086001837b06f23cd4010801107010086010820d00060dec1bc82031e690086001837b19560de479a802100a60282010c00306f60de479a8047004200cc42080b904961f0478880a1064a012c1ff404780060dec1bc8f35004200cc01883b91956011c0138f11014207ec02c8549077a0e9c774820d1eb2023450588450c3e15f4429405980b2086c3c8859080b300cc001837b06f23cd41dc8cab0042011c00380a1004e3c4432586d30cde07ec12180eb00960ffc01c87c1076207b41d3404b800600cc018837b012208845058ee8808f000c1bd83791e6a0ee46558da900660eac1d78783011a07b40508b0d00a614b4420884704de0d2c3e08a05013e0d34410402180060dec1bc8f350013) (ReplayFast.packedGroup 6 0x1314175404581320434022404d81223ee423586430355012602c80491bea15646eb84c51be20ae40378df2809302440508001009201341ee83cf097e15641758e8a809b156467b404980d602ba021c0431dea3b440248d8901ba12fc01f8e8701f20244359801d02d62e241738def1f7e343a024c03f01763a1a021c0431d9e00fc048804d191603e424f8048809b3f8401f8e7f076a0e641f38a1b01a2341a021c55900b2010c00881a7009201346c389b50cc101362ac805900923a1400881a71c7a3bec03581991dee157c04886b1009a00dc77c82b905ce07040b084bf079e10241e98d0d015602c2024c011034e03e40b582330cc20b9c25f8091013e1acc3ce808b009236446c6896d1b15012602481c11c82035c723408b9d1a04842fe40499d160704721404380b200740218d871b2205ac11982e7097e363406b8d8a808715640248c8f076a024404e80430141012602c816b04660b9c25f804901223f8404583b50149022e64a80d7192101260248233097e05ac173801d01163c0402a8c92809308cc25f816b05ce01640248e8c80873f8436b865d00860e62052c39b073211941f3842107120f32045c3f1019a390a040ce411d121314548405586ae023a028c01307c6062a024c1191d1500f62b78f66806701dc36387228037002400d402f9abe038c66a40279cca15bc72f40259a7215bc699401b8376006c6c28dab004e01646c9805103ee36c40128d65053e17ac02a40278f56006e0dd801b004e3bc40198050804f009c00d8eeb00b23bcc77780251c763bb414f856f00aa03940fd80de803706ec013805900a200f407c80591ede3dac2b78049196600bc00d403d804e01640288025007a399472e8e611cbe07dc2b780a10506372a01ec55903b6003414782e7024605442ef402786ce009c766811106ce14e401e8c8d1c760204232815f001a03bc6f5402786ce0e4c013811700a23c64040841d017a04fa013c027022e3c6c7898f171e2a175c308856f013e1bd42d782931bf1009e04580270a1e16d4052408b804e022a07dc03f1afd0256173816a80f715bc050401b80360f04139878302ee0252037c2e701ad0146028803b01f50146242836f01ee056422684cb09aa117c09d83bd02ad00be00d83c102ee0eac1b282ba804b121c0128ab7005d00ce2428032805f1ad4150802501e6121c028817700f600bc0378141029904fe2ac800c81171e0c01d808b027e0682019c033084105a633980a6817b009c040850f08ca0a6c05e408980ce0222070c38501c1039e00980e682cf06940cf41078076041a023c239008d04fe22f84f6826713740ee40b5800e02d200fc1ad003d044607c8027049e044203dc02500a205dc03d8533026504ee09d80f70996112c2838178826704fc2658192806b04cc01a41659a622e24656416380ee08020afc4df05fe08e43054157857616aa0a9c2e702a312fc066412388ca048a0a3c0150039022606583b503f620b4053401d81120074202855702d1051619e8fb91fc211a4340414186b606da064c6a7019104f619b8300825f032c1da8038825701a40358cce824f0a7c156410b821610fa092c06b00ed048e14f80bc823f01dc4f1410f821e283a08ec21303d5046e566823e8233035c74441138bae07f42b6403d804e00f2088c537014b0abc152802704962ae40528244816f0a4c05b410f8d92028207dc48502b2113422f80fb12e9043617385fa81f7149c07d410b8e5a028a083c2291352264c0964103844602da080c08f14720272001c003084503fe00181e281fb000c0af40ef8006044a076c00307bd03a600184f481cb000c22a40e3800613aa06bc003094d0356001846e81a7000c0f040d180060342000c0030001033600182bc8183000c1dd40bd80060e8205dc00313a902e60018360816f000c1a740b180060352057c0031765029e001832e8147000c19340a180060c3a04fc0030619027600182f28127000c176409180060b22047c003058900160018004811b000c058408780060b02022c23b056a0114107401f8912007a039c4690be9016603980588093000c18786c903ea0814024407d8006194a03bc003052901ce01d82fd03d20a3202fc29f00a901760fb805480b300ec091404983ea0152006c00d00920acc02e400d80ba3aa475780491d5a3a0c00682b11c5a0adc6ee404980ba01241708ead1d523abc2eb8e8300ba00340398e9b08d20164640801903de07cc02f404980923ac42b78eaa80eb0494578812a80cb0ed419440498006003402e804900ca3a6c756830d0e5a0d4c71687291bb90126741805d001a3abc7568ea90bae01d474d804900b20a6c64080190cc901d60018eaf1d063ab4754805d00ea0a6c0d7845503fa11944ff8c8080eb276c02e4073840601767568e911d063aa40fb800d00ba38b46ee863d05ca0a4c08789e880bb297c7418e91001a320402e8e2d1d523ab41aa865100e63a44755856f0ae23ac2039c00303ea0c3c02a86c90536281c251405d9d06320474881f500ba08ec148841f1d363aa425183b50d823e443368f8d14f23e8c1cc840f1aed0176741800d1d5e3a44754805d1c5a11b438c8eac80bf18f46ee405d94be3a446408eaf001a3a0c0fa8ddd1d5a115c1498a0f0c7a27a436285bb0f610166234826680ab000c352404b802e)) (q (ReplayFast.packedGroup 6 0x31a46608099195232ec033808b000a0a44180823b1989030e091801d024600ec5c48015802a09442028a5b0185049e1b48e12824700ec33081230ade32ba091c059196a048601d8660823b3cb41118d1e823728bc29d819081cf279c4f180e70141046603380c71b2d02b67898f1708ae02b208bc40309b20f42072c3d301c904560638032821f01647a740dd9e3e15bc79240c784a224f421d801d080a037406380151359017e23680c100be11cc39885f3088103de650862d1ca502ce2f785b2815b0a4c5188bec811f39447258e4d0ab238a42628dc91c9e15bc1754047808e35cc0338cf8808f01a413f4037815a023c01d84390ab20164536803704521b347d983dd079e011c059403785720b9c02c80f701221acc08780bb1996369c01b8d52821f33ec0008d7481ef028407b80bb0766279c0348cce81ef028436483b313ce3afc4ec80f6815b15640478a6d00c202844f38eb3017636d2047c08f1c0a3cdc79d81f7021d023e2ac800d0076023c050807d076602ec7c686c900d21714056411383ee3d2a088c2a905160b742e8405d83ee081402e40c587ba0312086c2930171018601d8060820703cc31640f7825633fa043c457010d00e61da8fe10cde00e2077c1470295039e00085dc81cb01a40b48fc081bf03dc26e82bf0895034e2b78cd4819337942b78de2817f3ae43808e2e817b131400640b98c2215bc0cd809c814b007405240b580ce01ac12d856f1a0902c6752856f1d4102be75d856f1d6902b60b28daa807b00f47b040ab80d20eca052cf390ade3cfa051c19105f608bc10e82210ead01ee00e89b51f3500b6016859280e3015405140518a920142029c4f3003100ce02980710066361a03ac23302d612fc2ae407180b2014c6c580531b1a353c6c8856f05d613142ac8d7080a7006402980711d9606ec766405380b201c401980751db6014c7798eef008a3bb4050809f0cba1e7403d822f040e32343258eea80f7064410f82170ab9014e03a8ef300a6034c77640758376006400f407180320e4c00f406180c202fc2a783d70151018622f83890151014e0008d0a8067006400d801e8033008c0e280188047071405540198032008c0308d848047006401180611dd1008e01980710032080c03d87a900a638ec078802305620ba40f781f104260b7c03a407b80e21ea41018109092a00640f28061001a085c196819913e606c41ad835d055e0292030c7a90406014a00cc1c500f6018400c40ab8f520182052c2530239026e119815302d5018609b806112ed01ee08b801880e708c40484061849621a40e782a5023604b2019c24b0321006601980190726071412587a900a606440068da90f5202e47af807b1eb100ce03881c500320e4c12587a906a6014c0c88495001a00cc6d883530f520cdc39887151966026c39f8b4b1f0500ce1a987a9006636ac62f8db31aca0ed43ac403388d2092c155806b00e60b0c26283e71cca2dfc0cc84f90f42273a00cc019040607143d480531b3900660e282030f520d4c125819100c20064564821f04420b9c0298237001a03340358e57006631e2029c24b043e0bdc564886900a608b4566822712e62dfa051c0f709ba1e9c50e840302660f6c0bc81b906b2065204dc46b08d2398a04ccc590ade316a027c46b009d00e601c809b0731022e033810281130ed408940878d263ee4064408192120bd202ac3dd1439014e00983dd143600ec7d98053079e287420080ad08560fda029c3dd143600ec4838fb300a60f3c05a816d1519014e1ee8a1b0076241c7d983cf016a14945914049800a0c02021c19117ca28ba01bc4c51f7d007e00f803700b23b9c2b78ee0806f00dc02180591de5010e01b8043003d011677980438ade3bb201bc01f006e016476c856f1da500de00f8043008a01646fa8059006e34540df83dd00261b3411483cf060615641fb804781b603ac1f28b9c806f016477e8559006e29b474682b91b220c240bf82e70112021c64a81991f92391a022c0430ade3bdc77f8df10ade115c126814f16561cb40228d11037e0f7450d86cd079e08a405983e701d600ec7e48080808b01a40514043808a00fc02c8e8d02d608cc17384bf0086345425c8df4808b15bc01f8e8902d608cc17384bf0086344425c8df0808703e40df83dd1f66286c0738400803f007c76d80591dce010c76e804500761444048809f0db63ee43ce80471dc63b8430884410bfa17e423282e70c520a342e682910baa16ba023c0591dce13142ac8e80808b010c6f48edf00b23b9c76e8ee51dc6144436d85d708ae16b43088ee0808700fc7408ecb0122034405d8d09037e360a00fc043003e3ba40238ef11bd6027c3ce80911f723bb477787291c76072c0228ef2808f02446f58fb917da3bba00fcecd1dd601247788deb1dda007c71d80910cde03e40c28c8d1dde011c02986611b09014e00f8e3b0122027c37a8fe1012e00046858559020e00345978117022a0aa40cc8ef30ee6014c308829108ca27342d785670735012676680911dd6015464680f9009236145c481d51a16034400640498d36156400680d1024e342c3158e3a808701240218de7013e1e740488fb90116051476b408b9daa3b4c3948e3703963b64022c61100890126021803b009101be26284b88093012402c8a6d0ab236446c68d4f1ae2) (ReplayFast.packedGroup 6 0x7dc4ca8559012235ec0688ccf018a36aa010cdbf000a00646cc81010065003e002800f1ad6014c0198d9900fa297c633400f83763694002809108d61a846d7400b800a364c02c8d9b1b2e024c3cd80751b31001e010800580b2002c002805300c500160058007000a00ac0dd801d00a6003c02189c30ade3b4c19b802301ba01847968f2f0ec202247934023800a001c029800f0ade002c769802b003a270c03581bb008604f40278f2f00be08ec14880e91e4d003e0a7800b000e0014015801d00a63cc46cd806b00ae009469080a7019605fc3398033044601e2005c007000a00ac02c800b0402009c011856f001e053c00e802501a20d1466a400f801e001c02c80050056033c01780c90f4e287400e808501be11ec038402f800e009c00780230ade002c030800503ea016401f8ec71d9201147604023800a001c0058027001e07d4011803d00c200bc7628ebd1d8601161ab86c1141d00f60118027000a001c0058201005603441a2801d000e0014015802519a100be0118027000a001c00582010cde07d402c802b003a00942ed8e23025e339a013c00f0036001c02c8027007e02c2013c00f00360164002802b014a177400580fd0401008e007803f000d003e0038059001e06ec0118f490ade3d0a011c0050016080403b800700b2003c0dd800500160804015801d0bba08c40588067004e15bc6948007022e0014015801d0045009e007800703760164002802b003a1774033800b040208c405881171a5a008e1ee805106260f3a007c00700b20014015801d001e053c011806b00d200940698cd0804b0074366822907ba004c0758740804700140b1800a801f001c002802b003a002c00780050016080403b81f5004615bc6be80391d79008e002807700b235fc01c8ec0801f028c002400b800e0014015801d0065001e02c8053001e001402281f50402001c117825103be17ac3658fad0e86088451781250019001e029800f000a01141008191001a034401282d300a6003c0938005008a086c1108191001a03fc03585eb040219bc015800700163e8c7d480a5004e061401e400f9e3615bc78a4005801e15bc00280591eda01640028053001e15bc78d80c30bd61564006806b0066049c14980ed03ee00f2007c00500a63c54061803300b217ac2ac800d00d6047c01e400580a6008c0028059005e016c06e800f0206017a007c059000a016c06e8023005e003c084807b138605ac119803f05ce12fc066804880b701640028439018e270c02d806b00c71564024405f9ca215bc726405b8872016400281bb0086008c017800f009e069c04740579bfe15bc70140499d3215bc74a402380a6008c0028059005e06ec02180491a3a3c7c08c804f14be3932024c059000a014c01180c7138615bc69080671e4a06ec02180330116013c02482911ca208ec79940439e1e15bc784402f80b2326c2b78c9e804708cc25f816b05ce00fc0028023018600b463f8c5501c631ba002c0c3005e015c002802d8a1a05ac119813705e2010c2a783f501520554218842f00c605241f88143156200b2021c23300fe010c06c400580ae030c002856f0066016402f82fb00b634f405780d113c63dc202dc0c3006600142b7805700b6017c17d806d13c6047c000806b1a0101b6061803303760014017856f00ae016c02f82fb00da016412d8f7f016a0004149845702161dec059406d8ade382c70e846700d9017e02d8057037600142b7802f00be382c6738e1d00ce01b60278dd114023f2202fc00500b2087410f80e100da088406180330ade08bc505805f1ee101b610f84bf0106056a02fc4751efd016e02b80c3037600142b7803300b217746688d5b00b6172402f821d043e08841178a0b1b79017e17382fb00de35f202dc16b046600fc17384bf097235f202bc057018a00ba02bc02f0c56015c01d810702ce044202bc06d005e18ac002856f0376030c02b856f0066016c2b781bb1cb23d4c089805e80b700cc04089e313ce046c1a2805b1c61020673780171f0101b6017862b018606ec002856f006601642e485dd1ad2016c4f38dbc80af39a47a180171ef1010e09b80f900ae0924031403188f60a9c094402f818606ec002856f006631946538cbd13c60d142ac8c84800b01640028cbf00b206ec0028ca9018631a401989e3068a15646444005800a030c01981bb005e047c0878011034e039a017c1bb018601640178da700d61564752402f800a030c0198059007600bc6e089e71f92016c6b7402f8ab20014061803300b201ac05a8ec10c56279c02d8e34800b030c01981bb00b200c40028f491b760d144f18f74800b00c400280c300b205ac11982e7097e038c0218233097e05ac1738033023e01ac062802e808737046a3809b020639ca018c0c300660164021803100da047c760406d818600cc0028059007e28bc11080b71ef9010e07d8dba8063016403385591d760314682401788e200c2002c059002e31dc0028e2101e63f22002c0170212001200bc0591baa030c6af801700863884038809b1bc9010e06180590066016c4f38e24802f06ec02c8e0c800b016463b8dd5002e0b4c674806d0872030c02c8033000a0264073806700d235fc08b8191008603d404040e780b2013c08f8e728133030c0dd80590066039c087400594be030c0dd80590066))) (q (q (ReplayFast.packedGroup 5 0xf463840278ab2000c0068029004e32c2014c029005e0d140688019008234d2014c01b007e15640068029006e001a014c01b007e000c76d8029008b009c6504029807e000c2ac80290019010e001805b13ce017474f403f82d60b9c11984bf0ab2000c02c801b14da006402e8ea51d46035c75040398006016c364865d0c4a00e4629400f9b4600646cf8047001d00e66438a2d190900c60018063009e00bc2ac8f7f1d7a0a4c043402d84623572014c04100ba0062005c0270007014c0058002803b010c35d400b807200fc018805304be00a4119816b002a12fc17380410c56002c022801c802b00540164031806200e402a80248063014c025801d00621e74029803904be00a401f80751d29012e029801d005e00c43ce80530072097c01480d100ea3472022c02f01ae1acc72681c11d2900e601c8053018e002c2ac800700d63a4a01dc03b01ed010601d8b888073014c01c8439018e156402240398076127c21c83dd1f66004c1e780358ab200941fb80db00820e42014c003005200e469040298052327c76c8e03006a012a014c03b030e3c3c5c4800b0c5a3944084805f193e3b640148e0280bf01b40628f24807301a40034035800606ec7878f2b005200d479281fd076a00e4799805f003900e604b83f0806b07f40308f3304760a4407681d700721b1a014c1bb007600d46908097005600a47d940359ca2019c06580a70cd600d40fe8f2a80db0134001406980ce01a400580ef1d3100f609c803c80cb0174010403780d2348a002c005006d018e002810080c30014032405f800a035202ec0050175015e00282ea8063001404f401d80063b54002801d1e42031c005855900e63a5a00ec03f046605ac00e8e97097e0b9c72780cd0062012e0df800a803b0074018c03f1d2e347c08e804b1c0100760b582f105ee08cc01f80f10c5a1b34114801d01b204b4597824900610136002804c80a300140a2404b809612fc07283ce80970254071400380063c440288f1480073b34789800500063c0c6fc8f17015a115c1498f1901420ccc34a86c908ca11ac08284a31c9227940988c97056a012a001cdf900060a4c78b40039e2e00147898df908ae05740018c971e320d5402b405b800a028202bc2751c91014676685591e2e00346fc800501f2006c78182931e26023404880a104460d143648d190016128c5c48c96809f00141d9404993f6001a005c00b1b2a01646cd80211b2e00cc6a8804788ae0432022c047000d010e7d6803d800a0272017c0050121009e002807c804700140554019800a008c00c800b006603e4010809d1f5a283c02e8d588047001400c800b0066) (ReplayFast.packedGroup 4 0x741108a2f001a017428b80871b51008600a8001002e00cc02c8021004a318463480470061009600a80030066016c4f38a5f004a36d2010c0030066000400b802114be009400280150006016c02e801d0cba0884517821b045e02fa012c29300b2014422b804d002639f405c8e768043000c02e801d044228bc0128038802f00540198021004e005c65c80510026330a00bc0150006297c0148e6b002e004c7bd402994be0144009804d1cf1009e01f800280230044005c02704b20054536805900163ba47778deb042e015a013c12114da323401b8cac803f01ac6d9401b802a377c0268dc48027000c0dd80048023002c0194001802a000408a8eda8003000c00080631c11003e1ee80128003009c00881350056003c00f802f00360002013c00f008a000a007c559004e29b4021800e802700541e78059002600d4169402794da01646d385590085007e00a80031dba007c0fb8f40803f005476e8e07007a3d1200dc00300b600ec6ce80c1000a3cf2000cd230002367200cc1bb1aa9005600c801514da00ca00ac01902d60b9c11984bf0ab2000c00f801500b6002c4f3801a803f0314012401b98ae31d40718c828033000c0ed801b003e000c013800b003200a40fb8cac8033000c0088135003200fe2ac805d001900de03180028053)) (q (ReplayFast.packedGroup 2 0x1600081bb027e000400480150091000600a8003001600cc0008011002e00bc00285590036003c00e8a5f002631ca00ec023002a338c0268cd6803731ac52f801a802700cc02880130059001600a8001005e3ee400180591c1e38642ac800d147a001470b4017802a00040018033002e0a4c010802f00b6) (ReplayFast.packedGroup 1 0x1000a156400481bb00b20034001801f000d000e00181bb017a0034004800b00ba0062005c05700c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27446 : (runProg 6 (evenMask 217) (s27446,get4 s27446 0) p27446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h85 h89 h98 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s27446 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4123,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1011,Z5312,Z1011,Z1011⟩,⟨Z2016,Z6574,Z2016,Z2016⟩,⟨Z3141,(R (R Z7224 u74 74) u122 122),Z3141,Z3141⟩⟩,⟨⟨Z285,Z4459,Z285,Z285⟩,⟨(R u89 Z1283 89),Z5745,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2227,(R Z6785 u37 37),Z2227,Z2227⟩,⟨Z3388,(R Z7402 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z478,Z4803,Z478,Z478⟩,⟨(R u85 Z1512 85),Z6042,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2378 112),(R Z6941 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3616,(R (R Z7564 u82 82) u122 122),Z3616,Z3616⟩⟩,⟨⟨Z677,Z5092,Z677,Z677⟩,⟨(R u98 Z1751 98),Z6258,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2757 u50 50),(R Z7082 u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3853,(R (R Z7835 u116 116) u118 118),Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4191,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5404,Z1095,Z1095⟩,⟨(R u48 Z2048 48),(R (R Z6612 u37 37) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7277 u74 74),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨Z310,Z4613,Z310,Z310⟩,⟨(R Z1381 u25 25),Z5834,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2254 48),(R Z6848 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,(R Z7456 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z557,Z4908,Z557,Z557⟩,⟨(R u96 Z1559 96),Z6098,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),Z6970,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3680,(R Z7615 u122 122),Z3680,Z3680⟩⟩,⟨⟨Z739,Z5147,Z739,Z739⟩,⟨Z1798,Z6316,Z1798,Z1798⟩,⟨(R u119 Z2876 119),(R Z7139 u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3873⟩⟩,⟨⟨⟨Z174,Z4259,Z174,Z174⟩,⟨(R u85 Z1177 85),Z5610,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6668 u116 116),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7315 u82 82) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z348 u69 69),Z4711,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1419 32),Z5872,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2305,(R Z6877 u118 118),Z2305,Z2305⟩,⟨Z3489,(R Z7478 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z591,Z4947,Z591,Z591⟩,⟨(R u96 Z1602 96),(R Z6146 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),Z7021,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3759,(R Z7776 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5192,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1848 98),(R Z6366 u82 82),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7162 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3987⟩⟩,⟨⟨⟨Z191,Z4349,Z191,Z191⟩,⟨(R u32 Z1215 32),Z5692,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2167 98),Z6741,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3333,(R (R Z7374 u37 37) u122 122),Z3333,Z3333⟩⟩,⟨⟨Z386,Z4754,Z386,Z386⟩,⟨(R u96 Z1457 96),(R Z5998 u37 37),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2341,(R (R Z6909 u37 37) u74 74),Z2341,Z2341⟩,⟨Z3538,(R (R Z7534 u82 82) u118 118),Z3538,Z3538⟩⟩,⟨⟨(R Z639 u9 9),Z5059,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1647 96),(R (R Z6203 u37 37) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2645,Z7053,Z2645,Z2645⟩,⟨Z3800,(R (R (R Z7803 u37 37) u116 116) u118 118),Z3800,Z3800⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5262,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u98 Z1963 98),(R Z6420 u37 37),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7196 u74 74) u116 116),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u82 82),Z5357,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2021,(R Z6581 u118 118),Z2021,Z2021⟩,⟨(R Z3155 u117 117),(R (R Z7259 u74 74) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z292,Z4507,Z292,Z292⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5752,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2231,Z6792,Z2231,Z2231⟩,⟨Z3397,(R (R Z7406 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R u32 Z1530 32),Z6050,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),(R Z6950 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3620,(R Z7600 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z697,Z5125,Z697,Z697⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6268,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u119 Z2823 119),(R (R Z7089 u82 82) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3859⟩⟩,⟨⟨⟨Z139,Z4205,Z139,Z139⟩,⟨(R u85 Z1124 85),Z5413,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2064 112),(R Z6628 u37 37),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3211,Z7294,Z3211,Z3211⟩⟩,⟨⟨Z320,Z4653,Z320,Z320⟩,⟨(R u89 Z1390 89),Z5855,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2261 48),Z6855,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,(R (R Z7462 u37 37) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z561,Z4915,Z561,Z561⟩,⟨(R u32 Z1574 32),Z6106,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R Z7004 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3699,(R (R Z7620 u116 116) u122 122),Z3699,Z3699⟩⟩,⟨⟨Z747,Z5160,Z747,Z747⟩,⟨(R Z1813 u97 97),(R Z6326 u116 116),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2962,(R Z7145 u37 37),Z2962,Z2962⟩,Z3878⟩⟩,⟨⟨⟨Z179,Z4287,Z179,Z179⟩,⟨(R u85 Z1186 85),Z5635,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6680 u118 118) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7324 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z353,Z4719,Z353,Z353⟩,⟨(R u32 Z1426 32),Z5956,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,Z6888,Z2327,Z2327⟩,⟨Z3496,Z7488,Z3496,Z3496⟩⟩,⟨⟨(R Z614 u74 74),Z4988,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1606 96),Z6166,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R (R Z7028 u118 118) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3763,Z7781,Z3763,Z3763⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5202,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,(R (R Z6378 u82 82) u116 116),Z1899,Z1899⟩,⟨Z3035,(R Z7175 u74 74),Z3035,Z3035⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4361,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z5702,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,Z6747,Z2203,Z2203⟩,⟨Z3341,(R Z7378 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z403,Z4760,Z403,Z403⟩,⟨Z1476,(R Z6008 u116 116),Z1476,Z1476⟩,⟨Z2345,(R Z6916 u74 74),Z2345,Z2345⟩,⟨Z3564,(R (R Z7539 u37 37) u82 82),Z3564,Z3564⟩⟩,⟨⟨Z650,Z5066,Z650,Z650⟩,⟨(R u96 Z1651 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7063 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3816,(R (R (R Z7809 u37 37) u118 118) u122 122),Z3816,Z3816⟩⟩,⟨⟨(R Z983 u81 81),Z5266,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1984,(R Z6428 u116 116),Z1984,Z1984⟩,⟨Z3107,(R (R Z7206 u74 74) u82 82),Z3107,Z3107⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4161,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1040 u116 116),Z5363,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2030,Z6594,Z2030,Z2030⟩,⟨Z3163,(R (R (R Z7266 u37 37) u74 74) u116 116),Z3163,Z3163⟩⟩,⟨⟨(R Z296 u69 69),Z4569,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z5779,Z1307,Z1307⟩,⟨Z2237,(R (R Z6801 u82 82) u118 118),Z2237,Z2237⟩,⟨Z3417,(R Z7415 u37 37),Z3417,Z3417⟩⟩,⟨⟨Z531,Z4866,Z531,Z531⟩,⟨(R u32 Z1535 32),Z6074,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R (R Z6954 u82 82) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3647,(R Z7605 u37 37),Z3647,Z3647⟩⟩,⟨⟨(R Z720 u74 74),Z5137,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6282 u122 122),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7094 u82 82),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3863⟩⟩,⟨⟨⟨Z160,Z4227,Z160,Z160⟩,⟨Z1154,Z5417,Z1154,Z1154⟩,⟨(R u112 Z2071 112),Z6646,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3236 u55 55),(R Z7302 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z326 u3 3),Z4673,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1400 89),Z5862,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2275 112),(R (R Z6860 u37 37) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3446,(R Z7467 u37 37),Z3446,Z3446⟩⟩,⟨⟨Z565,Z4927,Z565,Z565⟩,⟨(R u32 Z1578 32),(R Z6114 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R (R Z7010 u37 37) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3706,(R Z7626 u118 118),Z3706,Z3706⟩⟩,⟨⟨Z771,Z5181,Z771,Z771⟩,⟨Z1818,Z6342,Z1818,Z1818⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7150 u37 37),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3885⟩⟩,⟨⟨⟨Z183,Z4303,Z183,Z183⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5649,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6712,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3320,Z7331,Z3320,Z3320⟩⟩,⟨⟨Z365,Z4740,Z365,Z365⟩,⟨(R u96 Z1440 96),(R Z5964 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,(R Z6896 u118 118),Z2332,Z2332⟩,⟨Z3503,(R (R Z7495 u82 82) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z620,Z5013,Z620,Z620⟩,⟨(R u32 Z1628 32),(R Z6176 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),(R Z7040 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3769,(R (R Z7788 u118 118) u122 122),Z3769,Z3769⟩⟩,⟨⟨Z894,Z5230,Z894,Z894⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6390 u82 82) u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7183 u74 74) u118 118),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4017⟩⟩,⟨⟨⟨Z261,Z4389,Z261,Z261⟩,⟨(R u96 Z1236 96),Z5713,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R (R Z6756 u37 37) u74 74),Z2209,Z2209⟩,⟨Z3359,(R (R Z7385 u116 116) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4768,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z6024,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2350 48),Z6925,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3577,(R (R Z7544 u37 37) u82 82),Z3577,Z3577⟩⟩,⟨⟨Z660,Z5070,Z660,Z660⟩,⟨(R u96 Z1655 96),(R Z6228 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2736,(R Z7068 u82 82),Z2736,Z2736⟩,⟨Z3830,(R (R Z7818 u116 116) u118 118),Z3830,Z3830⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5284,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R Z2002 u55 55),(R Z6440 u122 122),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3115,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3115,Z3115⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4175,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5376,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u48 Z2039 48),(R Z6601 u37 37),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3181,(R (R Z7271 u37 37) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z302,Z4601,Z302,Z302⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5788,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,⟨Z3427,Z7422,Z3427,Z3427⟩⟩,⟨⟨Z542,Z4903,Z542,Z542⟩,⟨(R u96 Z1549 96),(R Z6084 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2406 48),(R Z6963 u37 37),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3656,(R Z7610 u37 37),Z3656,Z3656⟩⟩,⟨⟨Z735,Z5143,Z735,Z735⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6294 u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2852,(R Z7104 u122 122),Z2852,Z2852⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4243,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1171 u21 21) u55 55),Z5505,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z2083,(R (R Z6656 u116 116) u118 118),Z2083,Z2083⟩,⟨Z3260,(R Z7311 u82 82),Z3260,Z3260⟩⟩,⟨⟨Z336,Z4697,Z336,Z336⟩,⟨Z1411,Z5868,Z1411,Z1411⟩,⟨(R u112 Z2285 112),(R Z6866 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3460,Z7472,Z3460,Z3460⟩⟩,⟨⟨Z579,Z4940,Z579,Z579⟩,⟨(R u32 Z1582 32),Z6136,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2466 48),(R Z7015 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3719,(R (R Z7771 u37 37) u118 118),Z3719,Z3719⟩⟩,⟨⟨Z775,Z5185,Z775,Z775⟩,⟨Z1843,(R Z6349 u82 82),Z1843,Z1843⟩,⟨Z3006,(R Z7155 u122 122),Z3006,Z3006⟩,Z3979⟩⟩,⟨⟨⟨Z187,Z4333,Z187,Z187⟩,⟨(R u32 Z1206 32),Z5668,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2158 u34 34),(R Z6726 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3326,(R Z7365 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z377,Z4745,Z377,Z377⟩,⟨(R u96 Z1450 96),(R Z5976 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,(R Z6902 u74 74),Z2336,Z2336⟩,⟨Z3514,(R Z7500 u82 82),Z3514,Z3514⟩⟩,⟨⟨Z628,Z5042,Z628,Z628⟩,⟨(R u96 Z1643 96),(R Z6184 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),(R (R Z7047 u74 74) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3793,(R (R Z7798 u37 37) u118 118),Z3793,Z3793⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5253,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1954,(R Z6400 u82 82),Z1954,Z1954⟩,⟨Z3066,(R Z7189 u74 74),Z3066,Z3066⟩,Z4035⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4411,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1244 96),Z5741,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2218,Z6770,Z2218,Z2218⟩,⟨Z3378,(R Z7395 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4783,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1505 89),(R Z6034 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2364 48),Z6933,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3595,(R (R Z7549 u82 82) u122 122),Z3595,Z3595⟩⟩,⟨⟨(R Z669 u69 69),Z5077,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2749,Z7075,Z2749,Z2749⟩,⟨Z3847,(R Z7825 u118 118),Z3847,Z3847⟩⟩,⟨⟨Z997,Z5304,Z997,Z997⟩,⟨(R u119 Z2009 119),Z6448,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z3126 u57 57),(R (R Z7219 u37 37) u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4131,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1015,Z5342,Z1015,Z1015⟩,⟨(R u119 Z2017 119),Z6576,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3147,(R Z7226 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z287,Z4463,Z287,Z287⟩,⟨(R u89 Z1286 89),Z5746,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2228,(R Z6787 u116 116),Z2228,Z2228⟩,⟨Z3393,(R (R Z7403 u37 37) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4831,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),Z6044,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R Z6943 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3617,(R Z7597 u37 37),Z3617,Z3617⟩⟩,⟨⟨Z678,Z5104,Z678,Z678⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6260,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R Z2759 u50 50),(R Z7086 u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3854,(R Z7842 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4197,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z5405,Z1114,Z1114⟩,⟨(R u48 Z2050 48),(R (R Z6620 u37 37) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3207 u122 122),(R (R (R Z7278 u74 74) u116 116) u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z314,Z4615,Z314,Z314⟩,⟨(R Z1382 u25 25),Z5837,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2255 48),Z6849,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,(R Z7458 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z558,Z4910,Z558,Z558⟩,⟨(R u96 Z1560 96),Z6100,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R Z7001 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3684,Z7616,Z3684,Z3684⟩⟩,⟨⟨Z740,Z5148,Z740,Z740⟩,⟨Z1800,(R Z6318 u37 37),Z1800,Z1800⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7140 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3874⟩⟩,⟨⟨⟨Z175,Z4275,Z175,Z175⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5624,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2110,(R Z6670 u116 116),Z2110,Z2110⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7317 u82 82) u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z349 u69 69),Z4713,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1420 32),Z5891,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2311,(R Z6881 u122 122),Z2311,Z2311⟩,⟨Z3491,(R (R Z7480 u118 118) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨(R u96 Z1603 96),(R Z6148 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R (R Z7022 u116 116) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3760,(R Z7777 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5196,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1857 98),(R Z6368 u82 82),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7171 u122 122),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3991⟩⟩,⟨⟨⟨Z192,Z4353,Z192,Z192⟩,⟨(R u32 Z1216 32),Z5693,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6742 u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3335,(R Z7375 u37 37),Z3335,Z3335⟩⟩,⟨⟨Z392,Z4755,Z392,Z392⟩,⟨(R u96 Z1458 96),Z6002,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2342,(R Z6910 u74 74),Z2342,Z2342⟩,⟨Z3539,(R (R Z7536 u82 82) u122 122),Z3539,Z3539⟩⟩,⟨⟨(R Z640 u9 9),Z5062,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1648 96),(R Z6206 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2646,(R Z7054 u82 82),Z2646,Z2646⟩,⟨Z3810,(R (R (R Z7805 u37 37) u116 116) u122 122),Z3810,Z3810⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5263,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u98 Z1968 98),Z6422,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z3101 u122 122),(R (R Z7197 u74 74) u118 118),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5359,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u119 Z2022 119),(R Z6582 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7260 u74 74) u118 118),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z293,Z4525,Z293,Z293⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5760,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2232,(R Z6793 u82 82),Z2232,Z2232⟩,⟨Z3399,(R (R Z7408 u82 82) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z518,Z4859,Z518,Z518⟩,⟨(R u32 Z1532 32),Z6066,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2389 112),(R (R Z6951 u37 37) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3642,(R Z7602 u122 122),Z3642,Z3642⟩⟩,⟨⟨Z706,Z5127,Z706,Z706⟩,⟨(R u98 Z1756 98),(R Z6270 u116 116),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u119 Z2833 119),(R (R Z7090 u82 82) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4217,Z141,Z141⟩,⟨(R u85 Z1129 85),Z5414,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2065 112),(R Z6630 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3232 u55 55),Z7298,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z321 u3 3),Z4659,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1394,Z5856,Z1394,Z1394⟩,⟨(R u112 Z2269 112),(R Z6856 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3441,(R (R Z7463 u37 37) u118 118),Z3441,Z3441⟩⟩,⟨⟨Z562,Z4916,Z562,Z562⟩,⟨(R u32 Z1575 32),Z6108,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R Z7006 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3701,(R Z7622 u116 116),Z3701,Z3701⟩⟩,⟨⟨Z749,Z5164,Z749,Z749⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6328 u116 116),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2965,(R (R Z7146 u37 37) u116 116),Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨Z180,Z4291,Z180,Z180⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5636,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z2131 u97 97),(R Z6684 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7325,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z354,Z4723,Z354,Z354⟩,⟨(R u32 Z1430 32),Z5958,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2328,Z6892,Z2328,Z2328⟩,⟨Z3498,(R Z7492 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z616,Z4989,Z616,Z616⟩,⟨(R u96 Z1607 96),Z6168,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),(R Z7029 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3764,(R (R Z7782 u116 116) u118 118),Z3764,Z3764⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5203,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6380 u82 82) u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z3044,(R (R Z7180 u37 37) u74 74),Z3044,Z3044⟩,Z4009⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4363,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1229 96),Z5704,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,(R Z6749 u74 74),Z2204,Z2204⟩,⟨Z3351,(R Z7380 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z404,Z4761,Z404,Z404⟩,⟨Z1482,(R Z6010 u118 118),Z1482,Z1482⟩,⟨Z2346,Z6917,Z2346,Z2346⟩,⟨Z3566,(R (R (R Z7540 u37 37) u82 82) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z651,Z5067,Z651,Z651⟩,⟨(R u96 Z1652 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7065 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3823,(R (R Z7810 u37 37) u118 118),Z3823,Z3823⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5267,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1995,(R Z6430 u118 118),Z1995,Z1995⟩,⟨Z3108,(R (R (R Z7207 u37 37) u74 74) u82 82),Z3108,Z3108⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4165,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5369,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u48 Z2032 48),Z6596,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3165,(R (R (R Z7267 u37 37) u74 74) u118 118),Z3165,Z3165⟩⟩,⟨⟨(R Z298 u69 69),Z4575,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1327,Z5784,Z1327,Z1327⟩,⟨Z2238,(R (R Z6803 u82 82) u122 122),Z2238,Z2238⟩,⟨Z3418,Z7416,Z3418,Z3418⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4875,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z6076,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R (R Z6956 u82 82) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3649,(R (R Z7606 u37 37) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z721,Z5138,Z721,Z721⟩,⟨Z1765,Z6288,Z1765,Z1765⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7099 u37 37),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3864⟩⟩,⟨⟨⟨Z161,Z4229,Z161,Z161⟩,⟨Z1165,Z5453,Z1165,Z1165⟩,⟨(R u112 Z2073 112),Z6648,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z3248 119),(R Z7304 u122 122),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z332,Z4683,Z332,Z332⟩,⟨(R u89 Z1401 89),Z5863,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2279 112),(R Z6861 u37 37),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3447,(R Z7468 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z567,Z4931,Z567,Z567⟩,⟨(R u32 Z1579 32),Z6118,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2436 112),(R (R Z7011 u37 37) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3708,Z7632,Z3708,Z3708⟩⟩,⟨⟨Z772,Z5182,Z772,Z772⟩,⟨Z1826,Z6344,Z1826,Z1826⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7151 u37 37),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3886⟩⟩,⟨⟨⟨Z184,Z4307,Z184,Z184⟩,⟨(R u119 Z1192 119),Z5650,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2136,Z6716,Z2136,Z2136⟩,⟨Z3321,(R Z7362 u37 37),Z3321,Z3321⟩⟩,⟨⟨Z366,Z4741,Z366,Z366⟩,⟨(R u96 Z1444 96),Z5966,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,(R Z6898 u122 122),Z2333,Z2333⟩,⟨Z3505,(R (R Z7496 u82 82) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z621,Z5014,Z621,Z621⟩,⟨(R u32 Z1629 32),(R (R Z6178 u74 74) u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),(R Z7044 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3771,(R Z7789 u118 118),Z3771,Z3771⟩⟩,⟨⟨(R Z905 u50 50),Z5240,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1924,(R (R Z6392 u82 82) u122 122),Z1924,Z1924⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7186 u74 74),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4023⟩⟩,⟨⟨⟨Z262,Z4395,Z262,Z262⟩,⟨(R u96 Z1238 96),Z5720,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2211,(R Z6757 u74 74),Z2211,Z2211⟩,⟨Z3372,(R Z7387 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1499 89),Z6026,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2351 48),(R Z6927 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3579,(R (R Z7545 u37 37) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z665 u69 69),Z5071,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1656 96),(R Z6230 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2738,Z7069,Z2738,Z2738⟩,⟨Z3831,(R (R Z7820 u116 116) u122 122),Z3831,Z3831⟩⟩,⟨⟨Z989,Z5298,Z989,Z989⟩,⟨Z2004,Z6442,Z2004,Z2004⟩,⟨Z3119,(R (R (R Z7212 u74 74) u82 82) u122 122),Z3119,Z3119⟩,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4179,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5377,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2044 48),(R Z6602 u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3182,(R (R Z7272 u74 74) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z304,Z4605,Z304,Z304⟩,⟨Z1360,Z5813,Z1360,Z1360⟩,⟨(R u48 Z2247 48),(R Z6813 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3428,(R Z7453 u37 37),Z3428,Z3428⟩⟩,⟨⟨Z545,Z4904,Z545,Z545⟩,⟨(R u96 Z1556 96),(R Z6090 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2407 48),Z6964,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3658,(R Z7611 u37 37),Z3658,Z3658⟩⟩,⟨⟨Z736,Z5144,Z736,Z736⟩,⟨(R (R Z1789 u3 3) u51 51),Z6298,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2864 u55 55),Z7106,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4247,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1173 u55 55),Z5508,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2105 u9 9),(R (R Z6662 u116 116) u122 122),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3264,(R (R Z7312 u37 37) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z345,Z4701,Z345,Z345⟩,⟨Z1413,Z5869,Z1413,Z1413⟩,⟨(R u112 Z2286 112),Z6868,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3462,Z7473,Z3462,Z3462⟩⟩,⟨⟨Z580,Z4941,Z580,Z580⟩,⟨(R u96 Z1599 96),(R Z6138 u37 37),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R Z7016 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3724,(R (R Z7773 u37 37) u122 122),Z3724,Z3724⟩⟩,⟨⟨Z777,Z5186,Z777,Z777⟩,⟨(R Z1844 u34 34),(R Z6350 u82 82),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z3009,Z7157,Z3009,Z3009⟩,Z3981⟩⟩,⟨⟨⟨Z188,Z4335,Z188,Z188⟩,⟨(R u32 Z1209 32),Z5669,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,Z6730,Z2159,Z2159⟩,⟨Z3327,(R Z7370 u37 37),Z3327,Z3327⟩⟩,⟨⟨Z378,Z4746,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5978,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,(R (R Z6903 u74 74) u82 82),Z2338,Z2338⟩,⟨Z3515,(R (R Z7531 u37 37) u82 82),Z3515,Z3515⟩⟩,⟨⟨Z633,Z5053,Z633,Z633⟩,⟨(R u96 Z1644 96),(R Z6198 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2500 49),(R (R Z7048 u74 74) u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3794,(R (R Z7800 u37 37) u122 122),Z3794,Z3794⟩⟩,⟨⟨Z936,Z5257,Z936,Z936⟩,⟨(R u98 Z1955 98),Z6414,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z3075,(R Z7193 u74 74),Z3075,Z3075⟩,Z4039⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4415,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1245 96),Z5742,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2219,(R Z6771 u37 37),Z2219,Z2219⟩,⟨Z3382,(R Z7396 u122 122),Z3382,Z3382⟩⟩,⟨⟨Z471,Z4789,Z471,Z471⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z6036 u74 74),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2375 112),Z6937,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3613,(R Z7551 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z670 u69 69),Z5078,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6238 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z7076 u116 116),Z2750,Z2750⟩,⟨Z3848,(R Z7830 u122 122),Z3848,Z3848⟩⟩,⟨⟨Z999,Z5305,Z999,Z999⟩,⟨Z2010,(R Z6569 u37 37),Z2010,Z2010⟩,⟨(R Z3127 u57 57),(R Z7220 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4135,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1021,Z5345,Z1021,Z1021⟩,⟨(R u119 Z2019 119),(R Z6578 u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7257 u37 37) u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z288,Z4489,Z288,Z288⟩,⟨(R u89 Z1292 89),Z5747,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2229,(R Z6788 u118 118),Z2229,Z2229⟩,⟨Z3394,(R Z7404 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4836,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),(R Z6046 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),Z6945,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3618,Z7598,Z3618,Z3618⟩⟩,⟨⟨Z694,Z5120,Z694,Z694⟩,⟨(R u98 Z1753 98),(R Z6262 u37 37),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u119 Z2821 119),(R (R Z7087 u37 37) u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4199,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1116 u21 21),Z5408,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2058 112),(R Z6622 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3208 u118 118),(R (R Z7282 u74 74) u116 116),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z315,Z4629,Z315,Z315⟩,⟨(R u89 Z1388 89),Z5849,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2259 48),(R Z6850 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3436,Z7460,Z3436,Z3436⟩⟩,⟨⟨Z559,Z4911,Z559,Z559⟩,⟨(R u96 Z1561 96),(R Z6102 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),Z7002,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3686,Z7617,Z3686,Z3686⟩⟩,⟨⟨Z741,Z5150,Z741,Z741⟩,⟨Z1809,Z6322,Z1809,Z1809⟩,⟨Z2958,(R Z7142 u122 122),Z2958,Z2958⟩,Z3875⟩⟩,⟨⟨⟨Z176,Z4279,Z176,Z176⟩,⟨(R u119 Z1181 119),Z5632,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2113,(R Z6672 u116 116),Z2113,Z2113⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7318 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z350 u69 69),Z4715,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1424 32),(R Z5930 u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2314,Z6883,Z2314,Z2314⟩,⟨Z3493,(R Z7481 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z612 u74 74),Z4957,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1604 96),Z6162,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R (R Z7024 u116 116) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3761,(R Z7779 u122 122),Z3761,Z3761⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5197,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1859 98),(R (R Z6370 u37 37) u82 82),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z3031,(R Z7173 u74 74),Z3031,Z3031⟩,Z3993⟩⟩,⟨⟨⟨Z193,Z4355,Z193,Z193⟩,⟨(R u32 Z1218 32),Z5694,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,(R Z6743 u118 118),Z2189,Z2189⟩,⟨Z3337,(R Z7376 u37 37),Z3337,Z3337⟩⟩,⟨⟨Z400,Z4757,Z400,Z400⟩,⟨Z1463,Z6004,Z1463,Z1463⟩,⟨Z2343,(R (R Z6911 u74 74) u116 116),Z2343,Z2343⟩,⟨Z3540,(R Z7537 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z643 u9 9),Z5063,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z6210 u74 74) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,(R Z7060 u37 37),Z2647,Z2647⟩,⟨Z3813,(R (R Z7806 u37 37) u116 116),Z3813,Z3813⟩⟩,⟨⟨Z967,Z5264,Z967,Z967⟩,⟨(R Z1974 u118 118),Z6424,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7201 u74 74),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4155,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5360,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u119 Z2023 119),(R Z6584 u118 118),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7264 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4533,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5775,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2235,(R (R Z6798 u37 37) u82 82),Z2235,Z2235⟩,⟨Z3412,(R Z7410 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z519,Z4860,Z519,Z519⟩,⟨(R u32 Z1533 32),Z6068,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2390 112),(R Z6952 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3644,Z7603,Z3644,Z3644⟩⟩,⟨⟨(R Z718 u74 74),Z5132,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z6272 u116 116),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7092 u82 82) u122 122),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3861⟩⟩,⟨⟨⟨Z158,Z4221,Z158,Z158⟩,⟨(R (R Z1147 u82 82) u118 118),Z5415,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u112 Z2067 112),(R Z6632 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3234,(R Z7299 u37 37),Z3234,Z3234⟩⟩,⟨⟨(R Z322 u3 3),Z4663,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1395,Z5857,Z1395,Z1395⟩,⟨(R u112 Z2273 112),(R (R Z6857 u37 37) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3443,(R (R Z7465 u37 37) u122 122),Z3443,Z3443⟩⟩,⟨⟨Z563,Z4921,Z563,Z563⟩,⟨(R u32 Z1576 32),Z6110,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),Z7008,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3703,(R (R Z7624 u118 118) u122 122),Z3703,Z3703⟩⟩,⟨⟨Z761,Z5173,Z761,Z761⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6330 u118 118),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7147 u37 37) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3881⟩⟩,⟨⟨⟨Z181,Z4293,Z181,Z181⟩,⟨(R u85 Z1188 85),Z5637,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6686 u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3317,(R Z7327 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z356,Z4733,Z356,Z356⟩,⟨(R u32 Z1431 32),Z5960,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2329,Z6894,Z2329,Z2329⟩,⟨Z3500,(R (R Z7493 u37 37) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z617 u74 74),Z5001,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),(R Z6170 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R Z7030 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3765,(R (R Z7784 u116 116) u122 122),Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5206,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6382 u82 82) u118 118),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7181 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4011⟩⟩,⟨⟨⟨Z247,Z4371,Z247,Z247⟩,⟨(R u96 Z1232 96),Z5706,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,(R (R Z6750 u74 74) u82 82),Z2205,Z2205⟩,⟨Z3352,Z7382,Z3352,Z3352⟩⟩,⟨⟨Z405,Z4763,Z405,Z405⟩,⟨(R (R Z1487 u21 21) u25 25),(R Z6020 u122 122),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2347,(R Z6918 u82 82),Z2347,Z2347⟩,⟨Z3572,(R (R (R Z7541 u37 37) u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z654,Z5068,Z654,Z654⟩,⟨(R u96 Z1653 96),(R (R Z6224 u74 74) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7066,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3826,(R (R Z7816 u37 37) u122 122),Z3826,Z3826⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5274,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z6432 u118 118),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z3109,(R (R Z7208 u74 74) u82 82),Z3109,Z3109⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),Z5370,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2035 48),Z6598,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3167,(R (R (R Z7269 u37 37) u74 74) u122 122),Z3167,Z3167⟩⟩,⟨⟨Z299,Z4579,Z299,Z299⟩,⟨(R Z1328 u25 25),Z5785,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2239,(R Z6805 u82 82),Z2239,Z2239⟩,⟨Z3420,(R Z7418 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4889,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6078 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R Z6958 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3651,(R (R Z7607 u37 37) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R Z723 u74 74),Z5140,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1770,Z6290,Z1770,Z1770⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7100,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3865⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4233,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1169 u21 21),Z5464,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2074 112),Z6652,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z3251 119),Z7306,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z333,Z4687,Z333,Z333⟩,⟨(R u89 Z1402 89),Z5865,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2280 112),(R Z6862 u37 37),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,(R Z7469 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z568,Z4932,Z568,Z568⟩,⟨(R u32 Z1580 32),Z6120,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),(R (R Z7013 u37 37) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3710,(R Z7769 u37 37),Z3710,Z3710⟩⟩,⟨⟨Z773,Z5183,Z773,Z773⟩,⟨Z1828,Z6346,Z1828,Z1828⟩,⟨Z2999,(R Z7152 u116 116),Z2999,Z2999⟩,Z3973⟩⟩,⟨⟨⟨Z185,Z4315,Z185,Z185⟩,⟨(R u119 Z1193 119),Z5652,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2142,Z6718,Z2142,Z2142⟩,⟨Z3323,Z7363,Z3323,Z3323⟩⟩,⟨⟨Z372,Z4742,Z372,Z372⟩,⟨(R u96 Z1445 96),Z5970,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,Z6900,Z2334,Z2334⟩,⟨Z3506,(R (R Z7498 u82 82) u122 122),Z3506,Z3506⟩⟩,⟨⟨Z622,Z5028,Z622,Z622⟩,⟨(R u32 Z1631 32),(R (R Z6180 u74 74) u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2484 112),(R (R Z7045 u37 37) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3773,(R Z7790 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5247,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z6396 u82 82),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z3052,(R Z7187 u74 74),Z3052,Z3052⟩,Z4029⟩⟩,⟨⟨⟨Z263,Z4401,Z263,Z263⟩,⟨(R u96 Z1241 96),Z5724,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2212,(R (R Z6758 u74 74) u116 116),Z2212,Z2212⟩,⟨Z3375,(R (R Z7389 u118 118) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4778,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u85 Z1500 85),Z6030,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2352 48),(R Z6929 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3589,(R (R Z7546 u82 82) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z666 u69 69),Z5072,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1657 96),(R Z6232 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2743,Z7073,Z2743,Z2743⟩,⟨Z3832,(R Z7822 u116 116),Z3832,Z3832⟩⟩,⟨⟨Z992,Z5301,Z992,Z992⟩,⟨(R u119 Z2006 119),Z6444,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3121,(R (R Z7214 u74 74) u82 82),Z3121,Z3121⟩,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4183,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5381,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2045 48),(R Z6603 u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3184,(R (R Z7273 u74 74) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z308,Z4607,Z308,Z308⟩,⟨Z1379,Z5815,Z1379,Z1379⟩,⟨(R u48 Z2248 48),(R Z6815 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3430,Z7454,Z3430,Z3430⟩⟩,⟨⟨Z548,Z4905,Z548,Z548⟩,⟨(R u96 Z1557 96),(R Z6092 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2408 48),(R Z6966 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3660,(R Z7612 u116 116),Z3660,Z3660⟩⟩,⟨⟨Z737,Z5145,Z737,Z737⟩,⟨(R (R Z1791 u3 3) u51 51),Z6300,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2865 u55 55),(R Z7137 u37 37),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3870⟩⟩,⟨⟨⟨Z172,Z4249,Z172,Z172⟩,⟨(R (R Z1174 u21 21) u55 55),Z5597,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6664 u116 116) u122 122),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7313 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z346,Z4703,Z346,Z346⟩,⟨(R u32 Z1414 32),Z5870,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),(R (R Z6869 u116 116) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3463,(R (R Z7474 u116 116) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z588,Z4942,Z588,Z588⟩,⟨(R u96 Z1600 96),Z6142,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R Z7017 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3756,(R Z7774 u37 37),Z3756,Z3756⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5189,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1845 98),(R Z6351 u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3018,(R (R Z7158 u116 116) u118 118),Z3018,Z3018⟩,Z3983⟩⟩,⟨⟨⟨Z189,Z4339,Z189,Z189⟩,⟨(R u32 Z1210 32),Z5671,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2162 u34 34),(R Z6734 u82 82),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3328,(R (R Z7371 u37 37) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z379,Z4751,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5994,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2339,(R Z6904 u74 74),Z2339,Z2339⟩,⟨Z3528,(R Z7532 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z634,Z5056,Z634,Z634⟩,⟨(R u96 Z1645 96),(R Z6200 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2501 49),(R Z7051 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3797,(R Z7801 u37 37),Z3797,Z3797⟩⟩,⟨⟨(R Z958 u51 51),Z5258,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u98 Z1957 98),Z6416,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3077,(R (R Z7194 u37 37) u74 74),Z3077,Z3077⟩,Z4043⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4443,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),Z5743,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2223,Z6772,Z2223,Z2223⟩,⟨Z3384,Z7397,Z3384,Z3384⟩⟩,⟨⟨Z472,Z4794,Z472,Z472⟩,⟨(R u89 (R u85 Z1510 85) 89),Z6038,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2376 112),Z6939,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3614,(R (R Z7556 u82 82) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z671,Z5086,Z671,Z671⟩,⟨(R u98 Z1749 98),(R Z6240 u82 82),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2754,(R Z7077 u118 118),Z2754,Z2754⟩,⟨Z3849,(R Z7831 u122 122),Z3849,Z3849⟩⟩,⟨⟨Z1005,Z5306,Z1005,Z1005⟩,⟨Z2014,(R Z6570 u37 37),Z2014,Z2014⟩,⟨(R Z3130 u57 57),(R (R Z7221 u74 74) u116 116),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4139,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5353,Z1023,Z1023⟩,⟨(R u119 Z2020 119),(R Z6580 u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7258 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z289,Z4493,Z289,Z289⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5749,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2230,(R Z6790 u122 122),Z2230,Z2230⟩,⟨Z3395,(R (R Z7405 u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4848,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),(R Z6048 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R Z6946 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3619,(R Z7599 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z695,Z5124,Z695,Z695⟩,⟨(R u114 (R u98 Z1754 98) 114),Z6266,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u119 Z2822 119),(R Z7088 u82 82),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4203,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1117 u21 21),Z5409,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u112 Z2061 112),(R Z6626 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7293 u82 82),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z316,Z4643,Z316,Z316⟩,⟨(R u89 Z1389 89),Z5852,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2260 48),(R Z6851 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,(R Z7461 u37 37),Z3437,Z3437⟩⟩,⟨⟨Z560,Z4912,Z560,Z560⟩,⟨(R u32 Z1573 32),(R Z6104 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R Z7003 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3697,(R (R Z7618 u116 116) u118 118),Z3697,Z3697⟩⟩,⟨⟨Z743,Z5152,Z743,Z743⟩,⟨(R (R Z1812 u97 97) u115 115),Z6324,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2959,Z7144,Z2959,Z2959⟩,Z3876⟩⟩,⟨⟨⟨Z177,Z4283,Z177,Z177⟩,⟨(R u85 Z1185 85),Z5634,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2116,(R (R Z6678 u118 118) u122 122),Z2116,Z2116⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7319 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z352 u69 69),Z4717,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1425 32),Z5954,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2326,(R Z6887 u82 82),Z2326,Z2326⟩,⟨Z3495,(R Z7487 u122 122),Z3495,Z3495⟩⟩,⟨⟨(R Z613 u74 74),Z4984,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1605 96),Z6164,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R Z7026 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3762,Z7780,Z3762,Z3762⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5198,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1869 u116 116),(R (R Z6372 u37 37) u82 82),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3032,(R (R Z7174 u74 74) u82 82),Z3032,Z3032⟩,Z3999⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4359,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z5695,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2198,(R Z6745 u122 122),Z2198,Z2198⟩,⟨Z3339,(R Z7377 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z401,Z4758,Z401,Z401⟩,⟨Z1466,(R Z6006 u116 116),Z1466,Z1466⟩,⟨Z2344,(R (R Z6912 u74 74) u118 118),Z2344,Z2344⟩,⟨Z3542,(R Z7538 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R Z644 u9 9),Z5065,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z6212 u74 74) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2648,Z7061,Z2648,Z2648⟩,⟨Z3814,(R (R Z7807 u37 37) u116 116),Z3814,Z3814⟩⟩,⟨⟨Z968,Z5265,Z968,Z968⟩,⟨Z1977,(R Z6426 u116 116),Z1977,Z1977⟩,⟨Z3105,(R (R Z7202 u74 74) u82 82),Z3105,Z3105⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4159,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5362,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2025,(R Z6592 u122 122),Z2025,Z2025⟩,⟨Z3158,(R (R Z7265 u37 37) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z295 u69 69),Z4563,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5776,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2236,(R Z6799 u82 82),Z2236,Z2236⟩,⟨Z3413,Z7414,Z3413,Z3413⟩⟩,⟨⟨Z522,Z4865,Z522,Z522⟩,⟨(R u32 Z1534 32),(R Z6070 u37 37),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,(R (R Z6953 u82 82) u116 116),Z2401,Z2401⟩,⟨Z3645,Z7604,Z3645,Z3645⟩⟩,⟨⟨(R Z719 u74 74),Z5133,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u114 (R u98 Z1758 98) 114),(R Z6274 u118 118),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7093 u82 82),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3862⟩⟩,⟨⟨⟨Z159,Z4225,Z159,Z159⟩,⟨Z1148,Z5416,Z1148,Z1148⟩,⟨(R u112 Z2070 112),(R Z6642 u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3235 u55 55),Z7300,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z323 u3 3),Z4667,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1397 89),Z5859,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2274 112),(R (R Z6858 u37 37) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3445,(R Z7466 u37 37),Z3445,Z3445⟩⟩,⟨⟨Z564,Z4926,Z564,Z564⟩,⟨(R u32 Z1577 32),Z6112,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),(R Z7009 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3704,(R Z7625 u118 118),Z3704,Z3704⟩⟩,⟨⟨Z768,Z5178,Z768,Z768⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6338 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7149 u37 37) u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3884⟩⟩,⟨⟨⟨Z182,Z4299,Z182,Z182⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5638,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6710,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3319,(R Z7329 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z359,Z4734,Z359,Z359⟩,⟨(R u32 Z1432 32),(R Z5962 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2330,(R Z6895 u116 116),Z2330,Z2330⟩,⟨Z3501,(R Z7494 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z618,Z5007,Z618,Z618⟩,⟨(R u32 Z1627 32),(R Z6174 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2481 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3767,(R Z7786 u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5229,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6384 u82 82) u118 118),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7182 u74 74) u116 116),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4015⟩⟩,⟨⟨⟨Z249,Z4387,Z249,Z249⟩,⟨(R u96 Z1235 96),Z5707,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2207,(R Z6751 u74 74),Z2207,Z2207⟩,⟨Z3357,(R (R Z7383 u116 116) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z443 65),Z4767,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1488 u21 21) u25 25),Z6022,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2348,(R Z6924 u37 37),Z2348,Z2348⟩,⟨Z3575,(R (R (R Z7543 u37 37) u82 82) u122 122),Z3575,Z3575⟩⟩,⟨⟨Z656,Z5069,Z656,Z656⟩,⟨(R u96 Z1654 96),(R Z6226 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2686 49),Z7067,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3829,(R Z7817 u37 37),Z3829,Z3829⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5280,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R Z1999 u37 37),(R Z6438 u122 122),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z3113,(R (R (R Z7209 u74 74) u82 82) u116 116),Z3113,Z3113⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4169,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5374,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2038 48),Z6600,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3175,(R (R Z7270 u37 37) u74 74),Z3175,Z3175⟩⟩,⟨⟨Z300,Z4583,Z300,Z300⟩,⟨(R Z1331 u25 25),Z5787,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2240,(R Z6810 u37 37),Z2240,Z2240⟩,⟨Z3424,(R Z7420 u122 122),Z3424,Z3424⟩⟩,⟨⟨Z541,Z4900,Z541,Z541⟩,⟨(R u96 Z1548 96),(R Z6082 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),Z6962,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3654,(R (R Z7609 u37 37) u122 122),Z3654,Z3654⟩⟩,⟨⟨Z724,Z5142,Z724,Z724⟩,⟨(R Z1787 u3 3),Z6292,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2840,(R Z7102 u118 118),Z2840,Z2840⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4241,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5480,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u112 Z2076 112),(R (R Z6654 u116 116) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z3254 119),(R Z7307 u82 82),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z334,Z4693,Z334,Z334⟩,⟨Z1406,Z5866,Z1406,Z1406⟩,⟨(R u112 Z2281 112),(R Z6863 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,(R Z7471 u122 122),Z3454,Z3454⟩⟩,⟨⟨Z569,Z4939,Z569,Z569⟩,⟨(R u32 Z1581 32),Z6134,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R Z7014 u37 37),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3716,(R (R Z7770 u37 37) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z774,Z5184,Z774,Z774⟩,⟨(R Z1840 u34 34),Z6348,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z3005,(R Z7153 u118 118),Z3005,Z3005⟩,Z3975⟩⟩,⟨⟨⟨Z186,Z4331,Z186,Z186⟩,⟨Z1201,Z5658,Z1201,Z1201⟩,⟨Z2146,(R Z6725 u116 116),Z2146,Z2146⟩,⟨Z3325,(R Z7364 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z374,Z4744,Z374,Z374⟩,⟨(R u96 Z1446 96),(R Z5974 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,(R Z6901 u74 74),Z2335,Z2335⟩,⟨Z3510,(R Z7499 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z627,Z5030,Z627,Z627⟩,⟨(R u32 Z1642 32),(R Z6182 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R Z7046 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3774,(R (R Z7797 u37 37) u116 116),Z3774,Z3774⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5252,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u98 Z1951 98),(R Z6398 u82 82),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3054,(R (R Z7188 u74 74) u82 82),Z3054,Z3054⟩,Z4031⟩⟩,⟨⟨⟨Z267,Z4407,Z267,Z267⟩,⟨(R u96 Z1242 96),Z5738,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2217,(R Z6763 u74 74),Z2217,Z2217⟩,⟨Z3376,(R Z7390 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z450 65),Z4779,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6032,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2362 48),(R Z6932 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3591,(R (R Z7547 u82 82) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z668 u69 69),Z5075,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1658 96),Z6234,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2748,(R Z7074 u37 37),Z2748,Z2748⟩,⟨Z3842,(R (R Z7824 u118 118) u122 122),Z3842,Z3842⟩⟩,⟨⟨Z993,Z5303,Z993,Z993⟩,⟨Z2007,Z6446,Z2007,Z2007⟩,⟨Z3125,(R Z7218 u74 74),Z3125,Z3125⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4187,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5389,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),(R (R Z6608 u37 37) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3205 u118 118) u122 122),(R (R Z7275 u74 74) u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z309,Z4611,Z309,Z309⟩,⟨Z1380,Z5816,Z1380,Z1380⟩,⟨(R u48 Z2249 48),Z6817,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3432,(R Z7455 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z551,Z4906,Z551,Z551⟩,⟨(R u96 Z1558 96),Z6094,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2409 48),(R Z6968 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3674,(R Z7613 u118 118),Z3674,Z3674⟩⟩,⟨⟨Z738,Z5146,Z738,Z738⟩,⟨Z1796,Z6314,Z1796,Z1796⟩,⟨Z2866,Z7138,Z2866,Z2866⟩,Z3871⟩⟩,⟨⟨⟨Z173,Z4255,Z173,Z173⟩,⟨(R u85 Z1175 85),Z5603,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6666 u116 116),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7314 u82 82) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z347 u69 69),Z4705,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1418 32),Z5871,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,(R Z6873 u116 116),Z2295,Z2295⟩,⟨Z3488,(R (R Z7476 u116 116) u122 122),Z3488,Z3488⟩⟩,⟨⟨Z590,Z4946,Z590,Z590⟩,⟨(R u96 Z1601 96),Z6144,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),(R Z7019 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3758,(R Z7775 u37 37),Z3758,Z3758⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5190,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1846 98),(R Z6352 u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7160 u116 116) u122 122),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3985⟩⟩,⟨⟨⟨Z190,Z4343,Z190,Z190⟩,⟨(R u32 Z1212 32),Z5679,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2164 98),(R Z6740 u37 37),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3331,(R (R Z7372 u37 37) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z380,Z4752,Z380,Z380⟩,⟨(R u96 Z1456 96),Z5996,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2340,(R Z6908 u74 74),Z2340,Z2340⟩,⟨Z3536,(R (R Z7533 u82 82) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z638,Z5057,Z638,Z638⟩,⟨(R u96 Z1646 96),(R (R Z6201 u37 37) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7052 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3799,(R Z7802 u37 37),Z3799,Z3799⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5260,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1959,(R Z6418 u37 37),Z1959,Z1959⟩,⟨Z3078,(R Z7195 u74 74),Z3078,Z3078⟩,Z4051⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4449,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u89 Z1281 89),Z5744,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2226,Z6780,Z2226,Z2226⟩,⟨Z3385,(R Z7398 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z475,Z4797,Z475,Z475⟩,⟨(R u89 Z1511 89),Z6040,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2377 112),(R Z6940 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3615,(R (R (R Z7558 u82 82) u118 118) u122 122),Z3615,Z3615⟩⟩,⟨⟨Z676,Z5089,Z676,Z676⟩,⟨(R u114 (R u98 Z1750 98) 114),Z6244,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R Z2756 u50 50),Z7081,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3850,(R (R (R Z7834 u116 116) u118 118) u122 122),Z3850,Z3850⟩⟩,⟨⟨Z1010,Z5309,Z1010,Z1010⟩,⟨(R u119 Z2015 119),(R Z6571 u37 37),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3131 u57 57),(R (R Z7222 u74 74) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27446 ok27446)
