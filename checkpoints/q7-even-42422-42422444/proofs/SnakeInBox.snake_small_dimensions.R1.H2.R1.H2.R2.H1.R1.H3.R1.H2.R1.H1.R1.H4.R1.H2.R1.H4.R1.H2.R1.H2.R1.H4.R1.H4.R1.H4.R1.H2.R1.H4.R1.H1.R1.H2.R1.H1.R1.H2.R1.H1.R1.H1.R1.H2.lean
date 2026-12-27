import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15463 : Store4 := (node (node (node (node (node (lf 2113540) (lf 8389107771) (lf 1974385) (lf 9297996769550045495326)) (node (lf 44531361898505) (lf 181424653697099) (lf 3162371) (lf 134151224377370)) (node (lf 33537051025421) (lf 134705007206611) (lf 3195219) (lf 111060204470286)) (node (lf 11879702671) (lf 14832853205) (lf 8043618164838932889616) (lf 16376217674))) (node (node (lf 40134926082057) (lf 8523341883) (lf 1684415537923154006) (lf 7896161326730020814902)) (node (lf 46732801155093) (lf 14832738445) (lf 3178765) (lf 111061479538738)) (node (lf 122606218043535) (lf 999917878962176198) (lf 3260783) (lf 1998868)) (node (lf 11879653521) (lf 14967070879) (lf 6346391615862070296604) (lf 1099009162371514410))) (node (node (lf 9887797121270329483268) (lf 1548449) (lf 139105067032763) (lf 1125988426656464904)) (node (lf 963870386017198226) (lf 131405532717199) (lf 3244331) (lf 84671522357256)) (node (lf 1491112) (lf 1794139) (lf 3473785) (lf 108861986488346)) (node (lf 3825541145) (lf 2105561) (lf 7527055294175667142684) (lf 3825541145))) (node (node (lf 1215997190170869775) (lf 1630279) (lf 16980353213) (lf 909815644944941070)) (node (lf 1270064574955225115) (lf 14027432081) (lf 3506497) (lf 82472767504396)) (node (lf 1417261) (lf 138003407855771) (lf 3383707) (lf 137450362978346)) (node (lf 103916399583387) (lf 16174915757) (lf 8855419025868775440412) (lf 103916399583387)))) (node (node (node (lf 13020315780) (lf 4094009373) (lf 16846332147) (lf 8043699237328807100446)) (node (lf 79724190736521) (lf 113263389532354) (lf 3260675) (lf 13288874054)) (node (lf 846764701413228684) (lf 65426915254355) (lf 3342675) (lf 9530425358)) (node (lf 16040452267) (lf 14832804045) (lf 6862891440528599253016) (lf 16376283218))) (node (node (lf 92918464454789) (lf 12819325103) (lf 1693423836756377656) (lf 8043735281518988918842)) (node (lf 30238650343447) (lf 61028197556295) (lf 3490065) (lf 945864784204152902)) (node (lf 8191210140627843072142) (lf 5973385241) (lf 3408241) (lf 84672461881366)) (node (lf 168229171806259) (lf 17114587343) (lf 7600770212876601507868) (lf 134156391399474))) (node (node (lf 112711552868493) (lf 1450145) (lf 1144052860663316666) (lf 10805673996)) (node (lf 13745439023113) (lf 8781650092566125297862) (lf 3391789) (lf 111059801817096)) (node (lf 12416524425) (lf 50033349713947) (lf 3219847) (lf 16375824410)) (node (lf 12416639129) (lf 1990851) (lf 8043591149838238384156) (lf 12416639129))) (node (node (lf 113811198713999) (lf 113263121064130) (lf 140204578824383) (lf 2105364)) (node (lf 120407194820755) (lf 185823505580115) (lf 3211591) (lf 111060070252556)) (node (lf 11879686315) (lf 9224371956933029675162) (lf 6420169578360718196752) (lf 15972810802)) (node (lf 138001528610987) (lf 16107798700) (lf 8043537107742221467678) (lf 138001528610987)))) (node (node (node (lf 73733) (lf 12685107373) (lf 139104933028053) (lf 9371927861033094037534)) (node (lf 7674638256168252850312) (lf 5167996941) (lf 3326211) (lf 14093918290)) (node (lf 17044242358287) (lf 47834326425623) (lf 3408225) (lf 10334978068)) (node (lf 16040452239) (lf 14832738461) (lf 7379409281792660979736) (lf 15972876398))) (node (node (lf 900812294652502148) (lf 17114325175) (lf 69827377979483) (lf 9298140900131284402234)) (node (lf 1252047979033067543) (lf 61028197523471) (lf 3293463) (lf 134154512769106)) (node (lf 270361) (lf 14564384969) (lf 3539313) (lf 111060741341206)) (node (lf 1499191) (lf 1827037) (lf 9150296715071022415900) (lf 1499191))) (node (node (lf 774704907479523460) (lf 1728707) (lf 1711438235534573660) (lf 909815644810723340)) (node (lf 972878685320454294) (lf 5436448785) (lf 3277107) (lf 9127772168)) (node (lf 32438747504683) (lf 121510733439131) (lf 3342715) (lf 1071941381091901466)) (node (lf 12416524441) (lf 16174882985) (lf 8043618171436002656284) (lf 12416524441))) (node (node (lf 113261375783055) (lf 4899528713) (lf 1153061708313116862) (lf 115459526115348)) (node (lf 981871590655615122) (lf 8043744303020015894674) (lf 3342663) (lf 9396207628)) (node (lf 11879686285) (lf 1810525) (lf 8043483056850111528976) (lf 111063962566726)) (node (lf 1126004373065261226) (lf 69826438094895) (lf 6862999530218191224862) (lf 1126004373065261226)))) (node (node (node (lf 9463472261) (lf 16980091061) (lf 1135043461982863572) (lf 8043618184630142189620)) (node (lf 14161240211) (lf 14832738507) (lf 3514795) (lf 1319030)) (node (lf 87421577519247) (lf 119311441649815) (lf 3514795) (lf 13288128532)) (node (lf 7583703057) (lf 8523603999) (lf 7896026202248525037592) (lf 16778215542))) (node (node (lf 42333143965709) (lf 1564861) (lf 1702429936701104186) (lf 88519813005320)) (node (lf 100615985488019) (lf 122609439695047) (lf 3277083) (lf 78074452492296)) (node (lf 1319065) (lf 14564368537) (lf 3309943) (lf 10067296278)) (node (lf 104465954168982) (lf 1810641) (lf 8043537106642709839900) (lf 104465954168982))) (node (node (lf 25840603766799) (lf 696397) (lf 139105067245757) (lf 88520082243596)) (node (lf 50029859676187) (lf 16174948559) (lf 3350935) (lf 909801899438981128)) (node (lf 102816082665643) (lf 122610245001371) (lf 3441021) (lf 115460130095146)) (node (lf 32439015923739) (lf 16107765928) (lf 9371783744745506291740) (lf 32439015923739))) (node (node (lf 9346855575561) (lf 13490512009) (lf 1056881) (lf 10805788698)) (node (lf 1286173) (lf 1744981) (lf 3293515) (lf 84671925010446)) (node (lf 61027123585067) (lf 6241869853) (lf 8043492064049366286352) (lf 13288521798)) (node (lf 1548349) (lf 140203773255855) (lf 7822257243650597011486) (lf 1548349))))) (node (node (node (node (lf 1204357) (lf 4094074925) (lf 1657395039200477232) (lf 9371783745845017919518)) (node (lf 44531361882121) (lf 181425459003467) (lf 3195139) (lf 88521021767706)) (node (lf 51129237069837) (lf 120960776315090) (lf 3227987) (lf 115458251046926)) (node (lf 16040468655) (lf 14832853197) (lf 8043681215233716191248) (lf 13556957258))) (node (node (lf 9740205143287027277828) (lf 4228309023) (lf 1684415537923153974) (lf 8043681238323460374586)) (node (lf 46732801187861) (lf 990906280989769868) (lf 3244301) (lf 115459526115378)) (node (lf 8191075032088930599054) (lf 8191327264458147414166) (lf 3285391) (lf 966676)) (node (lf 16174686353) (lf 14967038159) (lf 6641539521041959993372) (lf 1071950177722286122))) (node (node (lf 9887797121271134789636) (lf 2105533) (lf 138005018534075) (lf 725157614727577612)) (node (lf 963870386419859607) (lf 131406606491847) (lf 3260715) (lf 93467615510536)) (node (lf 1491118) (lf 67626206978075) (lf 3506553) (lf 111061009776666)) (node (lf 8120639513) (lf 1777825) (lf 7600842270470639566876) (lf 8120639513))) (node (node (lf 1216014782356914191) (lf 179225630408775) (lf 2089087) (lf 945844441963970574)) (node (lf 1270064576834273307) (lf 16174948497) (lf 3522881) (lf 93467883945996)) (node (lf 11068316686594672508940) (lf 138003407790235) (lf 981891933633462330) (lf 13288128562)) (node (lf 138001394393259) (lf 16980222125) (lf 9150566931048665137180) (lf 138001394393259)))) (node (node (node (lf 1089541) (lf 8389107757) (lf 16443662547) (lf 8855419026968287068190)) (node (lf 97316511015053) (lf 119860459299010) (lf 3285391) (lf 13557309514)) (node (lf 990895282853224602) (lf 65426915254343) (lf 3391829) (lf 137448483930126)) (node (lf 105015105904783) (lf 16980353237) (lf 7526974227183351070744) (lf 14093828178))) (node (node (lf 92919001325701) (lf 12819325087) (lf 16712114393) (lf 9371900854828492554298)) (node (lf 47830836387863) (lf 43435743043599) (lf 3178773) (lf 945866983227408458)) (node (lf 1318945) (lf 5973286937) (lf 3457393) (lf 93468555034646)) (node (lf 31339638579221) (lf 14966972575) (lf 7822131141761518780444) (lf 1126030756914511922))) (node (node (lf 95118293049477) (lf 9445588753034933305504) (lf 1135045111048782010) (lf 17248124940)) (node (lf 84628054252200188107210772) (lf 8191291231262545068174) (lf 3457325) (lf 115457848393736)) (node (lf 1515689) (lf 67626072694811) (lf 3244411) (lf 10335731738)) (node (lf 16711622839) (lf 1982658) (lf 7896026204447548293148) (lf 16711622839))) (node (node (lf 113811198828687) (lf 117661167575234) (lf 1153061709118554334) (lf 10804936724)) (node (lf 120409073901723) (lf 185823505596499) (lf 3227975) (lf 115458116829196)) (node (lf 103915460059277) (lf 9224371956933029609626) (lf 6862891436130552741904) (lf 1998898)) (node (lf 138001528610971) (lf 16913105068) (lf 6862963501421172195358) (lf 138001528610971)))) (node (node (node (lf 1409392645) (lf 12685107357) (lf 139104933028021) (lf 8043618178033072422952)) (node (lf 7674638256168252833928) (lf 12249052440094493458444) (lf 3350935) (lf 15973228654)) (node (lf 52228882915351) (lf 65426781003799) (lf 3440993) (lf 84665750994964)) (node (lf 3288719405) (lf 16980353181) (lf 8043492068447412797464) (lf 137454926381166))) (node (node (lf 900812294652559497) (lf 12819226783) (lf 69827377979451) (lf 9371927876426256826426)) (node (lf 1252047979033116695) (lf 114912858300615) (lf 3490073) (lf 115459526410322)) (node (lf 270353) (lf 16711885015) (lf 3211639) (lf 115458787917846)) (node (lf 65424633258007) (lf 1827033) (lf 9297870667660967264284) (lf 65424633258007))) (node (node (lf 918820095555379332) (lf 630857) (lf 1711438235534573628) (lf 945844441829752844)) (node (lf 972878685320454280) (lf 7583965201) (lf 3309875) (lf 137448081276936)) (node (lf 163830319906859) (lf 121510733373595) (lf 3375485) (lf 11408916522)) (node (lf 1531963) (lf 16711753897) (lf 8855274910680699322396) (lf 1531963))) (node (node (lf 927837191354318991) (lf 14027399367) (lf 1056895) (lf 10805493780)) (node (lf 981886983952629915) (lf 8929188018558074372242) (lf 3195211) (lf 137448349712396)) (node (lf 12684992653) (lf 6241869909) (lf 6346391609265000529936) (lf 115462009143366)) (node (lf 1126004373065261210) (lf 1648386740367253550) (lf 8043591150937750011934) (lf 1126004373065261210)))) (node (node (node (lf 9396355205) (lf 12684992669) (lf 1135043461982863540) (lf 9371783757939645825076)) (node (lf 115459056910483) (lf 121509793849485) (lf 3547567) (lf 945849391041364010)) (node (lf 122606218076311) (lf 122609976631495) (lf 3539297) (lf 13556596756)) (node (lf 11879702673) (lf 14967070935) (lf 8043618169236979400728) (lf 1071950177184923690))) (node (node (lf 42334217707533) (lf 1564849) (lf 1702428837122097210) (lf 10805641224)) (node (lf 118209782145171) (lf 131405532717255) (lf 3293467) (lf 639585921796259848)) (node (lf 1319057) (lf 16711885001) (lf 3342711) (lf 137449020801046)) (node (lf 3825639465) (lf 2105565) (lf 6862963500321660567580) (lf 3825639465))) (node (node (lf 43432789811215) (lf 630789) (lf 16980599005) (lf 1125988426924900364)) (node (lf 50031738724379) (lf 14027448465) (lf 3408193) (lf 78074720927756)) (node (lf 11678351531) (lf 138003676356763) (lf 3473789) (lf 130853293113386)) (node (lf 67623924949035) (lf 16644636840) (lf 8043699236229295472668) (lf 67623924949035))) (node (node (lf 26939175854093) (lf 972891882211819656) (lf 2105599) (lf 88521021210650)) (node (lf 15944730714125) (lf 5704933397) (lf 3342667) (lf 93468018163726)) (node (lf 61026049810447) (lf 6241820749) (lf 6420241635954756255760) (lf 137452242026566)) (node (lf 4094124085) (lf 139654084812974) (lf 8043618172535514284062) (lf 4094124085))))) (node (node (node (node (lf 1597573) (lf 4094074909) (lf 1974511) (lf 7896107270340352737310)) (node (lf 82209907429036952849072140) (lf 181425459019851) (lf 3219847) (lf 11409825834)) (node (lf 85837127663781805736280076) (lf 134155184308437) (lf 3277139) (lf 130851414065166)) (node (lf 12819226795) (lf 16980353243) (lf 7600977371862391160848) (lf 137452510462026))) (node (node (lf 9740205152083120300036) (lf 8523341855) (lf 1684415537855774774) (lf 8043699252721969889338)) (node (lf 10182981046451145187332) (lf 1695823) (lf 3211535) (lf 16375881778)) (node (lf 8191210140627843104918) (lf 999917878962176150) (lf 3309935) (lf 16778215444)) (node (lf 8855234388183685070992) (lf 17114587351) (lf 6862900449926877265948) (lf 9224443987032766529578))) (node (node (lf 86321394720901) (lf 1515681) (lf 1144052860663513306) (lf 88520081440780)) (node (lf 963870386419851410) (lf 122609439662223) (lf 3309867) (lf 9127215112)) (node (lf 1384489) (lf 67626341195803) (lf 3187075) (lf 115459056353306)) (node (lf 12416639157) (lf 1712289) (lf 6862999529118679597084) (lf 12416639157))) (node (node (lf 1216014783430656015) (lf 179226167279687) (lf 69827243729007) (lf 134151224279054)) (node (lf 1270064576834289691) (lf 1728595) (lf 3547567) (lf 9395650572)) (node (lf 1351112876781576204) (lf 9224371956933029675210) (lf 7526956208386795044880) (lf 13556596786)) (node (lf 138001394393243) (lf 16913400012) (lf 9298140883638609985564) (lf 138001394393243)))) (node (node (node (lf 872488965) (lf 8389107741) (lf 16846315731) (lf 9150566932148176764958)) (node (lf 114908697043081) (lf 119860593516738) (lf 3293443) (lf 14093533217)) (node (lf 990895282853224588) (lf 65426915254295) (lf 3539285) (lf 1125977980356444174)) (node (lf 12819226767) (lf 14832803997) (lf 8043483061248158040088) (lf 137453047332946))) (node (node (lf 756688309946753156) (lf 17114325179) (lf 16712114361) (lf 8855419042361449857082)) (node (lf 47832447000599) (lf 61028197556239) (lf 3211543) (lf 134153975898186)) (node (lf 270367) (lf 8120901657) (lf 3482023) (lf 10066739222)) (node (lf 11363464596172608782356) (lf 17114587295) (lf 8043492070646436053020) (lf 1126010965705277514))) (node (node (lf 112710479093893) (lf 1630403) (lf 1144052310303523002) (lf 765700456734605324)) (node (lf 84628054252200188107194376) (lf 8781650092566125297806) (lf 3195187) (lf 130851011411976)) (node (lf 1384585) (lf 67626072629275) (lf 3277179) (lf 137449289236506)) (node (lf 12416622761) (lf 16712081609) (lf 7527109337371195686940) (lf 12416622761))) (node (node (lf 95668115996815) (lf 117661570228418) (lf 1153061709118423230) (lf 108862456250388)) (node (lf 120409073868947) (lf 133605361377491) (lf 3260743) (lf 130851279847436)) (node (lf 12684992683) (lf 9224362949183415074970) (lf 7600761199080276983824) (lf 966706)) (node (lf 138001260044443) (lf 1957999) (lf 7527046288075924013086) (lf 138001260044443)))) (node (node (node (lf 106501) (lf 16980091067) (lf 136905641074869) (lf 7527055302971760164908)) (node (lf 10403111059) (lf 14027432139) (lf 3449251) (lf 1999009)) (node (lf 52228882915343) (lf 65426780905495) (lf 3473761) (lf 11408850964)) (node (lf 3288703017) (lf 8523604059) (lf 7527046284777389129752) (lf 1998966))) (node (node (lf 1155085) (lf 17114325167) (lf 69827243499579) (lf 9372026955618059157562)) (node (lf 118207768879251) (lf 131405666967751) (lf 3522841) (lf 1126015366369067090)) (node (lf 1319071) (lf 14564384921) (lf 3252619) (lf 130851950936086)) (node (lf 12416639127) (lf 1826977) (lf 9371657643955939688476) (lf 12416639127))) (node (node (lf 918828891648401540) (lf 696393) (lf 1711438235534327868) (lf 1157540562351046668)) (node (lf 1269787) (lf 14027448525) (lf 3326259) (lf 8781415865796572561416)) (node (lf 163831125213227) (lf 122610245066955) (lf 3391869) (lf 108863060230186)) (node (lf 33539064487979) (lf 16644964552) (lf 9150422815860589019164) (lf 33539064487979))) (node (node (lf 113261375897743) (lf 14564270279) (lf 1056893) (lf 137449758998548)) (node (lf 981886983818403986) (lf 8929206032956583854226) (lf 3244363) (lf 9529622542)) (node (lf 846773498580123788) (lf 6241869901) (lf 6862900443329807499280) (lf 130855172161606)) (node (lf 1126003273486385306) (lf 1648379043718479918) (lf 7379517371482252951582) (lf 1126003273486385306)))) (node (node (node (lf 22541666230281) (lf 16980091037) (lf 1135041812513849524) (lf 8043618185729653817398)) (node (lf 29139004497941) (lf 13758980237) (lf 3178761) (lf 134151828414506)) (node (lf 105014032031887) (lf 118211661586583) (lf 3211631) (lf 14093533204)) (node (lf 11879686313) (lf 14967070927) (lf 7896107267041817853976) (lf 8781559999676346351658))) (node (node (lf 42334217805837) (lf 1564833) (lf 1702429936633724986) (lf 1071945231127920648)) (node (lf 819742003801809042) (lf 113813078204559) (lf 3490077) (lf 9126969352)) (node (lf 12215238824) (lf 14564270233) (lf 3408249) (lf 93468823470106)) (node (lf 3825639449) (lf 1810593) (lf 8043555121041219354652) (lf 3825639449))) (node (node (lf 43433863553039) (lf 696325) (lf 16980598973) (lf 725164211931660302)) (node (lf 50031738740763) (lf 14027432137) (lf 3440961) (lf 9395404812)) (node (lf 12483657899) (lf 138003407855819) (lf 3506557) (lf 16375955498)) (node (lf 67623924949019) (lf 16980517069) (lf 8043735265026314502172) (lf 67623924949019))) (node (node (lf 44531361898509) (lf 1663051) (lf 2105597) (lf 891801247240732698)) (node (lf 33537051025429) (lf 12544200349672429731860) (lf 3391821) (lf 9529868302)) (node (lf 11879702699) (lf 8389369933) (lf 7600833256674315042832) (lf 115462277578826)) (node (lf 4094124077) (lf 131957436039342) (lf 8855274911780210950174) (lf 4094124077))))) (node (node (node (node (lf 1597587) (lf 8389107765) (lf 1974449) (lf 7600977379558972555294)) (node (lf 82209907429036952849055752) (lf 120410416455883) (lf 3227907) (lf 1318962)) (node (lf 121506572230797) (lf 1761367) (lf 3293523) (lf 16375726094)) (node (lf 11745452175) (lf 14832853149) (lf 5829873772398985314328) (lf 130855977467986))) (node (node (lf 9740205152083657170948) (lf 12819325111) (lf 2039929) (lf 9371864826031473524794)) (node (lf 1237015) (lf 61028331806791) (lf 3244303) (lf 137449758998578)) (node (lf 8191210140627843104910) (lf 999917878962077846) (lf 3342703) (lf 909835981346619412)) (node (lf 168229171789875) (lf 14967038111) (lf 7526983236581629083676) (lf 1071967769371164722))) (node (node (lf 112709673787525) (lf 2105529) (lf 1144052860663513274) (lf 725164211797442572)) (node (lf 1253401) (lf 131405532684431) (lf 3326251) (lf 108860778528776)) (node (lf 1450153) (lf 67626072694859) (lf 3195259) (lf 130852219371546)) (node (lf 12416639145) (lf 9445732885817342951584) (lf 7822230220953321111580) (lf 12416639145))) (node (node (lf 1216014783430770703) (lf 179226167328839) (lf 115457138711704186097745982) (lf 1318932)) (node (lf 120409073885339) (lf 185823237144659) (lf 3342661) (lf 108861046964236)) (node (lf 97318390292621) (lf 8191345281055680184474) (lf 5829873768000938803216) (lf 14093533234)) (node (lf 105015911211163) (lf 16913399980) (lf 9371927859933582409756) (lf 105015911211163)))) (node (node (node (lf 1409359877) (lf 12685107381) (lf 137455330025682) (lf 9298140884738121613342)) (node (lf 7674638256168252850316) (lf 1679437) (lf 3318163) (lf 14094180434)) (node (lf 1302559) (lf 65426781003847) (lf 3318163) (lf 10066509844)) (node (lf 16040583343) (lf 16980353229) (lf 6862900447727854010392) (lf 16376512622))) (node (node (lf 900812294115631236) (lf 12819292319) (lf 1153058410180837560) (lf 9150566947541339553850)) (node (lf 47832447049751) (lf 61029271330887) (lf 3277079) (lf 111061479899210)) (node (lf 270365) (lf 14564384981) (lf 3506545) (lf 108861718052886)) (node (lf 12617973941) (lf 106390194915959185433296928) (lf 8855148809891132719132) (lf 1126030756914577518))) (node (node (lf 112711552835717) (lf 1663171) (lf 2072701) (lf 88520081686540)) (node (lf 119307280507017) (lf 8781650092566125265038) (lf 3227955) (lf 16375676936)) (node (lf 1400875) (lf 121510733439179) (lf 3309947) (lf 8781415875692177211418)) (node (lf 16711622837) (lf 16712081577) (lf 7822257242551085383708) (lf 16711622837))) (node (node (lf 113260302041231) (lf 1646665) (lf 9445881521099197104318) (lf 111061479538708)) (node (lf 837756402579759250) (lf 133605361344659) (lf 3293511) (lf 16375709708)) (node (lf 11611234445) (lf 9224371956382669815962) (lf 7822122127965194256400) (lf 16778215474)) (node (lf 855787295844155546) (lf 62129856700463) (lf 8043555122140730982430) (lf 855787295844155546)))) (node (node (node (lf 172037) (lf 12685058221) (lf 139104664330421) (lf 8043618180232095678508)) (node (lf 14161207443) (lf 114912724082829) (lf 3482023) (lf 2105588)) (node (lf 52231030431771) (lf 119311441748167) (lf 3490145) (lf 409620)) (node (lf 3288702993) (lf 6376087583) (lf 7379517368183718068248) (lf 16779214970))) (node (node (lf 24740957921293) (lf 96718788214909369626001440) (lf 1702429936701104218) (lf 725157614459142152)) (node (lf 118209782161559) (lf 114912858267791) (lf 3244315) (lf 76974940848136)) (node (lf 1319069) (lf 14564368585) (lf 3277175) (lf 16375791638)) (node (lf 12819292311) (lf 1810649) (lf 6862945485923151052828) (lf 12819292311))) (node (node (lf 918828892453732493) (lf 598021) (lf 16980599029) (lf 134151224262668)) (node (lf 32437673631771) (lf 14027448521) (lf 3391797) (lf 1071931485487251464)) (node (lf 163831125229611) (lf 122610245066907) (lf 3416479) (lf 111062083518506)) (node (lf 67624059232283) (lf 16644964520) (lf 9297996768450533867548) (lf 67624059232283))) (node (node (lf 1187857) (lf 119310502125705) (lf 1056889) (lf 10805755926)) (node (lf 981886983952621714) (lf 8929206034056095482002) (lf 3260747) (lf 82472901722126)) (node (lf 1433647) (lf 8389369947) (lf 7526983229984559317008) (lf 16376184902)) (node (lf 1126004372998013082) (lf 1648386740299874350) (lf 7527109338470707314718) (lf 1126004372998013082)))) (node (node (node (lf 40133852274697) (lf 4228341791) (lf 1135043461982617780) (lf 7896107283534492270646)) (node (lf 46731190542357) (lf 14027432077) (lf 3211529) (lf 108862456250418)) (node (lf 105014031999119) (lf 122609976533143) (lf 3244399) (lf 15972810772)) (node (lf 11879686289) (lf 17114587355) (lf 6198817663272125448220) (lf 909820591136653354))) (node (node (lf 9887797112474236461060) (lf 1548473) (lf 140204713140443) (lf 88519813808136)) (node (lf 963857191877664914) (lf 122609439694991) (lf 3195179) (lf 82472499068936)) (node (lf 1425576) (lf 16711884953) (lf 3424633) (lf 10335174682)) (node (lf 8120639541) (lf 1777873) (lf 9297933718055750565916) (lf 8120639541))) (node (node (lf 43433863667727) (lf 1459212463857270788) (lf 16980549821) (lf 10805690382)) (node (lf 1270046982769180699) (lf 16174948557) (lf 3473729) (lf 1125976880844013580)) (node (lf 12483674283) (lf 120410684874907) (lf 3359103) (lf 11409473578)) (node (lf 67623924883483) (lf 16980517037) (lf 9371900838335818137628) (lf 67623924883483))) (node (node (lf 26939175854089) (lf 50033081294923) (lf 2105593) (lf 909815645750247450)) (node (lf 51129237069845) (lf 134704738771155) (lf 3162451) (lf 108861181181966)) (node (lf 97318524510351) (lf 8389369885) (lf 7527055287578597376016) (lf 130855440597066)) (node (lf 4094124061) (lf 139654017433774) (lf 9150422816960100646942) (lf 4094124061))))))
set_option maxRecDepth 524288 in
private def p15463 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26417a44e989d2098a433c1770a91219618987da90c706c40a044a3891e0552021c0fb0086128c2434861860e217e1b08099109519560d981a88b7709442dd40e1891212e407046538caa194c1254321864202fa19ac0bd066a0c8228bc51708512176187826485b30b64134485b8626216a0a9c15309f514ae295814290b706cc3ed485983b21fb242bc2a910212156008848690a71f1c24446bd8022005c35e447b8896111c118847a8397072c2174851856a09cc134484f802e1c5a426c341060e212e20682f69093052c09f4847829606d40a048458f6a1ec2421c28510831fa41744837906e0a020c1c183107f051c09f483d81e204dc08383c69077141417341538926054a41bc83709ed20e60bd8152906f1f34173482990520a0a41ac2a5021e01d2419c341050920c60e987f4905f074c077482d86820a0a1c9c1e507251ee615587b905011ff63e882e68fb7032400780b1095e12223e0c49108b313ec140411d828604fc08e81eb838e06e20f2c1e503d50e4e204844d089611a422c824a83d707ac125421d872608740864603801e12322abc0110d7d155618783130e5d15260d881428a6b0a14296c3070a470a941364513832204fa288c34908ea076428187cb098206c40ab81770285010603c800d090e128c020450f8f82120a27ec24d048d13661a481d9050a06a426a84fa88eb0d2417544678556099a229c4750aa9081e23b8206885311dc2144105825e0412201c47308cd04ce23a8452810f04cc043413188f2100a066c1310199032e09880ca88ab11d422a445188ea1142248c4d90921135626c84d48977143c25d44b18a1e12c2265c52d099513862ab84fc8973148c25c44a38a6a128a24fc549093d0ebe28983ae89bf14441d7423789c208da240c4df046d00062408000892312440004483890600022ecc04b0fb511ee23d85d88abb04ec30140858266021223fc4790ff9024e09d8092812304ec048408f8276023a084c13702110a261278288825304d40944125826a0492179c25105e50bc612882f084d709341354269849a09a217ac25105e90bde12882f681a704e406940d182720342145c24f051511c623d8470885f11fc2174123826a048a093c135024d11be23d846e88db11ec236446b88f611aa28dc1390ab913460d484d102a9138e11b83af0a36138a272c23709ca138a3f6c1a902ae13463f684d081130464037405581120152415c28510531fa41754827861e0d1c3e9482588160f2a295c1b10351145616983af0a2a14b429587fc9047061c03a47e784a210341e544f9887a1f9c27c482182de0572244c4890001207e0058008903b074c3e5481b80f2019240cc019048d205e3da84cc902b03dc087806690270d2c1744811862a099a407c34b05d5121e2438000851b0d7c14645378a4614da2a6c5230a99203604c83648a3f147c133480b8f860a12404c3490fa9201e232843c900b0d34142451f89d6119429a851f07ed200e00081570982121a400c3110fc51ffe21e87df05d51fee04a811901891fd604a811901ed131e263843d09b215423f1c26709d30004274854909051f062a487f48b0b11941fb451d8a9214722bfc57f0b0a017c2bb44a78222019c00087c1094d1f6e10d810c8c07067c04745e787ea0a043dd85248bb30e7c23842dd85ba0e0c1e3410d826e04322aec0b7039215722dac0010fb6037a2aec33501a114660c3815e89531464254408583320b4c04244bd8aba146425e43bb8776179c2ec80dd0b690eee1dd860301b218ca3f0c24d07951ece12682bd05191a5e126809708161eca308c7e308050eee06d80d70c21091e04a80088487091c12181af07761a5a259c519096514fe2128533899a13762a4853288fb0d1c3fd441b875e10a428b8512878305341eb43bb88fe11f41e083bb0836107c205830289931f842644495846e137424a853f0851125e24b852a8ffb06641698402840f081c22a4555841a0dfc21484550a7a12d62ab85548937126c25a47fb83b61f2a2a2c2eb0a0b000428285230911127608c80f0804f000401384810a8a12722dfc31d04d916ee04c80088417082c10081fd0b7d082e2dd820b0bad09b6126826c821704dc08547f9826e084c113824a8fef10241e547f589d20992334c6690cce092a26dc4db046d1f6626387d904c51fce0ed81a88a37126c28d4517892a14fa285c5570a15126624c8517075d1586265852d0ab5157e2b0855e895b152425647f18f1a0d243c244d78aae135a3f7c503096f14d425b464b8c96192412547ed8a46130a3f5c28f05011fa627a85028fcf143c2a747e58a6a129a279c24f0519121613184e9090a13cc14047e3846e14ac29684de8917039425c848b09ee0a123f0c5570a511f7e281854b8a6a152a257c523095d13be28784ee8fbb004c3e780010fb71f0425b44938926131a247c4c5091b0004247848c8f7b0a143de81568fb3124c27844a58a9212923ebc7d104cd1f5618787d384ce0bac3e8c4e90a92140227ac53509e912ae2a284aa8f9f03ec07145078a1e141a3e6c5230a091f2e17581a90f93141c28784d28943151425047c78a4613423e2c2830f87000427a87c18a6a121a3dfc08900e11ef626287bb8a1e13e23dcc2670f6a13ca3dbc4c502ad1ed62a484e8898314d426047b3863a0bda3d8c2a904cd) (q (ReplayFast.packedGroup 6 0xf741f0858f04161152041c1150b1200742ea81c3065a10a200fc1150b1200742ea81c3065a11dc09d8135025603641bc8575003e163c041834d068a021c2fb83dd0a2a17f2043c2d10072137c2708292810704d409d85750d2a20f408a81370852150424b847f0bfa0f741ef80570bee17ac01d865a803f04542c4801d0baa070c1968452803b1a5441e8115026a04dc00e801f0b12021c06c84e30776020c218809d0bf2027c33a409d826a10542f8809d0ce9020e09a8137022a20f400f808701b2138c1dd839508e604ec2ba83790b1204ac20884130bf217c4194809f037a020a043c115003e162441e813b026a04ac09b856b0b4a138c1cb83bb08e6021c20884130b9e17141b98329037a0284041c675069a0d2c33782fd022e143428586450936137c04180cc810f04d409b85a5044a0e5c09d856b0b1204e42c7843106ee11442a9855b0abe125c20183ed08fe174c1e783cd0c7a16da00fc83d022a04ec09a81370272036c06e85670b0e138c1dd8435072a088400f85b3040204cc2a9855b0abe125c20183ed08fe16bc1e783cd0c7a167a00fc135027204dc2c38411082616ac2d180a10ce9007634a883d022a0ed409d8135026e08f400f8593003a008423c846d077608840d68571033211fc04385310a5212d4081820103f604042f241ad88f204542c9813b026a04ac06b81ff0af2066423f85310a52139425a81bd0be6104c3fe860108a9040e0958137026613942f281bd0203104c2e44087826a04dc08a883d09c60eec2d6821f0b2604ac0eb843303ba104420985dd0b9206f405084db09ae06b200ec01f0d2a20f400e4021826a04dc2f080d70c15007609a8137022a0ed411e846d0776164c09d8139080a0f3c1e68033010e18bc00e80210b05021e09a81370b72035c2f4401f8d2a20f408a8135026e138c1dd801f0c8218b200fc1350bf604dc08a8695107a138c1dd839908e6088c09d85810272166c2e8812b03320b4c23f852f0a6212a4080861307a6188c00f832b010e040c24c4101803a0704043810109c9190609d85810272166c20283cf079a184c31ec033003a18be320863f08ca18f22f1c1150bc618ba3fec115026a04dc440461d88da0eea307c2a91011178e09a81370bc5183609a8139000602fa2ffc86d0891175e148828287f710141fd4563858213ca271c3b5047a11b2259c4650849045e14e828a822b04d409b80f30cf1044e3fe826681970ab40bd8152810b044c169819909c608dc07f8103095212cc04281110195044e0cc8117022a044c11b84a909661832111c563026a17ec09b822504460eec30e83c3076a08f446e81ca8bab04d409b85ff01b217522c7c135026e175a2c4c135026e04e42c480d90b1d183604280fb0195178e2f180d70c19180606b837f0c1d164e09a81370272164c06b858c886704d409b843508662202218c135026e10c42ebc5d70c0123a60ee834d100a119427c40d1829a050401883db03920342473c337078d23961a084f291c70bec39048e1830e04fa46fc17b07e923763fb846c833f067c04942d784d60b5c13648db842e06ba425c28b05aa13ca41ec40908ae112a24ec2ad10150a36001849c8317093c146417f831605fc12543a185aa103441e840d10960e8417a48d985f60ba246bc0190011235617487df0875234e001805291a305dc2c248cf83120ff2466c3130f95232e09d813500dd232609d8135057a01ba463c2450482092411e865306be191a334c241048a092411e8668918b04ec1de829d01cd230e1228241049208f432548b585b622d20e6c1cd038a050210cc21704320faa460c1190fea02540778387021922fe13c8268875f0aac3f1437b85a20dec1d74337866e0cbc13548bd85820a2245dc1b7028522e618882e6916f061412548b5833601a40474231875208c216ec28909e609a4136839b05b90e9e1d3823290870d1c42148b387220432458c191028522be1a382ea915b0ea4237486d875221b20e8c1d1017904f60a4813c91570d1c41548a986ba212a453c15f0422056a198c14d027d0b7619882dc914b0ab414241e382da042e0f1815c81cf05bc41080570426039c08548a382be04fc0ad8227038e06721d6c3ab075a0ffa0cec19d0422092a450c13b026a227e0c3806c8fa70c443e9489d83e203ba44dc18902850e86197812587460f1a075c22b074203ac09248998336056a44bc3a5046308c4236433f8346024a068c33f01a122561ae828a9127062443b4891880a0ff241ec38307120bd21c9c40507d1090e12183928ff3090c41e41e58486079216ec24305b91c4e12187f8878f090c1e3424b8486092a0fbc1db03be1c4a0fac1f5047207da0b4c16902b5223e121815b027e050c0b481c7049522361a082a509e52206440860e8baf03642eb485390a606a2445c399044a138a2f7c09906c203c22f5c5a10bde036c2f5488983da0572295c1770a55221e0bb87ec910b00642dd488383be055a440c63101ae179243fc34d03be1ef202ac01900a91ffe23287fe90fb0d7c145448585561212210c46508411ede30187b690f705bc151487983da20820a9c1530501131e263815690ef05bc0ad40b98172049243ac4b509bd21ce0f6815e90530d1c4144871801a1232437c29d051121b61fc847090d70e041b542338466049a434c40d06c2) (ReplayFast.packedGroup 6 0x16243be458d802212322c4c7870f1a1c0c1a6849c83af0d2442081d688f3134c26281d908f1161e0ee834b086b21542448545096e1f1c21a458382f6055a2a9c2b30572154c1e34581868e14d6248854509f614d22bcc1db10a50fc61f8843c8aeb0d1c0ed87bc8ae31f0c402456b8692202a2afc50511b1114e1a384528ab7035404d4103847a0ef412081f302050e161e380a1053205f40c2828b04960e140b683ea8aa70a641a9828a8a87142c209833f0dee15061a3849c88ff076c23f452f8a5e1222265c50b0996226a29fc2dd01420a9446840c38362030a29ec34b03ba10ce0888433091114c600a848c8a5f12bc059452b8e96025439c452982f6220a28ac4c102c20df2286c17b1005088e18982230ca9142e0c480a089cb1cf404a872a89c71cec04a874c89c30ed41e1832489bf09f425a43d387a61d1205dc0bb0281136e30184d7898a134c23c40d184f20342265c23d048a06e225ac6670e36070c38f44a9845a11c2163c2c703220ff224dc8a1030e028224bc1d903ba1d82162c2ad058912563a680990f190fe611a83f91159105620a8736892707641a48511060e09b415284d910ce1ef2240c1d908fd05260da814888ff124c26a84798a56055a23bc1d303510a8600a86ea853f0a7c15042c582f6129a0e6c12d039a06ba15bc2c5056e0f1a23ac363022d11ce41086e487330e640d4446f8692142427d853508e911b61a48453850a1fa446c445186c60a2a21ac0e5015e06a2219c4b901c9099e2798267051510c615e88c905b910a60d984b288370aac4054417882e026404b8728882f1d1404a8732882b02543a444138e6202543a14411829a144a201c77d01321d0a1efc1db02ad0f7638780970e390f4e04c871c879f12441558458879b005437443bb85a61f4445c43b9802a1b8a084c1090426086c0ae43a1802a005c36f4063894a018a1ccc0e50976134a1cbc177054a129a1cac36309e50df60ec815486f7050409f83778362221a1bac70f012a1c421b9c3410f950dbe3f1888d0a890db6278850903590d1639f80950e590cfe39a80950e8d098e1388262865b06cc29f432b829a218a194c4d50aa10c16188850e81af0d2406b42fd86221f5c45c42d3862209920b3c16702b90a8615083c685a32104141429b863a09aa08ac115078e0acc144429389e60a241cd838306d1099e15c81148063000c13c803083f70a740fd886e844b04dc09d8050842f0cbc18241fb873a224c0fd83b9059d04b610b820f02b9033609680cc84471f241734115852e0452110c27104c9087e0a181eb027d082e0a68140824b13cc425812483a306d40e88140841308a40a1420587620ecc1824149829205020cdc2a911d102460cd809084030c5c13a826a83ff03bc1b541fd8312229a0b8c17302e2092a0fdc39d1126039c16d82ce83af0d2414141c385760b720e0c275063209aa0dec38107120a2a0d6c267111a0baa0ccc2a5117d065e1ae8895074213ca0b1c27904d504ce1a487c4821705ac085412b83ba0d2c3e5411585360f1a081c36900390406152886e81b70c4441d40d9918a045a06bc50505d10336239888a8143228c0a1409d8666072a043c2e3067d02161c685d881070dbc1d8836c80430c54132401f86fe115200ec695003e020c010801d0412081410686170c3218c420b83e30c520964312401d803e04d401085fb026e045434a883d09c60eec112801d0bc604e42cd81c3065a04ec2c084770256021430b81970929021600f80210256045409a85fb0276160404181390b3600742f18477038604dc34a883d09c60eec112832d010a18b41cc83df07c21ff4312837f08aa0b4443a40218106007400f85e3022a164c19681c30042114c3fe4021822a007c095801d0bc6020c0ff8593038604ec09a80d70af204dc34a883d09c60eec1108087004211dc1ee83df0c1217ac02b8039032e196c24081df0996058a043c47703320b4c3084083803a007c2f184770d2a20f408a813b026a04ac09b81390ba215c42c685ad065a070c27183bb0732020c0fe820103f616f42f285c907c6105c2ed85dd0a2e0dea041c087026a04dc00f85ad022a1a5441e84e307760e642e8821f003a178c09c858d03860cb409d857108ee04ac04e81970332020c2de80210ffa0f8409985db096a0b441be84de813b11dc0958494810f04d409b81150d2a20f400f84e3077617442d6821f003a178c09c858d03860cb423b812b03ae10cc24a8083826e04ec2b885d1022a065c0cc85bd07be008200fc695107a04541da8135026e08f400f8083086a1872041c115003e036c09a8139026e03742c3801d0b62070c19684770276159c34a883d076a04ac11e80830b4e0b441ba84290a82150c24b849908fe0e542d783bb080a11ba041c135027204dc2c385b103860cb42148137027604d42b3853d0a8212d424b809d0b660f7423f85ae803f007408a813b026e16242ea832d0386007c2b58083010e1734214853d0a8212d424b847f0ba60f742c7809d86ee1142043c135026e16941cb813b0ad616240e1832d08ee04ac16883750835020e09a8137003e16941cb813b0ad604542c4801d0baa070c196847702560d0c04185cd05a2106a041c115068604d409b801f0b4a0e5c09d856b0b1200742ea832d08ee04ac041853d0a8612d424c82d30ba6))) (q (q (ReplayFast.packedGroup 6 0x10d622081d9092610d41a587ac888311043cf44af8e1a161c35d4495849e1fda23cc2a511211076126800888271e0c3c281dd044504ae053812b0ef50fa6127800886eb0af4136436f88ae0faa1a2c14d07b10cfe22b83e681ff0d0446c40db861e1d7a05ac33f05f6005c06d8007016a03fc3fb8794816b036c05a800701f90cfe20980da85a70c3c1b741b59142061c28c88e102b607a40a5819c827b06d409e41fd881210720c9c3bb0622064c41d41eb854a11e207ec7f70eed036e07e81eb09c607f4169801705f6036a169c1eb0e4907f61f481eb83d6005c16941eb81fa0dd41a2849503d6076c16982fb01fa07f404a874b061e0b9c28085090f6a135411084af035107f6169837503d6076c24a82fb01fa14ac18782e70a0214243da84d504420cfc0d441eb892a0dd407e84e506ea0b4c17d80fd03d602540fe874b061e0b9c28087b509ba088425984af86561b020f5c37505a60bec07e81eb0a560c3c17385010f6a137411084b3067f0cac35f41eb83d602540fec1fd067d07ae0f5833e892b0dd407e80b50e82025439744798dca21bc3b2437585a60bec06d82d305f602d42d1877885a703f41ba871708f20b4c269849503b61954391449588f203f424a8374895b0d1c15487d2892b1c5c18882d30e2a14e405381eb0e4610a438f42d389de141c1698255117107ae0fe889b0312057c09f81e703d510561a081168777097412b83ba81fb03f420a8481802e1c9220ac0fd0e4a0bec20a80ff0f31105607e83e9816a1dea07ec0fd069610dc38b40fd87d2105407e85ad101e0c3c3914415882a0fa438a81dd069603540fe871f0e4611fe18787fe81fb0bec07e4437802e157a0fec1fd0312057c21b814283f707ec08b43e987d211e605a871882571de42aa81b3025511560d988cc886f089c0f943e987d202d417d80fd0ea90fa61a588d90a06152c27a80b507d21dc43bc8805086e0a9420288ce87d30d2c46c85030a9602d41f48779086f1d8c3ba81dd100d0fa61a588d90a0612dc05a840507d21d8c37381dd0f9d064e12a830481ff0c3c41d40fd8696204c0ef850311aa12dc26087cf01c6220c0aa80ff01fa064c22a856102c902d617280b481bb115c1f240c388ca10da05ac031109e00c405a80c305f6168c3b640c3816a0bec01880dd08f2030c3b7447d85f6035a23cc031000e11be3fb876a88a705b40f0815c888312442374329874a11aa149c34711b10376018834481a3119426340b580621c5a04dc329087900c606e80d1014e026c06a8293016a1e2c0d984cb0f0e00c4365868f07e6028424a81770c061f6c29283070a461612068c0b50526037400b80070f161a3c20b850b0f0e126c24885270f121fdc3c6853f0b1100c6001803101a10a4e06e8293014e02d400180d10eb2163c1f9c47f0f110a4e06e8293002e02d43ac83d3891a11e2149c0b5082d097e0b78821022e0a7422083ea81bb037405a855b07a5037605a83dc8187141440940b5818602d400b82fb0b46005c248825f0f061e542c0847f0f3102d605a8293018502ce18981b30912151425787c70166037432a43e982de0a741f44293814e132c38f872303660c4c14985090a760b9c25988e308fe1c92149c4d50caa074c41086dd025b005424840c3816a030c149812d07e6105617d88130b3e14221f9c2fb002e124406b825f0f0904b61498017000e14ac1e5840f09c604b404a86790142142c0bb817d030a0cfc23288470496117c0b683e708020fcc1c2c48d0a4904b614984e3000e0f2c207849b002e026c33b854305ba0acc15c8553025a10ac13a83da8527001c1e58409082a035404d81e30d2a0284423817d116d030e06180b4825b02840c2817d02960e14125842b066e04b422f841e81870dd439182930e3e104c39281dd0696166c23287ff087a1c6c18385470aa2147426a853f035204e409a80c30ced104e23f87208527199c28540b5816a0a4c17d801708261a143af81b306260b9c3ae850108fe13743b084b30eb6070c2c0875688270bec0538003082606cc18982e70a02142425684d50caa076c22980d101621b4a229c1b3014e000c23f80d110ca1b3a209c4130f3211fc3ca44138006029c06884db0da10a4e14980b4858f0fa420083f48577101416342938e461c540d9831305261c7c390847f0e4a076c25985330ca90a4e18981b3000e0fb41e584b508fa1c942048720816b0a4c24084e7016900c60a6803102c502d605a85af0ebe1d5c3ad875d08fe1d8424b859a816b0cfc29584e508260aec04a874908fe1d341a3845303b602d223fc0070fed0aee20980070e6e0aec3fb873a85770d1c23f850911b10a4e00384df03860aec2c983cb076a0f0c1368409064a025414944df8902137c17d80170b5e035c3ab45af85f6001c2498781079610243c288130b5b141c23c44df8826001c1e5801709be02543a484090b021d3226fc7370812160439d44818b5a0dd4391871503b2137c003871f0e421fdc24087250aa20d2c40344df87da137a2d6c3750e2a124c38d45a58fde1f3a20ec4570839168e189883a8b3f005c248455b814e156a273c0170922097e17d80170a12139c46c82e706820c1c145826b051e09bc12f40b1819202c22cdc34911d202d629687fe806302d401845938d2a070a2c7c78d0d96136e0ed84da8b13) (ReplayFast.packedGroup 6 0xee09d8135026e00f401d85668207017c0ff836f00e61ab409684fb01aa090411e85430bad01ce09d813706d6123c0ff810300ae194409d813700ae0354120823d0ab6190c2a180728ab703542bd8241047a10cc2a1c3410a850dae1b58103091f04ec09b858711850dae09d8137029e07640ff80570c9d056600b8644820704ec09b855b0c9903b61a6843280e704ec09a8491100613ec0bb8285054a01ca01cc13b026a04dc2f685a1007215ca070c6a90ad219f206cc11101c1017e1da8135026e0f14081805f01b2074c077836b0132123a06cc05f02b203642b4857b0d4219bc00b848d09a6195435740d980be05642c4834101b203b421b866a81db15ec22a84370ce50366081805f01da010c0ac858901aa03642bd86a3118e00542c7c48d09a6195435940ed8206017c0ac8589076a0f141de809901da0d94247c4770062057c14488a1091d162609a8137051603c404c84a3816a1aaa0acc1590946002c00b804f0c89128e081815909461624429864e8b1304ec09b85868947040c09d81370946161e0b78056894715ec32781b30cb1056602f81590362005414884a282b304ec081813500be0054148827d06d615ec09b84a30b0e02a42bb85a7006e05642f64587827604dc09c858b0aca00dc2ca815982b2050a251c48709ea214c3538283026a04dc1a0834701e20264351436b876a04d409b83bd003a2034077426784ce121a02fc23d048207cc08183b5077a00741b5815f0512017c251840b076a04ec09a83c5113e06243f082ce894708f412081f302060ed41de801d06d60a2425180d90cad128e2bd823d048207cc0af8177054a04ec09a80150d02129c44f866482071a54120823d03e20914124856d02060bbc23b84a30aff02d432944a3802a15fc0b080b50d6a1a6c0ed84a28aff00741a080b50d6a1a6c24881db0aa210ec22783ea8afb12342a7456d881615122b4c0990ad1089613884e880bb00642b6805c800b0014112457b85da19da2b4c135026e15a22b6c02d044915a61af80f0891f06241674477816a1a8a02ec13b026e0064029405b891e220a02cc13b026a04dc02d857f00b2185401b85c080b3016402e8606864309c4287404f827604dc112804f00a50bb6343832108ee15a430682ed0a8915a619080970ac30944004455b83fe015a23bc241047a007423b81f30fce0c822a2c251079511de09a8321012e04dc07844438a8a12341a084d308ee0072190c32106e702d4347432186e60f0c1da813502720c821b9c6950d1e04d409c80bd017e0c1c0d8824d06e61fdc02f4373826a04dc07780f103a60dca081c05f026a04dc120823d1139017e1da810280b704ec09a844300b6156c01e857300be15ea2adc13b026a04dc2b4805f0acd016e09a81370076016c01c85a08887156c01c84428ab704ec09b857d007a15b2057c4f510a902b609a8139015a165c2c880af0b3902b6056861f015617d2056c0ad015218122acc2ad02f616122aac311062a1aca221c135026e170c02c85a883ff09041248175005a07fc177c13b026e234a0ffc249048205d4016813b026e014c0028249048205d40ff83ca80df01bc31b4153876a0ef41b5815280870ed409a8137077a03c407781ed06c900b614782ef008600b409d8135113e058431d865f008205bc324402d800604ec09c814d0059010e17784430a9a093c0048667026a006411e824104920914325800b02c20a3c09b80430cf203bc0ac83308887110c2a6c2ef078a0ef443d444385de05bc1fec01b07d10bbe0278241049205d2165c017002a19120a9c01d048208f40f8404f809e0a74345404f82c20a3c1da83c5077a09f4151816f07c2013c17786850d12110c2a6865f05960aac0a9817707f9110e1da813b026a0f14036806f03220b221b3c34103a600720ffc3b5026a04dc12083bd047a15541b3840d03e207fa1b3c3b5026a04dc1de836706ca110c077455587860ed409a8241078a08f400e87f903dd0bbe12687e1001202d43478241047a0bba2a6c6850d26032c32f42ef81320bbc2a1c1ef003914fe45a80328a7b08a445d453b8342024a28bc1df03b61cfa091c22f0182048a1c7c2a3071e0f9a171c40507b107160e281ae840f081c28b855883470b8c0d1453386260b9a180c301095d14ae00984828a47115c41e8447073e0e041b344db8b0a119426d418f831e22ea290c4e70e9a1d141a3874289cf1fc41a6834b0ef913963c98747069a1dfa271c55506221de226fc8e7059d04960de812489b710f42a6852086d30da404144d58a3a1612265c74b08ca1d1a1b4c36907060a220d1c1a3011d12be20582f488830c6406980bc824b0cbc0924435841e06ba16cc27305b20f52133c7e51035039e14e80e7022d045608a835904cd019e033834103a6104e08780f684b30d0407b411584ce0d4c08a413388121f8206bc457088902ce0c980b301ae005c12e825b03ae1c9c12687810fee02cc06b825d04b6075c20940d7888204cc12687f701ae029c1728325016609643c2834b03ba115421a86d884b3126c3c2853d0e0104ce059877101af035c12c8132825709e41ed40b38326093c05a881f0996110424a812b086202cc257853d0f3104ae22084950255132e05382e5064a04ac25ac4950eed11060598794864b22fc0b18279029a0e8c1ed83330649)) (q (ReplayFast.packedGroup 6 0x11aa091c1c305ed02fe09180be85c307740d3409387060e24178404783420b84023802901250d3e232809a840b0bdc178840b040902c629c84b101610cee14a82b705120acc14c433382ee0cc214fc2d7066609aa14cc355053d0a5614c829500910ce600886ca866709d4024432d861e119a191c897046209b2181c2ab104d0bbe187836c85db00641f44175845205d216ec89107260b6e15287ea856f212c15b828a85970ac427442c3816a1d9a075c0eb0a320a940e981f2856f0a6402442b580261222151c5490fe503ae279882301d6146214fc34f0091031622080c4817308bc05c4139812e04e20ddc523039d065e19d8196832b06ec0ca4063801a018a016c0950059071e05384e2833f10340cf4007800e0f2a02ec1c700b90a360be8168850f052c21683d68507064403a410383b2040c0ab422d88ae08b213dc1d9100509de158824b85521c02124c0170e4508b611a8229088d083e1d284a883fb112c1cf8446839f07f4107840908ae10640e788da841f0dbc22b83e705be102420c81fd039e083c1c1822d00920e7c21a8446845b115c204842b0831083e0e780d7107a08b41078407008509161a4849c8137026c32a42438b0605ec26a84be84830d2c2d28812847f09c415484e8844f0934018800882d708fc0b5815a8413089c104421988be086420f40d78812035a11ec28f06dd001600282f6821b057c3fa8213021904961618124817702ec135423b87120122048c2db012108de18782e684570b9c10ac30702c508360a0813f036205dc42c420785620672031c07900c6120a101c2f703ff0bcc13682d7073a0e0419b8048832b0654101823683e7204440b865483cf03dc078821311650246034809083c30ab41488280825303c409480f4839321843c2415b82ba056c0f381e10391079618c827704d507260be80428387001417a41bf823603c20cfc35d05e90676408831509da14dc214410586fe08340824197877e0ccc13582ce82ff0e74166405d844e01720bac2150085007e106801e825f04bc1bc849882e3012404f831f04d904a6115812882bf0a34123403d85c200f20acc8510402012418d82c304d9054e1ca887306c607b42ff413b85b614ea08fc011002a1ada035c11f023201ac0af88a703e504e6425831d00e60af415c82f1037a02ba09bc32d0ca904d621e815708c605dc1ff412d868e076c42182e90a0613042a583f102ad049615a80488247048c093411591c61e22081c4c50976038a070c1bf040d037e10881ef047605d206cc39d04d9008605f80c506720082069c1df098d00be13c802e800b001409240af800a137a056c005022902ae002829e8153001428540a1800a154a04fc005056d023e002819680e700140e1406f800a05c202fc00502fd0176002819c80b3001416e4057800a0282029c005111d01460028242809f00140f24049800a0f1a021c005049500f6024819e80770aac2744039861e1ee201bc08f0aba2262016c1190ff602fc010c1c901a5007624684d30ca9001601682ed076a001401085690786007419180d50af6091409b83bd047a04e405a847701c219c418181b90aaa1acc0d985cb0b32027c310402d803a00dc00280210ad215ec09a813701de074c016858f0af604d409b802101e20d0421b81930cd900de005804f059500b600280210ad215ec34f81930d4500760028021003a04d409b802d01e20a1c1368005004215a417684e0805b00140108569006211da010c0050042232432f8005003a0a741658679048a0904124823d0076199c07d864a80431a24002801d053a04ec09c82cb092213c4016802104de00e2010c57b00421a62016c679005a001400e829d05960f141e1827b0af6124427882ed076a04ec09a8327006e09c431c863f01f6204401d82a500dd00de2bd82ed048a08f40dc80ac805b001400e829d11850016002801d007a0d04021828f0d1618ec0578282800b007401683bd078a0a8c00283cb078a0ef400e82a3006e2084120823d03e615ec20684090d4a1ac40598680806f0f141de801d0546054c0168005006d010e00e83bd078a0174151403d803a0f0c1da813b026a04dc1e283bd054615343fc800300a100ee2bd84890972036200ec01d002a002c09d813700a6056201cc14d0065007600e805f049e00de3fb8694803b04ec09b803d003a00dc323805702de07fa01bc01d00be091409a81370482092411e8039006e17bc177857e8073007402f813b026e07fc02b836f0cad00de09a81370bde010a00ec03d00be0074148867f006e07fc1b786ac806f04d409b85ef0946010a00ec03d00be15ec00e88a103fe00dc01c80ab0152124427d803b06de1a0201dc135026e17bc01d84430d0d00ee46582a505021aaa01cc03b007100de09b8139006e162a00ec05f007a01cc24884fb01be07fc1b7869d0d5a0a0414182a50682016400e817703a6200a06fc57b00be00f424684d3092213ec06f8103003a074c33d86550d05040e416867e81bf04d409b81ed0bde0dcc0774073826a04dc32e807303da17bc07780b50cc501ce0ff8072806f04ec09c8595006e1592039c36f0cc900f60398487096e040c45080df052200f206fc57b0cde198407d80d98222037c1b380d8807b197c2bd8135026e04442d380fb0cd100ee09d8135026e00ec2d380370aed) (ReplayFast.packedGroup 6 0x1ce439d8731041a07641f6846502b20d3415280d104da09a41f7832907a218d204dc33f026e049419f813701aa07d404d876f0eca1c5c0ef8465069a034c21e81770a9e0cc430186c4813706cc0ec87ed03520dec0bb84cd09a6133c0a1884909ba152c19181b9047207142c6815b08ca035c04d84230872186c186834301c1056e0a686d2826f1d7c3a984970ec2056c3ab41258eda080c35e811b874a1e62034c0690065035e2328136817f217c1b080d6810b05dc1514003810a000c0398765000601cc04283b1017e02640018073010a1f9c3c2811b00e602a43ab818f0f05046e1e68011023502fe0018073010a02fc118411b87ea1b2205fc0730fce1e140ff83568007000c21940af80160e5c02c400382360de4001800b010a1dfc3c880af017e1cd2057c0850efe023c3c980a708561d1c1af887d00b2212c15c80ae8237106c1bc811b049a04941e5812988161e52092c003011e04a4232800b0732049402b805902ee0a941c283f6824b04943f0412987021e5a08dc08507021e0205fc003063a0b5c14d85bf0572046c1af80bf053102be0948391015e012418b82f088670e043b5442b83ba007220dc3810e0d0de61bc833b80b20ae4100833a8833077400e8790872f0e5c02b441183b214321d9c1d900390ec6398826b0f010e6e3b287010eae1e141ccc1db0a190de6042841d012e1cc42dd82310fce02143b2871b0f0a005c1abc1dd091a134c1a7c6550f050cfe20687e0867b005c38d431b80221b32042c7e701090c0600b870e847f005c38f4085847e021416ec31d02c50b3600b871482230044362408582221bdc13e808500160b3408885bb04621bf4385870903ba0d3404d846505c61c12166c111010a1ae400786f4847f1af40424111810a0444172824d0aae005c00a83dd11ae1b82101c14d04190446042884f04060214240800b04fa16ec118811103ba0d3411f848b03660ab43c8423f8222065e0ee8196840702140ffc2e30d79065e1a68398817f0cf405f417f854a2012042c7e70109033e1d980ce827309541bc411b827216fa082c0b5082d03b61d9819681b30e6c06c409f802208fa049c40b0602080c18b809e810b024c13e8085046203b418e826d054a07fc2b8879681db041408d80ed0dfa1bdc38587090e0a07740adc34d069d03b6082811b04a20f2c2058797069a1dac0ee80ed093a1cd208dc18911360c8c1fd4105820a0c7413682a50ae21d82082c753092e1d8437d80ed0e55021613e825105ba02141e58201063502161288099001202a418e826d05ae211c166817f02b6046c078808502090c6e20581cb05b204ac128809900120cfc18d8356867f012419f801a85bb1514092c40b0eb9024e049812482b3201443f84f702ab05dc3e382a28127025c18e826d05ae09f4049817f040a0b32092c12504fa056411882dd02aa0b161d2870a82ab076413e849108660b14246827b09f61394262817702a90566092809902b212442468487074a13ec26287e50e16019e4528583055a05ec033438d83a6205216ec3a50e7505661d2879302b20c043cb415585ba05520e5c42f0396052c0a0430181320c021abc35704090d461a0880a86030d441804125871a0c740ff876a812708040498124871b1bf4396876f07621cfc3b68411071a1da2208c09902b20d44180876a826b0a9409a43b183be03b21c6c3850ab10cfe04c83b1020e0d44094410d86c20434434409f8636027a086c15f071a0432107c7f70f5106ee222820f0895037e20481bb01be0cfa12cc10f04b108b61b7833f051e10042f341fd88ae10240f6887303fa111c116847081af20f410780d687ff100446f422d881208b21c1c45708f502361548382805f0d2420d4019803222fc0b1802f0746023416643f5849a235a1f8c38507e90f8e20481ba87af005c38c43c7811e08d6206800683c70ac43f14169848e01340af415386c611440f6887311120f8c0a982350891017e0f1804300be05a21e2c6d1001e1c8a1e1c00b016a0fa21dfc75500e61d6a0d6c50709de0c3c0d643bd85f2073c08a43b580160fa21d4c0170de90e9e00b871c86ff1244177875e8633093c23740cf8632033c05f436d861e0eba196c40507cd0c0e0c0883e846308c41bf87430e960cb43a6830306d6209c37c8747054a0644448432d861e0db417385010f6a088419687b10d821be42088746873f14b4457436785220584020423186fe1d041cf82e50e86126c37c83670e9a14841188747055a210c12e849c873f1cfc3a1873d05ca0d9c04181f50e9a14840ed83a705c61af41cf43a78e9a132c1398633054a0ca413643a583b60e7e2bc839d90ce200a1c4c6bd06ef082c1bb833087071f8c426880a80a722ec453805282570534095438188161f821bfc37f0e9108c6118889a831f06cc2bc409383061014423818f012e0c74021809308c20f921bfc56d0e8909ce27c8284813f0124139809e86f3097401d4373802e1c421b6c2f9039e1d221b5c2a9104d0b760b082dc84d70c740ff409f813e09aa1b3c1330e9108c60c480c187f608c444840bd817a0e9c0604313862602c605884b285c7053413c82e284430c3c11041ff8816025c0ff8696813f027c13442d5801614d211dc2d50475041618e809705e1007e08284bd003d0d5613886ce813f0c5c04f41c38752)))) (q (q (ReplayFast.packedGroup 6 0x404380817b0562004413d81c9046104060cf8765033e04040868203046104360cf801104a2040446b810d0f0a076c1bb8100821b0944086419f8202099c0088259033e09a41398517032a0ddc37e419f881a0d740cf88a903760e2c22b821684d31dbc3a684110e150966176808f06be0964134426b84d60652139c76d07321c2212cc25904d7076c0b442698de61c2c39282b102f614ac40184a50719099e080801105da07ac047824302d10966199880284870854101874c83d70d7c08c81e710f9040608080110eca1e0411480bf03d508a63b283a50f09011608c87f502be084c02281f1045201b20f5c3d3046104060808010832b0ac41214193904a1d22080c10107fa00d41d286c504e207ac274415584a20d7c0aa4101811e1b4c13883fd020213a20b4c251104a1daa0aac16910f90046008812f847e1e1c06d8790802300440c98759025e1df43b382ed05421234262878902aa12543c64193832a064c180825884cb12543ca425981b6064c39c4195832a1d64008876704b2080c3a24259832a09643be812f85521c7400b812e84b306543b3819500221d6417682a104b21c0c1cc850d0f1a074c1b1883d0f110966176811900ee09063c6821583b60dda0cac215032a1c5417d875f061e096210ac195055209f4008821504622024101876c842b004410a81948073096c01c421584ca0854120830f06d61c943858017075d0996132876d0f2a0ddc105840908ae074c23d4265861e0ef412cc2e7108a140210ac21504831db43918799046f0bec096421585520c3c1b5876f10560d044188376832b00440ca87570ebe0bb41dc80da8403076428b8749092a1d320cac1950373002c00b83e90e3506560ca81a781b61e0a0cac1950e2e0bec2488509046e1db20cac23901b71244278830f10ba095441d407788a20d8c0f3401180220c6c366878704e2143c1878790802301dc3ac86c304e2004406d850e80ef01dc35e8179855204be27480e584a61f0203bc1b9042a01dc10080e50d8a1ae436081d9056210442c182570fb10396138801109d2143c158830f0e1101de12086cb0e8a09c4127800900161d9c012c4e9054e0abc152848d09a6121c26084b70906127c287868d0d22076413d837d02ee05e403880750f1601dc087830b034e00942da80e5025e0652120c24f0012002c12086c507a61b02120c24f0012002c190830f049e0024005876d0473121c260879502aa12543cc41b9837208563be820f0d9209c413284ed0f9a0b9c17d871a841f0c3c3c141b98372083a100c6cb0e060ce4100420f841e08543b3873308ea1e340ed886f054a07cc3c5421590de045c15283410fa61f5439c420f8d7a083c3b386cb0dd609c443884e9098a0a941ca81550f19083e35e821504e2083c1ca82a509d108560c986be841f09c418284870e5a1cec2608154841b076c06b41bf82320cd43fd41b9837209841f4800b07fa21bc152820d08a20d8c14b804d037e0b3a106c2250da61ae41cc86c4840309c416540ff81fe045a0dcc1b9049e091c0058201054a13a43f182710d960c3c3684201849e091c005811900ea02240bb8045105e200a0dcc24f037107fe1b5870a83930e640e487e2801b003413341cb83961b4a0efc6e906d61bc20e5c00f0e49055e262815583b6055c0aa8488816306cc05841c5856220020c7c30f0965056e0d98312829f21441b381c4826f076c1a384650ffe14b413940d3800609f409b8339031a053c0ad80d3031e123415684910a4a13ec0f086eb10f221dc3c681770b0a1e2a0e2c405071e0e4a0dcc01b048d063600181370d961c7400787590f1204cc0c6406380c60964405419988b60faa0c6c3a50f19056e0ad8231000606340c7c49b0e05063605480030f0e006419c849d09ce04cc3c44137826e06e40c781b9026e06640e280170a0a06320e2c163117e0c1c15288ab0dbd06e609b8199000606e41488163117e0c1c152828109ee1f341de82e6837309343fb86ee8333000c01883f4826f000c01883f500060a843758137117d063e148818f042a20a20c7c72505f6058c45f8307054a20da0c6c6dd05261bca0adc0030eb105660998706826f124414882a508b10496183881c81c30bec3914085810a0f7a069c0030eb202a43c340d182661e0204dc2fb00d3077412040198042006202dc043030a22ea010c16304f222fc034820a8033000c0b18279117e0b8c192820b029a0cc405b80190a7d000e02d831d00060dd406880210f02016c135876b04fa0344001805b063a0704136802d04620a94135809b0fce1d740ac879680431f9c02d8097063a000c205869705e6036443581190041034616e805a80d30534198851b00d1016e02d809b8936000a049c329038609b202dc0030576026c069879b0f520cec3d38003049a024c06887510dae1af442a84b709ea083c3d581df069a016c40280e502ee20d2069c09b0e6a026c06987a10402072c09587e701c1034e19d809b0006034435e80d30f460e943f387ae81a7034c09980e18d7a0e943c940d182560cc4105842d01a1034e049879d0e9e04cc3d281dd0caa134c3dd858d100a066436a40d1831a06e204dc09b01a2024c3b540d18fce026c04985bb00161d741d287968127026404980028137026c00184310461026e19d87e701aa07d404d872b0e5a) (q (ReplayFast.packedGroup 6 0x6e4013874703ba123426981a90362001c39a81b30f21001e3828483093e001c13083e903f61bb40a08143017a031c01586cd04e201e4011402780220984013402980521f9c008402980a6005c00882e500d602641ee884f0e4a1c440ee8029049101ae029800b0ac2004202dc177058d014e02981b900220aa4046805e80a7014c0dc805b000e0044128826103f601aa02dc1b900220944086805b00d720943c0405b8022001c04f805b00d602540ee848d09a60cac0d4409f80b60944412815c812b09440c9406b84a2114c4128795027a067a02fc251104a1c1a02dc2a5056213cc0c586db0df20d040ee87dd0de9014e0b48010804f02641af818b10960b3c1d182048023004409740258556023200ac271004d004600a8011016a1d9c012817902460412012c011016a1d9c00a877d000e016c0ca8733013e017c36540158022001c05a87670f1600943c680150e6603ac0cd4015816a00943c6878b014e02541ee8017002a124429380bf0b09005615282b10e0601ac4114011800e06e40088767002a014c02dc77d013e1b2c3be8703000e0654399884704160cc40db817d0086042c15086eb05220f3a029c76702f2048c39981c30461005600a802f892a1e2200ac7670f161c0c158878d033a1ccc02983e902ee002c1c28584802306e4008801501ae09dc089880101ae09dc003811301b6039402d802f0461016e08581ed02ce016a072c73106da1ce206dc277022604a4187878302aa1bc206bc70104ee001c3848809046207f43834015849e207c06d8264802306e400380110ede061c37e82b1002a1b9406b872d082a1f4a00ac6fd002a071439680d78eda1bf4158830f0a3e02fe0bb8052802306e406b827700220c441dd82fd05f602fc1d7871a817f1c04256870a80230044003408d81ca00ea008c277011a004408080bf0227095c12d825d090a083c08940bf817e04e60b5813c817f08c4290856b017d0406080801503be0e82080c01104ee04a418787830f3204e442140d78372035c0038261020207ec0af4101814e00540e281bb0201057e378815f0de505761aa84e881af06e40c7815d0e761ce406b872882bb05b4158800707d2002c423805302fa057402d416d8e161be406b870882bb05dc003816d02ba05d41f3840107e1063e0e486f70e761ce40d682b1061e14e428f8867031d072600381c380a605f4229805a8377001c15282b1051213cc385870906820c3c175847f0a02074c3da84dd02ba088421083e10d72109c1e040eb81d61cca090c76d049e002400580da80d70484035836909e506e624d8006830f1dbc3b6836b0ec9057e188815e827b0a3402dc84700b5017e28c818703d204f402f40bf8f0602fc3c2419b840e1c0a0cac78b0efa06cc18a82a910ae07cc27584ed03a613d429b842508c61e242048833089905e63c6878b0efa0aa40ce415f885206b429c402f805e0c3c0f1860f0e0104a60f1824b0fc5048e3c6878b03361df2008c0110e1100be384802f0f05035e1a580bf83ba11fa046c7330e721cec1b58730802307fc38040078022001c11a8011000e009605a83f2800f0044012808d000e1d8404b872b0ea6026439e81dd00521d7a003c169012e0264003801704920c0439281f70051001e04b8099017e145c06b8007024600a40bc878282471cc40cd8738800f026428b8007005208e2003c0970e6e102c00340d7820a00a43a540bf8e761e641d9874c804b004401280b50f0d00960088025011f02d43ac4025816a1e343c5876703b600a41ee8017016a1e2c0ed8029082e0654381802504061b2a012c271004900a618a80d6802300a43f38010805300a4046c7930eb61da40468793042a1d6a046c31b074900a60088029017e023c3ab8251013e1b0c46b83b9011902fe0148011017e1d843a9872b02461d5c154819d0ebd048e39582610ebe0c5406b81dd0eba1cf42058216817f00a40088753024602fc3ab82a90ec20944094823111d21d7a094c6fb055204a440c86e3077205563e181e0817f00a409180110ebe1d5c15487610ea623a41188251048e002c1548351017d048e01481230df61d84158875f08ca04a417683310dc605dc298852507ed04a635e82250d85048e01487610ea60044094873d03ea0774091412982aa07aa091c01104a2002400580290ec21d7c232812303860afc15284e904aa094c3ae862b0c4e0bfc11d412388ca0944004800b09221544472843c82031bdc38586fd033a1c22014c0290022094440f8178817f094405f4045848e011400d40bf8fea057c109853d03e100a6008810100521cc419e82290eca123426980bf046207641a740bf817e1e02014c3b500520044080808f021a048c139826b062a083437e41238e7209ac37b40298022023c08082510252048c1f488d703721dbc39f86e50e2e145c07d88030b6a05dc087806d005204fa0dcc123011e090a091c1230d8a1cb4138850f062a1db2091c08f0376145c04781bb047211940e483410246102c0dc84f2839315f421e41bb8e761b4c138850f062a1e62094c101002205a40e48261037604a410b41bb84c206ec10bc35f05ea0bdc19783270746062a0e4c35f011e1cec3b78799091a134c32a81b3062a074c209852e8377102c0c581b9854a067e0ce8736821b09444128796820306e40cf8765033e) (ReplayFast.packedGroup 6 0x10c4022802d0462124c068402d8046002c016804f82661daa016c023001600b4024c1330d9d00de099875c805b00c420e801b0d7a10c40228133077a00a439b8491005a14242998722805b216c3ca4029826604640e881c1018a10bc01681b705b20c7c037817101560662011c00b000e1dcc01180070d8e1bfc03580290e82091401ac4b50ee100a601481ed016a054c3b882ad00c621e437340298eaa1244246848309f6131425280b5096a019c3b84023801606d400387630ee61c64005802305f61d043b98777092a1dc41f181d7041207bc108823c8047001c38c87730d8e1de442d872f0046211c07e83c900520824027806f0302101c0458147034900a60038773016a1fd41ad81bf07061dda011c119000e1dcc05a802303a20c0c0274023823201dc07780f7118208741ad821b07ce0fac04382df05920222005c00b0043001c0018251104a1dda00fc77b0ec608543aa400b8016007c126802300421d9c38b876f0e7e0d2c05a88d911ae1f3415a86e4804300d401b81dd0042007c01180190052015c02c8177054a0ae4024871d0e06005c253873303ca1e2c26d8341056d01260ee824d0696136c01888d70de2026c3914029803e00d401b81dd0042008c00c802906ee1d62014c1dd00620bb401483770e2900a617d80690dc600a436d4037806a008438587250f1a007c01180190016014c02c8057039a0ae415983f9030a05f411980310166005c17d83f50e76042401b86f30292033c07d80430f3201240fc8371037a16ac2e385df0ade06ac03e807b019a0c2441d4053892e0ddc3b04021803e00840114035803e008c00587450e22005c04640238016008c3b387170ede044439f834b0abd008e011801f001600d4118804500a61af402d86bd0e0211f437a405b848a009c38d405383961c2c1228784806b008c00f800b006a1c743c686cb0e061d1400781dd082212243ac87c7035206c401887450e06015c02c8227030a0ae405781270e6607440624035803e002c01a805300b61af40ee834b00ae01640bb82a509b61c8c013c1dd0696124424684890a12134c25c80271025016e005801f006a014c388805700b2089c0bb82a50036045c1a088d90a0214742c2874a80a71c940e5874d0922142405988d90e760d040e0828b09e60ae414a40358046002c01a805306961af42af871508221bd2029c73d0df21b04388851702f61eda01ac1cb0e9a1c2c20887608047007c00580230ece1c5c088873f006a11f43b240238936008a022c0d30ef900d615e87b301b20da2011c01f008a008c0c6877c8047008c0058045003e148404181f50069011600f82bd0062014a01ac23103ba024c31984650f06124c3af4027804e038a011c49b0ede1e34005874d003e001c3b0849300461e12014c34b0a5205ec26284c30206141c3e382e9004f028c170401f800e1dcc00587410ef61d8c0ee8719069600a2005c01f0016008404a80188017002c00383d7000e1dcc38c82fb08a604f439784910a12071c173401f8d7a007c0058027093600d2013c027003e002c05280d30b02126c38582ad091a1244292845910ee05bc147805a804f007c00580070e321dec3b9834711b2140c27a854b0bae1b9c41081d3004d007e005801f015a1d943c2871b0efa1b24113801b02720112056c00b00ae016404880a70036029416183e8814f02b41db80e6814b006c11340458e62056c3c1402b82ee0a94006401f8016001c3b8801f000e1c643b9802b068223643e682b503f61b9a015c0070ee602d414584f310960b3c1d581fb03cd007e24d800b800e00ac022801f001604440e5806b01a60d1c27e85570142076c22a83c481431c5400786c2808b09f400c87190ec61dec3b982370ea900d63b3876f0a821bf200fc0a10056007c01a80d30b021d84385848d0062124424184c509f61294033401f814200ac00f80358ece16043b7401f814200ac13e80d501a6029c38a87610d86023c1a3822705f6236400d850309fe00d42a584ab008a1cac06480a5003e030c3af40a781a609f4053813701c204b2053c7250da600c4022873b10b61e62022c24d0232011442381c1068203641b28387018a00b407781b10249028600387630eaa001c1d2877a8057001c015800b013e0f5c1f48031109d027e3b8871b0032003c364406b8e32003c363402b805601ac1cd408d85f61244284822a80d7001c035808d012b22fc09580ed0141023612780950ece1c5c05a808d00110256003806b012a027c361822700361c5408b886f01420d4c1ac81c1053e1cac3af83070161027e113801b03b6045c14e886f0fc202841a0835306b20a9419b827501da0a7c1ed83d5081e0c1c0a58401043206bc20f844f0876151c2a7851d0a0e237c1758702812b1e343b78725044e023600d84910a1203fa035c7630ef61d541cc86fe80a71074437801a8057001c01587710eae1df43b2871b0f0a076c17d80530e62088c3c140538f0a1d943ab81db0032093402287830682201c3ef88d8805710c400380230ec61d540ed8377000e1dcc05a83e900461d8c3aa81db0e32006c08b834100532364281854b004f201c3bc402388621dea003c007005208fa003c02903721c140148007004a1dfa003c011078e00a411f80290ed21e4c00880070132025c3a384190e69001e01487690f26))) (q (q (ReplayFast.packedGroup 6 0x4c04c835f000a002c3cb40138022002c0098373092e1af41bb82cc802700242b68749001600440048001091a125c26981a90362050c0a0820b028a004c04b80bd018e005436983a50d85004e24b80130e7600743cc4013874a1d7c215872a8023000400381890016030444d40098016004435e800d00121e3410a87588013002c006800900221af4000833102ee005c38d82ab00721d7c2ba87988013003400886bd0016002412083c30023002c0008011001a000e012800280230004005800d00221e341d2875880230dfc24882ef0235003600080a9000d002e3f3800d074e0034000800b0efa001c24884f1080a0aac01d826304de0d14365400d8002002c00680170e3600e4124400d8002002c01281a6801700bc24a824f016a207c16987948013023c17683b8800700843c2400180360004001801f00021d8c00d877b00061d5403583a48007002c000c00300021d9c00d876f00121d941a3801900ed00260008073002500060118003003600240008045002202a40018045004e0d1c00684c509a602140508534804f027c010c3a50ead0046016802100561dfa000c009000200b435e83a5077d0006000805700b20244053800900e6000c01686bd00ca0044013874680130004001801b049a1e34014876100621e14034874d00ea072c246853509ae0d040e980b5001203d4026804b072500c603980748053006c054807480030004011c0290031000608f802301a61604000400d868e1eec283839f0509000600d802d023e008c069802b04fa1c2c37986d3091a02a43b0806909ae14d411881d300020544148804080030d0400084a10906129403c800d00c209fc087803f01f203ca015c5810f25008e08f801b004601cc3c2848d09a602a43ab81db073a1fca011c11f005a1e4c3bf87050d9a1bb4011848d02ae1d6a002c40b000a12ba014c00302c605341058279064a02ec05b803307b20bb40d1402380ae00ac02c401b8036013c3b1401b803600a4018803500461dc401b805b0e8200f60e782f9080a060c14380dd00a20a3c1a082d0806f1dc437f8775055a05ec11681611072032c25f828f0a3a0ffc06e403580521dda018c4b5005300a400180308053056401480350006011201ac01b026600a400c8003049a00d401b8781092608c400486bd022a0b5424684910682135c28481d305ce03dc07a8307020e09b41d5829e806f1e0401b86ef029e1e3a01bc17b055a0034377403580321b3a014c073092a00b43c7400b8152002a010c02d0635006e00d80370ea9006e00d84b50ee20084011c7e70ee50086005818910e6008a00dc0a9005a04cc3c74011805a1c7a007c00f0fce014c010800f802210c4022800f0022126c099875d001e0044099876b001e0044218813300321e0424982310022089c05a800f057600b438f801b0d9a1e4442d80290e69004e01687688023003c0da801100260fcc0074013816a004601a8011002600f43c4403580ce0046009803500221dac01ec1911092144c458800f0092011c03681a1007a0142008c03500221d8a01ac013008600d41188055032222c40d887710eaa11e426c405b8692073c17c81d705d20a3c281851506dd00d60078055116206444248513008e00d202ac043001500d603681a1006a00f61fd8405066210fc1f3803d07c901261f1845700ba0cb2021c0130085011e0c880468087004445881b103222124007830307f62244202833108d20a94021845d07ce05cc02d80df04621e0426c875c808f046408e401387d2011c00780110969003e24d8071001e0aec032400f80920154037800f002608c202ac07100cd004e038878d00ce1d9c3ac877d116206c43f9819709a6043c3dd817f0505003e02480d500e21c743c680670ece1d640c888b100de076c0d884030352018c269800f002613443dd86cb0dd605843df82db00a901de088853480eb00b43c94071816a0122037c1911162158c160807501d20eb405c40698ec21dbc2498784808b01143b3406780221dca02dc0670232016a033c143043e08bc02dc07500da04ec09f40498936012415d805b00cb00b43c3405b80920aec016871f0f2610c400c877f0d9a0d1c00785348093016c3b9804900b61d52024c05b00921dec0058771068e22c40d8876303b61fcc26984cf0f7613042a581350509018e1d2876680b70044029c191018222c2024c3e9008e0124005c00b0ee901261f48007008f0b040c888bd00e2011c09f403581ee1c4c078402d87da002a011c7410e320f5c23e400b80461f9c0054023805a008c00580190256058c24a809d041500b6011800b000e1c643b980350092126c37f8007055a11b43a081ed005a082a024c00b000e1d8c01180070eaa082c1bb81d3005b001c3bb84090705008e005802d00461d9c36281110dfa02d4024875306321d9412282ad0e7e07b40318472809302d42488483090e13ec25284c106321d9412280670e7d008e01680230016012402980d302b21af413e8245046221e405240538092008c00580d104be0292024c02300a600b400580370d7a0564024817b055a123400688030906131429281d5094a20e4032808100fe0ab446f8165099204c2029c0230d7a00b400580d1092a014c3ae848d098a1c1c100858280a711d4052402d8936008c005804f0016008c01b80230016) (ReplayFast.packedGroup 2 0x1af435c848304e21ed442e8708800b000c1d480030002001c05486fb058a093c00187f70e0d000e00186bd0026085400980030016002400880050d7a0e844428231092e0e22009c00300220b32001c00b002200140018000800b002412880130132207c00480130022005404c835f000a0e943ae40158012)) (q (ReplayFast.packedGroup 1 0x482001c00300be000c381800d0df6002400282150e150016001870300061c2400180050e02003437d8001000e0c3c2888707007a08c2004c0030002) (ReplayFast.packedGroup 0 0x7800302d2000c00287650dfa00044278024800b000c3b38001016a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15463 : (runProg 6 (evenMask 217) (s15463,get4 s15463 0) p15463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h69 h74 h82 h83 h89 h98 h116 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u115 := (R u116 (R u113 (R u83 Z2605 83) 113) 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s15463 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u32 Z1523 32),Z2840,Z5266⟩,⟨Z360,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3317,(R Z6338 u58 58)⟩,⟨Z679,Z2168,Z3699,(R (R Z7087 u18 18) u82 82)⟩,⟨(R u83 Z1180 83),(R u112 Z2375 112),Z4854,(R (R (R Z7543 u18 18) u58 58) u82 82)⟩⟩,⟨⟨Z161,(R u32 Z1576 32),(R (R Z3020 u51 51) u57 57),Z5687⟩,⟨Z475,(R u118 Z1970 118),Z3372,(R Z6502 u89 89)⟩,⟨Z768,(R Z2236 u123 123),Z3822,(R (R (R (R Z7212 u18 18) u58 58) u74 74) u82 82)⟩,⟨(R u96 Z1244 96),(R u112 Z2431 112),Z5058,(R Z7682 u58 58)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1650 96),Z3141,Z6026⟩,⟨(R Z562 u67 67),Z2019,Z3521,(R (R Z6779 u18 18) u82 82)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z2295,Z3862,(R (R Z7402 u18 18) u82 82)⟩,⟨(R u32 Z1430 32),(R u112 Z2482 112),Z5106,(R u32 Z1430 32)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z1765,(R u118 Z3204 118),Z6138⟩,⟨(R (R Z640 u5 5) u9 9),(R u112 Z2071 112),Z3618,(R (R Z6918 u18 18) u82 82)⟩,⟨Z1095,Z2340,Z3881,(R (R Z7511 u18 18) u82 82)⟩,⟨Z1500,(R u118 Z2776 118),Z5183,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R u32 Z1533 32),(R u113 Z2924 113),Z5280⟩,⟨Z380,(R (R Z1920 u69 69) u117 117),Z3323,(R (R Z6366 u18 18) u82 82)⟩,⟨(R Z718 u74 74),Z2192,Z3706,(R (R (R Z7093 u18 18) u82 82) u123 123)⟩,⟨(R u83 Z1187 83),(R u112 Z2385 112),Z4910,(R (R (R Z7549 u18 18) u58 58) u82 82)⟩⟩,⟨⟨Z179,(R u96 Z1600 96),(R (R Z3078 u52 52) u58 58),Z5733⟩,⟨Z518,Z1989,Z3397,Z6574⟩,⟨Z775,(R u48 Z2255 48),Z3827,(R (R Z7293 u18 18) u82 82)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2435 112),Z5065,(R (R Z7727 u58 58) u89 89)⟩⟩,⟨⟨Z289,(R u96 Z1655 96),(R Z3155 u117 117),(R (R Z6046 u18 18) u82 82)⟩,⟨Z567,Z2024,Z3528,(R (R Z6798 u18 18) u82 82)⟩,⟨(R u83 Z1023 83),Z2313,Z3868,(R (R (R Z7408 u18 18) u58 58) u82 82)⟩,⟨(R u96 Z1445 96),(R u113 Z2518 113),Z5122,(R u96 Z1445 96)⟩⟩,⟨⟨Z336,(R (R Z1814 u67 67) u115 115),Z3252,(R (R (R Z6180 u18 18) u74 74) u82 82)⟩,⟨Z657,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3644,(R (R Z6951 u18 18) u82 82)⟩,⟨(R u118 Z1125 118),Z2344,Z4754,(R (R (R Z7518 u18 18) u82 82) u89 89)⟩,⟨Z1507,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5203,Z1507⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u96 Z1547 96),Z2984,Z5306⟩,⟨Z404,(R u34 Z1931 34),Z3327,(R (R Z6375 u18 18) u82 82)⟩,⟨Z735,Z2204,Z3759,(R (R (R Z7188 u18 18) u74 74) u82 82)⟩,⟨(R u83 Z1193 83),(R u112 Z2389 112),Z4927,(R (R (R Z7562 u18 18) u82 82) u123 123)⟩⟩,⟨⟨(R Z191 u67 67),(R u96 Z1605 96),Z3108,Z5745⟩,⟨(R (R Z536 u3 3) u9 9),Z1996,Z3428,(R Z6642 u58 58)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2273 112),Z3832,(R (R Z7312 u18 18) u82 82)⟩,⟨Z1360,(R u112 Z2472 112),Z5070,Z1360⟩⟩,⟨⟨(R Z294 u69 69),(R u113 (R u65 Z1705 65) 113),(R (R Z3179 u54 54) u58 58),Z6070⟩,⟨(R Z614 u74 74),(R u48 Z2045 48),Z3559,(R (R (R Z6804 u18 18) u82 82) u123 123)⟩,⟨Z1044,Z2328,Z3872,(R Z7440 u89 89)⟩,⟨(R u96 Z1456 96),(R u116 Z2673 116),Z5143,(R u96 Z1456 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u34 Z1822 34),(R Z3262 u123 123),(R Z6206 u74 74)⟩,⟨(R Z666 u69 69),Z2131,Z3651,(R (R (R Z6957 u18 18) u82 82) u123 123)⟩,⟨(R u118 Z1137 118),Z2348,Z4763,(R (R Z7531 u18 18) u82 82)⟩,⟨(R Z1514 u89 89),Z2807,Z5236,(R Z1514 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1558 96),(R Z2993 u114 114),Z5603⟩,⟨(R u65 Z450 65),(R u118 Z1958 118),Z3337,(R (R (R Z6394 u18 18) u82 82) u123 123)⟩,⟨Z761,Z2224,Z3763,(R (R (R Z7206 u18 18) u74 74) u82 82)⟩,⟨(R u32 Z1221 32),(R u48 Z2411 48),Z4996,(R (R (R Z7566 u18 18) u82 82) u123 123)⟩⟩,⟨⟨Z262,(R u96 Z1643 96),(R (R Z3127 u53 53) u57 57),(R Z5962 u74 74)⟩,⟨Z550,Z2014,Z3446,(R (R Z6734 u18 18) u82 82)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2281 112),Z3856,(R (R (R Z7318 u18 18) u82 82) u123 123)⟩,⟨(R (R Z1409 u89 89) u123 123),(R u112 Z2478 112),Z5083,(R (R Z1409 u89 89) u123 123)⟩⟩,⟨⟨Z308,(R u50 (R u34 Z1729 34) 50),Z3191,(R Z6094 u123 123)⟩,⟨Z622,(R u112 Z2064 112),Z3613,(R Z6861 u123 123)⟩,⟨Z1070,Z2336,Z3876,(R (R Z7505 u18 18) u82 82)⟩,⟨Z1483,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5147,Z1483⟩⟩,⟨⟨Z354,(R u116 Z1854 116),(R u48 (R u32 Z3284 32) 48),(R (R Z6294 u18 18) u82 82)⟩,⟨Z671,Z2136,Z3668,(R (R Z7068 u18 18) u82 82)⟩,⟨Z1163,(R u48 Z2352 48),Z4779,(R (R (R Z7537 u18 18) u82 82) u123 123)⟩,⟨Z1519,Z2833,Z5261,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1530 32),(R (R Z2866 u52 52) u54 54),Z5267⟩,⟨Z366,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3319,(R Z6342 u123 123)⟩,⟨Z680,(R (R Z2184 u74 74) u98 98),Z3701,(R (R Z7088 u18 18) u82 82)⟩,⟨(R u83 Z1181 83),(R u112 Z2376 112),Z4863,(R (R (R Z7544 u18 18) u82 82) u123 123)⟩⟩,⟨⟨(R Z163 u3 3),(R u32 Z1578 32),(R (R Z3021 u51 51) u57 57),Z5712⟩,⟨Z478,(R Z1972 u98 98),Z3375,(R Z6506 u89 89)⟩,⟨Z772,Z2237,Z3823,(R (R (R (R Z7213 u18 18) u74 74) u82 82) u123 123)⟩,⟨(R u96 Z1247 96),(R u112 Z2432 112),Z5060,(R Z7683 u123 123)⟩⟩,⟨⟨(R Z272 u5 5),(R u96 Z1651 96),Z3150,Z6030⟩,⟨(R Z563 u67 67),Z2020,Z3522,(R (R Z6794 u18 18) u82 82)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z2305,Z3863,(R (R Z7403 u18 18) u82 82)⟩,⟨(R u32 Z1432 32),(R u112 Z2483 112),Z5107,(R u32 Z1432 32)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3211,Z6142⟩,⟨(R (R Z643 u5 5) u9 9),(R u112 Z2076 112),Z3619,(R (R Z6947 u18 18) u82 82)⟩,⟨(R Z1119 u54 54),Z2341,Z4536,(R (R (R Z7513 u18 18) u82 82) u89 89)⟩,⟨Z1501,(R u118 Z2780 118),Z5184,Z1501⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1534 32),(R u113 Z2927 113),Z5303⟩,⟨Z382,(R (R Z1922 u69 69) u117 117),Z3324,(R (R Z6370 u18 18) u82 82)⟩,⟨(R Z720 u74 74),Z2197,Z3708,(R (R Z7094 u18 18) u82 82)⟩,⟨Z1188,(R u112 Z2386 112),Z4912,(R (R (R Z7550 u18 18) u82 82) u123 123)⟩⟩,⟨⟨Z181,(R u96 Z1601 96),(R u116 Z3092 116),Z5737⟩,⟨Z519,Z1990,Z3412,Z6602⟩,⟨Z777,(R u48 Z2260 48),Z3829,(R (R Z7308 u18 18) u82 82)⟩,⟨Z1310,(R u112 Z2436 112),Z5066,(R Z7729 u89 89)⟩⟩,⟨⟨Z290,(R u96 Z1658 96),(R Z3156 u117 117),(R (R Z6048 u18 18) u82 82)⟩,⟨Z588,Z2025,Z3531,(R (R Z6799 u18 18) u82 82)⟩,⟨(R u116 (R u83 Z1024 83) 116),Z2314,Z3869,(R (R (R Z7409 u18 18) u82 82) u123 123)⟩,⟨(R u96 Z1446 96),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z5132,(R u96 Z1446 96)⟩⟩,⟨⟨Z346,(R (R Z1815 u67 67) u115 115),(R Z3258 u123 123),(R (R Z6190 u74 74) u89 89)⟩,⟨Z660,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3645,(R (R Z6952 u18 18) u82 82)⟩,⟨Z1129,Z2345,Z4757,(R (R (R (R Z7519 u18 18) u58 58) u82 82) u89 89)⟩,⟨Z1508,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5211,Z1508⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u96 Z1548 96),Z2985,Z5368⟩,⟨Z405,(R Z1948 u54 54),Z3328,(R (R Z6386 u18 18) u82 82)⟩,⟨Z737,Z2205,Z3760,(R (R Z7191 u74 74) u89 89)⟩,⟨(R u32 Z1203 32),(R u112 Z2390 112),Z4932,(R (R Z7563 u18 18) u82 82)⟩⟩,⟨⟨(R Z192 u67 67),(R u96 Z1606 96),Z3109,Z5746⟩,⟨(R (R Z538 u3 3) u9 9),Z2004,Z3437,(R Z6646 u123 123)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2274 112),Z3852,(R (R Z7313 u18 18) u82 82)⟩,⟨Z1376,(R u112 Z2473 112),Z5071,Z1376⟩⟩,⟨⟨(R Z295 u69 69),(R u50 (R u34 Z1724 34) 50),(R (R Z3180 u54 54) u58 58),Z6074⟩,⟨(R Z617 u74 74),(R u48 Z2050 48),Z3560,(R (R Z6805 u18 18) u82 82)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2330,Z3873,(R (R (R Z7501 u18 18) u82 82) u89 89)⟩,⟨Z1466,(R u116 Z2674 116),Z5144,Z1466⟩⟩,⟨⟨(R Z351 u67 67),(R u116 Z1850 116),(R u48 (R u32 Z3274 32) 48),(R (R Z6226 u74 74) u123 123)⟩,⟨(R Z668 u69 69),Z2133,Z3663,(R (R Z6958 u18 18) u82 82)⟩,⟨(R u118 Z1141 118),(R u48 Z2349 48),Z4769,(R (R Z7532 u18 18) u82 82)⟩,⟨(R Z1515 u89 89),(R (R Z2809 u51 51) u53 53),Z5242,(R Z1515 u89 89)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R u96 Z1559 96),(R Z2994 u114 114),Z5607⟩,⟨(R (R Z455 u74 74) u89 89),Z1959,Z3339,Z6466⟩,⟨Z763,Z2226,Z3764,(R (R (R Z7207 u18 18) u74 74) u82 82)⟩,⟨(R u96 Z1235 96),(R u112 Z2428 112),Z5007,(R Z7639 u89 89)⟩⟩,⟨⟨Z263,(R u96 Z1645 96),(R (R Z3130 u53 53) u57 57),(R (R Z5974 u18 18) u82 82)⟩,⟨Z554,Z2015,Z3447,(R Z6746 u123 123)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2285 112),Z3857,(R (R Z7319 u18 18) u82 82)⟩,⟨(R u32 Z1424 32),(R u112 Z2479 112),Z5091,(R u32 Z1424 32)⟩⟩,⟨⟨Z309,(R u50 (R u34 Z1731 34) 50),(R u118 Z3192 118),Z6098⟩,⟨Z628,(R u112 Z2065 112),Z3615,(R (R Z6887 u18 18) u82 82)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z2337,Z3877,(R (R Z7508 u18 18) u82 82)⟩,⟨Z1484,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5160,Z1484⟩⟩,⟨⟨Z356,(R Z1866 u98 98),(R u112 (R u96 Z3300 96) 112),(R Z6306 u89 89)⟩,⟨Z676,(R u34 Z2145 34),Z3670,(R (R Z7083 u18 18) u82 82)⟩,⟨Z1164,(R u48 Z2359 48),Z4799,(R (R Z7538 u18 18) u82 82)⟩,⟨(R u32 Z1520 32),(R (R Z2835 u115 115) u117 117),Z5263,(R u32 Z1520 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z1531 32),(R u118 (R u116 Z2867 116) 118),Z5271⟩,⟨Z377,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3320,(R (R Z6354 u18 18) u82 82)⟩,⟨Z695,(R (R Z2188 u74 74) u98 98),Z3703,(R (R Z7091 u18 18) u82 82)⟩,⟨(R u83 Z1185 83),(R u112 Z2377 112),Z4868,(R (R Z7545 u18 18) u82 82)⟩⟩,⟨⟨(R Z164 u3 3),(R u32 Z1582 32),(R (R Z3025 u51 51) u57 57),Z5720⟩,⟨(R Z481 u9 9),Z1977,Z3384,(R (R Z6522 u58 58) u89 89)⟩,⟨Z773,(R Z2238 u123 123),Z3824,(R (R (R Z7214 u18 18) u74 74) u82 82)⟩,⟨Z1250,(R u112 Z2433 112),Z5062,Z7684⟩⟩,⟨⟨Z284,(R u96 Z1653 96),(R Z3152 u117 117),(R Z6034 u74 74)⟩,⟨(R Z564 u67 67),Z2021,Z3524,(R (R (R Z6795 u18 18) u82 82) u89 89)⟩,⟨Z989,Z2311,Z3866,(R (R Z7404 u18 18) u82 82)⟩,⟨(R u96 Z1440 96),(R u112 Z2485 112),Z5116,(R u96 Z1440 96)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3222,(R Z6158 u58 58)⟩,⟨(R (R Z644 u5 5) u9 9),Z2083,Z3620,(R (R (R Z6948 u18 18) u82 82) u89 89)⟩,⟨(R (R Z1121 u18 18) u54 54),Z2342,Z4742,(R (R (R Z7514 u18 18) u82 82) u89 89)⟩,⟨Z1502,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5185,Z1502⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1535 32),(R u113 Z2936 113),Z5304⟩,⟨Z392,(R (R Z1923 u69 69) u117 117),Z3325,(R (R Z6373 u18 18) u82 82)⟩,⟨(R Z723 u74 74),Z2199,Z3715,(R Z7172 u123 123)⟩,⟨(R u83 Z1191 83),(R u112 Z2387 112),Z4916,(R (R Z7551 u18 18) u82 82)⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1602 96),(R u116 Z3093 116),Z5743⟩,⟨Z522,Z1993,Z3424,(R Z6618 u58 58)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2261 48),Z3830,(R (R (R Z7309 u18 18) u82 82) u89 89)⟩,⟨(R Z1330 u58 58),(R u112 Z2437 112),Z5068,(R Z7817 u123 123)⟩⟩,⟨⟨Z291,(R u113 (R u65 Z1701 65) 113),(R Z3157 u117 117),Z6054⟩,⟨Z591,Z2027,Z3555,(R (R Z6802 u18 18) u82 82)⟩,⟨(R u116 (R u83 Z1025 83) 116),Z2315,Z3870,(R (R Z7410 u18 18) u82 82)⟩,⟨(R u96 Z1450 96),(R u116 Z2671 116),Z5139,(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1817 u67 67) u115 115),(R Z3260 u123 123),(R Z6198 u74 74)⟩,⟨Z663,Z2121,Z3647,(R (R Z6955 u18 18) u82 82)⟩,⟨(R u118 Z1130 118),Z2346,Z4760,(R (R (R (R Z7520 u18 18) u82 82) u89 89) u123 123)⟩,⟨Z1512,Z2787,Z5213,Z1512⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u96 Z1549 96),Z2988,Z5422⟩,⟨(R u65 Z443 65),(R u118 Z1953 118),Z3333,(R (R (R Z6390 u18 18) u58 58) u82 82)⟩,⟨Z739,Z2209,Z3761,(R (R (R Z7203 u18 18) u74 74) u82 82)⟩,⟨(R u32 Z1212 32),(R u48 Z2404 48),Z4957,(R (R (R (R Z7564 u18 18) u58 58) u82 82) u123 123)⟩⟩,⟨⟨Z247,(R u96 Z1607 96),Z3121,Z5749⟩,⟨Z542,Z2009,Z3439,Z6650⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2275 112),Z3854,(R (R Z7316 u18 18) u82 82)⟩,⟨(R u83 Z1394 83),(R u112 Z2476 112),Z5072,(R u83 Z1394 83)⟩⟩,⟨⟨(R Z296 u69 69),(R u50 (R u34 Z1726 34) 50),(R (R Z3184 u54 54) u58 58),Z6076⟩,⟨Z618,(R u112 Z2058 112),Z3561,Z6825⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z2332,Z3874,(R (R Z7503 u18 18) u82 82)⟩,⟨Z1471,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5145,Z1471⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u116 Z1852 116),(R u48 (R u32 Z3280 32) 48),(R Z6230 u74 74)⟩,⟨(R Z669 u69 69),Z2134,Z3665,(R (R (R Z7039 u18 18) u74 74) u82 82)⟩,⟨(R Z1142 u82 82),(R u48 Z2350 48),Z4773,(R (R Z7535 u18 18) u82 82)⟩,⟨(R Z1517 u89 89),(R (R Z2810 u51 51) u53 53),Z5248,(R Z1517 u89 89)⟩⟩⟩,⟨⟨⟨Z158,(R u96 Z1561 96),(R Z2997 u114 114),Z5658⟩,⟨Z471,(R u118 Z1960 118),Z3351,(R Z6482 u58 58)⟩,⟨Z764,Z2230,Z3820,(R (R (R Z7208 u18 18) u74 74) u82 82)⟩,⟨(R u96 Z1238 96),(R u112 Z2429 112),Z5015,Z7663⟩⟩,⟨⟨Z267,(R u96 Z1646 96),(R (R Z3131 u53 53) u57 57),Z6014⟩,⟨(R Z559 u67 67),Z2016,Z3456,(R (R (R Z6750 u18 18) u74 74) u82 82)⟩,⟨(R u83 (R (R Z983 u67 67) u81 81) 83),(R u112 Z2286 112),Z3859,(R (R Z7399 u18 18) u82 82)⟩,⟨(R u32 Z1425 32),(R u112 Z2480 112),Z5097,(R u32 Z1425 32)⟩⟩,⟨⟨Z310,(R u50 (R u34 Z1732 34) 50),(R u118 Z3193 118),Z6110⟩,⟨Z634,(R u112 Z2067 112),Z3616,(R (R (R Z6903 u18 18) u74 74) u82 82)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z2338,Z3878,(R (R (R Z7509 u18 18) u58 58) u82 82)⟩,⟨Z1485,(R u118 Z2774 118),Z5173,Z1485⟩⟩,⟨⟨Z357,Z1871,(R u112 (R u96 Z3306 96) 112),Z6314⟩,⟨Z677,(R Z2159 u58 58),Z3672,(R (R (R Z7084 u18 18) u82 82) u89 89)⟩,⟨(R u83 Z1175 83),(R u48 Z2362 48),Z4805,(R (R Z7539 u18 18) u82 82)⟩,⟨(R u32 Z1521 32),(R (R Z2836 u115 115) u117 117),Z5264,(R u32 Z1521 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u32 Z1532 32),(R u118 (R u116 Z2879 116) 118),Z5277⟩,⟨Z379,Z1899,Z3321,(R (R (R Z6358 u18 18) u82 82) u89 89)⟩,⟨Z706,Z2189,Z3704,(R (R (R Z7092 u18 18) u58 58) u82 82)⟩,⟨(R u83 Z1186 83),(R u112 Z2378 112),Z4904,(R (R Z7548 u18 18) u82 82)⟩⟩,⟨⟨(R Z165 u3 3),(R u96 Z1599 96),Z3052,Z5724⟩,⟨Z512,Z1983,Z3385,(R Z6530 u89 89)⟩,⟨Z774,(R Z2240 u123 123),Z3825,(R Z7257 u74 74)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2434 112),Z5064,(R Z7708 u89 89)⟩⟩,⟨⟨Z286,(R u96 Z1654 96),(R Z3153 u117 117),Z6042⟩,⟨Z565,Z2022,Z3525,(R (R Z6797 u18 18) u82 82)⟩,⟨(R u116 (R u83 Z1022 83) 116),Z2312,Z3867,(R (R Z7407 u18 18) u82 82)⟩,⟨(R u96 Z1444 96),(R u112 Z2487 112),Z5120,(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3235,(R (R (R Z6178 u18 18) u74 74) u82 82)⟩,⟨Z654,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3641,(R (R Z6950 u18 18) u82 82)⟩,⟨Z1124,Z2343,Z4751,(R (R (R Z7515 u18 18) u82 82) u89 89)⟩,⟨Z1506,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5186,Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1546 96),(R (R Z2942 u89 89) u123 123),Z5305⟩,⟨Z403,Z1924,Z3326,(R (R Z6374 u18 18) u82 82)⟩,⟨Z724,Z2203,Z3756,(R (R (R Z7174 u18 18) u74 74) u82 82)⟩,⟨(R u83 Z1192 83),(R u112 Z2388 112),Z4926,(R (R (R Z7561 u18 18) u58 58) u82 82)⟩⟩,⟨⟨(R Z190 u67 67),(R u96 Z1604 96),(R Z3101 u123 123),Z5744⟩,⟨Z531,Z1994,Z3427,(R Z6622 u123 123)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2269 112),Z3831,(R (R Z7311 u18 18) u82 82)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u48 Z2471 48),Z5069,(R Z7851 u123 123)⟩⟩,⟨⟨Z292,(R u113 (R u65 Z1704 65) 113),Z3158,(R Z6058 u89 89)⟩,⟨Z600,Z2028,Z3557,(R (R (R Z6803 u18 18) u58 58) u82 82)⟩,⟨Z1042,Z2326,Z3871,Z7430⟩,⟨(R u96 Z1452 96),(R u116 Z2672 116),Z5141,(R u96 Z1452 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1818,Z3261,(R Z6202 u74 74)⟩,⟨(R Z665 u69 69),Z2128,Z3649,(R (R (R Z6956 u18 18) u58 58) u82 82)⟩,⟨(R u118 Z1131 118),Z2347,Z4761,(R (R (R Z7521 u18 18) u82 82) u89 89)⟩,⟨(R Z1513 u89 89),Z2797,Z5217,(R Z1513 u89 89)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u96 Z1556 96),Z2991,Z5459⟩,⟨(R u65 Z447 65),Z1954,Z3335,(R (R (R Z6392 u18 18) u58 58) u82 82)⟩,⟨Z740,Z2217,Z3762,(R (R (R (R Z7204 u18 18) u74 74) u82 82) u89 89)⟩,⟨(R u32 Z1215 32),(R u48 Z2405 48),Z4992,(R (R (R Z7565 u18 18) u58 58) u82 82)⟩⟩,⟨⟨Z261,(R u32 Z1642 32),(R (R Z3126 u53 53) u57 57),Z5958⟩,⟨Z548,Z2010,Z3445,(R (R Z6717 u18 18) u82 82)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2279 112),Z3855,(R (R (R Z7317 u18 18) u58 58) u82 82)⟩,⟨(R u83 Z1403 83),(R u112 Z2477 112),Z5077,(R u83 Z1403 83)⟩⟩,⟨⟨(R Z297 u69 69),(R u50 (R u34 Z1728 34) 50),(R u118 Z3189 118),(R Z6090 u58 58)⟩,⟨Z621,(R u112 Z2061 112),Z3564,(R Z6835 u89 89)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z2334,Z3875,(R (R Z7504 u18 18) u82 82)⟩,⟨Z1476,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5146,Z1476⟩⟩,⟨⟨Z353,Z1853,(R u48 (R u32 Z3283 32) 48),(R (R Z6238 u18 18) u82 82)⟩,⟨(R Z670 u69 69),Z2135,Z3666,(R (R Z7054 u18 18) u82 82)⟩,⟨Z1148,(R u48 Z2351 48),Z4775,(R (R (R Z7536 u18 18) u58 58) u82 82)⟩,⟨(R Z1518 u89 89),(R (R Z2813 u51 51) u53 53),Z5259,(R Z1518 u89 89)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1575 32),(R Z2998 u114 114),Z5666⟩,⟨Z472,(R u118 Z1966 118),Z3352,(R Z6498 u89 89)⟩,⟨Z767,Z2233,Z3821,(R (R (R Z7211 u18 18) u74 74) u82 82)⟩,⟨(R u96 Z1241 96),(R u112 Z2430 112),Z5057,(R Z7665 u123 123)⟩⟩,⟨⟨(R Z269 u5 5),(R u96 Z1648 96),Z3134,(R Z6022 u123 123)⟩,⟨(R Z560 u67 67),Z2018,Z3519,(R (R Z6765 u18 18) u82 82)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u112 Z2287 112),Z3860,(R (R (R Z7400 u18 18) u82 82) u89 89)⟩,⟨(R u32 Z1426 32),(R u112 Z2481 112),Z5100,(R u32 Z1426 32)⟩⟩,⟨⟨Z320,(R u34 (R Z1734 u33 33) 34),(R u118 Z3202 118),(R (R Z6114 u18 18) u82 82)⟩,⟨(R (R Z639 u5 5) u9 9),(R u112 Z2070 112),Z3617,(R Z6916 u74 74)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z2339,Z3880,(R (R (R Z7510 u18 18) u82 82) u123 123)⟩,⟨Z1486,(R u118 Z2775 118),Z5177,Z1486⟩⟩,⟨⟨Z359,Z1873,(R u112 (R u96 Z3309 96) 112),Z6318⟩,⟨Z678,Z2165,Z3697,(R (R Z7086 u18 18) u82 82)⟩,⟨Z1177,(R u48 Z2364 48),Z4817,(R (R Z7542 u18 18) u82 82)⟩,⟨(R u32 Z1522 32),(R (R Z2839 u115 115) u117 117),Z5265,(R u32 Z1522 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15463 ok15463)
