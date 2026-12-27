import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36371 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3441009) (lf 1098989370088177690) (lf 2113540)) (node (lf 12684992677) (lf 7379409277394614468624) (lf 12684992677) (lf 12684992677)) (node (lf 181424653697099) (lf 88520216395790) (lf 181424653697099) (lf 181424653697099)) (node (lf 16175161549) (lf 9224065668171392303116) (lf 16175161549) (lf 16175161549))) (node (node (lf 1216014783430656015) (lf 927831143637172248) (lf 1098993768940060710) (lf 1216014783430656015)) (node (lf 134702859460787) (lf 9297870667660967264284) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027399313) (lf 909818394999078950) (lf 14027399313) (lf 14027399313)) (node (lf 1702428837122097210) (lf 7305604285601620901902) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 84628054252200188107194376) (lf 819749701120606252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949019) (lf 7822230229749414133804) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 738667313829609480) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 97867541135380) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 918844286085726280) (lf 1318945) (lf 1318945)) (node (lf 499761) (lf 9372081009808703979598) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 747672312316477448) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 7453232285785140805654) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3277179) (lf 111061680865322) (lf 22541666230281)) (node (lf 105015105872015) (lf 9371783738148436525072) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738507) (lf 137447611514900) (lf 14832738507) (lf 14832738507)) (node (lf 62129856700463) (lf 9224119711366920847372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849072136) (lf 900809546141335580) (lf 945866977925742634) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 7527109337371195686940) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429731860) (lf 111059332055082) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1711438235534573628) (lf 7305658328797149446158) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 1270064576834289691) (lf 918829992434565166) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1126004372998078618) (lf 9371864819434403758126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626341195803) (lf 6567680476157833232392) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293461) (lf 108856349114388) (lf 3293461) (lf 3293461))) (node (node (lf 810742502202319010) (lf 954876381639639118) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 2105529) (lf 725164211529007112) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 7453376393276635529224) (lf 17114587355) (lf 17114587355)) (node (lf 3162439) (lf 891795196973989910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900803498022609028) (lf 3539327) (lf 945866983428735050) (lf 900803498022609028)) (node (lf 7583703081) (lf 7379400274593406222360) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 945844442769276954) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664330421) (lf 891789699415851020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190542357) (lf 837759151492251678) (lf 909824988646293554) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 9298140883638609985564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617996333166656798742) (lf 141303620190258) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 115457138711704186097745982) (lf 1098976175143141390) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663781805736280076) (lf 927840490224205876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 9372080995515052818484) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356811) (lf 74774172827656) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473693) (lf 1126008766681628692) (lf 3473693) (lf 3473693))) (node (node (lf 1333096279248805926) (lf 1117010366271782998) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 696325) (lf 90170759151628) (lf 696325) (lf 696325)) (node (lf 106390194915959185433296928) (lf 738668413609689100) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391821) (lf 891802896508174362) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112710479126669) (lf 1080953530431176720) (lf 1125991174495354918) (lf 112710479126669)) (node (lf 168228903354419) (lf 7527109335172172431384) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 141300801503306) (lf 7583965263) (lf 7583965263)) (node (lf 1693423836756377656) (lf 909805195020632078) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 100615985504407) (lf 810740302842593320) (lf 1126008766681956422) (lf 100615985504407)) (node (lf 12416622761) (lf 7600977379558972555294) (lf 12416622761) (lf 12416622761)) (node (lf 14430036119) (lf 134153975898186) (lf 14430036119) (lf 14430036119)) (node (lf 3187075) (lf 801723200399654932) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614550798358) (lf 1080963977066709046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 9298140900131284402234) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 693629116787933192) (lf 8389369947) (lf 8389369947)) (node (lf 3195179) (lf 7453178242589612261398) (lf 3195179) (lf 3195179))) (node (node (lf 6789194545579406164104) (lf 5829855753602429288464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899528713) (lf 88520215658510) (lf 4899528713) (lf 4899528713)) (node (lf 1925283) (lf 909804095509004300) (lf 1925283) (lf 1925283)) (node (lf 3440987) (lf 909811792090578970) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1089541) (lf 3539313) (lf 1125984577426145306) (lf 1089541)) (node (lf 1433647) (lf 7600833256674315042832) (lf 1433647) (lf 1433647)) (node (lf 981897982156300482) (lf 88521021014036) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15772262573) (lf 909817294078165004) (lf 15772262573) (lf 15772262573))) (node (node (lf 113811198713999) (lf 1080953530968047640) (lf 1126034058402283558) (lf 113811198713999)) (node (lf 846777897163571364) (lf 8043555121041219354652) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 50033618231379) (lf 1157540564095877158) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067032763) (lf 9224065669270903930894) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972865490711134344) (lf 927836092177694764) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 103916399648923) (lf 9371783753541599313964) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 7305541231908302716936) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 11006754836) (lf 3244301) (lf 3244301))) (node (node (lf 270353) (lf 981894680869027912) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 9298239996915272777818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 891787497708011528) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 9224119716864478986262) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098951421956) (lf 3391869) (lf 137449960325162) (lf 9740061028098951421956)) (node (lf 104465417232526) (lf 7600977371862391160848) (lf 104465417232526) (lf 104465417232526)) (node (lf 14832738445) (lf 88520753266710) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740299874350) (lf 945832893065019404) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 114908697059469) (lf 954852741669879836) (lf 115456103563306) (lf 114908697059469)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776315090) (lf 115457378631722) (lf 120960776315090) (lf 120960776315090)) (node (lf 16980599029) (lf 1098969578073276430) (lf 16980599029) (lf 16980599029))) (node (node (lf 120409073901723) (lf 954870335063883822) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 9298140893534214635566) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 639585921259388936) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375385) (lf 16374906900) (lf 3375385) (lf 3375385))) (node (node (lf 1368103) (lf 1080977171206242382) (lf 1368103) (lf 1368103)) (node (lf 9445588753034933305504) (lf 801729253485199368) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 9224263824355973709832) (lf 14967038111) (lf 14967038111)) (node (lf 3293511) (lf 909809595483504662) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155085) (lf 756694357259911184) (lf 115459727671378) (lf 1155085)) (node (lf 11879702673) (lf 6862900447727854010392) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 1125988427864424474) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908508340) (lf 909804097925365772) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 10182836931263069331460) (lf 918823944785068062) (lf 1098993769745367090) (lf 10182836931263069331460)) (node (lf 3825655833) (lf 7379454321087469649950) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 945864784204152902) (lf 14564384967) (lf 14564384967)) (node (lf 17114587327) (lf 7748542316153569624078) (lf 17114587327) (lf 17114587327))) (node (node (lf 121508719730829) (lf 1080962877555081268) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091053) (lf 9371927874227233570870) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 675614713715015688) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440927) (lf 1126010965704917012) (lf 3440927) (lf 3440927))) (node (node (lf 92919941079177) (lf 1080983770423492698) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757857351) (lf 88520081621004) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 7305550241306580729868) (lf 2105567) (lf 2105567)) (node (lf 3162451) (lf 134151425703962) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112711552966797) (lf 734172511369134104) (lf 801732000519438374) (lf 112711552966797)) (node (lf 100067639189666) (lf 9371864807339775852568) (lf 100067639189666) (lf 100067639189666)) (node (lf 5436448785) (lf 17248321646) (lf 5436448785) (lf 5436448785)) (node (lf 16712114393) (lf 5682272792713718054926) (lf 16712114393) (lf 16712114393))) (node (node (lf 100066162573463) (lf 918826693899681832) (lf 9224317903835385970762) (lf 100066162573463)) (node (lf 16711622809) (lf 9150566932148176764958) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 141301337931858) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 134150485098516) (lf 3252619) (lf 3252619))) (node (node (lf 105014032031895) (lf 1144021519950659638) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325087) (lf 9371873840927309676616) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 801730902752641032) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 747687708163620886) (lf 3326251) (lf 3326251))) (node (node (lf 163830319906859) (lf 7526956208386795044880) (lf 163830319906859) (lf 163830319906859)) (node (lf 12101460473106039095304) (lf 90170759168014) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081577) (lf 1125976880844013580) (lf 16712081577) (lf 16712081577)) (node (lf 3440993) (lf 1125984577425588250) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1409392645) (lf 3424633) (lf 891803996690890790) (lf 1409392645)) (node (lf 34637770743847) (lf 8043564121643404345360) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 10804871188) (lf 1679437) (lf 1679437)) (node (lf 16980222125) (lf 1125990076192342028) (lf 16980222125) (lf 16980222125))) (node (node (lf 113261375783055) (lf 734173611149213724) (lf 97863917256746) (lf 113261375783055)) (node (lf 1098981675319574692) (lf 7527055294175667142684) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 185823505596499) (lf 141303620091942) (lf 185823505596499) (lf 185823505596499)) (node (lf 138004481663163) (lf 891802895702867982) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1269787) (lf 1080958479508570156) (lf 1269787) (lf 1269787)) (node (lf 138001528610995) (lf 9371927868729675431980) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 1098955284019249160) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 801731996492808212) (lf 3375377) (lf 3375377))) (node (node (lf 1319057) (lf 1144024267454660680) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 9372081032898448162936) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 134149545738248) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 945838390623158294) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 97867541626930) (lf 110510650499205)) (node (lf 3288719405) (lf 9371900831738748370960) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534087) (lf 90170759266330) (lf 52232104534087) (lf 52232104534087)) (node (lf 1657395039200477232) (lf 7305712370893166362636) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 114910844559501) (lf 1116982328255512604) (lf 137447141654570) (lf 114910844559501)) (node (lf 12819292339) (lf 7822338307344378200092) (lf 12819292339) (lf 12819292339)) (node (lf 134155184308437) (lf 16375881770) (lf 134155184308437) (lf 134155184308437)) (node (lf 16980598973) (lf 909805195020812302) (lf 16980598973) (lf 16980598973))) (node (node (lf 119859250954395) (lf 1080959579020197934) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 693629111150739464) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522841) (lf 945853783786012692) (lf 3522841) (lf 3522841))) (node (node (lf 161631833489447) (lf 963886879429279828) (lf 161631833489447) (lf 161631833489447)) (node (lf 5704884297) (lf 1125988426656464904) (lf 5704884297) (lf 5704884297)) (node (lf 9371950412022486253726) (lf 9224281838754483224584) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3539273) (lf 1098993767866318870) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42334217805837) (lf 819744752043212816) (lf 137449960325230) (lf 42334217805837)) (node (lf 16174686381) (lf 7379454317788934766616) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 17248321578) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16711868599) (lf 9224317869750525509644) (lf 16711868599) (lf 16711868599))) (node (node (lf 1237015) (lf 963859941058854942) (lf 7748542346939895201862) (lf 1237015)) (node (lf 8120639541) (lf 8043564129339985739806) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 134153707462726) (lf 14967038163) (lf 14967038163)) (node (lf 1056893) (lf 945833994456023054) (lf 1056893) (lf 1056893))) (node (node (lf 990895282853224588) (lf 837769597188259894) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 8043699252721969889338) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 675614718278418440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162407) (lf 16375463956) (lf 3162407) (lf 3162407))) (node (node (lf 11342766217) (lf 1144034165206794330) (lf 11342766217) (lf 11342766217)) (node (lf 179226167328839) (lf 945832893064945676) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105565) (lf 1098956383799328780) (lf 2105565) (lf 2105565)) (node (lf 3293523) (lf 7305658335394219212826) (lf 3293523) (lf 3293523)))) (node (node (node (lf 918828892453732493) (lf 878296495538143256) (lf 891803993067012134) (lf 918828892453732493)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448525) (lf 17248977060) (lf 14027448525) (lf 14027448525)) (node (lf 16712114361) (lf 7305586271203111387150) (lf 16712114361) (lf 16712114361))) (node (node (lf 117659959279767) (lf 963862690173468712) (lf 134154512351314) (lf 117659959279767)) (node (lf 67624059232307) (lf 7379508369780556333096) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901717) (lf 17248977006) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 84665214124052) (lf 3326211) (lf 3326211))) (node (node (lf 122608365592731) (lf 954865386523361338) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325175) (lf 9371873843126332932172) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 90169081184264) (lf 14832853205) (lf 14832853205)) (node (lf 3162419) (lf 909817294749253654) (lf 3162419) (lf 3162419))) (node (node (lf 26941055131661) (lf 6420169578360718196752) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502125705) (lf 88520215838734) (lf 119310502125705) (lf 119310502125705)) (node (lf 16644964520) (lf 7453160222693544607756) (lf 16644964520) (lf 16644964520)) (node (lf 3539297) (lf 1098976175948447770) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 11074084997) (lf 3539321) (lf 134151560003622) (lf 11074084997)) (node (lf 34637770711055) (lf 9371756716550672252944) (lf 34637770711055) (lf 34637770711055)) (node (lf 6241755149) (lf 16375881748) (lf 6241755149) (lf 6241755149)) (node (lf 138554170245292) (lf 7453232280287582666764) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 945864778902454314) (lf 9346855575561)) (node (lf 31339772796951) (lf 7379508363183486566428) (lf 31339772796951) (lf 31339772796951)) (node (lf 119860996235458) (lf 108856349114401) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135045110511911098) (lf 134151425605646) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 50031738740763) (lf 810743601377476654) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 9371783754641110941742) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626206978123) (lf 5682236760618164142088) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522833) (lf 91266847391764) (lf 3522833) (lf 3522833))) (node (node (lf 99517413531813) (lf 1080976071694614604) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 1157502079175065608) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 7748434226463977652232) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 7305712376390724501526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3408255) (lf 945864784405479494) (lf 110511187435657)) (node (lf 3288703017) (lf 9372062961325334003728) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 801729254693158938) (lf 61028197523471) (lf 61028197523471)) (node (lf 16174948529) (lf 1098976175008923660) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850312) (lf 774708756708950046) (lf 891810590136778802) (lf 7674638256168252850312)) (node (lf 105015642742935) (lf 8043735265026314502172) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 945853789087875122) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 1125977980355821582) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237069845) (lf 819754099167117364) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107381) (lf 9371864822732938641460) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139035) (lf 801715503818244104) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326235) (lf 909835981346619412) (lf 3326235) (lf 3326235))) (node (node (lf 95668787273890) (lf 1135023665269669972) (lf 95668787273890) (lf 95668787273890)) (node (lf 598021) (lf 141296639574028) (lf 598021) (lf 598021)) (node (lf 778273) (lf 134149546295304) (lf 778273) (lf 778273)) (node (lf 3260747) (lf 1126034057328541718) (lf 3260747) (lf 3260747)))) (node (node (node (lf 86321394720901) (lf 927831143100301328) (lf 909818389160345638) (lf 86321394720901)) (node (lf 8855234388183685070992) (lf 7379517368183718068248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999912930287337614) (lf 141300533067846) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16644751542) (lf 90169483100174) (lf 16644751542) (lf 16644751542))) (node (node (lf 47832447049751) (lf 1134996726899245086) (lf 945864780781600838) (lf 47832447049751)) (node (lf 12416639157) (lf 8855274911780210950174) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 945866983227408458) (lf 14430134423) (lf 14430134423)) (node (lf 2105597) (lf 1126034056791670798) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915343) (lf 954863187500105782) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309039) (lf 9371873833230728282170) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 6125012661583527231496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 6125012669280108625942) (lf 3309863) (lf 3309863))) (node (node (lf 12416524453) (lf 1144046259834699888) (lf 12416524453) (lf 12416524453)) (node (lf 117661167575234) (lf 88520082178060) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777825) (lf 747674506507747340) (lf 1777825) (lf 1777825)) (node (lf 3424599) (lf 1098969578878582810) (lf 3424599) (lf 3424599)))) (node (node (node (lf 43432789811215) (lf 819744752580083736) (lf 909818391576526886) (lf 43432789811215)) (node (lf 1387141674337476628) (lf 7600770212876601507868) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027432137) (lf 891803990382395425) (lf 14027432137) (lf 14027432137)) (node (lf 68727731871803) (lf 738675010813771790) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 48929945329673) (lf 1134999476013858856) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576115755) (lf 9372062974519473537064) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 137455329091706) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 84669777526804) (lf 3482023) (lf 3482023))) (node (node (lf 8191075032088930599054) (lf 1080966176089964602) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9371806279240076607646) (lf 9372062994310682837068) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 6567788562548890320904) (lf 14832804045) (lf 14832804045)) (node (lf 3309875) (lf 1125990076863430678) (lf 3309875) (lf 3309875))) (node (node (lf 97318390243469) (lf 8043483056850111528976) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819656) (lf 909815644944941070) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056427) (lf 6567734521552385032204) (lf 2056427) (lf 2056427)) (node (lf 3309935) (lf 1098987171064889370) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 1335429) (lf 3457393) (lf 9224281848650087874586) (lf 1335429)) (node (lf 11611185293) (lf 7526983229984559317008) (lf 11611185293) (lf 11611185293)) (node (lf 181425459003467) (lf 141296774529038) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175161517) (lf 90169349062668) (lf 16175161517) (lf 16175161517))) (node (node (lf 1216014783430770703) (lf 954852741401444376) (lf 9224317884044176670758) (lf 1216014783430770703)) (node (lf 134702322573477) (lf 9371657643955939688476) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948497) (lf 909818392851595302) (lf 16174948497) (lf 16174948497)) (node (lf 1702429936633724986) (lf 7453178238191565750286) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 101715094462601) (lf 837764099630121004) (lf 101715094462601) (lf 101715094462601)) (node (lf 67623924883483) (lf 9297969755648862617644) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368585) (lf 6124949611188743929864) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 108862657576980) (lf 3211529) (lf 3211529))) (node (node (lf 270367) (lf 927851485340483656) (lf 270367) (lf 270367)) (node (lf 499745) (lf 9372026969911710318676) (lf 499745) (lf 499745)) (node (lf 16980353181) (lf 1098969577670623240) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 7748380190965030502422) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3309947) (lf 115459727441962) (lf 40133852274697)) (node (lf 855780697969049742) (lf 7822320286348798918672) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849485) (lf 90170759233558) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438094895) (lf 801717702841679884) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849055752) (lf 918823944650850332) (lf 111058056986666) (lf 82209907429036952849055752)) (node (lf 93694038668630720082395158) (lf 7822257242551085383708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 141300800765994) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020102025499227422780) (lf 7453232281387094294542) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 102815008792731) (lf 927837191689322542) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 8043708253324154880046) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 7305550239107557474312) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211543) (lf 111055640805396) (lf 3211543) (lf 3211543))) (node (node (lf 774711505958748292) (lf 963883580894396494) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1450145) (lf 90170759118856) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 7748524298456525225992) (lf 14967070879) (lf 14967070879)) (node (lf 3211591) (lf 1098987170796453910) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900812294115631236) (lf 734170311808974864) (lf 111061681160266) (lf 900812294115631236)) (node (lf 7583703057) (lf 7526974227183351070744) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1157540563290570778) (lf 114912858300559) (lf 114912858300559)) (node (lf 138555110105300) (lf 1098987170125365260) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 46732801155093) (lf 878304192522305566) (lf 1098989371698790450) (lf 46732801155093)) (node (lf 1515577) (lf 9371927859933582409756) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1125997774183022642) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093889002892771967038) (lf 891790798927478798) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 85837127663781805736230924) (lf 954862087988478004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 9371864823832450269238) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 134149545558024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 945866977925742612) (lf 3490077) (lf 3490077))) (node (node (lf 10920724719606218145800) (lf 1135024764781297750) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459212463857270788) (lf 141298251169804) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1827037) (lf 6124958620587021942796) (lf 1827037) (lf 1827037)) (node (lf 3457357) (lf 909817295017689114) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552868493) (lf 1116982327450206224) (lf 7305712385186817523750) (lf 112711552868493)) (node (lf 168229171789875) (lf 7822257240352062128152) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 11006754849) (lf 5436465169) (lf 5436465169)) (node (lf 1693423836756377656) (lf 78072707710990) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 118208171548823) (lf 819747502097350696) (lf 1126034060549767238) (lf 118208171548823)) (node (lf 12416622745) (lf 8043699237328807100446) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 134153975636042) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 891795194289242132) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798350) (lf 1116992774085738550) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 9371927876426256826426) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 9224065665972369047560) (lf 6241869853) (lf 6241869853)) (node (lf 3244331) (lf 7748326147769501958166) (lf 3244331) (lf 3244331))) (node (node (lf 32438747504683) (lf 6420151563962208682000) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 141296773791758) (lf 44535120453641) (lf 44535120453641)) (node (lf 1597603) (lf 945832893064839180) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 945840589646413850) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 1126034057596977178) (lf 872488965)) (node (lf 26941189349415) (lf 9371720687753653223440) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053955576194228418) (lf 11007172628) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16980517069) (lf 945846091097194508) (lf 16980517069) (lf 16980517069))) (node (node (lf 113811198828687) (lf 1116982327987077144) (lf 891810587452260394) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 9297933718055750565916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1522266157846528083) (lf 91266847391777) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204578791643) (lf 747687707626749966) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 972878685320454294) (lf 954857689941966892) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001394393267) (lf 9298113870836938735660) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564270233) (lf 7453115184498247565320) (lf 14564270233) (lf 14564270233)) (node (lf 3326221) (lf 16375906324) (lf 3326221) (lf 3326221))) (node (node (lf 1319071) (lf 1080973872671359048) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 9372081016405773746266) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 909801896485928968) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 801723200399818774) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277828) (lf 3416479) (lf 891810593760657458) (lf 9740205143287027277828)) (node (lf 855780697969049742) (lf 9371864802941729341456) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 990906280989769868) (lf 134150485188630) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974385) (lf 76973196263436) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 963859940924637212) (lf 134154512121898) (lf 114908697059465)) (node (lf 12416639143) (lf 9297996768450533867548) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269854716114) (lf 141301337702442) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067245789) (lf 9224119712466432475150) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 102265185861787) (lf 963865988708352046) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107771) (lf 9371927869829187059758) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 1098956383530893320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408153) (lf 137447141097492) (lf 3408153) (lf 3408153))) (node (node (lf 30239724216359) (lf 1117005968225271886) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 801715509120090120) (lf 1630403) (lf 1630403)) (node (lf 17114587343) (lf 7748542312855034740744) (lf 17114587343) (lf 17114587343)) (node (lf 3342663) (lf 1098989369819742230) (lf 3342663) (lf 3342663)))) (node (node (node (lf 24740957921293) (lf 774708755769425936) (lf 134154512793682) (lf 24740957921293)) (node (lf 16174686383) (lf 7379409281792660979736) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 141298385584166) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461982617780) (lf 1098989369148653580) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10182981046451145187332) (lf 927831144039825438) (lf 9224317890641246437426) (lf 10182981046451145187332)) (node (lf 8120639543) (lf 6862963501421172195358) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 108859033698337) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118423230) (lf 909805197436993550) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 990879889489084556) (lf 1116991674574110772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091037) (lf 9372026953419035902006) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 7305586267904576503816) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473695) (lf 115456103563284) (lf 3473695) (lf 3473695))) (node (node (lf 11342766245) (lf 1117012565295038554) (lf 11342766245) (lf 11342766245)) (node (lf 1468220762757857351) (lf 801729253753634828) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 7453124193896525578252) (lf 1826977) (lf 1826977)) (node (lf 3195219) (lf 1125990077131866138) (lf 3195219) (lf 3195219)))) (node (node (node (lf 774704907479523460) (lf 734173610880778264) (lf 1098976176753754150) (lf 774704907479523460)) (node (lf 102266662445218) (lf 9371927857734559154200) (lf 102266662445218) (lf 102266662445218)) (node (lf 7583965257) (lf 16375906337) (lf 7583965257) (lf 7583965257)) (node (lf 2040025) (lf 6124994650483552600078) (lf 2040025) (lf 2040025))) (node (node (lf 117658348617879) (lf 927833893154439208) (lf 134153975480394) (lf 117658348617879)) (node (lf 9150418326558640242840) (lf 9298140884738121613342) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901719) (lf 134154512769106) (lf 8120901719) (lf 8120901719)) (node (lf 3260675) (lf 1125982378402168852) (lf 3260675) (lf 3260675))) (node (node (lf 122606218076311) (lf 900822190994817082) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 9371927884122838220872) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 891802895300214792) (lf 8389369933) (lf 8389369933)) (node (lf 3391789) (lf 90170020151318) (lf 3391789) (lf 3391789))) (node (node (lf 163831125213227) (lf 7600743184681767469072) (lf 163831125213227) (lf 163831125213227)) (node (lf 14027399367) (lf 90169483993102) (lf 14027399367) (lf 14027399367)) (node (lf 16174882985) (lf 6124994649384040972300) (lf 16174882985) (lf 16174882985)) (node (lf 3473761) (lf 7305712378589747757082) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 106501) (lf 3449251) (lf 909818395200405542) (lf 106501)) (node (lf 25841409253391) (lf 9371729694952907980816) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448843) (lf 97867339808788) (lf 5436448843) (lf 5436448843)) (node (lf 138554573144268) (lf 747674506776330252) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 927837191354318991) (lf 756694358065217564) (lf 134152364376106) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 7600842270470639566876) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410953392339) (lf 97867339808810) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052860663447770) (lf 909817294212382734) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 32437673631771) (lf 1116987276527599660) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 9372026947921477763116) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278219) (lf 9224002615577585745928) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440913) (lf 891803990382395412) (lf 3440913) (lf 3440913))) (node (node (lf 1351843) (lf 927853684363739212) (lf 1351843) (lf 1351843)) (node (lf 2105535) (lf 88521021857818) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 1125974681820938248) (lf 8523604055) (lf 8523604055)) (node (lf 3473729) (lf 82470754402326) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 134152365310002) (lf 92919001325701)) (node (lf 3288719401) (lf 9298140877041540218896) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 747686059164614682) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974481) (lf 7453286323483111211020) (lf 1974481) (lf 1974481))) (node (node (lf 114910844559497) (lf 1134996726765027356) (lf 137455329034282) (lf 114910844559497)) (node (lf 100617327796375) (lf 8043699236229295472668) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 17248976938) (lf 1761367) (lf 1761367)) (node (lf 16980549853) (lf 945833992576647182) (lf 16980549853) (lf 16980549853))) (node (node (lf 119859250970779) (lf 1116988376039227438) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094009373) (lf 8043618184630142189620) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 90169080446984) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244315) (lf 97863917256724) (lf 3244315) (lf 3244315))) (node (node (lf 161631833538599) (lf 981901277938794580) (lf 161631833538599) (lf 161631833538599)) (node (lf 630857) (lf 725157614727577612) (lf 630857) (lf 630857)) (node (lf 778333) (lf 945830695921139720) (lf 778333) (lf 778333)) (node (lf 3162443) (lf 9224317875248083648534) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9887652997286160605188) (lf 837759150552727568) (lf 137455329378426) (lf 9887652997286160605188)) (node (lf 11879653521) (lf 7527046284777389129752) (lf 11879653521) (lf 11879653521)) (node (lf 936862535504150670) (lf 97867542044722) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114521783) (lf 134149814730764) (lf 17114521783) (lf 17114521783))) (node (node (lf 30238650343447) (lf 981874339568369694) (lf 909835983762571334) (lf 30238650343447)) (node (lf 3825541145) (lf 7379508364282998194206) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 1126008766681628705) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056889) (lf 9224317870850037137422) (lf 1056889) (lf 1056889))) (node (node (lf 1302559) (lf 900819991971561526) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 9371864826031473524794) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 1098960781577469960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 137447141654548) (lf 3211559) (lf 3211559))) (node (node (lf 97318121808009) (lf 1117024659922944112) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393167559) (lf 945844441829752844) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 9224011624975863758860) (lf 1810593) (lf 1810593)) (node (lf 3342675) (lf 7453232287984164061210) (lf 3342675) (lf 3342675)))) (node (node (node (lf 918828892453707908) (lf 783715955561054232) (lf 1098987171870195750) (lf 918828892453707908)) (node (lf 33538661834773) (lf 6862900449926877265948) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448521) (lf 141304022728826) (lf 14027448521) (lf 14027448521)) (node (lf 2056315) (lf 7453160223793056235534) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 981877088682983464) (lf 1126015363751723090) (lf 1253401)) (node (lf 33539064422427) (lf 9371765736944066543656) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385241) (lf 141304022384750) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 801725399422943252) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 963872585778118714) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 9298113888429124780108) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 134151425556488) (lf 14832853197) (lf 14832853197)) (node (lf 3195187) (lf 945846091768283158) (lf 3195187) (lf 3195187))) (node (node (lf 33538124898317) (lf 6862891436130552741904) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512009) (lf 141296773971982) (lf 13490512009) (lf 13490512009)) (node (lf 16107765928) (lf 7748308127873434304524) (lf 16107765928) (lf 16107765928)) (node (lf 3211631) (lf 9224173762259030786074) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 11074117765) (lf 3187075) (lf 1125991177314582566) (lf 11074117765)) (node (lf 61026049777679) (lf 7822257235954015617040) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458444) (lf 17248976916) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554572898476) (lf 7748380185467472363532) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 26939175854093) (lf 819744752848519196) (lf 108859033698346) (lf 26939175854093)) (node (lf 34638307680295) (lf 8043591149838238384156) (lf 34638307680295) (lf 34638307680295)) (node (lf 119861130453186) (lf 108862456250410) (lf 119861130453186) (lf 119861130453186)) (node (lf 1144052309766652090) (lf 1125990076326559758) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1270046982769180699) (lf 819750800632234030) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9224227824150620029082) (lf 7600959373956556062766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398212635) (lf 738668413341253640) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 134151558971412) (lf 3178773) (lf 3178773))) (node (node (lf 95119098552453) (lf 1117004868713644108) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 725157614459142152) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 801715507845021704) (lf 8523603999) (lf 8523603999)) (node (lf 3178821) (lf 7453286328980669349910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110512261177481) (lf 3441023) (lf 108862657904710) (lf 110512261177481)) (node (lf 3288702993) (lf 9372080975723843518480) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 891801247240732698) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028053) (lf 9224173754562449391628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 783715955963707422) (lf 1098987172675502130) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 9298113862040845713436) (lf 12819292327) (lf 12819292327)) (node (lf 52232641372183) (lf 1157540564901183538) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 7305712371992677990414) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069837) (lf 837768497676632116) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 9298113875234985246772) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 891787497707831304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 945864778902454292) (lf 3375389) (lf 3375389))) (node (node (lf 100066833784994) (lf 1144030864524427348) (lf 100066833784994) (lf 100066833784994)) (node (lf 696397) (lf 725162012774154252) (lf 696397) (lf 696397)) (node (lf 761937) (lf 1125974681821495304) (lf 761937) (lf 761937)) (node (lf 3293515) (lf 747687708432056346) (lf 3293515) (lf 3293515)))) (node (node (node (lf 95117487743109) (lf 954852740864573456) (lf 945847186716180518) (lf 95117487743109)) (node (lf 1466419) (lf 7896026202248525037592) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 111061680865313) (lf 1712209) (lf 1712209)) (node (lf 17047404726) (lf 747675606019375118) (lf 17047404726) (lf 17047404726))) (node (node (lf 1252030385236410391) (lf 1144003926154002462) (lf 1098993771087544390) (lf 1252030385236410391)) (node (lf 12416639145) (lf 9150422816960100646942) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 111058056986657) (lf 14967038151) (lf 14967038151)) (node (lf 2105593) (lf 90170019987476) (lf 2105593) (lf 2105593))) (node (node (lf 52231030431771) (lf 954870335600754742) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 8043735281518988918842) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 693629112224530440) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 693636808805924886) (lf 3326247) (lf 3326247))) (node (node (lf 11342749833) (lf 1135043456478969976) (lf 11342749833) (lf 11342749833)) (node (lf 117661570228418) (lf 141296640311308) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105553) (lf 76968632680460) (lf 2105553) (lf 2105553)) (node (lf 3473751) (lf 9224119719063502241818) (lf 3473751) (lf 3473751)))) (node (node (node (lf 43433863553039) (lf 837759151089598488) (lf 1098989370893484070) (lf 43433863553039)) (node (lf 101716973740197) (lf 8043492070646436053020) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948557) (lf 891803996489564198) (lf 16174948557) (lf 16174948557)) (node (lf 69827243499579) (lf 6125012664882062114830) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054144109948558278664) (lf 1144006675268616232) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 34638576050203) (lf 9372080988917983051816) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 141304023384186) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 1125984577425457172) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 1116994973108994106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516157) (lf 9372081008709192351820) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 7305658325498614562824) (lf 16980353237) (lf 16980353237)) (node (lf 3326259) (lf 747680004334469142) (lf 3326259) (lf 3326259))) (node (node (lf 11879686309) (lf 9371648630159615164432) (lf 11879686309) (lf 11879686309)) (node (lf 1663051) (lf 1157536164438687758) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 7305604284502109274124) (lf 1925323) (lf 1925323)) (node (lf 3342703) (lf 9224263834251578359834) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 1597573) (lf 3482023) (lf 9224317877447106904090) (lf 1597573)) (node (lf 12684992653) (lf 8043492064049366286352) (lf 12684992653) (lf 12684992653)) (node (lf 181425459019851) (lf 134151224279054) (lf 181425459019851) (lf 181425459019851)) (node (lf 16980467917) (lf 801730903021076492) (lf 16980467917) (lf 16980467917))) (node (node (lf 96217938927759) (lf 963859940656201752) (lf 134151559561254) (lf 96217938927759)) (node (lf 134702591025317) (lf 7379454319987958022172) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 1157536166049300518) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204713140443) (lf 7748326143371455447054) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119307280507017) (lf 900814494413422636) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558541550665754) (lf 9371765739143089799212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 630578717441228808) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 111061680865300) (lf 3293449) (lf 3293449))) (node (node (lf 270365) (lf 954873083104755784) (lf 270365) (lf 270365)) (node (lf 1056825) (lf 9372081013107238862932) (lf 1056825) (lf 1056825)) (node (lf 9298154428528259072156) (lf 9224119709167897591816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3391803) (lf 747680008897871894) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3342715) (lf 11006754858) (lf 40134926016521)) (node (lf 104465417232550) (lf 7896107262643771342864) (lf 104465417232550) (lf 104465417232550)) (node (lf 13758980237) (lf 88520752709654) (lf 13758980237) (lf 13758980237)) (node (lf 1648386740367253550) (lf 891789696731267084) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 134153975185450) (lf 79724190736521)) (node (lf 101717107957927) (lf 8043618171436002656284) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206611) (lf 115454224187425) (lf 134705007206611) (lf 134705007206611)) (node (lf 14020102025499227422780) (lf 7748380186566983991310) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 120407194837147) (lf 927848737299611694) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 9371873826633658515502) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 7453124191697502322696) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 115454224187412) (lf 3277079) (lf 3277079))) (node (node (lf 810740302977712260) (lf 981897979403911246) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 2105521) (lf 74769609531400) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 891787500392595464) (lf 14967038159) (lf 14967038159)) (node (lf 3227975) (lf 9224263832052555104278) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294652502148) (lf 734172510832263184) (lf 134153975922762) (lf 900812294652502148)) (node (lf 11879702701) (lf 8043483061248158040088) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 88521021702170) (lf 114912858267791) (lf 114912858267791)) (node (lf 138555110105268) (lf 9224263826554996965388) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 29139004465157) (lf 900809546275553310) (lf 9224281861844227407922) (lf 29139004465157)) (node (lf 3825655861) (lf 9372026939125384740892) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 909835987185123398) (lf 14564384979) (lf 14564384979)) (node (lf 17114816735) (lf 1098987170259582990) (lf 17114816735) (lf 17114816735))) (node (node (lf 103914386186381) (lf 963869287243235380) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 9371873831031705026614) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 1125974681820758024) (lf 138003676356763) (lf 138003676356763)) (node (lf 3359007) (lf 111058056986644) (lf 3359007) (lf 3359007))) (node (node (lf 1333096279248805896) (lf 1144031964036055126) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1630279) (lf 747686058225090572) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 639588115719241740) (lf 1827033) (lf 1827033)) (node (lf 3359055) (lf 945846092036718618) (lf 3359055) (lf 3359055)))) (node (node (node (lf 95118293049477) (lf 1134996725959720976) (lf 7453286337776762372134) (lf 95118293049477)) (node (lf 168229171806259) (lf 7896044216647034552344) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 11007172718) (lf 5436448841) (lf 5436448841)) (node (lf 1693423836756377656) (lf 134149948211214) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 118209782161559) (lf 837761900606865448) (lf 945866979804856394) (lf 118209782161559)) (node (lf 16711622837) (lf 8043708244528061857822) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 141303620386890) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 909809593067159572) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614550765582) (lf 1135007172595253302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 9372026955618059157562) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 747687707224096776) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 693636813369327638) (lf 3260715) (lf 3260715))) (node (node (lf 1342104577880981547) (lf 6862873421732043227152) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5436416009) (lf 725162012908371982) (lf 5436416009) (lf 5436416009)) (node (lf 15705063586) (lf 76973196083212) (lf 15705063586) (lf 15705063586)) (node (lf 3375457) (lf 84669777657882) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1409359877) (lf 3375481) (lf 91270471303206) (lf 1409359877)) (node (lf 26941189349391) (lf 7527055287578597376016) (lf 26941189349391) (lf 26941189349391)) (node (lf 1053962173263995074) (lf 17248321556) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16980517037) (lf 90169349619724) (lf 16980517037) (lf 16980517037))) (node (node (lf 95668115996815) (lf 1134996726496591896) (lf 909824986230177834) (lf 95668115996815)) (node (lf 1098981675520925874) (lf 9371720694350722990108) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 185823237144659) (lf 91270270533670) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204578791611) (lf 90169483280398) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7969822190145161576584) (lf 963864889196724268) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393243) (lf 8855419034664868462636) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 7748263089678137262088) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 137449960325140) (lf 3211535) (lf 3211535))) (node (node (lf 1319069) (lf 1117002669690388552) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 9372063014101892137072) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 945830694041763848) (lf 8523604059) (lf 8523604059)) (node (lf 3375425) (lf 891795194289405974) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083120300036) (lf 3441021) (lf 909824992270172210) (lf 9740205152083120300036)) (node (lf 104465350049934) (lf 8043708236831480463376) (lf 104465350049934) (lf 104465350049934)) (node (lf 1695823) (lf 134151224344598) (lf 1695823) (lf 1695823)) (node (lf 1657395039200722992) (lf 134149814173708) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 114910844559503) (lf 981874339434151964) (lf 1126015363751493674) (lf 114910844559503)) (node (lf 12416639127) (lf 9371783744745506291740) (lf 12416639127) (lf 12416639127)) (node (lf 134154915848402) (lf 10805428266) (lf 134154915848402) (lf 134154915848402)) (node (lf 139105067245757) (lf 801718802353307662) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119857371906203) (lf 981880387217866798) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094074925) (lf 9298239972726016966702) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357895706) (lf 9224011622776840503304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424537) (lf 891810587452260372) (lf 3424537) (lf 3424537))) (node (node (lf 1324087980348211239) (lf 1135020366734786638) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663171) (lf 945844441561317384) (lf 1663171) (lf 1663171)) (node (lf 14966972575) (lf 909801898902110216) (lf 14966972575) (lf 14966972575)) (node (lf 3424585) (lf 9224281846451064619030) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42333143965709) (lf 783715955024183312) (lf 1126015366570393682) (lf 42333143965709)) (node (lf 11879686313) (lf 7600770210677578252312) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 11006197793) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114800343) (lf 9224281840953506480140) (lf 17114800343) (lf 17114800343))) (node (node (lf 10182981059645284720644) (lf 927848736225869854) (lf 134152364867634) (lf 10182981059645284720644)) (node (lf 3825639465) (lf 7527046288075924013086) (lf 3825639465) (lf 3825639465)) (node (lf 14564384919) (lf 108862456578118) (lf 14564384919) (lf 14564384919)) (node (lf 2105473) (lf 1098989369282871310) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224602) (lf 1135006073083625524) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298010295745849426076) (lf 9372062982216054931510) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407790235) (lf 7453160220494521352200) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490079) (lf 134154512121876) (lf 3490079) (lf 3490079))) (node (node (lf 11879653543) (lf 1135026963804553306) (lf 11879653543) (lf 11879653543)) (node (lf 179225630408775) (lf 891801246301208588) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 7748272099076415275020) (lf 1810649) (lf 1810649)) (node (lf 3227987) (lf 747682203357724698) (lf 3227987) (lf 3227987)))) (node (node (node (lf 918820095555379332) (lf 756694357796782104) (lf 7453376409769309945894) (lf 918820095555379332)) (node (lf 102266796662946) (lf 9372026936926361485336) (lf 102266796662946) (lf 102266796662946)) (node (lf 5436416017) (lf 16375906465) (lf 5436416017) (lf 5436416017)) (node (lf 2039993) (lf 675618012249899022) (lf 2039993) (lf 2039993))) (node (node (lf 117659959230615) (lf 954855490918711336) (lf 1126010965705211978) (lf 117659959230615)) (node (lf 1531963) (lf 9371927861033094037534) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 141303620452434) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 90170288455700) (lf 3293443) (lf 3293443))) (node (node (lf 105014032031887) (lf 918836589504331834) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 9372026963314640552008) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 909817293809729544) (lf 6241755165) (lf 6241755165)) (node (lf 3457325) (lf 801730903692165142) (lf 3457325) (lf 3457325))) (node (node (lf 163831125229611) (lf 8043465042451602014224) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912455614601) (lf 747686058359308302) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711753897) (lf 675616912738271244) (lf 16711753897) (lf 16711753897)) (node (lf 3490145) (lf 7453286331179692605466) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 172037) (lf 3473785) (lf 945847192219435046) (lf 172037)) (node (lf 61026049810471) (lf 6862999522521609830416) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996941) (lf 111061479538708) (lf 5167996941) (lf 5167996941)) (node (lf 138554573144236) (lf 6567788564747913576460) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 113261375897743) (lf 774708756574732316) (lf 1125997771565187114) (lf 113261375897743)) (node (lf 1499191) (lf 8043564128240474112028) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 97865192325162) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144052860663447738) (lf 945846091231412238) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 50029859676187) (lf 1135001675037114412) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001260109979) (lf 9372080991117006307372) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626206978131) (lf 639585915219591176) (lf 67626206978131) (lf 67626206978131)) (node (lf 3457297) (lf 909818389160312852) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 954875282128011340) (lf 1368227) (lf 1368227)) (node (lf 1548473) (lf 725156514947497992) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 7305712368694143107080) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 134150485262358) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 1125997774384349234) (lf 110512261111941)) (node (lf 3288719377) (lf 9371927853336512643088) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 84665214181402) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974449) (lf 7748434228663000907788) (lf 1974449) (lf 1974449))) (node (node (lf 7674566190327676371080) (lf 1144003926019784732) (lf 7453376416366379712562) (lf 7674566190327676371080)) (node (lf 12282388647) (lf 9298077833243826683932) (lf 12282388647) (lf 12282388647)) (node (lf 48934106587207) (lf 137449758998570) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549821) (lf 78072707891214) (lf 16980549821) (lf 16980549821))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 9297996781644673400884) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 747672307484491784) (lf 138003542139083) (lf 138003542139083)) (node (lf 3277083) (lf 134152364376084) (lf 3277083) (lf 3277083))) (node (node (lf 100617059377319) (lf 1080980469741125716) (lf 100617059377319) (lf 100617059377319)) (node (lf 5167980549) (lf 88520081440780) (lf 5167980549) (lf 5167980549)) (node (lf 778329) (lf 1098993766926794760) (lf 778329) (lf 778329)) (node (lf 3195211) (lf 134150485819414) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9887797112474236461060) (lf 900809545336029200) (lf 801731996492840998) (lf 9887797112474236461060)) (node (lf 16174686377) (lf 7600842268271616311320) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728590) (lf 97867541782578) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17047683286) (lf 1125976880844750860) (lf 17047683286) (lf 17047683286))) (node (node (lf 47830836387863) (lf 1080953531370700830) (lf 1098989373040967750) (lf 47830836387863)) (node (lf 8120639529) (lf 7527109338470707314718) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 1126008769299300422) (lf 14430134471) (lf 14430134471)) (node (lf 1056881) (lf 134149948948494) (lf 1056881) (lf 1056881))) (node (node (lf 17044242358287) (lf 918834390481076278) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 8043708259921224646714) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 9224047651573859532808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 137455329034260) (lf 3227943) (lf 3227943))) (node (node (lf 11879653541) (lf 1135039058432458864) (lf 11879653541) (lf 11879653541)) (node (lf 963883583378350274) (lf 945832896219463692) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777873) (lf 675616911396077580) (lf 1777873) (lf 1777873)) (node (lf 3424597) (lf 7748380193164053757978) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1171471) (lf 878297595049787416) (lf 9224263840848648126502) (lf 1171471)) (node (lf 1387141674337476658) (lf 7379409283991684235292) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 16174948559) (lf 91270269976614) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979483) (lf 675618016813301774) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 13745439023113) (lf 1080956280485314600) (lf 1126034061355073618) (lf 13745439023113)) (node (lf 67624059232299) (lf 7379535391378320605224) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 137455329034273) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 891797393312530452) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 981886984287633466) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 9371927886321861476428) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1125990075923906568) (lf 16980353243) (lf 16980353243)) (node (lf 3227955) (lf 90170020708374) (lf 3227955) (lf 3227955))) (node (node (lf 11068316686594672508940) (lf 7379400270195359711248) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027399305) (lf 801729253887852558) (lf 14027399305) (lf 14027399305)) (node (lf 16644636840) (lf 675616917301673996) (lf 16644636840) (lf 16644636840)) (node (lf 3244399) (lf 7453376403172240179226) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 90169349832837) (lf 3219847) (lf 97867541135402) (lf 90169349832837)) (node (lf 91277957943850287122137102) (lf 8043618164838932889616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432139) (lf 137447141023764) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574799) (lf 747674511339733004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854089) (lf 837759151358033948) (lf 134153706717226) (lf 26939175854089)) (node (lf 34638307680279) (lf 7379517370382741323804) (lf 34638307680279) (lf 34638307680279)) (node (lf 1744981) (lf 111055640805409) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 747675606287958030) (lf 2072701) (lf 2072701))) (node (node (lf 1270064574955225115) (lf 837765199141748782) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1126004373065261210) (lf 8855337970971087274030) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 6124958618387998687240) (lf 67626206978075) (lf 67626206978075)) (node (lf 3195157) (lf 1125991174495322132) (lf 3195157) (lf 3195157))) (node (node (lf 99517145063557) (lf 1135019267223158860) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 88519813005320) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1098976174740488200) (lf 14967070935) (lf 14967070935)) (node (lf 3293509) (lf 1098976175680012310) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 134153707487302) (lf 110512261243017)) (node (lf 7583703085) (lf 5829873772398985314328) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 891797397272313882) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028021) (lf 7453376395475658784780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944596496389) (lf 810737553727979550) (lf 9224263847445717893170) (lf 15944596496389)) (node (lf 12819292311) (lf 8855419025868775440412) (lf 12819292311) (lf 12819292311)) (node (lf 12617996333166656897046) (lf 141299190448178) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 14093889002893577404510) (lf 7453286324582622838798) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 85835946946058649289785356) (lf 900818892459933748) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 9371927873127721943092) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 909801896485748744) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391773) (lf 108859033698324) (lf 3391773) (lf 3391773))) (node (node (lf 100067236438178) (lf 981902377450422358) (lf 100067236438178) (lf 100067236438178)) (node (lf 5704884229) (lf 1157507577001721868) (lf 5704884229) (lf 5704884229)) (node (lf 729169) (lf 1126034056389017608) (lf 729169) (lf 729169)) (node (lf 3342667) (lf 90170288586778) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112709673787525) (lf 963859940119330832) (lf 91266847424550) (lf 112709673787525)) (node (lf 32439284441139) (lf 9371765728147973521432) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 111061681578058) (lf 5436465229) (lf 5436465229)) (node (lf 206716776947800) (lf 78068144308238) (lf 206716776947800) (lf 206716776947800))) (node (node (lf 1252047979033067543) (lf 774711505823563816) (lf 9224317901636362715206) (lf 1252047979033067543)) (node (lf 12416639129) (lf 9297996769550045495326) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 111061479833674) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105585) (lf 747680004065902612) (lf 2105585) (lf 2105585))) (node (node (lf 86440483642843358226989070) (lf 963870386754863158) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341879) (lf 8855419042361449857082) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 7305604282303086018568) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 6567734527049943171094) (lf 3424553) (lf 3424553))) (node (node (lf 11879653513) (lf 1144052854756982908) (lf 11879653513) (lf 11879653513)) (node (lf 1646665) (lf 134151224262668) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 801717702841499660) (lf 1712289) (lf 1712289)) (node (lf 3359067) (lf 801725399423074330) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43433863667727) (lf 878304192119652376) (lf 9224281855247157641254) (lf 43433863667727)) (node (lf 134702591025331) (lf 8855148809891132719132) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 891803994342080550) (lf 14027432081) (lf 14027432081)) (node (lf 1702429936701104218) (lf 693632410759413774) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 84628054252200188107210772) (lf 783720904101576748) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 32439015923739) (lf 7527055302971760164908) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 5239505895649074839560) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 91270471270420) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104910) (lf 1135009371618508858) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 9298140911126400680014) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 7453232278088559411208) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 6567788570245471715350) (lf 3391797) (lf 3391797))) (node (node (lf 11879686285) (lf 6346391609265000529936) (lf 11879686285) (lf 11879686285)) (node (lf 50033081294923) (lf 945844441963970574) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 693631315811188748) (lf 16846250187) (lf 16846250187)) (node (lf 3375473) (lf 7748542322750639390746) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 13020446852) (lf 3506545) (lf 134150754254874) (lf 13020446852)) (node (lf 846773498580074636) (lf 6420241635954756255760) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 1125988427059118094) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980467885) (lf 891802895568650252) (lf 16980467885) (lf 16980467885))) (node (node (lf 113810124972175) (lf 981874339165716504) (lf 1125991174495911974) (lf 113810124972175)) (node (lf 134702859460773) (lf 6862963500321660567580) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 945847192018108454) (lf 1728595) (lf 1728595)) (node (lf 140204713140411) (lf 693632415322816526) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119309428007063) (lf 918828892922937388) (lf 119309428007063) (lf 119309428007063)) (node (lf 94905178124558541550600218) (lf 8043618180232095678508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 6567671468958578475016) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 115459727441940) (lf 3178765) (lf 3178765))) (node (node (lf 270361) (lf 963880282359513160) (lf 270361) (lf 270361)) (node (lf 401441) (lf 9372026971011221946454) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 801715503818424328) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 1098969578610147350) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 16375906346) (lf 40134926082057)) (node (lf 96768768655502) (lf 8043681215233716191248) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027432077) (lf 909815645481811990) (lf 14027432077) (lf 14027432077)) (node (lf 1648379043718479918) (lf 909804095509184524) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 97316511015053) (lf 927848736091652124) (lf 1126010965704917034) (lf 97316511015053)) (node (lf 12416639155) (lf 8855274910680699322396) (lf 12416639155) (lf 12416639155)) (node (lf 1098999269854716114) (lf 115459526115370) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1711438235534327868) (lf 747675610851360782) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 120409073885339) (lf 954858789453594670) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 8855419035764380090414) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 7748272096877392019464) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326231) (lf 7382319124) (lf 3326231) (lf 3326231))) (node (node (lf 810742502000967812) (lf 981897981551394894) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 2105505) (lf 88519813185544) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 1098987169856929800) (lf 17114587351) (lf 17114587351)) (node (lf 3260743) (lf 7748542320551616135190) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900812294652559497) (lf 734173610343907344) (lf 1126010968523882570) (lf 900812294652559497)) (node (lf 11879702697) (lf 6420178589958019465240) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 134151224377370) (lf 122609439695047) (lf 122609439695047)) (node (lf 136355885252788) (lf 7748542315054057996300) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 945853785665323058) (lf 46732801187861)) (node (lf 3825655849) (lf 9372080982320913285148) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1157536168196784198) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114816703) (lf 9224263827654508593166) (lf 17114816703) (lf 17114816703))) (node (node (lf 121506572230797) (lf 981883685752750132) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 6124994647185017716744) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408159) (lf 134153975185428) (lf 3408159) (lf 3408159))) (node (node (lf 101716168335525) (lf 1080983768276009050) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 76968632786956) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 6567680478356856487948) (lf 1827025) (lf 1827025)) (node (lf 3457359) (lf 90170289143834) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112710479093893) (lf 1144003925214478352) (lf 7748434242956652068902) (lf 112710479093893)) (node (lf 102816619602099) (lf 8043618169236979400728) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965261) (lf 11006910574) (lf 7583965261) (lf 7583965261)) (node (lf 2040053) (lf 1125977980355641358) (lf 2040053) (lf 2040053))) (node (node (lf 118209782210711) (lf 900812295390167080) (lf 1098993771355979850) (lf 118209782210711)) (node (lf 12416524441) (lf 8855419026968287068190) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 1126010966175072330) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 82470754238484) (lf 3227907) (lf 3227907))) (node (node (lf 87421577519247) (lf 1144014371850010678) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 8855365006862502707272) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 90169080627208) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 9224065673668950442006) (lf 3309867) (lf 3309867))) (node (node (lf 1342104577880981547) (lf 7379382255796850196496) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5973286921) (lf 725164211931660302) (lf 5973286921) (lf 5973286921)) (node (lf 16712081609) (lf 134149813993484) (lf 16712081609) (lf 16712081609)) (node (lf 3408225) (lf 134150753697818) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 73733) (lf 3408249) (lf 801732004143317030) (lf 73733)) (node (lf 26941189316623) (lf 7600842263873569800208) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053962173398212802) (lf 2818842644) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16174915757) (lf 134151425589260) (lf 16174915757) (lf 16174915757))) (node (node (lf 113260302041231) (lf 1144003925751349272) (lf 945853783786012714) (lf 113260302041231)) (node (lf 1098979476296319140) (lf 7379481341585722294300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 185823505580115) (lf 141298385141798) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578660539) (lf 801730903155294222) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454280) (lf 981879287706239020) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 105015911276699) (lf 9298140892434703007788) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150562459341049888920) (lf 630578722004631560) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3244303) (lf 91262283989012) (lf 3244303) (lf 3244303))) (node (node (lf 1319065) (lf 1135017068199903304) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 9372081028500401651824) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 74774173007880) (lf 6376087583) (lf 6376087583)) (node (lf 3408193) (lf 909809593067323414) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083657170948) (lf 3473789) (lf 945853789289201714) (lf 9740205152083657170948)) (node (lf 1450033) (lf 8043735258429244735504) (lf 1450033) (lf 1450033)) (node (lf 44535523139655) (lf 134150485975062) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323012656) (lf 1125976880844193804) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697043081) (lf 1080953531236483100) (lf 16375463978) (lf 114908697043081)) (node (lf 105015642841255) (lf 7822320292945868685340) (lf 105015642841255) (lf 105015642841255)) (node (lf 134155184283858) (lf 17247879210) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980599005) (lf 891790796242894862) (lf 16980599005) (lf 16980599005))) (node (node (lf 981886983952629915) (lf 981891932828155950) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074909) (lf 9372026949020989390894) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 675614712372822024) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 909824986230177812) (lf 3490073) (lf 3490073))) (node (node (lf 161631296618535) (lf 1144027565989544014) (lf 161631296618535) (lf 161631296618535)) (node (lf 1728707) (lf 88519813742600) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 1098989368880218120) (lf 17114587295) (lf 17114587295)) (node (lf 3457353) (lf 945838392502534166) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42334217707533) (lf 810737552788455440) (lf 16375906414) (lf 42334217707533)) (node (lf 11879686289) (lf 8043492068447412797464) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728646) (lf 11007172650) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 17114800311) (lf 945832894944395276) (lf 17114800311) (lf 17114800311))) (node (node (lf 10182981059645553156100) (lf 954852741804097566) (lf 1125997771565678642) (lf 10182981059645553156100)) (node (lf 3825639449) (lf 8043555122140730982430) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 141300532625478) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056895) (lf 9224281842053018107918) (lf 1056895) (lf 1056895))) (node (node (lf 8117414157133615939724) (lf 1144013272338382900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 9372080996614564446262) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 7748308125674411048968) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522847) (lf 1126015363751493652) (lf 3522847) (lf 3522847))) (node (node (lf 12416524455) (lf 1144034163059310682) (lf 12416524455) (lf 12416524455)) (node (lf 179226167279687) (lf 909815644810723340) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810641) (lf 639588120282644492) (lf 1810641) (lf 1810641)) (node (lf 3277139) (lf 6567788572444494970906) (lf 3277139) (lf 3277139)))) (node (node (node (lf 918828891648401540) (lf 774708756306296856) (lf 7748524314949199642662) (lf 918828891648401540)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 16375906433) (lf 7583965201) (lf 7583965201)) (node (lf 16712114393) (lf 6567716508253387145230) (lf 16712114393) (lf 16712114393))) (node (node (lf 963870386419859607) (lf 954870334661230632) (lf 1126034060818202698) (lf 963870386419859607)) (node (lf 33539064487979) (lf 9372026940224896368670) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 16375881838) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 747682203089190932) (lf 3318163) (lf 3318163))) (node (node (lf 122606218076303) (lf 927843788759089210) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 9372081006510169096264) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 945846090828759048) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 891802896239738902) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 5829873768000938803216) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 1157516373229092878) (lf 14564270279) (lf 14564270279)) (node (lf 16644964552) (lf 7305586270103599759372) (lf 16644964552) (lf 16644964552)) (node (lf 3514795) (lf 7748434236359582302234) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9463472261) (lf 3506553) (lf 91270471860262) (lf 9463472261)) (node (lf 61026049810447) (lf 8043591143241168617488) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448781) (lf 10805428244) (lf 5436448781) (lf 5436448781)) (node (lf 131957100478636) (lf 7305658327697637818380) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1187857) (lf 783715955829489692) (lf 909835981346619434) (lf 1187857)) (node (lf 31339772796967) (lf 6862999529118679597084) (lf 31339772796967) (lf 31339772796967)) (node (lf 117661972979906) (lf 141299189956650) (lf 117661972979906) (lf 117661972979906)) (node (lf 9372081034554964132026) (lf 90169483837454) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50031738724379) (lf 1144008874291871788) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 7379508373079091216430) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51133398278171) (lf 5534662808028219293704) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490065) (lf 945847186716147732) (lf 3490065) (lf 3490065))) (node (node (lf 1466531) (lf 981896879892283468) (lf 1466531) (lf 1466531)) (node (lf 1548465) (lf 630578723279699976) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 7453286321284087955464) (lf 8523604047) (lf 8523604047)) (node (lf 3522881) (lf 1125982378402332694) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 909835987386449990) (lf 92919001391241)) (node (lf 7583703087) (lf 9372026932528314974224) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 88521021145114) (lf 61028197556239) (lf 61028197556239)) (node (lf 16174948529) (lf 801717706868277260) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850316) (lf 756694358199435294) (lf 7748524321546269409330) (lf 7674638256168252850316)) (node (lf 12282388631) (lf 9371864809538799108124) (lf 12282388631) (lf 12282388631)) (node (lf 52232641470535) (lf 891810593559330866) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104664395965) (lf 134149948391438) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944730714125) (lf 1144009973803499566) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107741) (lf 7822320306140008218676) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 74769609424904) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 1125997771565187092) (lf 3293467) (lf 3293467))) (node (node (lf 819750800968704162) (lf 1117009266760155220) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 696393) (lf 76974471151628) (lf 696393) (lf 696393)) (node (lf 778321) (lf 9224317867551502254088) (lf 778321) (lf 778321)) (node (lf 3244363) (lf 1125982378402889750) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9887797121270329483268) (lf 918823943845543952) (lf 891803990382428198) (lf 9887797121270329483268)) (node (lf 16174686353) (lf 7379508360984463310872) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378695822) (lf 108862658322502) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 17047683254) (lf 1126034056657453068) (lf 17047683254) (lf 17047683254))) (node (node (lf 47832447000599) (lf 1116982328389730334) (lf 9224281872839343685702) (lf 47832447000599)) (node (lf 8120639513) (lf 8043618172535514284062) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 1126008767151816774) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105599) (lf 1125977980356378638) (lf 2105599) (lf 2105599))) (node (node (lf 52228882915351) (lf 927841589735833654) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 9298086856935755857978) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 738675010411118600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 738675011350642710) (lf 3260711) (lf 3260711))) (node (node (lf 101716168319113) (lf 1144046257687216240) (lf 101716168319113) (lf 101716168319113)) (node (lf 113263121064130) (lf 1157540562351046668) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105561) (lf 90169348882444) (lf 2105561) (lf 2105561)) (node (lf 3359063) (lf 747682207921127450) (lf 3359063) (lf 3359063)))) (node (node (node (lf 25840603766799) (lf 810737553325326360) (lf 7748542329347709157414) (lf 25840603766799)) (node (lf 11363464596172608782356) (lf 7526983236581629083676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027448465) (lf 141298384584742) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979451) (lf 9224047654872394416142) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 31337759285257) (lf 1116985077504344104) (lf 137455329034350) (lf 31337759285257)) (node (lf 67624059232283) (lf 9372026945722454507560) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 137455329353850) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 909811792090447892) (lf 3449251) (lf 3449251))) (node (node (lf 7010483411371519295630) (lf 981891933633462330) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 747672307753074696) (lf 14832853149) (lf 14832853149)) (node (lf 3277107) (lf 134151425671190) (lf 3277107) (lf 3277107))) (node (node (lf 1351112876781576204) (lf 7600761199080276983824) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14564270217) (lf 891801246435426318) (lf 14564270217) (lf 14564270217)) (node (lf 136355549610152) (lf 9224047653772882788364) (lf 136355549610152) (lf 136355549610152)) (node (lf 3285391) (lf 891797395997245466) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1122313) (lf 3244411) (lf 108862657577002) (lf 1122313)) (node (lf 97318524477583) (lf 9297996761853464100880) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 137449758998548) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 1098969577939058700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849072140) (lf 878304192388087836) (lf 1126008766681628714) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 9371765730346996776988) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933397) (lf 111061479538730) (lf 5704933397) (lf 5704933397)) (node (lf 1711438235534573660) (lf 6567788565847425204238) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1270064576834273307) (lf 900815593925050414) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1126003273486450842) (lf 9371846805035894243374) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626341195851) (lf 639585916695986184) (lf 67626341195851) (lf 67626341195851)) (node (lf 3277077) (lf 97859890659348) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 1144026466477916236) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 141296371138568) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 9224173752363426136072) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 7453376400973216923670) (lf 3342661) (lf 3342661)))) (node (node (node (lf 756688309946753156) (lf 3506559) (lf 1126008769500627014) (lf 756688309946753156)) (node (lf 3288670225) (lf 6862891440528599253016) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 909815645750247450) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641074869) (lf 7748524300655548481548) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139004497941) (lf 819744752982736926) (lf 7748542335944778924082) (lf 29139004497941)) (node (lf 12282290327) (lf 9150566931048665137180) (lf 12282290327) (lf 12282290327)) (node (lf 12617969311018801217558) (lf 134152365285426) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 14093889002893577273406) (lf 801718806379905038) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736280084) (lf 918833290969448500) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 9372026952319524274228) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 945830694041583624) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 134153706717204) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 1080981569252753494) (lf 1384489) (lf 1384489)) (node (lf 630789) (lf 725164211797442572) (lf 630789) (lf 630789)) (node (lf 663585) (lf 639588114242846732) (lf 663585) (lf 663585)) (node (lf 3375437) (lf 801730903960600602) (lf 3375437) (lf 3375437)))) (node (node (node (lf 95118293082253) (lf 981874338628845584) (lf 134151559004198) (lf 95118293082253)) (node (lf 1378133375436881971) (lf 7379535382582227583000) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 111061681315914) (lf 5436465225) (lf 5436465225)) (node (lf 206716776947768) (lf 801718802353127438) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 1252047979033116695) (lf 783718705078321192) (lf 134153707044934) (lf 1252047979033116695)) (node (lf 16711622839) (lf 9371783745845017919518) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 141300801060938) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 82466190835732) (lf 3162371) (lf 3162371))) (node (node (lf 86441664234464075638292494) (lf 981884785264377910) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 9150566947541339553850) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 7453178234893030866952) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 7305604289999667413014) (lf 3522857) (lf 3522857))) (node (node (lf 12416524425) (lf 1144052856904466556) (lf 12416524425) (lf 12416524425)) (node (lf 5973286983) (lf 1125988426924900364) (lf 5973286983) (lf 5973286983)) (node (lf 9445732885817342951584) (lf 891789696731086860) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391835) (lf 891797393312661530) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1216014782356914191) (lf 900809545872900120) (lf 945847188595556390) (lf 1216014782356914191)) (node (lf 103915996995749) (lf 9150296715071022415900) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948553) (lf 909818389160312865) (lf 16174948553) (lf 16174948553)) (node (lf 1702429936701104186) (lf 6567734522651896659982) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 84628054252200188107210760) (lf 810742501865848876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 6862999537914772619308) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885015) (lf 630578715964833800) (lf 16711885015) (lf 16711885015)) (node (lf 3383707) (lf 11006197780) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843072142) (lf 1144016570873266234) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516129) (lf 9371927887421373104206) (lf 516129) (lf 516129)) (node (lf 16980353229) (lf 7748380183268449107976) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))) (node (node (lf 103915460010125) (lf 6862900443329807499280) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486237360290627659) (lf 78072707817486) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16980517099) (lf 1098962980869193740) (lf 16980517099) (lf 16980517099)) (node (lf 3408241) (lf 909811794506760218) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p36371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6436e861b00921b5c5bb86cd0bb617241d283930c2617e42fd8b53156e017c5158189048611bc31888070df61c5c04f807504521154590807b16e12d4e36b86d916f61b342e885c907360e4c0c2856f066e1a9c41886fb0e860504088831d0aaa2d4c08b8b7496731be44014a698db21b7430d86db0dae2de45bd86cd0bae0e9c1d08b3900ca2adc00b810f14d2479627c82d715e52ce636d86d716f21b645bd86cd0bae17441d383a1073644ec00c819f1672043c0a882d114d22adc27c8af2a2770e941cd8206981b1b7436d85f1007a17ba5a7c6db0dae195a3d7c815100a1eba5a6c01b000d2d2e3d6881310011d7e37e875e9693135c0764b47848611bc0514b43848611bc3184b0586621a9a579c3370ade19943538a9f901e25a641588288f3b1f8c3ce4035806a1b5c4b389690bc9297637e8730806b2c141cd8af307421b6c36c85f918e2191414486430dba175c2e885f10bde12a402486d712ce25a41cd839304da0c7452e8035000d297608886d70db62d3436c8b4f0d9a176c2eb83a70742043c1fc8a5d030e0b5c27c8665101e204437a86f70e7a20a44008b43024e2a7c5a2c56f066e05025a1c6d70dba2d2c36c8b4f12d21b345a4849b0ac20f4c3538b45070211843184b05a3ca2bce57986d70dba2d2c36c8b4f0d9a01241018b05047a0cd40fb876b0eda1bd437c87ff105e1a9c2dd863095e72d1c2fd86d70db61b745a586d9169e1b342ed85d1074e0e6c0a88a9f0ade0cdc35388290dea1ffc89d8643181a186c5a1819908ce2bcc8f4c2410c612d1e36d86d90c8a2d1c89d4cc199f632cc17f8cc0968f012436b86dd16961b645a786cd0bae17446388203160a08f419a81f70eda12c437c8b47105e479e2b386a6a3cb1b6436e85db0ba20e941cd82070c2a186c2fd842aa2771b5c4b389690ba20e9c1cd8c1b02a22a7c0038c710dae175c1d383a1227600645a3810f018229728f1c197062a09b28f0c2ff2289477e24887cf80021f3c3fb86eaa3bb0c5409551d982ce04b28adc001005e1c0436f481b805a1d463a8870190361c02892c6d90dae1a4c2a591248eb71d6c8ad83ce8ec70a7c3a946e98dba1b64657861b03de07a43b186e90eea47628edc523091d476636e86d90c2617e46798cf118d21b6c36c864504de44a465e91d785fe098a8eac6d70b56177a8e1d1c12385474e126819903c12a2e8e9832b064e2a2a8e9ca87066a2aaa1edc3ab07b547461a1814d831a05328e6c5c1239a1afa8e7c5c10d86473641a87e48cc70e243318790a397063419e83650751472624b8550a1f70e741c690fa948f01ec03c8a46a38f1e8c1e74c0d8af210aa605cc0d18160ea2526ca4d00ee29528e2c78f07111da63b4915b0799470e0de81e0a36746cc1c451c1832606540f0426b832e09aa8dfc2ff04c946f637e87f0a37706d41604af98d9e1b4c57c46638cc646e637b8810a333170439e882b0fcd04f68cc813ca35720ac3b5477da3561df23f6c6fb0fda17028dbc5c508a146d61c486c323671e3441ac837106946c620385508e47207439151afa09a149482351ad90561df28d5c6f52353203c33051a7824246963e6873390161cca8d1c5f90c3146862fc861697872f0c5e083a8a33f09341a08199040d1dfe409877ea33b0d041454177831605da8cdc5f90bc946663a183890df61e5264bcc9719260ea28cbcc7518ee0ea28cac365062d464e3fb8764a3231044201518f88221002891c401224607aa086c18f0a1604328c6c18f0219462e20191898f6e1f328c3c0830eaa4616405870e8dcb0f343d186e50f6a10023c1c8370f05460e38786e90eaa06ba1eac3ab07a91b0e36786c2a30320ac39e517f8daa45f6317917b8712200c4028792a2f320ac3ff51778f9a207e405881e8faf20dc3eb51758ffa1f1641b87c4a2e7065c1365171a246100a8b7c3890f1e1bd43b581f68eaf1d5c392c7f70e492fce10a821b17e545b68ab83cc8f531f8c3d4516b842607b28b4c01122cf45340009165a25e1cca8b1c15302411bce37987688ddf1d9c376c0010dde1bb28b0c405224607b28afc6f30eb545763ad83d122b71bcc3d5470d903a1c323a9c7530365456636e86db0bde17c41ee81bf079a06bc8abc7a90fc61d628aac7b50809454e1e8849122a31e8c40e87ca8f6f202c3db51258db21b5c2fc86930ba217248928551075a17e436c86d707360e4c34a85e5032e0c5a8a7c2070c291c6e40d871aa29b04dc08f514b84c6450c24747d18fc61f428a4c7f70f9d451e10a81e8a28b124413291438fa21f8c3bc5141843606ca89fc1370022033a892c5f90db21b5c89286948ea71d4c372877304c944f60618c1aa277175c2e884b0a27309843b986e50ea606c289bc26f04c51c1e40d8706a26b1fdc3bb5133880644c600087b7225f202c373512d814a0242895c1ef0c2944a636d86d905061912893c7bb080944961cd8393062e065c1d785e4a2471d9c3ddc7e30f7544862198405223f0f4488ed10d0f69446e40d879aa2331b6c36b84d50ca9445e17e8264a22b07bc0f451138dba1b6c2f751118dba1b5c5938b2b0c3a1012887c76703d9443640e87a2a217202c3b15109842a43fc883c1b3220b1d84881c81d0ea5440621983d0a1ff08540f650fd842a06ca644cce9042a322287dc195044543e623582410c5d) (ReplayFast.packedGroup 6 0x175c1d283a1007602e451d8065021e29bc2dd8665145608aa2ddcbb9173e02645f140658db21b5c0328ac70bb60e941d3803b017216ec51d46f78f321ec22ddc6d70db20e9c1d085d7021e29bc40085db0ba20fe42588b6f170a008c0608b9e80cb1b6436b89dd13be001c03380650b762c52332c8010db21b5c1d385d107420e6c0a88293158e02fc5a0403b8db21b5c36d8b91222620a48898a8300761b5c36c8a8d1006201440a86db17221b3437b8afb007a29bc27c8664951b00d436686308def06fc90045bb8db21b740f7861a85ab03042b486f68077007c40086d90dae1b6c5c88035074e176c2eb85d1074a16f42dd846f08ce28ec5bd80b7007600e4031806100922bec5378b15158e0b5419986f714db03045364a83806a1b6436b824104862bec01d8a3a8457176c2e483a5072608aa536c4b1170908ae22b822b0db21b5c5c080351662188436c86d717022cc403d8c0294d3201c505c7ef0e2d2046121846f013d200636c86d70db62e4436e86cd222629b45058a6f05ae13e43328811102620045418a690be12a0e01a86d90dae1b345a18a3a941730345054a6d94161b6436b8a6d181a29ba536c0491416007c36c86d70db62e4401a86cd030e0b5c27c86651022204c3898a6d168e28ea536c6db1416444c36e803b0be1282e88985db0bae0fe44ec83a1074a0e6c04d920100362d4c14486ff03c1276636c86d713ba277c003482985aa0b5c57d803d14dd1e6e0f092008e9f15bc8f687810d4d026e3a7809b0bb6174421585fb23d51d3e1cd83a5040e0eac0c9874f000d1bee0c382d709f21bec07e478f8ade0cdc353813f0f0320c43a1c7ef0e851d3e0cf8b528deb1bd45618aad02322a0a37ac6f515be04545b1473d8756179237ec6fd0e9d1cbe215861a8e5b45ec31846f5822e044c57646e1860607aa136c26d13f60144505426d809a013c54640358dba1b5c2e883a7073609b401a815115891a5e2fc8696806b1b6436b86dd171e1b6c5c686cd006a479453646a3830a040455b813e8bef17ec2f245b5891e1f24370879b078500d601a80d123ed0df619b856f0d462a7c330409d892612a204dc6dd0db2186a01ac6dd0dae00d437a88290db22e3c19b856f0d9a1a9a01ac6d70dba1b6c5c686cd101e00d453684f905ae199201ac5d7074e0e8408586d70db61b745c6803505aa026c57b40358dae1b7401a8b87101e1b5c36d86dd171a13ac397409b874e0e842eb810f0dae1b744eb89d90066001a01ac6d70dba1e3c36c8b8f066e061436d8b8d0d9a038c0728aef006a0b2c1ad83890dae1b7404d8b3f0db6175c1d383a1021e02741be8a37006e17da1bec26d0dba1b5c11f823b15ee467c589409d8dba1b5c01c803d146e08fc57b409b8f1e1d1c39586d90dae1b745c78337030a09b436d8b8d0d9a176c1d383a505a21cb4536873d0b6a13ac27a8b8716da47dc07180e515de00d41ad838902ca01d405b8a37013a1b7436b85d707420df411f809b15ee059401e8aef01c6463204ec6d70dba1b6c5c6873d09ea2db42758b870b6a1cac3968a6d05a21e3c3a386d9171e0cdc0c2826d0d9a2ef407180e515de00d41ad838902ca08fc04e8af7007a2e6239ec6d70dba1b6c5c682d116411cb6168818509f202fc07e46ff8db61b5c15a865684db09b48fe46f7830e33c2151c8130e5909b636b86dd23f229b41d0839b00361cf45a982890dae1b6c36e8b8d23f229b400d873d05ae13e436692010cca204437b8791101a1bfc3c08b5304da2bbc90481a904b62d9401a80d306b60a8a39ec6d70dba175c2e883a1073644f2136c6d70dba27644eb8007003647e453685d70ba20e841cd913d16a62e0c36b86db0dba2e348fc8a6d05ae13e44eb86d90d9a175c2e885c9074e0e4c00b92010cca190c3be880f102212a437a86f70e7a1e445b2826d168a2d240bd4b458dae1b748fc8a6d030e012436c8b8f0222048c5a28ac496cb482436b86db0dba2e348fc8a6d05ae061c36c8b8f0d9a099c0da8b65165e0cac1a98389046a08c451b805b16252e0e36b86dd23f229b44eb89d907420e6c003801b002e0a245c191190ef92e0e36d86d90bae17445c184a90c952e0e36b86dd0bae17441d0839b051a12ac5c1520b8f220e22904c6dd0dae275c4ec9207800e1b7436d83a50742006c00b81e10be144f6258829317072e0c89e8b3ea40b0fcc2f7472f8d9a199237dc72f0df6205c33252038bae176c1fc52018dba1b6c2f851ff830e0404051872d10261c4a8fcd1f923fb1b7436b89d713b2001a8fdc217191d47e62eb83a70742005c08751f7874e0e842eb810aa3eb205c8f9c7ef0e5d47c611b8630a3df03948c651ed866e050a8f5c6dd0db218528d4c5c1013e1be43f55179a2761f9238ac72d10261fa237cc6f90e29450e3fe913b906e1d12678c101156e050a648c48d228609825bcc6db0dae138432a41a5832606925bbc5c10cca46e43f4477d8dba1b6c2ed85d707f217ba13bc3310efa09da5b8c6dd0db607442f847198dfa1c623b5d1790ed52c8636691a894d3176c1d383a5007602ea515c6dd0db6072c2f8419994d228ac36c86dd0c361b6c5b881990be129a65158a690dae267c5a98b71034a072c6788cb30dae0e941c98225192208545904b718db21b7489d861a96a71b6c36c8644956f1cf4415872a9457)) (q (ReplayFast.packedGroup 6 0x441c0f451c78f8e1f9a8dec2ed052a45ca8ddc0110dd9467e10981e8a32706fc0d1518b837e06ea88fc435223e10028bdc3cf22f34544246517181ea00348b6c0dd0e4a1baa8b2c6ed0ef2098289ec6f122631ef4200512f801a1bc2185c30b04d533c61868cf0a2270984061848ca1f311f405c4cf186260ea2663c58318ef0d2c0a84c71901e30364b486a497f700343764be3893a09bc3234bbd852a06f25dcc405173f12cc5ccc42d07b52e4629283d707b210b42598405231220125c7c525231620125a6c525100a0bf43e6914522160a540f6820903792c6e3558698960b0bf4579c26303d62b1613781ef034d1d6e1af875a949b0a0c41b4a47875627660c98b4c906f0c54135482b96361b8a40ec1930bc9204e1d580069017149417e840504ca1dec3de48058a4a12421c0c185070104f60c2813c8fef11b4562437d8da20df23a7c1850e9d09de36882768fe31b4457942d589e60b523c7c1850f1d1fbe5238a4c8df71b4c37d47eb832e001a3f4c6d113b11f8e3698b048f331b548f8478b85b646ea32fc6d30cbd1976369865c828306140a0413f830a04fa0a1c18502851afe36786be8d831b3c36046bd8d9e1af2330c6d30cc11a8636886a081470624051409f8312027a316c6d50c5918c636a86308203061c08040fb830e03ea07ec18701f903fe0c380fe8d4f1b44353469f8da21a7a352c6d10d491e263cc87888e9b1fbc3a646f18f161bc23bdc78b0ef51ce63c587388e4f1e2c393470b8f161c2a39bc7e30e6d1c863f187208e0b1f8c38247c7900a1f1a3e1c8050f851dbe402876e8edb20143b647d990261f623eac8130fa91eb640987ac8fbf20ac3ef47c190561f023c2c82b0f091f7641b87dc8e6b1fdc39a471f8fee1c7a384c80b0e111c0e40e87028b831fc42e047e78fd617023f2c7e90b811e563f385c08f271f942e043898f2a0e2236fc7930711000636f80008de31bc400046e38dc600020afc18302bd05860c1816082c7060c0b1415d83060572050c189014105960c18164953f11ac54f4a378b5228da4efc6d913bd2a360c88a8c94270644509422b831e08aa366c3310d9920460c4881096871b545a14b8d85c2474a05dc191017502d60c880b48173064405c40b7832202da0a5c18d0295053e0c6814e88170eb4205417f831605fa0bdc18b02f5125e1d78496892b0ebc24a48018daa43e21ecc3ab07b10f5e1d583d689330ebc24c449b875e126a207c3ad081d043e0c7810e8213063c084410b831e042a0dcc195037110261d68408881b0eb420641bb832a06ea0dec195037906de0ca81b68347064c0d141a1832606820d3c193034d09a60cb826882f3062c0bc417d831605f2365c6d70d951ae636c86b88e8b06443a24791831e20023aec3890f22204c3ae4b8784ca1ddc0f54797871217048de8796970b051c098478d8f1a0e225c1c3890f321e5a5c0c26503da1dde8c9877696ff059c0474b7d814a01ba5bdc40508b3462424844538436085c82b422d88b2171c2294227844e0e3c116480388de17043f5880510062d0a5b8c6dd0db6176c2eb85ef16e20fe25b7cb5508662fea375c6eb00012c3e004800695f70bb48a24af795ee2c3c36c86d715f52da604c808096cf005c0034b658a4e123a5abc52709211b9e37380008fb71f1c40287da90431fdc4104b5596ae2d546674b5996b2084c10d8cae96b347ec63b4b57886e10e46634b55886a337a5a9d16d03651fd640587f4969344c42024b4783662d163768758968300040f6910b0dcd2cfe25c8b209663059c0784b2f82ce04ca590c3d10f4700043d1881d0dc52c6e40e91c69633059c04a47f3903a1fca58ad15d03652c4e25983d0961f19ec33c803a95f72bdc5bf867716f92bde36c86d716aa2d6433a8b5695df1b5c01d8b2b0cf22c62576c29503652b7e5838677161d2b468b881ea9453188c3108034941b2834514807d140528465688a0500fa2842568c07900f62b42563cb1b16d2187c5b3473182aa1c3e0418001225e1c3a37bc6f70e612b16011823b009647fa54fc6d523d12a3612780b69507189c20087bb0ff129be88281e68e8b120c12b80b88703058c3a288370e221cec04f8381028129b623c85730bbd18be36a862e946f063c071817e9427120405b49df8c8215ec35c4151831a05424ecc3370d4920a689d87289003039416e822a8f6313f42d284730bbd1df62f385e900851d6e0c1845d00fa1cbe2e0917902c91c5e38b8a13046e28da38bc243046a2cba38ac1850666012c0a146cd8da2479a332c00122ca046a1d3c5c10e2a03f2115c501021500ee01d89d9002e006c115403b900200ec4ec801918e100ee36b86d90cca2dec2ed83a5074e02ec51d8189007601d401a86dd0d9a0e6c1c9861b1686081c3098807145617ec3f782250e2e2cc440884151946321410a8cde8ccb176c1d283a7017600ec36c86dd0ba20e6c1c9842b0bf61df42248091044a28ac8a745bb8eb606c2032c2070e5d00ee032803b22260fcc115c8010db21b5c1d385d70ba20e841cd8293021e12c45a08a6f1836030c5c2406580761b6436b86db0dba0e9c2ed83a500ca28ec90280b880cb00ec03283f300ca006404b81db00850196032801b13b1019636b86d9074e0e842eb810f14de20042e8839b02a216ec5368ac680771b6436b83a70bb6) (q (ReplayFast.packedGroup 6 0x1bfe24985508dd301e403b805a8dbb178434981290d291b6e05280408db3050440886d78df21d02325c2091701176e18181ec8baf0f741e645d196c2044c56045c985fe2e022dec2b301d1116600b8b7c874b074411243a18a4a123a1cdc4350dc9066e00c819a872705840cfc6fd0b81066e0e481a2806b2fec8874031806a1b6c36e85f1006206d45a74065837e493a02dd1f7080100d601883a507260892018c0310bf62d541d586dd0db217943098425229d00c61d283a100b6066c3cd86d70db200c42fc86950d2617442e4819f0aa204a402d8065033600d45aa83ab0dba176c00b80070c261854031808d08aa2fbc4918277926e1874498419f806217e4892419b806217e45aa8199875601760ca85e4806300c4639805b80622d541d581930bca17e436d86d90bae174467d8643223212a201ac03116aa0eac67985f9103a31a2018c03518d200c45238b548077064c003403196aa176c018842d006a32bc66f83ab0dba1b642e88bdb0856019420a861b032607bc89182ed05fe32f402d8006806319cc01a8cdf16aa00c42e885c900ba32bc37f8c1a806319cc5aa85d10b92017401a803b16b2300c66f8199032e00c20cccc1b195d00ee01a803b16a9026e3dd84028077337c36d86d72232195467484b30a46116420886e8806b0e6c01d80350dfe2fba01acb55006a172433986dd0db2174404d861d165a19d402e8b2681372d542ed85c9007611541cd819707564a4c0cd8b4f056a2bda02ed1190a9d016e0cf826a80770e6c0cb8b5507561b6c36b80070076024462586548077176c1d2803b00ca006405d403b8dba1b64577403596aa44643398a2907362d3c13385d10b92153c01d8035032e096c5aa83ab0dba1b6c36c86d70bae026c03a800703360124254864b00b601740338717033218c45a185bd1462286451c89fb018e0b4413b4199900e1ffc5058969102228c43668a1880b7012401a86dd0db21b5c30d819900b6119c38b8631100e282c4088bf31461066e36e86d90bb6174421580650336186a018cb550756001c2ed83a507ae024457b80310175026e0cb8b550dae176c2e885c908aa0ad45f78af716562c94215809b03320ff46724b6b92d21e5257bc3ab240d28a636d86d71452195a577c05b00ba186a515cb4314d22042514ca2b073619cc5aa86db0dae17442e491190caa0ad42a784b315de28a410a8c8915ee321429183d308b20ecc5b54a2b873632cc8948c5087370e4c1cd83a1074a28ac64b8ca30ce62d5436d86d90dae44645a7865519560a542598523228a12443e9877b04c209bc62c4b79a24e1d9a515cc6116aa0e841c98b4f16f228ac1604c618ce62d542e885c92232153c60d8c6098b319146604c1b96aa2d3c36b86db0caa12cc14a91190dba1b6460d8ce919760bfc5c08b8704ca28a40f787790c361eec8c74c1b8a46478465e84910f9a1edc2028a2922212fce676849f18352fbe1d283a107360e4c5f98bef232d066e0cd920098971b7436d83d30bdd2d569468b5518952dc6291845896df2d140d84b5596de4a346678b71191e2d5460186db0dba17bc2ed85c9089e44b49014b5596aa316294cc4330dc92dbe9468b6f1895456600586f098b32d648ac4bef842e08545f74c4b8db61b742f885ef0bb6175c1fc81db00c92dbe36d86dd0be217bc94685db0b92113c90181db225a312c5f98b6f18b1312e36e86db0bde17c45b8920303b6312a5b7c6db0dba17c41d283a1035245640f0912d16dd4a5e00586eca52b2ce441e514f8dba1b641d2839b032617848a752939246001a948c5f91039019636e86d90bb617441d2839b00c94a3e2fd842508154a362fd86dd0db61b642ed85d7074a0e6c2f786150c2617c41fc842503b6081a945c5fb08154a262e685c50a0e14048e452878ae21552942c4ff0bdd4a0e1b9817ca50300f4173810ea4ff152c24c47a38f460f3293ec3dd0be549ee12480baa4f32fec3b35277812e015a93ac209177949ce2198400a4e3068c0d281ef04de488a937c5ab089d1c2e38587bca4db03c4935c0e90a02043a934c9692389485614a9214a4cf0bb4932c6ef03d5498e1b48316a4c3127424b525f896649762a5849aa32707bc8c9525b86720c5a92cc3af000d495e3758735023949562a5869a98870d0412283a897af2f5c5e983a89883310c62083a8a4a710fc8ba862ea4a31bbc0f4430b84fe0c2a927c26f034949368dc8660a49706fc14a81b0a493054c06f524783de068a922c47507ad490e0e581b8a48346cc360523f893a123a91ec28304d148ee0ec9239850a069291bc7670ef22c1291ac1db07e617ca8fbd1f70f7948ce17e8b80a463003c6b2522f801e1b9a916d1350dd548ae00780151a6548a624c8497098614f2913c017008948961f583d6a44707ac3bbc77704c5488600a8f00a32314448c8521f8a2212cc24d453d8a6214f42ef521d814e01aa90dc6e30e0600aa90cc1cf055206ea90bc00d0dd548561378260a42710cc20087b524234434880520f880a48368c4848ea41344d413251eda3da10020e6c1cd03714816096818d028e177a8fed189080947ee3e7848ca3f3092411251f78de607a28f6d1ed0f7147c610b81e8a3db452424643c988660f2222cc459080547ae2888404a3d3144459751e7a37220ea8f2c74d0f0d474e10981b2a20f) (ReplayFast.packedGroup 6 0x141c0875227842e189a63bc57b18ed482607385a902f5479605b9227017101a60349128a34f093c05d518b87b211cc1ed517786820a228b6c349048a081a655c5f90d352d5e5ab8527234d32262068471081d31862fc86a90d31302e35c833f04fe09aa5cac3af10392cde21b8b48962f0a0c3244af58a92126a578c365034e32ac0d24ad388e22bdc24d8c6109312b2624f848e955f0c4415891729533148c547c48f22ee1a02542c59f081929d61aa830723ca058a52fc2250119295e0c5818f09c203aa528c4b301d5292e0c5818f057e03a2520c4b9053e4512513c1bf0be928960c8818b011d288e0c8818b0892023a500c3dd008127d661d83e1174107260c881c9189d279e1f0809c8ea3199c322426799360f845d3425f827e058489d873a835b0e7c1cc83a30722127c5eb409d8322062c0c6818f035a006c12f89f513ce280413380c114461d4404e812d144e045461847518322062c500818f13ce03ac51280d518451a36151920a89af166c1b1816284cf06b400d8399073e0e8c1c88c0a84bf06b400d839f07320e8c1c88c0b035a135c0c7818b14960634520801b04ce04ac12f8a5e84cf002400d801705da063c0c68a410322099c06380010dce446c88583c3082201c40f781eb189d099e1cf8399031e295c1448267031e0e7c1cc8a57051200043808751037e1a323a8c02f1745135e0d680170036135a346c39f073209a414985bd8cce17d226bc39f0322062c0c683a3031e2e8c07a8021184603a426b8a75150a07840da808d0b7a2a3a26bc18f03162e8c07a8c2301d200841cf8191074602fc26b8af115a607840da808d162e16f603b8be889af063c0c580e9073e06341cc83a3051216f413381e102562bd4564825f822630c20d6c39f0322062c0c6839907460e4434681ad140229d452c8ac9176a02fc569819d178506b61cf839907460e440d68a5109ad06b61cf839907460e4412f81ad09af2a643a8425f873e0e641d1839104be2e546428bc284bf06a45da868d00122a6426b922d01ea097c6448bca84bf02fc12f4a598322063c0df8021008e2e52346c191031606340c789e71482292c34681ad09ae2f2c52c8a51057e2eec59b84b307b22f3455783cd0322062c2168079011e2eca59bc00922d92abe90487a694a3062c0c682ed022604ac5df468d835a135c0c782b514b1135e0d682952316063c0c5829501d22eec26b81ad03960e7c1cc83a307222f0a26bc18b031e2b240698a50835b06b42fa866717b902762ec85d3013906b65e280050006172c1cf818b07320e440c78bb5035a0a540748bbb053e2f2c1349173033a0a4c2f286670cae1a3436541ad837e06440c5818f09ae279c52581ad041201dc54ec08d176506b6004839f07320e8c1c881ad0ea32e5400c8bc2835b00bc3a881ac89af06fc2ec839f03160e642e983a30722063c06080bf178600640ce8b95166e03d42548bbb01d612cc26b85bb17992a6600f85d9073e06440c5818d0ba60e8c0c789f51482008454292ab04122a7414a81b503c22f140ce81ad176a2a643ac80f501861ea45dd8aaf01d612a425984d7079e2f3254ec18f031a29040c58a7501d22a740698bbaa55706340c58a75032227d40468a8f00ee2eca954c7030dc54a9e1338288a54b0b740dd52a385c20b640dd52a18036080c0d346ff8ae2167437f529f82ce2cbc94ec12b253715dc0a8529587e60f5a949c03f008a1204546528d886a2c82927c2d9034948a6022803f09fa1204190520f848611bc317520787560eb423a844ea40b001414386450692069a901c4690aca1f92466c5af02fd229e46689a7022a229a900c50309f60f620ffc20103f60c7a0fcc1f903fe0c7a8fbc44908154736380802ca39712e4246518f890217ca0e4c01b084a080c037419b8392006492181a5033600c60dd836d05b200c275ecebd231e10dc21c90b4a31f430421a90b8a29f0ddc2d7817c9d7b3afc75d84331d7932ce2ce8cb2a25b148c90751298b020542892c57d02a144660d382e10345444600c81d703491ce639c87bca21f068c1a081a499f713840764cf3839606ea678c523092133b6238845499d316ac3654ce585ce03a266fc0f5005d333e2918b7a9983167c2d2849a997b151c24d4cbb83a206e2659c4fd0f6132be21b840499570b6c64b4ca386de039c2d4817e84eb46b413a4c97849a0cec18f4c8f839617d2642c191031e3212644cbc50b7a2eea642c019190916f60c5818f0b7932160e4803e98e70c640954c698b5205e2393c7270f55318627d8c598b4a0c82628c68f22e5312e2a3840c98870a7c5b74c1b868e0532601c4d9092d2fce05f84ed01f92fbe1a882c523892f6e2b7805116fb05043c086a496b30b443304b558a1a0ba40874b4f84ae02ea596c4fd0a1603b2595c50d02152c9e08584ad096213642b8849a964b13841ed4af78ae615e424c41cf839e0aac0dd40318062310a577c03124092bae01892288a7b00c429e4a6d806233c23d8c03114d9177e01887b0875300c48e543218062177a18fc03107510a4618f838b06410a3e1488395051d2b3e00b81050db528e60cb85e494631f4424745d18ba22baa514c1151555079e8c981e6943348b413249fba52a18ba403c59b06c6473206dd2170e4a036a3ffc8350d811e6e2a5812c8e2f29c456781171595)))) (q (q (ReplayFast.packedGroup 6 0x29ec27c82d707021bd42cd82f7064e0cac1928a8915822a6c308864115662ae4926920285ef0bdc0c5818d0a3a29ec097860118c20e0437a859b154a0d544bb88a7031e291416b84f9032227e43698181102a08ec12188031512269c2e8860f0d422acc4b484690ad61e5240ac6d30302198a17bc18b031a04bc3008c610a3a0e0437a8aa514f60d544bb88a7031e291416b84f90da6060417b92b30cc6200e0c6819113f22a94097823b04862a2430689a68a3b1804630812f0b96062c0c683910a3a200c33d8814900704bc28e81170316063c0c68119147a25dc53f82d709f21b4c0c889ef0c0231842e581810722200c53b84690abe198440b87ed0b1a205636586f49007062c0c7818d147a29fc16b84f90cc206340c8818b13de203c40a896916721a7c540860b168629f228ec977025e06440c68a49155213e416b880313e614744f68aa10cc2203c40a896916722d0c553860b14521a7e2b0869e93db062c0c68a730b1e06444f98a4905ae13e4369818108d2157c5bb451d831606344018a730b1e06444f9812f149225dc55482d709f21b4c0c0851d13da2a842348b7693db04bc28e818b031a200c539858f032227cc5248977155213e4369818113da203c40b89690fda11bc553860b0c1e28a454586a693db04bc52489771552279616b84f90cc1200e0978a4912ee2aa416b84f90da606440c58181022a158c4ff89e5145227b42948521142a2b54305880315b12856234804d0f2a1f0420d49ed831606444ff860118c204bc0c68661102a2ce45a18ad90c1618340388ad50e2e013c5ef49e5825e29244bb8aa905ae13e43f849a78316063455e811315cd25de3338600914f04bc4d38b5e8ba304bc0c5818d0ba118064538cf70732174c35c812f0b9606440c5818d072225dc2fd8ce119621b2c29483030dea2a9450e8b61066e15bc353882f16722d0c5ae86030c022b7c038804b17b925de4538cf7025e279465f83010732174c35c85cb031606341c886cb0dea2b744bb89750bc9279667b83990ba61ae409785cb031606341c881970d961bd49598add12ee17924efc52523bd274689f89c98e3600024d3c18b031a2afa453cc6d195604bc0c5818d0bba064c677919b075a0eac9378ce119a210cc453492f8316063c0754159875a466a097c18b031a04bc0ac8c61188d1e263c4883282b3062c0c6812f02b230da44fc19103162b945168077164518163a6883f0d8517fe26a849a82b305641c0c5cb07221b2a0acc159031606340978c4684db090c317415b8f0205020acc38102b2062c0c6812f02b625d44bb889f0bca180430189df160d056e1c08159031606340978c4905ea062c0c6812f05fe30e41368677032e0e8c1c88c4502b6199c32b82b51866089410a892f165217fc2f2426d832e062c0c6812f17260e641d1818f14d6274456185e504da2e2c2b7878f0d4e02fc4188b3d0e860a0c0a080490096081c588426d8316063409781910c0a181c5ba807104da2efa0adc18b031a04bc622889f05fe30e40cb85cb0bba19dc0ad85e5075a0eac4e4844f0c3a269a0adc18b031a04bc622815b13ca078c30f8b0d0c0e2e220adc18b031a04bc2fd8c3f0322100c20284110c3a2e2455e8607009a056a4f2c3a307221ef437981e913ca4ac411249e583de062c0c6812f03222ca454a86050096056a44fc18b031a04bc4ba8b6316ba25dc2f285fb187e311430f861d22c10e060c5818d025e0e0461c826b050630c21c0c18b031a04bc624815905fe227c1c081eb2216302400886e687030bfc0c5818d025e2efc1c0820318611ba62fd842508190e065df8191031606345848a87159601c42cd83630ac610442128c3f22461ba42318380913f062c0c6812f18920bfc0ac81ef0476277c44f8bbf084a30fc28c89e5066605043a0876d03ed27960c5818d025e3124556867515562884618489f8316063409789df00962274556889f0cea2aac30285e493bf07bc0c8818d00e22efc027804b154105660c5818d025e31244ef815904d630e20acc19103160634097818f05fe27944f981591429277e1cc818b031a04bc624819113da287c0c789df145e30e417f89e513e62ba450d4a2f8732062c0c6812f189206444f68a1f073e0e8c1c88197258631042918c3f142f0eb42fb49ed831606340978c4903220e640c789f913da287451a86771466285c4ef8ae9145d285e0c7819113da06344fc818b025e056450b52c384d6277c24c4a3b875a2072510c399031606340978c49073e06441d1839100e24a8421289df187e148c24c8c40943f287c33c86751441287e50f867b14751b5e36b80a293eb17642ee89f525830fe404e52bf83b6068a95ec6670bdd45e633385f085ab0b3c16a43d1a2f20f4295dc437042e016a95cc2d709f2198a574c0c11811056e0388bbe82b302fc604415793f61b0209dcc710cc104e60ab846f04861e5c1c481390276282c8f9881102aa03f20abc24302b605640ab8389141647cc57452b78fca2b6e3ec84bc9553062c0c68adb022a2aa2514c18b031a28a2524c18b031a063c51f811514912ba6408813701f92afe55f811315d1293e0c5818d031e293c0898a44a56b1be436f52b38316063433d86770ba12b760c5818d0cea28a65148adca5630ad48b952af893e3c2a956c57718350c26184826aa557) (ReplayFast.packedGroup 6 0x44d49685341842e07b299fc441088e0c84210853708194cf62918bb98de22ee299dc1d10c952ee68ef87bd17714ce614f9330a66f12cc8ef533585fe2862999c6230d054cc617f92c4a65f148c996c2ff22c14cae3eb84c0a653127c524532784061162992c52516914b9e17f92e6a64715f425453218a464c7e3e78ac8a63b0854527c2ff16810c6e1c885d307320c6c527531b8a4a41f298cc50509514c5e2d386caa62b199c98486450af612a2967c155259e1baa961d2c30ca94c4e00986eca623085c2ed530fa21607bc5f7530d842e2d02985c6c302ca210637e8840a60b085437687590ece4c12984c6670c8d2c163e68b050fa54c1e10a930583d2464c0d753038cce1952980c52908054bfe32386450d5612a297ec2ff1fb54bee22492948063490c0e581a50062068a95cc6590caa4ae41ed52eb850e069a20fc5fd083d4b8e971880325d62c942d69282960b442c3bd8b04a5eb1a7497a52f985fa0c0481452f78bfa179297ac26f0c914bce885922ea2130bf414f9108a5e30a7c5a352ef886e1cc2976c6ef21fd4bae59292e30116200a974c37519d12d3617e8525169a12cc1ed842d101649d48b052e78dde45aa971c2bf09c24b8c25752e585da0992971c1bb13da03ba970c29f22c94b7e0098e0a8f5f19843d783e89653109c5944731842e1cc296ec4d507b51136226844506414b6e26d844d07b54b662a686e8900b14943e987bd1772201296bc135019d312e2a6840c96231bb46254535814a01b220fcb110a8214d420f52d5842e4942969c6cb0cad4b4609080d904c94b3e39a8120a59b0bf487f4b11881e2c4420652cb86da088a522ca2314894b2614f9140a58f0c0484f52c5842a1d4a961c65925730dc467451f787de13241ec4a45a3ee11241eb8a4507b54ace2a8869aa56310d45a452a785fe07b2940c185030e0322927c9e523eb47d407f47d581b20482250c7d509411d7e3af85c0a4131ef49394e0980263822903c013240d2c4e2168b12987f30fc32d5207802a375a8cfd19f0d49472e59e915123951dc638d877098b31bb417e8c58a407004c70151e3802600546f44a5d893e3ca2404ca5d1065070e0e1875f1011467e41387dd0a5901fe386807ea1f3140c28386da9d03005477e4e6f802a3c2a677c54d081d339616c828898b31d9c0f54c4b8ece467a61fc6bb0c512fce052806a97df0bf40f5464b837606e414a864a97b70a545c9c51122892e2e07980cc971306fc01f4b7787c20f325bac77b10492d8e25c882a96c3149451749a7934e010a5afc5c30b9e113a5aec249063d2d6e10a925096a30ad40de4b4f86e605ea5a1c6f10fa6122a59ec4b9079d2cce27d84a89657170c2e684e2965310a41904b278b3e4a1a20fc41f064211042054b23881e102c2ce85730aa52c46223841e961b01ac87c8072961306340c8806a960f0ce48b94add86860d0456e839706860d0405c806a95d313ec2584ae786720a2a572c2b723c52b8e1fa804295bf0dd432b4add80e611f4035442386ca0c7a20fc41f08452b661f083ce95af0cf40a64ad5881e322462c4ad3855233940dd4acb86ce06f2561c5c30b8a12c2560c5cf0baa12c255fc5a302f12af67418e8708663a0255cce6f1cda0bf47344aad892e2ab424d4ab386e605fa556c57109612aae1f783d895530dd436548198dfa2062553c20503fa0c7a552c52505fa452a550c52508052a6e15a8268952b0c0c87f4a8b85da09aa544c2151d652a1e1f784cb07b12a062b88579081929fe079802e94fb151c50a8ad3081d29ee1f983d894e7149489944af89c20f62256c4af0b9a12b2535c2950cb1299e33586548847108c1904a4f8aa604ba524c3010a4e452a522ccb3081d28f61258222946b10b49474a33897247ea517c7cf091d1cb60c4872c945b061c95c4a298a0e2c9a403c183100d17461a885d094430c945f747f789ee1fda3a7c3370e9d09b6121826c8a3b08dc28e4a1f85b6493a50ec2cf17e5286e19a8bda8db7005c36d478f8da21e3a50ac5fd18951fa62b787e88f170db43c542f786d60bda502c36f241101a61a3806893ff16ac90348cd86ee23320cdcc85033527e62418b4e93e70ba459549ed8a164a024d3c2e7021525de14381a0914f0ce41494815871e0e7416045598aca106a136c46f013e29a413645578ab2170c2ab4803857e06f23b6c2b704d11c5e12282228deb061c16791c48c83006c10181a28c0308dc31745d1864a0b1436f451d8c4218ba234c24706da06d41114381873a0e5c95342f78d1e06062d086ca827315bc353412f8c02147417b8717025e0ccc1978337160e2ccc5b086410c222d6c1dd8b50825f14740c5871715ae0634097860118c20e0437a836312ee229c0c78a6705ae13e40c88a1d0da6060409c8b070476198a09cc51d0e2e0604097818b15ae064450e82f7031e299c4bb88a70da60b5c0c6860118c20e0437a836309f204e45ae859b0c1a183c2e88b510ade1a9c2348b6a8e2f0bdc4bb851d114e04bc52784f905ae1c5c3f885d08e2f04bc28e818112ee229c17b8329149e0b5c0c8818b022628140c6860118c20e0437a83571006269c369860b0c1a2b8c38b8071009a08ec5ef86df06061db40fa48038da61cb6121846f0e590bde4bb851d114e1b4c3008c61025e06440c58181031a063c55289f9148a)) (q (ReplayFast.packedGroup 6 0x4d0e7e09357203d1cc6325873126863f049abc29f20764ce410a903f0ea64d5c81e4731a03e3bfc24f8a450e624d729b0c06722511cc68af87308eb716643ad472d8daa1cb2403c6cf100d337e0068cde94fb17f453e451d88c214729a1ca45168e4bc41098e96a5ef1b54367862487ab0f741ea52d181061444923c2ed02a604ca90ac29f1f7a359c7468a7b0966089c39890250eb2086c3e88753123612441768ca30a2204ca888c2151da944262a1840e97230bfc83a4b75834e4db40d1476384261d8a547c5f90331277e19d83168e9f1aa434947319d1a4b24812464ba7221cc43258013001e0f041df920d100a005479c83ab0e9e277c9e68a19832a466a4efd3cb20424bd471348059c96411432081db1b5d1d3e54793ba8c971d3c0ca880514320eac8cd8a8f0e62192c4ef8b91169a0fcc6c9464ba14e192c8234a198e9e1cc450c8a73206e4a4481b8cc5278928664028a8f0e62286486b4a7396c20eec539474f900a1cc43a783ab16ea44449489108a2232dd406893d0a21340849b4901296eb2a3c3338731242a277c5ba91091b264da46c2510983b633461f985f496eb406c9b490288e9f201439880d10e9e2dd49e8924720d92dd606893d1206d1d3e9e793890e9e435a402cb75032a33441d5919b0e6244240cd924327b208249a488050ece4d0c2ed90eea21320148224cd196ea1cc486a8cd114312dd6398936b16ea4b449e44b758e622dd4822907b21de4bd418093b91c95192e17e864a97c7072c32047318e6201762fd83ad00b91cc69c88731075a44440078be31ace35948848d70a5eb0a7c9b75111875a2f8c88892f5022203442f08a4526c24efc9b48e8b02aa089c9e09016a5eb0fec1d692f70bca4be49a293a4a223407c9b490108e630fec1d68731032a066c0e881b927a64bdc104829525f22e049d185e48e630eb45f18731077e0ee41e080132222123424784b30a2229ec3748e06a2230eb408880d10f9a1f4c885877b22224bd453d83f318d217ec2f288c5130205542128dc0a5eb407c8088e9105fa45aa888c07527ba4e3c14f91168e63034412d8731096629ec97a86670cb219541b882c105b244449de9010a71f4e3c80f84491d191cc61d6873117c7064c2fb4731a786199c5f1900d20224f7494a8e8b085a1cc480b4be3a5c22f8c8fd53dd87f64e945229010a7b711fc27e83f8a7b336445a68daea7af17ec52253d5875a065497b53d383a206ea90ad07d26d2429a4efc6672692277c5b087790966127432c9215261133460ca81a92336001466853d18cce096c4ef8b610966127432a865926121b1c16c82c0a5a30eac29289df096629ec9e892d105fa4a4481353d19b064da46c8536b81a24bd25bacb6116ea127c7aa4b758a4a0c049a292d11b060fcc5c84a19a6d6149450c8b61093a127c5ba8f40a6d714949b5801527a21d3c7a053d1801e004c81e8e43271a369a9b5d3cf26d52866871830125a2369c0e881bb052a28629e7c52516c21274984826f25c241d45bac30116e94dae871936b20e54f361d5929120254f2e17e829f221209943bc87d1091a12cc53d8daca79341ec852910921d54f1e0ed801903494f160028030a48f0a7c84b82fd26d2002400792471b414efe1138193204a40349df8e8ca787409c80c9109209d4f0610b88baa77f055410d88baa77b40ec884901ea77700547a453b980264d125bad309272609bc34e826316ea1a029dbc19524fb0eb400346278c4e49f28d1c6a923454d5e2a69356a76b0fdc56753198bfa4c629d9c6a90c294ec62888ac8a2a345441e7527da21a440c1e6927d035d312e2fe8c4a99df17f467753af893e47ea9d6c6a90c894e469cd84b9272247ea702c42d1c094eae10a81e6a753082c3cb4a6f830a061c06541e794de09bc13187730eea440c88581e7035d29be0d281a7037e07bc53781aea74f13ec32c53a58bf6404a9d1c5fb20414e8615d822103793816702928f20593346839903d19a200c29cfc6cf0da219fa9cec1bf0be54e6e1e083b923952a3e293874fa72e149c180874f091e12741e088210dd5292624f8a49151e4e66137869d0ea11d3e18087cd0fa61ccc40f93670d021b443a7811ea72f005498f5247970e076c9235395893a20829c9c6670c854bd684e8fa326d241ca410d1351042098c97a8680a7230edc5b1538fa51e380a9c6c1db0c814e2e29290a6a713149c29290d6a70f1aa43095385893e2d829c1c1bf0b794e062928404a6fb080c9be537fa5da404a9bec283034d20163788804a6f7094c05c533f8bf64cfa9bccac926ef44bc3e952b98cce4ae29bac52315914dce14192a0a6cb44bc2919364a6e307bc93253198d524c6293ec1bf24f94dbe950864126db09bc0df9138a6d70c049a2536985fa4d12518c3bb14614c66324864515024c629b3c0130de1189e3158626a6cb1f4c56453638d261a641b58316a2832d148a051a5a34a45329b0cc6902f2111c1ed535f802a1bc29aec7d30f3e2b242468511096610341ec841107ba0f0a9adc0f501b94d661fe83c2a6af0bb463053558a2231829a9c551025d4d460e581a2a69f29ec25991faa69b1f44564534b8c0645e25a3c29f042a2d1a9a4c00f0dd9192e0e5864aa68f0554090520d8a4a48345505343a68642ca9a2c29f14314d0e180852725a348bc37591df0e66) (q (ReplayFast.packedGroup 6 0x49e2149c209011907960c5818d152601dc53c40bd83ca02742e5839f032206341cc85dd07460e440c7844f044a289410180bd193e32b48cb8c9b17e22f24149821b1526283c04c804d174e0e6c00c8a00817b027410185cb0bba07942278a2507460e4411281ef0322063405e8bf70bae33346468c0117b210d4109889e8baf2fdc1d18391044a06440c682930bae2fb45d98215113f2a4c0268a0e8baf0e8c1c88225032206340c7889f03d22a4c52a8a0f0ec201348869103178a2f340d785d714b102f62e585dd089e02f466e4bf7a87e2fdc95d8ccc817b06340c78cc519022fe421c821b16222a4c52a80bd18292e6e1d5929087a7172c1cc85d307220f4a0f2c1e51736079464681e503de32b460b8015162149e62e583990ba60e4418c854f025d2e6e0c8818b07460e44112808d18012e262e583990ba60e449a94a11831606341cc83910f3631ca1e9c31d0aaa04ba0f2c1ef03ca0e8c1c882250322062c0468bf117da2f8410a81e90ec2440c3b38191031e2fec5ad9407173600245c441e5875628442e585dd00ea115496e83910b96177403a8455113e0e8c11281ef0ba6153c09783d328860bb493c81e5193e329c2918cb4a4f31d9ca2586ec989f0eac508d2910139227e1cf839907460e4410b821b232d0f4e0c8818b1422227a04ec3a30732081c3048191031a02740364293886610dc5fb409d87460e6410381ef0006001400b8ba3013a305464f818b031a466c93c944e813b000c00283a30732081c00b94510a2207bc5d180490b96062c0c685dd0ba60a4c04e919b289e04ac1768c4f07a611541ed84d50a9d0f4e0c8818b011e0f4c95c4c4f8b9606440c585dd07ae10b422a808d04124584627409d8bb2172c0c8818b0bba0fe4227809d011e0f841338bf7199a085c21b8b7996f207a2149c003000a0e8c1cc8207002e51442ec85cb073e062c0c685dd0ba60e4414985e52336180ca27854f02562ab418c84d515360fe4a29c1e10be551461d18399040e466ca21527982560bb493c81eaa89f172c2e9855528854d4e18b9352a5e74bcc370544d97922f2c5dd8bbf05fa4b3a304c3a30732510410385d30bba10ac1d686091039512e00a8013176951061019440a88704bc2ec85cb03160e642ee83912885512660f8bfb1761510e577831ca88351042128c5ca88307bc20885dd0ba60fec21582030c12510c0cc94410b9606440c585dd089e023aa23c51105da04baa21c5d30bba0fec21582030822510aa22c3e10dc9510e0c8818b07460e44112808d03de51066278c6525762fa2a1fd43f18022fb402dc2150866016aa1fc4352576016c1098c8ca87b0dac18e543b85ce08aa0e3c1c7037550e61418646a7cf0da49f35437a862042a393c727079d2c1e15a8b07153550d62828496a86706ec12381bca86314042838496a85f094c05d542d9d463a9c2198ea0a8570c0ca14c2ff1f7d509e27d857b064146d61b68367071a0e2c8b9828890eb0dbc07681788edf165c36782430c3a46d22dfc0ed02f50fa61fe855f0f2a1f7c296421d843a1dbc41e86c2870f0f1c1f4437f878e10fa0abc5bf070e0dfc2dc861d02ad21c643e887110ea001aa12c197032a0b0243ac86f03c621ca438c87103c621d243ec87b10fa001aa11c019034550861a38206a83f09341034b5d86da2d72a0ec47d0855506e1278206a833122429548c7918a231c003477f905a1dfc13c48c39182230c0034a8d80be2a329f0c06127c11f8e3f1924da49a20b2a0bc52502394f7624193dca82b191c1a28642a8270d0c1444af185062bc2a08c9c914dd503e24f8a6e8e17100c3858054807700641d7803aa81b0d0c0a8540b86864492a04c4a509314ffe16e93fea3df0b748f74bef80221b8a211c2d908451dde17e877717dd501e10a81aea80b1aa42fc8c610d2a16842b88550a807002c5885401857e06ea91ac3ab032648d42f253ff8a0247ba9fed171242e0a5438f826904de4f429fdc5710b420c829fcc0b303ba0fd402353f7a35e3f2c7e285231f8546be8d785290a4e41029fad0511f8e14a48214ae995d212629f9d0871fae14a483c531ba636420c7ea852920ed4c6e98d85270a463f4a98dd31b1fb54f2654093c8a7e315cc2038554a7df09ec1538268a7db0a0c0d053eb856a196a9f4cf1b093e42029f3c36f22e54f9624e920ca7c70c949ef53e18b02053a9efc2cd0f194f7612b80b695e32bc413553d986da092c18f5235803248d40ed860303454f4607a800d01994f3e09a812aa79b132c08780e8a797185c30983490af61ae29e4c4fb15a94f0e2b884fb0b3a0c829c7d38f0c854f0623993bf88ea17ba9dec41508054eee1b48318a77311ec23c85ee820f041408393a58bea4e6e2f7825523814e3e1a282888cfb148c33e4ce58c8a19641a18ce4a7130b6416f8644a6df0b0432d536d85220c641b4812ca6d706540c9900ca45b48b413153698b4e1a6a9aec2db03c14d5e17082e50be94d0e49e8941078e2512922c3eb248a17ba90ac213042e41fa8c2c213043642425b4d18516d11cc62fd873093030bfc8a5473193021cc400483ad00752606398939b0c964d0c3988009148a192c009800f07720efc91581a9044e0eb4003921526ae0fcc2128980a6af37041f98213123d1cc62fd8a3b0e610196621806525c11cc69c885fb0e61) (ReplayFast.packedGroup 6 0x2740f286cb0dc22fc4114845501791b862e58191031617741d18391144a113c0468b890449079664f8cb5194e148c0f245f784ce0f4e0cb8a16812706440c586f116821ef41048405085a024a149c191031606345668a71009a27f2014c3d30bee1b8410482930bee099c0148217042a2d445f640298412004c6008213191a06e40df8029175e3214632402996860264954802901ea305a149c5f707a606440c582930dc127d61f087a28dc3004c5a045f787a6279c2fb86e1176606440c5829316811b864f38191031a1b824f3c191031a002400a806d176917de1e98191031a17dc370d37100e117de376876703da085c5ec41e59792327c20a840303ca1ef21e9c5cb0ba60bb4097818b031a099c1e9812b0aaa0ebc0cb85f68d03055492b43d3825e172c0c5818d0ba604ac2a943bd96d21b9a133c5d9073e0e642e9839106321a044f3828d096228241338cb1031a063c5c98c47183204dc5518a3f01862a5a133ca0907a61a041cc89e7141e0e4418c8a6314c2288c5ee8191031a01c444f806d14f207bc4fa82670dc22e4c1de944894c706440c68c09176a307c608807105fe07bc1de4a6187320e4418c812f0a2206440c6801514c201c444f81ef0dc24d24a248ba717420bfc1de46e18ece311c67b86e11961298618d944d1765279e65f8681941e0e641c883190316063409586808fab49d48df468187320e4418c812f0a222d0c0c8818d07a61f545d48681196a2f2461b889f060201b45d389e70012326c9678a2317e11a065c98681177e2bf46184681825e14445a18191031a1a045ef889f00da2ec44f3800919aa4b3c5118c068d030ebc0978511032206341de81ef00e229840f6820914c61de4411826327321a02531c511168606440c58737268e2a72530cb43025e14440c787670eca1cdc89a8121237e034c376887b161d0ef65a1812f0a22063c3708b870ece1cdc09080d301b21bb45308a65077a124c5314ba9832206346618c93179630e4038889f03de4bcc5d447d587320e4418c812f0a221f546618c931872004c181916718251f561e9812f0a222d0c0c8818b177632d461b801306024b3c5f88a231936023c376842d0dce1de439982650faa2c825ddc3d3025e14445c98bbb1892004c5e2869d0d021bb44114bc580264dc42fd861897770f4c024812f0bf62f140f78bbb0dc24c4c3b34bc5972604bc28886190d3a2f140248bba978b1a04989882297772e4c28891e31892459c60f4b9385fa0bfc6244b4386362d0c6138b93082206440c6841514962eea5a1c31b0bf62d0a5c9c31b1726309c2fd831b1726309c5a1c3ad103a308a44fc0171686227a5c9c3fb013a2e4c5e28bcd23362c260018b08979b00145844bc586362e4c1fd809d185a17742e985f90d5210ac30c4b9387f6062c0c683d3025a0fec1e9818b031a144420187bd0de604ac18d8c250322062c17681ed04122e4c0468be497270c6c10b8c28971313549f5469183160634348812c968718245844afd8036295a414c82902b92b862e585d3075a0ebc2a84a93976a02645f04a91a55200b253cc0490bb217749604a51837e2dba506c4b31055281e5a281ae913f06440c6801700d90c6e44f831b025e062c0c683990722280609683168ddf1bbc2ed431b913e0c6a05ec1910316063405e8a0d14022bf40258a90940301dc03d8ae0925f28048b546918a92153450745d78ba61774497842b013a062c0c6812b0bae1a243488618925f295c00d8c528637144418d8a071972294452b892f0966304c004849f1685279e2ec85dd078a279a52bc191031a2c24a20806c94a30c6c5e58013140e32e4288818b031e4cdc07549e787f2279a18dc31b140f062c0c78a0694970274038469187320e443488318940f136407543ffa23a0ffa4f8d18301010c6e4f8831b19d527de8ef86ed0a221de4972812e93e30c6c4f8818b031a063c09680eb0a22306400a933693e3062c0c780eb0636096c623818b07320e440c784b3062e32c4074812f05fa2f6a18dc25b141e062c0c7831b01d203ac32884b3052a292c52883c504b627dc6438a0713e22eb24fbc18b031e03a407584b3052a29e218dc18b031e03a415f818f0316096c18d80eb096603a414a866714a20f142ec83990bba0e445c4831702b204bc001851114ae0fe450389f7228a30cc17e8c7494af000c1cf81910746063c0208a55a38217d2528c18b031e03a452883ad14ae295412d818b031e0a5407584b314f20c6c2fe881d18ad2946549829514a12a4e0c5818f01d1294652b8a550316063c5288cc50b96174c53c8c3b0aa2149457d812e94f3062c0c6812b025a0bb45c94a598a22477a52aca571991283e18d8a09831606341cc839118e50c6e2e5831a940f17641cf818b0732063c07480eb052a0afc32884b309c2321c66489f700320a2497f49f78322063c01f8041037e0f742dd49f19992007c2ec85dd07f20f8451385ba913f062c0c7889e83cb304400886f0817b06440c580bd03ca27c402889fd00fa281a4f8c191031606344f8807d13dd07960c5818d009e01e40268a70817b02f402681e4817b06440c68a0900a227da04ec3a30722172c2ee809d089e28941148a0e813b027462785d6813b02f404e82b519e528463db922e941f027492180bc940344148e9489f856e03a22ebc3d31422))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc9c98a78959b1e043f44aa7832e0ce49b64aa3954638ec17e8e0095470c0c17f8df8953b065c0c99412952f0e243a1813e952701dc44b4a7d832e27f47f14a77832e045c8058fe705fe3fc2359c19703261acc1474a6591520ec44514a63807a4702530c90b00a22652416c04b009a241a34fc5e103261a7a250c5890912139c25087e48c7f17840c985790af618fc0248a6106821a7e3098251040d18fe2b88a630afa15ec2bc85e11502000c0cb819314f21864309863f22ee0d04128838d05860b8c103806d105a22b445988691162299427c924d0d3d20b62e785c30ab6065c0c28a7d105a26744e689db0da613e4549831706320444096867314ed2a4e4e685e103262c6c09893f6905b156c2f08197066e1a9c416883123721d0c0a08111062e2c6c54989e513952a4e0c991ae94fb000c0cb8887111a0cdc35388310e8605040888117062e21f253cc193032e0a3a53bca6d135a29c6043845494db162c22e83e894cb065c339867906322272531c197032650241474a618bc215ec2bc861894b3065c0c98397073a0a2252bc36924b529560ca81971dd23c6c14f8f3494a71ba422a4a4b84860282521c397073a0a3251fc59f07b528ee1ed918b0b3e0c7a512c155230d062e07580f10a0e062a511c16701d51d5e096833d0631037e0d9875701bd285615f84e107b206ec2f6865894231dcc3e59112941f160c1a5814c941b125c593849a94131acc3244a03875e466a4fed00505fe3fba4fbc3e1239527be288849493cf45740d7489f800600142f2402980522bc23d8c02916b91e6e01494268dc300a49ec469180524f22340c02915a9182601493fa8bbf00a49e144238052108a2eec029278917660148b28806300a401845d380524cfa226c0290899107e014841e8b9700a453e454780522a9a0fcc02903f107fe01481fe8a7b00a4914448b805232ca1e5c029192d0e960148aea874700a429e439f805229b21ccc0290f610e4601485de864300a48ea431f80520c8218dc029063d0a4e15b9172835b183c2f94199886a1e8a0c8c1671662063e075818b85ba043a097c6f10f560f2a08dc435080102761048b408127148c20140718f7649ca014c11b0052024c0cb86908053024c1d685fb0bca01c404e809300520e641c88197062e0f5c203812e80e3024c04e85fb14460eb4038881d17d101c61ee809300521094a2584111686063c378879f078617ec1cf839907460e440aa8071031604dc5e18b950359062e0498029084a027451183f30bf60eb40c8818b173a2a4c42385e4831f06440c7819917420a4c020801918610a4e0cc8ba107e602720cccc09013a2d0c014809314462f9c2128bbf013217ec1d68191031e03d442185e4831b03d490b871f0191027604e8c57031a024c014842528960c6c1cf81910722063c08d8003284a010401f83dd0bda283432c418d812617ec1d685d9073e17741d183f9031a17943338a54831b0274636411b942e024a04ec0810127046c2e985dd005210ac0c8818d0c1201ac00d80930a2202742088c5d17462844201411b8ba61774014842b289e17e43048bcd1612179204ec0290ba6177444f842a812700a42ec85cb031617742e98aef085502062fd8a3a80e32d0c3758735023500a6014801313cd00a6038809d07460e640498049168602040aa8293040e064c0ac8028810300a40388c4b186e02042a3812f05da312c0cc4081805201c46258c37013a024c2fe808083334dc4370408196861b8c386840b081a10b42888199188a085c96a8081010607bc02780d50d01066637887d307220e641cf83a31882122c24f8c08813b00a40388c4b16860e7c1cc83a3072202745f38a23144a285461d842d167e310204ec02900e217f40c8818b07460e440c78a15081610b404e8bfd1446332437887ab079a0f741f08bad008e0e94046409d80e200a42fe8b430c9602745118bf117ea30042eb819917d9175e97682150dc60bb488181e595da45ca04ec0711686192c01485fd081a2854049831b0bb2172c271809d0972326c65b8ccd0dc6440c2eb8c7b16b608540f280d90365175e9f582b518a1027603880290bfa29642064093805201c4049839f07320e8c1c886f10fa60274288854717ae2b245da409d8bfa1032049c071005217f41d68a5700061792038c093005206440c6809d00e2468c5ee40bd84de4592049c0290126105404e91a319c1024e0498029168602f404e86810526035406986f10f7a175c370d1a3188d175e0c5818d0f36477437089f70bae04b2370ca25085a100466c429383ca0a4a340c18d031e1b8452140bd80521a0437887bd013a468c6588ce10802100c2168511017a04bc10489e985da2d02340c09d0d011b860c8818f14a6012c4f44681a346301208dc1550236511c34041e58322062c0c681e514ee012c50141e58322062c0c68051009e27ba049c029013a468c04985d90ba612c467093670f7a4ef42888525093233aa049c191031a079404e86e100e22f3c0c8818d00e200a42ec85d313fa2ecc04985110a4a2f4c24c91a3096127f65a192ef17b10796176812f005204445708191031a027403892911781072600c92be8053079401489fd03922f224fec1e500521b860c8818d14962f222fbc5232265099e294913283cb17dc024802904ce172c2ee83a30722) (ReplayFast.packedGroup 6 0x1b2317c4670c5d0dfe2c8837e949711bc5254101859e04025f8c501063d2fb6268849a97d315843534be79d4a485482d4be58436085475c4be186720d9c18d4bdf886608548b04bdd88ee50ba5edc00f002634024f8c439043627c25ecc52305fe44b424787cd2216207c99981ec97af1424239831e974f2ecc18f4b9d973a2e9c4214bd3924626a430f89ae974717842078197134a2e8c75e4871800621c25e7c0e90b5203b25e6c9570356248a57ecafd10f12f2e26d83da97930c94198897c978b450c0b24bc3800600fc2408044978321cc010884c977f01eca164bbb92c228ac4284bb582ce03a25d9c4750be52ec64248003007e23ac43688e301d222dc04780d300f2345a5d7c849175b008c4734ba99306120442c4ba7804a21fa5d1c95f128e09744ba4ba186020bf46c94b9d8042009c42a4b958b4e1a4a5c9c4f309ee26125c4c19526d60bfc6c24b87899e0c7a5bec909078e24325b4cb6912ba034c4684b6981aa035c45f4b5b914222ac1e388a49637030c05f88a896133cec7718f2d0c963bd257ec86d035621ca194c32906660cbc57f42f985f2166c17e82ff1083058442086be95ef1b54120878c94ef16542cd89c49437065c0c982888eaf065c14883670ead2826180922c915b29640ca8193236a089243ac4fb098e49fc0bd47c392ba0f1c4a94741848e088a35bc6850c251abe28184fd092d19e624b859d0931133e26783db0b3e126a136c213042a09b231fc0c7018621a22c2c19703260a3c171938e8b07000c4ba8115118515fe0ca819703263c0477e8edb0e623c1a2bac50b05ce4e6a2adc24d238114c64d583c71319081643a817c82930cfc18c40c58bc203142bc857b0292081430c4149818a15ec2b885e1032e064c34c81490a62156c2ba8b430a52407497c89748aeb03142b894090bc22a0453b455b818a15c40a494090bc215ec34c819320a514de4bf8623123914c60628571029250242be813103263f22102c5e1018a2a042be857b0af215c433c85cf0b86156c001819706762c2434f86730d260124036836b062e0444096820514e214c445288b311460ff42c58331233d14c610280c50af615e433c855b065e05043a087430f8620c43f4899d135a0ff422e841a840b03142be857b0ae219e42ad89cd115a0cc45be41498bc20314540857d0af615c40cb819302621a645ad89750b022d4480e83011f7903162f08193018a15fc2ba8583081a12645048b5d1366052448583490d5e064c50d4149818a15fc0c980030b0615d424c8a0916ba265445481ef00a201cc70740c58c7e064c32480c516ba19e40c9863f0292192478580c5018e1adc0cb84990a6614c414885811139031610281ef16d219e40c9863f0292192478588a9018a065c81981952032173c2f086190ae62bdc21484211366412c707904516b6149402582ed1f92216c9a2812d04ae02dc0b38f76840b2da433c81930c7e05243248f0b115202fc44189b9032e40cc139819520321adc2ad890b0d4e183c4188585132a1d0c1028e0f026e10547e48537208908164548049040a2c6c0a088ed02220bf457e897096d318fc32489b916d2242c0cb819320660524785867904e209cc6378c6b032a406435b855b0bc21a9c3098421106615cc57b842913662d6c1768b29170e08bc14d8b8296d317848954581832e064c5b441498aee12642c0863f0c92064c5c98b5d132a26cc20a8e0f0bc215dc2c0840d032e064c0a4814717112e4e2f085770b02103431f864914ef064c82246b78c7e1924355c193204d19e6355867914ed1aae31f85e1032615fc2ba857b0b0610344a3849912862d7435586b714374fdc58481308cf318fc0c98a1b0c92250c33c857717252e269b193f68cf318fc50d89430c92064c33c8b89172a14c45ae4b95943618fc4a1864903262e4a5c4c63f128619240cb819305222e245c9c49916b92e260c9853316b919e631f8a1b128619240cb8193127619e45ae85310a662da6a158b5096bb4abc8254b51832e064c81a92f91f9519e631f893b113225342f08193128e04c434c81170cf23f2a50dc63f0bc2064c2b8857d143624ec5a881310d320bf417f8fca943718fc2be88990af215c42f08a1a96b717840c981310d324fda5a8c93b113225342f08197128e04c434c81170cf23fca5a1c529060625d2504c63f141129de31f8b43141229da5a1c63f0bc215e42bd857d0ae222645a18a1b943618625a1c947113225342f0893b0d3204c408b86791fd129de5a190ab15ee2d4424c857d14ed2d460cb90930c7e173c2e683a30a660a448598fe7060224ea53bc63f113217842bd85710c32251c50d893b0d3204c453b4b438c7e17845a18a810af215ec2be8571214a186444c89470a46286c34c90b2968718fc52e8942823f1d9c39b811e943717840cb833b16121a4c1b58a1a8fe313cc16b87f0964f064c1268b269653064c593c33b040d2c6e173800300e601b412680372381040606181008fc70b443f14b0f88ce18c250dc3170222286a584c19726d910f622e83fd08792bf60cb9195062e25641b381ab124d2bc64a680c713712bbe48c80c7124d2bb60ca82450449286e31f893f129a0cdc2ad8673061a286c3f488ff10621a7c3a1804902812bae965892c95c306543248f1a95ab4e2c85646b39fc2148c7f1463f8d66)) (q (ReplayFast.packedGroup 6 0x459e0c980632835457634c85a10d2945162308630887f0f1c21f51079572441a8a1c377012912862ae84a0a257054c2598b6901b221e2894c8b5112e2ec4452511d8b9a175421545738ae615442e3842a8d9b062427486cca22715cc2ce831e93d70254047824917c1278e354939293c339ec74f864b1cd51fbe3f789eb13c201f44f151079ce639d47358e7117be39b2882c5730b3e46c25b5c59108be1b445b54a9b856e0a4c26c82f785ee196a0deca9b056a06f2805c525166d0a0613e828106353ec629391a516c92dce0f781c8969f0f8421987a29677003c0098d471bd64e347b44b35832a204a0dac24706da06d4112418d801a0632585c5fb1c652c0e33d86289603023c5a7809095ff3ba424f8fb0957720ec3ec84c09013202458183271669202619a833106562bfa3cac79516160cb459d4795866a0cc458046cd88da1e52080c10110121b3255ac435265d1a8e19782cf0d451e3e063878e95632aec55885670ad22ad2558cabb156215bc5b94abb8aca15ac2b68aba95970d945654f3b83121fb22bdc63b0af6129a172c34505c9313e4a78941117a24645d8c35f189d2ebe05f80c1128513ce0798baf1761040627981009deb1b3c9204ee3842a086c7364df9948606823ffca5d215518f636783570ffe4f8a172c2e50c7a0a2a698c3630d7d349e1a19360959b2b340a04541881615045eb4d19856606f41344d158b8e17542714cfb8b4e1d3a67bc47b063d33ae2cf85a30129338633392bd0bea09540f0474f8bf21d3a0dec1bd22e5337629d8cbf8bf61a4264ec6590cae0dac98b41bda86606f49518be08daf08ec36b4c4d80da4ab403743818702108a61ac4112345303e2398481011d2f1e221840a974b2a1c18f4ab38b5a022c55946e9a51e10b45bb411d8a921ba202ac11d174a01545e389c9194a0ebc5b3819318991c2e4f98658823b32fc0c3818907c2486a02ac013030a06240c18cdd09661c2c61a86eb00022c8439a8707085a047402a8511082210542048c9c8e171c2c24e8c0e8e172724652870b0931303e0098c0e8e17004c4e48ca5030a0624288870a99bb004c4e48ca519ba125a385c549193a10543854c0fa822303a66ecc0f093a504266cd1d9165e0cf40a84cd58a7e2fb2666c1850306505a38ec18703120034940802b0e061c72664c0ed16aa1962662c0c507b2462c596831e998712cc53d49c9997e303c4e4940e997f005460749818a46260265cc4c3063d32de1df83c1241932d62ce85549967349c68b8d210c963462656c2ff2445037e91580df0012329c101935087731d1405c81f988fa185a06fc1f901be00540078d45002a003c9158d371a6a329c0048d4326fa34e417f93ab1a8107e600780151a6e327c00a800f1a6a48ac0c9800903f249f469e41f9994e48ac00780150c82080c0fc8d3900124bd45ba8d2f052a0ee469d84af13da33ea1dcc00f002a07e469c922b0012329c1018b75052a4bd469792a104de44646568d311962345421a83b89963059c9358b30995b0f045524b1396322c4c59841f9a456003c00a80090052350a06fc00f002a329c91580091a6a32b406f8d39061609a48b9827b06220c6c0fc81e783aa068a06fc015001e34dc6a0821503ce34c492e854b09661364697829f01be491c5c041e7842a48ac00482fd03cd32b600780151a6a0a5491580091a6e350410a81b30eb21eec2e58d3d220e07bc0d381a303aa108c1df840326aa350a653c0150026003c67f4c9f802a003c69f42a58a4e14a485041c7854a071a64dc5d5236d01fe04c807f0dc5325e0a98a21896603c23c2c4d50936125c1ed918b0b3e15c4900831e860b0c9412e8a210f0a0c1261dc239065a0e2255bc3670795107e98b84571876132420f44238672108a50ec0bf065e287455b813e99271a1432a4c8d8b3e11c418f477f8d9a031c3bf4c87832617742f24c858a0a4e9a4e8c01113a11b96130877127a10ee61df83b90dc9088e1c58397044514be24c84970a5e3206262831e96af055425c8b5698f704cc096833d22511da621c876898eb091c0f0838d044531ce21b8415080131be33682ad0cb12f760468bdd012931b61fa804098d704b4600813098cb497c8234c5d872e0e7414543f189960fc41ec469189361a4424c4bf986ee2fe234bca0f029a15dc34b4c578b261afa629c0e102fd314612a82db06351b5e38a804b0dad2a7e9488206874f11b4609410d807204321bfc45f06fd070e0c3856901820e9a012ca9f004a070a627c59b00fa188c9854c4985ce07825e2c51d00fa0d7c5e24c4788c2494a21fc4610c4214748ba843e8b1b16341ae86bf23ce1982622c3110d360dc48b941418ade0cdc0a04c4187160e5c1144c3b8b3e115261cc61322da185a61bc4d72286483a619c4fd063d30c61b283ca985b50a47de4c2988da13dc01182cf017e47fa613d20f14d2292a014c029247930960098a2e870b1c4c37c82a30fce0e1407f4139866e04e2233c6cf0c3e119c8e74c238bf6101c30c4b6b830a15bc5b587e8983f19ac18f4c1987161ac43654c178cde0c7a60ac35502c5304e03b82350141304606982c901fd13c62788b589813060c23180791809301e2448589256d30162cc872e85d30ba4286918c98030da40bf4bfd81c22fe62d7817a97ef15e45fac479063d116600b8459068e) (q (ReplayFast.packedGroup 6 0x44c454446788ce201c277c4e709de261a233c5690aca228a120ca770306239447d88f111be239c47688f511d20d54274856508cd057e0ab86550cda196c06281950bc2065c0af80d105820d9434d859f048211d460f424182ae195406285e10cb60654336819702be034416083650d36167c5eb939c82bf055c23486550efe09040468075037e065c0c982e50cda196c06286730a82057c655859f17ae17ca0afca770306065c1b2831706360444127884102be253c49b89d7122e1d34166835f0daa30ea2a0c47704ae19ac18d831f06ca167c655446994ee055c3bf86550cb603142f081970ce60f141ec850917ae133c2cf869b06ca0c5c0888841138a24dc1af81610e921f6426084e708c726ec31d84aa848319543bf8157048206fc06285e1045a118c20685410be5118e53b818302ae065c0c986550efe0b9432d85e10ce6101c34d8365062e0444420894f126e275c166835f0daa05843a68c3b0c22245a120c4750bce0f643058a8482af065c0c986550efe0b94336865b018a178433981570d3616c419f8365062e509408880d101d6143418f8463012a0904627818314ee21044d7893706be01f40b0874d08d223ec16685b70c1a245c5f58c3a8b6f26bc49b807d08d7064c21f446986ca064c628843f84ee3a5a120c09506ca5094068831b0326234c46888db1196162445d82410c4622dc129843e88c706543d8808f044d090646588db0326025445d83610c461afc41e8b39048210fe423807b1d2d090612b91af100223520abc3db032e064c32a877f05ca196c00181950ce61a240ab834f071e0db404a82411186234446d88cb117a22ec2c986bf0c4620f459c843f116e08cc31e8ccb00aa2ffc1098c8a887f17a428e88d4848319b453b82412382007c2f685e904ee10fc698883b107a20fc3d68b390e9a118c4918983135211ac300446388c624ac48f84e908be0e1a231c4690a3a25e221fca77138a26bc49b899113ae01f421f424194ee060c0cb819305ca09044bf89af129e23ec49b823300fa118c9f1913b182a04440898a0f1169118e0c98bea8483060c0c986cf1a6220d4231824100fa188c74b42419232237c3168241047224c430688fc88d3065c03e8623182a3ad417e8ebe88c725bc4a088eb124608cc9f141578efe1a240cb81930caa0b94336865b032a19cca1280d108c6055c0c18a7708d216dc36783631a6220fc41a874d02ca01d41139129189e0d2c18d822f0c5a2ec44b793e311d518b648e93e311bd16de0c9897f135e253c45a88fb06aa0c941a582cd0b6e18343708917126e025403e81e31d1916de4d78183032a275c57b913b02ca01d403e8227126d11a60ab877f0caa19b432d867308d225fc4d788b506960c6c628824d048e09dc48b8937012a01f42db446994ee196c336942501a20d8c698883d107e2ce43a6816500ea11a4894834b06363144117825304ee18b443080791351055e0cb81930caa1dfc172866d0cb6000c33988c311a2236c44888cb117a0d5c2c9834b0d7e0c6c41a8157116e3144126824704a622e404a82771176211c03d85b783c63ad20abc22f0d9e0d5c9f1818902ae211c12b88d488c7196c32a866d284a03ac068877f0d12000c33985b713462aec2c989ed08c6065433983631a62044c41f896f0e9a2ec40b2891d00ea089a4f6c67301a22aec2c985b701d61954001884108c7230c1ab86bf107a1be4465819516aa27b400f8039116e211c0478463047e089c050807b1175268e3bf86890cb61954336942501a219cc2db88db135e1a244bf811306aa196c32a866d284a03444e2859502c21d2c59c86550cda1ac418d822f0bce45144eb45b78b6e271446d897f135e26442ca835502260f1c274816109821f643a445b78b6e2aec4d1896b14c6231255dc8d112e6298e08988409347000c27489a31186232c1ab83c715761afa4d1c4e9108234c4089883b12de1f641e384c08eff1954336865b018a178433986950d260d94a1280d101d614348cb8c8d0efe303453185b7232a268c4c789c311b226b427483c7157634c28cac891115616dc5ad88a11a6213a455d4c0d832e049c8ca45b78b6616da4d1c77f018a178434986550cb619b434a8365284a03ac2869197191a19cc2b78a63181a16de2db85930b2e268c4c34c0d8caa178434a86930cb60d94336942501d614348cb80c5191a298c2b78337030a1dfc36780d10ce646dc6988c0d107146de46888cb239e2312531c197073215144ef85e113bb179c30a477f818a178434986550cb619b434a8365284a03ac2869197191a03440cb89c511b627744d7859503061b448db8317072e0c8c19c833d129e22d42b791cf132211e453183a311f60b343bf89bb2606129a8e7c4e9078e117c8da51b78da2031464689af0a8a049c1cc831f116a264422d856f09d20f1c8dad32b0f2546c6464899f108329dc1b1884097a711dc021427797a609dc311862113ad268e4d188cb135e13a440351af812e11dc2408ba9118a26445d8891e95cf065c0c98ae6a34b102c2a851978bc2195433686950cb60d948cb8618a33f064c5ae89ba89df13bc27489b0a32f0cec2a3869ea32b0cf418b45838b06045c08988d2a30f1b5436989d2950b178422b8a850459460e1ba83670d2927864f08ea4a2eb168c1b4812902f945b6310807b1cc5) (ReplayFast.packedGroup 6 0x1f6425e84eb0fd2276a316c18508b6235c46c86d309d615bc95b8591119611c423a8477045a232446a884700ea013451545b7830a23044bd897d0b2a1b4c275856f256d163e2f0847108ea184a124c19504910cd60ab83350ae9092611282270492023a2bac0c50d8a156660f86588a5744ac5b4886a866b02cc0ab80c5066a19b416d82d905ba03ac362831f0a561abc2fa452b832617d428186471eee064c5ae88cf01aa220a231c8bb01aa21ca19ac15706e203140ca8197058203ac362864f063e142c08342ef8aea17d2059c157018a0cd407586c501660c7ca1884628167055c19a80f106e203ac16e864f01660c1c17791c0860f17d423f85f085df0e5c2f08c51049a083e9dc8616841b08340ca8197041d02ce0ab8195066a03c40cb8371092224ac059866302ba0834107c62d1d3d08360ca81970426085c834415d832e18f49b540b382ae0cd40788371032e03ac16e84911256193c4e080d111a2064c33980b3041a25cc0ae8111022622ac5078ce5204d05769b5835f032e064c0ae894505120d0c191834511560c1c4e187890fd105761af86d303060b4419283070f0e1e0c3a6878d041e0572106c1930d0e0e043229026816723440ab833501e20dc407582dd092224ac1af864f1382064c33980b312e61a1c3478381138626f44a285610662163c29582d1041902ce00f845b13821b4c4688183032e064c176835505fa0bbc0f1890d22ee25141688559063608bc05986df10ba1be4609455983260d241a3864502563f22248c1950922089219ac8d102ae16dc363942512ba19642ac83348cc702ac046463da30a3ab2316c2151d7d12460598003032a089c1238c0f00850cd60cb81931eda16dc0ab86c7284a257419a897311a209744a2849102262a7445544918b6e055c3639425066a25cc4ae825d128a12447ad8a9d0255124619a8973032e064c2db81570d8e509432c895d04ba251417285e10d32097c0ca8491153a04ac7b28215115a24aa248c5111eb23dfc7c2925d0a9a3e0c7c08491086647f22acc0d30ab116de468833512e60d540c1838d073a0b0c33689c10b6e2214316894505c223c4331863d064e0cac486846f1385198e0ca8233044a24aa31ec4f90da6198a316c5b7110a19b44e086d3073a0e34468833512e60d540ca83250c020b6c4788225125608cc51646018cda19622dbc66d0b0b0b7432c45418672286a106c6d1030606543528827106644ec5c18163045e01d41068540866b0cd40ab836b0d1e26f434389c30ac206540cb86730b0a2704535895d102a0b0421182c305ba2514442833109f204ea2c2c66d284a2da42acc9f311090cd60c983351ed514ae0cb8111022a0c5c19e88aa866b055c468852b12ba0cd40cb81931ed914ae34789bd0d0e270c2b0836b030606540cb8673102a0b043278423044a0b0c4a2864512560cc41af85591f0d0cd61ad868f137a1a1c4e1856106d6060c339852b052e0cd453c89450662156636881950d4a3ed44198215170624ac1178224866b163c4e1856105da065c2ac894506720c5c088816104c61d1c3ba896922161a9419a81ea8ab3270c3688183032a09bc19886450d4a19b4413883322762e0c0b2822f041601d42a0c31b044624aa295c193032a3da2237c60d0be111a64bf893703c6245a233c1932095097e1ec850904bd118e0c980eb0a0e14342c289b10c8e2d721abc0c515ad097e0628a3a82bf127c7904157800619cc32d86550cda1dfc0ab815f11a2236c2c986cf04be233c27384630d12230c1ab86bf107e19ac2cf80c5191a0c7c464845b08ee159479d884688c7139c46d85930bc2065c339869b11a60cfc1b283170aba1224a1281110a56034456d87e084bf055c3bf8655018a18ec282825f093612aa12fc5050c7603142cf8ac1063d057e0ab877f0caa19b432d80c50bc619cc0af836d284a0344075850d08ce097c231859f063e090423489bb23920444420446981d619b431d8a2888c7196c32a866d0efe055c0af836d284a03ac286846704be034406285e1032e19cc34d849b067e0c5c088884108c5119e1b6942501a203142f081970ce6116c18f859f0d360cfc18b87b10dc2044442089d708de219a12fc65b0caa19b40af836d284a03440c1877f0bc2065c339825f0d360cfc18b86e1022221044e289cf13ae139c2ae86d5180d097e24e84970caa196c336815f06da5094075850d01a229dc0c181570efe031433986890b3e323418f8475048215440888841236227144bf89d70aca139c1aa86d5072509060ca8443044d057e53b8157032e064c32a877f05ca19b432d80c50bc219cc0af838b06460d2c19f94250d360344075859f0a1a2f5c18f8c8d07b2116c23b808d045a32f4254846712fe253c45a89bb06aa044c2b480c704bd057e53b81570efe1954336865b032e19cc0af82410d120d9418b94250636044409680d1045e11a442089cf126e23ec1af8c5104a605844eb808d10ce1d1c3a5822d00ee11bc3ef86f907f6027c29680490aba31dc4dd424182be19543bf815714ee19b406285e1032619cc34d859f17ae0f64335831f191a116c23a8477011a08b41fd8cbd0af6090430b824d040e156c024801f0a8234c441c883d0f821be459c85b70ab2249c609885a8b6f26643cc89208a8326444cf83b11375119e420846712e2)))) (q (q (ReplayFast.packedGroup 6 0x18bc048914f022200f41bb83a70c5e02448a7925d0cb219b42ea845b018a065c0c986730c5a007c31e831b0646199c14784ab0c72146a331c0a3048608d4498451b908a2294457889700f6146a31cc0910c72275443289ad126a2bc48b646398da21fa42b7882f106225a459c8743027e2bbc3cc89bf10c226a431c898a8c7b000c0ee80428c731644366462f8bc22bb430a462d8cb219b401e85d50122233408780ec8b6f19b41cb91c10be50e9e01e83770baa11d424185410122233431c8c6f0b6e196407683a7021d16de241847506ee150404885c70c9e314c241800308fe01042b3d1c1060d15060ca824b044912ee04888cc8923048c34c443d85ce0c1a1afc955133225b41af893e870f178430b437b92ae26a44b7894106bf1b5419ac3510609055e14d92b4816710f42af91c6807b0dec336835f066a462c0598157032a1b1c327803d092212ec1c385410acb091c112454188e217841c1822d0d6e3222278c1950a810e1e0ca824907060e1c465892313521b5411b84f110b201dc2a0ce6d1cd6085473a44f192ae248c1ac81830326025c1298ba923860c6c274801f006e0c8c4408c1105921a321c3c2490706116c0c984f10a2e120412991c30636007c01b83230a8201f448d891f10e613a41c386f71821150645f88bb11aa21ac1ac82370c42061c164917e8a2f145c45d807b108d13c60ca85e11ce239ac73a83c708663b8c739891f08f2102a25dc33523160d7c1bd81570d8e193c01e8491000612ec2788ae28a2f01f403c884c89e30d7c1bd83352316055c327803d0d8e12448c744bb85d2463c0ca85e10be6303c2398479044e102c27884f30a2e12ec0108bc110b2188443044bb832a351c6a584bb1a99145e0ca8afd0fde39aa279c1931ee913c60ca8227116e212447a88eb11be188403c8e74892306542f0847508f6120c23f824908160e9c17485e909222e746a38d4b1a9a354425dc43317991246279886c874f120c1ccc0030ef900f60ab837b0c9e1b1c1af8335231602cc29582e9003e12443318399007a00dc2f483a71176231442388d509d212ec4658621078e01ec76144bb8daa08d40c4845b000606542f0867308e208b44648c890d0a1a3c46c88c30ad60cac352882f10621be459c87ed014218bc25d8452874f116c2f081830b2a036448d896112a6214436a84e900ee0e9c38886f90f8a1f9c278895708e208b44aa8c890ad61a144b244f18c420dfa1ccc663003e116c001839909e2145c06c891b12c21504021895308ee13a44ab8387169614722a0c48108e621444ab80770a3718846134517832a178445f88bb035617cc240847308f2211c465840b177d13c6001848308fe010a1bdc35f066a0dec0ab44eb878e1eba1ccc8e301b222da1bdc6c706f50e0e046847701290dee32c942505b60c1a1afc3352316175422d80b302ae03142f0867301a203c4075837105ba193c1bd849b06be1a641c185410da219141cc88d31396251c0c1859509d62d6440b87ed0ace12ac4d943998baa116c2b083990a2e13ac27384f08a2f060c2b085890da203143f28c07237213c45ac84ab128513c606284ab136d0e6646b88bd09d60cc437e435f86e219cc34393c106bd0e4e2b1855f11450d7e9dc81330bc2322422d8003049202541c9848308fe1834037835f11a626944c4885f132e243c1e38079009e37221afc0950d8a0d7c46b88c9118a232c42386d30abe06248e7435f89e20d7c369897b0a62046461e43938d8a04cc2f08c8908b60e4c240839909d6272c46b897b126626ac4cd89d302320ff43108ffe8733461c0998399012a0d7c46488cb11aa211c45d83fd07d3188403d8eca8727461c04a86c5026613c41cc835f1192231446588d51176157c1fe862119b6473a1afc18306be25bc4c9811906aa157c1c9435f83060d7c48e892102320fa2278c4eb09d226321afc18306be01f43978abd0a36145c764439991a626944e38bc512590e0e2ea845b0bc21a644e689db0a82162436984eb0c8a0e64238847b04920e0a1ccc8d9030603144ce855f180e12ac4dc437b82ae03c41b8864f01a20cd42e380b3018a178433986850d1e16dc316839906f604d409585510b1e102a1ccc6df0baa171c22d839908e211ec23e82490d8a461c1c184f1119e211c2b38189236d13c60c1863d09e226d42b289a88c7b261448f898310aa159c1af8c0889e3060c2788927124615962b391ce89e3060c1af8bc5134221642b380770e5d0e0e46c89ad13aa2f1449a437b8dbe03c407582dd08b60dec46c89b91166276c4ce81830b2a159454e86d30fca25348dc84f086f71b7c07880eb05ba18f41bd859511ae224454e87e311790dee07880eb05ba03442e3845b018a17841bd81110aa24f04205437b8c8617840cb819306f6467430c437b8c7a0dec0c1838311ae22f437ecc7116b11b7e27584e7136d1b162ca859111950dee368863d0b821f943f686fd237220c41bd88d716b222f21bdc16106f61a9231ec5670ad62652316c5d5018a12a22dbc1570d1e1a14078864f01a20cd40598673090e497465e8c030b6e18b431e88911166060c2ca88b10da6116c25e87d70f2615ac9dc88a28c7b065c0c98ce5158118b6062800309d613a4458898d090211e4626814a8b6f03448c5845b0b6e18b42ca811306aa05843a3874912d2) (ReplayFast.packedGroup 6 0x89c0e18a7905120e048bb832318320d0c8d1911d00921f9c32e880f12d246ac3508915126a25f411881e303e91f9e4ed8acd116117ae10d821726d5070e3f2803d119a03b432793ad032a1f9401e88cd01da089c32780d119de0f6c92e8117018a161418f84e50fce140c2f581c30f06268449389b50c421f7a3c1c195044e1e0c440892301861f7c79482171cc91e0e0c9903d0fbe11860c9843908663a4a0e1d187128a252c43b89431282252416b81870b2211840e18899024a251c2ae8c068bd70fdc2f5850303261d143c147e7a4ba00f43f288cd01da193c08b80c50b0a0c7c256850e8fcb045c062858514ce0c7a3d6c63f175e21da3c3c0ed165a1434083458586fa00f40ca85e1032e168c2d787870d260da419f831702d64dba1bec66d0b0a0df23cacb9d10922eb443647838fb21f046b9437d86fa0e5401e838d0e861e1c637817a8d7b06549b593e912e2242c0f1892688df252c43b894d12861fc444c437d822e00f406287ad06fa1aa44f186bd0a0616bc18f437d832e064c147846f25b2045c30087ad018a00f43368783063e0df4001850309ca497408886730f2a049424887e100de29c43ec8883136e26544d089b3030e1e223f0c60b0be11f0644188ed0042216a3cac1170f5a031401e866d0f060c7c1be850309ca4974339865509ce1f643ca856e88df045c3d680c5007a19b43c1831f06fa140c92e83950bc205443e0846f08561864273865488df4974088854d0a0618fc3ec89b1110622a44d985630afe034450e437d8f5a045c062803d0cda18043c1831f0a06139492e82c30ce61f644db846f092226e41be88a88fbf064c82747d983262d723e2c5030f83064c5ae89428f1f21dc44188690f1e22323d6c66d0c0217d23ccc60b0bdd180616d86008f27258c4af89550da629b44ab47898da629b23c3c5e10b4616bc34d413b929622644a68809128615a409d456f8cda0b0c45489b9136e15bc09d463f8c7e2c6c44147838b5e19523bfc49f13ed1df633685f48eeb140c2fa46bd872a0e342f081970d2a1a4c0948316822f18cc08b44ef8bc21a541b484ee822f178c0ca85e103261af43368117090211f43ba85f304a6078405786170d622a7a3bac11708fa178430946df8d8a283a277c1950bc21a54349812922ea1d0c04883e9872e089208bc03d022e1af4336918b08b6178433983e908e211e421387750efa185435486b10cb617cc1b7942501c2159418d93f904ee024411786df0efe219c43084ef10b11dfe3bf8da51c820264761477f83262d6c0258e0e8dbf1b7c425477d8bc2065c30886950d260da409489de8eeb11e423881170b8e00f406286c50eea02440be838b02991dd601e85650be51b7e13b8917121a2444484890511fa164c1218b7d00f6311a1f4c1170dbe196a12cc3e904b2241a3a1c19724c51b7e35e866d007a000c1b7942501c20e1c36f847300821cbe2ad85f28def17849c346df807a045c35e836f070e2bb40f7866d032a462c2e3845b000617843398485081609dc04883dd02fa1b1403686130d620c6c1fa822f0d9b329c3668ecb214641e472494031b591b36001806d0d9a1b7c20a899f133213be2cb84ee8dbf229442c804d13251b366e781991c811b162f0812502461a6a2bdc1950af51af608b86548af7022c1134565832a0dcc2b244ef93f61af21d3c8f7109221b447488f309f213ba08bc1170c9e0e9c2f093b9060e17bc1fa82db0a37156c30b44e78d0a1a1c0984305912a23fc05f886e84b30fa43628894830b12042f74117807a0ddc2ea85c70cb219b428d86850d0e0964098914f0b7e045c055810e822f00f41bb85c70a361a143438259026216fc8a7819703261964172866d074e1754001867309ce045c576834901220c6c239824d0086043a08bc305070e11c44528859135225bc4ab89a51282061411d86d5022e0cd2182c91112022254481884b11fe243c36a824306a2061408b830489cf00f41bb85c70a361a143438259026216fc8a786590cda17540018195085a0244112824715c6043a1f4c3e900961b321f4c845009e228a12cc5e10a361a14644849b032e064c32c82e50d0e19b41d3803d06ee462c0ca867306960c6c11786df044e453c1168111174616e436a8259049e15ec1bd8ebd0c221bdc37e818906be29b41fe83e91256139c49346fd90a2097442946f7928a213c49f894309ce13be0c48a6c84b319cc1d3851b0d0e065c0c9865905ca19b401e837706960c6c11785e10d0a32248c586df045a453c088849b032a089c5d1825904a615ec2f685b908b613ba1bdc85903120dea2dcc22d032e26a44b089791292097475e44ef8daa18c43fe8b390fba13bc37b894289df157427786fd031216e4a0c885c8dfb0dec2c587e68def216c4b889590312174212cc66d06ee0d2c18d918f04b11b7e32c866d007a0ddc28d834b0636031405681510006109c2a3806e8af717542bd451b807a0ddc28d8491229e1b7c06286f70152052a37bc0c500061bdc037814a8def03140ca8471012208941cb814c8dbf00f424880c5183512462f0812509211b3642b86c5905a0144425468d849a17ca31ec591239d146e1d385e10a3611e4309451b8b1e146a31cc82d0db118be425802310dd146e1d385e10a3611f4309462d832a064c129803703c1146e01e8377074e)) (q (ReplayFast.packedGroup 6 0x24f402580bf0a5a13bc6ec433383ba07f4339811105d60dec0ad800300824e6c17085e304aa0e5454f83050666222c43188b106be252c11d8c28866707740fe8003008219cc08882eb06f6056c9cd82c305c2178c12a8395153e0c1427588010da613d4199856710861fbc43b823b066a21ec09488870b1a223c27383a68acf06540c98023108a213c05f852d0a6313bc77e452d832e064c78044ef853e1bea275c87910a2226c49c80bf0fed0cce20d833709ea1b4c4008333108621a42368156883706540c98d64866f065c0c98d6886670a7c9274305800601040c98905060a18bc699415b8006010440088f711c6239c436884911261b4c16b802308da055c0ad88dc82af06540cb83330476012c0518d0302ae341a0adc60d0c1e23e4474856b066e1fa4026815a86f707f4513435f90c622c4026804b1336183c48942eb8bde07f601e85a9018a178427e831f08fe11e42c281fd05d60d7c1bd81310c2e2c9c183437b85d607f401e85a9018a13f418f847f0b0a17841c8847903260dec3a1869b229e30e4048437b8b52031427e831f072e0e54275856686bf07f4195c0c502961fc40a842eb807a178406285a909fa0c7c23c847f0d6e00f42d480c509fa0c7c23c847f0bc2185c062803d072216a427e831f09de07f42c285e306922a7c126830683fb00f42f080c50b5213f418f847908fe000c03686130dbe000c01e85a9018a13f418f847900de07f423f85e10c2601b41a380490b0a14c419580e308b60e440ee867306ee1a1c342831b05d60d7c0be8565012102ce2c580b286bf0ddc07188010bc2102c0ca811102ce1c5c2708ba30b7208dc1af837b07fa106a11bc2370486213220dc35f06f6157c2c5841b0a5a1f743df458586561784062803d072216a427e831f08f2102c001858500de16ce336803d0b5203142f085470c9a0da40b484d92565161601e832b0bc203141c885a909fa0c7c23c840b08fe116c1ee85e3032a064c33986130c2e30e4358864d03de2a7c048827709c20fd41c7822f02fa1b143664531807a03142d484fd063e11e423f819703261bdc147432b807a16a406284fd063e11e41958391071e05fc3f6847f070d143e31f87ad113113ae27e84bf87ea0c7a1d3c88d159a21a21bec03d0b5217840bc88cd18024952195c03d0b52031427e831f07221784168809102f22334600869b0a960fac68a42d1832a0dcc11241dd807a16a40628195032e039c651836f102a07741c884fd063e1204112809083bb00f40738197032a0dbc16082db038719442fa411791d62be41d3403d822e03142c2831f09ca064c339880701a200f42438cbd0936125ca1886af0946141490086551926113c34781c303ba2704298903c83bb065c0c9828f03ba270c4a2897316b20cac350880e83bb065c0c9828f13ca203440787d712d212fc25e93430b6616445e486a51359070e0c9888510fe22041e3903c807b00f43f2837703860df42c28117018a0c7c2df865917fa453c272865d03ba221444582d10a1e4e9443f8003003e0104043888108be13aa287c503110609bc32387d883bb00f41bb81c30ce60df42c28117018a0c7c40385bf0cb22ff40ee850f07ee0df408b80c50b0a0c7c0e1880701a219cc01e914f0b7e0ddc32c8bfd03ba143c38a826f0c8e17840c98d730f8a18fc061814d0296283c19e87c100c21a6404391a48f8b0b3c27280fd23e6205c330826f0c8e1f644db4715859e139406283f72382156c1cb8253029a18fc07e86fb0e5646042b4c9b71162218c48985690e2907761678377018a0c7c2df865917fa453c06884e50006140c2fa939b003e010456781dd01fe021c0a5831b23e6306440b86611059197601e87e506ee070c1be8585022e031418f88070b7e19645fe80d109ca1f1440485030cba252c43b893d05ae493c413c01f004e008c470884f04a6470232ec117018a161418f8503007a0ddc0e1867306fa201c2df865917fa453c06884e5032e064c1448a5906460d0c1a285f50006470400f8041010e20b432e8827101e2234350c9690d4120b64e089ab131a22c45b589da904f197416b91f490131f9c4a147c5893a0df401e8585022e031418f81c30fca16fc3f383770cb22ff428786470f8916fe1bb850d0c9e16fa403c1c30b0a00f45fc817b06de196a2bac9571236188c4b341c38b0a00f42ba8167022e070c22b8575022e03142c28ba48aeb045c0628585063e2aac2ba47e7832e064c14782890d5a190a2bac195032e0df401e87e7100e05b416081170aea196a36bc89b1202254c4ac885108da03042b480230dad201e0e18585022e11442a68c6a8fdf21a4437804b10851f9e01e86c50386045c0628585063e1f9c4668a870fdd1f9e08b80c50b0a0c7c4038509007a1b141bb837d032a065c3f3480183122002403c03d0d8a070c1ec87ef02ce065401e8377032e0df416081170ae920060c388428fdf161408b84568387045c1be803d032a065c0e1816d02ce0b042ba87ee8fe30d2c24847ef807a070c0b68cef0d8a1b743588003022e03142c2831f06fa178418d87ed243a447431a86168fdb093c12280908fcf059c3c3c2c10cb107d61188a968387045c0628585063e00f43f288cd038603843c341c3807a1f944668cef0222045c0628585063e13941be8195032e064c33980ed0c9e) (q (ReplayFast.packedGroup 6 0xf42d480c50c9a13340c2831e81fb1784056803d0b52031434d80fd063e0094241848106be0e7c1bdc66d0bdd0d7e241848104a617ca195c0b7016a094c29e40fd814e00f42f0869b0b52133460040ad814e00f42d485e102fa453c1b4869a814f009401e80ad01fa0cac053837b00c20d7a1bdc03d03ba00940438085015a03f4195850109fa1b6c05386870d0a16a41bb887507ae000c27f84fb09ca031433985ef0bea012c306939b0c8e01cc1ca86bd029a04440b3837d02760dec44188710ffd0dee32385e1081e061c248837b132912460cb8aff1e6a03d40618d9b1b2e3654219894086f726844d98789136d04ee14f8aff128609744b840a7807a02b427f850109fa0cac36d93a5032e064c01e80ad09f613fc321828f014e16a407e837710ea13940628673072a0b0c1bd8167029a0c5c09d8bc909cd0dee01e80ad09fe14040c9819709f6190c14785a901fa0ddc43a84e50ce62fe42488330814f00f405684fb09fe190c012832b014e14042d480fd06ee21d4272867300be02fc1bd831b066311bc2758331065e22ca275c19309cf2d742b7437b807a02b428084ff065613f436d834d872a4e92195c03d0b5202b407e837710ea13f428084ff09f613942ea8025010e077406285e103260dec321832b234e506c12794211652007c1a086990a1e17bc237860f08162ac4266855102221e3c3518a5511350cae01e80ad09f613fc1bd864301fa009404380c50bc2065c0c984e7051e0cac1a6868f081e507430c44e7807a02b42d4800301fa0ddc1bd8501004a03142f0861504ae27e418d81df0a79106e0c98efe874f064c1a4941a86fb21e40c3879286f700f405680fd06560d7e27384cd17f103f601e80ad09fe077432b40ad804a00f42d480c5063e120424180ad015603f219bc64d0bdd07f618d839f0fe204c2012c337007a16a406280250a020c7c07181fd0bde0c1c23a83d70aca138c048837c866f00f401280e313e50b3e4c589b507622662164c84f14562522025d3572749009601281fd007a16a4062804b0d8a0cac32692d905920c7c2d483770baa17d426684c90aca05fc9378090859318cc2f7404b804a283c01281fd0922012a09fc4fb027d012e0018041007a03140ca85e10326053456b8397072a012a012c1fd00060094036806b0c1e092e346824a84ab19b439740bf832e064c321828e804b065c0c98025017e0a3a09fc493094d02fe01281fd0006010409f8197032602fc17285f4817f00f405f802504aa07f40018041027e178434a86990be6193432185df0dfe11d423d840a84ab065c52b424b8006095204fc1950326027a012c0250496000c0fe8255808203f60ca81930bde027e3369452804b02fc01e85a9018a178401284fb063e11d423d840b09521bfc258809f0c8a1ab43a1869b09b22fe204fc03d0bc216a406284fb063e11ec23a840b0dfe18ec3268692804b278c04f81ef0bc2064c012836906ee1a5430582591c1d009605f803d0b5203140be8025063e11d42a08090804b02fc01e85a902f6034404f81ef004a07740fe86d709fe143c1648b9301fa1cac8c081ef0ad214b40ca81930a61092e05f81fd007a16a4062838f02fa0b3c12a824b01220cce23a8305863e0bae27f85f4859f02fc1cb8743007a16a41c7817b073a027c0f781fd0bc2185c01e80c50bc2055c27f864d063e1a6c26c841d0ae5055e00180412749027e0fe8157013e093412885f28477031418f84710b1e17bc37b82ea82af07f401e85a902b6065c0c9828f02ad056e01e80c50bc21aa44f191a30c2a13ec67b4157859e04f633393ac813f07f40018041007a178c0ca85e103262a7c59483950d62012e0f086950c9a17d2012c0bf03fa000c020880103ba00f42d485e3032a064c339887910fe210c434804b10de027c43b82c5065e009454f8b29072a1ac443d81e1111a0d4443686d10fd208fc9344025845e0934122825110da2bf40128888813f064c1a08a59040d012e43f884308da21a400180411002012c04f813f10da2e74163813c827f06540c982e114b2078204fc84310d2012c11d81ef10fe11b40018041100221dc1828b9d10da04fc8e0838d072a19b40be8743111601d443d86d3013e1be42e8413f832e0e5c123874310e221ec12e8e22817f07f4001804103ba06540c9815b0cda04fc05f8879108621a443b82c5065e055c0258305173a21b42f481e1048e222443983590e59055e0fe815702b502fe0fe815b027e00f40ee80bf02af055c36e866705d719b40018041059e183439742cf800601040c989050c5e35ca0abc64d007904fe01e819703260b9432686dc817f16a406284ff063e116c33680030082200405f893d1272226442788270592012c09ecb9702ad02fe33681110006010409e80bf1142012c42a40bf8b52031427f831f03de0964238847b065a0b3c22d880109d613dc05f802300960cdc20d88a5115e0a6c326876f116902fe1968111108a218442c80bf0daa14b437e812910be158c2c59199027d04f619682cf000601040ca819305d613ac18280270046212442281e1017e08bc09e430583263402175c32d059e06544a988a110aa02fc11d813d976e14b46ec829b0279056e08881fd000601040ee85e3032a19cc175837b02b64e6c12a839505c22a7c1828333131a21fc4a988a110aa) (ReplayFast.packedGroup 6 0x1340cb8317071a0e3c57384fd012a12cc06285e1029a050c2088479091612c418f86810cf2093c05880b9007203a4031c50f00c5093e7438ecb171e3b420a1c095000601cc5098101816209646e74063832e3ccc0ca8f191e4e3b9c3b18e62809b009401e80c50bc2065c0c9804d0202093c031805f02860e4427e8481063e16742d380a70d3604b43068349062e1bdc1c68367233a025413b80b900720dec06284b0865f22fc4ab807d12350b560cb82d482870134080832f014a02bc02f803d018a065c0c981430be617bc01b84ff063e16942d380a7066e09dc17286a909620dee2878f0882870134080832f014a02bc031803d018a1834053831f09fe17d40ef83370a8e050c2648a84828700f40268101065e02bc06280a7063e140427d84ff00be02fc23784e5003e018c0248025028630c41b5865685ab3af40ae8922828702fc2878ab11792050c43f88a105aa26120a1ca6502861cec39f913b23720dec4678927134225c403e8599022630521bdc3b106f50cbe197837d0ab608341c6854086fb0134080832f066e02a401e80c50be617d430684ff014e0c7a19bc195044d0cbe0808337009a040402f80630092009401e80c50ce60e0c04a85a5063e13fc2fa850109f613fc27281950ab62e34106850f0c1a2ac4237832f131a1f8c4c7432f9562299419781430ade1cfc1d891b906f72d644cd43559242247c1d88926866f1d1412a420d86f6156a080c04d004a00f40628003041a17542e284fb09fe140427e80410202082404685f50bde012c2ad860f0c8e0e5416d806d029a03a496c927f08aa47dc05884f11daa057419b8355042a0a7c3ff895886ab06545f393e913ee3a8219bc1951a3e085468e4101807a083427e80030a02010427f84fb032a17d42ad8b8d0bde0e343068541126a213448f892710e624640118100841b00940ca819306fa083410485eb011a0b267468237842a3a2a106c03d066e18340628355072217bc0c985f30ca219b4326855b003e169418f847108b6065c17281bf085a013402484b3032a17841068ab7044e090434d8075089a14441648bbb046e279c9b59013074e403a11bc197032640dc81583a7203d0836498884d124208dc5878a690cc50576106815c86fb00f419b860d018a0d541c885ef032617cc328866d0c9a000c02685a5063e11c40368547032e0b942168049004a17841be80750706110c1648bbb04122adc34d8511032e064c821902520620e9e12e916086fb00940628195044e0de41898ad686ab00940ca808f044e02c419b860d06aa11aa1afc1931d2d0d5619b860d007a03142d3831f06aa18442424355818a178401e83370d0a1a042d3831f0d0e00940ca808f044e02c4306804d00920fd41af865306a90d7e01e855b0c9a17c21aac3eb07ea0f740ca866d060e2e342dc8a2b032e213c5d486fd1d790cde06280a7063e18cc053833700990d4e2f08693181a1a5219bc5e10bb2184a0fec03d09fa07f219ac471049906b6264831e814f00f42f0859d17290136053804d0c2207f40d6804d0c22183c01e85e1164e0c9619b869484ab09542f741fd807a03142f0847909162e5418f40a7809a183c053803c809b064c012803d018a1784026860d04a21a7c594942107160d048ae86990d2a2bb40fe848327ba0c7c2ef80950a02143c32991f701d213142bf844e859b065c77c8f330c963b9a0fec5e10d324574012803d018a02340fe840b0b1e093618f823b8992115a0fec025025600f40628551018a13140a7c633063d01360c98025007a17843098c39074e023402685a50b4e09dc74b80b18a2e232c42c80771245013601e80c5009a0c7c053c4ff09fa17ba026c193032e1bdc2f185e10c260d2454f8c5d049a08bc1c7802518720e9c04681ef018a116c2ea80a713be053c05881fd009a0cac1a9823b108e2134430884f03060d542f586d5064908ee0128517031208ec1aa8077112e2464498832f059a1cb211dc025007a031433988d5117a232c36a839104760cd48f788be86a70df40c4835f11aa22ec45e86d50bd60d4c192c2cd064a45f21bec847022621121afc11315250cae460885300ee2472026c1930bc2184c1a480c5029e0e3c0cb89df074e0cac6e08e8f1d1a0bf444e8853009a25b2195c1931cf107f645b884911be23a447a88e111ca224c03b8325022615b402686d88163000c57140ad8bd6248a053c1930dee178c2f0861306922a7c1268c39007a031405385f3072209dc3ef40a7804a1a1c3428132804b00f406280030bc216a401280a7015a4f7407e847d016207761d38612816317840128003018a00f42d480a7015a03f423e93dd0c2d02b605380ad22ea009401e85a9018a000c195831f08fa02c4039812502fa453c1c58696816317840fe8025007a16a4062832b063e11f420584810906029c0588c690b6617ba058c02503fa00f42d480c506560c7c24083d7016202b40ee854b09c605a41af86850692195c336831a86bf00f419585a9004a031418f848109060cdc36e432b807a077405384ff0656233432b432b899a00f20fec0a7004a00f42d480c508ee0c7c0fe8c690996115a0fec03d0b5200940538477015a153422a40fd863e140419540ad814e03f40128377007a28dc05685a9018a000c1af874504ae14f40ef81fc86bf03f405388cd004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115494a81010f0640f44d08461209d040648c81fd020103ee32880c5027e03ec07ec48b0f3103ee001807302561e4432884b3018a065c2878157063e13f42fa81bf2382007c02080fd00ea025421680fb0992131435e8b090836279c10a8113859a3d2a07dc4e50006034420d846910e203ec394913b04ae22ec08988c284af166c0b241578bc2000c039818504b10396031803d0ca2009406285e10716509426f80e5099a136418f8325067e0d2c34d812b0aa2055c12b432580c60e2c01e942509be0314266831f09b2039432885e10d261a541868551064a055e23e847902ad0c96031803d284a137c06284cd063e039432885e104af102c1c8847702ad052e01e85e1032e064c62e82d908460a2c32983450d29018e026803d0006178403185a50296095c037807308ee0c9422a8c4b081a00f42d280c5029a283c1c5841f06a50c9601e80630b4a0314001804d0296095c0378477063e140427f83910db60d340318003009a052c12b806f007a031423b8073029a312c0ef42c9832a0224113425984b2379a12bc257018a00f40318391029616940268025032e064c164831f09f61404074828f0a1e379c1928a6106620ec40288904866329544aa432594ca2282164c5e105910bae19980c5072217ca165c1950326091c0f0838d0449095e0a5804d0bc2095a164c4750c2d0b0e8128213202d095e6638618847b010c29e847717e108be27f8ba683f30e442fa41df8b4a0c7c264844e8297018c062802508e2077c0fc814b0856101c63d41f983be00f403185a5018a11c418f850109fe0e44001806100824e940128195071a0e7452f81f883bf009401e80630b4a0314238831f0a0213fc27d84e5000601340cb81930ce60a3c0ef812b24fe04b4344840708aa10ac90e8331073d077e01e80c500c60e442d28471063e009428080e905d613ec0cb8193051e143c0ef842b0b9615fa0efc03d0b4a0314238831f09fe13ec1c8804d000617840cb806b03be0e341ca83170bde182c2128699089e0e9488241f9807a16942128cec83bf11c49cd80a50bde33b4529860b1845018e0268025007a03140ca85e100c6089c124808f06ce0dd40a18185049e0c7a0c2c48303f1044e0f188b8820324ec4a088bd11fe166419381e314e9018e012809500c6064c74c409f832a064c1648e9680c7018c6778025012a00f406280b1013e0b541eb8bcb06ad027e012832f032e064c04f825d0225027e012832f0162018c04a804d013e22ec491891d06b6095c0ef818502020b0c1628ae703f9077e02688fd045e08e411e839f11be24c40ef874484af0094491891d016233bc01e80c5032610e421b8257014e0d5c1eb903684af0094058809503261a1c13b8745252a40f20c2c8fd032e064c1968113851e07f2080c025117616640c1803d018a19cc77a89370b4e1a1c347864d06ae24d44968933123e1b442b0845f09ea1e5a04fc025065e018c0268195032617ac1ac809f020222e41188185022622da0c2c04d004a22e40588253073e0b0c33682e705c2235c43581fd0da6061c27c832d241646e45ac41018bd6009419780b100c6025403e810104ae0e7c33685f103be061405c42578bd602c40ca819304a623ac089c1ab202d040601281950e8a095c1cf866d03be17d44758039035603a444080d31f09027e08988c080c7009404a803d018a04040a18063013e02c419784830e8a4f741ab831f251e0f5c27d84ff05aa17d40ef87e703fa0974460891d022701f44b7409f804a02540cb81931d1e04040128095018a3b5404f82cb1176246c12e8919064a39f408991d1112d0c960c982fd1cf10b2e0ca8eb705fa085473d409f923a027c10a8eb6813f06540c98e8a80c704040128095009a018c04f865706fa0dec76a832505962424491895703c609749b5894103560b84475437d804a025402685e1032e3afc0ae8e7f064a22ec08c892d0d0a18521bdc10100c6027c0128095009a065c0c9835f064a0b2c48489231196255c0f1825d1cfa2504089828b06862292165d18706f623544e9891112c224c40c1859906b60b2c193823103c60e249b5874d053e05921bdc1970326188448d825d051e2462192c979123a18844b7409f804a025401e864d04ee3b52031c1010286009401e80c501620d5c031809f0cda19341bc85f304a60c6a04fc0c5007a04040a1802501620d5c2f74063818a00f40808143004a02c41ab85e100c60d141924063872a0e5c062803d0202050c01280b106ae0f5c19780950bc207f42f784ff0c9a027c18f869504ee1a6c2f9847d027e0d2c01b840b01d20b5412e806286af13f4240831e828700f42f0859d26d10406012804d0bc2040430b809500060d5c03993dd016209646e84101820200f40a185a7014e182c13b41438202050c0128095007a03141bd831f09fe14040748657007a13f41eb84fb0a0213fc0cb836b0d0e0c5c2628339067a143c584846f08c21e0c4d0437b88f609dc32693b8828700f42f0840b081e1a3c127827708f6444a080c03d0bc204040a1840f0d1e093c20e9112849f13fc32b4143820210440a18025007a12cc04a83d71daa064c81d911f208507f648c894100fa22f2080c025012a013400185e10c2e0d5c03993dd0201018e115806282870134012824f072e0cfc19e81fd0285093e01e82ed004a) (ReplayFast.packedGroup 6 0x65c0c981e30946125c27f86470c860d14144860b05c217ca0f1c6af07ae065c01285e1081e14ec349817b09b617540ae8003032a064c14784c5092e4d0c282825d03c6205432a837105820b6c02291e50f2a35ca0f1c7c312ad05ee35783d7004a065c148896b12de05ec34c83c7098a25ca0bdc5d5094614ba0aec24102ba05ec34780c5004a09041048ceb0aa61a5c0f18469092e083e28292c283c705ec34780c5004a09041048ceb0aa6125c34b85e1148a065c148840b01221a6c107847d12d625bc4b9831f078e128c34c417b848208243478697004a03140ca8197032616742a9849304be101c0f18095012211f42458491098e05ec1c5838d27c20a2435841e382ba0902072c0e50412078c43886bd92e2030c49d425f8d2e1a3c06280250b3a154c249824104be14ba358c50f1e3e3c4410a8f3284bf17845e3815c84831a5c2f0825f0482102c35884ff0b711ac6347825f0d2e1784120840b0d624ee488946b18d1e097c06280250b3a13142a94241804a065c148869b0d1e097c062859d0aa6124c48e8697048214ba12fc025032e0a4434d891d0d1e1a5c06286b104be167c12085530d6f50d418f425f804a065c148869b0d6e25fc358819312de097c2f389790c3a40c212fc69b004a065c148896f12e61a3c358825f032625ac1e3902a8d6f1a3c3588025032e0a4434d891d0d2e03142f085a125d2154c20584970a0a15ba358c025032e0a4434d891d0d1e19542d08aa88d5b0924352c36d0cb50b2600185f505960b2402045518bc211cc2a846a1924624ac1e3891e8d1f00940cb82910d1e1a6c4ba468f832e1a3c34b869103261a847df46a387b22f5c96146a1832e064c293902e8d23178434843ef818a0fba34fc025018a167c2aa46978d2e009406285550b4216740cb8193260640ca33bc96f135e19dc4d6469b804a065c0c9858120391a660c9903c8d2f1a3c01281970522064c7df901d168640b2349d431098e0814075468f8326065c01290348d1346248ed4687963247e45bf468582d60c7a297c52f0a7612621f4c36707d20c7233cc36b0d95119623292b68cc70c041314469888611a232ec65d0436085c82c465d9d460854758463f97ce086c544463789060242317c68b0aa912ae2e185c50955184690a8ed0831f063c0784495a5ae04c21d1c3a30929183e18f84ff286918269f3817a810b021494145e3852a4f4a26dc4db21164b1c7ef44db8bc6136c18190bc8bc73fac17f8ffa8bb3021c02045d1853e1b9226dc30105fa427a0d6c4db035916fe2fd85d3081516e62fd8421083a444c34045b3804a280a2ccc20919751636265831e8b1723340a143efa3160fbc1ec45858e0a337a2bfc013001e33f22b9c013002a378a2b7c421083a0c7a2b6c2ff0ec515ae0078d6e83cf079c18d44dd87ae0f6c26e8bf487df0fbc18f4459814a11622b4c09913e1159e1419308843b188c10e45638012068c0d281ef04de32b22b0d02d1f8641043258f708aa32a04281831e8a8f06cc2168209163114f60c0849a8a6316849818ac28a5b0c5441b8c4b0a9a349c098451789662cc227cd16b237a474a277c49904d6502c09844eb8436289496444e7802e49f2264c5a901c605ea248c5012225122e23e911282c716640b142ab855633ca23fc213140d11be8b9869904d60d1416c831a88d710e43d1446988960c7a233c4a3098a125206eca1101b911863ea92a688bf31a40bc85ad07b5109e17392a4883f107c8658529217d107e29285272189106e21686288773004437543a7977a46fa1d2c295187d0e7690b871f27a10e1624e89e30ffd060633393030cb20dc40c0437d8b5a08121bdd3cd01e10d760ab81d903aa0c6a1abc5030c110d4e15f80f0869b199c8bc85f508fe0fe210ec36104390cce0c38384866350144f142d5845a0b5203fc00b00fd095e1b18256864b0eb44ec42cd86de314a161c35d18ad09662cf93f0841f140c5fb41fd9392329202ac055193107e6333941482b719642d3865682af0a1c35a87508297206c0d741438cb6195c5958d150b5204fe27f831e823f0bf408f81ec822f06541b38a3c809b0a24323403d8bd606540c982c2804b009401e804d0b3a33ea080c6a9230503f617e8b40809b0094026815a81cb23fc43780c31215029e0ca83670e81018e2388616804b00f406280630ca2039416d80fd004a029c18f84fd0be9009607e80e5073a06541c6822500c60b7416d8395007a194c0a58651009a009425980c50bc2040408b85f507ba0e441ab809508160ee494a8ac30cf2467c09f81fd0f06249c467807d134104fe0c98e97027e119c81e878322f504fe4a086231231045e0ca8225009a009401e80c5000617840cb8117012a0ee405b91e50a7a01842458a010285045e06281f88203039403182db007a19443f0802501ca0e740ca838d044a023403182db05ba000c01f80fd072a00f43298651018a065c33985f5072213f4058831f0b3a050c18b8111022e040404f8bc08203064c68d40fd81ca018c16d803d0ca20c1a07dc42700dd039601e80630ca6194402680c5032a065c072881509be133418f85e10c6e083a072c0e5018a1784031831b06ca1a5434d814306da0d3c0a5803d0ca201340128003032619cc3c880fb0d2e0544088854d01fa185c037848306ae1e6c2fa91c1014a)) (q (ReplayFast.packedGroup 6 0x9641a2457582ee01e4062856f063e140428583d908ad05de0ae807d05fa01e40128197052203140ca85c50b4a167c660897312ea089c48e8177091212a44b84177832a18fc308407d80f205dc34f807c88bf031418f84510a02142c1ec417782ba00940c992f900f205dc2b7845f26d600940cb8291032a25d4113891d0aea149c5f290b08aeb065431f90a888bf167c22f456f804a03142f085c70aa632220bbc079004a065c14880c52862330418f847308e205dc245c96b068b0ecc4b6417782ba00940c992f880fb057401281970522064c97c9029204214a44ba407982ba00940c9807925f201f2089c1931f7901f60c98fbd03c601e603c85e10226102c207807d083a117a03ec025032e0a4403c896f02261784205840f066e24740bb83db0a220574001853b0b42168c4bf8537118601f41a280d11761117e01280c50aa650c418f41778a0216e2089c337004a065c14880030226230c4b7891d00fa027a0a6c1950cba3b2a08cc91d042a15ba089c0790a5e044c08c845f02ee0dbc2c5411980f2453c07180e10cb5044e24580e3093501e601281970522000c0ca811300f204642678337029a25bc461891d0a6e14bc4ba93f30ade42c485185291fc915be01281970522084c7438ecb16863b5a297c025018a168c2aa414d8226053419744cfa29e1096075865301d105360ae8025099e4dac2b78301214e3ae45f28424823301e4089815d02a603ac074852f0ca60cdc0a6832f099e0464180856f9fc239f42f5842482334dac0128fe917ca046449644cf82ba00940ca82fd05fe400c7ed8e89042a109621b8922865f0574012857505fa0bfc804414d804a065c148896f123a14dc03e8e871d963b5c5a18eb480f3044c0128197052203140018195084a122c03c887d12de230c0a689750aaa14bc267897301aa0cdc48e807d220d088e7368f8d086a3e3a0a6c025032e0a442458003118625bc0a6891d00fa088c75c8e7d0a523ac2111c025032e0a444b7848b0006230c0a6891d00fa1444111856f12a2034c1978583968639ca2b7c025032e0a444b7848b0006230c48e807d0936194c2ff8537157a2d0c765422392de247403e8025032a3aac10a8ed6829b144401281970522122c00188c3018a0654111855712a2034c0a6832f9ec239a421a85ff1ebd05362c1814d113902b60128f8f1eb614a47cb4079884a122c089815d004a065c0568511080e0cbc2ab807926d60a7c4ab88bf02323f842b78e7c80f3144424d849909f6057401280c5032a065c17e82ff20063a247ed829f12ae22fc1fe843500f2255426d885108fa2e1a2abc195032e155a197c51102ba00940ca8197065e0bf417f90031d123f6c109856f12450cbe20385110936122c0ae936b053e1a3c180867b1cfa0cbc32989370bd63f92347c511091600940cb90a71d723fa408c88cb0adf17fc21a84da880f0574012840705fa0c047cb440782ba00947ad82ff1ecd02b6212848b0226065c2038ab9015a14bc4d288d3066e01f4496452f804a031465a40ad832e2ae40ae8025032a0f6c26d82270a5e10e4056452f804a3edc17f8f92880f1094245811302ba00940628195032e14bc2aa84cf0b3a136c2b7936b080e205496584630aea2f9410d83011cf915d60ae80251fca0c04858446388c624aa2b7c4250916044c0ae8025032a065c17e82ff20063a247ed8213086a101c4918557902a4b2a297c4250916044c0ae8195032e126c4d2888711a6034c4af88150ca617fc96589cf125a01f43118abd05fa3ad2245cabf18d2126a212c113004a155c09d848b08be31a40bb836f06e614bc0f182a5110e257c4de80d7084914be09d80250aae065c148800312ea21f44b98951123a0a9406b821309e1122e09d80250aae05740cb82910006122c4ba88c3054a124425385290a4e3e9c2b68ec8894f129c2928ed302aa3eca253cecf02aa3eb2248c025032e0a442ab8975054a04ec0ae84911ece1d8c744449189223a142b68f628923148c7b087631d050a9601282a50d663fa2152c2a5004a2b52245c0250aae05740f1848b0602429c8568f971d7214940aa88d28917078c09d80250aae05740ca819714fa3fa47ad8fe11cfa148c14f89a511a6257c03e881515d5078e0128580827700942ab815d032e0a440ca931b26d625d417e92fc8227009406285e1081e078c2a98b230b42196c09d80250bc2078c591840f018a154c2d180eb07b616842e28511081605740ca81970326205432a92cb0cda179ca12827707160d1405893e10302044a212c025032e0a442128ee31246247426d8439157110960ae8025032e0a441a28fb71f260bfc109891c8227129c145850f0225097e0ae8025032a421c9b58fd720e241fc7c282ff16ad04ee2f0840b000604ec020840f018a00940f185530b8e097c1298425016d101e5b4829f0a56296a09dc25f004a17840f18b23081e03142a985a301d60f6c2d085c50b8e1444205815d032e0a440ca819318ea4dec058834504ee17a4025939b0f320b6c32289e10aea12a409d4345804a06547618ed71da239d475a8ea705fe290212fc003008a097c3a285f284bf000c02280250bc2078c591840f018a154c2d180eb0f2a00942f0840f018a154c2d18195032e089c0588cb2848309dc0588d2883c71784207840b0a7615bc2f086af0816) (q (ReplayFast.packedGroup 6 0x1dc062849701b2126c29d8077018a17840a6407d81a201e403b80c50bc201f405580c1028605362058b0108fa05ec18f414380f201f40608497004a01dc06280d9841e11a2060c07700f200940cb82910156178406281950aa615bc207831f2586141433493e912e102ae2f0844b081e168c2d086ad19d501f60128197052201e44b98077018a000c09d8a0d093615542978ceb1186092406c836d12a101e60ae8025032e0a4406280030bc201e448e807d0b8a16942ce85a90d02230c124838d06da254405580d101a60a7c43d9437027502ae0128197052201f42ce89750b8a17840628681032a02ac09d84d31eb23e242948f80815700940cb829100fa169c4bf807700ea000c2d488c304ae1d3441f874b0f8e1d248dc85a500f22474124896f015618744bc836d12a21b3c1b181830b3a25d42c3815d052e1afc33a897d0c1625b432f845d07fa157c4bd843b180a179c1ef896a815700940cb829100f2247403e85a50b5209241b689510b4e25fc00188c306c616744ba85c50bc20314340858700ee01d40ae81950d864fcc41f829f0e9a095a03ec025032e0a4403c891d00ee031403e831f0182120c24080ab02330b2c2f940c1804a065c14880c112de01e448e8aa912fe01dc03a80031602023c42981730aca038c2a088e510fa04564bc80210c3a309a060c0c500fa0c7c22d8025032e0a4403c891d155225fc367807700ea000c234839108ee11d4238857b0aaa25ac429897912da230c4ba81890486157c2cd80c110f604548d4881109ea1c444bd913b0cda095c068822a822b17840c981768183062427b80230b821c64525407d804a065c1488079123a2aa41278025032e0a4403c891d06da281403e824880f301e403b8209140a0254089807d071a0e2c01281970522000c280887d09fe25ec16b84fb12e2230c0c185a50ca625fc1b086cf011a0e0c06285e1032613140ef8553081a25d49f091670aba22744818289022a030419481f480fb13fc0628391032a065c26680d5058101e61048077004a065c14880c500fa21ec2808079022616a4264831f06ee050a089c0c5012a0e0c2d2831e80f300940cb829100fa21ec4a8820900ee057414f81ab00f2239407182e70c5a023203ec025032e0a441048077018a064c079807d179e133418f81190aaa25d426c93f680fb00940cb829112a20574062800300fa034c14f88c317f216a40898c81028700940cb829112fe082403b80c5032a04642aa897527e614dc30f896f08ea25e208cc5e1178e110c23e809082272fe403b85e1027629140a1407d832a064c7b48079832613cc10a8f6a80ef044c0128197052201e4062807d072225ac2d280770bc20cd4206896d0aa6124c1d88970822701f425981e300ee01e4216815d004a03140cb840702260bf40a68179053e2c5426d84410359044e0c98fbd03c6046203ec1e300fa01e40ca81130b5a089c0aa840704da118c0a681191cf905560ca807900ee044c1138447198216b40f1807d004a065c14882cd123a13c42f5825f04263e4a089c07700f200940cb829106561a4424b82590aa2122c03b80790656125c2a88003004a1a4412c807d040a078c203832f0aae118c08988c90766231a089c14d004a078c203815d02260c040aa8eb8829b057401282fd02990b3600182cd10f90cae03c832b00ee15bc22b437d8a0a19a457f8970868b19ac32c432f96d214ac442432b80f2009406286a284db065411381e300fa101c19785eb08c5078e03e807903c601dc13684d90add09b603c85a5018a05f6266831e81ab0b6c2fa4077832a089c03b40ada50a0c7a03bc07d00f2031403b80d5027602b40be81e386fa03aa0bec5a50b1a114206ac079004a03146608a0d19721142056c07700f202b42d28454815b00940cb829100f201f403b817d015a0cac34f8a0d03c60a9444389bd01aa09b42d688d28657000c43e826d0b4a16b4166c97301aa230a136c0c508a206b432a8bd707b102b603c869f004a065c1488407123a25d405682131ce639a42948e7682fb01dc03c869f00fa00940cb8291018a000c190914f099e326c9008499027605f420388c3123a25d424882a5094e084c2c1417d80f21a7c06280770642326c900849902760574012819705220a7c0be865312a2257c0f182a482fb01e42d583ee80ef01e434f822d0bfe01da0a6c26d02f104669b58079085a05740128301065e101c2758eb880ef05f403e807908ee000c23980410d3e0574012819705220464152807712ea221c4c4885f00462e8208cc13b02fa01e4238847508ee1a7c0128197052205341668118829b01e434f815d004a065c14882fd12f225d40a6896c82fb01f403c8477000611cc02084750b8e06540c9817d071a0e3ca29407d80fa0cdc089807d004a0cac2c08025032e0a440ca891d042617ac7eb432b80fa05740128197052206547448e7b05fe247410a8e86859b00942c0807780f21a7c73e82a511a624b403b885e84db0bfc1098e8882f30574012819525fa4daa0bbc049187101f60128197052201f40ae82fd068a01e434f897502ee117c23b847512f211c44b68179029b214c0128195044e2474195814d082a14a41368eaa82f301e40bb834502f20b340718cc504590d160ae807d05fa00940cb829100f203140bb857528620c7c239896b0d22) (ReplayFast.packedGroup 6 0x196a05dc5f308ea012c1ec80a100ea115a05cc65b119a0cba045c04b004a03140ca819708ee02e41c78397102a0c642ac807580ee167c2d68132809703142d2804b060a2ecc025d43b00ea012c00185a500ee00940628195032e064c045831f08ea11c423b804118ea08342f7806f0cda470c1c7839702fe0c6405540ad81ca21c449380c31231008e48f887300462132045c5d50096169411d40758096169406286510bde11d4126404b80ee000c0ca81970326012c40a8651014204ec03a82db03c250942ec86db015901d60e1804b8b4a0314001808b047a022c02582090b4a01dc01280c5000601d403e85e9063e195c2808ce90bb21b6c64e80ad871602ae94e813280eb169406280ad011601d400185d508ee042c020408b80ea169406285e1011613fc18f847508e2146c2f9408ba74a01d6336838d004a044a025c0250116247c0258075015621cc05d80ff01a60e34336811399d2195a07fc5a5018a0baa069c025032a065c0c991c3071e0e5c1298319109a24740118b891af102ee0ca819703262054328935d0be902860ba8365284901d6045891f00ea01dc0888003032a065c00f80a10bb2011443988bb09ee02ec48d814d06ca0b6c16040bb86b6034c4148c108143169406280030a020c7c23b81188097012c2d284b3085a031400189e7037e08f4259842d0096279c0df8b150116247c2d280c5015621cc05084770609028601384f7030e0b1c03a8077004a065c046884d02da11b411f80a10e26282c15180ff053e0a846cf8d8717560e2419182f506322472045c04b0b4a12cc2168025018a4ba40458b1513ce0a540df822f0cad022e04585110112012c259842d00ee00940ca819726d6055405580bb0f2a35e45c491611afa15248a98d7e817706540c98247059219b40f040aba7fe0452025c0ab02aa012c055808b022617845228089032a02ec08a8d7b05961e52089c51126d616942168025018a06540cb854f0226418c83a932d20d9044e261844c8117022c03b815d026502ae02580c5123e044c05d891b022a21cc05581951efe35ec06980231176021c42641158b4a009428082e9231a0e34969411380964dac01280c5032a065c08985010252113448e8b9120c5044e0258003032a064c2ec86db0706044c80884fb018a1784522842b06a9012e08a804b00ea169403b8111004a000c0aa891d123e04a443985d909ee044c45d84ff12660b5c33c8143126d05d6012819702e904a603a85a500ee044401280c50006065c280831f022611d4238847702da04a409189310086213418c892d112e0e4c17383cb064618e20aac0030112010408cd43b008504560258025032e02ec0aa8475088a11dc0bb92e90596195c17481190f2a04520bbc025032e247448f891b109a327408a82e9004621ca0bac38d072a0c620aec02501161d5a0aac0c50b4a0c7c27f80bb0096009432b92e9193a247205dc025032e19449e080bb06ca0c641ca942480970bb40258651278202ee0a68195032e2054328813b0b4a031418f84e509f602ec164891f126621cc42682d708da008c3d740bb80ee022404380bb025601841aa414d832e194409d865300ea01dc08880030bb2011402081330f1611dc2ef893310e624dc45d8b9305ae050e26b88190cc104ee2d280c50a0203669df831e80970bb406c85a500ee03140258501063e138c238813b1236254c4aa808b0266124c1d88958827704ec0cb81930285012e06c813b0b4a03140cb819300960c7c23a84770232050e14f902a8233000c02081191235012e06c813b09fe13ec02582c91235012e0258089010e21cc06988ba827700940cb8f991f1a0bfc7d2404b8006064c020804b0c8e40f208acd95053e352a06cc0c5015711140d6407780ee0574012819703264be46168b50810b0094961407d88ea18da03cc591078e0dfc3ed84c080ef01f403c8077010a02ac32d85af0d92092404a40ab80ee03040ba80d8810b00940cb829100fa25bc03c807700ea000c055897f0cb61954060836f01b2038443e813b010a06d42a08853022a239209dc025032e0a4403b807d015625fc03c897312de164403a80c5123a024429b83610d8620f43e3837f12d61204284831e815700943658aa9228501f603c8077004a031403e865b25d216ac67483770706156203ec025032e0a4403c8973000602ac06c80e110fa13b403b808b123a0dbc674897f06c2164c0438853046a16b403e8075018a4b0c5eb896b08da008c0508711066620d43eb86bf097a121c28a855312e902ae14a807d004a065c148807912e601dc03a815d018a000c4618595015633a44bf836304ae1d3441f92c30d8619b4a1280eb0a1a11a434f8a0d027625d496282a4815700940cb829100f225cc00188c30b2a01f403b8075069e0e2c1c6837106da059448e913b0e9a20fc4bf86cf12e616540c18025018a065c0c992c30d86187c4bc85e92606239414586b9046624ec5e493de80fb00940cb829100f201dc0ae819301a201f414f895101560364060869f141a4fdc4ba40d9832a065c5fc836f0caa19b416040c181b20252055c025032e0a440ae807d053e254403b80c50bc202ac060840f0aa6168c67580d986da0922060c0d1032e0094148815d00fa0a7c4a8807900ee031423492c30cda1434a12836f059902ae068802500f2)))) (q (q (ReplayFast.packedGroup 6 0x28e0458077018a028c0b5817d01d9028e045804d00ee009406281970146144409285a3063e02b43228659190a1314259850f1e523d5452a8f3523c23d32056c0c50116028c2d1831f009a321405f40a3809a01dc01280c5032e064c051828f0c86056c18f8503015a2a9c09840ada6ae2a72051c08b01460dcc0128657262e1962051c04d0c8a03140cb81930146056c18f8659190a13f428785f51cde2b8479a8ee9037e310a051c15b011601dc091804d0c8a012c0628193063e195c64288cd0122017c0568f0a80bf064c1a3805f2835022e03b8025032e022c0968133067a0c641b583650cad022e06280a30b3a0c7c266808a815b064c0cb828f015a1aaa045c193032e013405185df0c860a3c2888003018a022c2ce831f01aa0364287804b004a06542f088150bea13143c581290a9e0254020840b00c202da06cc295009612cc0128195032e3ca478d8f551e6a0bfc8f0892f1e9a17d473284c70f16025206ac0a30bbe01340c986431e16013405185df018a167418f86570c86064c0cb828f009601dc01285e10a1e049c262854f08161aac0348aa9015902d635e887a8147013407580b501aa196403b8195032e028409586550146449206ac04d016a01dc0758195032e19640508815025619540a2837106ae035418d40b581d602d432c8193032e190c24b804b00ee009406281950bc2028440a812b0caa05142d083710a9e0c6c2058061011e43ec0588e98816b01dc0758195032e1964050812b0caa4a6c051c371072a0b02045c59d186501b602580b524f60252026c04d00da03942d785a1011501b6036865701460134036810701b219542d4879a820f5094073865481b30094062839505b2191c35c40a3809a03640368077004a0314095834b0d72028c18f86550f36191c08382d9099a5092083c24f0ca9028e026808b00da028a06cc025032e0522045c077004a065c096813306960c62026c06d018a022c026831f01b201dc2d0836b0265036603b815b06ca04cc051c59d0ca9013604580c5004a0e2c35c804b00ee171402684a301b24a3c2a780a3026503660458077009a03141c581510256028e1b28c84809b0314012838b0d720e34036819703260132045c36f00da0ddc32b4087804a064c821803d207641448248ab52049021602580770bc24422036c66700d901d6025807702de023a036c077004a031435c834b067e04ac09880638b46307a025c077018a012c042807500da021c06c8063063e13fc1ec8a2308ad018e04585e108ea018a045c07500da000c043808b01b20094062860d06921ae4051831f08ee010412a40a38cd20212045c58f010e036404280c5183d021e045807500da000c06280870b4a021427f831f08ee010423a85b6811701d40368003018a021c2d2808509fe0c7c23b804108e211d40a8825500dd021e03a806d010a012c03b80c50bc203ac0b58125010e322460f408780ea01b4025807714460f641164075810a03141c8807517ad01b6042850d009601dc01280c5000617840cb80870b4a038c18f847508e211dc045806d0256163c30b833f0225022e06280850a1a021c2d2831f08e211d42f0808b068e185a045c085018a143404385a5063e11c423a85e10326185c045868d040d022e06280850a1a021c2d2831f08ea11c4045847708b619b4024810f003e046416782430c6229a40514087810a14340628107063e01d603a8087067a0362083c107010a143401280c5032e064c2c7808b06960b9424b93150d71046642a885b0762215a083c003020e11dc021847108ea17840c9806d0b1e185c1a4941e820f2d5404240d9809601dc0b5859f0259022e2388475010a00942f0858f0c764f2a043c04b00ee00940cb816b00ea03c41b28318810b041c06c804b010a0fc42e285d500ee04ec02580d9099a03aa042c0850232022c0258745010e03a42fa812985b64e6a042c0d90b8a1754045804b00ee000c042850109960104094939b05b603a409dc16708ad04a604585f4820f036404581070095046604585ee81b3022c06280850b4a036208ac38f072e0c62089cb2901770e3c18c408b818a0e44239808b06421952045c04b00ee03141c8850b01d605a40128ce90ca9012e062808b00960e44050807517ae0212045c0c500960e4432d86590b562f5a025c08b0176012c07fc9f30ca902ee04580bb01fe042e28685f481ff022c2d580bb01ca0e340628003063e2f4c8c640e5804a1b2a069c2dd284902ee045804b018a06540cb82e701760c84286878706e2196205dc08b05ce1754085408b809602ec045847701ca03fc1b580d281ff0394050804b0cb5039604584770096031403a831f14ce0314045847700ea0c7c05d804b01a60dc41a240d3832a065c16080d30cb1022e05d808b009600940018195032e01048e0838f072e205418c80750d96196a05dc08b00961802045c0ff0176022c02581130bea19b4072942506da0e0a089c0bb032a065c045811300ed03fe05d80a1032a065c045807701fe04cc089c16d0efa0b0207fc04b011602ec0508075004a03142a784690cd64b0a05dc04b017611dc06985f481cb031466086b681a7031432d866b064102ee045804b004a02ec04692e90cb502ee03b802502da33a432d408b800601140458795009602ec2fa80d3065e199c6a940d3919a) (ReplayFast.packedGroup 6 0x13423e85e103b9008601c8037009a116c0258077004a06542f0819710022dfc11382770046092c23c83eb07ea102c16a805f06be02c4010816910b2212442688671086218428e82330b2e0d8416987fd22fe20d419186c106320bc442940218096008449188df1782369421a8dac8043012c0ca807b110223ac0108d810426363a02fc04d006e00e4011824b07ea156c2f682db0cad008e025819500ee2dfc113803904ee00dc0308023032a089c0128003032e064c02f80410bde34a46c08d9b1b1e36ec336821305fe0784056891c80bf01342f0805e80c70134001838d071e31b48e04039809a171c01286cb06ee00e2011c193032a012c03b8b7f044e09dc74b804b032a01dc5bf822704ee064c030801f006e01340018387277219b40f0839701f6008c01280c50bc2065c0c9861505ca1ae431d815100c6143c1098f2680470654113804d0bc2017c0114061806e01342f0806100be1e52030c037009a2f0c0ca804b00ee2dfc113806102d200e41204061832a089c02685c7009600940c986cb04ee35c201cc425006f013401b841d009a00dc23e80610096023c0ca82270162175406284dd016900de030806900da012c2f0840b009a065401b8c0f00720fb411380b1016900de025804d090a00dc2f9406d8c660132034c061009a17542e3804b00ee009406285e100d201b423d840b09b2153c03a406d80c2013404285d508f201a403b8087026616e40364087832a064c0568c490be50216030804d0baa012c03b85e1081601b403ac13302ea043a036c04d00d2171c01280c509b2153a034c061009a17540c7406181c601dc0b480e100c2196a031c1950326405a030c04d0b8e039202fc4790c2d013603b80c500c6017c030804d00d203c4082868480d3013402f870b00c5013602f806300ea03fc15e804b00da01d419b805f07b603140308063020a0c7c04282d500ee03842d8853f05ba01340c98655011604ac0508069153a021a034c06301c201dc045812b00be01d432a806d00c217840268069151a0e6430940a180c6038403b805f00ea195402580c500c2041418f85b10a7e0282045c05f00ea065c0318655009603140308105063e01dc07085b10a7e0094056842306320cec04580a18cce12aa045c05f00ea1954025806d066e0f6c062806100c6041418f808505aa01dc07085b10a7e01340c980878c92022c0508087207a17ac35040a1818a01840318105063e0214025806d066e017c1ed80b48117178402689dc80eb018c16e806100ee03140ca819706e20b0408280e1063e1684099812d015a0ea2030c05f00c6018417486550cb20dc4069406180be018c637810f00c6143428582ee80bf018c03b80c50a020c7c2d4859d026605d402f84df2319017e001807500be03140318501063e010c26f943a80bf03140318501063e01b42ce85a900ee04cc2f0812d015a013405b805f00c101d603b80c500c6140418f85a90b3a04cc0ba812d0096169c0128757015a0ea4036819309be327408680b10bce10fa036c063009601dc01280c500da140418f85a90b3a02543ab813280db018c03b80c500da142c18f816f00ea00e40c7810880db018c03b80c5011601b4286831f02de04cc2d0804b0182196a036c08b00c6012c03b80c5032a065c32c865505ba0dc41608b2f02ce2c645bf85a102561ec418f8145020a01b2045c08b02ea018c0258077018a0254048816f0c5a042c18f408b815a012c1b382d1049101e6274807880c701340ca85e10326022c3368063014217a405681e10bda028c36d8b290c29028e04580a100c6012c2f480c5014e028c27f831f0b4e02fa051c0d50096022c05085e900c6029c062836b06d20d94051827701d60cbc18f866f1f690356031808b0cda02842f485e1009a0f2c30a40ad804a065c08a40a18116031460f806301aa022c33680ad0006028402280630096036408b87450f2a02c43338d2a81b302842f940d5809601dc0b7809506ce0922051c06300960dac1b480a30b61028604585e700c6012c012819701420c641b58367017f09dc33387de8147022c06280d50cb5028602685e106761852031c07700c604cc045866d018a0284056831e814319ac04540638116031403180c50116035433680eb017e509405080c501160354075866d017e509405140bf80ee04ac025804d0bc20e2c05f808f00be018494d40bf818a022c06a80eb017e16841b880a3863e0cbc28280a3004a065c334837d1f723e5417f8f9c817f031404580d500960f6c35280be81ab167409f40bf871e01dc095804d0096178405f80b1151a02dc030c0610c3102fe0458077018a065c05f8ec105aa150c60b40bf811601dc06280bf0a860c7c27f8a66817f012c1c7834f009a01dc0888025000602fc75a8ed71d863b2c17f86770862230c4bf860502c502fe025808b009a009400182770bd2179c02291e50f2a34b46918d25086619da05ac04b03263a5c04f8e931d2210cc49140ad816a012c5e580ad00ed02d666a8076815b05ac0b8816f284a162a051c077018a126429f813f092d02862d0865a8117013403b80c5032a065c04580a306de02b405082c105b60b6406a816f063e191405f8775016a00940cb81932066414c17f902681ab328c4668654817f064c78540ad8146022c073802506de01dc0b586cb0ca9)) (q (ReplayFast.packedGroup 6 0x165c10e42478b3a28fa011c5710045090e1d7808a848317e49d9423f856e332211ec00f169d08ee00e8006846b14cca0440dd8f4e443439280dc8467136460180ed093a2e2a117cbd117aa4712115c54b040e49fa0e1c1ef05da070a107cf35093e43220f0c1e1218d08360df834c840f47642be8cd8840b2a1c270819082df15140b7812c83eb0bb48f441e58af212a20c4c18924e506562198195280d078e35480c483c3127c79941df87ba4e0a0eec3dd0b7907361e28439044e08b449241c78bf2468c9d984110c562a0a0e1cc612322468a0dac62b244d04062fc8100832f10cc9c041238866048a0cad15716ed064e0c58496830b10cc0c2810883131eec0844187a24e05120c2c7bb2701060e14a8c9682fb0eac072417b893e3d1a0bcc0151e0505de21c8b2080cf001c03391d882eb084c5a0924702c505c68e687a082c7084c387415d875a14b40034159806e35c20abc2fd25d9055624e89e316b9053600585d682931bb40a2c7590ece13e2084c7670eb2085408490fe80a703cc0298143812e011a0a0c3ad011504a61318771227d04961d980f081ff105407840b1824a121c058804502524fdc0de8fbd1f963f247df80ff1f8e0eec5ec41299f9202c409281bd090e04a209fc49d03f104e610f81cc824b04947e241298cce0cc435486451596496a092c5b30249049e17f933524ea2d02092c0b10f0a01147e58fbd1f8204947df942b024e4cec06f4127a66a0a549e98d57169e3f1a092c0b1056a2c1c8b9943d0cae199c7e441239642046690f8b48822f10cc880921f0809044e0e88cd0821f1d44363925a816302c47dd410d886603648aa40fb993a45ca069c667021902c606980b101f5043659284e12585042e3e791da82130bb40f240fb890e4fdc07d41078782066207fd42b08061ee48a4923f104103ee9cb8eec81e31bc490440eb85260adc64e40d381623f147de80451f963f1c10a80d31f8210cc05f87610f6a4a9c0f692731f7e0bb41d99173052a2d4a069c4d5093606047e440b181a602c2001c00324f9039e001815881cb000c5b340e380064962070c0031025001e001800681b3085421980be81a7034c00a8eec81a701140698fbf090e1bb43bc8fc90d520cc43a882ed226d034e7de80d51f82034c7e340d580060eac8cd408589b20212069c5f9042a10cc05f87610f6a07b48a38401080a0bb40f784110a224684622863508dd0316137875081831364043c087093502fe3f9862681732d14a0340b7882a046a05ac26f151502c60018a031f8902be13791d6808b011480040ad81da06fc53f4045808a3f0c053ccf3039e0aec04f405f838e017a03bc4b9053e16ea030c4b9053e3242022c0611f863bdc80092351fea011424f8019008a07249e381db0cce48ec1a091790bea09441ee831b239645ec7b084b3057a1962031c019005101868008fc300ee357c7e980450cce018c0308ff507c227dc8bd8f61014712cc050d3030cb20dc4156809f82ae0d7418d863522f101863338061052a0a7c32c84e11ec1018e0318044812312749844077a0023fb46af8045090e3f0c141876d1ec23bdc24f89f71fea01b68fb931480c7127c77b406187564a447ff900326623f8202fc1ff27d90136001873c808b3f0c02680191ffa01dc0ed849b010e01141fb8aac809b3ff403b804d1f8601b40e58060809b357c77b8fd301223d8402f807700da3ff4026806281233ff403b83af1806126c800808b011f4c0c298868b250d022e00185e480bf3f0c7fe8fed00be00640148077092e126c2b881db15862b04258860f07ee17d202fc0031fda3ff403b8fc3092e126c2b8806d075e179402f8ac315824a1c307868b0ca9017e04582b106ba017a045c49b05ee45ca043c003075e14f42f2868b2605021654d849a808b0ebc0229289155901de03b8fc300da066c6798651039617c49ed8c8e80fb07e4144930880ef3f4c80084b31f8601dc7f68ffd09b23d8414f866709a21314036807d03b602142fa84a5097d02160018fc300da12cc7fe84c500ee3fb426c8f61053e01f40e483af0bca181c9c9407d9fea357c1a683e1037e16ea03bc0031ffa01b47fa8283247a4f1c13582951abe0d941f085bb037e4fb419d8a03063901d62c2875880db1e147fe406995864a1a031c29f003e06c40df8061a002017e00183af0bca4c0c1a685cd0b8a18bc233404d97f61d62025c003142d010625992b8807b0afc9e94039896a29b201bc00309cd0096001919a8047124c599402182821e0409c4003804a01340118479000611f402080210baa269a011c06d00961784012804d07ea008c2424025809a012c03b81950bc201b401285f3090211e401b8227011e05b45768616806f012c2f0804d00da00942f9847908161204183805f00c200dc01088df01222f0416a803904ee00f4326864f016202e468b402580da017c02682cb004a12040344025806e24c4010804d0b8e012c03b8111004a018c426809102fe1b2c45d80b104ee30dc49b403d8042012c25d8276806f00f402682090096024403e8036807b00f404f4069809a120c12985ef0cda4702030c04d0096489202fc021009a17548c682e9087900e60108025032a34a46c08d8f1b7615b46a84021809a18cc01080378bc201342408195032617cc2f782530cda0784011c0af030a) (q (ReplayFast.packedGroup 6 0x32ec06c8cef15660b6a06cc34707ba4e442de8f76807b027401e902302420364075901503064104219810903121ea41e683b50bad060e80a82151f8a00dc07392df0dde4132075c36302410366090803d2046027407583fb0566405410a81831d2a07340728e0b18e603643da418388660d5c3d2875522020cdc87e40eb824200f40759040824300f4811809d205e04847e2818305fa00dc96f82f725da4052090c03d0242060e820815588663c1c00a834e824300f48179023013a00dc96f8121202a039c10a8a4f2099048601e809d204600dc96f81211d2a09dc986904d05da1534630904a824300dc0b382db209a03a617f933a807b0714219803d01d20cbc14040e9807a07141fd809d0566055405881970a4a1ecc3dc876d056e0a4c38d873504de0bb40c2812102a603a477e8e8101e6127c0664155865e00f60e28433013a055401e900d03060a067de8cb72649086e21983d122a6409c24e852313c640a20c1c43304a63bfc24f83d10966409c333821b0cb23a341568a2300fa041425493150ae20e045974155838a10cc1fd803d02aa02c40cb85250f6a1ee43de91030fe61cd43798ccd05860bf44058b7b030604820aac1c502aa48841ad4155813a071401e843307f60f140aa822d044e0a0410a835b124a039490342819d020d3a0aac1550966059c1408a2316623bf4082849f17b240641b493150cce1aa46728381025505562198ccf02aa0da6786801506b50a0610a843316620a5487e8b810eb20bb43dd91eb165d00f601e809c82ab055424692110f95071604e81c5050240841599013042a0a4c176826d16810d8e159809c86c310448d0428187a60712134c28104d10ace15993d2838b0d7c025902d04da07121a8c4b322f507160e2809c85ef178c17e85991701071662d8c5f003e1b9c371910b220600f4809821521fa501c8a38b4106a20a5c11c81c5064e1d7216dcc4b0a9a31ea04ec2db204a412412f8d7107c2027417b8b631ee90bde17b8d7107c202b4818882b033212cc74b82b7166102b637387a322161edc21684351d2e413c056820916320bde5398fc6815b4a9c0f681e90386414204ec2db209202747ba8d7113ee127c784409d85b6410c6b883e104be0f1404e882b015a12cc073834b209d027616d825f209240c404e8fc7204a1bc482787d30dd60bf407390510a4e0bda04ec2db1ae2097c04e842d13e9027616d825f1ae240c41b0902519de414417f901725ce3a5c04e8b1886c30f84056c6e310561c0c25980ac85b70b6c6b3823d05b60d7e81083ad2746022a16dc2db24560d6e219834e86af442c3db84050a222cbc176831503da085480a852320350d3e3d18335876644f216dc2db009641041a78d6c85b70cd40258d6d0162003c1f086ed10561b8c3b384b30e0602b480982db06ab175c81640ad857e02b4a004335809641046b6800f07c211ac7498335069f3dc41a789f6866b012c6b683e120820cd46b683e106a90cd60b384b3066a2cc48098295057a08545a9842d0d0d0d561e787a7229212341a7c49f1e090d2e333827d260603ec67083710d96171c2e283f88693039c99c904c868f2d8c3738f6d1ef2442c182415d801e27d2075c15d01d50d160738bdb068e0d141f0846b1d164c7474d43479aea346c13b8d68868b35a474783e108d50cde14a8516866b12cc1a9433399d6182404a42fb8a220bce26c849a858f0afc26c8cc8858710cc62a900f042a2f7c87e9407152a451c890862905e60bec163823923660b0a197cae501d50cae13b8c6516410ca600583bc86430c846ba432380164a5c1834321801a3c32183c767060b0bfc0f686eb041244d41d340dd853e2cf425c80dc85ef4e545b240eb81d61db4149866d0cce229a153c3031f6109f6153827c85eb49ec5bf42ef950e12cc0c841f98f0a0bbc0fc901520460eac2b58025209a4c7482441f98f0a0bbc6b78f07001a408c54781f8851332bc21b821725a24d020fcc127209906b68fb81cf0f0a4ae433393150cae49141448343070206b40fc857102610b5e91a82f505ae29ec2599221275e3c0217ad23505de0bd417b82a3208629ec5a384e11ee10bde177902085eb0bbc089901285df48d417780d505ee0354177817d060a00543e782f4860b29ec94a84b3085a333c6f442efa46a05f43c292df1c160bbc94a42f7882a0bdc6618b7085ef3c3424f8a7b252a12cc21691ec85eb375c9ba8e1085e3148c9de42ef8de21054216913085d712cc57d42e9886e44b2089ca7b27a6194408942c988fe2c440df82c885cb127c16ec3011f610b6e81092cd2085011e53d83f3252a011c9e942d9996e29ca16bc785205d0b563258b4d1ed50b4614a8b30859f18ac312427d84fa09a2023c1d119761e4402342cd885a0f741eb42cb853e4bc437582090e4a492404a42c983de508a0e9c1d328450ad69de8089a6ce1ef2023c089008d0a9600a80131bc10a8e704800f02fa35b2150c3ab052317ec045428f85fa4c32145d02d1d264084823827785fe4c32136c0151e0901a624d8069092d097e0078d7084b3096400680111a0d096669c800b1bb9095e00a8eda84ab00547844253802a3bfa128c00f1ad1093e3ac8767260d086e10d84370dda45043fc83a4849b2c448c9847e849712744f74249882a4c02059c45d0165041e1db8106843b) (ReplayFast.packedGroup 6 0x10408f80b103f24102058c0c70042047c058830127ee48ac020802d024204640c18eff26f2359a090c0b125c60b542b0411f80821124947801d01c104660a3937f2041031e1909035209a00847e58041005a40a497c92ed20362d34090904680bb149c98882170ece1d9408f87d1226a123c0638662808300b48158f03207e40e40108fc1207a149c1808a48807b167c2a74021805a017401e922b004100f61fd82d71e0640ac81f9039203e127c5ec402180ba046401e802102320174020902f1e0240d49b28d68808307e40ab852303063bfc6b3900d15921f2c391902701a63dac14f804126b5060e5ec931d02b3127c77e415783f240a4786901b093e2d1c8fd82ef1ef1008608c805d004200f601e81f9267a40a474d86ed0de21b8c3b387bd0e1a0a2202cd33d2051008608c805d004200f6817933d2069008608c805d07f604440fc803d1dfe40a46b38523166a127c564801d0f9a1f24024881f0e3601647b580f501960084813867d0d7606b201ec1f907f6055c5ec849d007a2d720abcf0d1aea127c02c8f79073a09bc8fb931520a501661d5816700b248645438511048e153c2bb837b032204ac14a82ea82ab15dc2a74119805a40ac81f901f023200b40a7c127207d0176016805d0012000c0a3d0371e0a0b5c0068d6c827f3c0c0068d6a80bb0174025828a825f127c9a74125a05640fc80f901125ce3a4202ec02d00ba012c81b9021205a411c80982d7267208147b8405d805a017481b92db27421b2c0169037035a4112090d3d7207d047617a8b18823340ac80f931d202104361d9927282130f84083c4152531041608c928c81af10d406b40fb824a066206bc33503310306083912c817f17142d285ad031d021e1a8865880fb04142668a22807b073c03e402d805a16cc01e4085886a27d203dc7ab16ed00b601e802d010a0ebc04380e51c1a004c1e9904300f61bc41ee87bd277a413c28893f5046a119c95e8bed029d021e01e808504be35c41f0807b905612cc24d8181209d00b60429051204a00f481882ff010e3a5c05f9043086a00b403d82ff0ada084c7ba82fb22c102fe016801f017e004c0ac8e0c817f0bfc973807ba676405a016c25f1ae20f8417f92e70dda1b8c5a090170ef21c0c10491bf10060a547ba81b7037e456c01680d700f604ba043c085204a414481882ff007a0ebc03c9043017e03947068013082a44f4216904f2676021c060901709660b2c7ba40bf98c6319c12f8d7105fe4cd437886ed16820d643d588250ece1de45bb81eb04c610c411882c5065a1e348e2883512d21b0c3418be90cfd021601e8085017e172c81083af047a03ec6b340bf810a00f40259021075e02fc07dc0e51c06105490984b3010e409a05fc085017e00f408481bd204e199c07d8295201a00f41e28d6706960f8425984c5041a16ea084d01d1ed60ebc086900d009640842198109053e0f146b38b770f4e1eac813913522be09840d8826f037e4c24251834c821b3dac1d7804b2042073c084902108660f146b383e116ee1e8481387011dfe01f466f84a3041904260728e03240603fa05fc085007a13641798181204d019e03380be8067136415f940100660b1a042c085007a0ebc1ad8009000d016600380590039021601e808502123dc413685b3021a40b42eb81bd2025043682382ff2672404c086933b1ad90436823933920264d24183410980f200f2042c085002a3c1404ed22b006e481a042c03d00960274042902c813b012c04e8e93042e10e401e80fd065602c204ec04b013a40b468c80d98bae404a04ec04b013a0364058815720260bdc05840d9809600f41d7809d01ca08ac82381092026085406c410985fe4cec04e40eb8a2232fa019c03301d902fe2a482070931027604e8d6d07c202fc2358e92817f027401e80bf20260d5410a80fd01620364823854b05e5036607e80b105fe1d4c068c29509b22cc205fc2c7007901660b38b2f23b20cf402c831906ce023204ec03d010a00f404e80bf01a2047406c942b01d635a47df8e8f201e0f843b48a9481d709dc11b8b4081b30364073903481b3039c05640d1868a02fe2e580bf00ce034481a900f28564bb2068c0ad28561bc45a087ab042a1ba46b240bf875e08ea056d01b02ae3f2a04ec0ad013a01240938d6907c238143d14067875e152403391d8815b172c6ba83e1013a28d43d1409d803a4eda03cc3af0521019e033814715ea10242638468807b00f4824807927223dd203cc03d013a01e412a904920621b9c1a78733085a10d474b904f0eda0a4c197827d05da3f1c4f5852522c501e601e9025013a412412a80d10de202b41a787d3076e10d403c848c813b00f40259042807b027401e80bf2046055482083d31ee640bc06c83492029036601b92df0dda1d9c18293d5209902fe01e80bf01b24e447b540d981d606f49c88f69030a3d5c7b4810d0a22148c7bb8f79062a318205fc03d017e3dac25c821b06bd02fe01e80d901d610cc1a793911676085405f83bf0f6a49ca075d39100963dc206cc03d013a036407593911ed903ae65d820908664cec99782ed01d64e4412b40eb88662cfc7bc8f77038e31840f7851116f1036601e80d90096158206cc09d007a03647b8904527a6074465d81cf0b7a45e41ee86e1027e472a06cc09d007a00dc001800903a2))))) (q (q (q (ReplayFast.packedGroup 6 0x53e005814e833317e49c34021804203a20a3c14700223a5a0a3c0c7015a03a40a381858022405a0a4c2130309051e0a381490022409407380112086084c12a81858dce2d0458887b70385058629186e70de21edc3e984030776476a0a4c18502920044821816120610526008902504aa05220c2c185032f004412a41858de21f4c00880a526ea3c220b1c43704264c345a386ed02c61fe417c862882c34094828818525cd030621a80c0823710d40cc928d0de22d242c484e90f7a1464232811a80ff10d45a4832900fe066494685190a3e08640b084e907c6067a063c02d0f0a031a0c8cf730f0a3dba074c1bd01d1063e574849a831307bc96a41878b4605fa0c2c009000503a601680e8830718ac95e4105886a04120becc6123460bb49b8413f85fe395a09ec43916ed020e371870d0de21fec21c8217261a2cfc31482f90105044e1f08db081eb14a48a640e9827a03d4089902b207e03a480f411381ea40ac09e903f203e04fc09340f581ea044c0c18011245605f20c1c13d014905f63768307204905e6262834c82b3144424a413d827a2a3c9ea8159206e3a4481d81758bf210dc10b81c703de47c495d876108221fcc0da938682b32a3c81e415783de2b420a7c0991521051e008904e827b2a3c80f412f80223c22094c9e3066212741768128824b059c09541219e56198c77840218042047e54780d08233004481240f5802240c206dc9e32175036629289e3093a483424784110f9a4c3c8d140d1805a031e008903a816312744f1817a815b004482440a58022414204ec3e1152100f65af803c804306f4010407d81ea036a010c07d004202740fc902e813b01f4010801127ae439203ec1bd00420044784905127ae0b5c8218d710a4600345dc405da1e636dc2198b76804300b4010903a80b31c9c9ad4047808e2c7458f861d158d011e1048ac70c4618845b64035850e1922008c0110f0a0172008c05d01aa004200bc3ab1471004601a90231e0e017400b8021202a175c008800d1c1605f46b7403580b2008403e803520523a34291843704a62d2201ac01700ba02740238f0d1cb2148c01a4047808e148c01a8523093e2b2489687d3085a44bc94a8d1a808f085474d8437002a44f45a086ed08fe2c442098415064e1fe411c8046813b406c0ac82e91d1501f602e80a5002e008402e807d013a0a8c2eb409d813a175c00b40a5a746013203ec2a12025016602e83ab002e1fac004807d00b201f402e801707561fac0048021267a175c80d407d80ba01f49eb902080fb017400b83ab0fd6002401093d701b1017601680170042404480f81790bad00d621b8186804306f400bc0170b66008200bc017006a017416b4017804200b481c902b006a02b47818179014a17e480f9011042a0fec00b8e91045a089c21b89250115005e0168021006a02b48158179203e3c0c81c80a520222d1c7b7807d002e4ed405884a9264610a429a40b193c640f203ec02d004200d4056902b02f2407c7819039014a40445a38f6f042a127c7038415241a3f0481e816713c601f4176830d1702449414a812d00462cc203ec9e302ce04ac03e9322814b00b480f80a5005a407c0e88cbb27a64cec1b682ed045202c431a824506c1029601681d119764cec110821f05da02c420884151c0e005c0528459007e109c18d40b1893e00b481e8c610a2216f41ee85b4815b039c81b405d81ce0082023c437244e07dc3b58630806b00d406a8020806b00840169039027e00d474880472022039c81b900b086e2cdc7e0851102ea407a023c02d1d2204fc0238fc120164f5481b4047a03e1bc437686e30f7a1d9c38693d5051240da01ac02d205640e409f901f006a404410a80fd168e3f043768b411ede1d6417681b3165e0a542889337166100d601690391e06008401a849f1f8240e481e93d5206e0cc49068acb062e0cec61a4035805a40e46b580351ede3c0c24f839d04de04f481e403582ce0afc1a98ad324d5008601680210f0a40ac81f80471f8200d402e901e808314a4020405d86021e1478183af00ba404499c92cd1ede1d9c179873701ca14448a68e0680bb0c0499d4047806a00b401080470f0a40fc815901f05fe05e499d8124808f008401a802d0f0a40fc815901f0f0a0bfc0749011042a4ce45c080d11edd00d601680210f0a04fc01a8785202240fc815931d203d01069de8739229900d601680210f0a407c09f814f20550086010805d1e0240d401a900f203a3efc8178527015a2a5201ac05d206a00847df902f0a4e3c040208035203a011c7479311015b4d343b3405d808200d416b80c7016202b408c805d1e0e3a548119015002a4b9a02ec037240e017477f8e5925ce3bf208cc041018e02b418080b1006a0b5c08c933b20450466180803700ba4cec77f405d893e0b74701805d1b8102b60108f0d023240a400a80ac8233031c82680410042192c9718f78816301040588034818f010401a80211f8a3bb400a812e81634bec16b4035804200d48178f01206a09447df8527263d00d60588021006a3c1c6b78e951f8a00341479022806b02c401080c7006a149c915931f1dfe0a3c72c40359f7a39e46ab8eed2856085c01a40c786423f2c74d828f205102c60208021018e02c48178f0104a23efc08c9385205904668178fbf0a4e112499b83da8163) (ReplayFast.packedGroup 6 0x4d9c376879f0ece044408783c28223104420a90e7234607bc8a390e4821f12744f190e7047a43c2058c0df00ba030c073810f01620444719823d1c6d04461f0849f22f612d4339936702c21bac0ae87d30f3e09bc38f8ac9078644fc38e851108220ff40888a6c81630f846ee8f2f26ce105441587bd0f3e02c41e1410f87c2037c087849f033e44bc0ae87d30f3e2b241e1851108220ff40be8e4a833f0f8424f917b096a037433993670dd605743e9879f0e3e2b241e18a6f0a2210441fe8419022229b417e80fd026e1d6c332411182fa338a087c10f1bc208f46f2410f87c24d9c0ae882b0fa61ef43cf80b1091e0f0c288841107fa05f47a340b189120eec20180b0818701740618e291b1a0f8406f838501ce4284030c41500c1030e02e81111e3e127c6c383e122f612cc0fe909301ce030c98186a9021e0cc2088c1111a0a037c02581299b1610540788d8e82230f840888ddb093e45ec71684b30cce4c0c32c86c70d524e2404f411187c207f406f80e70176127c061912f02ba1f4c3cf8ac907860ff4852804503c604a2061c3e1093e45ec25a867301be0444897815d0fa61e7c56483c307fa328453640bb9e4610541c280618de21e7c1e1405d80c2017471a8d9907c2012c85f8415033d01fe2fd823b08150176030807f01be02ec025805d1b6e4c746d9405d80ba394498e8e4e80bb0f845f79367221a1e7c017805d21d100be17f802f2459013e14a9309190a4c52017c6ed0ef22fbc38182ff237e2d0493281ab005e2a44061804f078502ee06f8de31a7e3d3c048c3e126ce209412f40618122018406f80bb093e012c09f93670fa605845648d9f0a46365a0b0c49f07c227dc9b3815d0fa61e7c56483c307fa430c7cd866726124c5464285030bea0af41ae40bb9bba34e41f0804b1e5e105494c8f32812309b403f80df0176058424f827304e2012c37886eb0fa61c7c5648a6f012202cc0858b65008902ce6b182d91b6102468fd84b7096a1bb43b386f1104a1e7c1f0815d07860ff422e804501220bf49768ce722d602ca0b0c0df0096058410c426d80fe018402580df04da086424f82791a16042c6894279893e4d9c3768a3323f61e7c3bc84b304f236c420a834f05030f1c1e14279a5ce042c8df8d2505a2353210ccd3d1a8a086467f426d81be0f840b0849f01ba45ec13682791c9a08f472a42798966037c973810b1b96392c6f893151446141c984426d87c2127c8bd84b7096a04449b381590dd605743e9879f104a09cc138871f15920f0c5378415082e02446738a6c82c309b46f081611bd109b61f0936702ba20ac3de879f104a097c7a48c21183a1054217840309420f0a12fc6e30e061bb43bc82ff237e4e7c9168b4124ca0a6c14b820b035607cc13c802f235a1bd212bcf5505e23d1a048c6ed0ef20bfc8df851516824e7c14d93a880ff018403f8d8d07c238a406f90ab0096428420a86f10f3e02441e140a1a21a440c2a38b7680ff01fc24f82571a0a0f844fb917b1bda38b425980a084af01fc24f804b0436094c12acd93048a362a129c0df07c227dc8bd84b30de21e7c1e184151f1e028633380a080ff376c03f8f2a8477107408e407f81be012c79184150bed0186137807f00c202ee06f80bb047648b417e89fc8477037c8658fef06062d0410a90c68177037c02586f10fa602ec11d8ac9083e3fcc291804484773bcc16c8f2e8177037c378879f245a0bf417f8aa3008a358c77d841507c2127c1e1406180fe018402580bb1c6a42fc6cc841507c2067e94c90c6817709bc06f92e1245a0bfc87a82531f65018603f80df0096018405d849f033e04fe719810b1c7502ee06f8d391bba3cbc1f0841516c63cd41cd8ee1050e0a1405d8e5e80c309bc06f8255093e01840ac922d027e0bfc142823b1bed04fe09f922c84ab09bc06f922d25c20bfc7aa8eeb04a70a1411dc23b013d067e24f826f26ce1bac3e9871f1592033c2888135033e04c2123c26f04c6452c3bc85110e42033c09a8131025a0ce40b6831882b3127c9b386eb245a1f4c38f82ed02b22b22090cdbf25ce37a203fc26f01be01fc123804b0de21bb43e987790386048478f41c3893e2b240e180450a463fa2123d0ad211e28247f142239de22824795407f80fe012c137821b050e0a1405d824701be088c9708f908447088c130829f1dbe3e5c6f68f8f04a3127c122c5231849088e3b98779221a088c03083b71679088e6a492971bd902ee94f80bb048901fe137811103fa037c025821b050a088c78f908f192a42546c38e231d5a423424f839d00fd088e111809e848f3c7c8478d870efe3e2a122c31b02d202ac211926c84470f1406f92e104763524111815c847705a48b2829524d908e63c28fa082ab0de4099812b0d92055211bc6eb0dce0bfc89a910b15e507ae29182ff03d62b44518876683f3148c17f826322961de43dd83bb0125026e0fc92370a4a0eec04d422b860614a4568421ba16642ac8528e2d043310542918013226501c6038824e841b084c8884117849e1ea43dd8116840f0b5c6cb41f9960a0e820f3c00f26090436219824f0f521eec08683cc83a3004c98241cd84de4f1a0e3c1ff03cd071621983ff0799070e1d08b65214d06de1048b12836b3e7c85a90d72672434a0d6ce451b523e94870800b168d067e09683392775)) (q (ReplayFast.packedGroup 6 0x29140908d208163009c02c813b0f0a034c6c68d931a6e3414172849f1ab6095439880b11a91034e0258059004e04ec3c280d31a1a33fc6898d0b093e2f6468740d382c6037c0b58d451a860bfc9a280d31a5d05ae06f816b1b5e09446de416b81a605ac17f934504a235320b5cd55168e36ea0b1c78501be36dc17f93451b6a034c6a7413b81be34ec6c48d090276012c6d0413b9b520bfc9a28d4b082a369c08880511b45044624f80938d12024a013c059004e044409d80d5211504ee088802700b22e6c06f8e250276012c84b413b8de21ef484e86a9277a144463082ed018b0314916411181be0164013811101aa012c85d90b51c621bb437887670f7a4ef42888c6105da07b410a90b88223009c5cd802700b2037c088813f0b9638fc3988def1c82085407e8dfb19de312c16d847102d604ea09fcddf0de21f4c72189e30b6638fc09f8ac88223009c02c80df01ce1bc43de8161090e058c79c93bd0a22044479f41638de21f4c0b08ac90a22058c86990d5042a27a463041638de21f4c564849f091a162428880010e3629bc3cf86ed0ff210545b0851307860f741f283e702c608545a392f72369058e86f8ff718c216f4189835c822304444f141618b661bc43de90d121b64ef44f1813f8a2204460be802fa23a0792013c05901be0584013802f1c76377471887851c6a127c09f810b1c6e08540888dc702430864986411196162912017c0df005e1e1408881631bc604843988449164a37520b1c78502c639443988df701a6395a0b1c1630e62127c97382ff0dda1bc45a091fb0ef21f4c10a84b3237e2d946fe8dcf05a237d20b1d2e70f0a3734727844926722c946f941118f0a037c0888de31bd24cf46f041118f0a037c0888e511caa393424f8163168e2d846e98df723f60bbc70041118f0a0bfc08882ff266a48b49328b4105360a5c139823103ee46ac990822e805f037c722931d1c81009e0b0805901be012c013802f0f0a1bc43de81831e623cdc1788f2e83071e140c190cb218a127c20a81ada27a2e7c8fd41838f0a060c24f810b043643020c1c6f10f7a1bb43fc8759219242fc86393bd042a501c5a081bf0cf60b3c8bc402f81be42d485e802f2175014626c853c805f105437686f10eb21ef43cf93bd0126144485b8499093a42e41e181df280d009e06f8183004e1bc43de86ed0ece07f47a98f49042a2d1c9668163277a2d047758efb03ea399a013c0010e361bc43cf86ed0ece1d643c2802f00a2127c8fd84b3004e08548768415173244f2028c6f10f7a1bb43b390e921e64ef410a8b47259a058c2888b411f6640140f18ed2804f2d040d781b303d2097406680cf004e01441e1418381be060c37887bd0dda1d9c0db90d7035a43849de8215259a058c2888b411ff63b1c0f1c2ed165d06de06f82ff036e2d0410a81e321b1086e10a8b4104331bc43e986ed0ff2127c56491fb096619ec20d83da805f1bc43cf878505fe00bc0db934516820f7410a84af1f5d02c654380b083fb1bb441182ff04be4d145a083dd042a12bc77341e38dda1de417f91bf268a098c9328b41052a09bc0f78215034208e426c8c0301da0b9c95541b78de21f4c564849f091a1624000871b14de1e7c37688230ef20bfc8df802f0a2a098c932939f05360a5c1f283e704e607c43cb41839e820bfc5a082151e79058602c81611c4a38bc7118ddb0f0a38a424f81831c4e4ddc8ed41838f0a38a43988ded01a638b20b0c05901be012c0b090951e3e423484587852642423a0b0c04b00b2037c0b087851e42427c84b84150de21ef484e93bd260214447ef82352136126c63984b31d5e33640db8f8c82c3012c02c80df0de21f4c061821b03063c9406981611f2212cc0dbc29f22e1060e37887bd0fa604a424f848d0966058637687590352034c33393030cb20a541b8916503620b0413781bf271245e430681a082533cac1788f2281874264790909f26ea425a058c5bf0ba6108426e405d84de068202cc05900ba01ee1d7929080b3017406f80b100b201ec6828d071a264c74687407b80f6030c6cb84151b3a366c10a843325322a0c1ee81828187037c9b386ed0f7a1d9c0618129082a03c46dd93011ac104a66d88045152a36b2061d3670f7a1eac061835b277a14446dd82ff268a0bcc6a840c38dda1de46d882ff25ce46fc9a28b411a4a0a540db8d4c80f7037c09440598162017402c80c302c238ec7198e37042a10cc5bb807b0f4a1bcc3db87f503da2c0c202416187c2037c415816106b6394c0cfc4b30a79058672682ff02232d0410a8e488187016405880919c4e08f4715405980b202c402e809107c2037c9b3882b0f7a1e7c259810f0a7a430a048c0df07c24d9c41587bd0f3e12cc0878091005e14f4877409181223d2202cc3e10162017402c908d082a4a64848405987c2037c06186f110561ef43cf84b3021e0164852410f882a4ef412583c280b314f425984d91f1e0a7c02c40c39e4608f479340b180f2017602e80c30162043c01283ad000a36ac0868db2821f02c4061805d01be012c0878d0b069e10cc687410f821e127c06f936723f61f4c3cf84b31592144408883c307ba0f1c8988daf260616f4363835c8223104420a817d1b5d043e06f8d3d19fe10540788d408163030c02e80b101ce043c723823d1c9d043e06f83e101ce) (q (ReplayFast.packedGroup 6 0x4c1487840d3808e15cc2eb90f0819309ec0ec81a4808f05ac02380c9062a152c277405380a64fb2065c0cb0635032602393ef02c2027c02380690f0a4fbc0b081c7063607fc00c80530c6a17c42f9866b07f2173c23c8c0b0c3501a613f830880a706740ea83090635011e023806300d23f9c034804700c61e1484e816b00d203b402380631e52014c7164069808e018c3c280c91ff203240238063003201a480385cb022e0112034c047019200640348003008901a6023806302d603246ff83fb082a01a42599213200d03260238063003205ac3c283af01923cfc72180d32522438a069c3030082000c86a40c9808e018c06480d301ea172c7a340f580c6006408b8f5081a705ac03181030bae014c72940c982d6018c081801901a603240018f468193018c0b5810301a63d54064841516e608aa069c16b00c60324029d3c703b6072413780528193395c18180d2816b0c6c0ff81d280a707bc09b83b9016a1b9c38f83dd0e12014c06440b5877220ac38f84b30169032e0ea81fb27d9011e03d8046816b04dc24b849b093a144406780b522d1011e065816b194e1e1402386ed0eb203d484e4047819603dc1f0816b035205140b28ddb1e52041c91e82831e4609ac66e8365063a0fa433c833b067e25dc01a8645037e129425185e90bda15a418f8047088639720b2c0cb01ee0f840b58ca7225e1bb40ae882b0f3e1d6421684b3092e12741e1841101ea4a2c0344145819605ac65386ed0eb242bc07ad23d050603d207bc16b1b22341469b91bb247a0a0c3ac80f5852a09ac0d88365063a06fc19d8976819705ac653878501ea032c7fc923d05060a541358365063a0cec5288976819705ac07a8ca70bae1e148708785028a3cf4181825b0dda1bac5a092650eb21c7c108821303de05bc09b916903e61994288852109361264259849d27fa032c067816501ee09d43a3416f82d61e14721923d24964fb20a2c7851b4903d60b58ca701ea175c803923d050609ac1b2831d067e1d4207ac16b194e03d42eb816f1ea103d60b58ca70de2175c37387ab0e6605bc0a290f7060603d456c84b30936064c2889162828b1b9c39986ed0ece1bc43d585d702d605bc0a290f70606176c10480f502ba2b6421684b30936144419991691ba103d61818d1101ea45a40758dae82fb054c5ee81a082df1bb43ac923d05060a5413581b105da06fc93281ef034105ae00d80e282c30ac41879172807b009c003803d000e009c00c86f10dda1e7c12790c72182078420a834f050247ea01ec0191e5a42dc85a8415017609347f58ebb007a42ea0acc013002a3772090c6ed049e431c0f090cf02164302081c013002a379a07dc013002a377a003c027246a048400380ed802600546ed40078096009c00c8065024203ec0038f8f1bda10540788f92800f001c0768121004e16cc0e686eb0e3e45941118295046503b6090800701f605640908007070a009c0b091fb096600640ed93c7221e09bc916916505da0a54198810301d9056637887bd0fa605640b0ce29214203fc8544159838604a46ed40fb800e04847908e25212e3f7c07d8f21082a02ec2d9909881f73f7c26d8041213d02ee24f920c800f012c0038121004e02ec05b8e2c8177009c09080b7213a429420a80f1215d02de0ed81c92696090a003c121004e001c7128e271c5a00f46e280fb1c55001e09080270032001c05b81db03924f1c887828d05c64a4a05bc01903b607249e3923b04de07fc97081590de21bac3de871f016e058409481dd0175058624f80cd01e64a4a05bd0a1016e3aca0acd0991e423e3424f8169057a28848fd40078242009c00c81a9007a1ffc25681db03924f1c88781fb051a0e3450f8225000e23bc4ad81ab125100f600c81db03924f1c91d910f03fe05b4055831313d600f45af940d0259040e081828c8243009c91a8120827f0bf4916412182b204fc09080270032038c00c8161002a37940868003054905860e481ef278e09bc00c81db221e09343bb80650dda488c12782ed02c2373c94f8df482b304fc09080130dd644d401393c704de098414a826305fa0bb40e481ef00321b9c88593670fa61eac0e8824d03d216cc1048027278e09bc00c801300ca05840ac8ed1041a398c9aa8ac882c3401c025833082b3004c5898faf02b23b9a09fc12102c2009c00c8ddf002a000c09f4163805e468a0b0c027278e09bc00c81db221e004c03281d1245a0bb417e8ff71f424a7c1648ec2824304840b0414980320522090c12126ce1ef40138019002608dc0e8806502c6090c2fd90ec82c74ef428882f31f6d05260a48236824304840b0c02702c2009c00c82370dda093c72a4121804e04840b0d1e30293076c2b14121804e00640e88121004e00640e493c703de09bc0a48237009643b20a4c09b03d640240ac8f52827748b45629264824343c4879811d85fe013a069cb7324c9013e3768779245a0994137804e816317e444f4059968248b4932820b042209c4139916e804f016401380b101a603546ca40d38162009c02c8b9b1b12039c6848d3b1b4210540698487093e48346ae8da71b42037c0a489e31a4600bc8d18199040218cc8928da502de2d1c227811d1a95034e68480df02c102c601380590162367c6c38d071a7236543c28d9904a2081c2fd8d9b042a34e43c28d9901be) (ReplayFast.packedGroup 6 0x15432081db01be01ac0608075010a4a841378667057a019432b815b0d8e19e41bb808d008a04fc85393292141023615e8154810f00f432081db00d601d4042820300aa006c33392f516ea3e9c6a68295093e0f84043407580d601ec0288085007a015403a92f51f1d01d601e864103b602140df8055003601d417f92f527563ea203ac1131b6243b47d68075280d02160238055007a0054846801b260a4302032c36d15bd0156035803d018201542fc86a913c6080c30c857900f6016659986c72605015601e938d00aa016401e8641037e019484f80df08fe3b1a032c0a1007a006c02a92a104de01ac03280df0dd64b848b2866722923e3414a865909b2030a02cc03d271a0154050803d009205ac950826f010a335c669909f21ba037c24f813f25c201645178ffb03ea3e92042c03d003601ac91d80a100aa05ac9508287038e09bc02380652132037c291849f0186452c3e482ed09b61c6c0b693cf019d019617f80150275015601e938d014200f400d80b901660034046809500aa01940428eb880cb00349908ca91d66019408d4095801a006c11b824d225e3b4c3e9879f07c2034c0ae408d807a028405c80b3001a006c07883e1011a127c06e917b0966042c7cb820316ea0a545b08b311fd1023600d806b24764bd495082031f220a1c5ba81c7052a05cc333865702b60dd404a808d0152113a078c00d003608dc89786ed0fa61e7c12783e102ba43cc069c49f26b22b22060c35d0c8102ce00d80b301a6364c68f80c11b19034e00a8237049a34b2059c06b0166364c6c6852301be0b6424f8ac91ab61f2497a92a10c820d7438d8d4904de0af406680f3176902ce00d8015046e019409d86f11b6e355417687d301664ec459740a181424e3401e40a1814200f40238d950036011c845800d0dda093c85c40a1807a4e34023803d0172034c84a8d87211e0b6424f80c113ee3f748ed8ead1f161f2c88680a1066e2b62069c0150036011c09040b982d600f6069803d008e02e201ec047000e03c406980fb008e38c401e908a81e316cc069804701ee026c71890bd04a242da05ac1ff25d602d2069c09b01a5032e14280ca81a7011c06990c11c66009c846801903a1034e0238007008e0564069841501ee00f4078909081ef011c01380b700d5034e02380270032034c71140ed893a0f0a05cc0072169026e023800680e7075c91c40718032000a035c06b00e2011c192800680e3026c035832501d901ae03890a500e23ca407b801b00e201ac02392a10c82080c05c92f505c20a341a1833900e6076c56e407380e610448558f95017604947f3406b80e23ca4035878500e23adc84e801502090276288849a80d703dc038801b008e4a843208203037e0b84146834317e601ac06f80970f0a427404e8d90817301c404dc047212501c607b801b008e01c495086410406290c170828d0686026c0ed8b0c81374a84023864105c20a3419c834304de080c00d8bf301be026c97a813f008a04947d5409b808e430a038c0b901ee040c32081db2542011c32082e1051a006c56e92a1008e1904170828d00e20ce497a83430036045c09280e11ff2026c86d411781c23e8a038c04725421904170828d06720d0c1378203003601cc2088071022e037c37887bd080614440989006822f48dc09f87bb1542327a081c0f70c82076c08140b981724e3407b40b980f61e1407b8641037e040c08b8f5101be02e208bc01b022e003411b81e721ed045e00d8db9021a369a081c04701be19040df80b9219903de02380ed000e424a076c047004e001c0ac80ed00324c12076c047000e4332069c10d1c6d0326141931905061aa432289e326e629341988311005e468c33881fe808f011c002c5f901160014064830b155e071a065c1d90341022691e828304d60d9413e809e80ff10b403f404787a6011c04480cb2142034c014801b003203b484b82830ace480498a40ed9b16389c791849f04a5034e04490a50197022406980cb0052006c00c80ed1bb634dc09491590f7903b606980cb0052006400d80090112127c0768e2f1b2610548ac879f22620f0c216825307ba0f5c84f40ed893e48f4141826b06ca0bb4014801b008e2a6434e8b170c8a4e2401781ff0c3617a49f640cb81a64dcc044804701a60a0c71480ed093a2c5ca1c923d04d60b7c1b2833f019503b604480d3082a011c7928015050603b484c80f7246a363207bc41522b21e7c89882cd078503b679280150de21e7c1e193c707c23632069c0891e5203b40698089008e1ffc859938d23b61f4c8978d9081db011c04480d30ffe42cc29191db0f9a1edc9de8e2c81a7022402390aa8113022406993ed037e48f414a802900122dba069c28304d60bb4014800926e102260448a4701d902260448e4b01da48d406940f58a4e0112069cdaf029a43aa044c0ed01a6022407a8e5701ee48d46de40f7882a005424f9159227a47ec3cf842d09660f541e140ed81a603dc08190d501a603dc081817b0092201400f89f707c23eac076917a8207040c79f801b021a3d42081c015093e006c08586ed049e43da07bc0d301ee0a942eb90ea81ef03dc044cde70112095a07bc49f002a03d48718e5719ea33e49b38415184a1e7c1e18513069e47ec9c8863c81eb005499040ed896608fa069c0471e9a034c02380150036)))) (q (q (ReplayFast.packedGroup 6 0xfc0618e17082a044483a801d004e0e2c0b68313224a04aa03ec01120c501be82b8d771ef627dc82d406d809601141d582b50a460094830404985da04c4099813502a6063412e807c807f421480c804900da00fc6c1806f00ca41cc5cd804880df00fc6c1800f0822105470f801b0c82080c03781bf012e0384839843307c205c45bb403f80fe00fc2088415264e387a01fd23520e610cc00c804908021ed43d9910d0e0e446c0ed81c9271a07bc70f801300ae025c01f80430a160f741fa83c9078612cc24e83a327d101fe024800d044e417c10b80b5004901b6073804480930124840806d00f20112036c04921021e14839806d0032006c6c181091c3d01b602480e32101012684484870092011478d93e904a244b470f84330036038483940498092003403f8f87000600646c1806d27ae41ca03fcf1b009200341d69089090e417c9f489d90006387c00c807f054e3f6203fcd831e360054102907307c201fc3d1406d890e4fa44fb4049a0be085c844806d2102023c022804901062d02024d05f05da0c0c7ec8549031e2e14024408f8f0a41cc1ad8083802a3c6a036d089090e01b4022843727d244b2036d08900da360c82f83251c3e004c0c481c880db417c007827707a641aa024c2ed05fe13bc8354045a02600ae0228e19005641ea022d07b008a41dc9c6801b01aa03848364045808a012400d802920ca41f43c2906d20b20bfc04c80dc808b0114024c02b1c3101163c2906d271a023a015c0490026416405b9077005648d40e493c700c641b40f7834104de4194911877705da4e440228f81253e41e4041800c8057416406a906d1e2a01b401540b78f0a41b406680b720f5037606680d520ed03366be83e1001e033483d86f10f56067c1e740d59afa404c78a849f13ee3e0483d80d5056e48f206ad065019a41ec6be907d090e003c08e9058819b404c83d808f811e4d7c78a40a383162ccc011857d0259023e3d58d7d011e41dc33383e1167a0f3c0518f80811f1eac6be83e1079e12cc92e84970936023c121406da0f60224809402b8f0a41dc24f80150756419416b8d7d202641ec015802513b241f470c82e505fe0114123806c8133076c938402b801a416478a802b25aa41e2015c6f10fa6404c564849f091a1624259879f00021c046418c7f03de033400d8e19013207c406a814f078600ac16981c10832105c07c875e81ab0f741f083d920d9033606586eb0e3e1bb491b81a703460114137828703aa4f448b280cd06363e0414a80f302d203ba069c6670cb20dc498140c381860392067c131030e04aa05ac00d07560eb411680b51249030e9c68011075e02340c240b988a641c205ac0b520da10dc83840b5887210d483c40a581d2029c05240b3a47a072c157805e815b072c04f82bb037501860dd80e903720db411481fb1bf1003605280b3015a3aac4f1849d001a3a940258ea300c200f4288848f0f9a1edca16840480c33a2c0598ea1015a3aac4f1849d00963a8c01380c11a3a370c2bf83e100c102ce05680d51d5502b60258ea3015a051a057c03d004d02b60068ea50a4602b46e193bd0f7245245648e5a815b02949b98e9f1cb60034752852315921f4c3bd92a1015e3a72054c31b271209a2052c0a9014a3b1407483ab037a3b046799243004a3adc14a82090b923b62054cea9000e3a62052ce99000e3aa40cd8d2b01be0f843d180811daa10cc766405b83360b1a006ce5b1d52029468e87851d420f8400680a91cd616cc000870100b6337a054c5b305e613640c08ea8814b051c12181c903b6180c8bc8ea8814312744f193e8812b0aa404a409b8026388204ac2b903fd02360cd8020810f00848064085a2a233c203bc007203d01d60098073802a3762035cf7b1efe01ac1508f8080d73da459d8f7f00d603547c4406b8f0a3e0c03584151bd6006c11b406b82223b72032c4332889007683989e320e900460238007028e0044224928f000e051c0018449252a0072008c007008e0eac0328011025e065c821849f021600940524065800e011c3c280ac80b706fc02cc1790a790156003802c80a3148c07a4047800e034201ec74f06d63182013c01900e602d2003c04b00a2291c013803d008e001c7974051808e00f40138f2f1e723c8c003801b25421904101911904de06fc0ed80df1a7a0f840288f43227201dc23f813f052a3b947308cb10089014601e80271e72011c79780070c82076c69e83e101be06fc101801b1e463d1410a940702961d6404b87a90f3a01bc56c8411096649841e14027804e291c035802704060304028805513c6468c2bc805880ab014402d803d004e080c0e48641037e4a84137801b00ca037c02a807501be04347928d370a46042c1f083bb0389014603d803d00b6009c10181c90c8206fc00d806525ea037c0288075846e3c82028c01b00d6014476f810d1dcd01967a08f2b1ea606546a2405b807a009c10181c90c8206fc0238f2d1e3e34e40ca8f3280ab3c9c0fc8f4a804f015404d803d008e3cb46ee8f1f004e07240f7841500b63cca01ec0650036038401e4065807a015602382d7004d00f60358047007a0154950864104de01d485a9097002a03040ed8da10cce019404290d1093e04fc02285d11f3e0af40b4865702b61b1c33c8154810b01ac023807b00a206d203ac087007a) (q (ReplayFast.packedGroup 6 0x66c0e58058803f1e140239068802b007c3c280471e2200541ad808a803f00b4040802d0b661e1400f819b03960164861401f805a066c00f82590245007e5f1802c801f00cc071400d80aa007c017905d005a00ec6bb800f07c208f4015846b001900ae0158001075e276405b80671c263f34787830101d645a2017c01f008600bc03a803701bd00be1d78001003e00b402d804300e20fec017800d13b202dc001806705fe00646818d591a6a04dc62c80fd245a19940f7820904de05f2017c17704ee12cc017407180e23602021c05b005a007c02283af00f212cc4ec80750dce0d6c41587091b0238741ee80190392076c20a804303de49da03cc01f008a00b400f83af13b201d400f835b1c3a027415a405b803e00b41d7800f07c21bc43de879f105612cc025804506b6043c4ec8e1c805f32f4011401f8002016c0164001803e00bc0168be30002007c01780bf0059000600f802f005a028c041819b039616cc03c878501221b9c3db80012236105415a92730a22363c24c83e101d9028e060802e81230164852408380f2007c017802d0106066c0e5878500b238b2041c079003e00bc016819b01ce02446824079805e1bb43b3801f005a072c6798295248608240f481ef00ef02f40d0406b816a3912017c06b0f0a007c063802f17c63892035c02f003e1e141d7807700d6037c0938a191c8901de00f8be3018d01ae00f819b018d012610f8221063500be2d9878500d6012c84b909f203e007c01780771b12002c37686f10ef21ef47908249277a33cc7ef8511052a012413240778f0a01ac01d901e80d7007c3c2806b05fe02d499d83231ad501ae00f8785207e1e1415580ad21c5007e03c802f0f0a007c0358011008a404403b878501063f4470b80a31af6006400980050189028e3c280831fa2385c63e8c7900161bc437688250ece1de4002802305fe46fc9539265053a0a6411881f317061054419913d056a14643c280b90d4e087433f40838f0a385c1d782b50a52009483a40778022007c3c2806b202201dc00d8785046e41d404192a104de04fa03bc01f0f0a004400a8f1280d7007c3c290570f0a01da00fc06b003e01546bb803b014501ae02a803f008a007c03581231b02030c70e82b5005a144400c8237015e008a035c013002a037c0618dd8803f01ac007802d003e1e141d783e1105612cc069802506ba0162062c237004501ae02a803e805f01ac03c802f00563dc2017c06b00f23e3c017802d016a16cc7d640c1810200b205bc0450b96008a035c0c11f26030403580b7024e16cc7db40c180d60d6c017406b80d602dc05fc19b01bd02de0358007167600bc1ad8f84816b072c2b1812680d700b4017c487005e121c0358785075e066c4ec8d4b1bde002c3768785075e3e343b38779252211847d240b1830200fa03ec78500f9028e3c2900d00aa407a050c3db231602fc22a409b883e3fca04cc005004500a601480bb1fa1025e044803e811f0014198402b800e00aa011c0230117012c0224023a036008c6c2938d1c42026c91a907501fe421a011d0870096011411e90750046022c71040238096011420a9087047a41d4007878521063c7401181ac81170eac4ec901a810700147e8407f893a036a03dcfeb241a42d2035c02d032100be03580070321008e24f9082802f41cc011906320220c94950804520ae3c4c137849f154a3f4400b898120e9008e9b99010800b01ec002807f004500162fc80990bf2050403d803f000a01ec82a89e300f600140508e15008a10540098083012e121c2fc802f01ae468c74f81ef20d210cc59f91230116199c7be808f05da481494f40a1800a01ec04192d9008a030c6bc823d20d10266643811e812f16cc04b808f00f600142fc8c8720cd025e04785f9190e01ec011c5f90282008a041c07b0105023e047807b8bf20134023403d82fe170c0a84023808a00f4011803f0d523184176807b015e3a04062407b807e008c63082ed0d52037c06240739e2e005493286e703de1edc8d1841124e641fa011c03f0a96028429c85110106278c354802309521414283864504de01cc78b801500f63e0c51192b1001901ee1ce8b491afe10d487c800c80e7152c0508511091e1f343db89e30a7212a428380230106100c2028411086a468c006820321f2288c9188a331ed1015e9c680de807b015c04785b3007e1aa400e803d03fe0a14338864480af01cc009808f008a020c28885390a96028420a93bd0f661ee4383911b229200fc1e1848f13c600741ee83e11afe12a40f781db0a0e050c02b4073811e01cc03d8e1a80e7023c0228083090e4e446f5803f003a07ec100807301ae003494f839f016248ea047c02d010717e4026801700ff047c029c5dd004900760b189e2802f404400b906f00a6385c1928203008a41cc78991a308220072029c017202219cc03f8053008901fe83780291e25005e03d9010800b17e400b800501a1014e1d690750bfa2072014c4150039009e065830f00a600a200ed073093e024c0139063003a003482b907502ea41c2013d01126e6293470b825120e9007624f801d018635ec80880c104064a841378111073a41d47bf85f90d520404189824113b22c644ff8694803b404470b8015090e009c6bd801d1efe0ad42888049009d0076013848702ce0444051801c804f) (ReplayFast.packedGroup 5 0x5c00285f9011e032402682ed00160064010802985b23f3a010c001009d00660018001011e0bb400380730089005e000800700464c846bf80171c36105400c9067050648f413582ed06ca41fc02080651faa002c0138069009a07ec30380a88033000c000811c802f000c000800700364dcc11b9066802b00040018007007e018c0098045271a07249e381ef04de005400b8023195a419c1288e14802f000400181c903de499c047401580064f1c1378007007e07240f780631e2205243bb8023000a3bba009c05700290046008800100420612001c119000e00ac7878001002e0464014802b0032002c00180071aee0f84009849f00de48ec333809f057a012c32b8659008a1b1c2598085004500ae00680298232001c0098031007d000e00080190016000c02a80868007001c0cd8003008a001c0cd8017271a384c7878415093e02ec04980991f99000e009800280330384009c1190026006c00c8007002e35dc709806d00160f840258045020e4172009c00d0052005c52e801300163ca484980191b2233cc921836d052a072c50a81cf1f2a07fc02e86e48027005c52e81cb003236441f09401002500a60de8007012d005e00090ab0002408c003800d20b5004e00090ab23963e52005c0010016008402390108017005c00580131c62001c70b802f1c8601ac00080170016004c7188e3f009638f401780d9000a37ea009c017000e002c0de8e16801700040058029002642dc0e58cf3055e017c86d4013805200ac00980b31e7d00ae009800b1e59004e0058013082a04440158037217900ae0de80288027004c014c0010096001c022906f082a00a478940138016012c0de90b48017004c003800b007e00ac01180070016012c022801304a23c4a015c00700960114017800501b23f42005c25b0056002a009c0130002001c837802f0bba009409390dc8017014c01d8033001600bc006812721c500b60168cf28077000402590b7216a105401b90bd04a23cb201bc001009642dc002807f00f500ce6ca802f0026177409380251b51005e000800717c6005c837402f800242640af80012132001c82b804b212e072c2ee80250c82427c1228e24805b0a54104801e80570004046401fa2ca1bb41378767222a0682007c2010341003600080a70041000600081bd002206140008089000200440de803e8003003c006801f000e01f400085b305e61364058401f801a003c03e80010b660bcc26c81810f0a40f2007c00d0f0a007c00780012055007e3c2800d003e00ac85d401f8062002400081cb19e60a5404a8076802b001c03a400d801a00548668015003e00b4015c5b30f0a))) (q (ReplayFast.packedGroup 4 0x10541338fee801f02940de8012800b0eac4ec8005001d004e00c83ab13b200140cd8081001f490c007836d1882004c0558ca3014100660cd80190012000c06f8ef30dda1d9c5478f3726223cca00cc009010200049218209039619040cd80df263e006402881ef01360074030401f802233cc0034019a4a2000a00bc007002233cc00b82ab24860124143827f0bba066c5f1829504de082409c8be106860064011802501be00840988511003e00041078f9d073a28bc79840218002009c010820f1f3a000c1ce86ef1e6d009e000801f041e3d741ce8ef2803f000c0e5801e8047000c921820903960a5406f81250046009c00f8ff0804f0004010820f13a23cd2011d243041237fc71c8021a466000a00cc5dd01be00946ce8003024e36f200bc2ab0396490c0d0822103fd005688b8002801300c40048003039600b4921400f822a072c9218cf306ce108c0078318802702ac01e80ce800f004402580010026001c01f8015002e3c5c0018007008a0064010800501b23bba010c007008a008c291802100360ad46ec4021846e000a00cc0070032008c29180211e22000c003828326e609ac6ec82ed004e10540ab4021800e3bbc0038f11050648f49b9826b06ca376418e84150d6a4f9401a40198002001c00280c90051005e0008007008a) (q (ReplayFast.packedGroup 2 0x1400581bd001a029414a82bf0002000c0cd80df0dda1bc43bc87d30f3e00249c88d5315fe30ac6178f9d07c227d42468a2f0786049c00a80388013000406f86f10f5636d409e90f0800b0004003801f002e004400780050062006c0de80091c6900160de80010336037c0078009151e432c04090bf000a) (ReplayFast.packedGroup 0 0x440038017003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36371 : (runProg 6 (evenMask 217) (s36371,get4 s36371 0) p36371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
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
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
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
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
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
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h69 h73 h74 h85 h98 h116 h118 h119 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s36371 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3828,(R Z7465 u58 58),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u118 Z1139 118),Z4774,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6154 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2763 118),Z6945,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4090,(R Z7615 u58 58),(R (R Z323 u3 3) u5 5)⟩,⟨Z1340,Z5071,Z1340,Z1340⟩,⟨(R u112 Z2074 112),Z6418,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7073,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z591,Z4322,Z591,Z591⟩,⟨Z1485,Z5436,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R Z6717 u18 18),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,(R (R Z7204 u18 18) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z777,Z4554,Z777,Z777⟩,⟨(R u32 Z1633 32),Z5837,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z6814 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3572,Z7324,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3870,(R (R Z7504 u18 18) u85 85),Z158⟩,⟨Z1191,Z4858,Z1191,Z1191⟩,⟨(R u118 Z1958 118),(R Z6231 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2797,Z6970,Z2797,Z2797⟩⟩,⟨⟨Z378,Z4150,(R Z7660 u85 85),Z378⟩,⟨Z1377,Z5139,Z1377,Z1377⟩,⟨(R Z2159 u58 58),(R Z6463 u85 85),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3180 u54 54) u58 58),Z7098,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4386,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1518 u85 85),Z5558,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2311,Z6737,Z2311,Z2311⟩,⟨Z3418,(R (R Z7229 u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R Z931 u114 114),Z4622,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1654 96),Z5970,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),Z6848,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3642,(R Z7366 u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3886,(R Z7539 u18 18),(R Z189 u67 67)⟩,⟨(R u32 Z1219 32),Z4911,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z6322,Z2004,Z2004⟩,⟨Z2991,(R Z7005 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z472,Z4210,(R Z7708 u119 119),Z472⟩,⟨Z1407,Z5185,Z1407,Z1407⟩,⟨(R Z2214 u59 59),(R Z6524 u58 58),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3235,(R Z7125 u58 58),Z3235,Z3235⟩⟩,⟨⟨Z695,Z4438,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5652,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2335,(R (R Z6760 u74 74) u119 119),Z2335,Z2335⟩,⟨Z3455,(R Z7264 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z4682,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6046 u18 18),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u48 Z2471 48),(R Z6887 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3672,(R Z7402 u18 18),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z288,Z4034,(R Z7577 u85 85),Z288⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5003,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R Z6372 u18 18),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7045 u74 74),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z544,Z4262,(R Z7793 u119 119),Z544⟩,⟨(R u96 Z1450 96),Z5277,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2235 123),(R Z6618 u58 58),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3318,(R Z7177 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z747,Z4498,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5745,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R Z6789 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3519,Z7299,Z3519,Z3519⟩⟩,⟨⟨Z1036,Z4734,Z1036,Z1036⟩,⟨(R u34 Z1822 34),(R Z6102 u74 74),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2517 113),(R Z6909 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3737,(R Z7426 u85 85),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3832,(R Z7485 u119 119),Z35⟩,⟨Z1148,Z4805,Z1148,Z1148⟩,⟨(R Z1919 u69 69),(R Z6174 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 Z2770 118),(R Z6951 u18 18),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z336,Z4106,(R Z7631 u58 58),Z336⟩,⟨(R Z1354 u74 74),Z5097,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2084,Z6424,Z2084,Z2084⟩,⟨Z3141,Z7081,Z3141,Z3141⟩⟩,⟨⟨(R Z613 u74 74),Z4338,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1498,Z5463,Z1498,Z1498⟩,⟨(R u112 Z2285 112),Z6722,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,(R (R (R Z7211 u18 18) u74 74) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4570,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z5864,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z6820 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3596,Z7331,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3874,(R (R Z7511 u18 18) u85 85),(R Z162 u3 3)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4868,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u118 Z1970 118),(R Z6278 u119 119),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6975 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z383,Z4162,(R (R Z7669 u85 85) u119 119),Z383⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6467 u85 85),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u118 Z3189 118),(R Z7104 u58 58),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z660,Z4396,Z660,Z660⟩,⟨(R u32 Z1522 32),Z5579,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z6744 u119 119),Z2315,Z2315⟩,⟨Z3432,(R (R (R Z7235 u58 58) u74 74) u85 85),Z3432,Z3432⟩⟩,⟨⟨Z936,Z4634,Z936,Z936⟩,⟨(R u96 Z1658 96),Z5986,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z6855,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3649,(R Z7373 u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z247,Z3986,(R (R Z7548 u18 18) u119 119),Z247⟩,⟨(R u96 Z1235 96),Z4926,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z6346,Z2016,Z2016⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7012 u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z480 u9 9),Z4218,(R Z7715 u58 58),(R Z480 u9 9)⟩,⟨(R u32 Z1419 32),Z5198,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2223 123),Z6574,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3256 123),Z7145,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z717,Z4454,Z717,Z717⟩,⟨(R u96 Z1560 96),Z5701,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R Z6767 u85 85),Z2339,Z2339⟩,⟨Z3463,(R Z7271 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z1018,Z4696,Z1018,Z1018⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6054 u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6892,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3697,(R (R Z7408 u18 18) u58 58),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z293,Z4050,(R Z7584 u119 119),Z293⟩,⟨(R (R Z1304 u73 73) u121 121),Z5028,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨(R u48 Z2045 48),(R (R Z6388 u18 18) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 Z3081 123),Z7053,(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4278,Z7802,(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5304,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R Z6640 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3322,(R (R Z7185 u58 58) u74 74),Z3322,Z3322⟩⟩,⟨⟨Z762,Z4512,Z762,Z762⟩,⟨(R u96 Z1601 96),Z5767,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z6795 u18 18),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3525,(R Z7307 u18 18),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4742,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1843 u52 52),(R Z6114 u18 18),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2672 116),(R Z6916 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3760,(R Z7433 u85 85),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3860,(R Z7492 u18 18),(R u1 Z40 1)⟩,⟨Z1159,Z4821,Z1159,Z1159⟩,⟨Z1924,(R (R Z6186 u74 74) u85 85),Z1924,Z1924⟩,⟨(R u118 Z2780 118),(R Z6958 u18 18),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4122,(R (R Z7639 u85 85) u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1358 u74 74),Z5106,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6440 u58 58),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3151,(R Z7086 u18 18),Z3151,Z3151⟩⟩,⟨⟨Z618,Z4354,Z618,Z618⟩,⟨Z1505,Z5502,Z1505,Z1505⟩,⟨Z2295,(R Z6728 u58 58),Z2295,Z2295⟩,⟨Z3392,(R Z7216 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4586,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z5872,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R Z6826 u58 58) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3616,(R Z7336 u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z180,Z3878,(R (R Z7518 u18 18) u119 119),Z180⟩,⟨(R u32 Z1203 32),Z4888,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1988,(R Z6294 u18 18),Z1988,Z1988⟩,⟨(R (R Z2866 u52 52) u54 54),Z6983,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z395,Z4178,(R (R Z7684 u85 85) u119 119),Z395⟩,⟨(R u123 Z1399 123),Z5158,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6482 u58 58) u85 85),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R u118 Z3193 118),(R Z7110 u85 85),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4406,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5586,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,(R Z6749 u74 74),Z2327,Z2327⟩,⟨Z3439,(R Z7241 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4650,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1723 34),Z6026,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2453,Z6862,Z2453,Z2453⟩,⟨Z3660,(R Z7380 u58 58),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z267,Z4002,(R (R Z7563 u18 18) u119 119),Z267⟩,⟨(R u96 Z1242 96),Z4942,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,(R (R Z6356 u18 18) u85 85),Z2025,Z2025⟩,⟨(R u123 Z3035 123),Z7021,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z512,Z4230,Z7769,Z512⟩,⟨(R u32 Z1426 32),Z5230,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2227 123),(R Z6590 u58 58),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7154 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z723 u74 74),Z4470,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5720,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R Z6775 u119 119),Z2343,Z2343⟩,⟨Z3498,(R (R (R Z7287 u58 58) u74 74) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u116 Z1025 116),Z4708,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6073,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6898 u58 58),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3704,Z7414,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4064,(R Z7601 u119 119),(R Z297 u69 69)⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨(R u112 Z2058 112),(R (R Z6392 u18 18) u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3093 116),Z7059,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4290,(R (R Z7827 u58 58) u119 119),(R (R Z564 u67 67) u73 73)⟩,⟨Z1473,Z5342,Z1473,Z1473⟩,⟨(R u48 Z2254 48),(R (R Z6692 u58 58) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R (R Z7190 u74 74) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z766,Z4526,Z766,Z766⟩,⟨(R u96 Z1605 96),Z5795,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z6802 u18 18) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3553,(R Z7312 u18 18),Z3553,Z3553⟩⟩,⟨⟨Z1098,Z4754,Z1098,Z1098⟩,⟨Z1853,(R Z6122 u85 85),Z1853,Z1853⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6924,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3764,(R Z7441 u58 58),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3864,(R (R Z7498 u18 18) u58 58),(R u65 Z64 65)⟩,⟨Z1165,Z4837,Z1165,Z1165⟩,⟨(R u34 Z1942 34),(R (R Z6222 u58 58) u74 74),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6963,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z354,Z4138,(R Z7653 u85 85),Z354⟩,⟨Z1363,Z5117,Z1363,Z1363⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6457 u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3156 u121 121),(R (R Z7092 u18 18) u58 58),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z634,Z4370,Z634,Z634⟩,⟨(R Z1514 u85 85),Z5541,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2303,Z6733,Z2303,Z2303⟩,⟨Z3399,(R (R Z7223 u74 74) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z920,Z4606,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5956,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6832,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3620,Z7344,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z185,Z3882,(R Z7532 u18 18),Z185⟩,⟨(R u32 Z1212 32),Z4902,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,Z6306,Z1996,Z1996⟩,⟨(R u116 Z2885 116),(R Z6989 u58 58),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z404,Z4194,(R Z7701 u119 119),Z404⟩,⟨Z1403,Z5173,Z1403,Z1403⟩,⟨Z2204,Z6506,Z2204,Z2204⟩,⟨Z3207,(R Z7117 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z678,Z4422,Z678,Z678⟩,⟨(R u96 Z1546 96),Z5624,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2331,(R Z6753 u74 74),Z2331,Z2331⟩,⟨Z3449,(R Z7257 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4666,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6036 u74 74),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u48 Z2460 48),(R (R Z6878 u58 58) u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3666,(R Z7396 u58 58),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z284,Z4018,(R Z7570 u85 85),Z284⟩,⟨Z1250,Z4992,Z1250,Z1250⟩,⟨(R Z2029 u119 119),(R Z6368 u18 18),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R (R Z7039 u18 18) u74 74),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z531,Z4246,(R Z7778 u119 119),Z531⟩,⟨(R u96 Z1440 96),Z5264,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2231 123),Z6602,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7171 u58 58),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z739,Z4486,Z739,Z739⟩,⟨(R u32 Z1577 32),Z5731,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,Z6780,Z2347,Z2347⟩,⟨Z3505,Z7294,Z3505,Z3505⟩⟩,⟨⟨(R u116 Z1030 116),Z4720,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6086 u119 119),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),(R Z6904 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3719,(R Z7420 u58 58),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z309,Z4074,(R Z7608 u119 119),Z309⟩,⟨(R (R Z1333 u18 18) u58 58),Z5065,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u112 Z2067 112),Z6413,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3115,(R Z7068 u18 18),Z3115,Z3115⟩⟩,⟨⟨Z580,Z4306,Z580,Z580⟩,⟨Z1477,Z5416,Z1477,Z1477⟩,⟨(R u48 Z2261 48),(R Z6707 u58 58),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,(R (R Z7198 u74 74) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z772,Z4538,Z772,Z772⟩,⟨Z1624,Z5815,Z1624,Z1624⟩,⟨(R u112 Z2385 112),Z6807,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3560,(R Z7319 u18 18),Z3560,Z3560⟩⟩,⟨⟨Z1133,Z4763,Z1133,Z1133⟩,⟨(R Z1866 u98 98),Z6138,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6935,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3824,(R Z7458 u58 58),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7467,(R u65 Z22 65)⟩,⟨(R u118 Z1140 118),Z4775,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6156 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2764 118),(R (R Z6947 u18 18) u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4094,Z7617,(R (R Z326 u3 3) u5 5)⟩,⟨Z1342,Z5072,Z1342,Z1342⟩,⟨(R u112 Z2076 112),Z6419,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7074,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z599,Z4326,Z599,Z599⟩,⟨Z1486,Z5441,Z1486,Z1486⟩,⟨(R u112 Z2279 112),Z6718,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3352,(R (R Z7206 u18 18) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4558,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1634 32),Z5849,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2390 112),(R Z6815 u58 58),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3589,Z7325,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3871,(R (R Z7505 u18 18) u85 85),Z159⟩,⟨(R Z1195 u85 85),Z4861,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1959,(R Z6238 u18 18),Z1959,Z1959⟩,⟨Z2807,(R Z6971 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z379,Z4154,(R (R Z7663 u85 85) u119 119),Z379⟩,⟨Z1381,Z5141,Z1381,Z1381⟩,⟨Z2165,(R Z6464 u85 85),Z2165,Z2165⟩,⟨(R Z3181 u58 58),Z7099,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z647,Z4390,Z647,Z647⟩,⟨Z1519,Z5561,Z1519,Z1519⟩,⟨Z2312,Z6739,Z2312,Z2312⟩,⟨Z3424,(R (R Z7230 u74 74) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R Z932 u114 114),Z4626,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u96 Z1655 96),(R Z5974 u18 18),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z6849,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3644,(R Z7367 u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3974,(R (R Z7542 u18 18) u119 119),(R Z190 u67 67)⟩,⟨(R u32 Z1221 32),Z4912,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6324,Z2007,Z2007⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7006 u58 58),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z475,Z4212,(R Z7709 u58 58),Z475⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2217,Z6530,Z2217,Z2217⟩,⟨(R Z3236 u59 59),(R Z7141 u119 119),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z697,Z4442,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5679,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,(R (R Z6761 u58 58) u74 74),Z2336,Z2336⟩,⟨Z3456,(R Z7265 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R Z1014 u52 52),Z4686,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6048 u18 18),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2472 112),Z6888,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3675,(R Z7403 u18 18),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z289,Z4038,Z7579,Z289⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5005,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R (R Z6385 u18 18) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z7049 u74 74) u119 119),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z545,Z4266,(R Z7795 u58 58),Z545⟩,⟨(R u96 Z1451 96),Z5280,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,(R Z6619 u58 58),Z2237,Z2237⟩,⟨Z3319,(R Z7179 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z748,Z4502,Z748,Z748⟩,⟨(R u32 Z1582 32),Z5746,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6792,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3521,Z7300,Z3521,Z3521⟩⟩,⟨⟨Z1044,Z4737,Z1044,Z1044⟩,⟨Z1825,(R Z6104 u74 74),Z1825,Z1825⟩,⟨(R u113 Z2520 113),(R Z6910 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3756,(R Z7427 u85 85),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7487 u58 58),(R u1 Z36 1)⟩,⟨Z1149,Z4812,Z1149,Z1149⟩,⟨(R Z1920 u69 69),(R (R Z6178 u18 18) u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u118 Z2774 118),(R Z6952 u18 18),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z346,Z4110,(R Z7634 u85 85),Z346⟩,⟨Z1355,Z5100,Z1355,Z1355⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6433 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3145,(R Z7082 u18 18),Z3145,Z3145⟩⟩,⟨⟨(R Z614 u74 74),Z4342,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1499,Z5492,Z1499,Z1499⟩,⟨(R u112 Z2286 112),Z6723,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3380,(R (R (R Z7212 u18 18) u58 58) u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4574,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z5868,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z6821 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3613,(R Z7332 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3875,(R Z7513 u18 18),(R Z163 u3 3)⟩,⟨(R Z1199 u119 119),Z4875,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1972 u98 98),(R Z6281 u58 58),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2840,(R (R Z6978 u85 85) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z386,Z4166,(R (R Z7670 u58 58) u85 85),Z386⟩,⟨(R u123 Z1395 123),Z5146,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2185 u74 74),(R Z6468 u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3190,Z7106,Z3190,Z3190⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4398,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5580,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,(R Z6745 u58 58),Z2318,Z2318⟩,⟨Z3433,(R (R Z7237 u74 74) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z941,Z4638,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5987,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2435 112),Z6856,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3651,(R Z7374 u58 58),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z261,Z3990,(R (R Z7549 u18 18) u58 58),Z261⟩,⟨(R u96 Z1236 96),Z4927,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,(R Z6352 u18 18),Z2018,Z2018⟩,⟨(R Z2998 u114 114),(R Z7013 u58 58),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z481 u9 9),Z4222,Z7717,(R Z481 u9 9)⟩,⟨(R u32 Z1420 32),Z5211,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2224,(R Z6585 u119 119),Z2224,Z2224⟩,⟨(R Z3261 u119 119),(R Z7148 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z719 u74 74),Z4458,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1561 96),Z5704,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,Z6770,Z2340,Z2340⟩,⟨Z3464,(R (R Z7274 u74 74) u119 119),Z3464,Z3464⟩⟩,⟨⟨(R u116 Z1019 116),Z4698,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6058,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2476 112),Z6893,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3699,(R Z7410 u18 18),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4054,(R Z7585 u58 58),(R Z294 u69 69)⟩,⟨(R (R Z1305 u73 73) u121 121),Z5050,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨(R u48 Z2047 48),(R (R Z6389 u18 18) u58 58),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7055,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4282,(R (R Z7812 u58 58) u119 119),(R (R Z560 u67 67) u73 73)⟩,⟨Z1463,Z5305,Z1463,Z1463⟩,⟨(R u48 Z2248 48),(R Z6642 u58 58),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3323,(R Z7187 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z763,Z4514,Z763,Z763⟩,⟨(R u96 Z1602 96),Z5782,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z6797 u18 18),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3528,(R (R Z7308 u18 18) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4743,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1850 116),(R Z6115 u18 18),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2673 116),Z6919,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3761,Z7435,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3861,(R Z7493 u18 18),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1160,Z4825,Z1160,Z1160⟩,⟨(R u34 Z1925 34),(R Z6190 u74 74),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6959 u85 85),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z351 u67 67),Z4126,(R (R Z7640 u58 58) u85 85),(R Z351 u67 67)⟩,⟨(R Z1359 u74 74),Z5107,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2110,(R Z6450 u85 85),Z2110,Z2110⟩,⟨(R Z3152 u121 121),(R Z7087 u18 18),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z621,Z4358,Z621,Z621⟩,⟨Z1508,Z5505,Z1508,Z1508⟩,⟨Z2300,Z6730,Z2300,Z2300⟩,⟨Z3394,(R Z7218 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4590,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1647 96),Z5895,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z6828 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3617,(R (R Z7339 u85 85) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z181,Z3879,(R (R Z7519 u18 18) u58 58),Z181⟩,⟨(R u32 Z1206 32),Z4896,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1989,Z6298,Z1989,Z1989⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6984,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z398,Z4182,(R (R Z7686 u58 58) u85 85),Z398⟩,⟨Z1400,Z5160,Z1400,Z1400⟩,⟨Z2189,(R (R Z6484 u58 58) u85 85),Z2189,Z2189⟩,⟨(R u118 Z3201 118),(R Z7111 u85 85),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4410,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5603,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,(R (R Z6750 u18 18) u74 74),Z2328,Z2328⟩,⟨Z3445,(R (R Z7244 u74 74) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4654,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6030,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2456 48),(R Z6865 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3661,Z7382,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4006,(R (R Z7565 u18 18) u58 58),(R Z268 u5 5)⟩,⟨(R u96 Z1244 96),Z4957,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2026 u119 119),(R Z6358 u18 18),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u123 Z3044 123),(R (R Z7031 u58 58) u119 119),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z518,Z4234,(R Z7772 u119 119),Z518⟩,⟨(R u32 Z1430 32),Z5237,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,Z6597,Z2228,Z2228⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7157,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z724,Z4474,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5724,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,(R Z6776 u58 58),Z2344,Z2344⟩,⟨Z3500,(R (R Z7289 u74 74) u119 119),Z3500,Z3500⟩⟩,⟨⟨Z1027,Z4710,Z1027,Z1027⟩,⟨Z1796,Z6074,Z1796,Z1796⟩,⟨(R u112 Z2480 112),Z6900,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3706,Z7415,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4066,(R Z7602 u58 58),(R Z298 u69 69)⟩,⟨Z1313,Z5062,Z1313,Z1313⟩,⟨(R u112 Z2061 112),(R Z6400 u18 18),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3105,Z7060,Z3105,Z3105⟩⟩,⟨⟨Z565,Z4294,(R Z7829 u119 119),Z565⟩,⟨Z1474,Z5362,Z1474,Z1474⟩,⟨(R u48 Z2255 48),(R Z6700 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R Z7191 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z767,Z4530,Z767,Z767⟩,⟨(R u96 Z1606 96),Z5800,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z6803 u18 18) u58 58),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3555,(R Z7313 u18 18),Z3555,Z3555⟩⟩,⟨⟨Z1103,Z4757,Z1103,Z1103⟩,⟨(R u116 Z1854 116),(R Z6124 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6925,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3820,Z7443,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7500 u18 18),(R u65 Z67 65)⟩,⟨Z1167,Z4852,Z1167,Z1167⟩,⟨(R Z1948 u54 54),(R (R Z6224 u58 58) u74 74),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6964,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z356,Z4142,(R (R Z7656 u85 85) u119 119),Z356⟩,⟨Z1371,Z5122,Z1371,Z1371⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6458 u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3157 u121 121),(R Z7094 u18 18),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4374,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1515,Z5543,Z1515,Z1515⟩,⟨Z2304,(R Z6734 u18 18),Z2304,Z2304⟩,⟨Z3412,(R (R Z7224 u58 58) u74 74),Z3412,Z3412⟩⟩,⟨⟨Z921,Z4610,Z921,Z921⟩,⟨(R u96 Z1651 96),Z5958,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R Z6835 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3632,Z7345,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z186,Z3883,(R (R Z7535 u18 18) u119 119),Z186⟩,⟨(R u32 Z1215 32),Z4903,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1999,Z6314,Z1999,Z1999⟩,⟨Z2984,Z6991,Z2984,Z2984⟩⟩,⟨⟨Z405,Z4198,(R Z7702 u58 58),Z405⟩,⟨(R u123 Z1404 123),Z5176,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2207,Z6508,Z2207,Z2207⟩,⟨Z3211,Z7119,Z3211,Z3211⟩⟩,⟨⟨Z680,Z4426,Z680,Z680⟩,⟨(R u96 Z1547 96),Z5636,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R Z6755 u74 74),Z2332,Z2332⟩,⟨Z3451,(R Z7258 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4670,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z6038,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u48 Z2462 48),(R Z6880 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3668,(R Z7398 u18 18),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z285,Z4022,(R Z7571 u85 85),Z285⟩,⟨Z1254,Z4996,Z1254,Z1254⟩,⟨Z2030,(R Z6369 u18 18),Z2030,Z2030⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7040 u74 74),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4250,(R Z7779 u58 58),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5265,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2232 123),(R Z6613 u119 119),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7174 u18 18) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z740,Z4488,Z740,Z740⟩,⟨(R u32 Z1578 32),Z5733,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R Z6781 u85 85),Z2348,Z2348⟩,⟨Z3506,(R Z7295 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u116 Z1031 116),Z4722,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6088 u119 119),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z6905 u74 74) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3721,Z7422,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z310,Z4078,(R Z7609 u58 58),Z310⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u112 Z2070 112),Z6414,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3121,Z7069,Z3121,Z3121⟩⟩,⟨⟨Z587,Z4310,Z587,Z587⟩,⟨Z1480,Z5417,Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R Z6708 u58 58),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,(R Z7201 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z773,Z4542,Z773,Z773⟩,⟨(R u32 Z1627 32),Z5816,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),Z6809,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3561,(R Z7320 u85 85),Z3561,Z3561⟩⟩,⟨⟨(R u118 Z1134 118),Z4767,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1871,Z6140,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6937,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3825,Z7460,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7473,(R u65 Z23 65)⟩,⟨(R u118 Z1141 118),Z4779,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6158 u58 58),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2768 118),(R Z6948 u18 18),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z334,Z4098,(R (R Z7627 u58 58) u119 119),Z334⟩,⟨Z1348,Z5078,Z1348,Z1348⟩,⟨Z2079,Z6420,Z2079,Z2079⟩,⟨Z3134,Z7075,Z3134,Z3134⟩⟩,⟨⟨Z600,Z4330,Z600,Z600⟩,⟨Z1489,Z5453,Z1489,Z1489⟩,⟨(R u112 Z2280 112),(R Z6719 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3357,(R (R Z7207 u18 18) u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4562,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1638 32),Z5852,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2399,Z6817,Z2399,Z2399⟩,⟨Z3591,(R Z7328 u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3872,(R (R (R Z7508 u18 18) u85 85) u119 119),Z160⟩,⟨(R (R Z1196 u85 85) u119 119),Z4862,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u118 Z1960 118),(R Z6246 u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6973 u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z380,Z4158,(R (R Z7664 u58 58) u85 85),Z380⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨Z2168,(R Z6465 u85 85),Z2168,Z2168⟩,⟨(R Z3182 u54 54),Z7100,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z648,Z4392,Z648,Z648⟩,⟨(R u32 Z1520 32),Z5565,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,Z6740,Z2313,Z2313⟩,⟨Z3427,(R (R Z7231 u74 74) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R Z933 u114 114),Z4630,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u96 Z1656 96),(R Z5981 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),(R Z6852 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3645,Z7369,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3978,(R (R Z7543 u18 18) u58 58),(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),Z4916,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,(R Z6334 u119 119),Z2010,Z2010⟩,⟨(R (R Z2994 u114 114) u121 121),Z7008,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z476,Z4214,Z7711,Z476⟩,⟨(R u32 Z1414 32),Z5189,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2218 123),Z6570,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3249 123),(R Z7142 u58 58),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z705,Z4446,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5686,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,(R Z6763 u74 74),Z2337,Z2337⟩,⟨Z3460,(R (R Z7268 u74 74) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4690,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z6889 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3680,(R Z7404 u18 18),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z290,Z4042,Z7580,Z290⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5006,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R (R Z6386 u18 18) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R Z7050 u58 58) u74 74),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z548,Z4270,(R Z7799 u119 119),Z548⟩,⟨(R u96 Z1452 96),Z5287,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R Z6620 u58 58),Z2242,Z2242⟩,⟨Z3320,(R Z7180 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z749,Z4506,Z749,Z749⟩,⟨(R u96 Z1599 96),Z5749,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R Z6793 u18 18),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3522,(R Z7303 u119 119),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4740,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u34 Z1831 34),Z6106,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R Z6913 u74 74) u119 119),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3758,(R (R Z7430 u85 85) u119 119),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7489 u18 18) u85 85),(R u1 Z37 1)⟩,⟨Z1151,Z4817,Z1151,Z1151⟩,⟨(R Z1922 u69 69),(R (R Z6180 u18 18) u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u118 Z2775 118),(R (R Z6955 u18 18) u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4114,(R Z7635 u85 85),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1356 u74 74),Z5101,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6434 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3146,(R (R Z7083 u18 18) u85 85),Z3146,Z3146⟩⟩,⟨⟨Z616,Z4346,Z616,Z616⟩,⟨Z1502,Z5499,Z1502,Z1502⟩,⟨(R u112 Z2287 112),Z6724,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,(R (R Z7214 u18 18) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4578,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z5870,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R Z6822 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3614,(R Z7334 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3876,(R Z7514 u18 18),(R Z164 u3 3)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4878,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1977,(R Z6282 u58 58),Z1977,Z1977⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R Z6979 u58 58) u85 85),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z389,Z4170,(R Z7672 u85 85),Z389⟩,⟨(R u123 Z1396 123),Z5147,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z6478 u85 85) u119 119),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3191,(R Z7107 u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4402,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z5582,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2319,Z6747,Z2319,Z2319⟩,⟨Z3434,(R Z7239 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4642,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6002,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2436 112),(R Z6859 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3654,Z7376,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z262,Z3994,(R Z7551 u18 18),Z262⟩,⟨(R u96 Z1238 96),Z4929,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,(R (R Z6353 u18 18) u85 85),Z2021,Z2021⟩,⟨(R u123 Z3031 123),Z7015,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z483 u9 9),Z4224,(R (R Z7727 u58 58) u119 119),(R Z483 u9 9)⟩,⟨(R u32 Z1424 32),Z5213,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u123 Z2225 123),(R Z6586 u119 119),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3264,(R Z7149 u58 58),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u74 74),Z4462,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1570,Z5706,Z1570,Z1570⟩,⟨Z2341,Z6771,Z2341,Z2341⟩,⟨Z3465,(R (R Z7275 u58 58) u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u116 Z1022 116),Z4702,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6066,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6894,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3701,(R Z7411 u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4058,Z7597,(R Z295 u69 69)⟩,⟨(R (R Z1306 u73 73) u121 121),Z5053,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R u48 Z2048 48),(R (R Z6390 u18 18) u58 58),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u116 Z3087 116) 123),(R Z7056 u85 85),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4286,(R Z7814 u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨Z1466,Z5306,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R Z6644 u58 58),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,(R (R Z7188 u18 18) u74 74),Z3325,Z3325⟩⟩,⟨⟨Z764,Z4518,Z764,Z764⟩,⟨(R u96 Z1603 96),Z5785,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R Z6798 u18 18),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3531,(R Z7309 u18 18),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4746,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1851,Z6118,Z1851,Z1851⟩,⟨(R u116 Z2674 116),(R Z6920 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3762,Z7436,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3862,(R Z7494 u18 18),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1161,Z4827,Z1161,Z1161⟩,⟨(R u34 Z1931 34),(R Z6202 u74 74),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6960,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4130,(R Z7642 u85 85),(R (R Z352 u67 67) u69 69)⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨(R Z2130 u121 121),(R Z6451 u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3153 u121 121),(R Z7088 u18 18),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z622,Z4362,Z622,Z622⟩,⟨Z1511,Z5508,Z1511,Z1511⟩,⟨Z2301,(R Z6731 u74 74),Z2301,Z2301⟩,⟨Z3395,(R Z7219 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4594,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1648 96),Z5954,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z6830,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3618,(R (R Z7340 u58 58) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z183,Z3880,(R Z7521 u18 18),Z183⟩,⟨(R u32 Z1209 32),Z4897,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,(R Z6301 u85 85),Z1990,Z1990⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6985,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z401,Z4186,Z7697,Z401⟩,⟨(R u123 Z1401 123),Z5163,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2191,(R Z6490 u85 85),Z2191,Z2191⟩,⟨(R u118 Z3202 118),(R (R Z7114 u85 85) u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z671,Z4414,Z671,Z671⟩,⟨(R u32 Z1534 32),Z5606,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R Z6751 u74 74),Z2329,Z2329⟩,⟨Z3446,(R (R Z7245 u58 58) u74 74),Z3446,Z3446⟩⟩,⟨⟨Z967,Z4658,Z967,Z967⟩,⟨(R u34 Z1725 34),(R Z6034 u74 74),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2457 48),(R Z6866 u58 58),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3663,(R (R Z7392 u58 58) u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z7567 u85 85),(R Z269 u5 5)⟩,⟨(R u96 Z1245 96),Z4971,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2027 u119 119),(R Z6359 u18 18),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7033 u119 119),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z519,Z4238,(R Z7773 u58 58),Z519⟩,⟨(R u32 Z1431 32),Z5259,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2229 123),Z6598,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7167 u58 58) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z735,Z4478,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5727,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,Z6778,Z2345,Z2345⟩,⟨Z3501,(R (R Z7291 u58 58) u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u116 Z1028 116),Z4714,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1812 u115 115),Z6075,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2481 112),(R Z6901 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3710,Z7416,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z300,Z4068,Z7604,Z300⟩,⟨(R (R Z1329 u18 18) u58 58),Z5063,(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨(R u112 Z2064 112),(R Z6402 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3108,(R Z7064 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z567,Z4298,(R Z7831 u58 58),Z567⟩,⟨Z1475,Z5363,Z1475,Z1475⟩,⟨(R u48 Z2259 48),(R Z6705 u58 58),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R Z7193 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z768,Z4534,Z768,Z768⟩,⟨(R u96 Z1607 96),Z5810,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z6805 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3557,(R (R Z7316 u18 18) u119 119),Z3557,Z3557⟩⟩,⟨⟨(R Z1119 u54 54),Z4758,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u116 Z1863 116),Z6126,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6928 u119 119),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3821,Z7453,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3868,(R (R Z7501 u18 18) u85 85),(R (R Z87 u74 74) u98 98)⟩,⟨Z1173,Z4854,Z1173,Z1173⟩,⟨(R u118 Z1953 118),(R Z6229 u74 74),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2795,(R Z6967 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z359,Z4146,(R (R Z7657 u58 58) u85 85),Z359⟩,⟨Z1372,Z5128,Z1372,Z1372⟩,⟨Z2136,(R Z6461 u85 85),Z2136,Z2136⟩,⟨Z3158,(R Z7095 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4378,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1516 u85 85),Z5547,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2305,Z6735,Z2305,Z2305⟩,⟨Z3413,(R Z7226 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z923,Z4614,Z923,Z923⟩,⟨(R u96 Z1652 96),(R Z5962 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z6836 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3639,(R Z7350 u58 58),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z187,Z3884,(R (R Z7536 u18 18) u58 58),Z187⟩,⟨(R u32 Z1216 32),Z4904,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2001,Z6315,Z2001,Z2001⟩,⟨Z2985,Z7001,Z2985,Z2985⟩⟩,⟨⟨Z470,Z4202,Z7704,Z470⟩,⟨(R u123 Z1405 123),Z5183,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2212 u59 59),(R Z6520 u119 119),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3232 u59 59),Z7120,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z692,Z4430,Z692,Z692⟩,⟨(R u96 Z1548 96),Z5646,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R Z6756 u74 74),Z2333,Z2333⟩,⟨Z3452,(R (R Z7261 u74 74) u119 119),Z3452,Z3452⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4674,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u34 Z1730 34),Z6040,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u48 Z2465 48),(R Z6882 u58 58),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3670,(R (R Z7399 u18 18) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z286,Z4026,(R (R Z7574 u85 85) u119 119),Z286⟩,⟨Z1255,Z5001,Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R Z6370 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3073 u52 52) u58 58) u59 59),(R (R Z7041 u74 74) u85 85),(R (R (R Z3073 u52 52) u58 58) u59 59),(R (R (R Z3073 u52 52) u58 58) u59 59)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4254,Z7781,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5266,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2233,(R Z6614 u119 119),Z2233,Z2233⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7175 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z745,Z4490,Z745,Z745⟩,⟨(R u32 Z1579 32),Z5743,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z6784,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3510,Z7296,Z3510,Z3510⟩⟩,⟨⟨(R u116 Z1034 116),Z4730,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1818,(R Z6090 u58 58),Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R Z6906 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3733,(R Z7423 u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z320,Z4080,Z7611,Z320⟩,⟨Z1337,Z5069,Z1337,Z1337⟩,⟨(R u112 Z2071 112),Z6415,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7070 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z588,Z4314,Z588,Z588⟩,⟨Z1483,Z5422,Z1483,Z1483⟩,⟨(R u112 Z2273 112),Z6713,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R (R Z7202 u18 18) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z774,Z4546,Z774,Z774⟩,⟨(R u32 Z1629 32),Z5830,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z6810,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3564,Z7321,Z3564,Z3564⟩⟩,⟨⟨(R u118 Z1137 118),Z4769,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1873,Z6142,Z1873,Z1873⟩,⟨(R u113 Z2724 113),(R Z6942 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3826,Z7461,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3831,(R (R Z7483 u58 58) u119 119),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R Z1142 u85 85),Z4799,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1899,Z6166,Z1899,Z1899⟩,⟨(R u118 Z2769 118),(R Z6950 u18 18),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z335,Z4102,(R Z7629 u119 119),Z335⟩,⟨Z1351,Z5091,Z1351,Z1351⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z3135,(R Z7078 u119 119),Z3135,Z3135⟩⟩,⟨⟨Z601,Z4334,Z601,Z601⟩,⟨Z1490,Z5459,Z1490,Z1490⟩,⟨(R u112 Z2281 112),Z6720,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3372,(R (R Z7208 u18 18) u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4566,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1639 32),Z5859,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,(R Z6818 u85 85),Z2401,Z2401⟩,⟨Z3595,(R Z7329 u58 58),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3873,(R (R (R Z7509 u18 18) u58 58) u85 85),Z161⟩,⟨(R (R Z1197 u85 85) u119 119),Z4863,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u118 Z1966 118),Z6262,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6974 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z382,Z4160,(R Z7666 u85 85),Z382⟩,⟨(R u123 Z1390 123),Z5144,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R Z2183 u98 98),(R Z6466 u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7103 u119 119),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z654,Z4394,Z654,Z654⟩,⟨(R u32 Z1521 32),Z5577,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6741,Z2314,Z2314⟩,⟨Z3430,(R (R (R Z7234 u74 74) u85 85) u119 119),Z3430,Z3430⟩⟩,⟨⟨(R Z934 u114 114),Z4632,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u96 Z1657 96),(R Z5982 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R Z6853 u58 58),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3647,Z7370,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3982,(R Z7545 u18 18),(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),Z4923,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,(R Z6338 u58 58),Z2014,Z2014⟩,⟨(R (R Z2996 u114 114) u121 121),Z7009,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z478,Z4216,(R Z7714 u119 119),Z478⟩,⟨(R u32 Z1418 32),Z5192,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2219,Z6572,Z2219,Z2219⟩,⟨(R u123 Z3250 123),Z7144,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z706,Z4450,Z706,Z706⟩,⟨(R u96 Z1559 96),Z5692,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z6766,Z2338,Z2338⟩,⟨Z3462,(R (R Z7269 u58 58) u74 74),Z3462,Z3462⟩⟩,⟨⟨Z1017,Z4694,Z1017,Z1017⟩,⟨Z1770,(R Z6053 u85 85),Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z6890,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3684,(R (R Z7407 u18 18) u119 119),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z291,Z4046,Z7581,Z291⟩,⟨Z1281,Z5007,Z1281,Z1281⟩,⟨(R u48 Z2044 48),(R (R Z6387 u18 18) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z7052 u74 74),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z557,Z4274,(R Z7800 u58 58),Z557⟩,⟨(R u96 Z1456 96),Z5303,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6627,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3321,(R (R Z7184 u74 74) u119 119),Z3321,Z3321⟩⟩,⟨⟨Z761,Z4510,Z761,Z761⟩,⟨(R u96 Z1600 96),Z5764,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R (R Z6794 u18 18) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3524,Z7306,Z3524,Z3524⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4741,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u34 Z1833 34),Z6110,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 Z2671 116),(R (R Z6914 u58 58) u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3759,(R (R Z7431 u58 58) u85 85),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3859,(R Z7490 u18 18),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1154,Z4818,Z1154,Z1154⟩,⟨(R Z1923 u69 69),(R (R Z6185 u74 74) u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u118 Z2776 118),(R (R Z6956 u18 18) u58 58),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4118,(R Z7636 u85 85),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1357 u74 74),Z5105,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6436 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3147,(R Z7084 u18 18),Z3147,Z3147⟩⟩,⟨⟨(R Z617 u74 74),Z4350,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1504,Z5501,Z1504,Z1504⟩,⟨Z2292,(R Z6727 u119 119),Z2292,Z2292⟩,⟨Z3385,(R (R Z7215 u74 74) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4582,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z5871,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R (R Z6825 u85 85) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3615,(R Z7335 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3877,(R Z7515 u18 18),(R Z165 u3 3)⟩,⟨Z1201,Z4884,Z1201,Z1201⟩,⟨Z1978,(R Z6283 u58 58),Z1978,Z1978⟩,⟨(R Z2865 u52 52),(R Z6981 u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z392,Z4174,(R (R (R Z7682 u58 58) u85 85) u119 119),Z392⟩,⟨Z1397,Z5150,Z1397,Z1397⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6480 u85 85) u119 119),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u118 Z3192 118),(R Z7109 u85 85),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z667 u73 73),Z4404,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1531 32),Z5583,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,(R Z6748 u74 74),Z2326,Z2326⟩,⟨Z3437,(R Z7240 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4646,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6014 u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2437 112),(R Z6860 u58 58),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3656,(R Z7379 u119 119),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z263,Z3998,(R (R (R Z7561 u18 18) u58 58) u119 119),Z263⟩,⟨(R u96 Z1241 96),Z4932,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2024 u119 119),(R (R Z6354 u18 18) u85 85),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u123 Z3032 123),(R Z7018 u119 119),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z484 u9 9),Z4226,(R Z7729 u119 119),(R Z484 u9 9)⟩,⟨(R u32 Z1425 32),Z5217,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,(R Z6588 u119 119),Z2226,Z2226⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7151,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z721,Z4466,Z721,Z721⟩,⟨Z1572,Z5707,Z1572,Z1572⟩,⟨Z2342,Z6772,Z2342,Z2342⟩,⟨Z3467,(R Z7277 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u116 Z1024 116),Z4706,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6070,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6897 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3703,Z7412,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4062,Z7598,(R Z296 u69 69)⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨(R u48 Z2050 48),(R (R Z6391 u18 18) u58 58),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3092 116),Z7057,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z563 u67 67),Z4288,(R Z7816 u58 58),(R Z563 u67 67)⟩,⟨Z1471,Z5309,Z1471,Z1471⟩,⟨(R u48 Z2253 48),(R (R Z6690 u58 58) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,(R Z7189 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z765,Z4522,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5788,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R Z6799 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3540,(R Z7311 u18 18),Z3540,Z3540⟩⟩,⟨⟨Z1095,Z4751,Z1095,Z1095⟩,⟨(R u116 Z1852 116),Z6120,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6923,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3763,Z7437,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3863,(R (R Z7497 u18 18) u119 119),(R u65 Z62 65)⟩,⟨Z1164,Z4833,Z1164,Z1164⟩,⟨(R u34 Z1937 34),(R (R Z6218 u74 74) u119 119),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6962,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z353,Z4134,(R Z7652 u85 85),Z353⟩,⟨Z1362,Z5116,Z1362,Z1362⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6452 u85 85),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3155,(R (R Z7091 u18 18) u119 119),Z3155,Z3155⟩⟩,⟨⟨Z628,Z4366,Z628,Z628⟩,⟨(R Z1513 u85 85),Z5511,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2302,Z6732,Z2302,Z2302⟩,⟨Z3397,(R Z7220 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1649 96),Z5955,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z6831,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3619,(R Z7342 u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z184,Z3881,(R Z7531 u18 18),Z184⟩,⟨(R u32 Z1210 32),Z4900,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,(R Z6302 u85 85),Z1993,Z1993⟩,⟨(R u118 Z2882 118),(R Z6988 u119 119),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z403,Z4190,Z7698,Z403⟩,⟨(R u123 Z1402 123),Z5164,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2200,Z6498,Z2200,Z2200⟩,⟨Z3203,(R (R Z7115 u58 58) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z676,Z4418,Z676,Z676⟩,⟨(R u32 Z1535 32),Z5610,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,(R (R Z6752 u74 74) u85 85),Z2330,Z2330⟩,⟨Z3447,(R Z7247 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R Z984 u115 115),Z4662,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z6035 u74 74),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2458 48),Z6868,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3665,(R Z7394 u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4014,(R Z7569 u85 85),(R Z270 u5 5)⟩,⟨(R u96 Z1247 96),Z4981,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2028 u119 119),(R Z6366 u18 18),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7035 u58 58),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z522,Z4242,Z7775,Z522⟩,⟨(R u32 Z1432 32),Z5263,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,Z6599,Z2230,Z2230⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7169 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z737,Z4482,Z737,Z737⟩,⟨(R u32 Z1576 32),Z5730,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,(R Z6779 u18 18),Z2346,Z2346⟩,⟨Z3503,(R Z7293 u18 18),Z3503,Z3503⟩⟩,⟨⟨Z1029,Z4718,Z1029,Z1029⟩,⟨(R (R Z1814 u67 67) u115 115),Z6076,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2482 112),(R (R Z6903 u18 18) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3716,(R Z7419 u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z308,Z4070,Z7605,Z308⟩,⟨(R Z1330 u58 58),Z5064,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2065 112),(R Z6404 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3109,Z7067,Z3109,Z3109⟩⟩,⟨⟨Z579,Z4302,(R (R Z7850 u58 58) u119 119),Z579⟩,⟨Z1476,Z5414,Z1476,Z1476⟩,⟨(R u48 Z2260 48),(R Z6706 u58 58),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,(R Z7194 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z771,Z4536,Z771,Z771⟩,⟨(R u96 Z1608 96),Z5813,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z6806 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3559,(R (R Z7317 u18 18) u58 58),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z4760,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u116 Z1864 116),Z6134,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6931,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3823,(R Z7457 u119 119),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3869,(R (R Z7503 u18 18) u85 85),Z141⟩,⟨Z1180,Z4857,Z1180,Z1180⟩,⟨Z1954,(R Z6230 u74 74),Z1954,Z1954⟩,⟨Z2796,(R Z6968 u58 58),Z2796,Z2796⟩⟩,⟨⟨Z377,Z4148,(R Z7659 u85 85),Z377⟩,⟨Z1374,Z5137,Z1374,Z1374⟩,⟨(R u34 Z2145 34),(R Z6462 u85 85),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R Z3179 u54 54) u58 58),Z7096,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4382,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1517 u85 85),Z5550,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2309,(R Z6736 u85 85),Z2309,Z2309⟩,⟨Z3417,(R (R Z7227 u74 74) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z926,Z4618,Z926,Z926⟩,⟨(R u96 Z1653 96),(R Z5964 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z6838,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3641,Z7362,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3885,(R Z7538 u18 18),(R Z188 u67 67)⟩,⟨(R u32 Z1218 32),Z4910,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2002,Z6318,Z2002,Z2002⟩,⟨Z2988,Z7002,Z2988,Z2988⟩⟩,⟨⟨Z471,Z4206,Z7705,Z471⟩,⟨(R u123 Z1406 123),Z5184,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2213 u59 59),(R Z6522 u58 58),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R Z3234 u59 59),(R Z7124 u119 119),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z694,Z4434,Z694,Z694⟩,⟨(R u96 Z1549 96),Z5649,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,(R Z6757 u74 74),Z2334,Z2334⟩,⟨Z3454,(R (R Z7262 u58 58) u74 74),Z3454,Z3454⟩⟩,⟨⟨Z989,Z4678,Z989,Z989⟩,⟨(R u50 (R u34 Z1731 34) 50),Z6042,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u48 Z2469 48),(R Z6884 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3671,(R Z7400 u18 18),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z287,Z4030,(R (R Z7575 u58 58) u85 85),Z287⟩,⟨(R (R Z1275 u9 9) u17 17),Z5002,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),(R Z6371 u18 18),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z3074 u52 52) u58 58) u59 59),(R Z7042 u74 74),(R (R (R Z3074 u52 52) u58 58) u59 59),(R (R (R Z3074 u52 52) u58 58) u59 59)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4258,(R (R Z7791 u58 58) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5267,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2234 123),(R Z6616 u119 119),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3317,(R (R Z7176 u74 74) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z746,Z4494,Z746,Z746⟩,⟨(R u32 Z1580 32),Z5744,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z6785,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3515,Z7298,Z3515,Z3515⟩⟩,⟨⟨(R u116 Z1035 116),Z4732,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u34 Z1820 34),Z6098,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2487 112),(R Z6908 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3735,(R Z7425 u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4082,(R Z7614 u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨Z1338,Z5070,Z1338,Z1338⟩,⟨(R u112 Z2073 112),Z6417,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7071,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z590,Z4318,Z590,Z590⟩,⟨Z1484,Z5432,Z1484,Z1484⟩,⟨(R u112 Z2274 112),(R Z6714 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3341,(R (R (R Z7203 u18 18) u74 74) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z775,Z4550,Z775,Z775⟩,⟨(R u32 Z1630 32),Z5831,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2388 112),Z6811,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3566,Z7323,Z3566,Z3566⟩⟩,⟨⟨Z1138,Z4773,Z1138,Z1138⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6153 u119 119),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 Z2762 118),(R Z6943 u58 58),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3827,(R Z7464 u119 119),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36371 ok36371)
