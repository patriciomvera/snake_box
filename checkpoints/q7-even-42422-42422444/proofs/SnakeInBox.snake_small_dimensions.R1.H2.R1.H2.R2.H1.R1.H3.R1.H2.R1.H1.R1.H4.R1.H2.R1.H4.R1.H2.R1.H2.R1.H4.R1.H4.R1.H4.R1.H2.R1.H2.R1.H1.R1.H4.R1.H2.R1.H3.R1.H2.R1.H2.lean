import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s16374 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7453223280784909303834) (lf 1106053) (lf 1106053)) (lf 1548449) (lf 1876165) (lf 9298239971626505338924)) (node (node (lf 6346382602072256233604) (lf 8560235114981610897478) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 181425459019851) (lf 139105067163867) (lf 115459526115350)) (node (lf 10478164998020239958042) (lf 63228026200147) (lf 3391797) (lf 6051225685288554807304)) (node (lf 3020201997) (lf 104575551798932480008470554) (lf 981902379597906006) (lf 7453178238191565750286))) (node (node (node (lf 9597689991) (lf 7453376403172240179226) (lf 9597689991) (lf 9597689991)) (lf 1459212463857270853) (lf 1117020815994978472) (lf 9372026969911710318676)) (node (lf 6420178585566483398790) (lf 121509793849541) (lf 1056881) (lf 909817295487451172)) (node (lf 270365) (lf 14564368595) (lf 3293511) (lf 9076743914961557405704)) (node (lf 11879702671) (lf 6241869853) (lf 7527172381168909221904) (lf 9224480000436622770190))) (node (node (node (lf 110512261111943) (lf 7748380198661611896868) (lf 110512261111943) (lf 110512261111943)) (lf 179225630408775) (lf 139654084542638) (lf 945844441561317384)) (node (lf 7674566190327676371080) (lf 14027448519) (lf 3293453) (lf 909835987185123398)) (node (lf 161631296618535) (lf 65426781003799) (lf 3162467) (lf 1125976880844029964)) (node (lf 16174686381) (lf 14967070927) (lf 7600842270470639566876) (lf 1107975676205760534))) (node (node (node (lf 42333143965709) (lf 9224416962136467374116) (lf 42333143965709) (lf 42333143965709)) (lf 128106595147973) (lf 16913301716) (lf 738678859104550926)) (node (lf 10330573028833030774806) (lf 7583965257) (lf 3178789) (lf 5682227753418909384712)) (node (lf 97318121824393) (lf 5973385289) (lf 3539313) (lf 7748542315054057996300)) (node (lf 16711622809) (lf 1810641) (lf 9298275998224501112872) (lf 1044943972181000214)))) (node (node (node (node (lf 1597579) (lf 9224110711864247484442) (lf 1597579) (lf 1597579)) (lf 2105529) (lf 66528037642313) (lf 9372026949020989390894)) (node (node (lf 7527046286980775231620) (lf 8560235117180634153034) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8634058124478226456770) (lf 14020102025499227422780) (lf 137449758998550)) (node (lf 12684861581) (lf 6107619411) (lf 3440961) (lf 8559982879317617229832)) (node (lf 97318390243469) (lf 121510733373595) (lf 7526956208386795044880) (lf 7231862345302922264590))) (node (node (node (lf 13355835527) (lf 7748542322750639390746) (lf 13355835527) (lf 13355835527)) (lf 117111747322053) (lf 16846250187) (lf 9372026973210245202010)) (node (lf 7600842271574581174406) (lf 990906280989769924) (lf 2105585) (lf 1157552658589745188)) (node (lf 1319069) (lf 14295916741) (lf 3244363) (lf 639588114377064460)) (node (lf 3288719377) (lf 14832853205) (lf 6346382606463792283672) (lf 891797393312530454))) (node (node (node (lf 6198790635083801870468) (lf 7748515306650433257508) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 118211393151111) (lf 16175145169) (lf 738678858970333196)) (node (lf 221207) (lf 13893198023) (lf 3375377) (lf 1157540566243360838)) (node (lf 11745419399) (lf 135804250415303) (lf 3309923) (lf 7453178237092054122508)) (node (lf 169328817668149) (lf 17114587351) (lf 9372080982320913285148) (lf 909818389160312854))) (node (node (node (lf 1207006484530069517) (lf 7748542329347709157414) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 128107668906183) (lf 140204444672215) (lf 1157552657113350158)) (node (lf 972878685320454280) (lf 14027448521) (lf 3326245) (lf 639585915353808904)) (node (lf 97318121808009) (lf 16711885015) (lf 3424633) (lf 9224416948942327840780)) (node (lf 16778756250) (lf 2105561) (lf 8855337969871575646252) (lf 1044946171204288534)))) (node (node (node (node (lf 11074084997) (lf 7748380193164053757978) (lf 11074084997) (lf 11074084997)) (lf 1153024871049330848) (lf 1621357445551554600) (lf 9298239987019668127816)) (node (node (lf 43432789811215) (lf 9076843034835289964626) (lf 43432789811215) (lf 43432789811215)) (lf 8634058124478159274122) (lf 17114816759) (lf 891801247240732698)) (node (lf 34636696870927) (lf 117661972979906) (lf 3178821) (lf 7748371176069194350600)) (node (lf 96768634421388) (lf 122610245001371) (lf 7600761199080276983824) (lf 7748380186566983991310))) (node (node (node (lf 40133852274697) (lf 8560235090792355086362) (lf 40133852274697) (lf 40133852274697)) (lf 125908377182341) (lf 8389238829) (lf 9372081028500401651824)) (node (lf 82209907429036952849072136) (lf 1695823) (lf 3350935) (lf 909818394999078950)) (node (lf 29140078370853) (lf 1777877) (lf 3277139) (lf 693631310174011404)) (node (lf 7583703081) (lf 14832804045) (lf 9372026936926361485336) (lf 1107970178647539734))) (node (node (node (lf 9597722763) (lf 7453376408669798318116) (lf 9597722763) (lf 9597722763)) (lf 963883583311200390) (lf 8255365235) (lf 909815644810723340)) (node (lf 10470228100) (lf 13893197967) (lf 3408153) (lf 1157552661139882058)) (node (lf 31338833174565) (lf 135804653068487) (lf 3309929) (lf 7305649320498383061004)) (node (lf 16510288038) (lf 761937) (lf 9372080983420424912926) (lf 891820483057057814))) (node (node (node (lf 95118293049483) (lf 7748524331441874059332) (lf 95118293049483) (lf 95118293049483)) (lf 128106595131529) (lf 2039929) (lf 90170758299670)) (node (lf 10537361547) (lf 16174948557) (lf 3309863) (lf 738665108095549448)) (node (lf 8560118009301034123428) (lf 14564368537) (lf 3219847) (lf 882783596853772302)) (node (lf 1548461) (lf 9445732885817342951584) (lf 7896125292435443646508) (lf 1108000964973576214)))) (node (node (node (node (lf 13221601413) (lf 7748515301152875118618) (lf 13221601413) (lf 13221601413)) (lf 1728707) (lf 132506789159081) (lf 9372026965513663807564)) (node (lf 1216014783430770703) (lf 5167996941) (lf 2105473) (lf 1157562553523453978)) (node (lf 122056529404058) (lf 1531274456747122770) (lf 3342661) (lf 7748515291257270468616)) (node (lf 4228243495) (lf 138003407790235) (lf 7379472327789397770256) (lf 8560235084195285319694))) (node (node (node (lf 1188989886728962057) (lf 9224416956638909235226) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 8412670170696942895236) (lf 16175161519) (lf 88519813021704)) (node (lf 97316511015049) (lf 12322848423588720623630) (lf 3211529) (lf 1157536168062566468)) (node (lf 94569275629700) (lf 1761367) (lf 3318163) (lf 909804095509020684)) (node (lf 11879702673) (lf 6376087639) (lf 7600770212876601507868) (lf 891802890870751254))) (node (node (node (lf 13624270987) (lf 9224281854147646013476) (lf 13624270987) (lf 13624270987)) (lf 57729259986953) (lf 138555109966036) (lf 88520215674894)) (node (lf 14228357252) (lf 14966972559) (lf 3391773) (lf 1157560358258262098)) (node (lf 57727112224777) (lf 1108004270019068102) (lf 3285391) (lf 7748380185467472363532)) (node (lf 1515689) (lf 1827025) (lf 8855401018067335692328) (lf 1107993268392067094))) (node (node (node (lf 112710479126669) (lf 9224317900536851087428) (lf 112710479126669) (lf 112710479126669)) (lf 8560262142083443753096) (lf 9445854497302006923448) (lf 108862456250390)) (node (lf 14698111115) (lf 16174948497) (lf 3195179) (lf 945830694041600008)) (node (lf 19998818348) (lf 67626206978123) (lf 3506559) (lf 1107963581577740302)) (node (lf 8523341855) (lf 15705342146) (lf 8855401020266358947884) (lf 1126035154961088534))))) (node (node (node (node (node (lf 1138821) (lf 7748371185964799000602) (lf 1138821) (lf 1138821)) (lf 2105533) (lf 1876133) (lf 9372026947921477763116)) (node (node (lf 7526974222789667537028) (lf 9076743949046417866822) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 120410416455883) (lf 16980599003) (lf 141301337702422)) (node (lf 10478164998020239958028) (lf 6107603027) (lf 3522869) (lf 7305604282303086018568)) (node (lf 368677) (lf 121510733439179) (lf 1144046259834699888) (lf 7748326143371455447054))) (node (node (node (lf 11208302727) (lf 7748524308352129875994) (lf 11208302727) (lf 11208302727)) (lf 178125984563269) (lf 1117024664621220008) (lf 9150666042126304673878)) (node (lf 7600770206283894702214) (lf 112713566560397) (lf 2105599) (lf 945846092506480676)) (node (lf 270361) (lf 121510330785989) (lf 3342663) (lf 9224317867551502254088)) (node (lf 11745419407) (lf 6241820749) (lf 7600977371862391160848) (lf 738675003700232214))) (node (node (node (lf 92918464454789) (lf 8560036937906308562980) (lf 92918464454789) (lf 92918464454789)) (lf 179226167279687) (lf 139653681889454) (lf 1157552656710696968)) (node (lf 7674638256168252850316) (lf 114912858267791) (lf 3326221) (lf 1157536168196784198)) (node (lf 19730333735) (lf 65426780905495) (lf 3195235) (lf 6051225687487578062860)) (node (lf 11879653521) (lf 17114587355) (lf 7527172387765978988572) (lf 1125990074983677974))) (node (node (node (lf 42334217707533) (lf 9224480012531250675748) (lf 42334217707533) (lf 42334217707533)) (lf 110514274869385) (lf 2023543) (lf 909815644944941070)) (node (lf 10330573028833030774792) (lf 5436416017) (lf 3195173) (lf 6051162634893771505672)) (node (lf 128104984289447) (lf 8120901657) (lf 3211639) (lf 8560235083095773691916)) (node (lf 1548443) (lf 2105565) (lf 9372080988917983051816) (lf 1107994367903711254)))) (node (node (node (node (lf 106661890015364) (lf 7231871359099246788634) (lf 106661890015364) (lf 106661890015364)) (lf 1450145) (lf 66528037642281) (lf 1144046255204073524)) (node (node (lf 7527046286980976582788) (lf 9076743951245441122378) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 8043708269824413548682) (lf 1153060609606779068) (lf 747686059164614682)) (node (lf 14832345229) (lf 7718264915) (lf 3473729) (lf 6125057697579801018376)) (node (lf 103915460010125) (lf 122610245066955) (lf 5829873768000938803216) (lf 7748371179367729233934))) (node (node (node (lf 13356032135) (lf 8560199061995336056858) (lf 13356032135) (lf 13356032135)) (lf 125908377215173) (lf 8389533773) (lf 9372081016405773746266)) (node (lf 7600842271574514024582) (lf 8117504253868195217548) (lf 3219847) (lf 1157560355171254308)) (node (lf 1319065) (lf 14295916741) (lf 3293515) (lf 6051171644292049518604)) (node (lf 3288703017) (lf 14832853197) (lf 7526974227183351070744) (lf 909811792090447894))) (node (node (node (lf 7379382255801213173892) (lf 8560172045895129923620) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 963883583378350274) (lf 16175145137) (lf 1157515273583230988)) (node (lf 679959) (lf 113813078204559) (lf 3408145) (lf 1157552660871446598)) (node (lf 95668787273862) (lf 122609976631495) (lf 3342691) (lf 7748326142271943819276)) (node (lf 1515687) (lf 17114587343) (lf 7527046288075924013086) (lf 945847186716147734))) (node (node (node (lf 1207006484530167821) (lf 8560235097389424853030) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 119310502125705) (lf 16712130775) (lf 1157560353694859278)) (node (lf 1269787) (lf 16174948559) (lf 3162407) (lf 6051171642093026263048)) (node (lf 128104447385737) (lf 14564384921) (lf 3449251) (lf 9224479999337111142412)) (node (lf 4094074909) (lf 1777825) (lf 9150485875051465343020) (lf 1107996566926999574)))) (node (node (node (node (lf 13221568645) (lf 9076545766473557393434) (lf 13221568645) (lf 13221568645)) (lf 1614019) (lf 1621361843598065704) (lf 9372026963314640552008)) (node (node (lf 43433863553039) (lf 9224416987425234813010) (lf 43433863553039) (lf 43433863553039)) (lf 1679437) (lf 17114816735) (lf 1157536165243994138)) (node (lf 34636696838159) (lf 119860996235458) (lf 3195205) (lf 8560027915313891016712)) (node (lf 103365704188044) (lf 138003407855819) (lf 6346391609265000529936) (lf 7748515294555805351950))) (node (node (node (lf 40134926082057) (lf 9076743924857162055706) (lf 40134926082057) (lf 40134926082057)) (lf 8412670172896167502018) (lf 200119438671948) (lf 9372081032898448162936)) (node (lf 82209907429036952849055752) (lf 44535523139655) (lf 3416479) (lf 1157536166049300518)) (node (lf 160531650773029) (lf 14832804037) (lf 3293523) (lf 738667307118805004)) (node (lf 7583703057) (lf 16980353237) (lf 9372080980121890029592) (lf 1125984577425457174))) (node (node (node (lf 10403029131) (lf 7748524313849688014884) (lf 10403029131) (lf 10403029131)) (lf 1646665) (lf 7986896979) (lf 945844441829752844)) (node (lf 116558702772356) (lf 14966972615) (lf 3424537) (lf 1157560357721391178)) (node (lf 22542605918217) (lf 9076798002144061571270) (lf 3178861) (lf 7453223273088327909388)) (node (lf 3825639465) (lf 106390194915959185433296928) (lf 7896107275837910876200) (lf 909834881834975254))) (node (node (node (lf 112710479093899) (lf 7748542345840383574084) (lf 112710479093899) (lf 112710479093899)) (lf 8560262142083443769540) (lf 13872528070710259286072) (lf 91262015512598)) (node (lf 14698127515) (lf 14027432081) (lf 3326247) (lf 882780298318888968)) (node (lf 8560118009301034123400) (lf 14564270233) (lf 3391869) (lf 891790796242731022)) (node (lf 1548445) (lf 2900082) (lf 9298077842039919706156) (lf 1126015363751493654)))) (node (node (node (node (lf 1351813) (lf 8560172040397571784730) (lf 1351813) (lf 1351813)) (lf 1613893) (lf 1117024664621449416) (lf 9372081008709192351820)) (node (lf 96216999387275) (lf 5167947789) (lf 1056895) (lf 882795697723179044)) (node (lf 999887088878043278) (lf 1531274456747122756) (lf 3162439) (lf 7748524298456525225992)) (node (lf 3154436111) (lf 9224371956933029675210) (lf 7527046280379342618640) (lf 9076743918260092289038))) (node (node (node (lf 84122371432583) (lf 9224480007033692536858) (lf 84122371432583) (lf 84122371432583)) (lf 8412670172895966150788) (lf 139654084772046) (lf 1157532865501102088)) (node (lf 114908697059465) (lf 114912858300615) (lf 3293449) (lf 1157540566109143108)) (node (lf 125355601207428) (lf 52232641470535) (lf 3408225) (lf 945832893064855564)) (node (lf 16174686383) (lf 6376087583) (lf 7379472334386467536924) (lf 909817289648668694))) (node (node (node (lf 13624369291) (lf 8560235096289913225252) (lf 13624369291) (lf 13624369291)) (lf 57729259970569) (lf 16913465572) (lf 141296773808142)) (node (lf 2080579607) (lf 8191291231262545068174) (lf 3490077) (lf 1157562557281550418)) (node (lf 89462576903014139050622984) (lf 1108007568621101254) (lf 3457393) (lf 7748515293456293724172)) (node (lf 1515673) (lf 2105567) (lf 9150548923247225389096) (lf 1126007667169984534))) (node (node (node (lf 112711552868493) (lf 9224416979728653418564) (lf 112711552868493) (lf 112711552868493)) (lf 1663051) (lf 2056315) (lf 141300532297750)) (node (lf 981871590655615114) (lf 1728595) (lf 3244331) (lf 1044909887320145928)) (node (lf 2441260) (lf 67626072694859) (lf 954870333050617872) (lf 1125977980355657742)) (node (lf 96718788214909369626001440) (lf 1908965) (lf 9298122878036193493036) (lf 6125057707475405668378))))) (node (node (node (node (node (lf 1138823) (lf 8560027925209495666714) (lf 1138823) (lf 1138823)) (lf 1515697) (lf 15369543845) (lf 9298276000423524368428)) (node (node (lf 7527046280383705464964) (lf 9224317901636362715206) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 113813212455051) (lf 1144052860663447770) (lf 141302814277654)) (node (lf 10537361549) (lf 7718215763) (lf 3350935) (lf 7453178234893030866952)) (node (lf 368653) (lf 138003542139091) (lf 1144052856904466556) (lf 8559982882616152113166))) (node (node (node (lf 13355786375) (lf 8560181047596826542106) (lf 13355786375) (lf 13355786375)) (lf 178126521434181) (lf 2056427) (lf 9372026971011221946454)) (node (lf 7600842263877932630150) (lf 121509793849485) (lf 2105597) (lf 1157540563961659428)) (node (lf 270353) (lf 14832804051) (lf 3162443) (lf 9224416946743304585224)) (node (lf 96768768655502) (lf 8389369933) (lf 9372026932528314974224) (lf 747682203089190934))) (node (node (node (lf 92919001391241) (lf 7305793448880598712356) (lf 92919001391241) (lf 92919001391241)) (lf 179226167328839) (lf 1974385) (lf 88520081457164)) (node (lf 7674638256168252850312) (lf 14027448463) (lf 3211535) (lf 945864784204152902)) (node (lf 19730382887) (lf 119311441748167) (lf 3228003) (lf 7231817308207136849932)) (node (lf 16174686377) (lf 14967070879) (lf 7600977378459460927516) (lf 882796790993436694))) (node (node (node (lf 42334217805837) (lf 7748515307749944885286) (lf 42334217805837) (lf 42334217805837)) (lf 128107132035271) (lf 1684412239321120854) (lf 1157536164438687758)) (node (lf 12416393353) (lf 7583965201) (lf 3227941) (lf 7748263089678137262088)) (node (lf 101716168335497) (lf 14564384981) (lf 3252619) (lf 9076743917160580661260)) (node (lf 2056381) (lf 1810593) (lf 7527055302971760164908) (lf 1126008766681628694)))) (node (node (node (node (lf 9463472261) (lf 7305658335394219212826) (lf 9463472261) (lf 9463472261)) (lf 2105521) (lf 62129453998121) (lf 8855401035659521736776)) (node (node (lf 1171471) (lf 9224317903835385970762) (lf 1171471) (lf 1171471)) (lf 8634004080183119200394) (lf 2089087) (lf 882794047985975322)) (node (lf 8117414157133615939724) (lf 12470512453668972429395) (lf 3506497) (lf 7231862342004387381256)) (node (lf 846773498580074636) (lf 138003676356819) (lf 6420169578360718196752) (lf 8560027918612425900046))) (node (node (node (lf 1122313) (lf 9076707896060143026202) (lf 1122313) (lf 1122313)) (lf 125907571875973) (lf 8389533741) (lf 9298276037806919712880)) (node (lf 9346855575561) (lf 990906280989769868) (lf 3252619) (lf 1125990077601628196)) (node (lf 1319057) (lf 1745107) (lf 3342667) (lf 7748272099076415275020)) (node (lf 3288702993) (lf 16980353243) (lf 6420241640352802766872) (lf 945840589646282774))) (node (node (node (lf 7379454313395251101828) (lf 9076680879959936892964) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 927851487757353094) (lf 16174948529) (lf 882794047046451212)) (node (lf 679963) (lf 14966972619) (lf 3440913) (lf 1157560357452955718)) (node (lf 1384489) (lf 135804653068499) (lf 3178857) (lf 8559982881516640485388)) (node (lf 2023609) (lf 14966972575) (lf 7600977379558972555294) (lf 1107976775717404694))) (node (node (node (lf 95117487743115) (lf 9076743931454231822374) (lf 95117487743115) (lf 95117487743115)) (lf 128106595147913) (lf 17114783959) (lf 88521021014038)) (node (lf 50029859676187) (lf 14027448465) (lf 3211559) (lf 7748272096877392019464)) (node (lf 128104984289417) (lf 14564368585) (lf 3506553) (lf 693632409685639182)) (node (lf 8389107765) (lf 2105553) (lf 9298059827641410191404) (lf 1126010965704917014)))) (node (node (node (node (lf 1155205) (lf 7305793443383040573466) (lf 1155205) (lf 1155205)) (lf 1630403) (lf 132506789388489) (lf 9298276015816687157320)) (node (node (lf 43433863667727) (lf 9224480037820018114642) (lf 43433863667727) (lf 43433863667727)) (lf 5167996997) (lf 17114783967) (lf 945840589646340122)) (node (lf 86441664369572614550798358) (lf 119861130453186) (lf 3227973) (lf 9224110701968642834440)) (node (lf 846773498580074636) (lf 120410684874907) (lf 7526983229984559317008) (lf 7748524301755060109326))) (node (node (node (lf 1188989885655154697) (lf 9224317877447106904090) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 7822338331541218279556) (lf 200118633070636) (lf 141302814277665)) (node (lf 79724190736521) (lf 52232104534087) (lf 3449251) (lf 945847192018108454)) (node (lf 160532187676709) (lf 1810645) (lf 3391829) (lf 882782497342144524)) (node (lf 11879702701) (lf 14832738461) (lf 6346391615862070296604) (lf 747687700647411734))) (node (node (node (lf 13624254603) (lf 7748542328248197529636) (lf 13624254603) (lf 13624254603)) (lf 57729259987013) (lf 8255332435) (lf 1125988426924900364)) (node (lf 14228357272) (lf 122609439662223) (lf 3490073) (lf 1157562556744679498)) (node (lf 57727112241189) (lf 999917878962176198) (lf 3244397) (lf 7748371178268217606156)) (node (lf 8120639529) (lf 1827037) (lf 9298059825442386935848) (lf 945863679390810134))) (node (node (node (lf 112711552835723) (lf 8560235113882099269700) (lf 112711552835723) (lf 112711552835723)) (lf 7969930299079227113608) (lf 13872528070709319761976) (lf 91268122460182)) (node (lf 10671579275) (lf 16174948553) (lf 3408169) (lf 891787497707847688)) (node (lf 8560118009301034107016) (lf 16711884953) (lf 3416479) (lf 909805195020648462)) (node (lf 2072765) (lf 1925349) (lf 9371864818334892130348) (lf 1108013059601661974)))) (node (node (node (node (lf 1613957) (lf 9076680874462378754074) (lf 1613957) (lf 1613957)) (lf 46734412161093) (lf 1117024664621449384) (lf 9372026966613175435342)) (node (lf 113811198713999) (lf 114912724082885) (lf 1056893) (lf 1157532867380150308)) (node (lf 122056529404046) (lf 119311307530437) (lf 3211591) (lf 7748542312855034740744)) (node (lf 97318524477583) (lf 9224371956933029675162) (lf 7600833256674315042832) (lf 9224317870850037137422))) (node (node (node (lf 92919001325703) (lf 7231871364596804927524) (lf 92919001325703) (lf 92919001325703)) (lf 1630279) (lf 139654084772014) (lf 1157533965012746248)) (node (lf 114910844559503) (lf 14027448523) (lf 3178765) (lf 1157552660737228868)) (node (lf 125355869642884) (lf 65426781003847) (lf 3514795) (lf 1044912086343401484)) (node (lf 11879686313) (lf 6375989279) (lf 7527046286976412385308) (lf 945846087204503574))) (node (node (node (lf 1155085) (lf 9076743930354720194596) (lf 1155085) (lf 1155085)) (lf 114912455614661) (lf 16913465556) (lf 725164211931660302)) (node (lf 47830836387863) (lf 5436448841) (lf 3522845) (lf 1157562559697469558)) (node (lf 92919941079177) (lf 1108007568553951430) (lf 3482023) (lf 9224254819355742208012)) (node (lf 2039993) (lf 1826977) (lf 9298239969427482083368) (lf 909835981346619414))) (node (node (node (lf 112710479093893) (lf 9224480030123436720196) (lf 112710479093893) (lf 112710479093893)) (lf 181424653697099) (lf 69827377979483) (lf 111061479538710)) (node (lf 1286173) (lf 63227757764691) (lf 3309867) (lf 1107960283042856968)) (node (lf 2441262) (lf 50033349713947) (lf 963877534184423468) (lf 6051225688587089690638)) (node (lf 1548473) (lf 15638241477) (lf 9371909854331165917228) (lf 7231862351899992031258))))) (node (node (node (node (node (lf 1597575) (lf 9076536759274302636058) (lf 1597575) (lf 1597575)) (lf 1515681) (lf 1908841) (lf 9372080991117006307372)) (node (node (lf 7527046286980976582794) (lf 9224480031222948347974) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 120410282221707) (lf 2072701) (lf 141303753916438)) (node (lf 121506572230797) (lf 63228026216531) (lf 3408193) (lf 7748326140072920563720)) (node (lf 3020201997) (lf 138003542139083) (lf 6346364587667236257808) (lf 6125057700878335901710))) (node (node (node (lf 11208351879) (lf 9224263834251578359834) (lf 11208351879) (lf 11208351879)) (lf 178126521466949) (lf 1925323) (lf 9372081014206750490710)) (node (lf 7600842271574581174410) (lf 121509793800333) (lf 2105593) (lf 1044925284308811812)) (node (lf 1319071) (lf 14832804051) (lf 3195211) (lf 9224479997138087886856)) (node (lf 1450033) (lf 8389369885) (lf 9372080975723843518480) (lf 882790193923571734))) (node (node (node (lf 110512261243017) (lf 7453367401470543560740) (lf 110512261243017) (lf 110512261243017)) (lf 118210990497927) (lf 13577380161131920359472) (lf 725164211797442572)) (node (lf 7674638256168252833928) (lf 122609439695047) (lf 3293455) (lf 945864782056669254)) (node (lf 11745435815) (lf 135804250415315) (lf 3260771) (lf 7305604284502109274124)) (node (lf 16174686353) (lf 14967038159) (lf 9372026939125384740892) (lf 891803990382395414))) (node (node (node (lf 1207006483456327693) (lf 7748524314949199642662) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 114912455614601) (lf 1684415537856004182) (lf 945844441963970574)) (node (lf 119309428007049) (lf 14027448525) (lf 3309861) (lf 9224002615577585745928)) (node (lf 128104447402121) (lf 14564384969) (lf 3408249) (lf 9224317869750525509644)) (node (lf 2056347) (lf 1777873) (lf 7527172396562072010796) (lf 945866977925742614)))) (node (node (node (node (lf 1122437) (lf 7453232287984164061210) (lf 1122437) (lf 1122437)) (lf 2105505) (lf 66527500509225) (lf 9150548940839411433544)) (node (node (lf 25840603766799) (lf 9224480033421971603530) (lf 25840603766799) (lf 25840603766799)) (lf 8634058123378647646346) (lf 14093889002893308837950) (lf 1157532866709061658)) (node (lf 17044242358287) (lf 120410953392339) (lf 3547567) (lf 7453223270889304653832)) (node (lf 103365905588388) (lf 138003676356811) (lf 7379400270195359711248) (lf 9224110705267177717774))) (node (node (node (lf 22541666230281) (lf 9224281848650087874586) (lf 22541666230281) (lf 22541666230281)) (lf 125908377247941) (lf 7583932461) (lf 9372063014101892137072)) (node (lf 82209907429036952849072140) (lf 990906280989720716) (lf 3318163) (lf 1157562554194542628)) (node (lf 1351717) (lf 14564368581) (lf 3359055) (lf 8559928838321111941132)) (node (lf 3288670225) (lf 14832853149) (lf 7527046284777389129752) (lf 1044919782924828694))) (node (node (node (lf 7379454317793297612932) (lf 9224254832549881741348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 963880284776317062) (lf 1153054011328954544) (lf 1157532865769537548)) (node (lf 14295474329) (lf 122609439694991) (lf 3490065) (lf 1044946175029739594)) (node (lf 26940786663461) (lf 135804116164807) (lf 3211625) (lf 6125057699778824273932)) (node (lf 2023591) (lf 17114587295) (lf 9372026940224896368670) (lf 1125991174495322134))) (node (node (node (lf 112709673787531) (lf 9224317884044176670758) (lf 112709673787531) (lf 112709673787531)) (lf 128107132035269) (lf 139654621749462) (lf 141297579147286)) (node (lf 10671595675) (lf 14027432137) (lf 3227943) (lf 693629111150755848)) (node (lf 6789194545579406164104) (lf 16711885013) (lf 3187075) (lf 738668406630432782)) (node (lf 8389107741) (lf 1712289) (lf 7600977387255553949740) (lf 1044950569250865174)))) (node (node (node (node (lf 11074117765) (lf 7453367395972985421850) (lf 11074117765) (lf 11074117765)) (lf 1663171) (lf 132506789388457) (lf 9372081006510169096264)) (node (lf 1216014783430656015) (lf 42336231399437) (lf 1153061709118619870) (lf 1157552657918656538)) (node (lf 122606218076303) (lf 1744981) (lf 3293509) (lf 7748380183268449107976)) (node (lf 1433647) (lf 138003407855771) (lf 6420241635954756255760) (lf 7748542316153569624078))) (node (node (node (lf 1188989886728896521) (lf 9076843004048964386842) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 8412634141899923931268) (lf 200119438377004) (lf 1157503178686709768)) (node (lf 97316511015053) (lf 43435743043599) (lf 3514795) (lf 1157533969039278148)) (node (lf 125905692598437) (lf 1745093) (lf 3359067) (lf 891789696731103244)) (node (lf 11879702697) (lf 16980353181) (lf 7526983236581629083676) (lf 882795691481792534))) (node (node (node (lf 10403045515) (lf 9076707901557701165092) (lf 10403045515) (lf 10403045515)) (lf 40136939708425) (lf 16711983317) (lf 1157562552583929868)) (node (lf 14228324484) (lf 13893165199) (lf 3375389) (lf 1157552661676752978)) (node (lf 57727112241161) (lf 1108007568621101266) (lf 3342701) (lf 8560027917512914272268)) (node (lf 8120639513) (lf 1827033) (lf 9371846801737359360040) (lf 1044942872669356054))) (node (node (node (lf 112709673787525) (lf 9076743947946906239044) (lf 112709673787525) (lf 112709673787525)) (lf 8560262142083443769480) (lf 16712130793) (lf 107762944606230)) (node (lf 14698143899) (lf 14027399313) (lf 3162411) (lf 909801896485765128)) (node (lf 19998818348) (lf 1794139) (lf 3383707) (lf 945833992576483342)) (node (lf 4228243487) (lf 1876163) (lf 8043744281021662281772) (lf 1126027458379579414)))) (node (node (node (node (lf 13221798021) (lf 9224254827052323602458) (lf 13221798021) (lf 13221798021)) (lf 1459212463857270853) (lf 1080992018976014504) (lf 9372081009808703979598)) (node (lf 113811198697607) (lf 114912724082829) (lf 1056889) (lf 1157533966891794468)) (node (lf 270367) (lf 14564368595) (lf 3227975) (lf 8560235080896750436360)) (node (lf 11879702695) (lf 9224371956933029609626) (lf 7527055287578597376016) (lf 9224416950041839468558))) (node (node (node (lf 110511187370119) (lf 7305658340891777351716) (lf 110511187370119) (lf 110511187370119)) (lf 47834058006599) (lf 131957100495022) (lf 909815644542287880)) (node (lf 97316510998665) (lf 114912858300559) (lf 3244301) (lf 1157562556342026308)) (node (lf 1368103) (lf 47834326425623) (lf 3539297) (lf 1107962482066112524)) (node (lf 11879686289) (lf 14967070935) (lf 7527055294175667142684) (lf 1044925280483049494))) (node (node (node (lf 24740957921293) (lf 9224317882944665042980) (lf 24740957921293) (lf 24740957921293)) (lf 119310502125765) (lf 16644866260) (lf 1157509776159227918)) (node (lf 1253401) (lf 5436448785) (lf 3490079) (lf 630578716099051528)) (node (lf 128104447402149) (lf 8120901719) (lf 3506545) (lf 7748524300655548481548)) (node (lf 12416524441) (lf 1810649) (lf 9372026945722454507560) (lf 945864778902454294))) (node (node (node (lf 112711552966797) (lf 7748542346939895201862) (lf 112711552966797) (lf 112711552966797)) (lf 181425459003467) (lf 68727732068443) (lf 141300800765974)) (node (lf 10478164982626875817996) (lf 5839167571) (lf 3326251) (lf 1125974681820774408)) (node (lf 1417261) (lf 67626072629275) (lf 1080980471888609364) (lf 6125012664882062114830)) (node (lf 1548465) (lf 15638241445) (lf 9371927868729675431980) (lf 7305649328194964455450))))))
set_option maxRecDepth 524288 in
private def p16374 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19fc07084d1096613642b981030912171c23d8105073e19bc1bf862880e3128c25483db041e04742e784a70c5e01142d881d706c6048c25286310932033c15180710c4a037432d80e109a2134c25984b50d9614242e3810500fe01e433786030b4a04440d681fa80e3128c25483db041e04742e784a70c5e01142d881d706c612641f4806d06aa0d6c17d8463065a11cc18c862080db12a425183ed041e08341248025048e187406286130b4a00c40488636808b0834104820311ea003402e84a9094612943188583094e18bc022800b007a00fc47d803b0042177c21185d70b9e16940ea86350d0a19a40d78113021e127434b81050b8d011610784a5094612a431883db00a204742e78045008f171c0398071086210b2022c11f00a200b402e84a5094612a431884a70c5e126410683a703de040c26c84b309ea141c0368603008a177c0ea81ab03f607dc30481a5027e056c098860a808b128c2548047008a184c2d281ad05c501b625284a3095218c41d3811f00ba040c26c84b309960144016820d040601b403a85a5085a0b7c05981a9035e18242ef81a502ba063a171c4a909460b8c09084cb07d20824059802d0062156c2d846cb87da0f8c26c810300ba0aba35bc0591249190e25484a3034610f2081c1ef020518ee365863b0d6e096435e45d78952128c2eb84090c85175e25484a30bae184a30cc40b0c3123ee1f483db041e08242ad8021023918f600e823a8ac715c42b14607894e129447d842d0c7a181a47dc40308b51b2e31d825b0d95181e25484a5094623ec303863092330054488c0550015190e20785de8acf100c09d40cf800e159c49485751232033c321842d041a082449081751222154a490c3ed07d209e4215890a8baf102c2eb40cf894e1294067845c8c87129425183ed07d2083c1068209124200a4062855b0b4e16cc2ba84a50946129c31984a90c620fb41f482790c2e102401886429243129425184a70c6612a431883ed07d209d42ba89210c2d24a60118025124f129c25284a307d20f6c104845d03a20cb44504607885e181a48cc00101b2000425384a307d20f6c104832d01a2249c48c802506aa11bc0e848fb8952128c47d4927841a0824101802311e92486204863b0d7a1b2e12b86ca921712a42538423094618bc2d885df0c26103c019864291f710ac218c4310c0515d61fd88ce8acf0cdc490450183da072423a85010aea159a30dc271046d18660178642885b242c31e842c8beb22941f9404187da0fa41068209008223ea216c4a309521864252861b085a17d244dc3f3113609f2492c0270015248e1118913922604ca31ec20d0406063a31dc63d0c7609543214921894e12942008458923f0054005491d8486089448dc8b50a3524661f482090ab514d644f817a86330c6429a8566922f089c28c84e90269245627581429227139c28bc5390a2d24461fa88ce921f088c288c3f30a2224362b785409217100c46748ff80a6002a291c3ed07d200640068278895f12942518485072e12ba279c4f30a46090a24fc20d005600a40d243d380ae002a1e5c4a909460fd421d43b989460f2c1f8435f893e0d7c1dc83d284a30854128453b87b6128c47f411b87b6046a078c0f100150c6e1e9853b0635242609481f30421241e1ff813a9203084c17483c1120624041f8828306da08ea227c4a905ea113a327c64d0c9e0842482c4a9089d240e1d483ab047522761f9889d02f12406174890107e108e610982389203097c16d48ff85b6109c21e48fd80a6020229dc53b0a6b15d429a48fb82e600ac13b48f98d3a1a6c10848f787fa08e2357c64b0c920842356c6ad0d5e084247ac12b0ab60fa410848f386da0bbc114827891df084c47748f186e2156a464c27d119205ea2aec12b06e603a22adc12b01d113b61f984ed028112760f7849c893710941fc424b842a092a247c49b091d127624e83a703f6040c283857509b1142e250844703f6156c2ae850a91df0cac18948af84260984125455388060fe2295c56f0aa513ee464827e895f04fc25484a509460834212848506ee10ec21e82b1032e069416884af09f5148629c8520895f05f427e84af0a560a0445744fb91d21a4a256c4ad09f523b60cb817c91b3066c0be44eb91ae13aa311c05111b113fe25484a70c4512c625884fe91d713fc11184b10a3123a614088e7919205f2472c5270481238e25884f291c313cc12285238962148a262c5710989237e15b88cc8c471034207862291bb004c45548cd919a0fca294c5650a5113a625884e88ab3235c27b45338a7214ca298c5590a61236e1f984ed89da15c42a148d98032002a46bc56f09c112f62b784bc91ab230c13f489b913614a2469c4a7094a0cb422c48d1816a008402880a4919f129c252845a919b1524463828091970a5413f88b7916e088a464c4fd118f14e429548c5852a09fa461c52b07e612bc2a448c180a200a400548bf850222f612285278a3a149a45dc295117309fc11388b78a4a22d62b785109167014405a80a491631a4c457c0c90cfd12ae27c84ab09da0502456c0511157008400548a9852a089a453c3f3048a22962a1851d8ae2147227dc4fb02f5228e2b284fa8a8b15141f948a186aa11ba44fc3f3113b13ec44dc5650a8922660a2889789f20b862b884ec83630b840d8840d088d) (q (ReplayFast.packedGroup 6 0x148412145e381961dba2efc0cb0f71177606587728bb7032c3e845d9833e058e0b1814a820f03ec094810707e10e861d084fc8baf12c40bc45d384ba09322e8c2610499173e0a981328b93004c25045c7803208ea2d9c8a311b116c606587b68b4f0ac416b85830f11169612983170941149e28e85630a4d167e0cd81448b0b17d41214583852a226a2bbc4250ae5144628884468aeb032c3da457384260ff41fc45718a8a066c45181788adf0954121456d884a01b22b5c227060609fa2b4c18502f515960cd81788abf0964121455584fa0ac42a7c24d04a6111a2a6c25b0e05152e1fb88fe8a930adc45e827c8a8f0bcc062454386ea035a249c49308751506258817a8a7f0a6429ec0ad00d114e60c185088a6f0adc1c0452f8efa133c3ff450d91da12360a58467091a110c21e82eb0a19149e12282b108ce143e24684428a1b071448245078a8a228c0c18179032e103c46b85068a1305640994507829614160a681328a07068c0a54501849a094c11144ff832e111421f44fb89ce13f426f44f5852a22dc13e44f38a2a132421b44e18962137e09984dd82f205340cb814a89b7014c00c8213001501b6109806c89b3032c3d24433890e111421944d7880a007c11d44d5830a0a6421b44d3853209f2268c1830a69133e15b824483bf041400a80d8807b077c01e40e5801e0392080c121020113362878502899714f426f44c38a0a130a260c539098112ee29c84ba899315942aa44bf8aca12fa263c5710a9d12e62b884b8896f15bc2a643f38a920fca0fdc50d03f5049625484a30875047e1098622822b047c08a40b1824a02c225ac2130c7912ce10989028943084c47b40c7825a031a060c12d0181031609680c4846f084c11b40c3825a030a086c12902190a3610b828c823b049c08e4119824e046211ac213046908ee109823a8623086418841b1894206c2119c2130465093e10a824e849b0854126431384320c4a144c21705110a4610b82908517085c145428f842e0a3a23cc4a708f1125e2518496891712942454113825a044a081c2130205127622282b1087d12660aa8489830610c223dc2d70052094223ac155028511ce19e837b117d111e14a822288630b7c099440f8a820fca1eac8c305020ddc1ea831584320c5213bc273002609da1eac339114d0f4648d8242877b149c14043bb9236088a1d3c00d11fd0e9625384a307d20f6c450421f84aa087a0e3c4a7094611bc19c81c6874314e42634381868609121b1c15702850d7e25284a3072612121a0c15701c10c66011800a85c7227c46c41af894e06bc17142f9830605ea0fbc29511a906be25381f709fe06ba171c1f70c1e102c2e942df87e6243427042b985c2144a123c511044d083e10782b90d99083e123820e85731b241a0867a848f0cf41a1868283ef12a40fb41a98952129c25281a8841f1b6419f868683ef176427f860c83df151c1f941d791b6050a0eac47d11d1071e4708144835f10242ed41ad8a960fca0d5c54307e506a631685dd081e18420b9c2950d1d05c6228854482df0a640c2812282b7080c0f4413184aa088a091c4fb02f5046e2cf85a3012a1652074c3f3114a0902072c0e501ad00f601e80e882270be40e380c482230bbc1d583f0821f1284223410380260ff430d40f5801e0f941ea8119023a03d445540ff8036241a071c219065a0c4a070c4f3028502be489822480f3005447f4075802a035a039c55f0a7a133a038c4a5094616141f683e30c0e01cc46783f5080201c448c82a880e701cc25284a3041e0fb410682090002033c03a802b005200940b780c50b4e03841fd807880eb129425183ed07d2233c20083fb04e6185c31d8023124d01ce03a8073119d01ee007800a80eb181c25284a30b0a005403a807b001501fe1fd83f880f7181c07184a3094a01ec2d3807f0b92005402e80d104f600bc1728125094a128c253863307d20f6c47d85d1015e187c141862b07420eec07680ff09ae13742bb850f0a6e14fc1c0835f05f6189c1248354815f00bc17281b3024a02441de80af099215dc29782b881c7181c25384a507da0f8c154833708b9038625284a3094e18cc017820f07d20834104802b004a05c407485e30c3216ca06ec1830d51033e201813c816708540098263046d027629e84da80f312a4253841c80e30fb41f1807107f101ce106820308060652038c401055d01b620083f8808f0074005404580b2002a017c4a5094e00bc1f683e308ba181c19b82ae805f12a42518045094a18c400a802f0b06002c02380fd01a101060c7808a80630fb4107820d013a0312017c4a309521294318802f03da182a017c4a3094e12a431780450b62075c1b1805d094a18c424c820f00da0f441d383a50b8e10b4082807f00f2180c2d281ad00e2046c2e7807308ea101c0598031005e184c02085de8167048c07180b309a615ac2664073824615a42b684b5096e133428484d5015e07ec08980e080e300a401080270aea01c2036c04500da00a4010802700e2101c25184a7095218bc02285b103ae0d8c252863109321404305407187da0fa4106820902e609dc485406d894612a402285b107d20f6c107811d0b9e01c403980dd0c4a01b41aa83ed07c6181c4698401055101ce25184a7095218bc02285b103ae0d8c091805d094a18c424c83e307b6) (ReplayFast.packedGroup 6 0x100c13986bb0d4a09540c185e884930fec36b422f899210d2038c02f085601c20adc15301c101f61fa807d045e0d7c0ad422f80b60e54147407d8796189c16883ed07c60f2c1418313045e0abc18a828507ee0fd425483db023a03ec03e80f1049214ec0a486a88c4f0f2c1fa84a907da1c2c313865b011a1ae429d43a182fa0e8404c465b8796196c1e582d10192197a313c70b07b60f2c14183e90c4d196e168865a8e170fd43534683856e1a0a384c2930d0517ae20585ea8dd7151445188ec8dc700ac12746ad841a082410181830d59192e0c181850c951afe0ae801102751a4e36a82950d7d05ce0b986928db30cdc11c46d183ce22c22f0c4a509461782365c15502811786242837711d1103612984a7094a06a420684090bc109de1f683e904ed0c9e193827c8d73073c354c4a9094608340d282d1087518ee0ae863a8d4f12a425182c908751a7e012824e8d2f08fc099468581961a12347c91502651a1e17081428d07239413e467f8da21b0c12a86b88cf7083410482030d5223e412a869e8cdf008c0a54431830210c21ddc255077519a648d824087770eec120464983e6043231ec3a9073d18de1b68365049518d61fb800a8c670f241ab44c3898614b22a7c3170a9d18be19c862b862e0c42314c2b10489184e40580c90f89128614a84a08c1b0f9415445d7843223fa2e4c2f1120914be22284108a4f0adc13e450f84ae1c22286c33d0485141e212821307f10bae175824c82bf057c0a5444784b6111a246c17f02f5105e29288b511510ee60c28068872f085424d43818ec6061429e43278bae14b2118c02b00521e4208fc2b70701022e13885c880831344283811f08c6010400080270056008c1f985210a2e022c11886130f1218bc37542318f72211414a82310a1d022e2a2852906560c4c315860c8083010408f8507084a134404583f30356148428b832707720ddc1898315062e0ce41cb861311521e240d185268773086421283f907e614842a2852904fe0a0414a82b1108a184c3c481a30296105c21f4327884a06ac2b183f30a2e14841938317072e184c4548789034612341a187b6872f22a44224327884a06ac2b183f30a421514294831306220ddc19c827f091a0a540d188450c261e22118c39701921ffa116c7ff045703243dc408b8a0e0cac08f8507084a134402085730356158c1f9831306220ddc1cb8339091a068c290852f01921ee446f876e8083141c268854507e614a428b80410456188c11683171152022a116c3130c6a0ddc462422b823e141c21280410356158c2a28529114613441158629062a0ce4286422b8a8a14a41898377072e09fc14a87fd024b03243db40418a0e086421283f90a8a228c294856909a20494191831d045e08c41158629049a01041dc41258ba61094189837704fe0a0414982b1024a0934310822d00830104324408b8c4610942b9869b0d3a0c9c1908632810f022c00180868c6b1a6c34e862186260c441a286208ba70b042e946338c420fc41a583148c630034027462986ee0c3c14082b104a1188e1608265049918361898311046a0e34311454f86ee0c4a1dcc2c1084a18a41dc84a50909141e08f860d09a215b4424854507e6160c45185210a2e0ac42b485070eaa153c42982b70f16068c45987110c5f095c22345c7900614de06487bc8a0f009c015878b10a614dc3de42a78056141a11fc4ad09c9047e08f85450a5218bc14a827f06ee0fcc28b850e823f18bc08f82a709a21834429842507e6160c28b81ab0b8e08fc223462f823e06ac15384d10ada211421287b70686171a316c051123d18ae1bb829304fd171e17085c70289189e1ad83148b8f065c293411f854e13443068841107e047c41e85a7852a12be2a283f30a52145c250c27f06ee143a08fc60d10820fcc08f85210002184c3c380210f6a1c2c1a1824304a6096419584a11085047e30688410a8a0fcc45185210ad21d3c08f86130f0d0a9e268860d0c560a9c14a854507e606ac294851705c209fc1bb8467005212bc287c313062e089a257c59f0f15119e14a862c854f18ac26882a70052119c171878888cf134431582a7095e06ac170842508cd12be0d582e1004a00a40a1814502ae066c37544678ae600a42cf878c854f18bc0d5856305c2109415384af04a20ce40a28467032e143a257c545114623642d342a78a8a14a445184250ad212bc0d582e10ae6171c13e827f05620ddc126825104be0974131834b054e18c43138229062518c61b186e28c4f00640208626854f109425786a70eae18c415383f08b8f151421288a30ad212bc0d582e10526171c2cf824d05ae198439580190c51171e2a288a3084a15a42b982930c6206ac263825304c614d4217841102ae1b8c20083290b8d18c621284af0d4e1d5c00c86268c5f18342b688488c571344315462d8b060fcc15885170a0118ae3da80c903ce1fea314c24d05a608d41268323063a0b041f8462786560c441898235068a09743104613856e237c12283390c25189610c849a8c470d9c1ad4621870a0e341f8404184160804094812d0081187e1b383108c3b0e1430dc32706251866432819b0f25185e19483108c270ddc18a456b8a8a0fcc29485170ad5183e05b80808c1b033426881e70c17032c3d1460984a609321c0c5f50701181e06687fc8c07))) (q (ReplayFast.packedGroup 6 0xf0c21d468580aa0af414f828c87d3032c3bc43cb87260f2c1f4829086df0dbc188467f8752082233dc02504da093a335c0cd01961db2332c34f0621197e14a856a848f0a5412341f786f607da152c2a504110be625882f88cb703243bb465786d6092a327c0d111e20362325c0cb0ef500be029802e8817100c205440d84ba1032321c401003a1b622ddc4250b7500c600a8030879710a41e5463b830a05e201ec12b0079166602c85988c53096c11246278766122a310c21507f118561a182428c2306d40d24605869e0c52300c2d10bd117fe100820b080a063a2cdc1970b35106e1fd8477083510761fd8477083917f61bd88d48bf7065c05041fb884a0fbc1f2806d0551027604e81fa8bf300841e9458584aa16122fbc3af021917ce128842b049917c612782e904a117b614782e7052105ce0438081075605ca2f5c2630d3d159e18b80d8879f0f3c24b440b827a102c2b343e985ce092418a83e9062517a621382908bc3003445645d5830e04ca2ddc491087516ce129814d0841163e2c786c48b370b440534599825a049c01482cb0145163e1ca869089d713ac0994579802a020a2a5c47708b502a61fd84770841029e053800501510d760f18202832709b4012824c832306440ff8192809f013c024836705ee0822087c1b305ca043a1acc35d07ae0d62139c213042a0f7c1f082728a770f3c08e452386da0d94127418b869609420c4c1890316080a281c05905960a32276c251087e1104212835e85d7113c17589048997009c28144a9884e0b4414640c585ee0312253c46f04a20d9c1ab44a5875a122a251c43b093f110c0ddc1bb120910ae1df842a891f0a5c111447d84b6088a237c02b049911b61d88208887b00ac128441384ae088a1f6c3ed082510b60b3866e88570d9c088440d8542097c104440b83b210260de81f104050576096812b004600440ae8048880b006c1f8c129025603421f6c5210aa10fa61b283e3878e08221edc49108dd0f2e1c9828e84fb0a5413e43c5878a03dc08c436986d211e21d2c42500fd0d7e1e4846d092d0d4e1a9806100ca16621a9c5bb00c6163a19dc109060f0054068427787260c4a124c3ab07620c4a083c42700aa0a94146402f805e041a108c02f0c4104460178110841f00bc480420d805e2422104c02f07e1080e017821083f30a4c0eac2b10519071e21383f8835f08fc09a41a9856209020cac2ad02e700641544171830a23220a4c5cb0b360406048808f064d027604e8100828f094c288413782ae050206ec89902f9027e22881ac805f00bc467409991c6050a03ec45107e501c60cd81450b6613ba017c071005e1b44200802f00e21b541fa84a9094610f40cb843b0562129c03e866505ae190c36186b3038e1b4c22884ed07e60534290824104a6108c33f407d811a01c401786d507ea12a4251843d032e08340d281cf02fa1b4c451817080e30fd425484a3087a065c21d82b100e20a4c03e407187ea128c254843b056210f40cb807100fb239c13e407188060fd425184a908760ac421e81970bc2027c03e802f00e21ab434981790032026427e80dd0d32231c140837d11de1b6a038c203041a100c0c7809f00fa0fd425484a3087a065c21d82b1005e129c252811508020fec14a807102e61af434e81d50a96060c29186010c0a10242f6411586fe23a206ec02f07ee0f8c1ed88ff073d027e1fa84a9094610f421d802f07da0f6c24f809f05b50266101820d080a063c00c803080fb0fd425184a908760ac421e81970bc20264200807c8133100c01783ed07c60ab408a80dd01310456101820d032a129432585f281bb00bc1f683e3055a10b41fa84a9094610f40cb843b0562075204cc3f50952128c21e819708760ac432b8185064d01f6106820904060a6414a864e8063014c0828088805f0fd4124802f040608340c7840507fe04dc1f4807d07da0f6c3538273074a0d4c10781af0d0900be1fa86a7049200bc03e83f50952128c21e83a50d9a114c375402f87ea12a4251843d049201f41d2802f00620cf40c18098806300bc03e83a5030600c404cc4030d5500c625483f50492128c22981ab0a3a18a421d402f87b60fa403e83f5074a0d4c0cb8031049212a4251843b05a20ac406e833d067e0cec335817909f2228c2628099028e045401741478492128c2158115085a0a0c2ff83070a89045612481f9091e15e426580cd0229037625183f5095210ec0cb8249094a17e42fe842b0be20a0c24285f708fa1b74229889c80631294018807d07d20f6c1d28353041e17ea018c03108060fec06e403187ee0fd425484a3029210ec21e86a90806192c02a81470546006404283190061051e20383ed07d209cc0a381830cf5051e25384a50c2a102c0a385d482930fd425484a3087a101c1fb83f50d520d7c32580550292051c0d4827700150d7e20384a9094a0fb41f4840504e6184431d81a8849301f41fa84a909461a9c21d843d0d920ac40cb835f04920834101817f031e05e41ff813709f21b5c206851d048109261af807d07ea1a9c12440e984aa03a2124c6c9094a0fb41f48249080e100420182730d761a9412a81830bd90d7e03e83f50d4e1b2425383ed07d208341018249080e1004201818f04e61aec352835f04aa060c21585eb12450d7e36484a907da0fa412484070802) (q (ReplayFast.packedGroup 6 0x32c064858f01d905ce0be84fd0a2e00bc094812b0196240c2d083f101aa003c18b869d0c8103b6100811b03d1021e103812d0252080410580ed096217fc043840502f6060c35740ed82e603b401780cb0192194c2d0864682e714b409681290bfe021c32a8651118a194428c852d06f612843294149880a1982080c1490b86052401781290256036c080805f0b550526017812d024e04ac2ca80db0b1103e6064802e819f003c18c402f81f2033c33e802f052a19da067c0cf01f30cdc200802f052612d2067c02f019e16fc32240ed825a04a402a8578805f00bc322812d024e1014338818107e203b40018001001e145431c84bf114614f40bb85fb0cb103b6094812b07e2035400e8317044e19da017c02f0cfa033e02a8015099100be096812904f617fc01780cf03f6021a067c02f04f617fc09681270252033c07c81490b9616f40b980a7032e05e427e88c704fe03b40f3866c82e7033c15888c882930fbc1f282ac81f3033c017827b0bfe04b409383ef07ca1964212806d05560522067c5b90c8900be2ff81270252240c07c802f0c8a03ec00180cf024e04a448180f901f6001408d86590d12048c464817b06f60ac415b84fd0d0219e428b8313049a0c5c1948253044219da07cc27b06ee09fc29684b1120617fc07c817302f5033e0c080cf0ce105ce096812907de06140b986448b8716dc02f85ca8b7f0a6c33b45b9880a061c33845a1824e04a41ca805b01f5167600e83f08b2f03243464591880a1a8a2c6c001047106a612981a8835f13c40a1411b824e04a44834091830206ba047c12d024e04a4048811b011e179402f85be811f023c04985cc899317fc2644353825a04a41a985c30b42017c2f340958bfe021a048c12d024e1644048858d00ca164c04a85968b1b04b409381290b1a02542c54091824e04a4031809100c216d22c8c59100c216e22c8c12d02521674032859092130f74093812907ca002410c839b01f5241e02b80fa8b830a4c091459f8aca225c2cf45b9824e04a42e0808f0b71240e10081e88c1b0ddc09144eb833613aa199c3ef0c19011610b80448283066c0a0402f87d60f74093820107de00bc0f4432f865e0ccc104404580420112480c3c706ad23fe19b840108bd23ee12a891c86df0efc189436988f20da41b744ed8056067c0a581c509d923e60fa84a50c36122a47bc1f503d123d61b58371062123c60e180c680f7008403d46ab83b61aaa25dc1db0ab5042e02a84c904120a7c085420d83b2083201cc4bb0a2e00e411280df062e035a34cc3fb065a0c4c18888b7077e150c1ad437f8f061e5c1bf879c87c71a641f148ed89660e72474c35906ae0d9c12646db81421b6c05243b7876e0432472c3110002100411d449385a6124a1f1c36507c51216212848491c30ea41b283bf041108ee11d82388a87150c22f48df852e09fa456c1dd08b51ab608280fa847708ec215831288db08e411b836508d905ae0b580fe82b7095c0ad42c780a60b1a145c2e905150f2e21483ca8a970fec2a5437d87f60df2342c02711590e6602d83988caf109c3424389801a02d4010804c86e7085c0148044858f0e241c882c684d30dcc32b411184d204421c4c2c707121ab2460c21511810bae0e282ea91b7055434748d38592094235bc2170d6d0e66214839888b3060c22c447184aa0554070446588ca094c238842088b30a54091437d88ee1162140c37d05010bde17b8278919f0a5c0c08122907720ec22988a6918722ac22987f8917f0a6c11142a5854a04ca45ec47108bd22ee214829085170f841ec82ef073a0a2a45bc47708bd22ce4468451111522c616b8192915b0b5c0d184ec8fa310a43e846a5884e1a92455c7f108a21fca453c83308a220d2452c85d08a2217a366c37d117518ce366849f0c6522861ec82a8913f0b5427d489d830605e220bc41704f90b5614a884485870b5416182089133139c422c517118e1552421c179032e10fa1a8c35105a6094226fc18309bd20fe1178226907b02d404147d1858e0e3c1c386ac858f0a44163828e84d70d24135824e8f0f069421f446f85220a34141c28308de10ac21e43bd856e0ef4267444f8b76127c226844e8ee7059c265440388060fec4024757835223423a7c3fb10551c2e20184010ff91bae201840110911b8e1fd87ae8dbb0fec3f746db879a046236cc3fb10611b2e0aa85d489d7055427586ca8da71b4c20746d78382241226ec18109ba175236ac29b02611b4e45a813087330e64148466984ae19a227dc18309f5075614981d504811b4605a80808d9b0fd425146698cd2104a0bac14b03b205d2364c25b02b2248a152c2a5086910be284842f04451b0e29c8706845f08bc28a449f87ea124424f85ba867f0cfc12246bd829a132a35dc25511ae22d425b8133026210be21784108d730f0431e46b3820a034a356c055053e082415d828c8a8f0a4414683bf07560e72163c2c7053d0226040854701111aae1b5855a899304a40968080854b1324272410b8216022214fc29f0549062e163818a8d53095c12145ed868a148c188451184ae14421f1c2910bda0f8a242c49109091a9e1a282690dc5108e22482ef08451a9616482910be60a3234fc0cd0ef91a7612b82248bbb17743ca469987520ec4147441587ea1052349c3450621105613484150412) (ReplayFast.packedGroup 6 0x10342358580856b08643e582150f8e085c3e486730cea0fcc2908517097a0c0c17f88cd11aa090c15a82dc897b084c3e2821711521f2214cc4d305320ee60568525097a0ee2255c02904990e8e1ec8427074512a60108051016a1b6a252c6870a2512460cd84ab0ac9120e015814a88df041447e40b384c202ca236c1190145116e001802f880200ba226c4bd116a01ac11380fd0acd10f60c3853e88570a24146805b07390e8e16684a286371854290807c85bb0b741d1831a882b060c3a9440d8906129215dc455081d0806144820104a1019615d806488170ff414f4307820a0c1a204c30f01e60352202c05902e10fd618a831306470d2c19180da8587109c469800504960b94146428589060b0a127c33308bd08fe188834b062600142f682850706097406d40b387fa093c126823f07fa02ca1e9c24f12020932169c021001e0f4a155c2d30555037e01285eb01be09321f8c3b101b502c600583f701610426084864e87df0efc1cf43c1820a193a1dbc2550a190ece028860e80df059c0374285800a000c11a828504990d961a7809484e309442f883c10752148c06d41d983e603cc1db417780aa05da059c3c70415022e1fe80130cf6022c059819306ca0ec41e3823f01b504ee23b88b70766116a085c05502e102c609e813b01370764085406f8cde008c10982710026040c02682f30632026c03780b087d707fc0d243e58536061421b40df878e037a0f0c31306220e0c1a380da81e3100422f84610426007432180d701b207840fa83b7007e03c21f1c29b08250f760db81a4847306040bc4237892210942dd84a3089a172206fc01d046e08e41738208806b037c01a43d587aa095428743d58a9a20921e8c6a91236104a1e5c39311dd0e8601d808086eb125c21d4361856e0f521aec2950da5090614a868283f3148428b824103f2088a0eac1ab0da614740ea40378972147412c8037048106ce1ca81b306290d4e1958664812b025418a41b387ea0e5402d81b2840f09541e886d48127096c0ac86bb0a36090a01bc093006d06e618a81b3840e0c4a062c1b90189062e21481b2821f0094131824c816306e4061408f8592109c0328323063a023c06d8005031501ce087807301610cfe196831086370d8410e831a866707841ba855a807f00fc2ae42e587620bbc06d40b185ca02c2197c183030a1d42193c4550bf90a3e22a837b119903b60008005051a03b414742ed88a617d428642e9828a225c0bc42038652080a16dc2ed11e10b1e1e4843a85870c3c23042c183060c9a156c36d0c3d0aae16080da83670e1c14740b1836602c214fc01d005d0a0e28c84e90a2a228c00284dc84df10f42f883c101b505960b08165012d08fe173826f046d08ee18886b9062900be194802e8443006c08d421190761154453402f805e0c42107c2e905ea16ea017c02f0475082e017846c841300bc1974207805e0f8a101c02f11c9080601788e0822300bc08841fb805e0b1a0c6c02f05050626017846e82fb00bc1614177805e1f420b8c02f0795057e017829e82bb00bc20a4149805e1a92096c02f0be504ae0178188825300bc1ae404f805e013a093c02f0855046e017840a821700bc2044101805e103207cc02f042103b6017820e81b700bc1044097805e080a04ac02f04a20f042f883110bda19fa047c02f00ca0a34148822911c2092a031c02f00ca1744457800500c5019612e829d051a0014126406391c20a42030c0590c01017e2fa833e805f167402f802f0bfe0fac1ee83ef07ca0abc00a810a80bf0ccc0174033865a1182017c02f00be00cc2cb405f825a04a407c805f00660254323403383ce00ca02fc02f0bfe018414d80db00bd0186031806080bf04a409585ab025a04ac2d7805f0b11018e09681270252018c2db805f0b29018e096812702520194031858a810f01642544045801e0112019c12d025200cc04380950c99021e01985ff005e04b409584050d36060403080db01da161a030c12d024e04a42e585b500c2164a019c12d024e021c04b85ff12062424019808f0cc6015c08083d30142065c0be84f711ae003c31f84050d4206042e781a30d6104061f583ef00520084360827502ee18fa047c9030bfe0a5c0ae811b011e040208dc12d024e0ac40a4811b014e0ddc0cb88e711bd05260c0814882bb00bc093812b0b5e036c2e54101825a04a42d185ef00be1712047c2b102e100ce04b85ff010e0f741f7808d0066065c0cd808f05b604042ff83eb07de1ac4015814b029a05cc350815d02be18fc367827904b60d4a0b9c181047e1752019c5ff025a04a4095817d09fa13dc28b88d70202101435081810baa0fc406a800f062e18fc11280ad0066161a080c12702520a5c08040ed825204ac2d480610b5d025e043805d005e082c095821701da06340be84f9098a080415881fb0742025c0b980db015a032c48185a100b616443208181019e06942d64201884e0a3402d8902831b065c07680870402017401780cb02e6023c0c689028403085c043805d005e0fac1f782c903f6066c0b982010196032410389030b42016c067827502ee1902103c6c50b421a42100c02f0196032435a85a10d1507ee076802f0192032c32e818d8b42199a0bbc25706a505ce100820b02e503b609681270b3603b20b9c405031903b60b98599005e)))) (q (q (ReplayFast.packedGroup 6 0x3cc0878035021a016c00288d3077e0e741f082c9084e0d7c25140f3884e085c03f40d185361d5201ac10f006a030e0a480250592109c146810d0732085c03f88f304961aac2a380f301a100d61648427051a0eac047810f0436085c01a811101860bc4157813702ba0fe209bc42701860b2414682f1021a0e64125854709761aca088c2c9084e0a341d58189021e086c0b4813d072204dc08882af04960bc421f843b07ba11a4211413d8592109c14683ab031204340b4839d0786110c21d844b034904de1648427072207ec088813c815b08bc11140358592109c0c4810f02d200d44358799015a044e27e88d8818b0f0c1d140ad811e043c0a480250e3e05a43cc842705920a3414984c10a2e088c129824b077e019c1a4815f0701019e08682c9084e030c17884c8806b109c164810f031205240128169042e00d437687170336051427788a30aa622743884035811e109c164810f03120524012828d052604dc1d5821b073205a412d847d0a2612e417084c701a608c40648811022610fc06180c50eb2019c0568034818b05a41c88427059206240a48025051a057c1a4824b018a1844237411382260bc436b846f055d04de3e586f90fde096c23e851301fb0b8426380d3826e13fc0bb406788fa145425f80ad00ce03f40694127857211f2061c10d0592109c21d80c3092d023e047810f821e0b2431b8127000a17a41c5830f0585043e08682c9084e043c1ec8201049a13140028567051908061ec810d0592109c17a843b06220d3c24b410f86260e2c1c18200811f0b24213823f05120434146800511a60efc21583a900aa023c3ea873b00c6043c26b81850fde1be420887bc847f023c1648427047e234c125800505de1f542f4806302020f0c251423f811e0e6416484270faa0194031858909460f24200820a84031a4c06d41278592109c12688d306960c3c1358288811f0b242138201024e019404780050bd20a341c583830202036c1a2824a811f023c11f8148824f04341648427024e0a34144800500aa0e2c1c1824d11a60d9c1a7835705ea0dd2093c10d0592109c09388d30496001417785e90716044413581e10993125c2514127821a0b24213834f06960d14093824d000a17a4264856785e20dd2093c34b024e09ac18942018592161c2b385e9000a016c12688d304021626031810107920e8a2b3c587021a0b2421383ab0b120e442b3806500c6040406d84a304960d2424b45678592161c0968025031a109c0b482170f26219438c88d909f20b842b3807f10e916262c383ab021a0e741e183a300c608022c3c2c9084e0a3402d82010592109c144810d051a001446983bf00b60e6420088ec8823056434b435781b60abc1df828885bb23ac31d423781921f52114c0cb019a1e9a107c7d50403032440c417782ae1042086c1e507320b242138217021a18dc0bb800502e222ec146838f05860d5c1d2823682ef0e6408682c9084e09340bb8065045208020bbc399021a0b2431b817711a60934213858705ba0a24100838f041e23a22c3c24d05de0ec41574399800600040a4410d85920e6421380d701b209a40bb810d0bee0ed414440c38592109c06183c311a600142f44063859209841fe80630b1a17422bcc4270ae5018e21382c900c5159e0cd813680d313f427b84c10a5601a4039843489c3060427484e08a8309540fc4075842603c419b88ff0bc20ccc03a4437830610dc2a08556886f0a5421b455f87f600ac2ec81cb012e07d42304227844e12b625685148abb0cf4267454d81921cea07fc02b01fd150e47184748a7b144c170847482cb078c0b243ed82b209641f6855e864b003c29e42e5864a036a0eec31307f60b940ee44f391520a54279453f8306236a0d9c1b3038d11ce15b84728a7b0fdc2fc4239832e08e2235c18102f5117614b88990ba90da600684dc83bb0c4422e81dd08d60da2292c0e3067e0cb406a83bf11ea0b941ad846b08b912ee1b584c8807700ec25d40ab80ae02aa1aac36706a914660b2866e89bb085c48840818102020c0bf85c089570324401449f83ca072c04b444f859e036a1e8c3d10e210a8e151808688430b3406d441d83861b6a20dc2d7093d0946126825106ce106c474820f0c65106e1ec863287ff0db416b844e84df0a544548223062e094c20d413d8692092a07fc3a90a4609ba04dc01b07fe03fc04d813c84eb11dc1fd841d08420bd413a421f84aa087c317824289270cc42a142c385920b0a058c01b0161037e13180de81e30cdc078426f805609ba237c01508dd04ee1fd813a838f085c0e3440d884a124a1b6c2d709550b960fa840c84d70db41724265804a09aa0aec26502b90b1e1fd88b6808f084c02341d5830e173a027c18303a9012e027804a81870f1c16340c181460b6426e404f81b60dac06180c10386013a287c2d10731143607980d889bb0b1406d44c987560efc06d44338fc61fac15b877888370df4219841a898b0d3c12544bd8c0601f222fc2f90a5910261df835b07be0e7a180c00d1181035619f832d01c6035403a8409075e192216ec42907260a220eac1850e5505a602c8029029104e612a81d48257025c095816902710ad615a82dd04261f1410c87cb08aa1f3c10b87c903ce1b343d242dd84321f2c22987cd08aa1f3c1fb831705fa0c040f2846108be) (q (ReplayFast.packedGroup 6 0xa5429341fb8eda1cc42f086ee83eb1284401414f8032053a0eac7ff0efa0a542f084130e01053e008814f02b60844268414f9006202422885a680330064405814f02371ff429f881a8033053c00c8807102614fc41b40198236053c0ea801883c30a5c25741d5802207540ad881083ab060c0ad818991b620c207ec78301fa139a00cc803043200620a7c14f023605f606587b082d7032c3d4414f829e059c40c414f829e059c408414f81c200440b5840707f6059c411869503061a3c1748151029e066421b848702fa0c5c230417d83060a5420b8917107e0acc0f6850a82d7200c0b3c2190749056e14a818308be089c2a7827e82af0a540a1c155094a04c200cc0190935046e008811188a6010207ec02905a9038610a83a481af0cf435440af802a2302037c2df03a9018e00e88ff066e035a017c2c70222152a008c01101961eaa00fc15303ad0046414833f044200440e7802f102e007c415880100220ce4031882110520864194845b080201bc083870480df22f41f6402f80220ce4400801f105600bc382802300c6208412a88290ade2474037851b062e0c4c1df835b06d6081c35d8749029a18c2017c0630126208200fc011039e00bc00f406f8672094c156891d06b60c5c1b7402f802201bc40b842d02ce018c4108829067208641fd807f01fa0c4c18b891d04a610e420f401f8d5603544144017875e0e7a008c339101e005c4158063104200bc400811b0022007c382881704b60d02017c82900c620840aa847101c2205c12c8705002600ba04dc51d05c2090c2d98142802f203c04d88010672018c410811b02d6007c00b8705102e1d24354851b116a0f8a04dc829013620b41a683fb04320fe4196837d06260eb4240839e813720a404d88170652118c0318219015e0c4a04dc82900c6208419c815b01361c1207ec219015f0e94204409b801e1a62031c221100202bc414809b00ce018c1a2834b105a1144417861d01fa06ec382409b9052026c415880f067e05541a2834b069e20b42288143105e13bc30e88a301b603f438288d9004a099c3c0817d049902be40080af054e200207ec02d0d560352057c09b10561264407409b9052026c2058816813720a404d880f00ce0d2c353802b0abe188c172409b815e026c40040af905203f4416834f0c0a19ec1888705062e0ea40a98321055613141298183015d03f620382190e9e126c417845105c6075c3c0815305ae064c382409584b203f40d54019812a200400287ff02ae006204ac4030e1602543ff818906ba002c380415782ae0e4c40483830716100c385825503861d0c32b80db063e07841888807067212f20e1c20706720cfa0abc4030e160c54189833902ad0626201870b07ee0a540c6877d0bc21d0c36a85130a2a1474294827f06ee006418a83390add025620183fb0312002c3808025012a200c229880706a209940dd83e1038611543be841b1011070e0c480951006114c40381cf00e21fea04ac4030312002c380802506ca02542f6834b100e1144404861d0377009406d82ab04ce09320c6c255048106260c4870b052a100c1f985830a2e0ac42238701004a14020c4c0051001055e18b88fa8017002c00cc60b1005002e00c87fb039e002a00cc0190ffe09640ab833f0672038200cc00b069e0cfa005c80708a6200c228880900161ffc00c87fd04b60cb4189827706ee232c400401988020e5a005c45310060864228880904b2062428d88b50a56063438587fd08b60ca4101800b02e2118400c8801090e13543a1418d8c52088c18b8277052a20020c4c2590c2a1e8a08bc2e707e1035e19980d68147045c051417d868a05f20bbc1810921057644e85590a71052615e8420822307d4313410d857e113a063c617003a031c195834b046a09741fa80db075e0362000c0010499031e18e825f046a00042f6404383860bcc03b8043018d041e0098318820306140c1875481ff006426e40ed880211841d688ee818b24140dd81c50905030e149832680cf0c4407f831480c718141a780ff062100161cc8063000a0b2421381fb0c6e09a4359406585f6115446140638592109c00280550bd2041c01a82fb021a151c1ce824b018a05743104005806a0b2408880630bd2016c11482c90bd20014469824d084e16241444063806a0bec08683990592109c0618065080212cc03183bf041604042154063873212cc164842702d2234c125806301da0e4403340c3859205241d580c304960bbc157413d88aa04b606587da818705a401a82c9029204b4213818d075600941df813d050e0bec1cc80c301ad052608880350592109c146805b0451023e06587a680c70b2421388d3011e0014031828d018a0a84033c2c9084e0194031810101b6092c1a48066827b09a42ad80db040a0bc43c3411182220b2402d85e9006a0bec1cc80c30a1904de06587b28223043421382c9006a0bec10d808f0a8e0444002824d04a60e640b480cb0cd61cc408d87a3117e14544518283030215943d24111819a00d2047c03505f60434164842711a6092c002828b0bd20a341d582ae806b0b24213808f043600d42f48289000a015412688d305de0d9c08883b106ad044604782c9006a17a402a84270512001412682ef04360e6415783b501b1043e20c82ea81a30a6c16e40ad8eaa03440c280ac806b) (ReplayFast.packedGroup 6 0x1a440c807705461d2a03bc429030215cc0c44069803a017403a8059011a085c0348169104607540634069842e0164214818102d2208c034807b0e0d01d603b810b003a017403a403580ba00d203ac1e7030601d203bc1e7003a017408d874b030201d62cf878280bb079c0cd860b00ba10a4036405d80ea066c0fb8077011e023402a805d042e032c0ea81fa80ef01d40fb80eb033610a406580770f5107de0e1866a8377001440a407583ce01d40cd860a80eb06ec03a81bb0a1e06ec02c819b042e07dc3a281690e8e01ec0ea86e083ef06ec0cd81f70302016410b807b04060e9446d881a8407075412441f78376066c0be818100b2085c03d81f70406021c0b482930d922052101c169104907de0b487028377079c0dd80cb03361cc20ddc1e70302167c335419b85f604320c5c0250f7104c612b81f8821b0074022c0cd0a6d007600e805502e2007402280cd0262032408682a30fa9043610b85e1019201540ea86f881d7015421480eb051a0a441c7815e81d70154167810d02be062a022c0cd003a03240858183033500760dd804501d600740f2808700c20a741c785f704120362022c1bb008a033409884050eb6101402c821703aa01ec372406984ae173c0fc84e6808b06ec02c8131042e1014066804500f601a40fac87503df060446d40698852075438f86cb0a82139a022c405008a01a40f0c71902a607760c0868e80d3101c02c808d085207540c0808705a201841498387055e1124034884283ab10a40a9825703f206ba0e1c1830b3d06ee066817d023603243bb87ef020213aa0cdc59f0eed05f610b83a48263033409840778596140c02a802907ae01da0b1c01509b901de460807708d9053e06487de8263085c214807f0a7e04c209bc18109d504c6002888102370cb413b40c78e0e031c3c14103881e235c29c40f991f200ca063c5e10e95019e20083370c8612d412987088033065c282866e80170064063800a803315b400540178ba60c8c07c400b80ce005c00c808f00160044081817c8233009c0ce81628207114c1f985210aba035c0658103076e1eba081c0cb0cd61dcc3774019802e040c0b580170032023a087c02b06da1a1408784ca8033005c005802b0022006422984668207182c00bc01700cf073c00540178016004400b80671032200c4188833017a208c12a82950262144c28e86150f59019e0088067100e056c40e40678232019c11887fc80cf046400b80670022082c18b8103023611441234067802e0464008800b017a202414a880508a20fcc28b84470e02114440283f30a2e1484033821f0ffd019e228806706960d140dd861b06ee235208dc7b3104e0d0c47d410384321ebc412883906862474228807d07aa0784290874d099e040a08cc00b0a4a019c1a2861d093e0aac27640a7865a077200bc017014e0464419821d106904660538017046a066c00b40e184ae0c6a05ec02b113d029e0708017001600440b3881910460a5405382b1056e1e0c26581a3084a053421f8183088a0a92053c2950cd21c1c216819705810066015889f1039005e3fe880302ce0044404880700fa145c46381f48017002c26c800b10220064053801700161364005811b1021029e053800b09b1029e00580191022046c4088353101a004419588ef039a07941888377071a0e1404b8339068e0ef408c80db0efe02f40d082c5014d046e00587fb0336202a005c00b01fb15b4063c401066e23dc230409984c6190a00bc01d065623bc18880d9069a005a005c00b011e002c04c8011026e11540fb400b8016006404c80fd0235002e00881d50016200c4188295018e050c41140c7852a031c38380250a8614f42968554818f14f4223400b83aa026400c819b0022201406387ff031a1df410c814f00161c042f081c30e85075604c80fd0031066e0ad8010829f1ffc2c1840f0a8a0adc45a88a303aa15a43a141038bc21e1207ec8f70a95031e1a78315062208ec31e8271098a18dc1ec802504f1026604c80c7011d03b61ff839681cb0c1411240c7813200643058011086e0a540c184870c1a121204dc1830135026600c80110132031c40c880301ca208c4188155052a095409883bb0a260ac4263852f0b75039641881550022060c099849101f9031e29280190c4a0d3c188845707b5018e0c1819b00c6227204cc0190022059c04c881881370b1c18b84f3090e152a04cc0e110460fec23b82c7062e0f6c45483390136144a031c5590b9d00660318099003215b4063409989b22042031c23f00c60064063814e80c7006404c80628187098c012822680c7100400e833700c623fc24980e508f1026604c845301da08fc00c80110496080c09b837b03de14c40618703003a0962061c0c302050966229833d097a1694186424b8116080c124c0cb0ddd080e229801e813303b400c823f04960264063c0c70656080c47740c7818e0cac477824906220d2c1cf424b843a0ff414f883481db182c11f801910060ca430b88ef01da0fba120c1830d1d08fe2b68018829f05f44194019829e00643fe8235903a08c640f821d85f2027a108c33d00fa14cc176830d043a0c9a0a7c019029e0bec108801103ee04da113c227049908be14b8844844f0ac4147414f8022053c419815b100d082e189820388120c4204cc831106a055404c809e8403))) (q (q (ReplayFast.packedGroup 6 0x32c3e981110fb104b608884fb03f61cfc46384db0259071601584a6837700142b681e7038a06ea0fbc5db10e1071606688708347079c114416b819a05aa0cec7bb01d61f020a0c2170281061e15b822682cb060420a415d856e095c27a403782b214e40ae803709c50586392825710f5053e19b81de825f134c261843c8233056412d83f3035a103c28b84e9096e10ba00cc01902f1043e1d882a880bf0a5c2264043821e017c02184cb029a10940d1812f004e0584429887f029e0464438416180be010c265814d0346009c2128161029e059402f804300b905963f381190fa905860e7885510ba1ef41a1856d093e21240b0829507a1053e2b6805e8297079c0a78822825f017c02180c6825b0a0400541198306042414a849d0549042613e88c709f503a6229887c80bf017c07480430016046401381a3099605340e5810902e6153208cc05f01d2010c0ab410980a20054254812f0212025a074c05f0086042a070c0cb0fd5017e08780ab039e017c0b2818701c22214441812d0ebd03860e780ab01d2052c0ce80e1041211443908237023205cc0ac889081c31b940708764833b073c39d81210411052e3f987230ece225412b81810686090c28d88d70295061e0b2805f039e214c42f87bd10ba11441a1858504a2216a0b2c05f0156009c02b8047039e212443c875b10ee04b6228820880bf073c05580e900be04b40b2823f0196082439b4165815603a40e781650996053412880cb0576235c099818704150596265814d02ca1b9c0ba876a825b017c0138057008e04b422a825101961bcc08187d682eb095c17641658baa138c28e80cb0dfe035c3fc405f8156017c074c165099502ae0138015020a078c0e58097033a07dc1d9405f804e073c0988057008e068c26580ab079e16c41288175038a110415885df00be03a43df425183960464094414b8d7a04ca055c057004e02ac05082db0295092e06587e48493223438e887301c2222a123c0cb0fd9012605a800d00910916361883084830564218423f88a61154443423b8e46114439042078686114443c8767040e224a11cc4e10ec5024e1a1845110f2224c0498722846f072c09442358686119430a40878eca11443b340438d6e016416881a3010e009c0528043029508b60118368838f095c11a41b981921ff20dbc37b036d050602d80ce826311542298862824f1d54246803081f3033430540ad819a1e8a03ac0cb0f8501b6036885100ea02562ef885280eb109c07c822c80db01b403b885501961eea036c06d0aea01d2036c07501a601b4213821707e602b404a878d1096016403d81310e25025603683f3084e049c21382170f120164168807b0129049e12a81f900b6016434f411381961f02056c2e300db0074213821708aa2184036884f00e21e3c02c8087052601ec093871480eb02b442d842701f201d2056c0ad1082109c07c81b8815b044c05685c6812b02543864113814e071a069c42700d9034646c8897028102b621380f9046e212412a842701f2016c10b80d302261e2c2f082d10eaa02b427f80d0822707e408940d384aa109c38881f909e2154408980d305a21e2a11bc42701f2086c37581c6846b07e41f9407580ea2012119c0790eb9089e11384fa84630a5c2b5421f852e087a025c0cb0f91004e0098263004a01dc2f5824d078e0f4c1f3804a84570a5c1f9889b0a2e0ac4304848e842306b421884b1029a0842025c36b07be012a113c8c709a5087e22e8845029a13f4108c2390905082e39e86df0a721cca0fdc45f09a5049e093836283731ed406487fa81f30e5402d81b880ef01dc07c4115856204520fbc1bd0295067e04b819f0a3106de229821081f3029c07c412f836e1072090c065115500ce0538032802f04bc00b409d824202720f7c0790e7d077627081ac82b7005c00e805d0f79055e29b800a824b1bac2834017802e007402ec1e7006b0324005401780ee005c0fb803500ba00743f387ef02aa077439d805102ae1f54092810d0df1005e10f8227006a01740f3820b005208ac0f7815b03f60db423d82d7055a0d2c00b873505ee014423641fb860207ec39a422b80520db423d82ad002e056c3eb420b80ba086401a87e102aa05cc086820a844f01741138029006a0b5c1288396844f07dc3ef421f8a7e087a072c51301ca06aa10fc035003a1fa2105c7370bc21bd2104c5450407228c23541fb84c60db20fbc01d018f033406341d581961bca0cdc00f00ae041441e41898356233428e8309048905f6182830b117100d60f3803482e3032c3e940358aee00d20b3c4fd08d500d60b38034811f05c42908517011e1aa20b8c153035d04360a98240806b0074005810d046e0074005810d006a04fc1fd84370136121c45681d082d3113427b41258426237208dc4b108d5043600e810b819a002a075c55d08a617d202ec01d00ba031e0f3800a811f0ce4315869c80bb017403bc0e3067e029c142406987fa08ca02ec0cd00e2196a01ac0c90fcd0076034805d003a05c402d803507961ff201ac05d02e2016c00e80350ffe0e4c1898317062a0ce447d801d00ba05c402d817d100901a602e83cb00d200740be812500ba0e4c00e831506260ce418b88fb00eb03243df4069806a0074115405d803a017408681e71005007603a850f00ea101403a801d00ba) (ReplayFast.packedGroup 6 0xde0e780cb00261dbc009811305f600dc009804101960672020c2fb006e004c020804f01961edc03287b90de21eec3e1821500560dec03c8733052e0ee446f406588a6062c3dc87bb042a0e9c1158732809f0bec0274041806e004c22980cb00821eea027c10b006f00d400980370196013c0a08064809f109c229804f00b61edc0e386f0809f181c06681750e0100de00980050bbd00d600980370026013c01a885d01a61ef4009885310aa019c42f8451023d019e10d8124806b004c089804f002600d406981e701961ee43e184730f75019600980ac809f00ac0278171002600140ab404f805605c4002810a806f1e2c00985e2806b004c07c402388a20d82009c077009e008c3bb804f0046004c01a879d00ca019c1a1831b08a2027c2c2825709621e64376842d032e2272011c1cf006e013c03e801300ca01a415b815d0212008c390407d80ca013c01b801300fa024c3f382b708c604842c1409380fa0194027803700261f9c24f81ff040a067c0ae86f880fb0194009834300fa133c28f8529040101f601a806508c6013c01b8013043622cc1248545035a008c45184e909bd0196027806500fa013c0328037002602f4034c1cf11150196027806500d20874442406580ca01a4231804f006e21fc45982a680d3013c01b8013006a1f7c05e87e6806b079c01b803480cb02f4009404f839e019404980690196004c0278779036e1dea049c037018d01a60e78065009e004c06580b3012604840344093839607940cf815d0df901960e780b301961f8c00980370166013c06582150056087c06681ef0015013e05980370196073c3f54037802600dc027806500cf073c3cd4065800a1e54079879904aa1ddc064878303ce0c6c3ce404f806e013c03281cf0fe1019601b804f00ca073c0648141106501962138217006e019c027807f039e030a027c067006e004c23180650126013c011822d0242077439d404f884e085c03f8093006e013c0334093802600dc0338427042e024c03f8065004608b41a1821b040e06b42c282388127004c01b806700ca109c10b807f0686086c04983f30b0a1484354871e80cb085c24d80c5019e019402740cf880e1b72062c34303ce085c064806509361c1c354851b11ae091420386d880cf001401b806700fb073c4414067800a00dc3ef8005006e019c06481411045019e01b8013000a109c10b8067110a114403e807f110101f608c871a80cf00140a540378026019c0628037019601f40e7877880fb114c19e877b00fa148435486e9045a08243944037818a019c00980df0196033401b8455019e016c0e787b0819f109c10b8139019e071c07040df88a60cf40658427042e0334176858504ae037c02d8217019e038603f86fa81bf01fc3d74037884e085c3d9807f02821fdc01b86fe818b019c00980cb000a1f9422a8427000a085c062807f02321f82062c0050dea08b4197853480cf004c03382170936073c0f380cb019a1ec419e84530b0a1b8a033c1e7000a05aa009c01300ce073c43b80c5043a21e2062c1e7041d019e0e780130346134400cc45501d1004e00981cf01a6019406280c90016072c0f1819e8027073c00980190ada019c376879d0f36114424483f3035605340ac85210ac61e641fe82350eed031609084d080cf004c00c856d01a6019c45984d080cf0adc03340c38e4200dc448404f8df200dc3f740198026030c0e7802301a6037c2b680c5035a13a425880cd0016136c027801881bf034c0328023019a002c26d80df08aa114c44781870ed5037e066800b0046136c06580df047a1fac219818881bf03ac0d684e90962059400c40c588aa114c3d040c3839e030c05983e88187004c06980b301c2033400582b701961bf4097814f0e7d02ce22984d080d30adc0c4406583ca072c0cf401380261774009805d039e01a43cd856d0f3a1144108877700560192034c0b3039e01a40658005039e1dec3bc80c30ee902ce01585d3039e01a400280c5081a071415880cb025a1dd2032c72d0192136c3c1405d8f26032c3b840138026017443887df0192208c0a780f080bb073c009805d0bb601942bc810b01961f740a7824b0e6e0dec0b7406580ca008c11f80cb0fc2040c37a4065847e019408584db0196077439b4065842608fc07f816b00b6041c06587e10e6e090437a4013839e01940098069000a00ac2ec87d5019202ca009c00500ca01740158215002621e443b845104221d6c3ea80c903f5004e0098111000a00ac268812108a20324005840109f6136c06f84c10eca10f4390417189b603c2009c00511661f9c444802b0192002c26d80130ec2090438e41118fe60014446802b0802037c27d87230982032421e81110ecd019603280050056176406680b3846e002a034c02b04c20f4c05982610c4600141ef8523032a01a2032c06502e2032c0dd800508aa00ac10a8211019a1cd40fdc079001506ee00281bb0196115401587f5019a002c26d873f0026090437e41bb8196030e22a80050056033404f8211001613a426d80c3041505c6032800502e2032c002802b019a002c26d80050576235c3f487390026060428486f680cb0014015821500ba019443e845304220334119800a80cb0014065802b00ca0334108800b09b61d02088c4db001501760dd856d022201743ea4111839e)) (q (ReplayFast.packedGroup 6 0x93412988be803301dc372871d052e21140b34011801e000c10a80110032007401283a702c60334110800a803b019c060806e8033003c008806701710046001800f00320044002801700ee0854110813f004a0e9c0058301003a019c43c887310ea186408a8192803b0044180807702aa019c0688792803301dc00c80670e32018c3c94019815e0046008801d002e01dc011802f0302026443a879304da05dc2b8814d01520062017c0770eb6022c3b1402380ee008c09b80990f25008e033875a80431b9409b86ec803b01dc1b680111162098c0fa875a802301dc03380bc801f000c002800f044200ac0018011015e0074110802b06da094c01087530536243a010c01d044200ac0a3836c803b088422a8453003a00ac10a885910ae0e94076401d84420a54015836d04a6088c28a8529061609fa008c00f0442019c2d8400f80060884015836d04a601dc42a8067109202bc1108755091e01f428a4003801e13440018221012a000c110802b0f7203243ff8057014d003e001802f00ee003c00b801108aa092a008c011042e1f7c03880c90f2a208c02b807b021a1c6a008c0170022092c442401180e2114422a88830f2a21fc36387df039a0324411805703c6025c0d380110ebe00540ef8105016e0c5c040818308fe13ca008c18102ce0a5c04888cf02e60ba4260806b06f205440cc807e801f088404a400380421344010822100220074017813f006600dc0f481ff03fa07cc0f8803d07d6000c02a8163002a0cec1d08088800700f4110801d042e04fc0078427006a000c06c8331066a05240e88023087e036c178842a807b085c02c807b008a005432740378066088400e813f00b601c4027800f02c60054082830703be076c01f833103a2193c01e803901520a4c0a1879f08aa1e62007c0710442007410b8045001e00d402884f102ce11d401b4051842e109c01a81f904aa01e4397404f80b6085c03d8045002a04140278306808b088400e821700a213c40b3847500890146110801d00be109c2a0805080bf145c290822102a61aa434e868f05fa0402019c221003a06cc47b803280bb021c06a833f001e1aaa028c2170436109c01a81f90e3e11540b04045806a00de3b184550ed10086110801104f6085c09f8427006d004601780450042004201cc105002a00c404180bf01850046268801700221154123401180be005400b821b00e201dc45987970072073402887e7016a032400881e308de025c0da805c80bf017c028800f00f201b2043c033065a038c0ec80d880db01dc3b0405f82a6023c0b9876080a301dc38e4021805e0114268807700e2005c0108183052a14fc091830b00d9008606e8197002e088402f845508a601d40438093002a014401c809b004202d446886350142124c1e680cd0016066c08b81de81371154059809b0e49024e3b4809b0ed5021e12a809308e9017e03b80dd032e005c10d805f002a14fc01c805d00d100e60a98257007206ba034c23b01361c7a02fc017044204040bd88db0d1e13f427b81530a2e14ac043800f00be01a2043c23b04de1c7a03fc1eb013901d614b817c80db1e74228879b01361e62034c08701361d8a022c221005600bc10d813f008a01dc034885500da0fec0d683f3096214840eb8569029a1d4c00a80a509261c3c13a80d710ad01a6110802b035a197c28884b10e2202942b48754808b00bc03b822100d202ec0f38045001501a611081cd01ba065c03a81e700d101d6110807f08aa01d203fc2210056086c3de80c9001601fc3aa801500ba0f0203fc07f00f2003c38840bb8262229202ec4a911a2066c0ef82c5021d006600c887708a221e2017c02f00ce088401581c300ee0172017c07700ce02ec01781f6818707c40c7402f805e1344060c017027902e600b813d0196082439a406f803e0752017c06f005e02e400b887910ee114405240b9802e21e443b8451003e1c62052c1ab03ae1474170814d028a0e240cb82530ead00be00b818302f613e41708475005e21d2037c0a50eb621dc0c0822106b21f5406483431032015c037871900f606442be406f802e21e4228806e814b1f543ad80c9103202f4010805703c611ac27c84f70a3a235c0e683250d96025c43a80b90342112c0b680a50352107a05ec1e10eb502ee110806700ee212411085b08167114c22a8726815b008406d80bb0181029e10c832d014e035403d824e8147014c05a802105b2028a04fc0510da1024e17080e480ff061425683e28037006c08281e3060e076c095864e80fb228c2b44079853606140b4856880d3002c066815a80cf0cdc07881df01f90196028883c8093008402440439082010602180128057010401585e30083010403b801300e22102027c1db0c9d010600980710ae900de03f806c806b109c03f4023892a0e8a009c01300ee073c01a40138026008c01b802b80ee1e2a011c03700260104009803700ee12ac03b80370026008c429802b0396001442a821503c601e40cf80970eaa1c4427682b10531008e0e780370026013c42487b7109a06e40f381b3109e008c423404f802600dc0208077002600dc2558013039e00dc42e8343009e215426785490a3e0a4c14b88a3024d013e00981cf006e21741a181e710be11442c2885b063606b412b84b10e2210b41168197020205e2020c0770f79) (ReplayFast.packedGroup 5 0x2001c0018221000201dc02180cb0011000e03b80670006184c00588648007000c26884550009002e268845503ce002a001c0770f9601dc00680c9000500361018185001a046c2ab400d89ca04d409981d30536145411183e5086a07b40d88561099a0722001c81100061d62005c0770031001e11080410432001c02e862d0025002602087b4800f009c009400380060034004810500a6001c07d839102c60414029801503be002c198815f0105001e07b80068017077c1838371007500260008008800f0184029810501f6003c08e400380060c1c0f181db012d000e0ef830706e209ec0828053002a001c2eb832b000600ec07d83770101001e13d81df002e0ec40f38053000e011c48f80030022002a003c017052608140ef830706e204140298015007623f4327817f036a070404088c906ee0ac407d80070a76110200bc10500a6005404181bf00610046450839a80070c1c0ed81df06e2006c029855b0006001c07a803911420472006c01b0156004a004c04b00ee21a2003c5e10007002400180070161002e00486ac8007000410b80030016086400f80168007003410c801f000200ac0f380110042007410b8219003e084c10a8002804321bc10e886c8023086400f8024801b008410c801f000e084c10a8009042e0034016808d016a234405082b1079a008c07783c500ca0ecc14982e702fe06f40e0804d05520d541358273080e0044014830305fe1602014c001119221a2012c0cb0569008e0038021001202d4050800d03c603bc0c7809e8043008410281fd031e086400f8205034a028c05a8009001a021447e83b501de02b4073820d0091008609480bf036a11ba00fc3f70d7e010200ec54b0276078c0f3848a80330014437401781920ad2008c57f00e615ea002c0cb0009003e166805b072217a2002c7cf019a079c3d2400390d2219c432886b031a1e42000c00f0002000c26881c308aa005c32540038006134400740038006001400c8001001e00440018215003a00941d38077002e070c3cb837f08b1007603b81c3021a1bb200cc003000a0004008800f000601dc00c8025003a01c4396401d80ee06040b3822f0b3e1e5a00cc077021a005c01080690e39000600180af0006003c008801909a2005c00040198006003c0088019000600140018029001e01dc10a8221003a059c11787e701920b4c005401d8e760324169874a8033001400b80190002032c00f86df04621bda000c0cb060a11543a0816700ea145c3f6822505960dcc1298000803300a403b810d0dca00640b382cb0a2e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16374 : (runProg 6 (evenMask 217) (s16374,get4 s16374 0) p16374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h74 h75 h85 h89 h115 h118 h119 h121 h122
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u90 := (R u122 (R u89 (R u74 Z1343 74) 89) 122)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u91 := (R (R (R u89 (R (R Z1304 u73 73) u81 81) 89) u90 90) u121 121)
  have u93 := (R (R (R u89 (R (R Z1305 u73 73) u81 81) 89) u90 90) u121 121)
  have u27 := (R u91 Z1360 91)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u96 (R u93 (R u91 Z1599 91) 93) 96)
  have good : Claims4 f s16374 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7403,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1650 96),(R u122 (R u113 Z2556 113) 122),Z5504⟩,⟨⟨Z294,Z7776,Z294,Z294⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3139,(R Z6266 u75 75)⟩,⟨(R Z694 u10 10),Z2089,Z3564,Z6779⟩,⟨(R u21 Z1101 21),Z2317,Z4676,Z7074⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7453,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1734 u2 2) u33 33),(R Z2678 u115 115),Z5849⟩,⟨Z347,Z1955,(R u48 (R u32 Z3284 32) 48),Z6370⟩,⟨(R u48 (R u32 Z793 32) 48),(R u74 Z2166 74),Z3649,Z6867⟩,⟨(R u119 Z1184 119),(R u48 Z2352 48),Z4859,Z7172⟩⟩,⟨⟨⟨Z177,Z7494,Z177,Z177⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u119 (R Z2838 u115 115) 119),Z6002⟩,⟨Z401,(R u119 Z2009 119),Z3378,Z6570⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2205,Z3765,(R Z6931 u75 75)⟩,⟨(R u96 Z1242 96),(R u112 Z2429 112),Z5107,(R Z7318 u75 75)⟩⟩,⟨⟨⟨Z262,Z7556,Z262,Z262⟩,Z1847,(R u122 (R (R Z2997 u90 90) u121 121) 122),Z6114⟩,⟨(R Z588 u10 10),(R u48 Z2047 48),Z3488,Z6716⟩,⟨Z1021,(R u48 Z2253 48),Z3832,Z7009⟩,⟨(R u96 Z1458 96),(R u112 Z2478 112),Z5415,(R Z7364 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7410,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1654 96),Z2645,Z5583⟩,⟨⟨Z298,Z7797,Z298,Z298⟩,Z1918,(R Z3181 u58 58),(R Z6290 u75 75)⟩,⟨(R u74 Z714 74),(R u9 Z2096 9),Z3616,Z6787⟩,⟨Z1133,Z2330,Z4742,Z7085⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7461,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1749,(R u113 Z2724 113),Z5865⟩,⟨Z351,(R Z1971 u118 118),(R u112 (R u96 Z3310 96) 112),Z6380⟩,⟨(R u112 (R u96 Z819 96) 112),(R u122 Z2170 122),Z3665,(R Z6885 u75 75)⟩,⟨(R u32 Z1209 32),(R u112 Z2375 112),Z4906,(R Z7298 u75 75)⟩⟩,⟨⟨⟨Z188,Z7524,Z188,Z188⟩,Z1809,(R u119 Z2872 119),Z6046⟩,⟨(R u9 (R u1 Z417 1) 9),(R u119 Z2015 119),Z3392,Z6576⟩,⟨(R u91 Z979 91),Z2223,Z3773,Z6938⟩,⟨(R (R (R Z1330 u10 10) u25 25) u58 58),(R u112 Z2433 112),Z5192,(R Z7324 u75 75)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z7605,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1852,Z3031,Z6148⟩,⟨(R Z616 u75 75),(R u112 Z2061 112),Z3496,(R Z6732 u75 75)⟩,⟨Z1027,(R u112 Z2274 112),Z3860,Z7026⟩,⟨(R (R u93 (R Z1516 u85 85) 93) u95 95),(R u112 Z2482 112),Z5469,(R Z7371 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7416,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 (R Z1658 u95 95) 96),(R (R Z2651 u50 50) u51 51),Z5784⟩,⟨⟨Z309,Z7821,Z309,Z309⟩,Z1923,(R u119 Z3248 119),Z6314⟩,⟨Z738,(R (R Z2133 u73 73) u121 121),Z3632,Z6799⟩,⟨(R (R Z1144 u85 85) u118 118),Z2336,Z4760,Z7100⟩⟩,⟨⟨⟨Z159,Z7468,Z159,Z159⟩,Z1758,(R u54 Z2754 54),Z5871⟩,⟨Z378,Z1977,Z3328,Z6418⟩,⟨Z894,(R u122 (R u74 Z2178 74) 122),Z3703,(R Z6917 u75 75)⟩,⟨(R u32 Z1219 32),(R u112 Z2385 112),Z5053,(R Z7305 u75 75)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7531,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1817 u115 115),(R u49 Z2904 49),Z6070⟩,⟨(R (R u74 (R Z506 u73 73) 74) u90 90),(R u119 Z2019 119),Z3433,Z6608⟩,⟨Z991,Z2232,Z3799,Z6950⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u95 95),(R u48 Z2462 48),Z5312,(R Z7353 u75 75)⟩⟩,⟨⟨⟨Z281,Z7734,Z281,Z281⟩,Z1860,Z3052,(R Z6238 u75 75)⟩,⟨(R u93 Z652 93),(R u112 Z2070 112),Z3505,(R Z6765 u75 75)⟩,⟨Z1037,(R u112 Z2281 112),Z3868,(R Z7058 u75 75)⟩,⟨(R u96 (R u93 Z1547 93) 96),(R u112 Z2487 112),Z5475,(R Z7381 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7446,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u113 (R u65 Z1705 65) 113),Z2673,Z5813⟩,⟨(R (R Z326 u3 3) u5 5),(R u54 Z1934 54),Z3264,Z6348⟩,⟨(R (R Z773 u75 75) u95 95),(R (R Z2159 u10 10) u58 58),Z3641,Z6841⟩,⟨(R u21 Z1159 21),Z2341,Z4803,Z7152⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z7478,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1762,(R u119 Z2817 119),(R Z5966 u75 75)⟩,⟨Z385,(R Z2001 u55 55),Z3352,Z6540⟩,⟨(R (R Z930 u81 81) u90 90),Z2189,Z3756,(R Z6924 u75 75)⟩,⟨(R u96 Z1235 96),(R u48 Z2402 48),Z5065,(R Z7311 u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7545,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1828,(R u122 (R Z2993 u121 121) 122),(R Z6106 u75 75)⟩,⟨(R (R u74 (R Z510 u73 73) 74) u90 90),(R u119 Z2023 119),Z3452,Z6648⟩,⟨Z1005,(R Z2239 u75 75),Z3823,Z6964⟩,⟨(R u96 (R u91 Z1444 91) 96),(R u112 Z2474 112),Z5404,(R Z7360 u75 75)⟩⟩,⟨⟨⟨Z288,Z7753,Z288,Z288⟩,Z1870,Z3103,(R Z6258 u75 75)⟩,⟨(R u93 Z664 93),(R u112 Z2076 112),Z3519,(R Z6772 u75 75)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z2303,Z3885,(R Z7066 u75 75)⟩,⟨(R u32 Z1582 32),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z5495,(R Z7397 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7404,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 Z1651 96),(R u122 (R u113 Z2557 113) 122),Z5505⟩,⟨⟨Z295,Z7780,Z295,Z295⟩,Z1899,(R u93 Z3141 93),(R Z6268 u75 75)⟩,⟨(R Z697 u10 10),(R u9 Z2090 9),Z3570,Z6784⟩,⟨(R u54 (R u21 Z1102 21) 54),Z2326,Z4720,Z7075⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7454,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z2679 u115 115),Z5857⟩,⟨Z348,Z1957,(R u112 (R u96 Z3300 96) 112),Z6374⟩,⟨(R u48 (R u32 Z796 32) 48),Z2167,Z3651,Z6868⟩,⟨(R u119 Z1193 119),(R u48 Z2359 48),Z4868,(R Z7293 u75 75)⟩⟩,⟨⟨⟨Z179,Z7495,Z179,Z179⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u119 (R Z2839 u115 115) 119),Z6008⟩,⟨Z403,Z2010,Z3380,Z6572⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51),Z2209,Z3767,Z6932⟩,⟨(R u96 Z1244 96),(R u112 Z2430 112),Z5148,(R Z7319 u75 75)⟩⟩,⟨⟨⟨Z263,Z7566,Z263,Z263⟩,Z1848,Z2999,Z6138⟩,⟨(R Z591 u10 10),(R u48 Z2048 48),Z3489,Z6717⟩,⟨Z1022,(R u48 Z2261 48),Z3852,Z7016⟩,⟨(R u93 (R u89 Z1498 89) 93),(R u112 Z2479 112),Z5417,(R Z7368 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z7413,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R u96 Z1655 96),Z2646,(R Z5649 u90 90)⟩,⟨⟨Z299,Z7801,Z299,Z299⟩,Z1919,(R Z3208 u118 118),Z6298⟩,⟨(R u74 Z715 74),(R u9 Z2102 9),Z3617,Z6793⟩,⟨Z1138,Z2332,Z4751,Z7088⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7462,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1752,(R u54 Z2748 54),Z5868⟩,⟨Z352,Z1972,Z3320,Z6396⟩,⟨(R u112 (R u96 Z822 96) 112),(R u74 Z2171 74),Z3668,Z6887⟩,⟨(R u32 Z1212 32),(R u112 Z2376 112),Z4912,(R Z7299 u75 75)⟩⟩,⟨⟨⟨Z189,Z7525,Z189,Z189⟩,(R Z1812 u115 115),(R u119 Z2873 119),Z6048⟩,⟨(R u9 (R u1 Z421 1) 9),Z2016,Z3393,Z6580⟩,⟨(R (R Z985 u81 81) u115 115),Z2226,Z3774,Z6939⟩,⟨(R u91 (R u89 Z1388 89) 91),(R u112 Z2435 112),Z5213,(R Z7325 u75 75)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7612,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1853,(R u91 Z3035 91),Z6164⟩,⟨Z618,(R u112 Z2064 112),Z3498,Z6734⟩,⟨Z1031,(R u112 Z2275 112),Z3861,Z7036⟩,⟨(R u32 Z1531 32),(R u112 Z2483 112),Z5470,(R Z7375 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7421,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2652 u50 50) u51 51),Z5785⟩,⟨⟨Z310,Z7822,Z310,Z310⟩,Z1924,(R u119 Z3251 119),Z6320⟩,⟨Z741,(R (R Z2134 u73 73) u121 121),Z3633,Z6800⟩,⟨(R (R Z1146 u85 85) u118 118),Z2338,Z4769,Z7130⟩⟩,⟨⟨⟨Z161,Z7472,Z161,Z161⟩,Z1759,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z5872⟩,⟨Z379,Z1978,Z3331,Z6420⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u74 Z2180 74),Z3704,(R Z6918 u75 75)⟩,⟨(R u32 Z1221 32),(R u112 Z2386 112),Z5056,(R Z7306 u75 75)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7532,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1818,(R u49 Z2907 49),Z6074⟩,⟨(R u74 (R Z507 u73 73) 74),(R u119 Z2020 119),Z3434,Z6624⟩,⟨Z992,Z2236,Z3810,Z6951⟩,⟨(R u32 Z1424 32),(R u48 Z2471 48),Z5376,(R Z7354 u75 75)⟩⟩,⟨⟨⟨Z282,Z7741,Z282,Z282⟩,Z1865,(R Z3075 u58 58),(R Z6241 u75 75)⟩,⟨(R u93 Z654 93),(R u112 Z2071 112),Z3506,(R Z6769 u75 75)⟩,⟨Z1040,(R u112 Z2286 112),Z3874,(R Z7059 u75 75)⟩,⟨(R u96 (R u93 Z1548 93) 96),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z5479,(R Z7382 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z7447,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1712,(R Z2675 u115 115),Z5816⟩,⟨Z329,(R u54 Z1943 54),(R u48 (R u32 Z3274 32) 48),Z6362⟩,⟨(R Z774 u95 95),(R (R Z2162 u10 10) u58 58),Z3642,Z6849⟩,⟨(R u21 Z1160 21),Z2342,Z4804,Z7156⟩⟩,⟨⟨⟨Z172,Z7488,Z172,Z172⟩,Z1763,(R u119 (R Z2834 u115 115) 119),Z5992⟩,⟨Z386,Z2004,Z3357,Z6544⟩,⟨(R (R Z933 u81 81) u90 90),Z2200,Z3759,(R Z6925 u75 75)⟩,⟨(R u96 Z1236 96),(R u48 Z2405 48),Z5092,(R Z7312 u75 75)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7546,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1834,(R u122 (R (R Z2994 u90 90) u121 121) 122),(R Z6108 u75 75)⟩,⟨(R u9 Z513 9),Z2025,Z3456,Z6652⟩,⟨Z1010,(R Z2240 u75 75),Z3829,Z6994⟩,⟨(R u96 (R u91 Z1445 91) 96),(R u112 Z2475 112),Z5405,(R Z7361 u75 75)⟩⟩,⟨⟨⟨Z289,Z7758,Z289,Z289⟩,Z1871,Z3105,(R Z6260 u75 75)⟩,⟨(R Z666 u73 73),Z2083,Z3521,(R Z6773 u75 75)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z2312,Z4024,(R Z7067 u75 75)⟩,⟨(R u32 Z1642 32),(R u122 (R u113 Z2550 113) 122),Z5497,Z7398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z7405,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1652 96),(R u113 Z2558 113),Z5506⟩,⟨⟨Z296,Z7781,Z296,Z296⟩,Z1901,(R Z3152 u121 121),(R Z6272 u75 75)⟩,⟨(R u74 Z702 74),(R u9 Z2093 9),Z3613,Z6785⟩,⟨(R u54 (R u21 Z1105 21) 54),Z2327,Z4732,Z7076⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7455,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u119 (R u113 Z2718 113) 119),Z5859⟩,⟨Z349,Z1959,(R u112 (R u96 Z3306 96) 112),Z6376⟩,⟨(R u48 (R u32 Z797 32) 48),(R u122 Z2168 122),Z3661,Z6873⟩,⟨(R (R Z1195 u85 85) u95 95),(R u48 Z2362 48),Z4900,(R Z7294 u75 75)⟩⟩,⟨⟨⟨Z184,Z7522,Z184,Z184⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2840,(R Z6038 u75 75)⟩,⟨Z404,(R u119 Z2013 119),Z3384,Z6574⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51),Z2217,Z3769,Z6936⟩,⟨(R u96 Z1245 96),(R u112 Z2431 112),Z5157,(R Z7322 u75 75)⟩⟩,⟨⟨⟨Z267,Z7590,Z267,Z267⟩,Z1850,(R (R Z3023 u27 27) u51 51),Z6140⟩,⟨(R u74 Z605 74),(R u48 Z2050 48),Z3491,Z6724⟩,⟨Z1023,(R u112 Z2269 112),Z3854,Z7020⟩,⟨(R u93 (R u89 Z1499 89) 93),(R u112 Z2480 112),Z5422,(R Z7369 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7414,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1656 96),Z2647,Z5775⟩,⟨⟨Z300,Z7802,Z300,Z300⟩,Z1920,Z3211,Z6310⟩,⟨Z721,(R Z2104 u33 33),Z3618,Z6796⟩,⟨(R Z1142 u85 85),Z2333,Z4754,Z7089⟩⟩,⟨⟨⟨Z141,Z7466,Z141,Z141⟩,Z1754,(R u54 Z2749 54),Z5869⟩,⟨Z354,(R Z1974 u118 118),Z3322,Z6398⟩,⟨(R u112 (R u96 Z823 96) 112),(R u122 (R u74 Z2172 74) 122),Z3670,Z6894⟩,⟨(R u32 Z1215 32),(R u112 Z2377 112),Z4952,(R Z7300 u75 75)⟩⟩,⟨⟨⟨Z190,Z7529,Z190,Z190⟩,(R Z1814 u115 115),(R u119 Z2876 119),Z6062⟩,⟨(R u9 (R u1 Z424 1) 9),(R u119 Z2017 119),Z3394,Z6596⟩,⟨Z989,Z2227,Z3793,Z6940⟩,⟨(R u91 (R u89 Z1390 89) 91),(R u112 Z2436 112),Z5277,(R Z7330 u75 75)⟩⟩,⟨⟨⟨Z276,Z7616,Z276,Z276⟩,Z1854,(R u91 Z3044 91),(R Z6234 u75 75)⟩,⟨Z622,(R u112 Z2065 112),Z3500,Z6741⟩,⟨Z1034,(R u112 Z2279 112),Z3863,(R Z7053 u75 75)⟩,⟨(R u32 Z1532 32),(R u112 Z2484 112),Z5471,(R Z7376 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z7444,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u113 (R u65 Z1701 65) 113),Z2666,Z5786⟩,⟨⟨Z320,Z7832,Z320,Z320⟩,(R u54 Z1930 54),(R u119 Z3254 119),Z6321⟩,⟨Z747,(R (R Z2135 u73 73) u121 121),Z3635,Z6805⟩,⟨(R Z1147 u118 118),Z2339,Z4775,Z7138⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z7473,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1760,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z5930⟩,⟨Z380,Z1988,Z3333,Z6422⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u122 (R u74 Z2181 74) 122),Z3708,(R Z6922 u75 75)⟩,⟨(R u96 Z1229 96),(R u112 Z2389 112),Z5058,(R Z7307 u75 75)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7539,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1821,(R u49 Z2910 49),Z6098⟩,⟨(R (R u74 (R Z508 u73 73) 74) u90 90),Z2021,Z3437,Z6628⟩,⟨Z993,(R Z2237 u75 75),Z3813,Z6952⟩,⟨(R u32 Z1431 32),(R u112 Z2472 112),Z5380,(R Z7355 u75 75)⟩⟩,⟨⟨⟨Z283,Z7748,Z283,Z283⟩,Z1866,(R Z3078 u58 58),(R Z6243 u75 75)⟩,⟨(R u93 Z658 93),(R u112 Z2073 112),Z3509,(R Z6770 u75 75)⟩,⟨Z1041,(R u112 Z2287 112),Z3875,(R Z7060 u75 75)⟩,⟨(R u96 (R u93 Z1549 93) 96),(R u113 Z2507 113),Z5480,(R Z7386 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z7451,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1723,(R Z2676 u115 115),Z5834⟩,⟨Z336,Z1951,(R u48 (R u32 Z3280 32) 48),Z6364⟩,⟨(R (R Z775 u75 75) u95 95),Z2164,Z3644,Z6856⟩,⟨Z1180,Z2344,Z4805,Z7157⟩⟩,⟨⟨⟨Z175,Z7491,Z175,Z175⟩,Z1765,(R u119 (R Z2835 u115 115) 119),Z5996⟩,⟨Z389,(R u119 Z2006 119),Z3372,Z6548⟩,⟨(R (R Z934 u81 81) u90 90),Z2203,Z3763,(R Z6926 u75 75)⟩,⟨(R u96 Z1238 96),(R u48 Z2410 48),Z5093,(R Z7313 u75 75)⟩⟩,⟨⟨⟨Z247,Z7550,Z247,Z247⟩,Z1845,(R u122 (R (R Z2995 u90 90) u121 121) 122),Z6110⟩,⟨Z519,(R u48 Z2041 48),Z3458,Z6712⟩,⟨Z1018,(R Z2241 u75 75),Z3830,Z7000⟩,⟨(R u96 (R u91 Z1446 91) 96),(R u112 Z2476 112),Z5413,(R Z7362 u75 75)⟩⟩,⟨⟨⟨Z291,Z7768,Z291,Z291⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3108,(R Z6262 u75 75)⟩,⟨Z671,Z2086,Z3524,(R Z6777 u75 75)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z2313,Z4348,Z7068⟩,⟨(R u96 Z1648 96),(R u113 Z2551 113),Z5498,Z7401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z7409,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1653 96),Z2628,Z5508⟩,⟨⟨Z297,Z7796,Z297,Z297⟩,Z1906,Z3158,(R Z6288 u75 75)⟩,⟨Z706,Z2095,Z3615,Z6786⟩,⟨(R u54 Z1114 54),Z2329,Z4736,Z7082⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7460,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u119 (R u113 Z2719 113) 119),Z5862⟩,⟨Z350,Z1968,(R u112 (R u96 Z3309 96) 112),Z6378⟩,⟨(R u112 (R u96 Z813 96) 112),(R u74 Z2169 74),Z3663,Z6883⟩,⟨Z1201,(R u48 Z2364 48),Z4903,(R Z7297 u75 75)⟩⟩,⟨⟨⟨Z187,Z7523,Z187,Z187⟩,Z1800,(R Z2865 u55 55),Z6042⟩,⟨Z405,Z2014,Z3388,Z6575⟩,⟨(R u91 Z967 91),Z2218,Z3771,Z6937⟩,⟨(R u96 Z1247 96),(R u112 Z2432 112),Z5189,(R Z7323 u75 75)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z7598,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1851,(R (R Z3025 u27 27) u51 51),Z6142⟩,⟨Z611,(R u112 Z2058 112),Z3495,Z6730⟩,⟨Z1025,(R u112 Z2273 112),Z3859,Z7021⟩,⟨(R u93 (R u89 Z1511 89) 93),(R u112 Z2481 112),Z5464,(R Z7370 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z7415,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u96 Z1657 96),Z2648,Z5776⟩,⟨⟨Z308,Z7817,Z308,Z308⟩,Z1922,(R Z3236 u55 55),Z6312⟩,⟨Z735,Z2110,Z3620,Z6798⟩,⟨(R (R Z1143 u85 85) u118 118),Z2335,Z4758,Z7094⟩⟩,⟨⟨⟨Z158,Z7467,Z158,Z158⟩,Z1755,(R u54 Z2750 54),Z5870⟩,⟨Z377,(R Z1976 u118 118),Z3326,Z6400⟩,⟨Z883,(R u74 Z2177 74),Z3680,Z6895⟩,⟨(R u32 Z1218 32),(R u112 Z2378 112),Z4957,(R Z7301 u75 75)⟩⟩,⟨⟨⟨Z191,Z7530,Z191,Z191⟩,(R Z1815 u115 115),(R Z2892 u118 118),Z6064⟩,⟨(R u74 Z498 74),Z2018,Z3397,Z6606⟩,⟨Z990,Z2229,Z3794,Z6946⟩,⟨(R u91 (R u89 Z1401 89) 91),(R u112 Z2437 112),Z5309,(R Z7331 u75 75)⟩⟩,⟨⟨⟨Z277,Z7617,Z277,Z277⟩,Z1856,(R (R Z3046 u115 115) u121 121),(R Z6236 u75 75)⟩,⟨(R u93 Z647 93),(R u112 Z2067 112),Z3501,(R Z6764 u75 75)⟩,⟨Z1036,(R u112 Z2280 112),Z3866,(R Z7054 u75 75)⟩,⟨(R u32 Z1535 32),(R u112 Z2485 112),Z5473,(R Z7377 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7445,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2667,Z5788⟩,⟨(R (R Z323 u3 3) u5 5),Z1931,(R Z3260 u95 95),Z6328⟩,⟨Z765,Z2136,Z3639,Z6811⟩,⟨Z1148,Z2340,Z4799,Z7145⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z7477,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1761,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z5960⟩,⟨Z382,Z1990,Z3337,Z6536⟩,⟨Z922,(R u122 (R u74 Z2182 74) 122),Z3733,(R Z6923 u75 75)⟩,⟨(R u96 Z1232 96),(R u112 Z2390 112),Z5064,(R Z7310 u75 75)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7544,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1822,(R u122 Z2986 122),Z6100⟩,⟨(R (R u74 (R Z509 u73 73) 74) u90 90),(R u119 Z2022 119),Z3451,Z6632⟩,⟨Z999,(R Z2238 u75 75),Z3817,Z6953⟩,⟨(R u32 Z1432 32),(R u112 Z2473 112),Z5381,(R Z7356 u75 75)⟩⟩,⟨⟨⟨Z286,Z7752,Z286,Z286⟩,Z1869,(R u122 Z3080 122),(R Z6254 u75 75)⟩,⟨(R u93 Z660 93),(R u112 Z2074 112),Z3517,(R Z6771 u75 75)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),Z2295,Z3881,(R Z7061 u75 75)⟩,⟨(R u32 Z1580 32),(R u113 Z2509 113),Z5494,(R Z7387 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z7452,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1733 u33 33) u50 50),(R Z2677 u115 115),Z5837⟩,⟨Z345,Z1954,(R u48 (R u32 Z3283 32) 48),Z6368⟩,⟨(R u48 (R u32 Z787 32) 48),(R u122 Z2165 122),Z3645,Z6863⟩,⟨(R u119 Z1181 119),Z2345,Z4817,Z7162⟩⟩,⟨⟨⟨Z176,Z7492,Z176,Z176⟩,Z1770,(R u119 (R Z2836 u115 115) 119),Z5998⟩,⟨Z391,Z2007,Z3375,Z6568⟩,⟨Z936,Z2204,Z3764,(R Z6930 u75 75)⟩,⟨(R u96 Z1241 96),(R u112 Z2428 112),Z5106,(R Z7314 u75 75)⟩⟩,⟨⟨⟨Z261,Z7551,Z261,Z261⟩,Z1846,(R u122 (R (R Z2996 u90 90) u121 121) 122),Z6112⟩,⟨Z565,(R u48 Z2045 48),Z3465,(R Z6715 u75 75)⟩,⟨Z1019,(R u48 Z2248 48),Z3831,Z7002⟩,⟨(R u96 Z1456 96),(R u112 Z2477 112),Z5414,(R Z7363 u75 75)⟩⟩,⟨⟨⟨Z293,Z7769,Z293,Z293⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3111,(R Z6264 u75 75)⟩,⟨(R Z693 u10 10),(R u9 Z2087 9),Z3525,(R Z6778 u75 75)⟩,⟨Z1095,Z2315,Z4660,Z7069⟩,⟨(R u96 Z1649 96),(R u113 Z2552 113),Z5502,Z7402⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16374 ok16374)
