import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s41841 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3162383) (lf 9076707902657212792870) (lf 286731)) (node (lf 11879702673) (lf 8043483056850111528976) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 9150666044325327929434) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621220008) (lf 9529573388) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 936845490254913678) (lf 3359031) (lf 9002920943954426413126) (lf 936845490254913678)) (node (lf 105015642742935) (lf 6863008536317934354460) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262711230546) (lf 17248141326) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192107217) (lf 1062977062656868364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119859250954395) (lf 3195235) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107373) (lf 7527172394363048755240) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 13288611910) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204310192311) (lf 9076897040647423164430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 22542605918217) (lf 1080943082922598416) (lf 22542605918217) (lf 22542605918217)) (node (lf 179226167279687) (lf 9372080995515052818484) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 1157562559026380908) (lf 14967070927) (lf 14967070927)) (node (lf 139104664527069) (lf 137449289236506) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 5033385995) (lf 3473689) (lf 137450899849266) (lf 5033385995)) (node (lf 133603213615283) (lf 9371783738148436525072) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609439694991) (lf 141297310679048) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057873101) (lf 747682203089190924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447000599) (lf 3195205) (lf 9076897093423981297774) (lf 47832447000599)) (node (lf 3825541145) (lf 8043699236229295472668) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 1044923634303172630) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315731) (lf 8707538820807587446798) (lf 16846315731) (lf 16846315731))) (node (node (lf 34636696870927) (lf 3244399) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 9371765739143089799212) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 17248927854) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238745) (lf 127553416003606) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127555698237606) (lf 1134993975837745182) (lf 127555698237606) (lf 127555698237606)) (node (lf 99135754527527676485877768) (lf 8043699252721969889338) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729121) (lf 675618010907656200) (lf 729121) (lf 729121)) (node (lf 115457138711704186634616894) (lf 1107976775717404708) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 43431850270731) (lf 3178789) (lf 127557442535506) (lf 43431850270731)) (node (lf 134702591025331) (lf 7527172385566955733016) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 134151224066056) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 1107976775717404684) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 3244363) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624059232283) (lf 8043564129339985739806) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164759) (lf 1157559254988521498) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028053) (lf 91268994875406) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1318945) (lf 3211639) (lf 1318945) (lf 1318945)) (node (lf 1056831) (lf 9371864818334892130348) (lf 1056831) (lf 1056831)) (node (lf 9224362949183415074970) (lf 1157540566243360838) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204713140459) (lf 9076843001849941131286) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 61026184060967) (lf 963870381587218467) (lf 61026184060967) (lf 61026184060967)) (node (lf 1486237360156401674) (lf 9150503904843137646664) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9445732885817342951584) (lf 127550328438792) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 2105597) (lf 1071965570347876388) (lf 2105597) (lf 2105597)))) (node (node (node (lf 113261375783055) (lf 3391789) (lf 135255903092846) (lf 113261375783055)) (node (lf 65424633258007) (lf 9150296715071022415900) (lf 65424633258007) (lf 65424633258007)) (node (lf 1522266157846528083) (lf 141300800765964) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773485231) (lf 1098976173398310924) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 32437673615371) (lf 3359063) (lf 32437673615371) (lf 32437673615371)) (node (lf 9224227824150620029082) (lf 8043681222930297585694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901717) (lf 141304022384676) (lf 8120901717) (lf 8120901717)) (node (lf 69827109511255) (lf 135249460641806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1315079681179164706) (lf 3277179) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1515681) (lf 8043708253324154880046) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 1107996567665557578) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 7305658335394219212826) (lf 2072701) (lf 2072701))) (node (node (lf 1071953480082833550) (lf 1135024762163740707) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 59928551710733) (lf 9372026965513663807564) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098088) (lf 16375513096) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3449251) (lf 111061815083046) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926016521) (lf 3440913) (lf 9003083055948826001446) (lf 40134926016521)) (node (lf 16174686381) (lf 7526983229984559317008) (lf 16174686381) (lf 16174686381)) (node (lf 61028197523471) (lf 9298276037806919712880) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 1125977980355592204) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295474329) (lf 3359035) (lf 9003056051943247773766) (lf 14295474329)) (node (lf 9076653869361651925158) (lf 7379535384781250838556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804051) (lf 1062938032275816462) (lf 14832804051) (lf 14832804051)) (node (lf 9445818464107210014928) (lf 1099009158747635724) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129237069837) (lf 3342691) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 9298077839840896450600) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 13557047370) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144050661371592886) (lf 801723200399769622) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 57727112241161) (lf 1080947480969109528) (lf 57727112241161) (lf 57727112241161)) (node (lf 13826064583) (lf 9371846809433940754486) (lf 13826064583) (lf 13826064583)) (node (lf 17114587351) (lf 1157562559563251828) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345000124) (lf 9002812833374113513498) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 42332338626571) (lf 3244315) (lf 129755660517446) (lf 42332338626571)) (node (lf 133053390700723) (lf 9372080975723843518480) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405532684431) (lf 1318920) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 1044919782924828684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1252047979033067543) (lf 3342661) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 8855419025868775440412) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 1098966829831716886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 84671925010446) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 3342703) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 7896044227642150830124) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 16510099574) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854496202495295672) (lf 135249997512726) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 26941055082509) (lf 918828887084204067) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761216090310) (lf 8043735281518988918842) (lf 118761216090310) (lf 118761216090310)) (node (lf 1827025) (lf 909805195020582920) (lf 1827025) (lf 1827025)) (node (lf 140204578824415) (lf 13556596772) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 25840603750411) (lf 3309861) (lf 135254024044626) (lf 25840603750411)) (node (lf 16443187381) (lf 6346391615862070296604) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 137449758998536) (lf 14027448521) (lf 14027448521)) (node (lf 69826438094895) (lf 14093533196) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84628054252200188107210760) (lf 3391821) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 6863008537417445982238) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116066455) (lf 1056804) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641074869) (lf 8781397854696597929998) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270353) (lf 3309943) (lf 270353) (lf 270353)) (node (lf 1056825) (lf 9371927868729675431980) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 1157554859894734918) (lf 8389369947) (lf 8389369947)) (node (lf 139105067163835) (lf 9224443976037650251798) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 61027123585039) (lf 1116994970222805027) (lf 61027123585039) (lf 61027123585039)) (node (lf 129207314784459) (lf 8855419050058031251528) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990891) (lf 801731996492808200) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 1071967769371164708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 44531361898509) (lf 3457327) (lf 137455463252086) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 8043537106642709839900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410953392339) (lf 141302814277644) (lf 120410953392339) (lf 120410953392339)) (node (lf 1080995317913600174) (lf 1044943972181000204) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10404224882845128286218) (lf 3359067) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548349) (lf 8043735266125826129950) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 891803996489564198) (lf 8120901657) (lf 8120901657)) (node (lf 1684415537923154006) (lf 9002812826777043746830) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10846928735012546469922) (lf 3416479) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105505) (lf 9150566940944269787182) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 1157552661676752978) (lf 14832738461) (lf 14832738461)) (node (lf 68727732019261) (lf 8707610884998695272474) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1450033) (lf 1144046255204073507) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 9371927887421373104206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 945853783786012680) (lf 132506789388457) (lf 132506789388457)) (node (lf 3383707) (lf 130853024677926) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1188989886728896521) (lf 3211543) (lf 108863597101106) (lf 1188989886728896521)) (node (lf 1466419) (lf 6420223621556246741008) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 10805583884) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 801723200399654924) (lf 1941613) (lf 1941613))) (node (node (lf 1482909) (lf 3375425) (lf 9076843030437243453514) (lf 1482909)) (node (lf 9076653868811560468630) (lf 7896044218846057807900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854716114) (lf 1157560353694859278) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445818463007429755056) (lf 1126034055449444364) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12684861595) (lf 3309929) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 9372026945722454507560) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 14093918290) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528440393817) (lf 1107967979624366102) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 89462576903014139050622984) (lf 1134992876326117404) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436416071) (lf 9372026953419035902006) (lf 5436416071) (lf 5436416071)) (node (lf 17114587295) (lf 91262015340552) (lf 17114587295) (lf 17114587295)) (node (lf 69827243729007) (lf 9003074042152501477402) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 42333143965709) (lf 3391773) (lf 137452242026566) (lf 42333143965709)) (node (lf 64324987412517) (lf 8043483061248158040088) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297806) (lf 108862456250376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 134148203511820) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782161559) (lf 3260743) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9372026939125384740892) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 10335035418) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 801718802353258510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 122606218076311) (lf 3457393) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819292319) (lf 9297996777246626889772) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 16778272890) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727731871803) (lf 9224173760060007530518) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 59926403915789) (lf 1135001672419213347) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557846040777) (lf 9150566947541339553850) (lf 127557846040777) (lf 127557846040777)) (node (lf 1810641) (lf 909809593067159560) (lf 1810641) (lf 1810641)) (node (lf 9445881521099197104318) (lf 15972810788) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9961593097067841052682) (lf 3227943) (lf 134155988795496) (lf 9961593097067841052682)) (node (lf 31339772796967) (lf 6862900449926877265948) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 91268122460172) (lf 16174948557) (lf 16174948557)) (node (lf 1648386740299874350) (lf 16375513100) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 972878685320454294) (lf 3162451) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001394393267) (lf 7527109338470707314718) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076770979996205891734) (lf 141300800765988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705544077493) (lf 97866064740366) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1319057) (lf 3424633) (lf 1319057) (lf 1319057)) (node (lf 1564849) (lf 8043591159733843034158) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1157562556476244038) (lf 6241820701) (lf 6241820701)) (node (lf 140204578660539) (lf 891797393312612378) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318524477583) (lf 1080976068271767587) (lf 97318524477583) (lf 97318524477583)) (node (lf 128656686547147) (lf 8855365009061525962828) (lf 128656686547147) (lf 128656686547147)) (node (lf 16443613413) (lf 1107976775717404680) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 1108013059601661988) (lf 3252619) (lf 3252619)))) (node (node (node (lf 44533509398537) (lf 3227955) (lf 8781560004074392862770) (lf 44533509398537)) (node (lf 101717107957927) (lf 8043555121041219354652) (lf 101717107957927) (lf 101717107957927)) (node (lf 133055538430163) (lf 141303753916428) (lf 133055538430163) (lf 133055538430163)) (node (lf 62129856946281) (lf 1126008766681628684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10404369013426501148682) (lf 3375457) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107771) (lf 9298140884738121613342) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 1157559255793827878) (lf 14564384921) (lf 14564384921)) (node (lf 140204444672243) (lf 9002920913168100835342) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100617059377319) (lf 3539325) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521466952) (lf 9298276001523035996206) (lf 178126521466952) (lf 178126521466952)) (node (lf 8523604059) (lf 1157554862176436328) (lf 8523604059) (lf 8523604059)) (node (lf 114852675792889672658419772) (lf 108861986488346) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7583703087) (lf 5829855753602429288464) (lf 7583703087) (lf 7583703087)) (node (lf 120960239378634) (lf 9298276019115222040654) (lf 120960239378634) (lf 120960239378634)) (node (lf 136905372803273) (lf 1107983372787269640) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260681) (lf 7305712385186817523750) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1812045835) (lf 3326231) (lf 129754318340146) (lf 1812045835)) (node (lf 1378133375302656034) (lf 7379472327789397770256) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 131405666967695) (lf 137449759055994) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 1071939182068416524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116560313417880) (lf 3506497) (lf 9076897073632771997770) (lf 116560313417880)) (node (lf 8120639543) (lf 9297996768450533867548) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 10066599958) (lf 65427317907539) (lf 65427317907539)) (node (lf 16443662515) (lf 6567716508253387145230) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 3244397) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8855220876281263800364) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 17248878696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445145505848) (lf 97866601611286) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 128105521160359) (lf 819741997224189982) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 7527172404258653405242) (lf 44535120453641) (lf 44535120453641)) (node (lf 761945) (lf 115454223941640) (lf 761945) (lf 761945)) (node (lf 69827243663423) (lf 11140382756) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 9887797121270329483274) (lf 3359007) (lf 130855440597066) (lf 9887797121270329483274)) (node (lf 11363716799950966136882) (lf 7527046284777389129752) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965263) (lf 127554154201096) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 909818389160312844) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117659959230615) (lf 3490121) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622809) (lf 6862963501421172195358) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 801725399423000602) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104933028083) (lf 1062927584633061390) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191075032088930599054) (lf 3178869) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 8043699245025388494892) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 1157552659529269298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13946306041455445753914) (lf 9224281846451064619030) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 129754989985965) (lf 1144009971319816227) (lf 129754989985965) (lf 129754989985965)) (node (lf 50033081278475) (lf 9372026955618059157562) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105561) (lf 1098962979258581000) (lf 2105561) (lf 2105561)) (node (lf 1056893) (lf 1071954575231434788) (lf 1056893) (lf 1056893)))) (node (node (node (lf 113811198713999) (lf 3424553) (lf 134156257230956) (lf 113811198713999)) (node (lf 34638307680295) (lf 7822131141761518780444) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 2105356) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735759) (lf 909824986230177804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50029859676187) (lf 3293523) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 8855274911780210950174) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401673) (lf 134151224066084) (lf 5973401673) (lf 5973401673)) (node (lf 9150688575524852891828) (lf 127552879132686) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 29140078370853) (lf 3539321) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 7600959373956556062766) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 1157552661139882058) (lf 14832853205) (lf 14832853205)) (node (lf 9372081034555501002938) (lf 1062934181702828058) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 131404458746023) (lf 1144027563506122787) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448843) (lf 8855419052257054507084) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642281) (lf 14093533192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 1108019656671526948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 114910844559503) (lf 3375413) (lf 9003083062545895768114) (lf 114910844559503)) (node (lf 105015642841255) (lf 7600842270470639566876) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820755) (lf 1157516373229092878) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279995991998988336) (lf 1044950569250865164) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120409073901723) (lf 3490145) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 9150368779262130241576) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 11946696754) (lf 16711885001) (lf 16711885001)) (node (lf 140204444672183) (lf 9076842997451894620174) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12215238823) (lf 3441023) (lf 12215238823) (lf 12215238823)) (node (lf 1630279) (lf 8043618184630142189620) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 1157562558757945448) (lf 8523604047) (lf 8523604047)) (node (lf 139105067245805) (lf 129752707727386) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3288670225) (lf 6420169578360718196752) (lf 3288670225) (lf 3288670225)) (node (lf 129757137731789) (lf 9372081013107238862932) (lf 129757137731789) (lf 129757137731789)) (node (lf 1117024664621449416) (lf 1107996566926999560) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178765) (lf 9002902911963730853926) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 17314365450) (lf 3211535) (lf 9224281855247157641254) (lf 17314365450)) (node (lf 16174686383) (lf 6198817656675055681552) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534031) (lf 9298239996915272777818) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040960235) (lf 909805195020582924) (lf 16040960235) (lf 16040960235))) (node (node (lf 114361021759633) (lf 3408183) (lf 9224281872839343685702) (lf 114361021759633)) (node (lf 135802505322663) (lf 7896026204447548293148) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 945844441963970574) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107185) (lf 1071984262045827084) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119859250970779) (lf 3228003) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107357) (lf 7600959370658021179432) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 17248600134) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144050661371822294) (lf 84672461881366) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 57727112241189) (lf 1143993478645309456) (lf 57727112241189) (lf 57727112241189)) (node (lf 179226167328839) (lf 8043618185729653817398) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 1157559260625666158) (lf 17114587355) (lf 17114587355)) (node (lf 139104664527037) (lf 7305712378589747757082) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9814001127880497659915) (lf 3490073) (lf 111063962566726) (lf 9814001127880497659915)) (node (lf 102266796671155) (lf 7527172381168909221904) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405532717199) (lf 10804822024) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 10334978060) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 3227973) (lf 9224480053213180903534) (lf 47832447049751)) (node (lf 8120639529) (lf 8043708243428550230044) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 1157552657650221078) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315699) (lf 9002686725987477143566) (lf 16846315699) (lf 16846315699))) (node (node (lf 52231030431771) (lf 3260783) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 7379535393577343860780) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 16375513121) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 129752439291926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1044936280432255142) (lf 1144001175226703902) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035271) (lf 8855355991966666555450) (lf 128107132035271) (lf 128107132035271)) (node (lf 106390194915959185433296928) (lf 78067741605896) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 115457138711704186097745982) (lf 1125991174495322148) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 25840603766799) (lf 3195173) (lf 129756465823826) (lf 25840603766799)) (node (lf 12685058227) (lf 9372026936926361485336) (lf 12685058227) (lf 12685058227)) (node (lf 5436416017) (lf 141303619682312) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574799) (lf 11945787404) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 48929945346057) (lf 3260747) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115739) (lf 9371729702649489375262) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068487) (lf 1157560354500165658) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028021) (lf 6567788565847425204238) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270367) (lf 3228023) (lf 270367) (lf 270367)) (node (lf 499769) (lf 8855364991469339918380) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 1044943976006484038) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204713140443) (lf 9003074039953478221846) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 34637770711055) (lf 1116992771199516707) (lf 34637770711055) (lf 34637770711055)) (node (lf 1486237360290619402) (lf 9298077857433082495048) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2900002) (lf 134148203511816) (lf 2900002) (lf 2900002)) (node (lf 2105593) (lf 1126008766681628708) (lf 2105593) (lf 2105593)))) (node (node (node (lf 927837191354318991) (lf 3440941) (lf 137454926381166) (lf 927837191354318991)) (node (lf 65425170161703) (lf 9297870667660967264284) (lf 65425170161703) (lf 65425170161703)) (node (lf 185823237144659) (lf 115459526115340) (lf 185823237144659) (lf 185823237144659)) (node (lf 140203773255855) (lf 1107983372787269644) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50029859659787) (lf 3424599) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126004373065261210) (lf 8043699237328807100446) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 11140382753) (lf 5973385241) (lf 5973385241)) (node (lf 69827109511223) (lf 137448483930126) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1315079681447600162) (lf 3342715) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 2105529) (lf 9150512897748741242926) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 1157560357721391178) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084845) (lf 7453232287984164061210) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1071961176731410574) (lf 1144031961552699427) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315529805) (lf 9298276018015710412876) (lf 7315529805) (lf 7315529805)) (node (lf 1621357445551554600) (lf 16509747208) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3482023) (lf 115459861659686) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 40134926082057) (lf 3457297) (lf 9076870032243798425638) (lf 40134926082057)) (node (lf 11879653521) (lf 8043492064049366286352) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330831) (lf 9372063014101892137072) (lf 61029271330831) (lf 61029271330831)) (node (lf 16040943819) (lf 693636807732150284) (lf 16040943819) (lf 16040943819))) (node (node (lf 1482905) (lf 3391803) (lf 9003074066341757288518) (lf 1482905)) (node (lf 9076653869361651925142) (lf 7527109337371195686940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416787) (lf 1098966829294845966) (lf 16443416787) (lf 16443416787)) (node (lf 9445818464107210014896) (lf 1108016358136594444) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10478020867438799962124) (lf 3178857) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091061) (lf 8855401018067335692328) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195803) (lf 17248632906) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144050111280234678) (lf 909809593067274262) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 57727649128485) (lf 1116976278524944408) (lf 57727649128485) (lf 57727649128485)) (node (lf 14362935495) (lf 9371864823832450269238) (lf 14362935495) (lf 14362935495)) (node (lf 14967038111) (lf 1126035157578367094) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513899808129212) (lf 8560181047596826542106) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 42333143932939) (lf 3277083) (lf 130855172161606) (lf 42333143932939)) (node (lf 1482805) (lf 5829873772398985314328) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 1056776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091597) (lf 1071941381091704844) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252047979033116695) (lf 3162439) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 9150566931048665137180) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 1157560354231730198) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 9002704740385986658318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572614550798350) (lf 3375473) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 8043618180232095678508) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 17248993398) (lf 138003676356819) (lf 138003676356819)) (node (lf 2056315) (lf 137449020801046) (lf 2056315) (lf 2056315))) (node (node (lf 59926672416805) (lf 963864884028997667) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557309112518) (lf 8043744288718243676218) (lf 127557309112518) (lf 127557309112518)) (node (lf 2105567) (lf 1098956382188716040) (lf 2105567) (lf 2105567)) (node (lf 9445881521099734106334) (lf 14093533220) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 43432789794827) (lf 3326245) (lf 137453047332946) (lf 43432789794827)) (node (lf 16443220149) (lf 6420178592157042720796) (lf 16443220149) (lf 16443220149)) (node (lf 16174948559) (lf 88520752545804) (lf 16174948559) (lf 16174948559)) (node (lf 1648386740367253582) (lf 15570108428) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 10330573028833030774792) (lf 3457357) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11584834534455804051482) (lf 7896026205547059920926) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571270) (lf 2105380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461525) (lf 9002758783581515202574) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1319071) (lf 3342711) (lf 1319071) (lf 1319071)) (node (lf 96718788214909369626001440) (lf 9372026947921477763116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 1157555959406379078) (lf 6241869853) (lf 6241869853)) (node (lf 139105067032763) (lf 9076897045045469675542) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11142328850567662002214) (lf 1144016568389681187) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 129207314800843) (lf 9372026963314640552008) (lf 129207314800843) (lf 129207314800843)) (node (lf 16242262244) (lf 891803990382395400) (lf 16242262244) (lf 16242262244)) (node (lf 3195139) (lf 1126010965704917028) (lf 3195139) (lf 3195139)))) (node (node (node (lf 26939175854089) (lf 3506479) (lf 8560181060790966075442) (lf 26939175854089)) (node (lf 93696104730989123407855654) (lf 6862963500321660567580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 133605361377491) (lf 141303082745868) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144046262788145326) (lf 1062958370958917644) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10404368998033204142090) (lf 3391835) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124085) (lf 8043744273325080887326) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 945847192018108454) (lf 14564384981) (lf 14564384981)) (node (lf 1684415537923153974) (lf 9076599803072016171022) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1324083581899038754) (lf 3441021) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 9445588753034933305504) (lf 9298140893534214635566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 1157554860700041298) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 9002758790178584969242) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3288719405) (lf 1135043453861691427) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 9150666037728258162766) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899593) (lf 1044932977064558600) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 134151559610406) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1188989886728962057) (lf 3227927) (lf 111062620389426) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 8043537100045640073232) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 88520216551438) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 891795194289242124) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1745053) (lf 3408193) (lf 9076861044835752968266) (lf 1745053)) (node (lf 3825655861) (lf 8043618171436002656284) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 1125988427059118094) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 675618011847245838) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832345243) (lf 3342697) (lf 14832345243) (lf 14832345243)) (node (lf 4228341815) (lf 9372062974519473537064) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 17248698450) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528440393785) (lf 1125982378402283542) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 89464347826477860678582280) (lf 1144000075715076124) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5973286983) (lf 9298276005921082507318) (lf 5973286983) (lf 5973286983)) (node (lf 778333) (lf 98312) (lf 778333) (lf 778333)) (node (lf 69827243728991) (lf 9076870025646728658970) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 42334217707533) (lf 3440925) (lf 115462277578826) (lf 42334217707533)) (node (lf 64325255864357) (lf 6862900447727854010392) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125265038) (lf 141300532297736) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 11140382732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782210711) (lf 3293511) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 9372080982320913285148) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 10805788698) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675407239156768820) (lf 891790796242845710) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 105014032031887) (lf 3482023) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325175) (lf 9371783753541599313964) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 17249026170) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243499579) (lf 8707754997987748134934) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 11068532865974057410596) (lf 927837185984806947) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 1107967979624251400) (lf 2105565) (lf 2105565)) (node (lf 9445881518900173848766) (lf 16375513124) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9961593105863934074890) (lf 3260711) (lf 135255500439656) (lf 9961593105863934074890)) (node (lf 31339772796951) (lf 7379409283991684235292) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 270348) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735787) (lf 16509747212) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 3195219) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 7600896314765679738910) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061472918) (lf 115459526115364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298276040563618513108) (lf 108861181181966) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 3449251) (lf 303139) (lf 303139)) (node (lf 1564833) (lf 8043618181331607306286) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 945866983227408458) (lf 8389369933) (lf 8389369933)) (node (lf 138004481663163) (lf 909811792090529818) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 131403519221927) (lf 1135019264605519907) (lf 131403519221927) (lf 131403519221927)) (node (lf 128657491853515) (lf 9298086866831360507980) (lf 128657491853515) (lf 128657491853515)) (node (lf 134156258181349) (lf 11945787400) (lf 134156258181349) (lf 134156258181349)) (node (lf 3260675) (lf 1126027458379579428) (lf 3260675) (lf 3260675)))) (node (node (node (lf 82209907429036952849072140) (lf 3277107) (lf 9002920932959310135346) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 9297933718055750565916) (lf 135802102669491) (lf 135802102669491)) (node (lf 133055538446547) (lf 137449758998540) (lf 133055538446547) (lf 133055538446547)) (node (lf 62129856946225) (lf 1098989367538040844) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008792731) (lf 3408225) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 9371927861033094037534) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 1125991177113255974) (lf 14564368585) (lf 14564368585)) (node (lf 136905775538391) (lf 9076707889463073259534) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100067236446375) (lf 3359103) (lf 100067236446375) (lf 100067236446375)) (node (lf 21743894600) (lf 9372062977818008420398) (lf 21743894600) (lf 21743894600)) (node (lf 6376087583) (lf 1157559260223012968) (lf 6376087583) (lf 6376087583)) (node (lf 114852675792889672658288700) (lf 111061009776666) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288703017) (lf 7526956208386795044880) (lf 3288703017) (lf 3288703017)) (node (lf 129756332400842) (lf 9372062995410194464846) (lf 129756332400842) (lf 129756332400842)) (node (lf 136905372803241) (lf 909835981346619400) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293449) (lf 8707664934791293583398) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 5033271307) (lf 3375385) (lf 130853829984306) (lf 5033271307)) (node (lf 1378133375436873762) (lf 7600833256674315042832) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 122609439695047) (lf 17247076360) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441600868428) (lf 1098960780235292684) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1237015) (lf 3522881) (lf 9224471026222716846154) (lf 1237015)) (node (lf 3825639465) (lf 9371783744745506291740) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 10805755926) (lf 52232641470487) (lf 52232641470487)) (node (lf 16846348531) (lf 7305586271203111387150) (lf 16846348531) (lf 16846348531))) (node (node (lf 17044242358287) (lf 3309933) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 9297942734051098345516) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 15839010924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955257345633878072) (lf 108861718052886) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101166882300070) (lf 927828389891694622) (lf 101166882300070) (lf 101166882300070)) (node (lf 57729259986953) (lf 8043681238323460374586) (lf 57729259986953) (lf 57729259986953)) (node (lf 761937) (lf 129749619933192) (lf 761937) (lf 761937)) (node (lf 69826975227999) (lf 891803990382395428) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9887797121271134789642) (lf 3408159) (lf 134153975529546) (lf 9887797121271134789642)) (node (lf 11363716797751741530148) (lf 9371729699350954491928) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5436465169) (lf 141302814277640) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368015970476) (lf 945847186716147724) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419859607) (lf 3539273) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 801725404724740122) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664576213) (lf 1098956382188896270) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140627843104918) (lf 3277173) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516157) (lf 8855355984270085161004) (lf 516157) (lf 516157)) (node (lf 8191345281055680184474) (lf 1157560356110778418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1702428837122097210) (lf 9224317875248083648534) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 129754989985965) (lf 963869282075574307) (lf 129754989985965) (lf 129754989985965)) (node (lf 1486237360290627659) (lf 9298276008120105762874) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 91262015537160) (lf 1777825) (lf 1777825)) (node (lf 1056889) (lf 1107983372787269668) (lf 1056889) (lf 1056889)))) (node (node (node (lf 113811198828687) (lf 3457321) (lf 135255768875116) (lf 113811198828687)) (node (lf 34638307680279) (lf 7895918118056491204636) (lf 34638307680279) (lf 34638307680279)) (node (lf 8855378520966094717072) (lf 97859890585612) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735727) (lf 945853783786012684) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 32437539397643) (lf 3342675) (lf 32437539397643) (lf 32437539397643)) (node (lf 138001260109979) (lf 9150422816960100646942) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901719) (lf 141303619682340) (lf 8120901719) (lf 8120901719)) (node (lf 9298262528114529304756) (lf 129751902421006) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773132750418941878306) (lf 3187075) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548449) (lf 8855337970971087274030) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 1062960573539254346) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034554964132026) (lf 1098962979258662938) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 131403384938639) (lf 963886874261880867) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241755211) (lf 9298140910026889052236) (lf 6241755211) (lf 6241755211)) (node (lf 62129453998121) (lf 15570108424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326211) (lf 1126035154961088548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 96767761850510) (lf 3391797) (lf 9076870038840868192306) (lf 96767761850510)) (node (lf 100617327796375) (lf 8043564128240474112028) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433491) (lf 9529729038) (lf 7852433491) (lf 7852433491)) (node (lf 111225898279995991730552880) (lf 1062964968028782604) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102265185861787) (lf 3514795) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 17248436274) (lf 14564270233) (lf 14564270233)) (node (lf 136905775308983) (lf 9224416950041839468558) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1384489) (lf 3473791) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857351) (lf 9298077846437966217268) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 1157559260491448428) (lf 6375989279) (lf 6375989279)) (node (lf 139105067245789) (lf 130852219371546) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7583703057) (lf 6862891436130552741904) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 9372026971011221946454) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449384) (lf 1126015363751493640) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244301) (lf 9076689888258703278118) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 22541666230281) (lf 3244303) (lf 9224317884044176670758) (lf 22541666230281)) (node (lf 11879686313) (lf 6346391609265000529936) (lf 11879686313) (lf 11879686313)) (node (lf 61028197556239) (lf 9372026973210245202010) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846266603) (lf 1062927584632881164) (lf 16846266603) (lf 16846266603))) (node (node (lf 1286297) (lf 3506487) (lf 9224317901636362715206) (lf 1286297)) (node (lf 135801968320663) (lf 8043600157037493141532) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368595) (lf 1157540562485264398) (lf 14564368595) (lf 14564368595)) (node (lf 132507192074449) (lf 1099005860212703244) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 3260771) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 9371846801737359360040) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195859) (lf 13556596769) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144050661371822262) (lf 747680004066017302) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 57727649128487) (lf 711652306357305368) (lf 57727649128487) (lf 57727649128487)) (node (lf 118211393167559) (lf 9297996782744185028662) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 1126030759531855982) (lf 14967070879) (lf 14967070879)) (node (lf 9445872513900345131228) (lf 8560090975604278968346) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 15944059559947) (lf 3522841) (lf 115462009143366) (lf 15944059559947)) (node (lf 133053122248883) (lf 8043681215233716191248) (lf 133053122248883) (lf 133053122248883)) (node (lf 131406606491847) (lf 91270269943816) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104127639725) (lf 801725399422943244) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1252030385236410391) (lf 3260741) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 8043735265026314502172) (lf 8120639513) (lf 8120639513)) (node (lf 103366625961301253300994070) (lf 1062938032812687382) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 9076473702282449567758) (lf 16309182643) (lf 16309182643))) (node (node (lf 34636696838159) (lf 3285391) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 7527109346167288709164) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 17248977012) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812229816) (lf 130851950936086) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 127555698294953) (lf 1080956277062172707) (lf 127555698294953) (lf 127555698294953)) (node (lf 128107668906183) (lf 8043708259921224646714) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827037) (lf 9529573384) (lf 1827037) (lf 1827037)) (node (lf 115457138711701987074490430) (lf 11945787428) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 43432789811215) (lf 3227941) (lf 130855977467986) (lf 43432789811215)) (node (lf 134702859460787) (lf 9372080980121890029592) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965201) (lf 135250735710216) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574767) (lf 13288128524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330428900450345598984) (lf 3293515) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67624193450035) (lf 6862999530218191224862) (lf 67624193450035) (lf 67624193450035)) (node (lf 122609976533143) (lf 294945) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641205973) (lf 7453232281387094294542) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 270365) (lf 3252619) (lf 270365) (lf 270365)) (node (lf 499761) (lf 9298086849239174463532) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 1157552660871446598) (lf 6241869909) (lf 6241869909)) (node (lf 139105067229403) (lf 9076861016248450646038) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 61027123585063) (lf 1144014369366392867) (lf 61027123585063) (lf 61027123585063)) (node (lf 120410416455883) (lf 8855365006862502707272) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925349) (lf 135247849357320) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 945866977925742628) (lf 2105585) (lf 2105585)))) (node (node (node (lf 113261375897743) (lf 3506477) (lf 135256305746036) (lf 113261375897743)) (node (lf 65425170161687) (lf 9371657643955939688476) (lf 65425170161687) (lf 65425170161687)) (node (lf 185823505580115) (lf 141301337702412) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144046262788374734) (lf 1125997771565187084) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 50031738740763) (lf 3490135) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 9298077834343338311710) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901705) (lf 11141390374) (lf 8120901705) (lf 8120901705)) (node (lf 66528440148023) (lf 8560090969007209201678) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 9298086850338686091310) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 1126010968322555978) (lf 14832803997) (lf 14832803997)) (node (lf 68727732084797) (lf 7748380193164053757978) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8781505959783715618958) (lf 1117024657037197347) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448781) (lf 9372081008709192351820) (lf 5436448781) (lf 5436448781)) (node (lf 1621361843598065704) (lf 16778215432) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1188972293469110281) (lf 3490065) (lf 9076897053841562697766) (lf 1188972293469110281)) (node (lf 16174686377) (lf 9371657637358869921808) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929432590) (lf 9372081028500401651824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 747680004065902604) (lf 16846250187) (lf 16846250187))) (node (node (lf 1745049) (lf 3506491) (lf 9224434995226674561094) (lf 1745049)) (node (lf 9076626847213796245654) (lf 7600896313666168111132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449557) (lf 1157559254183215118) (lf 16443449557) (lf 16443449557)) (node (lf 9445818464107209818288) (lf 1126030756914511884) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10478164998020239958042) (lf 3211625) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 8855419032465845207080) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 14093533217) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 1044917583901655062) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999397) (lf 1143997876691820568) (lf 57728185999397) (lf 57728185999397)) (node (lf 14362984647) (lf 9371900852629469298742) (lf 14362984647) (lf 14362984647)) (node (lf 17114587343) (lf 78066265194504) (lf 17114587343) (lf 17114587343)) (node (lf 9445872510601273245884) (lf 9002902905366661087258) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 42334217674763) (lf 3293467) (lf 134153707094086) (lf 42334217674763)) (node (lf 31339638579237) (lf 6862891440528599253016) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 2105352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 1098962979258581004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985504407) (lf 3211591) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 1125988427595989014) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 747675606019506190) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550765582) (lf 3408241) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 8855274919476792344620) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 16778215457) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827377979483) (lf 8781451902290172985366) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33538124849165) (lf 1080958476085461027) (lf 33538124849165) (lf 33538124849165)) (node (lf 127557845983430) (lf 9298122885732774887482) (lf 127557845983430) (lf 127557845983430)) (node (lf 1826977) (lf 1107963581577674760) (lf 1826977) (lf 1826977)) (node (lf 9445881521099734106302) (lf 15570108452) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 43433863667727) (lf 3162407) (lf 129757942218856) (lf 43433863667727)) (node (lf 1098981675520925874) (lf 6641539521041959993372) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027448465) (lf 141297579147276) (lf 14027448465) (lf 14027448465)) (node (lf 1648386740367253550) (lf 15838576652) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 12416393367) (lf 3490125) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751533025091610) (lf 8043600158137004769310) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8191327264458147414166) (lf 141299189956644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461493) (lf 9076545759876487626766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1319069) (lf 3375481) (lf 1319069) (lf 1319069)) (node (lf 1564861) (lf 9298276000423524368428) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1157559257941311558) (lf 6241820749) (lf 6241820749)) (node (lf 140204578791643) (lf 747682203089272858) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 11142328850567662002190) (lf 1117002666804314147) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1053962173398221003) (lf 9372062992111659581512) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906709733) (lf 1044926379994693640) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 1126015363751493668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 44531361898505) (lf 3162419) (lf 7748542335944778924082) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 7379472334386467536924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119861130461395) (lf 134151224066060) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144045712696787118) (lf 1098987168514752524) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10404369013426501156891) (lf 3490139) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094124077) (lf 8855419026968287068190) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 1157540564095877158) (lf 14564384969) (lf 14564384969)) (node (lf 1684412239320891446) (lf 9002902898769591320590) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1324087979945549858) (lf 3473789) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5704884297) (lf 9150666020136072118318) (lf 5704884297) (lf 5704884297)) (node (lf 6376087639) (lf 1157559258746617938) (lf 6376087639) (lf 6376087639)) (node (lf 68727329366077) (lf 9224119719063502241818) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3288719401) (lf 1144050653250650147) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629963) (lf 9298239990318203011150) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835899561) (lf 1062947375842476040) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211529) (lf 135251071254566) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 9740205152083657228297) (lf 3277079) (lf 115460666966066) (lf 9740205152083657228297)) (node (lf 11289668611578937106466) (lf 6420241635954756255760) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 131405666967751) (lf 141302814277665) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 945838390622994444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670941) (lf 3440961) (lf 9224434997425697816650) (lf 14295670941)) (node (lf 3825655849) (lf 8855274910680699322396) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587207) (lf 1157562552718147598) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846332147) (lf 6124994650483552600078) (lf 16846332147) (lf 16846332147))) (node (node (lf 14832607389) (lf 3178861) (lf 14832607389) (lf 14832607389)) (node (lf 4228341807) (lf 9372080988917983051816) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 15570108449) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440295481) (lf 91269531746326) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 89464347826477860678565896) (lf 774706000279396382) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7047028807) (lf 9372062982216054931510) (lf 7047028807) (lf 7047028807)) (node (lf 778329) (lf 97859890413576) (lf 778329) (lf 778329)) (node (lf 69827243728959) (lf 9076897047244492931098) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 42334217805837) (lf 3473693) (lf 127556905664586) (lf 42334217805837)) (node (lf 64325524299813) (lf 8043492068447412797464) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092016033906830) (lf 115459526115336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 801731996492808204) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100066162573463) (lf 3342663) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416524441) (lf 6862945487022662680606) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415255) (lf 10335821850) (lf 135804250415255) (lf 135804250415255)) (node (lf 1675405039931916340) (lf 909805195020763150) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 122606218076303) (lf 3506545) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 7527172396562072010796) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 1157533967831318578) (lf 138003407855771) (lf 138003407855771)) (node (lf 1702429936701104218) (lf 8781559988681230073878) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 11068532865974057410572) (lf 1080959575597105187) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435877294091) (lf 9371927876426256826426) (lf 43435877294091) (lf 43435877294091)) (node (lf 1810593) (lf 10334978056) (lf 1810593) (lf 1810593)) (node (lf 2105473) (lf 16509747236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9961593105864873607183) (lf 3309863) (lf 137454523727976) (lf 9961593105864873607183)) (node (lf 65424767508519) (lf 7526983236581629083676) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 1318924) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090831) (lf 16778215436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 17044376608779) (lf 3227987) (lf 17044376608779) (lf 17044376608779)) (node (lf 105015911276699) (lf 7896044219945569435678) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 141301337702436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 111060204470286) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 319523) (lf 3473785) (lf 319523) (lf 319523)) (node (lf 2105535) (lf 9297996778346138517550) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 1157540566511796298) (lf 6241755165) (lf 6241755165)) (node (lf 9372081034555501134042) (lf 945840589646364698) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 131403519221903) (lf 1080977167783411747) (lf 131403519221903) (lf 131403519221903)) (node (lf 128657491869899) (lf 8855401037858544992332) (lf 128657491869899) (lf 128657491869899)) (node (lf 1908841) (lf 13288128520) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 1099008059235991588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 82209907429036952849072136) (lf 3309875) (lf 9224281861844227407922) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 6715398554930970476572) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 141304022384652) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 1107996566926999564) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120407194837147) (lf 3440993) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 9372026940224896368670) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 1157562554328760358) (lf 16711885013) (lf 16711885013)) (node (lf 136905775538359) (lf 8781695092272004923406) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11678318759) (lf 3383707) (lf 11678318759) (lf 11678318759)) (node (lf 21743960136) (lf 9372080992216517935150) (lf 21743960136) (lf 21743960136)) (node (lf 8523604055) (lf 1157560359734657128) (lf 8523604055) (lf 8523604055)) (node (lf 114852675792889672121417788) (lf 115459056353306) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3288702993) (lf 5829873768000938803216) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472298815690) (lf 9372081009808703979598) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132506789159081) (lf 1126008766681628680) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1812062219) (lf 3408153) (lf 134152364916786) (lf 1812062219)) (node (lf 102816619602099) (lf 9371765723749927010320) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 88520215609352) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639371844329504812) (lf 1107967979624251404) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 30238650343447) (lf 3547567) (lf 9224480037820018114642) (lf 30238650343447)) (node (lf 3825639449) (lf 7527172387765978988572) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 17248206870) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880275) (lf 7453160223793056235534) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696870935) (lf 3342701) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 6862999537914772619308) (lf 4228309023) (lf 4228309023)) (node (lf 104576584816600607743361050) (lf 17248911468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905775554793) (lf 111060741341206) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044936280432255142) (lf 1080950779503992862) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7047094345) (lf 8855337977568157040698) (lf 7047094345) (lf 7047094345)) (node (lf 729169) (lf 134148203315208) (lf 729169) (lf 729169)) (node (lf 69826975227967) (lf 1044926379994693668) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1171471) (lf 3490079) (lf 135253487173706) (lf 1171471)) (node (lf 11363716799950966136868) (lf 9371765728147973521432) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 141303082745864) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 1062940778772611084) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117659959279767) (lf 3162443) (lf 117659959279767) (lf 117659959279767)) (node (lf 33539064487963) (lf 8043555122140730982430) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116164807) (lf 1157522971104264218) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 1107963581577854990) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140627843104910) (lf 3309941) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 9150503889449974857772) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 1157562555134066738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1702429936633724986) (lf 8781695096670051434518) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 129754989985965) (lf 1116991671687872547) (lf 129754989985965) (lf 129754989985965)) (node (lf 12175256455500821782538) (lf 9372080998813587701818) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2105553) (lf 294920) (lf 2105553) (lf 2105553)) (node (lf 1056881) (lf 909835981346619428) (lf 1056881) (lf 1056881)))) (node (node (node (lf 95668115996815) (lf 3506473) (lf 137454792163436) (lf 95668115996815)) (node (lf 30239992635415) (lf 8043492070646436053020) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 97865192325132) (lf 1728595) (lf 1728595)) (node (lf 132507191861423) (lf 1044932977064558604) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 50029725442059) (lf 3391829) (lf 50029725442059) (lf 50029725442059)) (node (lf 855787295844221082) (lf 9297996769550045495326) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973401625) (lf 141303753916452) (lf 5973401625) (lf 5973401625)) (node (lf 9298276040562678857908) (lf 130851414065166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773132750418941878306) (lf 3219847) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105533) (lf 9371846805035894243374) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 1157559258209747018) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 1125984577425539098) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 855780697969049742) (lf 1080981565829988387) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7315497035) (lf 9150666036628746534988) (lf 7315497035) (lf 7315497035)) (node (lf 66527500509225) (lf 15838576648) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 97867675353126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 114359947894926) (lf 3424565) (lf 8560199086184591867974) (lf 114359947894926)) (node (lf 135801968418983) (lf 6862999529118679597084) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852466261) (lf 10805690382) (lf 7852466261) (lf 7852466261)) (node (lf 111225898279994892218925104) (lf 1098993765584617484) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 119857371906203) (lf 3539297) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107741) (lf 9371765736944066543656) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 13288128545) (lf 16711884953) (lf 16711884953)) (node (lf 140204310421719) (lf 9003074035555431710734) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468220762757857351) (lf 9298239976024551850036) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1108015261510713452) (lf 8523603999) (lf 8523603999)) (node (lf 139105067245757) (lf 134150754304026) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11879702701) (lf 7379400270195359711248) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806735) (lf 9298276023513268551766) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992018976014504) (lf 1099005860212703240) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293453) (lf 7748542329347709157414) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 40133852274697) (lf 3293455) (lf 9224434977634488516646) (lf 40133852274697)) (node (lf 11879686289) (lf 6862900443329807499280) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330887) (lf 9372081016405773746266) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726091) (lf 1098956382188716044) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147990681) (lf 3522871) (lf 8707908146763358076998) (lf 12147990681)) (node (lf 7010591510958326464662) (lf 9371765730346996776988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206611) (lf 1044923633766301710) (lf 134705007206611) (lf 134705007206611)) (node (lf 132506789224625) (lf 1071986461069115404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537051025421) (lf 3309923) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 8855355982071061905448) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 13557309514) (lf 52232909905947) (lf 52232909905947)) (node (lf 1117028513516011702) (lf 10066624534) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 57728185999399) (lf 819738698689306648) (lf 57728185999399) (lf 57728185999399)) (node (lf 117661570236615) (lf 9371783759039157452854) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038159) (lf 1157560360539963508) (lf 14967038159) (lf 14967038159)) (node (lf 9445872513900345131196) (lf 8707664928194223816730) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 24740152582155) (lf 3195163) (lf 127556637229126) (lf 24740152582155)) (node (lf 133053390684339) (lf 9372026932528314974224) (lf 133053390684339) (lf 133053390684339)) (node (lf 122609439662223) (lf 270344) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307900154029) (lf 891797393312530444) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1252047977422454807) (lf 3293509) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 8043744272225569259548) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 1071945232067444758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 9224047654872394416142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664234464075638292494) (lf 3309935) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325111) (lf 7822257251347178405932) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139035) (lf 16509747233) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 134150485868566) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1417261) (lf 1144006672784883747) (lf 1417261) (lf 1417261)) (node (lf 1044953874766045382) (lf 9298086856935755857978) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1827033) (lf 801718802353078280) (lf 1827033) (lf 1827033)) (node (lf 140204578889967) (lf 13288128548) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 43433863553039) (lf 3260709) (lf 134154512400466) (lf 43433863553039)) (node (lf 16443154611) (lf 6198817663272125448220) (lf 16443154611) (lf 16443154611)) (node (lf 14027448525) (lf 141303753916424) (lf 14027448525) (lf 14027448525)) (node (lf 62129856700463) (lf 13556596748) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330573028833030774806) (lf 3342667) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 67624193450011) (lf 8043591150937750011934) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068439) (lf 1318948) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641205941) (lf 7748380186566983991310) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 270361) (lf 3277175) (lf 270361) (lf 270361)) (node (lf 466993) (lf 9298140892434703007788) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1062958374515998790) (lf 6241869901) (lf 6241869901)) (node (lf 139105067163867) (lf 9003083047152732979222) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 61026049777679) (lf 1080966172666970147) (lf 61026049777679) (lf 61026049777679)) (node (lf 129206509478091) (lf 9371873840927309676616) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990885) (lf 11140382728) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1044946171204288548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9346855575561) (lf 3359023) (lf 137455329034356) (lf 9346855575561)) (node (lf 65424633159703) (lf 6862945485923151052828) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505596499) (lf 127554154201100) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144046262788374702) (lf 945864778902454284) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 50031738707979) (lf 3539287) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998078618) (lf 8043708244528061857822) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 17248337958) (lf 5973286937) (lf 5973286937)) (node (lf 69826975031351) (lf 8707664921597154050062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 9150539919346505515054) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 1157562556744679498) (lf 16980353229) (lf 16980353229)) (node (lf 68727732019293) (lf 8560036932408750424090) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1071961176664227982) (lf 1135039055815114787) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315496973) (lf 8855419053356566134862) (lf 7315496973) (lf 7315496973)) (node (lf 132506789388489) (lf 909824986230177800) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1188989885655154697) (lf 3162391) (lf 9224471006431507546150) (lf 1188989885655154697)) (node (lf 16174686353) (lf 6346436645261274316816) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 9372081032898448162936) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764565946570) (lf 10066509836) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 14295670937) (lf 3350935) (lf 9224471024023693590598) (lf 14295670937)) (node (lf 9076653869361651826838) (lf 7822257242551085383708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443482325) (lf 1107974028549603342) (lf 16443482325) (lf 16443482325)) (node (lf 9445818464106941382832) (lf 1108019656671526924) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10478164998020239958028) (lf 3260777) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 9150666016837537234984) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 14094180434) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440393833) (lf 1071939182068531222) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112224777) (lf 1116978477548199964) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 82464848576520) (lf 14966972575) (lf 14966972575)) (node (lf 2089087) (lf 9003056027753991962650) (lf 2089087) (lf 2089087)))) (node (node (node (lf 24740957921293) (lf 3375389) (lf 135253218738246) (lf 24740957921293)) (node (lf 33538661834789) (lf 7526974227183351070744) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781587041621250719886) (lf 97867339808776) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057627309) (lf 294924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 9371927859933582409756) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 1157516374034399258) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305913909) (lf 9529753614) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87421577519247) (lf 3441009) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292335) (lf 9150422824656682041388) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 16778535034) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979451) (lf 9076599807470062682134) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 59927477723173) (lf 1116987273641295907) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044953874766045382) (lf 8855419042361449857082) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1810649) (lf 10066509832) (lf 1810649) (lf 1810649)) (node (lf 9445881521099733975230) (lf 15838576676) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9961448981879765196810) (lf 3211559) (lf 130857453863016) (lf 9961448981879765196810)) (node (lf 1499191) (lf 6715326497336932417564) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 91262015512588) (lf 14027432137) (lf 14027432137)) (node (lf 1648379043718479918) (lf 15972810764) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14563877015) (lf 3359055) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 7379535385880762466334) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571222) (lf 108862456250404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664330421) (lf 9224119712466432475150) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319065) (lf 3408249) (lf 1319065) (lf 1319065)) (node (lf 1564857) (lf 9372080991117006307372) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1157560357452955718) (lf 8389369941) (lf 8389369941)) (node (lf 140204578791611) (lf 10335059994) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 91277957943850287122137102) (lf 1144024264971190307) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119860593524939) (lf 9372081006510169096264) (lf 119860593524939) (lf 119860593524939)) (node (lf 16443580645) (lf 1098969576328445960) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 1071984262045827108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 44531361882121) (lf 3195187) (lf 8707773027779420438578) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 7527046286976412385308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133055269994707) (lf 141303619682316) (lf 133055269994707) (lf 133055269994707)) (node (lf 1974385) (lf 1107994367903711244) (lf 1974385) (lf 1974385))) (node (node (lf 10404369013426366930954) (lf 3318163) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094124061) (lf 9150566932148176764958) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 1157552658723962918) (lf 16711885015) (lf 16711885015)) (node (lf 1684415537855774774) (lf 7748542316153569624078) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1324087980348203042) (lf 3506557) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 178126521466952) (lf 9298239972726016966702) (lf 178126521466952) (lf 178126521466952)) (node (lf 6376087631) (lf 1157562557281550418) (lf 6376087631) (lf 6376087631)) (node (lf 114852675792889672658419804) (lf 97866870046746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3288719377) (lf 1144052852273938467) (lf 3288719377) (lf 3288719377)) (node (lf 1062970472298815690) (lf 9372026966613175435342) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 128108474212521) (lf 1098976173398310920) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227913) (lf 137450094542886) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1006739467) (lf 3293463) (lf 127555295051826) (lf 1006739467)) (node (lf 1378131176279400482) (lf 6862963493724590800912) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 114912858267791) (lf 134151224172660) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 1044917583901540364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1745077) (lf 3473729) (lf 9076870052035007725642) (lf 1745077)) (node (lf 3825655833) (lf 9150422815860589019164) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 1157516373765963798) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662547) (lf 82472901722126) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282853224602) (lf 3195245) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341791) (lf 6862972516317008347180) (lf 4228341791) (lf 4228341791)) (node (lf 104575551798932480008470554) (lf 15570575464) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950812216) (lf 7453232285785140805654) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 128104984289447) (lf 810734797835231262) (lf 128104984289447) (lf 128104984289447)) (node (lf 4899528713) (lf 9372080996614564446262) (lf 4899528713) (lf 4899528713)) (node (lf 778321) (lf 108856348868616) (lf 778321) (lf 778321)) (node (lf 69827243663455) (lf 9224470999834437779482) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 9887797112474236461066) (lf 3490077) (lf 129755928952906) (lf 9887797112474236461066)) (node (lf 11363464596172608782372) (lf 6862963498122637312024) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465225) (lf 141301337702408) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 891803990382395404) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117658348617879) (lf 3457353) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622825) (lf 8043537107742221467678) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 17248239642) (lf 122609976631495) (lf 122609976631495)) (node (lf 1675407238955171892) (lf 1044913185855143950) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7010483411371519295630) (lf 3539313) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 7600977387255553949740) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 1157540564901183538) (lf 138003407790235) (lf 138003407790235)) (node (lf 1702429936701104186) (lf 9076707893861119770646) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12617908397) (lf 1116988373152940067) (lf 12617908397) (lf 12617908397)) (node (lf 50032947060747) (lf 9298239979323086733370) (lf 50032947060747) (lf 50032947060747)) (node (lf 1777873) (lf 1044919782924828680) (lf 1777873) (lf 1777873)) (node (lf 1056895) (lf 16778215460) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9961593105864873598986) (lf 3326247) (lf 130857722298476) (lf 9961593105864873598986)) (node (lf 65424767508503) (lf 7600770212876601507868) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 1056780) (lf 14027399313) (lf 14027399313)) (node (lf 132507192090799) (lf 891810587452260364) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 32437673631771) (lf 3277139) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610995) (lf 8043618172535514284062) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 141302814277668) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618382004) (lf 115458251046926) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 417827) (lf 3506553) (lf 417827) (lf 417827)) (node (lf 1548473) (lf 9371783754641110941742) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 1044946175029739594) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034555501134010) (lf 1044919782924910618) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 105015105872015) (lf 1117005965339246627) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 9298122895628379537484) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 13556596744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 1108016358136594468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 82209907429036952849055752) (lf 3326259) (lf 8781596032871411892274) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 6862972507520915324956) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385299) (lf 88520215789582) (lf 5973385299) (lf 5973385299)) (node (lf 62129722695761) (lf 1126010965704917004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 120409073885339) (lf 3473761) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107765) (lf 9372080983420424912926) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 11945787425) (lf 14564368537) (lf 14564368537)) (node (lf 140204444672215) (lf 9003056021156922195982) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12215189671) (lf 3408255) (lf 12215189671) (lf 12215189671)) (node (lf 21743960140) (lf 9371765743541136310324) (lf 21743960140) (lf 21743960140)) (node (lf 6376054815) (lf 1126027460996972648) (lf 6376054815) (lf 6376054815)) (node (lf 114852675792886373586534460) (lf 127553684439066) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7583703085) (lf 6198808649475800924176) (lf 7583703085) (lf 7583703085)) (node (lf 129757137707210) (lf 9372026969911710318676) (lf 129757137707210) (lf 129757137707210)) (node (lf 136904835670185) (lf 1098989367538040840) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522827) (lf 8707755006783841157158) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 5033287691) (lf 3424537) (lf 135251876560946) (lf 5033287691)) (node (lf 133602945179827) (lf 8043618164838932889616) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 88520752545800) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441399271468) (lf 1125982378402168844) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 47830836387863) (lf 3178821) (lf 9003083092232709718120) (lf 47830836387863)) (node (lf 8120639541) (lf 8043681221830785957916) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 1157540563022135318) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880243) (lf 8559964868217642598414) (lf 16577880243) (lf 16577880243))) (node (node (lf 52228882915351) (lf 3211631) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 9297969755648862617644) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 15973228654) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554777) (lf 115458787917846) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 127555161366694) (lf 1116979577059827742) (lf 127555161366694) (lf 127555161366694)) (node (lf 7047028745) (lf 9298059835337991585850) (lf 7047028745) (lf 7047028745)) (node (lf 1056857) (lf 135247849160712) (lf 1056857) (lf 1056857)) (node (lf 115457138711704186634747966) (lf 1071947978161569828) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 25839664226315) (lf 3522847) (lf 137452510462026) (lf 25839664226315)) (node (lf 12416622771) (lf 8043618169236979400728) (lf 12416622771) (lf 12416622771)) (node (lf 5436448785) (lf 130852689133576) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007367613317292) (lf 1098969576328445964) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 3195211) (lf 1253401) (lf 1253401)) (node (lf 67624059232307) (lf 6862972508620426952734) (lf 67624059232307) (lf 67624059232307)) (node (lf 118211661586583) (lf 909815645750247450) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 1125977980355772430) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843072142) (lf 3162487) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516145) (lf 9298077842039919706156) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 945864784204152902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204713140467) (lf 9003056025554968707094) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1433647) (lf 1144013269854748707) (lf 1433647) (lf 1433647)) (node (lf 1486230763086635018) (lf 8855355999663247949896) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1712289) (lf 111055640756232) (lf 1712289) (lf 1712289)) (node (lf 2105599) (lf 945864778902454308) (lf 2105599) (lf 2105599)))) (node (node (node (lf 113260302041231) (lf 3375405) (lf 134156391448686) (lf 113260302041231)) (node (lf 65424633258023) (lf 8855148809891132719132) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 108862456250380) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773485263) (lf 1062947375842476044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 50031738724379) (lf 3424597) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 9371783745845017919518) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385289) (lf 137449758998564) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 134149948997646) (lf 2023543) (lf 2023543))) (node (node (lf 1315075283132653602) (lf 3244411) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1515697) (lf 9298077843139431333934) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 1107996566926999585) (lf 14832853149) (lf 14832853149)) (node (lf 9372076526007534436538) (lf 91269800181786) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1071961176731410598) (lf 1117010363385823267) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5167996941) (lf 9298239989218691383372) (lf 5167996941) (lf 5167996941)) (node (lf 1621361844068098120) (lf 15972810760) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3416479) (lf 108862791794726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 936845490254913678) (lf 3506485) (lf 8707773038774536716358) (lf 936845490254913678)) (node (lf 135801968418967) (lf 8043591149838238384156) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852499029) (lf 9530515470) (lf 7852499029) (lf 7852499029)) (node (lf 132507192107241) (lf 1108000964973576204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 981886983952629915) (lf 3162467) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 8043618178033072422952) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 13288874054) (lf 1794139) (lf 1794139)) (node (lf 135805995245751) (lf 9076861011850404134926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31338833174565) (lf 3539327) (lf 31338833174565) (lf 31338833174565)) (node (lf 179225630408775) (lf 9372026952319524274228) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 1126029660020228204) (lf 14967070935) (lf 14967070935)) (node (lf 139105067180221) (lf 135250265948186) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11879702697) (lf 7600761199080276983824) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556295) (lf 9372081014206750490710) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117020815994978472) (lf 1126035154961088520) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3326221) (lf 9002920926362240368678) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p41841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfba66fccdf19c20daa8a6c14f226616e41b5514b821e08f4419887d92a621f28a4c69b0b95451e183824ca28b18148a1c5cd0b954506183820506d504de0a58136a27f13cc22783b0a27b18142e5513b8ace1e3289cccfb19f20daa673cce519ce0daa89bc3370f4e078a89ac6a30b9544ce0a780d0a263052c1958136a25f085c46a48bfa16e22fa891c2fd224544b6428912b928a2012894c4bd08e522264ba8888a24f18242e551258f4e1c2a3d2c7b70f49448e3dc85570696043c449912192d220c288fc7bd0cf644761a589311266225a88dc9691259446646a9117928a257a88ac5a311d225d447851138d3e172a888c97511c1233e4ba88ce8fb3236435b87d9127924564ad8914a21f213c0b549019202170a886c853102b249440a51058f8a1f043df8bf50c8a2fb2879c7c10ea62d7a460c1c71901059e0b287c50f821efc1b3835502ce182446086a30eaa13fc332866707f6077421190f3196d22ce47788b2a1e70554685802116311f3e3e78002a1cf433c41450e580061f5e3ec87d68fbb1f7442b4d4190ae0e0c69ac7dd116923060b3860902ca05543e287c30f821efc2d985ab11821a6c3aa875721ce1994381870509fe0aec29d83fb0926093c20e8d35043643c44378d410f9b1f3445683829a6b34dc8818d349183059c30487c10f7e0d741aa88c10b8e43ca69dc11b01e2015c413880392ba200a661c5bd0b5614c42168c91897e02f2460c1670c121f143df88c10cc92be60aa90e502dd23061aa81670c121f043df835d11820fec57c816702aa1f143e18d3b0a62108c20e8d03220a330c648801d22161f34456837f071e0e542fc8d74a2171f2c00151058c1205543e287c30f7e097c33381bf02de21543ec88b307060dfc24e838f0bf20e546b44d3b86aa059c30487c10f7e16cc2d5835d1a7614ea57cc1670c121f043df835d06aa2be469b8d3b8d4243ca57ccd3b02ce442457c845d0b6616ac27f91050a75442630491078f8a1efc332510587f6107469a849d22070e0c880c467216322b44ae88d295f3059c30487c10f7e0d741aa88c185ba1d6a10bc9451181059e3e087bf06ba0d540b382170eb61d5435182dc920b0ddc3eac89f0f921f1e3e38002842f2be43ea821690971f7442547d59a2642c427f81550b8624143ea88d708ca11ec69250b18b8e13fc0aa85cf199642c43e187c10b8623fc48287c90faa210446b816108ca08ac23a86d6842f085c0b385cb0d4633ea87fcb5111a143f623d8464a177000c85d8162a1db055487646778cee177a87dc8ef11b143e60198c6aa1ef1abc87a4b939726170a87ac5c308ca2e4e4828873924a235a10bcaf921ea1a5434d8d131a4a43dc0b2821106aa0d8c144815509fe085c3ea90e0842f1f0c3e0887311ae085c5c98464909f170c427895d120143de12f8d2aa1eb08440b387c10f7e0d741aa90f385ba1d5a878c467043643be46c88ef10e943b60e3816e95f3059c350853115f143ae0c1816ca1d3055412f90d38b86434c10d50e78f861efc1b183550e061c14260828697271abc3588b92a1cb213c3e6886f0435438e85b886ea1c324142e150df90da43764ad8840a1b7436486985c2a1b308c410c47f992b61fe286bd0bd118143563e187c109161b4a869c90521a3249443950cf928a1f3a58cc7d107851d4e3e287c116321d4a57cc4ff02aa172c6908af9219d231647788c4a19f32dc6858d1d1b070084589c3dd161f1f441e04b038362316257cc16506aa0d9c0ef85bd0b7216ac1b185d10b9a067457c8b1b08560e9c68590b11a32340c1ff839516052be6858836306ce05940ce8d2b15f234943878d1895f31f143e187bf16262c3c3228af88fa32da446041678f821efc2e486050c1a059c3ac8d1d1a16360c48187d1118213fc65b8021219b0f741e04d4da17222fa5c7c8bd16a3256c44f4b1b8f861efc25e870296331f143e086170c322dba3a9cb1b0c262c620b3c60d0c0a1d4c6858b51196e433401085c90f7e1f0c382816506aa0d9c0ef85c502aa34946958d211a3a170c48089030f9a1f4442788c102ce31641f083c1077e35341ff8d0321923274133816c82cf1f143e1817b0bf63464338870f171e059c5b650cd8b8a17241ae835505ba1f0c3e082470da9430e00190bb9082256c3e34d8382aa170a5a8c5c90b8a2d4465b816506c60d5404d828f049e1efc3e187030926342c6c184bd1a26143c8614d8382aa1f143e190bb0fb221540b6817b0bf642c25a8c5c906ba0d5416e821d02aa2d4464e8d8308e643242498d211a062fa42e183832197240485cc95d1159360e65b8d0b1a9b143c6894be9a172340a5b4c7d116c3240c2e14b518b8a17243e087c30daa05941aa836703be16f42d58b6908562fa45a88b611a9a35741ff8d8297d316ac2de842b1a421f143df8d031a160ffc5f4864517cd4316381827f09992da665b816506c60d545b4828f218a43262e490c7897e11ca862cd0b218700840aa85c3120624143e887d51182235c1e190b521830fec85fc49307192d463e187c116a142f64a2890296d309fc64e4b5196d22dac3568b50a177340c45983831a4242e61ff8d0aa16f257442750b588ce344a859c15519cd42c668c8183199542be0aa816ea15b0aec10ac157042942ae0ab8216a15305c40ce50a78b7a16e4852c385074d) (q (ReplayFast.packedGroup 6 0x2bc0588af50b3a0a6418e834b23be023c0418bf7144e13840fc871b23562c42582c81d0f7e1f143e18c0b23de290c58284e1011a2fda8f8c8f310761f043df87c5181a155c0a287c318161ed42de836906ce1b942ce80ad15ea15dc2d18127007a01a403f8a26960b1efc3e187c518160a7c3e08c0d0d5a1ed44a7871b0baa1efc3e187c518160d9c1b191a5034a2c128f7c29f028a13a406351ed8f861efc13e869f0e09216e499885a9ae3051c6b851eb92a6207a8f4c8950695479e5a0863b223634728b7d16f069545e63e287bf0b7a45e43354a87828e2a1a8f2c81f12a620228f1cbf7012a2dfa0d1c5bd0b720d9c1b181a3075e452a8f0cbfb014216728efc7c10f7e1f1460687c318161aac3568bf7011e2dfa443c95904de1f9c44351dd92ea22028edc61107f147664ab91d791f6208a004c5db001147563e287bf03b6199a8e9c6030cc947460589132a39f0bf408751bd8d5a46f28e6c7c50f8605ec2ec86011ae547163f281471046032a582c7c50f7e2c142eb91c4960b1f143df8b0517952f862ec8be0a397168c03987e311ed472641c88f0a38f207c4a988f49017173486b47e38fc6202a41cc975107146ce3018666a34306dc31b4d71819624c4087494192ba2502666c2c921a52e2e0a9815719991f4e3e980028dbb1b741cf91a082b72e2c2e787c50f8617ec2fc838f02b635c288dc7c50f821efc88d91b318192e2636a80970da5056e0bd87c50f861f0431d8b890c6a069c11582470b921b4c23a91c7199a054c0ad51c782ae332c0adc15b23460dd26b8cb411ae234725e6c083144d2e2e5a08b8b23522f346b8cd710c2646c251eca3d169d35c63e287c10f7e303451e911a979b16f42dc83b10f8a1f0c3df8bcd1ae2302c5e591c58bba2c428e1c6131a3930f60db863a979b16f42dc83b10f861efc6b88c3d073e2c145e64d6387ba358a582c5d9160900260048c3aa383133438151bb8f861f043df8c0f0dca2ffa8d9c617169d46c63e087bf0f8a30342de836906ce0d7404181bd14522d3c019861718d5446e3e287bf223546861cb8d44a2971f143e186010f7e302c5218b11179617740058c3aa237184c30c8b4aa1af1f143e185bd0b720ea42fc50cb86ee468c0b04c33830233ba5f0c00518752d065a08b8b14792d065c587bf0f822f943e28be11682185468e437b86f6305686585c290c3446c4304b95828a452a47fc8ff0b852e4600d8b8d8b86435c1df4b8b8f821f14590863a97131f143e187c10ba21b542e48634926320c44b4881c8c7f1f8c498463b8c7e171431d4b2186ce28761ae81b68dbb30cc1ca8c3a8daf1b742e386d68b3b1efc2ce8b8b0b7a0da41b38083164228722cec59d16ef16f42d983f896431efc3e28b910f822e5c309859d06ce0d74635803303762c82543c07710121f8440f80ca947b0d9c1ae81bc92a32d44455459d8f7e1f0c5ca87c1172e1ed41b1835d06aa18445c4859d0b8e17342e88705182a35d46b987130d561ab43888b8d16ee0254126808f150e08a451e855705fa2544065881d0fbe20c44b3810d0eea034c57ec72b05c525463df87c1172e1f0c5ca859d0b9a2e242e88d730d562e343568b770b72023c51e85bd06ce0d8c57e459d971218443df87c3172a1f145c887c1172e1ed42dc85b3234225442cc859d09c213a45c68a3d09221aa40448a8705fa1ddc4b387df236624b450e81fb0cf925468d087c10f7e1f0c5ca8b970b7216cc4a886a90d5612445c64951971218443df87c3172a1f145c887c1172e1ed42de836906ce2544543855705fa46e43bb834712ce1f7c49691b092a31f145c486110f7e1f0c5ca8b910f6a46ec38d89510fc224bc8d98a1d237f07ec222867ca37b0bdc3bb51bb854a0a7c51e808716ed46e617e85570e361ddc8dbc94f236b25a44b351b38b7a0da41b38082a36319f42228083143946b63e187c50bf50dbe1b788a91096058a86ac69721a9468e42488a791de229a8d0c7c50f82468431b87bf0f862e545cb8363235a172c35291a2a35f17448d6c6970b95468e8a391a316ed46ae2ea91a986ce0d8c0d251a78fce20928d2c5bd23492e263df87c3172a1f145c885d7171216f42ea91a58b720ec28d1c6ad1a49468630385c50f8a1f042de85b306ce0d740db83f10c7d2bf61d881a51712002c57e519f86e646762e1889f2337256c47f51998d460b6c11451978b8e08a28cac01f077d464e23388d78006235c49287d2a3230b6c07d518f825e03f23f5c95b0fd534d6427816e90af215c69a8380a31b12fc1c6518b8f7e16342e04a738be61ca217dc2fb05e20bb453942fb94d60bec54c5171a2e2043a8bcc5ab0f7e45e28c4c5a30f4225cc4785187829a0c0c193836aa30b1a542e546918f8a115434851838ac20fc28c0c7c50d2145fe449834aa2fb19c4327517b88da11bc350853ea2d345a41a55179885a10cc3058666a2ef183c2e551758fce23f28b9c7e112a145c62d1883112d223ca8b7c89322db25a4430516b82f2066a46ec96911b923e63f288f90b45233647d88cca2d322444b9c97512e5459e413881192ba20427e6cfcd0a1e3f2a8b2c96910f5458e1a5887b12d2224a8b0c4f90e4d457e07888d510532514414515d8b5e0ec28adc6050c79456616b827922af1a8c11451558bee1ca28a9c20522a30c1c0db514f8c1a) (ReplayFast.packedGroup 6 0x16f41b38369010228a42de87c10f7e16cc00490d70b9a0fe48d88be49177227445d496791f620324a7c1fb088a01ca474c7c30f7e1c0a46fcd451946127c6b4489f94522f8458a48938d2620ee2e785ca801301a43e087bf0b7a16e41b38363034a0ebc58a8009179d1f262ab91cf10761dda0adcb210f92056a43dc4bf016d068e3e287c103462d023e4c5bd0b660fc41fc86070f911fa63e087bf23761fa45ff483f828e0a9427480c723b21c6a41dc96f106f23ec41b48318d26172a3f4c0a1195501be0378aaf15360394532406f80de2b7c06c8bb486df054c1b747e78d32091c11347e58d2e431a3f0ccb71a660b2467d47df8fce20fa3e4c7c50f821a9e2e886368b3b447433e406f81be035c57940698b3a01a40378c6e80d31efc3e2806915621f0c3e0809101261b5a037c06f0f7e1f142de836706d2020c513859d0b660d740348ab1022e16e46218067191a1a9c521800717960fc41fc83a90c0e107c1ea80f500bd1a9e3df87c500d20214558459d8f7e1f140348ab10f8230343e18c0b0d561ab48f1406f8f7e1f142de836706d2020c5138a1d16821f143e087bf169618ec88d90f880d31f043df87c5181a1f0c60585bd06d20d9c1b1835d06aa01a404d8083229a289c521806f168200c460d80051622056c63786ad16fe454c0d1c63b223631aa037c5bd00de049e2d983f080df1f143df859d17ee0d9c1aa835d06c601a404d914d0f86068c2e3806f229617e40d2406f8f8a1efc03780d30b3a2fdc0d187c318160d9c1aa835d06c601a404d914d14860a942748127180a14cc29b87c1181a0bf42ab81450f6a16e42d5810d10621f7c4a791a50baa1c6c38c86a90d5a1b7c5bf86a7099e087c8f0459d8f7e1f0c3e28c0b06ce0d541ae836300d2026c8a68a43054a13a42de83690106289c3e08c0d028a1ed42dc86ab10761f7c40e894f01961c6c00385d507622f2a0d1c4750f7e1f141b3835506ba0d8c034809b229a290c2de83690106289c0378127180a14cc0d18bcb000e306c61b80310a3b119428bc8d10f92227c1bb41a38f861f042de85b90b660ec424880970b9e1b52093c06f00d2026c3e087bf0f8a303417e81050f86302c3da85b90b560da41b3836306ba0d5427f81270b2a15bc2b9856d17de2bd45fd813f083e1334269869d0dbe040428b821123da453452181a3054a175438c8705129e08743ef8b7f10f61ab411c45178f8a1efc093856d17f601a404d85b90b5615bc5f7835506d215cc57a813f083e133422e87c1181a155c03780d30766145c3f488e90a3a1cac27f810502020d7416f45178f821efc3e28c0d05fa155c0a2859c824f01bc06983b30f821efc3e28c0d05fa155c0a285bd0b66043441788370fd21f94474896f0a2e11743f083f9024d1f863e087bf0f8a303417e85570f86302c3da85b90b6618443bb86a90d5612445fb459d905e0432037c06901361f143df85ab06d20d5409d8af50b3a301406c8573189a1f8452187bf0f861f1460582a509d21f0460682fd0aae05143da85bd06d20d9c08688310fbe207447980cb0b4601bc5e647e18f7e1f141aa85ab00d2026c1b4813b15ea03643e08c0d05fa155c0a287b50b7a16cc3f0459d8f821efc3e28c0d05fa155c0a287b50b7a16cc449859d14861f868ef810d198220dc0ad87e512de476c3bb459d91261efc3e283550b5601a404d836902762bd43e08c0d0f86302c2dc85b3013e02745fd859d0fc2237c5fb84690a7a133c30686ff0ead237e15284e905fa155c0a287c30f821ed41b1835508ea1aac660810d0dae091c418896705151f8603487bf0f8a0d542d5809b06d204ec57a809d013e1f0c60584e9112613fc3e08c0d05fa155c0a289e905762c145fb86ab1982043436b8247106632f43f090f111be1202449c7bf0f8a0d542d5806901360da409d8af506ba047c06b8bb923562fdc57e8892a3571efc3e28b05011a290a582c7bf0f8a0d542d5806901360da409d8af50f8230343e18c0b0f6a16e42d984e9054a027c5fd8469099e14f436f872b160a1aa42484b0585fa155c3b991b70e2d259e3ef86df129e1c5a449c7c10f7e1f1460682fd0aae05143e18c0b0f6a16f41b483670d5613843b9896712de1f7c3f288f3106e168c8e783e516820f145f7843b1799049e1ae8367036e1f143e091e680d31f043df87c5181a155c03487df0f6a1f0c6058967024e18448de8b7f05fa1ddc355809717ed049e03487df1062049c68e87bf0f8a0d741b381bd169606c4665483b8f7e1f142de836706d2020c513896710621f0460682fd0aae05143e18c0b0f6a16cc35587770c22473c01883f91681049e3df87c50f82303417e855700db051408740698f7e1f140a287c3181620740348a4309d20a94063406986ce0d8c1ae8355229a1efc3e285bd06d20d9c5e687bf0f861f1460591ef17f6136c479883b0f8230342ab81450f6a049c19e82990b3a02b457a85770b4604b403680691835049e4a787bf0f8a2c145bf87c3181647bc5fd84db235623cc449883b0f82303417e8557028a1ed41ae83550696477c38b86e50b3a02b457a8577062e168c5dc821d05ba034c8f8812700da306a8d5c7c50f7e0d1c0fc8b110f7e1f0c3e28c0b0f6a477c8d5871aa3df1efc3e28b0516fe253c44987c1181a0bf40a287c318161ed42de836906ce))) (q (ReplayFast.packedGroup 6 0x1f14344478d8f821e32394c7c30e511ece3df87b28e4f1f0c39347258f861c9209cc14b027104f60a5813c8f631efc3d847af8f7e1eba3d6c7bf0f591eae3df87aa8f171f043c547898f821e223c3c7c10f0d1e163e08784989b0e3c2ef4895832621661a5889512a6216244dc34b0b4645d444d489191220d2a623c34b113a226a621c12f00bd306e214838c92eb04bc081492182aa43aa21ac49d183510be2e190bd1241079e21a85a9085d07860f0835103cd201600e880490cf25d44334c3ba172210a61bc2c90e7902b60aa80ac98671c1414291c09843055c8784c1b8a1a440a46cc1570f861efc382824f11b12fee3e187bf0b7216ac5fd48d98b86241c86988ef15622362607c1551836303c1c14c1b82aa30524afc79112bd303e54d8d3481a31f043df80d0981b1d8c6b94bf99a96353c6a28d5117f21e440344c0b8f821efc29b869b0ea9301e85c886e97fb1ac45fe4c058f861efc3828703049e124c5c9480791de201a601c7c50f8616f42dc836706c6066c1d486009803128c1c14bfb8d3e43143824bf99a9619c46a44bf78e1e1bb25fac53307a92fce3e087bf0a621d525f7c38317d71bb44588947924a251a0b1c15302c52586492896097cb023405b4be18a6e059a5edcbcd1a552f3e29b8754979b344c24e8d0297971d8c004421b82ae086a5e4c1631083170c8cd8840978f054c8654bc5810a03ea5dec7c50f8201a4601872f175d2ee61c1864f11db2e0445745158a2a1e8447688fb12f92e5e3b189038b861cec88b8902972735048574a298f8a1efc5144b81928a24825bfd0b711412dd63c8873c96d3184c5a04b63871e05ec300495f8e7a2da44af4b598a222c125a7c15721a52c363e287c3179230042ee8b0c9697055469a416f82de1f5e00187d710a92d1e0ab8ccc9673170c00187d7120d2cde5f98b630c8a2faa58dc27b01792c5639e911908cd2c4609780bc915b0e0c3e5c003115a25743e54b059726119a46cc8d908cd2bf6427816c95ef1e443284af5810a02d2559c12f00c9247e4ae891e921324242e14ab18e661cc40044aaf96561cbc5a34a9b8c92191c0344a6582aa443a522c045008e2b02521cbdb17b2185459c4a3d96821f143e08bd10c862cdc30a8bd294532d645e386451789201608d80570006433c40248bb828a0a84065482581960e8445d8824944f001c0fa802f150d1aee35d86cb0b9523a62c187b2875b19342ec86ea87570eac2db83ac91c30c3c3c548b7889e156c2e0467b8f7a19ea44fc6cf0ac61e22440c7c105661b0c39248578d3e11ca411c2fd0ee9208641c881a903f1a6c89e480d89da161c22485c08fd3180c33644e58b46472409644a589ba027c063410f829200c42aa810e86d3051417c802f021d068e00190e701d1056e34b848b08e1042e15284e90b46471c06340d18d361d5a004c7c10f7e0da42de836706ba020c5148009036e1efc3e08be5169e00cc0d140098b7a0d9c00487c10f8a16e42d9835d07e20fe430380d1083e0e241d885cd2341034630880690f7e1f042de836706d2020c514844503f60524004803d0f86303c3da85b907522f3c2eb91bf126a23ec4068d03072e01d2056c85702d900260048c80810306dc1f8863a80131f043df87c306d216f42dc836706c60204514810b01a2002405780ad172e1c248dd8c4700ce31c2004c3690f7e1f042de8367010228a41aa8af700862dd40ee87c10f7e2bdc27280090b7a0d9c1b48821010228a40228bf5070a0d8c2dc810b01a202f40218b7502b60d7413d8171049a2c548d68b810b9a02343df87c102b61f0c6078bf90d5e336c0ac8a3c82171efc3e085bd06ce0da40408a2902b616e42d985ab06c60d741aa8a45094a289c2488005113e2c54126819b23da042c09f84cf15ee1fa40218b9702e22dd2085c36306ce1efc3e08a450b7a0da40408a29094a289c0028b15033605940ad835d0b6616e4248889f049a084403387c3181e13a415281490b560d5404d827b018e2e5c05a881b103e04f44ba895301a62204419826906760c4c0858bbd01e62aca252c7c10f7e1f0c6078a4509d20a94004882100d216f41b38369010228a422281fb029217541bc87b50b560d5422e88b7013612fc8c680c717fe02dc40d8823027a25d447d88e1126a129433d856d0c82301c2998430916f1efc3e085bd06ce0da400484e5010228a42d5836306aa04fc57b8043008a2dd45fa838517fe23a404f87e918422e5c002828f02e22c5244fc7bf0f822e042de836706d20204514815b0f86303c5fc86af1886019c63748218f821efc3e18c0f00d20d9c1b188210bb2069458a48218f821efc1b485b906ce0d8c66b8821148a30ec06881a5113e30cc58a489f913e0d9c1b1827b034a05da44fc15b1ae6335c3e087bf06c60d741268d3904622e02410c7c10f7e1f0c607806906d216f41b383630102069444f44e594861f0c00487c10f7e0e2c0348bcf0882303c27283790bae0e8445b89331042056c1b485b90b560d8c1aa8a65027e2bdc0a18a27097a310c0688c47148a1c4c0654a6580120e2c25f8a2694871f043df8bcf0012056c1b485bd0b7216cc1b38363010228a40338007148a03441c584bf09222fe4637847b18c923a634e88e8944f056c62187c10f7e16e42d98c37092211ec5fc4a1d8d3a2c6a004c7bf0f82) (q (ReplayFast.packedGroup 6 0x1f042de85b306ce0d740404b5b872a0a42514c80b187a16e42de83a72586348436e87c50f7e28a454d8b5b0c862d72964c39525894b1e4a8837e987b30f41fd86dd1a064b161bf9215a42a22aa61ec7c50f820d9c1ae83d718794b0e3e287bf23654b0633187b2a57f0ab439352bd829223c444c87e323d601d41a380caa5770c0c08b52b98ab214fa95bd2ad00b60f4295ac05b25594ace0cc8176a563080c34652af83c2078c0ff8176a55b0cd409e52ab89e613ac1c352a98ce2486c30e52a78d4214d423852a58f960dfa2f0c70f0bc14a8e03292a180be4a7e1008082a53b1c34376529ba1f6119a88ec1bf22394a6624e8382a52f301c8555295854e0a2a651c38f071532866518ca106d54a4e09981d700c91ffe3ff88c6a5231dcc947d1b522fd4a362508462a5170f741bb83c1251311d427f8470a50f093c0bb528584be05b2941c24f169d4a06133816ca4ff124c93ec47508dd49ee29a9218a4f3098410d52778276019293ac30703fa0daa632c75f0eae15749194c6398ca318c1b552738e1e1792938c47b0d6d49be12f90aaa4db1c3c359526b899602da934c2090d19499e4a38852a4cb02d427884caa4c7046405552618eda152444d51f3894247ca92fc49d070149762258388a2d345a43d1525b873e256a92cc2170781495e1fd8493070d49568608952a4a7162c267525188c6493e1c78493071549362498382a497124c377524989fe486424991e6a48f093c1125243897e46341c58449248549161ee8376a4870e2c90c83a5243d49063e79211042e2f2291fd0d10fa548f6350847108de12ac90f50c3a186057a91dc75d0eae0ccc47452398ebe1d54182878ca46f05c430052358a8a0dda919c30b0f1948c61568724a45f1054916c3a3071148ae350846e85230dcc8d1815e851b0a441a7828ca45306fc85752278d4211c2912c6a107460e9490f921908e212dc24385c0a44706240b65221891211c25e4c38f1791487e290852b0b8148763ae878d069a1eca90dc91511fd48663508472a42f06640ba521596a20dca909c38f071148463ea8372a41f22cc1c1520d833209d40bb520b88961a32904c8b30701481e3c786eea40b46fc3ac52038ce2178a900c1d323ff065c0ba51fd822603f28fdc695107547e613091baa3ef1c342fd51f588ea11928f9c267015547c61c6838b07f60e3c5c7c3bf0eb72e3c1b947598eb617243ac51ef8302057a60acc1523cf0ffc1c151e384ce42ba8f0c8110155477e41e834aa3b713fc1e151d99a9a0f0a539ca731291223641e888ca39f30541c051c987ba2e328e3c5fd0bf20adc8e0c4ef0e4946fe27f8466a37b0aec07d51bb846242aa8dcc18114c946c61ca8380a35b0e6c1c051ab849e46960bd8176a34329cc2e1519b88020efc6a68382a30742c42315175a1ca45c643a90aaa2c304bc02e515582f205d409982d985520a2a169c2d305b20daa8a6c73f0b95452e35a88f510d900e60338038a28f08ac36c5141872e0e0289ec247172944ee225913a97932f241c4513b841a4602891c18f02bd44761278178a23705ec0ae510fa1820f0a882c3fb071943e60f891e8a1e305ec0ba50eb83b605d2873c38f21bf0fec1c450d9837e19bc33450d380ce1f3c3fd8038a19f08c4865d0ab218b437c0b150bd84f605e26b9c27b2331354645188fd0c3d353e4808d4b92821bb26a4c47b08c5351647c897c9a831d84337861a9a6b21a43ed4bc987f60efa5cac6a305b6089a539d0fb08c5289e85c838092d344bc1e045178a2e118a4aec3e1077d256e1ee837292a7143c233494588020e0a49dc63f11e1209627388249273054c5e44933828a45c2492c443144d042e0a3810a8f9305143e4491985ea2e52486c7b92371242e0a291229177138c45d483f8f7620fa252c1470949208e3dc882291f71eec8de48ef8f8629ca472c2af228122763e191548e371eec38d47198f761c62086c14502191e863db87a08f471edc3d1479f8f6e1e7a38bc7bb0e2d1dc63dc877082bf054c0af416182a605820aec15302b901de0a4807680e70524039467d8f7a19f2065c1470195031e0a380c6818b051c06240c9828e03223b9c7b90ee51dde3dc87768edf1ee43b747758f721dd233cc7bd0cf1008e44e8022917323ec472488f91f622e241ec8fb1079000e447800290ef223c43b4819911e20623ffc88f0ffd1fd644787f4905b23bc416481791de205a3fec8ef0ff91fce47787f2919724cc4654869926621a2471c95311c523ae4b488ea919325a4464488b92d2222a483c925127520ae492882a91fb251448c47fb928a1fea47bc95d12191fb64ae87ec91eb256c49c48f392b6242a2e1c9070b85168e47e85a291e323dc2d1489991ea168a44bc8f30b451fde47885a2869722641a547db912e0d2a011c7f70045000e3ed80028a2b1ee42b8872d0a921452094c143025104ae0a1812a80eb052403a4cfb82ae436210cc157043105b60aa816c82d305540b4416b82aa05aa096c1430259302e3068c0a91d31efc474489f8f82227a666c7c322c123863e088e0929f05244a74cc18f7a46fa65ec44f230532ae3e0913a991b0abc8a34c6b95364412041c151010501f60a8807c80f7054403d407f82a201fa08bc14d022d04fe0a5813e8277052c09d468f8f8a1a3a346c7c50d191a2e3e2868a8d13) (ReplayFast.packedGroup 6 0x3462e387bf0f82171406887551a65034606884ff262a07c46898d2b1662173c68c8ccb0ce2054c034890121c223dc4398467092629ac5e64b319a4a332c23d815321e929ae1c586e11899034627f81f10b8e1f0c3df8703092603446b78a6b1a7a055c5824a6b83e21f0c3df85c70e0a093c8f68bfb19ea05545358b23192929ae2e2841f07a20e241eb838f233d03463e187bf0b8e1c141278703092613fc0f885c50f8216e42d583550eae2f8453582bb1662133409d80d123da202c6578c97173231e420f80649733046c00e80f122ce02aa598c5c70b8a2c740684b2582aa2c8e42790ec963b1f0c3df827f0e0929ae2e385c50f821efc5e7451589422c120f8c0811a3a171404085bd0b664c7458e81f10b8a2fcc1ae835505c61454699867114d634942e78d1894d70d741b3808103721f043b18b03166114562e28bf306aa0d741718b1d0c8229aa26cd0dd02c507c65cc8b1d0c8213642e28bf306ba0d5459182e303e20f1453580810f8a1f041b3835d176e2e8c30c81b9165907c65918069064a07c42e28bf3164a01a20f8c5c708e211cc2e28bf306aa0d7417181f108ba0ecc2dc85ab09a61b7c28a87e1012e089a28ac0690f8a1f045db8515175d2e665cc8b23196d2dde04080690012184c5bb8b40973317145f9835506ba034c17181f10b5604ec58e86410f8a2e645358ad897330d5406985ab027619043388d3306aa0d7417187c114d6346456e85cf16531d8c6924b25963a190450e92d2900f201c02b4b238b8a2c945934b1d89b22ca427f85c5164a2c9c1fd81f117e6171c2dc85ab06ba0d5458e803d05c6348420e9179037e2e643f08b23044e134c04b846e9733327465b8b2f803a34ea594c5c5164a0f4a593c53307a52c962de85b301020fe2591c7c50f7e1f848f6880b0cce348258ecd2109b2108c6404b1795aa2b240508a3295bf1cb456f4a6b8b8e1f0c3df836706c60d741aa8d210fc2465c1278a6b143a1c0c8f68d030926303c6734a6b8102347469092d30da201a451bc5cf142f19c468c46d19a664b4c5e58d2489b3171426c41f18b8a07c426cc0810b7a16cc1fc83d083e307c425f85c50da2020426c846916ee0f4a26cc35d06aa17145f982df0b8e02043e287c30f820d9c1b184710a660f143f084d90b9e09340dc87cd164e2c745968b2f164a2cc435786131af51f360408b0289b3429c36e87e106ba0d5416f80810f8a1f045ce8b9f23862e620f8c1f10b8e1106245846e83e3171c23987c3078a14cc23785c517e602043e285bd0b7216ac1b3835d06aa025c5f2808d012604f495b85d3037a020c05c841f18060ea413d82e316061f8458e8a6b165228dc5968b2f164a285c5918b17053e13640f884410062001c54346d1a5f208ac25f84c109260fec2e28bf30b8e02043e287bf06ba0d5498f85cf0da211c429982e3232e09ec405866717f2332c58181630f9a210a97cc5c517e6171c1ae8355044e089417180b325f14c7e2e28bf3010216f42d9835d06aa174c601827b232e0b8c98ec53307f20f4a5e1c76d11352cd60408d1d1a1630b42ea80810b7a16e42d9836706ba2f0c1f783a707ba06e459a4bc38baa16f42dc83a71a1630b404085bd0b660fbc1ee87c50f822efc30a8bc286f71b841bd4d4f84c2353a581cd1d1606332a6b3c3dd1acd4c6e98a83dd18c30f9c63047df8fbe168a98cc49308cd1ba63c886e8a62f143468953158102347290dd21b0c3d4c4e0c1816a985b0e7c6165311a3da44e2987c3fb17254b3e9678218a61b1f744894cc3993a09ec661530b8ba2172a984c24f04560892983c6030b954c160a98ccaa6070dfc68152d3a5a63482980c15325d517865a88374810317840404c0ba3060e0a514c3d706e5202e3e287bf06ce0d540ef81dd08461992068c35d06aa034460582dc8bc3178440587c50f822c8431d83d719961b7451452ff8e1e1ba25f9c6a117e54bf608d8056a5f314cc07e809308e1178697c85cd0bc2181c96185bd0b720d9c1aa81e3083e0ec41c452fb86e64b668d18162a5871f143df8b73883a19925b8c8b306fd28a60a9919e8bc34bec2f085d11a49178651492d90bc2332c0a987c30f7e170c87d8d2b143a1c0c68984931a912d9e69b91ed19d9178696185e11a412a6e424815e8bc3332c0a98081145223fc87088f3128e2d9c5b8870f1536107c460817902ea093c0bd86eb0c8a17825b8d2fb0b9a34625b3d2fb0b9a346436f87c30f7e1c3c54d8b7325a61f043e18b7119961aa4040860725b21f143df85b90b661d5429883c5092218ec5b381a70d6224e297dc08125f3181c96c85caa5ef21d410d52f592c21cf2979c1c702d54bc600e90e488c311ec23052efa1ba057a976c49101314bae8ce837496d71f045de864516d62d4a974c08300b94b9e8da8896a5cb17e468c4b6b8c8a2daa59bd24f0bc92a6e54d87c50f861efc59b52e38a1a119a970c64316dd4b7e4a390e0a5bb05545b052db89261bb25b5c72f16d54b662e387c10f8a17245908636a5af09745a752d5914e0dca01cc0170071434e00b90d291830d9c1b1835d06aa230467352d39a661e4469541278b7a049a968cd790f2235d2967d0ef08c94b3642190b702d94b2e47b85e4a38b1f5c0b64c3d90122db68f580ca96bb47141a54a9b95361f143e187bf16da190c5b940818f8a)))) (q (q (ReplayFast.packedGroup 6 0x199c0df866507f603442d985ab06ce0d8c1ae835502ce14ec65b82dd19ce475409e8c81165e330a4f0c0d9157527763e287c1148513665b284d890832c7c30b8b7c89b302041ae8367037a03442de85b307ea1efc2e287c5035e19941fd87c30f820d8c1aa884113ba360466f8c75003606c41df8b3f167a136445e49dd81020d741b381bd1606034404085bd0b660fd43e08673167d21062e287c50f7e06bc33283fb1082277466b8c6902a62e424eec08106ba0d9c0de80d10b7a16cc1fa87bf0b8a1f140d7866507f61f0c2e78d7b19b631bc00d81b1077e2cec59e88bd21ba2d440af8373071e4732420c08101a216f42d983f513ba210469949dd81020d741b381bd0f822c0c59f484181a202042de85b307ea2d042e287c50f7e06bc33283fb0e5a0eec45e90dd01020d741b381bd01a216f42d983f50f8a1f0c6658b0316762cf42ec815e8ce71d8c68e42a384f602d20d7c0d11a160a8c98a85cf1a4a0f741ae8367010206e42de80d10b660fbc0d7817b0f861f043e68b3f167a19cc66547b5a1ba0582339c6ad0d562f1a26dc15310820582151d1a9035d07c62878464835f1f143e18d21262a07c433881af0c0234620d7d315035e0f741c7931503e206bc30b8d21146e19c44f089dd01a2171c3e187c119a235640a985cf1aba2d0c2e18909114e212c1ba816308f61abc6aa8bf1070a11ba0d7cd21146e00240f88645262a19c433989e113ba03442e387c30f821efc3da85bd0b56285c51e8bd316be2c245f189d308620e1402d82a30e062f5c57286e109b615d40a1832519ba1c644a6895912e6311c3d081af14d5285e3e287c30c02348498a8a1703e316f406887c10f8a28dc98a80810b660fbc5ef83dd03e128f60688126946f27844ee93151a4203442e380810f8a1f0c2de85b307de07c451b85d30c0228f40348b0707ba2f745e8838517aa1b846954b078f8a1f0c3df8703070a0f745e84a3d871e16f406885b301020fbc2e387c30f7e0d9c1ae8613160e1c0c1c281b914792c1e30a86130b7a03442d9808107de2d045b18b071b122c746704b078b8e17143e087bf0eaa13fc3ad83ba946f348498a8a37160e1efc3e085c70b8a1d5427f81f10b7a03442d9808107de278498a83dd0f8a27443e84b0780d2173c0f885bd01a216cc04083ef13c2277498a8d210f8a1f0c58692d1160e2d8e06887910e5a33746b181530fa12c3603485cf0b7a03442d9808107de1f142d58a1d0a722c346bc83dd0e5a2f62586c5b301a216ac50e85390b8e1efc3e1870300d216f404083ef0f8a2c343968b079ace2f745838b630bba0dca586c7c517ce0e145864b2180420f0a3e8c7d10775278669080d101021f143e085bd0b660fbc4f08b411642190c5ef49e193c22d961ee93149643348498a85bd01a216cc04083ef16420fec4ee8389071e16f406885b301020fbc3e2837316c727448ce4b45a2e622624f0cd21262a034404087c50f8216f42d989e10012190c1f78c6117bd2d0e0688cd1165b054c23a92ea93c34c5469080d1010216f42d983ef13c22c863218b6893c30344668808102a64c543e287c313c235742e98601071e467c30c8b1d82a6242447f884b16a2058c358837493c3034466885bd0b6602041f7815307f64c543e287c30b9e35644f08619160e2f742ee919e93c3034466889dd02a61f0c3e088ff12722d4411586d708ea484c1ba49dd81a234845f4835d06ce02040dc80d10b7a16ac21593150f8a1f042d989dd168a2fb430b83ef17a527761ae8367010206e406885bd0b5610ac98a8d210b66278430c89dc93c30d741b38081037203442de85ab08564c5469087c50b662d0c30989dd87de28f2217c42f15ed26ae23d8374922f4b7c37448d9a1c2202e86890aa83e3342c068cb2103e2171c2e280810f8a1f043df85b90b56034496186650cce340c1fd880b1a3a23642658bdb070642e448089e1135618544ee40d181a2348226cc6ad09b123663e187bf0b7216ac61940d18f9a03423a9c0090f8a1f049708b6481a34c545bb81f1262a1d4c5b188d90b8a03446b486710c3a0f5c66a83d102a60fec5b088ff17024374327815f037e05ec0c1817519d903460f8931501a21d4c5b188d906ce0d8c1ae83550b9e35b43b1861f07ce318a46cc1f1122e42dc40888fd0f861efc2e38705049e1c0c24988d91a6e2d9c58e8bfb21da327c64280ab083e42bc08c81bf00c923660ab8b608ea72d8c06893150ea62cb4396861f11fa171c3df87c30e06124c1b3836306ba0d5446c8b61262242ca596c7c30f7e171c3818493165a2e8c5cf4bcb91fa18725cfc7c30f7e171c3818493173e187430f86710ec62f2a596d1ed16592f2e67785cf19e12e8e0aa8b04973f4a6c48d4b2d8b8e1efc3e187030926119c4398b8b21c11d4e040836706ba06e42e283d701a21cac0f883d116c64c543e2835d06aa2e7c309872f165a0b7c8f68bfb1016107c4608752973f17141eb83d309fe171c3df87c316c61c0c24987c113622c125b1c0d1262a2d8c5ce879107ce31c25cec0690c2600225b1c7c50f862e7c3c880090ec62e742e78cdb02a623fc86e8b5102be2d8c1b94b9d80d219c43e187c1173a335c0a988ff21ba2d440b18377045611d436b4b9f99ba054c5354b9d80d200243388c0c94d723fc95489151aea187c2e787631b0d) (q (ReplayFast.packedGroup 6 0x227246fd16d036922de14f86ad0e2d21062c483330e021eba41ec83d006200d450c483d94da00cc4fe480d83121794986816c8fc317bc2e547c58c46195c34647c38f1618243e0d1fb0f191efe264838c8dbb24c406346d189fa1ca2339c6bd0616172c304878a8b8314c491345bd8cfe19a22dcc55b0ac211c22d5c67f0c710dbe401881100ae4304055436b833209dc0bb4009801249d21b3c00924490d8e004924286bb002491e43558012487a169c00905a50b9e00488b685cb0024406426f80122392093c009230d034600485c0810300241b5406985ca0d3417340098102049c004860d0f821efc1b3836306ba0d540348d2b227209bc27f875905760f540688d031606107c0f18b4f21d2093c0bc8ce681a3049c004860d04de13fc040835d06aa1f043df875907aa0fec15d80d10d2a34941b1836722722fcc68980691a5616e42d58379093a132c1b788b107050dbe3e187c121a221cc10c84630d5e2ff2137c00901a21a54093860d17e62cc468940d18102049c004860d0f821efc1ae83550eaa1d5c29b82dc8103049c004860d01a244d2034c12700121834068914880134c1406887c50f8601a42fc838f120242e4093800906de172488383fb25864c0a034c12700120dbc2e4910707f64b0c6658d0302a6240485c86dd06fd0026690836f0b7a1a645c589090b86212c87d93150b7a09bc00480690f861f043388615010211d436b822b01a21f143e18d191996446c2fd408184de01a4004861506ba0d541b785bd0d320b7c3688d3301021efc1b381b908ca2ccc27f87e08b7b3494699826f00120204339426f810234741b792d30d3e2e2c3688d33108209bc2de8ab1107a170a420c36f25a61a4c5948d32907b124c94d479987ae1e5e1fd83d08b7b0dbc969869f04de1a4c6928d331562348436887c50f861f043df836706c60d741aa8709049e16f468c867113ce302448485c310ee43ec89c90ab0d5e11922dec7c301a21f141b383630bf6066c3e187c501a217ec96987bf0e120dbc349869f04de34946998ab11a420d741aa82df0da2020409387c106ce0d8c0b881b9171609342de8b6b078a43cc420864521ee3022137cd331a421e643cb835d06aa0dbc969869f05be1b4422e812701a21f143e187c106ce2edc32286430ce22d545d381df03c6059401e841f00b62b7413786ff02e20a145d685fb11bd09be3e087c317761b7c3df85b90b561c245c284cd0532026c137812d107a2212368c6d106de344c34e92d28da30dbc699808100121b44349869d1ada1d8c6b546d19a26020468e836f0d2e1b42420c7c50f8221045bd4b1d82ce2bc2586c0d91531287600b90e486df02041b78d1c91832d545ab872d16a51f863df8ab10e5e2d223a9c377114e24f21e4c6b708ca43ec49e436f86de2c3406885ca86df34cc1e487530ec61cb40348b9d0ce2185406887c50f861f046928d190da61b542fc847504560e3c1b78cca8ea734cc1e48ab10c82049c3e287c30f821efc1b3836306ba0d5400492d30e061c14249824f0ea619146358bb705be47b467388c1083e303c68147538c82002496980d10f8a1f0c3e0836706aa1d4c0ef85bd16de0fec33887e125c91d4e32080090ea64b4a3f0c7bf0f861c0c320836706c60d741aa81df19ce16f460283851a051d4e69983c9156203443e287c30f821efc1ae83550e0a47b412782df16aa2edc0b886710bf62d3c69c45bd98d61d4a1e4c0d1024e172c32080810f7e0d9c1ae87e125a601a400485bd037218541e447e18fc21f0c3df836706c60d741aa87030e0a47b4249824f2166339c6078d03143a2c1468947e18c8234cc3e187bf06ce0d8c1ae835505be2c743b1800925a644e4381870502ae2e5c3f0849302ae34cc09389090b861f7445990fb163e2ef429990b4963f093c249800901a21f143e1836706c60d741aa86710c8a190c68c85fb0bf205ec1c7816906fa339c6818171070a1d4a1e4c3c916912c7669280d10f861f045c44b0d824e182c6904b0986ea468c0b04b03824e182c96145b389fe4c62093c1270b651f363528472824f049c040836706ba06f498d8d0b18b2006c3e693150f8a2cec4d485bd1a162e341fd864316052c1e2be832523112c0e8848d2095cb11ec28b4a4394860dda55ec90111ee480a55cc9730f452a865508ae301ae2e82537c53501f927864f08a6e946f292455e80df157116ce2d98d3293bb25bc41b810c8b7b2e745a045b38f861f140688a370bf24c542de85b301020fbc1c78d0b0f820f744ee89d3233d290e0a9919c93bb03441b38d0b262a0f743b18d250b7a16cc04083ef16821cb439585ab06ba06e44ee90d50a7128f60aa8afc946f020468e8a37148628f2535c18902d5290e06890d51a4928de51b8a3d143a346461687c30f821d8c695870f13d6240487088f7120e179493680810f861f041b3835d0372332c0ac8b4c947b16cc39585ab0a72020451e8d1d010216f42d983f51a162d94040836706ba06ec4ee4a3da62e342a51bca3701a2435a51bcb351a31285e12e90aa8fa3229c1ba41679766035c55640d181a2059c68544d9803a4bf20d7c80300a5059e98a8c5907c20d542e287bf0f8a06bc33283fb0b8e13641ae836306ce1f043ab816705b644e43aa815709fe1f420b3c7bf0f8217142e3875705761d5427f87c5035e) (ReplayFast.packedGroup 6 0x15f4192814f147e054450f87b70b760d840a082a1052e0a9414e8aff17062ec45bc91df175e11148f2872722ba1b7c37d8ba90f4a2eac26b8d44a3cb17542fb867b173624d427388f8a3bf16fc1b285f3230147562da835b0e561e2c0a5814d00de2c343968a9317660bf456b857d064a054450f87b70b7e0d94320868d175e19140fd84451182053c51f8151143e052c56b814106ca0d4c0ef81e3007a04b45c1817115fe001415091cf80ea1f8c3ed412d813a0a5c8ef812c961b052c0a687330e5e2c72396c14b029a1cb456ecb0d15b9473613e869f044a1a7c13e86090f4e1c141598177239a1b1c2e551cd84fa1a7c3d38705224a13bc39486090bda172a8e1c69f045146a689c88b506fd467e66f80d0a32f0b3c113518987621154227863a98c744bc6315187828e050c24f80a68d570e548e744e189c21aac38b51798f5e28643d951678166162c09d515d85661b243944207840e020a89dc01d000544e60aa8002a2630a145ee512f871611241c6511b8d264c2a88cc30d03fa06da884c69b0c0a1d7a69ecd3d06f9441e695851122bd43fe1e9844707a943de30286950ef21d72879c8f71085435e2028b18a1ab16443d750b597ea14cc2e484729693111c35085b90d4248645a484709b1312f41c64d81890a12bc2364d6f8c160f52625c46522321cea446c317059a22340954025804a35a21e5c1b102bd009627f8d6f1b120f141e58c4b07f6052c0a791030926127c05b802498970fec8818493093e052c0a780b7189500961bc85bb0b7e0ea460f839700490f2e67f8d89078a0f2c65b8d80a1671e9c33250a78d32172a835c493016d36260a8814b00be36066c08c549b0f093404c4b6f829a052c1ad835316dd360600b8c7c9af7052c0a7828501692a761c7817b0bfd288e2df85b50b9617341fc402b82a2052c02f402582a205340158a23004a2a726bcc151029635d620f805e9adf35a468785331adb32cc00c8c5490f7052c0a7887a9ad71c7436a4d6998aa359e00d8d06905f1d8c90d410d821a04a441c882e8dbb031c8f591e886770cec19e86dd00d9358e2be83250255357617e87729ab31a641124d55a47e086a69ec5e1115534ee23a80988e9f1d3c3d849fd86c20d940cd402b82a20534014802b13f934e61cf8395186134de35182d10ead01662268058992b0abc64a4d338b8e1724183830b0c79332e1cf870f06ea332c2f24d2b8a22119a692c081059e0a2a690c22505fe08a268ec40111593466204839506fd344e0fd84450cf5135615284e90192479403a44d189aa169c2684d0b80860c840964d03855207fc8544cf5854a1c5a678c6a519ea08a4898832b027a12ec6784cf58d4a0cc45c2813d19e316142394cef8a221192676c5c919c305e40bb822504520ca40ff82af048a020266fc4f309d60e2a66ec4b70719336e385870509621ca266bc5a50b6210c266ac47b19a3118c87f8374913f0c2c44f4ccb914e2442661d163047532de20f83d0995f0e34334866b0c12210264fcbdf24ba1a3a348c69124ba460264ec389071a13b41d84c9784062d9c5ef8388992b0a9c0bb4c858c1a4522640c20302e90f961f288f898f3182c21183d098eb1fac0084c71893e118a637c4512561249e14081788d13112c3444807900e249a635c2ab02ed31a63c3878d0b4a15743d9875e98c70ec41c54c618672164409e4c598aba1e2a626c3330f6130ce227915d07f126264c089891349279e14982991379275608b809880b3080402c807e93730e541b949b5938e27a439789e6936711ec28e4649937226cc4da864913a926ce3228643136530b63b1870f13d51d462c187510f5d26e64ec89e90c8e26e2607c9d9134601144c14c0d866e2f3a604c7590ebe1a543c64c058b1a300e19987ae97fb19b4101918097f70e241c68b9d8afe2e725fcc45301052fce1ef837297e3162c9564bed91ea22f25f4c7630d6d2f9e973877297cb0e7c1b94be389d6134a5f0c06700212f7e22a868e97bb076c0bc4bd397a600425edc39720d5274626480b887ef111c21843f387ee16c41f949a997b227444d4861513a52f665ec86170c2626c25ecc9ad0c32279a5ebc15302ae3e925eac58d0f612f4e3fa88a890031fac4004bd1872e0dca5e7c58d25812f3615a80b4977b1c3c5ddcb630bc92ede25c8472975b16042c38472974f0e541ba4ba38a62486242cc11101f5064642c8190973f251c4874b9d89da0b9a5cbc40507852e46897846697170ab495f87290dea4c2a5c4c55b07e126260028988970b0cc4059858b027d079e198858f03ce10c409f844901660e2a42fc86710bd2df6102830101010a8e0a5814f05452dee0a98cc696ef127c8814b6f85be03ea5b5c6a508dd2da62b3878896cf112c32e82030d1d2d961ca85e306fe2d8e459891096bf11543444b578b1604e25aac0ab07062d3640c88b4969313ac5a1c58701a12d063d38702967f199c336913b02e92cf685c87ed216e0e04009816d092602fc12780b8967714c41e94b358d46089a599c32b0b0a03e409d4b318a260f0a372d0b721720e04372816c965f1a8c1124b2982aa09748e24b1f8c1a0f4a581c2ad24621ca437a914495631bec9184a6d89de1c9a50cc60923f524c6183830106ae0d34113828a8b4316642cf85a10e5e0c6494848e589821a74237489d856e))) (q (ReplayFast.packedGroup 6 0xa94274855323022aa42da835b0f161e3434a875f0c121c0668f8d170ce2346a2a9c14d15561eec2da835b0f161e34354814b14ba0c5c0a88a01028216fc1b285d514321c6c3468959155207ec623854f85da06e453842c18b5a0d4c3a0889322f103260a5814d14ba0c5c0a88a01118216fc3b082f101922aac15284e905821d642a785d50aa607d40f781fb14e229ec554865b24d1154e3b0875909d20a943dc814d02a228040a58a5d0b5a05041a98c471122256449b88670e321b7c3d98641155e447c55486590cb62a8c53d80450399153e3b082a509d20b043ac87b9029a054450085ad028216fc1b2835323022aa40fd8445188e25642a78719223e1b7c32087b28a9f25c40a685bf0ec201c40a585b50a9e1dc43ba870f0aa635f4550869b229e1d722a7c14d06ca16fc8c08aa90296184c1bd8aa089c3047c063437b8b7e16d41fc42c18f7205340a88a010296297403885ad028216fc1b283531afe0b043d7806f0afa0dec2ea9181155207ec338916886f7052c0a68a5d0afa1ee40a88a0102820dec55481fb088a311c44d89590ed61c6a1bdc14b029a29742be87b902a228040a085bf06ca1a3432087a312f225f44bf9173188e1c6c0f7876b14f623e432e843b15450b063dc814d02a22804038814b028216fc36f82c10baa1c644a6895912e6311c0fa81ef03f629c453d8aa924d2196c320879f00dd0b0636f80711afe1ee40a68151140216ec0a581410b7e16d41b291811aee2aa433881fb0bb218546238a6914e225fc4ac879f0e2e138445b806f0d522a9453f8c8d09221a7c114870110ad032617887b90ec2052c0a68a5d062e054450088c100e216ec1b081410b7e0d94064875900de35fc16091810e4e1ca46bb8aa90dbe1aa433881fb0f3e25dc4bf91b5188e1dcc14e854f14fe1b2455242c180e205340a88a011892001c0028a9f0bee29a2136c005189103263b085bb0b5a0d841a980c90f661ebc39286090d2a1d72064c14b029a2974460814f0df21bdc54280bb013a326a038c5ad029605341a9814f0e560dec3d7826d0df21bdc05d80710192230416080d7154e2a140518c9a8583052c0a780bb159a2bac0508c9a8193052c0a780bb0b6a0d6c395878b02a205040a685bf06ca2b5c50f8bb3152628fc5d58b830f72155c17e80a309ba15dc14b831d194a1d8c654871d23022ebc0fd8445113501c639585ad06a61ebc36f87b10b6a0d6c3c5814b0282053c28085110a160b041a08a2d0f7201c406c86e1162e2b5426e889911c6129a038c7b90296053c05d81510282053452889fb15022a4404e8297063a13742538ca511ce44443b491a711221fdc03880c88583052c0a6876484db0dec2da835b0e561e2c0a5814d04da0b043b2c0e501be1cc453142c18e5616b41a987af0dbe1ec40a8814d14620b043b286e101b227ec222843b152a19645464765868213a415285b506b61cac3c58a2d0f72142c2808151028205342df83650f4a23e42ea895723021c5c3b2889b0ece03644fd81fb15291d9e0a8814b140e07ec56c42c18b6a0d6c395878b145a0d042d683530f6219043d786df0ece0b02518c14b029a2b6c06c8a96945b052c0a68adc8ecf05440a686e101b20c844fd8a77088a196c54a46e182a2052c503844508762b6432c8ad28683052c0a6814f145a036451942c1867e0cf41a0850b0a02052c0a0814d0b7e0d9427487a511f217544ab893523021c5c3b1867915b2036454a426d8e5616b41a9837b0f6219043d786df0b6a0d6c3c58151029605042df8365029e09b48c08a3105822b5c50f8bb3147e2ec45d787b905fa0a9427481fb088a1b848d38c47023a031a160c1510296050416082c71182035c5778af114161d9c5764a3182a205040a6814f15262ab45558a0114622aa416082c70ecf1ee415284e903f6111462386e192b224dc38b87630cf109b639585ad06a60dec3d786df0f6216d41ad878b029605342ea86e105920b04163876704da255655580d715dd09b646086df02a205040a687bb054a13a438c894d12aa25648ee863f188e2d143d28d4701ae15ec2bb811f14022a8c553826d03de198c3808a749a8f19040a8814b1416344c0f78aed0cb62b025a2c64102a2052c55780d71416344c21d8aed0cb22b9a557c64102a205345008d1308762aa432c8aa28ecf16d41ad872b0f16052c0a68a35155a1d9c68d4a3581ae155c57848c1829605340a78a3501ae28c23d2c7bb054a13a45a287188dc319040a8814b028205340a78ad7143e2ecc5498a3f17621ee42ab82a509d21c644aa89570c7e344c5d78659174a15ec21d88f886f716d41ad872b0f1605440a5814d0b7e0d940a7806f0f6e2c343968ad7143e2ecc5498a3f0afa155c8ea837b03ea07ec0fc81ef155e2ebc57f88c124d246042f985f50cba2ec45cd8ba509d2001c221804525790dee0a68a930b6a0d6c395878b1766155c17e814b15ae15f4192814f147e054450f87b7028216fc1b291e50696311c4bf89590f4a1b7c8f68baf230217541bd8bb10be22e6c22184e711350dee0a68a930b6a0d6c395878b1766155c0a58ad70afa053c51f8151143e1edc5bd81410dc213a45d588f90e36110c21d876317360dec5d283851a8d47b60a08c47126e053c51f8151143e16ec1b084451a26226c2ea84e90e4e2ec28f2c14b15ae) (q (ReplayFast.packedGroup 6 0x19040a8814d01b227ec53b8043088a07ec3de80e30ae60d045bd814109d20b0447c87f710d624d441c81cf0cf6342c2ec809d23890b060a6835b0b6a152454c82fb0f1506e606480d9029a036c2d683530371059e06d80c901b216b40a6835302ce06e63d987b10dbe0b0451881b90a922a6417dc74102d106e6064834109d20a940a8814d01b227ec22281fb0f7a036c2b9814106b616d41b2889b11f2255c38b86a90f1a06e417d42c18b5a0d4c3d98151029a03644fd844503f61ef42b9834106c2052c0a0835b0b6a0d940a786f90dee2a0405d8a91013a0a5c65284dd194e19c4650871d0f1a32a49308a2c82cf05440a680d913f611143de85730682050432086610cc62a34022816902ce28c437c86f715022a4404e84dd09c9059e274816682d305341ad85b50a92151454c8a8f0d761e320b3c151029a27ec22281fb0f7a16ec0a085bf11f21fdc49a88cf0cf610342ea85d706f20ebc54440db82a2053406480d913f6038c1a0807116f6052c19f832502420474190831d00de29dc54085790df22a54518844509aa00148728a6710aa1f140b8816910ce33cc33087a7140103260a5814d01922b5c1608baf01b60c94190806f0af22d4a06dc14d01922a4c0a58ad70b7e0d941608baf0d1a46043e0816705fa155c320814f147e036c5d884e9054a13840a88a1f00e205042bd806f0afa1e8c4be897f11f2311c21d81ef174a19745a9457b8b7e0d943468151143e052c56b81410af219645a98ba503de15ec21d889a8f830d6c2da87c28583053c0648a3f01b62ec427482a509c205345498151143e052c56b814106b616d41b281fb088a1b740b3878b0f1a0b0409182f9153d0b060a78a3f02a2287c0a58ad7029a0c94090811d06420c7403784d516a62e0c16080051a062bfa091c123088a07ec44d834b0212259c8eb894f0236031a091c1fb02451b760fd84e9054a0bf43e081238246047c36e48bba3ae031a3e0c2fd0aae11140fd84e9054a226c08e810a81b71384064814f147e05345498151143e052c56b80710b760d840a0835b0b6a253406d82a1052e0a7457f8b8316f2477c37c8baf00de11142be87c10f1a1c9444e81670dbe2e6c2ab84e7160d1f060a78a3f029a2a4c0a58ad702821aa436486c31752059c2a884e317cd1386064814b15ae01c40a6835b0b7e16d41b287bd0f6e1ee460c8baf00de059c3a087c12301036e0648a85129a036c0a78a3f029a2a4c0a88a1f02962b5c03885bb06c205041ad85b506ca0d2c8bf91d70ed646d45cd84e115fe001445d8ba914f61e3439481670be2155c4118baf0c2a2a7e0de8b2a89c30324542894d01b6054450f807123be13842228bae950b052c56b814d064a0c7403786f9170525360a680c91526052c56b835b0b6a0bd417e8b79129a059a270c14f147e05345498151143e052c56b85bb02820d2c8bf91d7236a1dac5cd889d14f62ea42a884e309c2226a3b5d1d709ce1daa53dc6a90d82059c2ab877281b7054450f81f903f62bfc8ef8bae819301c40a8814b0282053446080c901ae0bbc50580db0b2a167c2cc84e309ba139c2748ae915d62b8457787a50dee01bc42b8a75188e07e40fd8ab70f3e2bb253ac5bb02960a8414e8ab7158e1b2444e48578b760d840a5897f12e21e8436f87250d521b0442b46f78b7616b41b083530dee29c639391790e491e960a5814d06260c6456687698df201ba06dc14b0192035c0a88a0b05de23040a680db156e00140fc82a10ed201bc5388aed088a2a1c0a5814d06b60d9401787a48aa70a842a94a7182a2052c50581410b7e0d9434686590af22b9c0318ac10876291418a8c13239d1da646082a102a2052c06b8a0b05de05043db83190aa5036e0a580c901ae054450588c100e205040a6835b0b6a1da406d833d052e0a9414e8acd15de2b1c8ef8aed088a1be4037879b0dbe1bec57585750f4225f447c8a35129b1b0c3c6479b8296053406b86f900de0544505844505de16ec1b0814111021c9c9188a3515e21d642ea86a91b161dcc4b6896f0c7e23e43cd8d128df316ec2d6836106a61be439391792461036e06480d7029601c40a680db062a0c4c18c8ac1159a01bc0b887c510ce19844a68a018b5a0d841a987af05121a8c3ae494d8f4e34ba433c36506a6077a3e2c17106c20d6c2da83650f161e34160819c8af316fc1b2865b0d19036e06480d70ed205440a58a0b00e205040a6835b0b7e16d41b280db03ea07bc0fd8a3715822bb43e2868d0f3e190432e865b15c22b9c0378c09088615e43c587a3146a351242bc77315e1036e06480d7029623040a88a0b02821da417791e923d60d2c3b5883701b62dec08792108f4b06e451b479f8b7e0d942fa91808ed7001c065476982961ef43dd8aed23be2bba2a7c49f08cd03260a6835b0b6a053c0648aad0f1a153c3b2c6c30d8202622a9c00503f22d722a7c5b506b605340648aad0f1a052c52e8317118216fc1b28aab054a13a42a9918115521d942a7814d02a228040fd84e9054a1eec354814b14ba16b40a08353188e22444ac88670e3633d42eb85d90dbe2a7c53487b30ed61da4021804514f62f3c55147698c82052c0a68a5d028204b40e68a850ed229ea3b5c14d029629742dd85bf0af615dc55190a5154d1da61b0836521511d960a683650b7e032455688c11556) (ReplayFast.packedGroup 6 0x52c0a68b1c8f3f0c643d04773a1c605b23b6c0d714fd1cc60a5814d12a91c46329814b029a2e0c56480d915011c0611887d908c51b3e47a86b68cf7052c0a780b68ce71814318914c8cc31734302867f2286191439f86348ca7052c0a680ff19651916301867f0ccd185634e91288bd7180c8a145a1884635ba2bdc1fb0cf113963c886ee80e3052c0a680ff00e232ca136c5cf0e3a17e20ddc5cf0e3a17ea0b3c91f0c9903765c883c081b7060c5ad40c981921cc43978af281932b7c56b40718b760d840a8814b028205341ad85b5029e01c406480db01ca037c51589f501ba297c3de81fb088a059c0dd864109ca01bc13683190f161e8c531897712f625cc2a482f1236a18fc3fb87730cf613a435485d50e522982272c1bb0c82059c0a680c901b603940a8814b01be27d406e8a5f088a1ef40a0835b0b6a13842728d13126a23e42a4854514c629643c5878d0e821aea272c0c901b6039406f84e10376059c0a68151029627d406e8a5f088a07ec3de814f145601c42dd836102820d6c2da83650baa139436f87a70f1635fc531854905e2185444b889911f228dc8da91730ee61aa43948a61054a176445b834b148e29341898c8d149e09f40ce44e58baa05340a585bb06c21c9c53085d709ca294a2bccb6d113113962dd85bf076106ee0b3814d0192036c07281510296037c4fa80dd14be11140fd87bd029e28ac03885bb06c20d6c2df85b503761e34531854905e213940378759063235fc6c286130c8619c452a8a571aee15e426e84e709d2296c5298a610e4a17ac37983ef078e172a2bcc14b029e053451585bb02821fdc44d8973052e0a943d08a4f14c21b7c91844e5829a032406d80e50296037c2da835b0f1a298c178854902ce05444fa80dd14be11143de80710b5a05042df83530f661ec4270869b0eba225c30691b50eea184c1fa8a5489c305340a5814f145613742748a5b0dee29820ddc167029a032406d80e502a2052c06f89f501ba297c22281fb0f7a053c515807102821aa40dd8a630a920bc43b9896f11f2138c26e84e914b2296c53086c90dee2934037829d0b4106ee3548167029a032406d80e502a2052c06f89f501ba297c22287bd029e28ac0a081bb0d861b3c5308a59054a13a42a2889922e61c6c2ea8700837716d41ad878b02ce053406480db01ca05440a580df13ea037452f81fb0f7a053c5158071028216fc1b28353149a0bac14e84e100de302418c860d0696311c4b3897f0f46191452581e3007a253c1fa81bb14aa00cc51b44e1829a16d41ad878b029e1d0435d809882cf032406d80e5029a052c06f814f0b5a0d6c2da83530ada15c428485070ade296c0378a5702ce1ecc3d886fd037218342e5875d0f1a1b2c366809882cf053406480db01be03940a5835b0b6a059c17882eb14c629343c681698d9a19ca0b3c0db0192039406f814b029a15c4037856f14ae198c52583150c82053c515856d14b61bdc53082a502a227d406e8a5f088a07ec2dd81410b7e447c2ea85d7214a294a06ec0c901b6037c072814b029a16fc1b2868d01ba15c42b7806f0cb2295a06ec0c901b6039406f816901ba052c0a685bf06ca1a348c087c114c60bc42a487b902a227d40a78a2b00e216ec1b0814111f2168c4b791a70ee61aa40b38a53000e1384530872518921e9c3ac44e18296053c0a68a2b054a032a0b3c169029605340a889f5029e28ac0b3879f14c2291c1528005019505a60a5814f029a28ac27384e914a6059c53040dd81b6052c06480e501be05342df83650d1a46043e08a6305e21ee4320815113ea053c51580710282165c21d844314ae294c0b4865d02ce01bc5258a61063207bc152916881b7052c06d80c9029a294406e840d96f62ce217dd1a701950b060a58385083a2b3c2eb8d56837316b42df842b097a354a0b4c5bf06ca196434641678b7e0d942f8918081b703240a6835b0b6a053c06d878d02ce1d945184167829a032406c8169152a15cc0a5816700de1edc2da835b01b61e34354878b181218341a082a509d20b040dc8700858305440a689fb152a11140a085bf0b6a175438d895711f2151c1f78a8a81b706e40a8814d019203644fd8169152a11140fd814b02ce01bc3db80db0ae60d040388141145a1d642a48d7f1b0a19c46bb82c114620a94274889b11f21db44ab871a858305440a689fb1892001c0028a890bee299a0dcc151029a032406c89fb02d22a5422281fb0296059c03787b701b615cc1a080710b760d840a0835b0b6a19043d1897b12fa18fc33d85d504da1e2c516854911f213a451881b90e5109b61ad85b50c1230220dcc6a912ee46d44be8141029a15243b988f905ee138c53e86c9151d05a60a5814d02ce01bc3db80db02a2032406c89fb0ae60d0403885bf06ca1a348c086410baa1f043d18a2d0eb225e44be897f0a9235fc8b981691462477c1368a6682d305440a689fb02820a94274871b11f21db421d8c47151a07bc32e8a7682cf036c0a8814d019203644fd857300e216ec1b0814b028216fc1b28167152a1a348c085790cb2194c3e08a77151a018c0b48a2d03de010c21d8c8919261ee43d38a19191e1c946458a310e221c4c5e1416781b6053406480d9068201c42dd85ad06c2052c1a9814f02ce06e41608a310df21bdc54080bb013a32b43d38a708583))))) (q (q (q (ReplayFast.packedGroup 6 0x164c01e814b0ca601b406b8151141601c430885ad029a16fc1a9864108162b9c21884330766181c1c28aeb0aea01bc3d887b30d361d743398ae300620fa2083c14100da0bbc8bf80d5188e25c43ed863f0fc605440a5865301ae282c03886110b5a05341a9810900e6164c0178031146e2a84319862f0f8221ac3ba857b0e56032432087b081ab05440a5865300da035c50582ef00e218440a6843f088a2a84435862f146e00bc46f406d8ca601c41b08151029605040a685bf06ca0d4c0a78ad7147e287c06a806d023e057439887bb09d2041c2e890f70f8a01bc192857d02462ebc19d85d50d1e1904301811d174a2d9c5a9911b0b9607bc02186990fb604b44348711039e0594144411d8282194c0a58ad702a2287c0a78a3f02ba1cc43dd84e9023e03540a68071020e174487b87c500de0c940918baf0afa01b4308843b008a04240fa8b2b0c5a1f042ab88f912de1dda084c7db11361f8c0848072820f053c51f815d0e6213a43dd811f01aa054450f814b15ae194c0388141029a0d6c2da8107175e1b740fd844502462ecc1928121023a0c8418e878900de13545a987110c0a1cfc002800715fe2e6c3f08d02820f052c56b865300e216b40a685bf06ca0d4c0838325064201bc5a9865b0d1e0d163d887b306871a6c8a24107829e28fc0ae873109d2047c03680d502a2287c03881410b7e0d9419d85d50d1e041c1a18b2b005e31b2083c14f147e057439884e90f7601b406a8151143e052c56b865300e218440a0814d03ea07bc5958b53020e18bc32d87c1174201bc2ab8777087e15f4973433b8f761844486871b176625643168c4703ea2caa0aec11f00da03540a88a1f029e28fc32980710c2216ec1b08141150a057460b87290baa219c5d788ef15fe0014620415d8ca62a1408f806d01aa054450f814f147e052c56b80710c2205040a685d121ee1f1403787b702ba2ebc0fd8123188e1664271897117521ddc3608bb282bb052c0a6865300e2174487b87c50fb201ba08fc06d01aa054450f814f147e052c56b865300e218440a0814d06920a5c152829d0e221cc45bc86f900de15f408f86c30d921f045d4855709c61ddc3e4896f005e00c447c8b2b154211143178bae823f053c51f82a50e620a5c38882a115fe0d1c03885bb06c20d6c2da88ef16062ebc3c4815d0f8101b60a78a3f00e216ec1ad85b50d52047c5d9878900da0a5c152871116061cc2036c151143e01b459581f501aa053c51f865302820cec2cf859909d20da43988837150a0d2a19dc07106b616d4354811f17661e243028151143e01b4595802f03ea053c51f85bb0b7e24945cd833b0b3615445438ba9000a2bfc1d884910d421f8219dc151143e053c51f806d165624945cd802f03ea1aa406a814b15ae194c2dd814106d235c44198837000a47ac57f80c7113a047439887bb0695047e0a88a1f00da2cac01781f5029e28fc0a58ad70ca6155c08f873109d20a94485811d0675047e3548151143e01b459581f502ba2ebc3dc80d5029e28fc32985bb06c205043948a8511de17c457f8b9b05421dac1a5406d8d5203540a88a1f029e28fc0a58ad70ca601c42dd8361020e1f043dc855706860d1c0fc81fb15fe2ebc477862f0e622e84274843f006201b44998833023e47ac0634343820e1f042ab8151143e052c56b80710c2216b42df815d175e18bc5d0843f00620d0c3f188cb00e60fa401e8043008a0ecc5a98ba50cba10c21a1c151143e01c408387c102ba2ebc3178ba101aa20d4087415d8aae1ee406a8151143e053c51f814b15ae194c03886110b760d840a0814d0dba11143988729150a17546608935126e18fc4b38c4711320a5c57f8711113a1be45cd806f09ce15f4478410781aa054450f80710c5a18cc5d78ba100621554083883500d9041e0a88a1f088a07ec03886110b5a16fc3f188cb0c7e253c1f48679007a10141d9864108622e9206ac65302962b5c06a8151143e053c51f807106c20d6c2da836506860d1417c810705ea0bf45958b79176618b43128baf0d7a0014003815d15fe2e6c3548c8d0f12069435187e08d7b054450f8445029e28fc03886110b7601dc543896709c613a449a8ba90e6219f42ea915c82bb2cac038862516f2054450f814f147e2dec1b08365000a001c57f8b9b21ca21240d2815d0fc21af466c486783f611142ce47c58b5a0d4c3d887af0d264c1a3b8c445127633023b7c43f0062225c46483e88ecb194c178807121ee1aa4308814b029a053c3e2806f0eca052c0a68a51064a15cc0a889fb068216ec1b08a2d0e5a15243b7896512da25cc31f87a10f461b7c32087270baa330454a85f310ce299a178c07121ee1aa432986110b760d840a8814b029a053c06f80e513ea28ac3e2806f0e6615c418c88b714c60bc43b8896512da25cc31f87a10f461b7c32087270baa330452f85f310ce291a45bc14f029a1d92435c14b029a2aa406b8aec8fef052c0a686530b5a0d4c3d7806f0b760d8439388c100e2054433f85f30be221ac3fb800500162892435c14b029a29a406b8ab68fb31f644354899800a0a8403b8107188d21ae2dd83610e4e054450f814f147e01c433f85f315fe219e00287f7989231143c88c3e8fb316fc1b286930e3a4c1c34747c58b5a0d4c3d887af0f87180c88d47318ca61cc45d847c18ca6) (q (ReplayFast.packedGroup 6 0x15b45698ad500ee02ec56c80c50f661ec40dc86fd0c0a1d743398b1e818b052c0a88a07054a16ec2df8641058215ec49a876b075e2b3a05dc5bf06ca19643474077829615b456a85970c2216b41a985d500ee19f456c867f0f661ec437e914480ef17540a5856f15a6142c0a68a510a960d0415284e90c2216b41ad85b506a624b449791b522e6208c38c8a2d0dbe1e243398bcf0cc21eca03ac06d0ca601c430885bb06c205440a58141029a053c03a80d90a96037c5038a3315b601dc05d889d0e5223bc56785d5018a2b6427387bd198224d43b588f9052e15c43b48710817701dc036865300ea03640a580df15b6152c0388611029a16fc1b286a90ba243dc3e288b700de28b42b8872d05fa1ddc4b2897301760cfc3b387a30be6190434740bb8d5201d4329806d01be03640a58adb116e28b417e854b00e218443bb896d0c7e25944b9814d0ba243dc3e2806f0e5a15c403b8151140e16ec1b080bb067a1e8436f87270baa17cc062867d15b102ee35480750ca601b406f80d902962b6c45b8a2d05fa152c03886110eee25c44b7814d0ba243dc3e2806f0f6e01dc0a08c4701760c7c38840bb8f6e17440a5814f1466054450385bb06c205041b283530ed6311c56783230bee2afc39381710d264c1c0ef407780da194c03a80d90296037c56d814f146605445038071029a2ad400280770ba243dc3e288b700de1cb462440778ca601b403a80df029e052c06c8a3302a2281c00281f915b601c430885bb06c205343928729018a035403b802f006228dc56886330c4e288c51686f10dea1bcc34d80c9162e02ec65640d58296054450383610b761ca406285d5029e28cc00281f9054220244b391eb126a19f456c85f1023e2b3a062c44508862b642f88ace80eb01b432980710c2216ec1b08151029a043c3b281070e52035408e834113f6031403a844508862a542f88a8880eb05440a689fb14ce00140fc812100e903160a8814d13f6299c00282a1029629441b085bb0e521754308803d02360114546812d152a330449a91d7018904b62d685bf0be219fc2198c1f024713241c5412182a205344fd8a67000a07e415083610b761ca42ea880912ce47ac49a867d152a17c4544811f89ce032a08ec3610b7601b43b287290baa041c36f865300e205440a5814d029e03944fa8a2b023a291c15081f9000a047c52f85f10cfe294c61f84e70886048442e8193024630f403a412382ca052c0a6836506a600f40e381e5149504860a68151029627d4221814f1456139c2d685bf12ce223c03a83a1007a0de4204843314ad047e0a5814f029a194c03680e5145605444fa800500e21844660892b126a25cc08f84e100de1ccc3cf411fa3ae0a8406540d58ca601b408783610b761d9439485d500e2184406a889d023e2dec0a8814b028205341a089fb14a22a5454480e30ae61ef42228cc109ce24d447c85470a8a241208fc3610b7601b43b287290baa194c038861116f605440a58141029a053c07380e513ea28ac52f8a530f7a111466084e70c7e000c454811d11e2151c91a411d80da194c0a5814d0ae215b403786f714b5043e0a5814d14620394530410780da16ec1b087650e49035603685bb06c2053406a8a970eca23ba06ac06d0ca616ec1b0814b029a039453082f111dd01b60a6806d1526194c0a58a5d16f603848728b7b0b8501b632980710c22052c03688c101ae041c08780d5067a0b1c3d2873109d204743e08a35104625ac8f580cb0ca601b406b814b02a2282c4608107021e035419e80710c220b1c08e8a350f82208c4b7876b15c225b431f831515820c4c5668005156e340c2ea85f5198221aa08ec65300da230406b8107021e03543d2873109d2052c0a6831900de0c545608313159a054450582ef00e218442d681410b7e04744358445023e28dc3198ae300621554090893512ce233447c807307d2100c01e83b315ce198c218412182a2052c505844506ca0d4c33e857b0bb2190455b817103bd047e222802f036a21948b68967125a01dc33e80050baa340c55b411d82960544505862b15c600c462a410f82a2052c329806d01ae282c03887bd0f7221ac578862b15c600c4608410782a2052c329806d01ae282c03885ad029a0d4c0fa81ef03f628dc560886b0c4618b4083865b0f621ecc084c69b0eb9041e0a8814b0ca601b406b8a0b03f621ac038814d03ea28dc3178ae30c5a28d43e082ef0c220324411896f106e043a06ac14b0ca601b406b82ef118205040a6835b0b6a03542ca859909ba138c27484e715d62ba43988ae10dee29d40378c4710ae1cac58686c10f1103560a5865300da035c46080710c22053406a8297054a0a745668731158e1be403781070f8228d43ac8b0d104625bc4b28973021215d457586fb0fee1e6c435410982a2052c329806d01ae282c0a088f9088a1e8443586df0fed041e03885bb06b616d444086c322121e2206ac1510296194c03680d714160bbc46080710c2216ec0a0814d0b7e1f6c623917f0696232c31f897122421dac57080d50aa6041c084889b146a1554550862b10d60ec42ea88668213194c03680d702962adc570815114160bbc03886110b7e0d942c981090cf221ac2fa868f023a1f043ba80c90cb2196c5228ae6823b05440a5865300da035c5058071029a18b41b48a368213) (ReplayFast.packedGroup 6 0xcd409d493b87aa0f4427f83d70a39235e46b8c70926b31a491d492fa4b2228a496c37512a22432495c39521ba2d44479815f1372249630b85e2921b127c1c0490b84e205e235fc6bf0ead23c62d285af099923be2c092b891c3008475448dd87ae290a46cc4bf0715233e1ea83d10afe156c29e48cd9d9611ec76348cb856213c489948c9873e063c58448c185fe050245bc7f31091227619481970101226613e8172911f05ec0b0488185c60502435c7630e7521a60b1861f108b23f4422486783063b62380c5c70e01217613f919890af49bc8778462908f0e5c5844837a5b20dda41ac8b5070120ce858837c904b16dc26945ed8b8e05dc0bc81970bda44dc3824823864e020240ec41b19b90b660bc82d902e9142e2858ed090170c9c3d147e18b8e1f82404c70f06d11db6404876d149a037c563476d81ca1db2404ca7d16f2036456247f7909606fc3f1d0f102c11f663a587d88fc312ac66f846e8fb30c143c440b1819a02c40bb87c982f207fc0d247c5831e332a3e0c3d521fe2d0a3d2c275179a05da3d1c32902f11e7e3d387548f37171c2e286650c521d523c2c58502711dde2e2868303a619a23bac7890c751dc642082d101011dbe25583a507151dae0b0880b108d1da619b87b08ecf15743c2442d885a16042c387cc8ecb1e3c382475191521cfe42588770de51cc611886f28e5b43745a888f502c20dd4388c5dd0d691c063d387048df3212443a86f38de6058237bc23108c61c0437ac8d121ba2d440b1861906ed1bce0bd928721551bc62e382850f4e07e40bb8705096a17b415b87288dc309ec11246dd84fa0892368c1530d93196448446c38e061b0662687068d7b12748d044b3874a12cc1c546798ab215841e9467387ba0eea329c1830ca5198632c88db12a5196e2378559233d196601080028ca7099c0b6926717ed18fe118926e8c6712bc242846e8c5f1074316c3d517f60f42315c7eb0c4f22ac1c04625817e004a311c4af08dd18861c185f387f646fc1ea45f1872a16f696383748b3f0dd44a883808b3714c414b8b4907a916662ac80d08a8f151c85543b7876e11922cbc231142d16560b086af0bc9164e0c1857b846205822bcc3dd148515c60a990e11212290c483884b0d6e18640b14555a27224222a9c39525d5154628690f48a8f093c38345438926093c38687068a8342ac285c2311dbd142643a84ff114e0f4c283c3d706ed138616485111841137629e800689ab08c4222c2c90a224b3a221cb9d07a910ee23d8ede881b236c677440389fe0f5c1e943e988f6118c46988d121722d441bb879907050ebe46b84648743055c46c436982ae353a1afc15723250d261938d24868f007c68e434582a6436a0b4c16924650d060a3882480db07d4036433f82ae44ea19ec15321c10cee0a990e48673007c8cd432585fa1f2217dc60922910bc6222857a8343155c6ae419f83420d7c0cf42c78c1242ca160c6030b790a5e3068b3a83f7008459841f98d3644920f7c69b168107961989166839f0ce486a41b985721b420c9c4ef15610576196875082831a94114412d8d4a089a090c56b11c1047e23d925f093a460a08ec4ff092611ca087c39f06e9042e33f85fa821310240e38b92820f150c2d285408193074c0bc40c589460e0205dc28502f101de34c86d880eb15743c440718b061ec2037c78d228a1e22036c0330369001e329806d000e039c206400780ea1eec036865300e205440a58141029a0d0427482a500ee174487b80bb01b2152c50387c500de15c4003806d02960534329807100ee174487b80bb01b21f14037857102a2281c2a58075068213a43dd861102820314018876f0a2631ca062c06d0ca602ec06c814b029a01c403b85d121ee1f14037857102a2281c2a5807506820a9427487bb0c222b4406280c902960544503814115b211142bc40d591ba2072062c14b159e054450384e90f7616ec2df8005156a03141d840bb80da194c0a5814d0176294203bc06d0ca601dc05dc0e3081901de03a865300da0d0415284e900e205440a5814d140e29442a58077156a001405d8107087e11145688ad9019318bc51b82f9005e35c205dc14b00ee2ad40a88a0700ea01b432980710b5a0d4c05d843f088a1b845688ad90f661ec4310862b021102ee1a0814b02a2281c002814d14a2152c15284e90f7618440a0835b0b6a0bec4b889370b46142c2b7882315a628b43c4873f01922b648a280ba81931764660407782960544503865300e205342df836500ee1d9c0fa81ef146e2afc3178ad1087e041c064865b0d1d01de036814b029a29442a58151140e01d43298341054a13a43dd80710c22050403b806f0ae2001c56780c501aa041c21f844508762b4456c8ad30c5e18ac5b38a37145a2afc17c877506464a3a083c65300da052c0a6806f01aa15c4528854b00ea0d0427487bb00e218442dd85ad06c205041ad85b506a6053c47c896f104628b43c4860522121d7c35186a10216026c14584cf162d03561ad85b50e561e2439640c58296054450381410baa17d406a4007800e110c2bc407780da052c0a68a510a96054450380750ca60d0427487bb00e218440a08077018a175406480d58ee22b62064c5ad06a619fc1a240c586c20d940d240778296194c036834100ea01c430885ad06a6165c28485070ade))) (q (ReplayFast.packedGroup 6 0x2c328a6c4a104c2055c3e9835f102a434405580e524f1451e3c186d6a2872de433f8d02a26f1a548a2512988f6307c5a1512782ae2ca4626890524220d7c0c2818705860af41ce91258936380a3ebc7d721d934763bc8d1d21ed2d5e5ab813908360e32890c47b20c9447e12f90eca223005c707436f82360dba887c53b000d442608d80f0a20311ec878c157075d43be43b8b42989b055c62650e385924172866c0212199436e0ab87cf0fa60d7c5b3c82921a22d9a866c50f2199238600f88e0a1af103c20d80d107da14941e950cd82ae000c1af88c7221d298e1158a630db12cee23d8b3a89ab11ec26a50c38e7e236a859c47b21e913761a985b506b60b8426e50b1803e435a801c50f200542a6966815ea14b4afc36c508b8f661d52422c84502bd422610c90ab05923cac12e8fee979322a44638bc8995b18246564ff79fee224a2d9c5b3079d2c3658691f2a10f007408d8d870fa52236250825f02a643a448485c321c20e8459c88190fba43ec4a3822f23e6478c23386ef0ae60124399888c9cd311d473449038ec2240a83fc51105922d7600e811b16ba1f4a6bbcc591aed41f642586f29fef1724763871d070a2bfe57f87029d8f1c7413685ff041a482a734c70d0db1380e23c84771135362e38691469b0f20540554d85a1c2360e4a384e496b3055c5ac4b5b88f62d6a6bfc60d07a935f638e87049aef159c1e74d718b6216a4227853d079d31862648c609917093c6454d5d8d26355e38e86d89aab1c743814d538d46449a6a7c5130781351e1d1868c9a8b183489a4bc987ba00845e44d25992a002268fc333050d2bce383870315e60e3268ec7551a270cb43d94d0b8ace0fe2681c42903b632bc5ee4cf58db61b4c1598a6c8c5f182c3174cf387ba00848f84cdd871e0e1a66cc761195133061648fb6996f1834656c6a10b9532a611586da994f0f5c65b416f84ba05ba652d0290b9a409a650d07f0b9a41f25fdc15303062fea649c5c709921c1a647c3370cc62f52630cc610e1532360a785b506b605341b085bb0922361a2edc3e70362176a645c2bb043532260aa890498e7006459c4c6d84ba45d202bc1c700ad313612e8d5498930e7c9084c3f871e30f623a8374983f212c43b8730983339ac2e68e68982f0f745e64c138042404a608d0190ba24072563cac70ba217348284c09873a0f8c1b94ba5974a40a25fecbfd0ba217348444bfda10e173c8454bfb8fae4bca5f5c427082e03425f3c4c3084e0e325e7c3dd02a649025e6c8a7118a2f265e48372973b11ec0a9823117392e0e0a98b82876f229c87d83b706ed24be49783769797054c59c4bc389862ece212838c976314dc1e94baf817e02625d5c10501312ea6115810508be026405f80a6974f053c1ad814d06c2361a5d2c5d120592e8612e8ff6973b1cb43e34b9b8032380a5c9c85502d92e461f380171209201e403917c9707000c5a14b798852076c8758a5d94ba01825b6c50f1b052d9e07880a304352d7641580f094e712845394b5b89420984539ca7317ed2d4e87d8948968b046c8af8464888735e42214b4391b622a459d4b41914e43ec59dd25106e92cc625091a096570ddc2018464963b09748764b17859240c2586c0e308cd2c267f285cf1fd52c1e08a8098960740b42e7902695ff1c1c579c33317a92bc61f38aea95df09842724aed874a12c41c54aeb8362434a221ccb7083e0e24221838c95d3008428790cc95cf0ab43944ae3865604ea570c18321852b7e80e85cf202d2b7624f8ae495b710048ec89448773127c59c85c3116643ec4a783b908cd2b668d5821495af296410d4ad5893e254a569c47b23412b4605180f0959f0e544864acd872a28aa564cfaf0ba23eca563d04d0b9e4162562d0410b9a410a560d0370b9a40d23e5c7cb12192afe7d685cf1f6525a6010850f12d207c623d81f08ffb1ff44244ab7a06a2ad62e7903a9503046c5404ab197d60312557c58f02752ab61fd924c955717347254aa987ce06c401d4aa78f4e1d7a52dca5b0e152a9623d8c709547006400148d782ae235a550c39512e52a7e1f3801924212a6608d8a52952f0f9c4dc4a9588f62e9a549c01921c92a467f381b11c652a3e2cb8a8da1c6292a545c80300a12a2643a8218950f128c1308b54950b3ddc2e68f789503128c0554a7f8a6e0f5253ed19d137129ee2e3871f0e0529de12e8a75830229c6966816094d3007459c479787ae1e5c1bf4a67872a22d4454837f0f3226e2531c70d0bc929860df91e29497060c5254a5f82f20aa40ba4a5d8416280252dc78f0ca129668f0886e94a70b248834a5187a6293e1ca8a28949709740b64a4589fe308251fc27702f128de04c8a3584560582518c8b511b61882516c25f015928ae24f9101121928961cb83951bb5287e1cb92c4942f11ec1188570941711ec5214a07a58e2f42500c17502f20aa40d24595831e165237bc47b0ded27ee1cf818f0521176e2e18b6111fe229c47e90dd06e618742ed815e908b211430e497f91a63084408897b81c202aa4bcc28502ed258e43b8962924b448c49283728cc3127c3304977872e25ce23d892c92e30e5c1bf496f88f60eba4b6c3951a790ebe2878021075d25ae2d285b1085525965e588a292b3144487a49558ba2173c2e287a717fa0b1a4a7c49f07051f563ea810e929b) (q (ReplayFast.packedGroup 6 0x1a6c2e5903b0e3a150423a8f330e821d1c3be877b0e921c0c382800709860a0c06880810d0e0e8c13645419686055c284caa31c8d11162ea84450b9e40ec23d82310a1221d443688a721ba23d41bb816324e2186456044458d3611145a1847508f640ec6ab822b1fc20974855886d21ba05840c08dd6888b21dc222903b0a13165c7f0444582ae44ec43b881915da3f846838ed504ba000c10d90ab01c208ac0558d570926123c5f5838c887702840519022879311ec11886b508c6150c85540e58e3a07ba051c5d50c1a028c64285cf01ca110c2f6824f0792142422243c98c1a110c1e48b4308f61834221815708750f260ab887722761502072c0a3190a03941e4450988f62afa1e4c5cf1f6611ec1e4444582ae2d0c89d8eae8793183422183c888772b1c76f8e5115e23782072c0a3190a173c306844301ca11ec0ab8a6918e6381a1e4c157168644ec5518e0081cb055c5a18877227603942cb8ec081cb055c5518e50814718348fd85d5190a17346b280a281bf08b470140a381462c0c7d3809b01be055c6528ed31722391206fc2310c1a1a6c8f0843b01be0f2465240df8576183406984ff01ca037c1ea83d30eba10842b38cab027648cc1878a4c879308c423286f5079110ee11892cf0a1233ea076c8db11522caa051d02d1fbe055c7d3859710ea2a4c72240a18146028481f860b112640c4076847b20cd03b622e80d30c1621c40ab80ed24aa236a076c41d08ca13fc6b740a38142144416480a30b9e03b421d86fd0dfe11ec68f40ed8b9a173c2e285d501da10744668389071a17bc2498ec681db0b24288888901da359467740a38592144405080a31206111423a8962888b1c7434982c90a2233bc22288d511b608ac88b88771ad6086c3b0824f0eca1ce2481c43b0dfa1bfc467c47b20751bfe1648cef1206236c43b821b049e2f7476a46fd85921bf423d8fff04ba13846268493003a306c77846fd919e10a460d838909260e3c66840a38c1620c430580a3083a24cc2e58389071a1bfc37e81770bea1992499c45d01a6182c438893308f628cc12e8fea9467107485f84e092670b24677890311b621dc10d825d1d81233622e80d310e22332467c2c919de240c46d88770436097475684d51d95028e051888991120b24677890311b621dc10d824f17ba3acc26a8eec81db026c46a88db222e21dc10d825d174221ac7fc40a385922d1412e821b10ea43ec4448cee8143028407685cd0b9e028c84d8fcb142e4252051c5cd0b9e1714069815708ba028c4388a691dc521c620f88cf24b1028e8478fc3142e4232050c0ed0baa0284051847b156d028e0518b5888773ef426a908081430b2428885cf0b8a1754069809b04222a646bb844315da0dac5ab913300d224cc21d801d0236294c0788a3310520284438821a9aef24cc6b2c47b16052a6616492d7168a110c466c2c925ae144422e893324d22334249801d15312d167cd84d51ff1240e1648511003a2d12076c0ed08ea11ec48190891aee359484d86930e3a20c46ab8f3306d646d418582830102065c0ba8203037535de81890670d2620c46ab8f330c0e0c2c7fb8d770f15422681f80d308ba40c483386931aae3ccc115830b24c23b8c00e809b02ae1f4c8689088a4c3107c6bc925917ce0e2457688cf0746181c6bb80d0920703b423d84750a220b2448189632075347e739801921b5258e3498d571e6608ac3b0821912c61cea481c47b16b2124c481925915e60b2428892611dbd240e68f8b5909260b24288847b08ea055c93a8b5d12063bb293ac47523c22224349871d1062355c79987030c0e0c2c3d885a50f15347e16492d70a2211d404d821116b2124c93486930e3a355c3838703054e347a934c47b08ba3fe492c88cd24c3007486d5259883e0e324acc41f071103b692c80ed014640fa076c0a30926055c818838d1686107c92a40a38936125c0ab8511059233bc2228c4b11aa234446d87b905ee20a45a888770436028c55180ec9267055c4ac40ed81da155c1bb8375087a24ca92cc1572341495689d8ee2a4a308c481d4ec7a50e1382361c71d04da3b1c2ff820d07121a342d485b7099a1b0a6b5c6931ad5456e3bc915aa48719fc2fc479791661e5a5d8c60d176129fe3068a7ea47f170c1db8b38a40f1d5c4a09206911f08ac447523da0462db48144a51872a2b3c51588ab09fe2d4452852358cc240d2913c81501ca02aa912c49f04c245344bf80e701c6296493c497f893e25fc233521f8f320dda90cc4750db5222623d902c859b22241665213872a060c056520b8e1a17fa8f8c603203547b67d791e58c0e3ea28f0c28303ae05e28efd0290c0e408a8ecd02323ab006c72251cf8286051c05251c58f6e1ee439b51b58b92461e0bc87050e0e16243b44257893e361459889170b861aac28a825708f611e423b87bb0e3622cc40b850512ae0e048c3839111f1307e60f88daa33717fc106868ca327127423151838042143c1af517d8c0e224a8bcc1db0581240e4818f338d261c743694ba197423cca66cd0d112c2086466c873aa207127c28683ff220510d61ff8434961b2c3487251758f221cd28b9c50f164145a68768ea880ff082c03f51678b121eaa86bc60721ad2bce349871d15e5457e28788db118e4954590515d88ae0ec28a7c67f0bf92c36250881721f6) (ReplayFast.packedGroup 6 0x37e24992628197142421d80cb111218bc20e83d5004a2332065c25d02aa032c0c08afc819710ec0658ddf094210f422187da819714246ef825d02aa037c23b87db007a0c8409587b50ed605fc06547b5845a032a095c81521c1032e05480ab01960c5c40d8839025615cc582432184ba308410d832110da05fc11687b48fb709740aa8b231b490c8612e821b15f221bc0e28811015202ac0658573104204aa150c3a123423ed411584751ab9065624f825d0a1228c440c87dd10ee02a405591cf215e05b4855821b0542046419081ed05760bac6648f4f0fb6040c42d84ff032a0e5c51544e18fba1382056c397030202b24b7c15315d51506576854092c711246b847b9803e2b6a2cdc60d0b350c963dc83249267173c6b549038b9e3cca46bc69d0db9042e2e6810a91ab1e2c36b48cd87aa0f4427f83d702ae0d7c908849319b9223600b8ede9113223421ed027205e224c816434189fe040a06fc0ed19a2145c40c8877087a02a4855829d0681028628480df02ae02841ca8acf116a2a8c515850f1c8d028628480df0142055c91a450981be127c0ab86ab01be127c050850911b622a4695846720aa13fc30683d307ae213e5e88dda8a13055c5518e4a81d70fec1eb92c881bf037c07590cd0a111d9610686908e731a54302930a8a13055c2848908893744a481d43af820a2eba075c0df01420ebc24d80eb05760b248138157205e40c4250826116b6254c91e902d11a618143bc8695240d1bde3bc875488cb0f7c73843af88ca126c7d380eb059240c434d80a1204e008406f8157173a40b491e8909075e17443bc884b10ee11d465486f28937037c811446581be02840ab90230042143c07582c3057a3f7c8138d0119fa028c5949127075e460c14d818507b244920b7c15702dd03ae287802102ae460c3e78b670fa503865bf810e81bf037c23280e1093600748a68fb509360cfc5a180eb0937028422e80d30dee126a380c38f14511bde221841f24b218341c484ed0ded119623280e08dfb11ec7d9446588ba034c050846502ae29a424d46bf883a0e220d1c39f031e2f82075c157003a1f1c86e80eb049e05dc0bd81610426068a075c157003a1f4c868910b10221f3c41484750236421c05290ab08be02fc1158bab01d5126e37e849a8bdf00cc00844658886107c92c860d0e7103862f6849a81bf037c0708465092f00647194465a29a3fb2070c0df014203848298fb50357055c36140df8356037c7cc41ab8356037c05085ef0b8a110c24b84650d0e055c88590b709c33abc58e8fb0892f138424b8687803a3aba24bc25d02ae31340518b290fa60b2416182bd053606140c488151a5a34c4771834b0236421c8eb80a5092e032a2f7cc8501be17bc330c0191c5d17be6608c4c89c33b642f7905483573e9c06fc4e10b8a037c22181ab1d82151e00e849b82ae2ce2232c5c50886171c23241a382ae00743e990d1102a11d408d81a28357171422180a10355119620e87a7058e19b410181dd069e0cbc1948cdb0d7e1c020d5c1570d8629a476c40df9fbe13842e280a104ba10ec3308b031a0233f45d282c3057a292c0c18855109a214c59490a9102e229c87d90dd21a2039c0d58547181211940b0849b01bd138664280a10d0e13847f780a109c2034c22e85ef1d82107c92c8739871212c437bcd71076113860ab84e120aa1b0e4278a4a89c3097416485ef09c2086c249886f24b242dc5258ed88d0f028481882c91fbe198612e821b151a409a071c11b1d5d02860508157244a1984071903d01c6028491286c3088a1a1c37ac0191ca51a1e912849f02ae0d7c28886871bfd1b0e07180a1244a135683289771bc5038e05081570cc2038c3a080a101c6055c33086871bad038e050849f01c6173c2e684d512ee377437b8dbc89ab37841cb815720b22a7c72840e381420de42ea809b08ba321407186931126181c30586c3071e24b423a8f331aae0c2c3c585af0b620ea2071c0e304a73ecc4bb8dbc81c7094c4bb84d501c5094e6f0839720ce144451540e381c6127c23d8aa511ae236c7db82311a5a34c440c884b10ee05840b18547043207cc129825b057a2252071c49f04ba1bd44bf80e701c62b5a37ac25d093e055c3e9835f244e3132343c3970f95151e4bd821a81431bd425085470142026c22e87390d0e45348c187418032391a39cc15709420984843914d0dfb006470046f58a8e028437a86fc8dff13bc26746f58dea028404d854708ba11143438ee10bde41a237ac54701421bd419f91211685068e5ae81a31752086237ac0a10dea055c832896f20791bf6866903c8deb028404d854708ba3b84343c44324b2107c303838907460e9426785a50afe18661fc83ce8bdf055c83f45478a8e45342f6c0191c89151e050902e81c312840ab8b0d229a21d493c80e101ce150e40888d308cd111630691fa887711ec2cb887701d903868f980e1229902862a1843b0d36028438e85cf0042055c222454388761a6c05081570a8645141d7865908f62f2482c45438142055c4b7902c88770284866843a888b43c423a8d57045643942229182887702842878021220210ec87884752062173c1648962888b124c43a85468877423c16490da8147055c63640a18142028c222843a8a8348bc5e180d0888b3ea42229129156a1114894836b15da)))) (q (q (ReplayFast.packedGroup 6 0x14060a98fb717ae293409683271f6a3ec43d9879113da1c3c7d9848b00ed0bde2e281531f5a1d2430286090daa3ebc7d88fb30ce21c3c4eb868913c903a60a9815d1f4e2f5c526812d064e1a943708fb51f5a13dc5bd85cb0fc203a45ca8897010204945bc81d11f621ecc0ba820d0c922fac20b852106ba158c3aa412582a63d3c3f08f0716f6000475781370236266c4cf870f1f662b240928fb1100e19c40df8a8d1339049620a842506aa2d1406840e982a605747d38bd70d4a172c3708f07149a04b419382bb1f6a3eb427b80b116f63edc0748fa909c23d3c8cb834903d2140409281d302ea083433481e78cce10943d7412582a63abc7db8bd70d4a1b847838a4d025a0c9c7da8cc9198a02c47d887b30f2227b44df898d13b20a9438781e719ae3ecc4d185d1024a1e2c17b89ee8a03054c0ae8fa717ae293409683271f6a3eb45bc81d11f621ecc0ba8791041a27b44f4870f0ce22b22270c15303f6144c461882b12c22be439e8eaf0f222de47d840e982a63edc5eb87e11e0e2934127812d064e1a945bd84431d5e14047a7813705c6046c4cd899f01d2103c38784931f66138423740e982a63c1c0748813015514065eb87e10d4a2dec5fa8b2721ae103c2dc83f881d320a489581531d5e3c1c15d8bd70002465c1808f4f026e046c5cc8985132e267c4ca805101d2140414e870f005e24620aec15317ae1a943708f07149a093c09683271f6a3eb400084a302ba0e0c5f785f1115622bc38785c516a2085c7d98ac9072a4b1494585bd07ae3ea423a8b270b821b5c18282e282bb054c5eb86a50dc23c1c7da84a3149a093c09682bb1f5a2dec1fd868b0b8a23340ae8fb107fe3ea42cd83d51f6e13fc3c884e50e7a445c4a1415d97ae2934096832709ee2dec0ed90eb0cda19a40ae820d0ee21f32466c3fb02a63c1c2518bd7149a093c096832705763abc2008fa917ea3d3c09b811b1732267c27f870f1362122c7d9468b97ae1a940a985cb0d163abc20484011f62182c7d4468b97ae1a942e583fb149a04b419386e109ee2dec34581db21d6354c30188cd0cd6057442087cc919b0c9c1068349230216a422c88cc8d172f5c35285cb02a63ed47d68fb10f660ffc7d491e523da32dc3388fb70f2227a4345820d190117c65eb8a4d049e054c5f7870f1f6601dc23a85f08f671ecc47485890f99302604e89c4956b128c5eb815307360e0445588f30bca227638782471f6513de5eb82b184e22ad2058cbd7016209c41588a4c81632f5c35284f716f63024899827b0dc2050417f80b1113a05e25e4c329010102c65eb86a509ee44cc0588bd70d4a13dc8998bc90dc113de27884f708dd31ce0a0824318db202c0404c0997ae05dc13d8c0909ee44ca626c1fd02e930265eb817715fa2daa5f0c14106522ada5e4c08f08dd2f0e0a98faa975f0ca449346dd8d3e1b725d4c20b01052e86275856301a104e619880b902712e7618587889727087494a48eb8526084c11c489785a22cd228dc89711d6146a5bfc2010cd51c6e8db871a8ad715ac3c6428782ea0a1a5b3ca1d17252d6e097906a96b30e2c67e4b57843a26c404a8100968b121c4444b2b8e1e0e7c4064afd85562bf2411c2a710452c8e34c8ce089c31f3424384e092472bdc3c8892284e709cc11f8224961b07644934a2d893a28b2582c699044d2c0e13d817695fb13c48e84af9803a4422578caf11eba3d542868f5295e33f3428985111f892bae121822295b709e413d813a95af467c21949999332267c37189a2956f09e40b949918ec626424e9c9d3200a3d942898ffc93a7274c288850d1ec5274e8018f6c93631a9423847db8cf21f6a4c8c99113a600d44d84981808a190c4c049238e7a25844914ab5847e2932557c9a31336190c4ce4a9f84862f5a2a1c54301552a6626884cf09da0e22546c20d02e929a6198822894a70174557806092ff0bac4bf4a4d8d4a0892519c4590d1d045e2b5811685ef054c0ab82f70d5a330a514c24301010bbe06b82ef059525fe14d889092f709ec0b9419182a605540c848cd8276018a444c69708e1216e2e692428aa7054c2a948218b9a19fc31c8635061a158c3c447db89d61f023cfc6090f3d1f5e1cd92a48317062c0b047b58ab213ac2bf80d08d87256c7f3450980360f7c1e044e18b02034220ed19d12b50a861d1925d0bf108f60d88162832b055400b87d6830f071c80d412b8b9e429a065c1550196061c48485c30fba22cc5258acf0255061e0658a510145061623d80ec8147032c12e8155032a028c00187d3189a2ca40b782eb102a060c0c28187062a473c664917f01da459423d823c8357107c7d34195819605540ca86c31f4d0656065825d035636f4717839f2446005c42a8eaf114e06520d5c1ab0195095e20f8a7e832b329c1b940cb84ba0554065849f083a06542e2860b0c1a2b4c7d88fad1f6e3ecc12b82a0832b10740ca80ca883b032c24f825d02aa02b42aa8909120220643ee90b9015642bc1c18119037e01241fd80651b49032e065841d02573e9c305825d02aa242440c87dd09c242bc20f9259037e04aa20ec0cb083a10f67d38cc70c5d1076065841d1f4d10ee00b8e2e883b055422184e112110c8623d90ee819709740aa80cb0c16242440c87dd215e05b40df81811baa09746ef90ed1b4a496420f812b80ca) (q (ReplayFast.packedGroup 6 0x3e62000c15302aa00047cc4125872a167a058c3df125d0026352832b14d100164c3898b0dc62632000cbd717862dec27b80090002065c002808104f20bdc52640058002065c27b80b117ae001454f812d149a049c2428098800b054c00080051f4e065c0928f0717ae13847da84a3069a36f435281371c5e17ac7d7839722820f9c90a40058002065c27b80b117ae1a945bd81530ede00140408243025a293444b8e2f024e0c141808fb70132122c2448fb3026e17ac9178faf07f2264209bcbd716f613dc0408243149a13840a98136800b09e44058140800313dc5eb8b7b02a60ba4002808109c20b443b7817502ee000475781db026f3ec43d9815317ae13847da84f70162090c0968897024e0c147db80990f22122c4f789bf1f661c9435689ec80030b440ba81bf02ee2f5c5bd82e909ee00140408153024a1a9401e81e30bd63ebc121803d049e054c7838b7b01022f5c3528001025a225c8cb82bb060a3edc7a7813702360dbc4d088270ec62be47d9833989fe056a168c1531f4e0b441f7817485a3054c7d38bd716f60ba427b8005010213840928f0721d63abc168833889c309f446088d6824b2f5c35281250dc10ce60a98fb51f6e3abc5eb86a50bd63ebc7d3809b09460ce47d4860b02563ecc3b184e10ece14cc7a7813702362682270c60b17ae2dec3e687db13610ce60a9833907c238ba168cbd70d4a054c44b82d10c124734092830b0eba3ed478384ff0a62128c3dc8fa887df06fc5bd8bd705d213dc002808102a63ec40bb824f04f609f47838fb50f66128c1f78fb7112e0b4418587591a6e14c42e28fa909c20ffc3378bb887df1e4427289e31292250c4598b81070219341c7866f0c0217f42e791c0800b0b940a9817503a23abc0e98fb10402080c0fe835917ae0ba427b80b10d4a2dec127827b04fa3c1c7da87b3000a173c2e681911f5e26a42dc83ef1f4e14046de43ef8b9a173c3b787250c02113c1f7881d01a100160a98fb516f613842fe85fb1f4e13e43928dbd06ce3edc3c8898d134e00144c1450189462f5c0a985cd1f5e0e5c8a088ab11622d4440a837512b62a0423a8fa91e9e14cc4d844e1894617f42fd838f0e1a2ac2174c27917c10b9e2c187cc84df1f344d884eb0b0e134a0f4c9df13821b8c4f141918f0e1e342908563136100265e184f717ae1a9400481cb04fa235c0c882f683971c9c53681b389ea11ba0c8cbd702bb09f41724009978613dc5eb86a516f6002413e88d70e0a050417f832d05cd038e204865080132f0c27b8bd716f6038c004826f05ed04965eb827b05ed00260a98bc3024a3ebc0718fad03d20d440a98fb51992331427b80b117ae2dec172827b17263c1c0ae817503a6002410182011f621ecc33889c713d227944d689a513121e7438a82ed032105760f48153199233145eb81ff041a08146de889d02aa262c4e489b713ca26bc06083150ce20bb469a81ca824b054c7da8fad17ae1a9430881250c06172c564870f03661ddc0ae83ab08921f841d841b381c613dc0d98bd716f605dc137c279145106ce0a98fb51f5a18445eb86a5024a180c2e58ac90e1e190407184f716f6055417b827904f62e4c0b8808104de27244db82e9135e07ac18a81b310be072a17bc4f717ae2dec639412581c62f5c09281410f462f5c0a082ff09ee2dec173c08105cb05dc0ff817882bb054c4e6839f1b7904960a98fb101c608ac7da8fad09ee2f5c3528b7b04f209ec5c987b302ba0fec09282e701020b943b082f70f223edc302875f0a6a14c43bc84ff1e9e3ea47d98b2117da49b217bc9ed139e175c2ee82f713d10b960a98fb11f6a0b947db879113da273c2eb85dd136a0bde10689a685cf054c7d88fb517ae0c2c1228fb30e1e27b43c88fb705cb181491d412582a63eb4071815d17ae09e43d9827b17263ed427b86a516f604940408bdf06160c1c31d85b905ca1f34237858109e60b9a092c44902a63c1c5eb86a516f604940e88dbd02ea05ec55a8fa7070a109c32d87cc824b11240a98fb10c222f5c3528b7b024a3edc3c889ed0e1e2b242e5860719ae10c417285810f9904961fd8bd70d4a18143af85cb0a6a14ac2988125085505760a98bd704f609e43d98b931f6218447da84f70d4a2dec0ae87911f6e181491d875f0b960c2c31485350a562b24040864902761c3c0e88201155e275c4c08eae82bb2f5c0a9889d13d903a60e8817481c7054c7da8fad09ee2f5c3528b7b025a29343708327049e3c1c0ae8fa701d20fec1c4838d071e124c17b8b95112e3d3c0f2808107ea3ec43d980e30e723ecc3878bf713da24fc32188f30bbd0fd60e98175041a32ba071cbd702a63ec43d98b5f0c922abc0e880e285ef054c0ae8fa701d20fec1c6838917ae29347da8fad1f6e210417b8fb10a021e444f6870f1f662b242e8867116be27a217bcbd7149a054c0ae8fa701d20fec1c688410d4a1b84783812d1f6a3eb427b8b7b16f23abc5c282f70b9619b433281d306921a447a7861102362b24387899e85ef054c7db8bd7025a1a942e286031f5e0bdc18285f085ef054c36a8c2d1f6503a60a9815d1f4e2f5c35286e11e0e2934096832705763ed47d684f716f603a42e282f71f6e1404301860b1f5e3ea42708f4f232e0d240e9817516fa083465784150be226a42dc83f48be31e1c62c8b450f15) (ReplayFast.packedGroup 6 0x16b42da853b05b614e242fc2dd221d216e1748848800300045b3482f800228723ebc0010fad209e0008b12883b000420e46bd80021af2409c0011829201e0008ad2900b000491f47d580022a8a3e9c0011b091f3e0008a928aab00042aa455180021542364c0010d911f2e0008c488f8f00045b647b980022cc23d1c0012165145600085148f3f0004843479d80022e423cac00115c1176e00085da877300041dc478d800229f23c3c00121751dc600092f08ecf000489d475980021f2a3a4c0010fa9196600086588d570004355472f800220ba393c00124351c660008b38868f00041a34715800242c2389c00121e91b8e0008b188d17000455e468980024682217c001085d19de00089168cb70004587464980024aa22eec00112bd175e00092408b8700045c6459f80024722295c0012215140600087c689ef00043e744f180021f4a272c001121110de00090e087df000447f43e580022d821b7c0010b850c7600089008007000400142f78002201217ac00111590bbe204838285d3000487242d180022d7215bc39702a90ace34d879e84770004869422188f62f1a0ecc5bb029a16d40a7869904421a94976415786ca0d6c0db4155800248420a9c42303bd03060008904810f34e461c83971a8501de4438718800b1a7c1124001800a2f5c0a981551f32000413882b702ed0006002807702a63ed40aa8f9900022f5c1598fa7010e124c250838b1e0e33342fb8b02810f05540a98f9905663e9c00281d900ee3ed46648cc50e1a2f5c000845d010e1aa434c8b05044a1b841278f070dda252440b88a721f602ac054846708c604642b980bf09c6151423a80991b7a049c71780c102ae29b427784cf0b9e04ac0cb92010b12161c36d81751f621d240e882011f6e3abc3c88c0e82af054c0ab89bb071608ec1c7887f07ca0dca159c00503b201dc0a98fb5199233140aa8f990e1a2f5c000845d02ae0de424e80870d521a6411286e1049e3c1c26886ed17de26ec4a488b3102e43ec48680ab0152119c23184e7086e15cc14e854511f221fc11d408780ee00040a98fb323821c9427a808683b301dc0a98fb500022f5c15982471f66470439284f509f20e2c7d3849d010f11ec4ed407797ae2dec0a981550d3e09cc7cc827d0dba08a412182f702a62f5c0aa815d1f3100160a981551f32054c5eb8077000a1b747da800116f6021c7d98699160a0894370832704e23c1c25081d90b8a2afc56482d108ea1b5c3b083050102093c0a982e905de05ec0b8820d1b7a0e7c1b988a111ee250490186ef1f621e3c33342ef82a605d40e982031f6219c44d2861b0bba4b5448d42e982a607a2168c00102a6145c0f4c3e71c5d07660a98bd70d3200045bd86d90daa11d41828463010223445a88375071e07a42ff81d883d3054c0cb81d99b7a043c7d6408782a62f5c00286dd1f6a00045bd870f1f5a021c1128b2f044617242e38fb705760764783920d05ca2c0c0bc832901022df418282cf1e9e1444000815308f6147462583d70ec618f47d741d997ae001404382230576054c5978fb70dba3ed43878fad00022dec25082e502ee05e40cc832901020b3c7a78511162a1b8c0ec408782a62f5c00286dd1f6a1c3c7d6815317ae1b747da800104f63c1c250827904e2093c5bd8087010207660a98bd7112e3edc00084a108f6145c23188d311a225045a884e506ea3ec41c7885b1c5e0f9c7d740878002065c0ba82030c020e3c66a400580022f5c5bd8153047e090c1238fb3000a09e413d827d043e08740408f071f6a12843878fad032e48040ba81fd040617ec2e285cd1f5e31a423d8bd90a2d00165eb8243047e2dec04380050d3e08a4382832d02ba0202002c1531f6a054c783800109422f5c5bd82d105ca05e4040833703b245640f489991f623edc465879118120012043c15317ae091c7d98243047e2dec0ab815501360b441728179016a020419b81d9010e0c448ac832905ea3ec47db869f1f6a1c4c4cc8791138a272c4c9826905de08de445888280ef2f5c03b89bd047e090c11b82e886030e6c2f28b6307010bd61148351065245ac4bd42e982aa054c7cc8bd716f60b940bc8081066e07648ac832913da3ec47db82290f221a7c7da42d185ca05e419a8080846f2f5c4de8153048e3ecc0aa8f9900021174127827b04fa3c1c7da84a113be1bb4268894901e7229c87d8b3a80ef054c0aa8f9917ae08ac36e80770002054c7da80f3049e09ec78384a10dda252440b90fb0152118c09bc0bf1a7503ce5eb822b0dba054c7da8077131e0bd40ab8155165e088c4e18fb713ce05e411b832910f24774079809b04d21e5418e89ed21aa267a079cbd70dba05dc4e181531f6a000478384a113be03cc27882b5226503ce000845d1316026404e84eb24a6267a03bc22b17ae054c09b86dd1f6a01dc597822313860b9418182d102ee0d3c15a82e3131603cc05a899f013a3c1a03bcbd7045604dc36e81531f6a3324662800102ae093c13d8f0709421bb44a4893f102e43ec47980a90156119c231829d0ae611d427185451b7a11ec7d9823b00ee21fc55f8ac911f20e7c33b42d185a22f5c5bd827905d2020418789ea85a32f5c5bd82d085ef2f240bc42e980022f5c0a9827b024e3c1c4e48b3509423edc4ef872f108227b2168c223060631b209bc15302aa))) (q (q (ReplayFast.packedGroup 6 0x2ec46594045805600bc5d88cb318aa0064015802f0c1a0a5c1e883fb008a320c6bc8d3f000622d41bf839718690116017887905ba011424f8cfe808b00bc015860d07a613fc62a8019107900be62a88291966359c0a8802b005e00ce2b992a6805f0b740ab803102a200bc6b382e910ea0274015814d029e00cc0608475013208ac1238045215a33e20a8c157105200ac0a5814d07be0f9c65f8d5b01b229bc019c14b029a46446464031806600c2017c14d029e28bc0a8814f147200bc4f94035834e0362019c151029605340198a55005e2822019c1510296053401a803313e920a662a87d5118e0064015814b029a055c41480d91a0e346c66383df036227841e0482998aa1f3c4248019005605340a78829013208ac663816110fe30a40c78d1690ff053c0a6809904561e1c5d381b10d46451468d482998aa1f54454847506ee0f7c68340d98ba2456a015cc550056036443f47178a260b4206cc8290056036468383df1ad21c5c27f802b1a0e0f7c6b4865a8e2f26c42b9c475018103662d6814b029a16d429c80fc8057052c0a6802b01fa009438c402b905215cc6bc802b07f6220438b802501b20b741ad835305c633fc0a082f504fa128c694488186b60d4c171853c81b315cc01583fb196635e43ea88b501b233a41bf8397184903663e788550ae6220491480d8910320a41ad8353049e22022b9ccb30ae60b741ad835305c631f400384ff05a1220e250883c806305440a5814d157629240188a048e2f0d6c1a980070e2e0b8a2b9c829057614f4096822b0d4a001c01285ad029605341ad85b506ca03ec29f82470f1206dc6638c5518520ba43c388490362058468d818f0c0e15cc2f58d1681b3052c06c45738b7e0d942b9453d800e16b40a5814d0b6a03ec29e482986b60d4c16f814b029a03ec414487b87be11d449748799af231f2414c35b06a60b7c67c887f000e009427f82dd02a2052c6978cb305920b4463e8d7919fe017c17483fb09ee21d4414821b15a20bd242fc38f02a9211e2e893068bb3212c27245738c7a18ec2e6868e8a97052c0a6884701f90be60a5814d0a6603f216ec00b19350a8e34d870683bb08c43b541c387ba175a0cec01b12b9054e3f58500821b0074288883c808711d45b5400b98aa002c003835b06a61c5c16e82a306ca0d4c08681df0296053c02180b5049e02dc249836106b6339c441889d19fd04360a5804301b3054402e404da16e14aa021cc7d02ae002c04d836102a2052c0a6835b06ca0d4c02181dd0336339c6148cc70302019c50989f714062844507854b05f203642b981c30219010e0ce82a319f1002e0a8814b06ca0d4c42f82a30086054c42f80430bb221ec29886a50a660d4c1ad82e30452093c67f88e910f2002c60e80ad18ed002e2ec885f11d221e4021887b19fe1a94299835306b614c41718229049e00940a8814b029e0ba441a82f510aa42bc0b6804d008e30a400589f091d3217c1518ce490f3052c0a7906a8bb3053c0a5906b004a13fc41e8d0e8087217c0218879008910b643984368087341c43d815710be0a8c01284ff029616fc1b28353029e33fc474842d03ba31f4021906b0bb1010e0218c5491d30d4c1b0835b10be0a8c1b28ce710f633fc0a5814f016e02d4249824f113b05440a5805d113a017a45dd0b90639217e0ce8cf8908f14cc29b88e8907b2404233467b87ae05520a9c05f02a601720cec19d107a052c0a780b50cf611a41278025029a0264115883f85d245c241ec21106b60d4c00382dd0e2f052c0a680fc8d7f289c43745d9880225146a683bc80a7014c896816a8a77060428bc85b02c113a623d8846874f23fc67d419d833a2412152c4e9054a1c5c45d8956833b145c1bc819d121106f60c0816a833b052c0a7819d016a02dc249824f1af6145c1bc81bd19d614ec61a41bd8296053c05a80b70926093c35f419d8a2e0de448485bf0b76145c1bc8917074e1aa404d836102960d940a780b5016e0a1437d885f0ba206748c0808702a2053c0a6835b0b7e16d41b28c5507f206f441e8bc114822efc58085d9107d217e10884dd190a084442f4917842213742e78c8510bd24262dd85ad0296053c93548cd8c0a446a35fc14b029a03ec07e82bb1489145e4828d0f042216ec0a5814d0b7e053c28b80b5016e23341278493121211d423188db10ee086c15d80fb008a1374222860d0d2a0ec435d86bf24752426108814b029a0d6c1a9814f013208ac855887521f6119c27f800701fa0b7228bc5bb0b5a052c0a6814f199e145c04c867b045602d42658c31049e0a143b5818119d1145e48286a91a1e16ec2d6814b0b7e053c23a867b016a317c24984cb07521bec28b8cd1050a0f9c0438d3913fa2ff42ff490584223232480c00311b523fe174887491d32dbc26ec5ad09b920d600188348a7734fc0568cd2808b16b40a5814d0b6a001c07d853a808705440a58043008a23a401a8a05009a2852474c151029605344fc804d13e901160a5814d006601140188a48808723a4018804291d305440a68a1b006a27fa466c14b029e132405b48cb8e1e2032460cbf7115b251c21b489d837e4c3a021c14b029a29e40218a5691170dfc00188b490ff16b41ad85b506a621fa443c4ff0dc5220e0a8814b0852017a42fc5ad06b616d41a9885e90ff0b8c29f800690f3) (ReplayFast.packedGroup 6 0x5c0338a8b0a551b7608c84930179057634f82730dba09f40ae8229130605e24fec4bd0e9f11cc32fc46f071a44bc2c0855919be0342196c5c9071a1c2c2c6832d0cbe1d3a2a0c2ff0a8127e62c0844701a113e627c872493ef17fc6a385fa93e71c743498d5d0ac61b52480c90108c527be1ef8b8e93db07440b9486b886e258443549eb9802301c93c49e98d3a11c4237851f095a03424f3c01d0236127c88349e58b16163c85a49e387ce2f424f0c70f25960c721a6c40507be4652126c2a705120d34126421f843a087c91d49df8a26196a023c04702d5276e12f9222916f22dc00849d98c1a46124ebc05d089a01924e7c84902c127368a0895117a121a61f381b110d1272e1cf88ca865703f4195810093930e7c0c78161138f43cc2f248cb84be232a4e2c49324fa0dd24e1c093020127060c784da937f0f743c649bd87fe23ba4ddc2d30eb926de0c18160936b22cc453837f135f1e641b9480d87f62d923e8d223101a215435787d09073171c299883908e526b693f8bf6935312fc14b49a78802170a4d2c523244124ae24592a69073171c2e285330b3211c2313c39f031e24ac3134047808e004214bc5c7052e11ca40dc7cd0b3226c23d0c3e10e5d15de336838d0f1e492a252c5750f4104a625283170aee027c40d88390251268e10682a9010126863d386090ccd16462c881cf172a2b6a3afc2b503350b5e16b875f066608a24cfc34d06b2078a4cec58108610cde19b87ae933718d488c86389333144c371499789da03424cac3050101110634b8440932708342fa8bde9323083c5bf498f82e217f227ec2b909fa44ca195c32b027d26362b0898b889e0342103c453040d1e8637387a093131ef487c49879f4e40a40d88e44930b409c814867120551d1634e8bb680df01bc3a2807493070bfc1948080930309ec003495f8cfe474a4aed22f0ede034425b8bb292af17148e3494f9176497a226c44d1751251687f84bf06ce107c20d846d0cf214f24a1d2f5086d24be2e6914e923713e422480d0922f245c6e44919825e02d248bcdcf046236ea484cf2f1e2208c47a5490585923792475c2eb11d523ee1cf8bda91df22ec1bf48e9863a42e42aa83b506fd1c6e0ad9064827b10540684139827204f2356c2050c6d0a7e14f88fb0d5a1c6a44ecf4f1103388c0d88f7890ff0f7c81b48798a6a46645ab8b94811b0a1426088e5011a02e2414c5810719208e09780b68ffb03f418182de8fb7463486384bf06ba12cc2c0862f225e148c06847c18b0a162c3e647b584ba42bc88680aa8ed30a142648735871a0e2c0bc81770e6a318c2fb82a3191e1c2239ac5a709f20a8c38486630ed1059e3388167063919ee6fe8dc1046237aa321c69b0c122a9a317c46f11de11ca316c6a1228916fe28686e28b77183422145b58452089440582ff01010be60c48cca83d33eb42e68faf03d20be2003c007164516b60038d248b37001c5d04599800e1f6a2b9c0070f81152e00387b48a83001c411453d800e2b5a26ec0070a81124600390d6878b001c31643c1800e2faa1bdc0070b350d9e003862e8693001c1a44365800e33b21b1c00716910d86003836686bb001c1b1435b800e0d721aac00706a90b4e00382d286a7001c8c540d1800e0342040c00701010be61a98fa905f23edc27f8abf06b600844d98f4f0a6a3eaa1adcfad0b9a209c7d7435385f20d6c7db42f989fe0be47d4835306de23141dd42f9957e3eb42e68faf0ec613fc1b08fab05f23e9c1708fb50b9a3ebc2e283ef086e24544b0861b0e6a19bc3c7879116e63ec217cc3611f56171c1a9836f1166229c1bb847505f10d863d18abe86b713fc55f853113663eaa1a9c3fb1f5a17347d78abf0b8a1d8c1f78437122a258430d87350cde1e3c32186651f610be6926846e85c31a7425e8473097a1a7414b42dd803e000a14bc007071a1604897846f0fc216620ecc24f09262fda06ec50d01b906de13f91c282af04d4951415186ee053e5a883ee829b1ff401c414b90ea49e206bc4bd24f5021e606875480a306c489140459176253a015c3ff03f5009628683c080172d34055400782960534022800700160be48c8853d00a200ac01281d9144500960a5814d000e03f40158045078a00941eb85bb0b7e0ec40aa8389010d0146022802b0b7e16d4017c60707f1002e022854b000f0114015835b06a600bc0a7860700a2035c511800b0d421a941708007078a11ac1c3400b80a201140a78607001647ec0ab400b81ae053c02885cd005e011430385bb0b6a12440a8800b0b7616b4267838a81af00ac6b680d682af04ac26e40519ada0b746598045005e35e40ab8c8718ce13dc895811b0b7616fc1d88c3900ce437c028415780560f5c6b687cb1851053e1bd802a805f00ac2df85b507f200bc67f40d787ae217a017c0451ada32cc0a7860702ae224c2dd82dd05d221d400585ad06c2052c0a6835309a600bc1cb8c45094604ac1458c2f04c249e456580d71505055e2dd82dd1ada00ac174887507ae002c2d680c108ea055c269802f072e31146208c2323f22b746178b6b1869055e01583d7008a35b40a780c108ea17343038151a2262e9a0a7c02b07ae021c0aa409d872a0552022c5b50b7e0fc4015403187ae0302017c67b00570b741ad836518aa0114015811b036e00c2015c02b005e)) (q (ReplayFast.packedGroup 6 0x2cde0d88786966b19648af4b318a1a10b2591d19b0bf12c8628f80d096330f74922837308ea0e3c13640718e3a27cc383833300e12c561188abc96271a544234b0f8daa1b6c27a92be96071c3c59b8bf695f328741144ae19c46390c1648e54801f18ac007838c95bb185c036419b83fe05c40cd4adb83a20a0c5074ad7850a02f2569c01b07be1f2a55ec18f02c101be2ae806e81ab138c06a49df8042277a4d3c01f134d27be00d89ee82af16a40ab48218c06208217ec6051579068617e81a08f0717443c14ab98042353a2c8c27d0b210b5e35182d69517173c55c42af855e2a2a568c44f010527ce3498d54894b173c4f9431f863e1292565c5cf1ab92b2621483888e970c143a5498d89e626323ecc55d0fb100160028d0c8c5718ac67e4abd8d2a347255dc71d0d26173c369830b1ab92ae60cc87230bf51ae62e586b90c6901fe22b807e956b325c0ba4ab1893e1aaa2a5c6a305ae422a266c4cd0a9523c6385870511e213342c584ef01a10b2e0d891ee84d306940cf82a902f108de18982eb042609a411b82ca84d3084c1344335866a0cbc05a442d885a119a557c1b11db52a9e225866c954706c482b4a9f89da115c0684a9389620342092c47b02492a3611884e894670e5c41a47578efe1d5a4fcce1d04ba398a107c20f1465277606780b88aaf0d640ef41a18342155c4ee489183123eb233ecf71093a3dd2166c2cd112116262c48d12887310e433e4353888e27e41a986f6951708140d24a838ab615fc0684a8191760e0a136c9031a8209b253ec4bd070d29e68628cfa94e348241b74a2991ae09f4514432d84fe1a7c0db832d0b951c26291848908d9198e13d812f0f4a02d4331808b05aa02044f681d104160172045c08b0445198e08882cf01f517de28787148547048c3df84c9050a02ec4bc80bd0bee0cd4384866305450a0e1418277010109061208245010103de1238b050882122c0ad809901ee157c95d4a6d8c1a14c41e6491b897a106c48d838a8c930f843244a698d3a11ca3cbc3950f1a1e5c1b7494d872e0ffc4454735849e1cd247cc01b07be170a151c7bf09920a8c5ea870891db14cc59383cf0b92106c207847108e60cac275856501a122164768af68d4f1de435346f180be253403044818d3a4c1a14ec6f105f500e60d883e10071035614e848101aa031a3dbc8bb01890c8e3db83230aea226a135c8f911362214117826a92ff06040c18dda91eb071c74b46fd8dfa3eaa359c23107de23d435943198f6e0c6455c897e8e971d2c62c4a2f8d4a09ec51744cd8b5216dc2664a578036196a52ac18314e106ce0f787c3260e06cc0fc45858b0216140324a498e3a171413685ff041a066a3c1c7830da634cc36b46f78d2a181437b4a478d3a27f2522ca291499290629485a90b4a2fd401783ce8c3314a42d485a510361f3430385870c3128e63038dd6945f0894514ca1d0281289e00f85d694472bf404c84690b3106ce2e685c70b8a064c0d98b8a943b0bfc40582e51425286e1218896942b0f9c0d88d5106ed03de23480f70131284e64a808093eb14c40ad40d99bba0f5c06c48018b8a172436c47f18892115c02f47ef86de102490746ff8cb2231a363c5c70e0e1b1c11241478b8e050e1ca89c5236104f620983d0801f309c3158cfd000a343425f8c99092604f43158cfd000a343425f8c990926051c0a48143014e203c3f5800f071e1bfc3f78c7b083e341400d8c528fdf005c62946ff8c560e2467e462b828e309c0a483970fe2003a226c3fb12e10df61cb837d0786124c27f8375028b11d4236413d828e050c37f40b387be054202cc53308d90156212813c802b0e3c0074005984e001464c8147028a05240a180b31426338c3158cfd07160e341c783fb00aa00543f7821700b231ec92c8d0522e632c40978823010a27d42268a4680b3050c4ff8c5280ab0fec61381470292050c0bd817702ea09d414081bf00b233140c78d150966285463d800f1002015250ac1450292050c02d81d1078227d408a80808c57001464c8a1319c602cc613814702920e5c315849d001e349c3f687f3050a25e4450891102f628544d58d22942b1a4c383870d0e3a179468a4a13984e051c0a48cc503021fc400649f191522cea059cc27000a32640a38149092618ac67e84c91a4e02cc4f88d2308f6118c46987ed001a060466249f1984e051c0a48cc5030200343f687f3108621540b0816d0456093c12f8d5919ed02ce0028c99092618ac67e8ce3184e02cc3f8c7ed063902ce0a3814902860034007817b071e05dc0ba838915fa02cc02c89f08c57309c0a38149072e18ac007473584563562002c00519891bfe2958811014d00160028c26814b091c6ac4005828e05240a18a1310861cd467e86ff19c6060400681610fe208ac40a80a523e6093c12e8d27000a33da39ac1470292050c24f8397014e003c3f5880e8dff284c46988a1013611740a3814902862cec6918735014e203c3f5800d001e05ec0c7838f02ee34541c4838b0b9e161c2ff86fb0dfd1cd60a38149092612841c58d27071e1cd4007824f0fe220548e74a13828e05240a187ed1022003c053838f072e124c5ac4a11893a2fbc1c18c0b0d5e4a5a507d1e105ca0202504c1d7124d23be1ca88ee934f0f744d34a05872a497a476c8ed0705280e00f8b9693ff) (ReplayFast.packedGroup 6 0xe7c44b46bf8e1e2fdc49f894b11e61f742f2816d073e36420ecc147120212dc25580d11556394c24985b5049e07641e084151182051c4d48e4d0ba2386c703879f135a21e471641d9828e16d41278901096e12ac0688aab1c9a394c24989a90ba20e241c7845708aa07644fc86be83b31c3c0ec8b07973e17924fcc24f0ba221e460191d3121e26b674887d31d11243e387890f0bc9210e1f784e521ba1f740b087d182da08ac1278a4c8d7f386c71686f10d7d0be622383f081c311d44808493028e26a472685d11556210c0c187d105f2386c6ce80e125010be6555865305f2363a421c4751556210c4b98d9e9087240423a84931c9a174455588431b3a25ce0a7810e90872aac42185b5049e2302480c297028d210e3e28d908fa33a3c6cf839f0fa223220dcc27f03711c1e23d84a112011ad61218489160d0a663bf8d36828f051c42187070d6a3064563847b1c9a173414c849f0d1122ae55e8c3b23591c1e455814703162f043838e6116e63a3a383c9ad1156210c0a3818b0e0e396c5b98e7e8e0f0e542e3847b152a25cc45088f713f2398c7088979050a05ec2f2870d17861c1a4fcc6fb16e638724d6c8ab028e062c72b8b731cdd22ae4218147031622ac7358e571cce174437d8e6d1c261c3c23d84a1251a234c4a089ac9157210c0a3818b17820e54455811f1cb61bec70a870f072a128c06288b1128e26b64fc86ec9157398473e86fb1562386a421cbc1108639423ecc5c702c2057c2f1822b034e19bc11387d90c75210e4218e53135a17340a3818b11560a643878bc91cae0e544e289110bca063c6ca49c58b8e22cc45389c507012f2637d8e1317770e5457dc36f1166229c1c083750087124c021429983160a62455c9ad0b9a392c0a3870f1c8a128c1ca91b1115622c447989470bca46ac5fb49f9849e16d24d6cbc10ba617545554301831e0c02496c5350a62389432c8e589087051c514818b1c85051e42181471556062c71a8e3d0ba238fc4968e3b13f238da487c5c71222243c4538947135a0dd24fcc9f908ea154a4fcc5c708de124c355492d9c6e0e5423d892d1c1a17546c8819f0756063c6658afb04fe3902421c14715561b9649087dd09c9191e85783fb1791051e5558e3303162f0412781830b8e1b941128e611cae0e5432388431142058454a83751cb61abc5dd81468dcb060c115816110863914323d0b702d606fc47b90b90b8e17141ca91b106fe17942f1849307f61c34372866f0c8e1c1c3348e8a8e5b007c17446bf8f3e381a1e4c18d1c990bb600f84011115062e72685d1031639420c6c5d11ca1062e7178e4d0b9a392c118818d0d7e063c0c591bb10de21b44a0872d08ea11ec6cc85c708de124c5fb8d9705c2367a0c5ce4d0b9a392c71786bf030605ec0c682310ba2171c127817703161cb423a847b05da11bc71d418b831a39342e68e4b1c5e1afc0c1817b049e05dc71b85c710da23440c582611c820b8471d80f3127a0f220c5c18d1c9a17347258e2f0d7e060c0bd81771c6e38344d48e3b03162cea35fce2f062708c426d42ed85da09741308e371c7612f472042ed849e0bb47338e3b1c2a097c0dc8e7e85db0bb44d488e51c6e097c73742ed84223834709825f097a27e20c6ce2f046239342e68e4b072a062c4d5837508ea0c4c176824f031a060c71942ed8462171c8dd876b10de060c85c82ed1c750c4e7178e4d0b9a392c1ca818b06ea11d44d582310b8e0c4c3b5818f0d7e124c2378d988d7f1afc8dd43139c5e39342e68e4b072a062c1ba8475135608c412791a5031b058442190b911ee1794386870f031a171c383846f1cfd0bb6237818d892646c20c5ce2f046239342e68e4b1152229c425887702c2058c0c58cfb2376060c0c682ed062606d48b686f918a2313c8bf4bc9837e2aca0dcc9d10372324a5e1c49319a12f062e88e4c977f12dc24380d08e97124c22041cb8b8e11c42e885cf044e1d2c0e54bb98cb222a25dbc24116d9225e6cd85d11b3906460c8830b112d2ece16d8b950a6e02440804ba789262c425d0c49d17330dbc87d8d2a908321045cc41e78b8a02041fa81d302ea268c0f34b99980a0e3258ec243232d28c624e8a3089b3071c58e912d09b11a0624f80aa8533385c37d8298858f06cc3d382c7095a1e6c340835495572aac72646b59cf2173473d42999cbe173472e40778d6a0c4c14c8076972f10045c9c39711152e4622f83bc90b7216c8f746fb84f616d20e5c6a508de293436b82ad0df6072a1b8c3dd06de229c1b84b8f8b8e2e3627b8003042e2e2e454928a96ff06c47274af995f208920ecc5b503b20a5a057c58b015e04ea4cac329132900be2b08cbd005e0f52273c4e7018d066e154819a8fa3171c11592470fa12df62e886db0c7a141e23a8506829b0f9c0d8814d07952d661a88b588b57180c2e685aa96f7122c2e94b7384fa16d25b7c70f115a1baa2dac2e50b8e16d464a822496db225c597827101012d9e1ff8c0096cb1a8c114875d044e0c2c153808096c743fc1e983ed01a12d8621080d093d70aec4f54b5f892649625aec15300252d661058a52856b0ad463542dd85ba13925abc17914be28041a8828a969b006459b456b861e15aa3b9c25f0ee5247e25082610155193e48f864e96932af419d884894b7093c52d47738ee646ea59cc25f14e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317423145939f163e342c98f8288c7118c7be4c5d8e722cbc1158f771ee23df40c1839518b932667b98f4f1932324c6548cb39ede3df4658c25f192f325c21b4ca99432329e7b88f791ef60f741ff8a1f1b6932667ba8843191f06046da437186e23dfc7af8f4f191e2cbc1158f770bb226da647cf6f1eee097c37244639ede3ddc12f823103061daa1b8cf7f1ee6323c64c8ca706e2118c7b48f6b14170f745054463994a3df423d85791f0e43bc31f43719eb23d6c23d843706de0dc443983b7071e118c92b859e994f3d3c7af91450d463dcc64dcf7d08f6326c43a83b705d13296597822b1ef23df42b8c47b0ae1326e7be863f1edd32662da8f7e992f43448dd4c938c5a3dd2647cf7323f644dc7bf8f4f1ef23d7c1ee8579067a0fbc23a90d1128e2d4405283731ede0e3c12f926f045620041c5870d25b5323612f8a3c8b6b36d47a78f5f0b6a2fc60c08a3c94eb08ac53a45b59eea3d7c1ae82671e0502e62da9134816b02d45f880b8990f0e6c4a74625817205ec31248b19b0622c25dbd159176d2dce5b9911294c713941f79301109623cc23a8a6302c1320e2729301109611d40b0822b1595273e23d82311682273a640c17502ee06fc127842f21821f4a63ec36f116631ee24e9140960b090458243ad82f605d40bb81bf049e0eb263bc23114ed06e626481b906592ef624e839b177a46b2639ca3d09ca093c4258a351ab131b62ec82ca98d71c3462d4c6987ce054208fc397023d1cd60c0831d07de42dc86e816d0e6a1f62633cb5113c5232611888c88e9b1d344f94c5f872e0dd2180c3011b1622aa62ed27321e6058262dd0b9216e0e0454e816c98b322ec8a04c55849e02923f2c04d21d9197e34b865f0fc9314e611838898a312f42204c4f8d4a312e25f865f218d1fde21787f709c9312623a8c4589fe30ba620c175256206ea290c521168930ee202859e98731e9c0f784f515cd30d61e990ff1a1520f6860883c986302040cb828e985f12fc2364c2d84be097479b4c298a1a295a2c1c5830e15265e2bf8996984f0ffc47c47fd8ffa040a612c1811b65308e25583c08b1b16343d54c1d88e213ac2394139827202da60cc659155d166634e84710b3229a260ad01921c63de2607c6e1143a455a17ec6f70b1a0bf2606cfab1e0e431c7d34ae78e062b9c3854117861e045a604c1a5069e4aba05ec4c901792f7e5ef8b2693d31a744f4852908e1155e194855705c5301e164821896c3104c5b04c018c7218d4186807491db14cc59383cf219223b25fec6a50e9d2fde20f9259231a2f5a279c4f309da2daa5f7d0750ec641ba2b0c55b0ac211b25f6c20b17f12fae004813a962f2c5c8084aff8b920f5248dc69d12362bfa5f0c69710752c5e58b8f7097bf17242384bdb929603442dc83ce97b316942d485a70b0e2402476c41f11d926364c6838897af1bc454f838897ab43741e54b07a5fe1c3c5834bc9a472162490e4a9389862a4a5e1c37b20452e7e1b38b9e97831bc4041929f06a249da1f5c3eb1507181c24883d087d7181c1f683eb150615ca5d6c6a10a4248825cfc4bd0b112e2e2bf85870799146e2a2851a96e321dc93c4b218d2e211a581d2a115652b8e35080d106aa12ec2394aaf918e2e2a555c36f08122dc2156d12f055a0e2a539c3e706e529ae6f28fb71caa3b8c82e89f987ce25ba4e4c18102991d962fa876492cb0f9c4b249ad836239224b2c96506e5213653590d91099262e3fd8105006d252e2948b20925b0fb41f580d09227099c8f192670ddd243e0a78372920303441fc857f0799177e4a088f70e1e4bfc2ef878f0cde199244bcf6f1e063dd40658f5e909b06242f147d9830205823c9ce01155e3aba262c389071a13144c542ad874a03420c9c193055a13e41c546ed87ba187a1b2c5cf0d320d94900827104f202041208227060a1b6a36ac6950efa1b5223fc4fb076111f62e38bac879319e427980d084cb1f0457142358306210a0e5c48b0395059e3c88166831b13d45b5418b88f61ee20a3c47b14e5043e71780e19c9a06340a38aab01c2062c721810f04ca139442587dd046909965b982e11c75043e23d8b73021e099459d88a1115242dc425823484cb2dcc719410f91a6234485b90dd16a208d40878d90846b171c0c1892104674c240b040e19c9a174455581470316171c0708c5d18b63984731870f0792396c4d48e111b2a0e7c0c7859513921f1448785e5127e08d4119847508fe11f41328911122611c423787f3114e212c496849300222f948918e6525fe10fc0fa879311350f26730847b0f8a3652070ce4d031a2aac1e48183031e03840a38d9f1b221c3c37d85b51b1e093c25080f312921bb21e4c0e11556051c1e48e5301e61afe2e38849122225240b09309160503860708e488b2b23cc86e839f031e165466541d9898a20a2070caab01c2063c6c940e19556393448080e11ca6171c23884930ba2076428f85230d7e1f644608e728fb3139446086591c591afe12785b5108638e43688e2083b32aac0a38e4d1ca626a42e885c703b21afc127822504561f64387884d13923642426caab0e1e171c12782250456051c4d482671392363a3ecce1b04ce38fa35fc1d9028e24045558e4d01c2394c2e38471092626a42e886bf1c3638fc9408855109a229c86e88f3112e0dcc1eb87d8912f) (q (ReplayFast.packedGroup 6 0xc1b3860d13e234a434a873923f634b44bf8a9b16f934a66f08edf17b2417a35fc5d50b760d9c69487391dbe03cc4e78ed11a8a1afc0dc8ee09a53380476d83e71a5134be39c8e4c9a5b376c76c8bd9209d34a67008edd108a3b6a54dc18317920ba47278aa315352df669382e90006145c42488a90456057c0d387930ef22df2693c019003a3802692c2310a75348e00181849a3f06c411889388bdb17b438c4bd597aa0fba68ed2ef07dd346e0c18d1785d2145c42a816d845605b468ac24f165d32de1cf868a98c31ce48164845836219c44224bc9803a2fea58ac01d0fc92b165d18563096e12ac496435386a60fe24e4cb1506f6272481285bb1a8a321480a8ed7003a0ba442a911f209127265e4837b204a16ec2ea8ac51dae39244e48dd88ac717045d186a10a6218342b14bc9962a0dec81285bb17923b5a5ecc181009b01349794bc9838e41049898855105e392205ecc610179064665b8ba3096e14c430a85c10c1a152c35d81910b3618c42078a6c973f40941b390448ac72f6430a8bc90ac61d745cf8754962b2c541b390450b760d9c2988ce9174618542498edd20c23c94689c2670f3d2c561bd9024938f2c540c7839b138d26f61cd89bc853f0a7c3754d0f87fe0dbc37188b32491343645d89709a0b1a4c6824d0b834a05ca683c2b50349341638e91869a0702ec14287bf017a163c95a4cff84c22d3a67ec27b15f133e6251834699ef063c4f04ced84c2325a675c24f148933a63508c4a99cf08ac28b4ce583a247fa671c3df14ad20f600f883d0dc53386118833b0df1330e2df836f07f643ec661838c944f0f745134cdd8a1a14523b2cac91a061d948754cdb87be175a669c50d0e29333e1ee896e997703cc1b74cb984622b62457c5bd06fe11d44578471042e476a649cf731e9e31745e54c738bd2268261dc3df1799303e351827b181d2efe00f8c3a95b310dc27290d120f91fde11887f6955b007c5e54a8980aa0fd20e5c247039501e625b84ab01a2308c0e8807900c129d6424887515b205824e8c23104c2007c41f49b7872e1eda475c2e912910d969178be10ede2ff45df836490fb352c18e4863803e2e321add22f12ba12241ad485789261b1e12787d28d8b03441d183708bb32d041b74593815a3d7a0f7c46f0d8a07ba0b5d0b721721e9c304816d02d6093c0df81f9155a19b2264c5d9162911fe1278a74865b0ba4544412587fe0112056c0ad065a1b1c0928c7309923dcc65c847f19760fbc272859316a244e447783b5137111fe23f8c92899302b4363832d18e604947b98f4f1f02143423f83ef086e43744398f77030626dc264815f25c6124c179818306de2314284831d216e1a4c3549313147a07ac12781b50e16218c3c7887d11d6250a23fc50d063a0dbc85b88c50a1211fc7148e0b14963dba23fc7bf0246112423f89d1049e215a639c0ad0d8e0cb47b98c731972324c7b9850d0d3e0eec3d18db89973117457887a31eb531ce0928c731e9d0496363832d015a3dcc0928cb8999b08c423d92ce997332e47c04cbf8302273a65cc50d197d04967a78f731f020fbc2a890dd08ea2b2c0928db49927314c7cb4b1990e647d466c46c7815a3d3c7ba8f730d3a324a2dac003115113264df85db1c4d0cb62da8b191ee63ddc1f78b511ef2496c6da427f899209fc363832c8b6b16d465c4cbb98a63e3a58cc0ad197216d47b98cbb07ca0dbc47e88a716323de265dcf7919763df22dac5b51ee5331e23d87391ef933161ef8c88997711ec314c14f24890d562e2862908960d543aa42c78d360b1a2c9c5d90b2532e67ba80ad1e9e3dcc34d8c92991f23f44538b188e8f173c8a4848b02b61d1c48149d382f6482a309c18914790eee272884b030208cc5f842558f220ffc8ba864b0c260eea056cf7f015a323c22e8f7304aa274c1b788c50a123882602c2c1180a191212acf4f015a09546474ca599860e2a639cf77030631ca64dc699108d098e1ef801b179909567b98f81194a13943ee83ef21ba326c3548db503022fc43ec91ef250a299412a826305e608e40f58cbb1972458a661c49325c532962868ca5197f1e8c7be4b31893a2cc2647cc8f1efd32ce0d38701925e1c042d54ca98d2e305a653c1bf1951035606a8012991f3d7c7b98c8f1eea3d3c6538cb2997b06fc0bd8ca98c8a042c3c7870d0dd5329e3528c92991f3d3c653831d216e323c0b64ca784be3dbc652c7351b69324e60b8e2298b712fc32f49c5845629522dac73918b502b62da89c50159305e1ef8a572512290a4e2cf4f1ebe093c18e90b710af24847bb45b5815a16d47bf8f731e9e271442b8a0b1ef9215e12785cf08ba3d7c18e836f1282305c7b8867d10ad305e60b8c5d8036388a4e2cf73138a316e7be8c5388f620124e2c7391ef1215e94e8c5a8b6b3dfc7ba8f730b6a324c7b88ca7195a0dbc4e283971b691dce23a84ff1361118e8b48f7a86e3314c1c5412584561f62056cf7f06e23d7c7b98857197a118c42b8ca518ba1dcc24e8739024a097c90980ad1b6d04967c281251f111dce7c58f8303061dcc39c8f8c98bb3174652cf571ea21274355485788c63dcc7a78cbf194a32a442b4ca59e9e02946524cbf99321ce442bcf71093a3df47b7847b0462215a64cc6a32289118e7b98c991e9e118c65ecf791eee26fc7b844638e72) (ReplayFast.packedGroup 6 0x466416d82a718ca0ccc81c87a90f4e0a3c81184b3245e0344293875d0ad604020cac04d0d0e324c0e381952372379a0cac04d032932ce0268cb32026354c81c4cb3809a1a1c649819520252f165e28334832b466412781951c8d328e287802118eb0ffc3714c0b87fe45ca5fdc40523292e6e1cb8003106a22a45adc49324fa317a433cdad1b4e219c9424b158042346a553c01d0e312a6e80f92811e31280e30487a7154e268226cc40509b1165e78e8597207522fe87688bf14052a160268ed4912f410480a8897209129b60c1884910aa34540b049c982f632ca072c49301c924f601085548dbb093c36e492183e24142469cb13207522862498ca324e5225e0c192848f330e3c0084711871e0a4235fc3e705211a1e02687190ac7008400e8b9a809b0dec02644bb84ba1e7a23fc4931a263ed2051c60d06ce47ec3168562809b028c0268faa86c731d428040a3814612ec53f841f0a6e2ec41b1804d204a0f5c1fd86868147013423f80a314fe2ec429b8bb306c63b5c80a8e491e3e0974417885510ea24842cb904101b3111482340a381b201340518f751c463aa400b8d28814711fc06c86bf1e06014c71180a31d511afe06c804d1eea014c7b88f6f0c82064223fc04d08fe12ec53f8bb10a6e0fec1eb83630d0f287c6ec44bb81b201341bd8f7488ff013423f84bb0a6e29fc5d883630c1a3b5c8128e4906ce41143439041096647ec24890471a3e410a343c01717f512ee29b8a7f17620d8c5d9901488ff013406c8f751ee214c435090c683772e8c53684af097624b20d5c17b0cde06ea029cf7106ce3dea026c05308fe01345d98fa517620f5c53f83fb0a6e06ac22e92c901963eb47838445231e1bf40428b5b181506ae029847f009a06ac53f447f80a6118e75784339c5e05b600b8718809b01347a7805382da29fc5d883fb00a62ecc1eb8a1f259218346ed8dd3088a34cc6f0825f1421089624f8b5480a7014c0b68bb107ae29fc20f84130a6e37541658225231e15a404283f910461ce42498ae520590b2e5ca847f2331089678d80cb202105b6026816d1c45061e4258a6682db0894026816d0c1a11740b288971b6a0e5c0c089b5167a212445088d30596061c7bc416d844a01340b68db4844b0134029860d08863dc2029c43317620f5c53f83fb044a014c50f8d9288670134711822588c62ec41eb8a7f07f614dc11280530866005c50f8da488670fec2198687072a46a2343c5ef1bb510ce1fd82f5093a111c1bc860d0d0e0fe461a85a5086628641599065142e416a343c60d0b9a45242f78de288c701347548353802e2f2a112c22500a60d4c00b8bb31da10d4e53f83fb00060bd424e860d1766407c533818515be4522112c053009a3dbc75486a3002e20bc001884910aa236c45481870d0e22747bc847b02c62a5c7be822b1eee2864112824f08c5061e3068611198e464c1ba8f7f072a2a148a440a384ba0652029c18700a61afc30680a306a62ec453f84470a6e106c195856907f2041474b87111c1d0d4e74d83531c251c465d883d70c1a005c27b80030ff6061401b873900ce37821a9c017176229fc22385370c1a000c0c28353065615a463083f886a7111c2d285a706a640b235fc053030e2ec41eb871106ce1afc7008e4f1b26071c8dc46bf97620f5c10887991b4a060449e86bf1db124f630691fb139e3b7a3ccc3670c1a005c417852b02aa2a6c42a87ed071e47ec0918d2d03462722388c60d1da639146ea80171a462f643e5902d205628648134187809a1c42029c04d0e2229fc1fd8bb31ba640447688e430302019c1b38017030e014a388cea90c1a3dc47118db506ce005c0c080671ef64bcc0a681c710aa3de402988a7198e487a343cf791d521e74711404d809a036422e893d1629013622e8711009902763cc888a809b013406c8687127a0272026c0d9009a34de7d380bd86ce3ec2026c04d014203640698eaf1f4e38bc7838195049e097c7da869b01792cbe1b78621a1f622cc24e8620809b013406c8faa957f0e5c4da404d957e013406c8b159c5e006404e4abf809a036449ec5d50c1a38bc3ea8a311f6a45240c28abe809b0134388c60d08861c42026c93d009a0364693809d9c5e3eb43ea809d072a22a41f383751f5e27c639c86fc927b013406c8fa51d5e349c3519139116a27c47178fb1143217ac37e893c93e310244b88dbc927b1e747d7471181b23e9a026c9f101b23e9c1b380d91f4a349c69b8eaf0a022d44174893d162a093c597822b1f5a1bf47d88fb306ea1c440264d37814a093c7578b15962a3ec24f8c0d91f56349c06c8fa709e2000c4398fa50c1a47ec37e860d23f632644f88ebb1c621e747ea4d339bc6452444985cd1bc2285c6ee45ed9be2224c6f740d981b217b43068d931a630e5c4da836e9a5f34bc72840d98bda036400c85ef1a6103662f6860d003244e451882e9109217bc0c28d330bde25fc6ed8de102be0f2c04e81a701b105b63068181072e26d4424885502da1f622f7c52b0fda06041cb885b0bde0ada699cde31126378268ac22b1a2a24824e2c24f138934c66948dd892a345044a88c5e808f06044b88397008d34a65d185c1092611d417a80c107f60f5c5364b7d8e724142026c01d00992a6e00181851a5127266ef8de3223e374a2f6c9c90bda16ec69384f110e6))) (q (ReplayFast.packedGroup 6 0x404c5698dd2837301340dc8879192621fc68d834d0e8106e643f8123009a40cc0dc8e4890ff042480b885b009a21e464986a3021240d401088971c9521ee649885d8a6a1a1c953485b8246042482047cb8246013481947bfa2ba12dc378479589fe21ea29dc6a10c3d0ebe81990132046313c78e43218f8a375a165c739207509fe00d8e4a82470b2c13f81231b260e7c20e880508f634ba165c1090246392a13fc3210247048c110c01b1795048e1108123006b060c0268dd7073e00d413f89fb02be00a445b427f805a009c5e98372806b1f2c692885b07ae0f9c43f80352075048e1d7827f0596048c72181830136006c1ef82e90f2a322442a81b108f62a6c608881f20310ebe1d782cb82460b2c1a6853a8597048c29d804d1a361d04165453b8442042402687bf19262e541158e4b003614ec6ed47bf8a1e008432c888311b6231c3df40e19d0203849838e828f7f2ba48298921119a413231fcb3d0a55065624e842c82470654091852794aa390a1d7c109202d0656091804d2025048e0918195069b013458a82ca832b0134084893d032a324a165cc93172a27148cc412382460b2c190c04d1c8d0b2e02682211e3a29b402682cb10ba1f3c64942cb94da229c4598a97140a2a54849873921310886084804d206906e600d8d1a824709fc11081b91e32404409187bf071e0fec4f78e428373088413f810906420b2c81381b91e410c860848dd5037236ba110c27f04420c840c08109203e405c293839f203a107434a8c1114c50c8616581810212392c00d8d16859701341658b151925088613f8dd31b2604241ef8321172a08ac123897f04423782190c3df02120134649850f1366376c2ed834c84ff2b8c0269013030201341658c930e82345a0dcc27f0371073669a81cc82130ebc01981090a6a49ec953849308ea24ac19086870c7e25446f08daf0d8b08c412e83a08c7f4a9c93d84eb175a15b4495863e8d0f024c8c7463fa4f637548168231167229dc81784c11e350c860198109075e49ec43c92a708ea13ac5d6856d09260c84808456d896e1b121dbc01b112d0c864a88dd284db006c7074109809a0edc084804d064209b428c90250bde392228ccc651c9109b61d7826d0a320e5c402841d08f617bc697426d8302273c6328e51226e393496e83dd083a15e45f888fd071e11d412f826d1ca514660698e450e56006c1ef803b034306840604321a06606041909023072e1a1c516856c86431464723913718da40da084cdd706423764402847b1bc20d342e7810906de0f946478de2864337646ea8d9300362f3c6ee8605226e34cc6f083210c7d0ede1d783b7150a37621dbc3af16b62df41db82cb1c8617be00d85ee876f0ebc1db901118d7390c632c3df1723006c2eb43b783022e5411582470fb2212428b801b076e11ec7284b7d96b60ebc02682cb20252c0e0978b0296b70ebc5718dd3172a091c6298de095c701346eb4a858596405253cc22b1729068623d81a094ab006c38c445f975a2b8a1d7c04d1926295401083af0d42117c6878b8d1736377c2f58ddc94ab0ebc22f804d19261d0435089c99736375a48ec8b3114e2d6c8a043af809a324c1d786c92065234e00188a90f0e272428b43618a420d841b8445f809a324c364845e8b131d542c4875c912f000c46383df0a124a24060461f982e391222fc45f009a0ebc8118dd720660d7478e825d17e1117e1d7804d2026375c81990230d4632640c0835d206e3c743a784bd207a099c85481b11c8d0ebe1d7804d0da2324a1d7c45f075e013430f8687a076375c118818109d1187e2e78dd703020e5c084856d990640f22a2c23114f1117e1d7804d1c8e117c8118519a07632fc6eb445fa26e40dc6368dd6877b000c5a143af809a324c36490130d460d061dd8dd6829b127c1a34109893a097c18e8c6b10f900ce1a0814d009a1a1c64981091c023b5c00d83df006504260848687100a11ec3958e011dbe006c01d87391db50d060a68a84866704641a0414d809a053419942ed8802007c402800305da0d1c463836d17210cce16e8e46829b005c084804d0d0e1cac0a6803b009a1a1c084814d066620bc42a8017000622a4108804d19261cac1ef837301820e3c23a92a7077a0ebc8208897204a292c0918f1e875f005c1ef80c10a021fac23d834d03462df4826434d9bba1ce46f041a1a05a1ce4814403b8a021fe4001891d07c206c430f8787007608c40d04333809a04240a680170a021fe43f58003118e0f7c1a680c108ea0ccc0c080670a76003401b822b075d0ef600284df0006231c200834707220ef42b6845f0a8a14646889114866701343438c9307be030423a92a71bbe3764304847b23f637820a6cdd7002e06040a68bd90a7640dc81c823111a5042608483331da20424199804d0def0b748094571880a221a2b5cc532039149e23d8ccb1ba50cce343804d192646641278b95045629540cac2cb1bb504260848195054f0b7476841b7a1ee162437b419582120b74026868719260b2c6d24109809a1a1c649810910f2404a084c04d1daa01348098195009a40cc026868719262e5411585d50212173c0db8ac08213466416d8d53021106de2b8903a8213093c81c8109093e127478e81b7207906560268ed5196601343438c93032a404c2e785cd0b8e17140268165172a) (q (ReplayFast.packedGroup 6 0x1a845c645938c5a0ecc43f8edb003e3384495905881831754044862d0d420ecc060859300423f9c45b8ec08ccb015433240c1a54e11d47f38ec107ba007c060476d86ce2b121aac6a106a91c5e1b3891a8d73174435c47018d3630e2154c2a918611b0e4768bf6805f113c01742d785ae2d920ffc1ff16b108de14982368d4f25148c6419186ce064232fc60716c519568ac8b6c8beb15fc41445e1804231722d3c611021d133630286a688d311a426642738d3e09ca135c29304d506ce34e81b282973fbc06683b302e2324c01085130592052c2d38d8907f623322d3c5a70d2e173c1648513004223341fd838d069a121c66c84f08b4f0b2428985a71f3e17747d045a78592144c1a2900d0bba40220a5c4291b123c547f68f990676052a0b8c1710adb1a5c429874f069b12ac2b6417182e2291c2d38f051f3e0d347d045a7948e3c541b2cfed19da3faa1a6c2610fa6124c1c6838b225e109c1d2824d8e1203420b8ca4718362b24255838f0ada214c78a8fed1fd603867cc826123f208c43b590cb10ea05ec0d388a70e021b0a066c0cd069a02241d984bf0b4e0e32066c34d011205c406680e105ba3b92070c24d097a1784249836501c23c3475b8fd11f9e007c32a40e181c23a7c79e8f410bea10142f7d11d085d038634b85ef003e197c27b8501080a085c5a8928b112e038232fc01f06721b8a1b2c3650bc33f4c5568efa86cb0d942f0865f1e7a3cfc3fb8f408cbf17bc00f872d09ee1be410b8231077e0f7c74245e18bc23a7c2028f3c8bc317842f7cef910f63bd22f0c4050e5a427c285c2310df10d967868fd110f63f3a126ca47049a1a5c3a7434d81120d3425f838d07160fec1c789ef1c950d360448171069a2c8476c8a2720990d365239017049b3b647d68f2120a6274482840cd9fca02260b8850b07660d9425f8c4b071a0e2c897865f0d3a0fec1c7834d01fe26742188c93185e163c23a8c91016e0334126808905120c9c3b68fdd0bc23e8c118900e869b05c42858ec1003e0d9425f838d07f6197c0b8850b0bde1b8c1a68c448bdf007c1b284bf071a0fec32f81710a160ecc2f78c930e2e3e8c8078cf30462234c8034717803e26621b2c1710a163b04523871702e2142c47f801f1e2a3fb47cc8261107e08c47f58697108e0d9247fc1710a163f721a6c50116a211d4060924507ae0d3238bc1710a16291c38b8ec31d2a3b3c7568ecd1d9209843e983a1092608c42208eca8e2f007c5e58f988a170ecc2858717192523ae1308b46916f1d9c557471780421c5c25f838d07f622dc4cc8fb6916f12fc1c5838f071a0fec89788b712ba122461784ff119b008437148b7876626745968c2e8bc307ec2f088bc8e2f22dc7d28cc11f6e3abc38b8f06916f00845238aad1dc63b847688e970f130b243bac8ff24f1142e3b7850b0bde48bc4ae85a50a45142e2858fb11d5e101400f85c307be38ba32ac8eb15dd142e5238aad1dba3b8c77084e51902212c0bd81611c0232a4285417182e23f941d98a2f17fa2914249824f0cae195464946579db21e7c79046558caa291413c8271148e1a9476c8657209a4c1c58e81e68caf007c3528b8c8cab29141278bfd148e124c2f445f59e7a1f4c7a045e9a0aa413c3e9905286cb2e347f3417182e209a616e8ec082e3291c522884102e209a45238a45108205c41278bfd09263edc7d887d31f6905c6522876f148e2ff43528365116e05c2134c3b304d2324c2fa8ee3148a093c5fe8493148e17a22facbfd09262914127879f148e0ecc35287db1e563c943e98f2884d329145fe824f0926291c1348ee30bd33b843e98edc84d3291413c827117fa12dc3b78a4707661a943ed801f0bd20e24134843108962f8445b860102f630c467391968bd32ff425b876f07661a943ed83a30a4509a61c48431089623344ab41fd84d2267c0f181fd0ee909a60ba826906b208143ba4385870a23f22f3c99315690e161d885b10bce05d4134820506b20e122f3c3b10b62267c0f181fd070b1e248c4417182e20e142f3865d246d179e1c281750bce17a432a85ca8bcf255c3334171871205c42f385f50b96195c0ba4171995e19940b885c50bf5233613c827111990abe13c88fd076216c422784551242089c5ce91890b5a0abc0ba492184e20b3c1a487890c76081462648fd8ba645da466c5cf0bfa30c412291968bdf12fc2f7838c8b4f12fc098d12f0862169c63140ff8fb61a7425f912f231a26742188c2f0262324405b82ab01120a2419380fe8a470344291885a916f1c9491892b290f709843e9485b82260caa429c523168917be25f876f0a771c2402a434d90423fca0dcc4930859048e5a98952821300cc7d840359f5600ce01a8109009a40d401a81b9021200cc02681230d92324c29a92a712561a1c790905118ee376a091c85b006b06e40268123006a391a091c033009a048c1a686c910f50d3629d834d1b5d14ee1a6853b0bde383a29dc85302461a84026853b218e14d443fc6c9192514ee29d812290a7048c350834d030606e478d89fd191a3ca2091c1230f9729547244597a08e1ce4821434d830606e4026809b1652292c42990d1069a1f2c2cb87411925165e29a815b0b2d1f2e3e5834d8372060c5948a8f02460134010801b192639244958e50858f0b1c24041b98372390c0dc887f009a) (ReplayFast.packedGroup 6 0x35c6748c93039a3c24787833f080a071c3f2892914b507361d980d71926007c019811b09ee44ac02b81cd1f71015e00f840500ad07361d980d7192600cc26c8fb08153022402a806f0066007c35080a9039a3c447eb8571218d07360198fa5003e097c0e640a9811201540378033003e02a413381cd8fca3ec2054cfbb01523f5a02ac06f011201540198eae82df07b418a807b85d60a6c0e6405580de022402a807b03de33a40198f07076621e4649803308fe05ba03dc05500de01ec0f7ccad0d4212f40f7870080f702240378ce900663c1c044806f00660ecc0b7849304d201ec649426980de4a9c23a808900aa007c6568b7b198a169a0b7c297195901ee25d8d131f750156044806f076605bc25584b70c5a18245d6805501a20fcc1d1868508b619a4100807a82df18b400f80330d420ecc93d8c930ece2abc7d740ff9152255a066c6a5019901be16e8eaf05ba01bc3528089019b0eec6d240c38c5e255a056c23520a501be0378c51054e0b740378eaf0112316c05682691d4902b6044825d0e322fc400d8d8c8153071c0b7406f948e01bc04480a905ba3bac7728eb11dd2060c27289e10fba0e3c94088d91d3102a60378089015223641c782dd015a3af475b8ebb1196368a056c089015a060c1898089191a3c02056c0891df232c477b40a981120b74061828880df02a4768806f015202b430a84ff0e2a173434e91f10b9502a61d9806f0d3a1f6c04482dd01863a5a037c0ad011205941d980a90fb6172403780ff016f324c010859280df463425984bf0b9a19fc02a85610b56208431a830d00de30ba054c089016e02a415580a901120b7414440b7816e3c6405b8089019a0a267528ea319623a4a066c0ad016e022400f80cd04be139418e8a3d0fba25040bd8ca7215d0336788890911a502de0568089016e0b7477584e5063a1f744a0826723c632f494040b7811202b405b80c384ba030a05bc089003e1cb442a825d165242bc0bd81bf125e042c32282c1074a1c94212834f0f5d02b606680ad0d3a312c16e8e96815b02b4066808905ba02dc46c838f06de229c1c283f505123b944508ee687eb256c75c438592b63bfa144c31d216e097c5f88866816f3a7c7528e991d463a847498ea70e1e1d8c35940ad948e02b4066808902ca0ecc05b828905573cb474c8f311e5e10140e3842e85130ecc0448165015a02dc06682dd070902de25f89a9096644bc8c684310b1e324405b923105560a241a8875f13ed0e167528e9304d3097c5f88da0815b02b406682691d323b9c46c836f071e229c4ad4269803e164c78c40ad948e033404480ad04be0b741348ebc815b033416e83b3011205941c28ebf1d261dbc5a384bf231a14ec0564385811210dc5f890d1237636aa134cea51e023bfc46c8231071e36b44ad91a30fb1033652380a9811202a412e8267203d02a616e80c31da102260548089148e072c06642459e561f4c792421f9bbe1f4c6f241fd831e298a0f3c27104f21954040830b043d033613480a90d4a291c57c824f17fa124c62781e7019a3ca44608f26819b079c054826917fa1a9457c8afd019a291c43c83b319260084127849311fe07f475d8dab16921d24115847514362eb44ea41fd91823b820f3c0a904d203345fe88790766324c3528af9049e124c62780890cad03360f380cd04d202a404483b317fa1a9457c8279096e12ac0fe8385071107f621883f719ae112c0fe41e781521a9406683b3011223f2066c0a904d22ff425586a515f2022406681e7176e148454441e79936291c3528af917fa12ac95f827104f221040f38359048a1a440968305161e1b5c2e284870cc9079e52385f10102079c36983f5090e0152066c269015202240668d530ba6354c3528af904e209e45fe84ab14362eb404080550eed033613480a90d4a2be41388279148e0224066930703ce313c52386a517fa2be4255893106b209c41218afd140204b435a8995231224f2066c99311c20ecc13480a9019a324c0e186a515f2093c5fe8493189e291c29188ff0e51264e054841504d11ca67a288c11e85148e77f88c11df910563528af904e209e45fe84b70956313c58e808107ea105429146c187be169a139cb6b0d4a09cc22084850e521b0457341cb8916110425586a50396029412390a492af2dac61f838692a31a941db4945831e0e7c531493d87160e242558054827313ec09c491b9876383a45bcaa31d0d1abe3a7849306d21abc92247f79e4e32e478340a9948e0b7405487f691430dbc453925b1b4d02a60548ed08fbf0f945c0870f0f2219dc1d688a08afb1e445b740a981523692061c3a11dbe08c475740a9873e02a462d88b68153246c74b86971dc20e7c13084e506de0c7440c8659114e25048e7837307b20f6c3a78493015202ac1b486ef018615f46b187bb0fbd24862ca83ee92370e7c45bcedf1d5e33dc77047f785ba022476c47018d3a1c04237459386de231445384bf071646341c783fb06ea31241e1435d987a30ba060c3df157102262ea80890182164c3fb835d1236070a1aec62d06ba3c8a3fbc593116e1fdc48dc3b3003e008464988791da122de2c9862d1db60ecc31688b71926406447fcbfd148a124c127879e916f21e480c4863979e3c8a2c9c62d0b261a847d788631d5d164e2c987f71053006c00f8e008fef)))) (q (q (ReplayFast.packedGroup 6 0x1640268fb680d712f430a80a300d500263528cf10012279429990c7027d023e13381650d4a071c3c890ed1226214424991170f9a2dac27f873d0576089c04781e11476027c56140598002013c03f805906de229c5538f4d0a6623b428389b080ff000402780c300fd028e05184bd0c2a2dac28f871714fa4aac21840c38d4a2ff43b784b7015a03444a59220815b103c916407f8002013c02a80c3039a01fc2998615015901fe1b3807f20c2414c5e48f7e839b030c02c8055009e00040e685330c2a3fb20e6cfed1ebe12f430a87670a3e22a438b89568187000402780590186073429988ed13620f5c23a8a42839b01640e68001009e0d9c6788235209e3c84592824f192108d611a8000839b00046278f148323459c17387aa81870d9c06182f7046a413a09cc5331035030e27287671ebe14cc47689b107ae11d40a8407f897a1854035c52904e5016602a804f00021a945148a2f00b201ac47f8f2880d70f1c7bf40598d4a2be41278bfd092628bc1b382450d4a0f1c47f8af9049e2ff4249837900b21f4c02940598d4a0f1c7c04055809e0644000404f80aa3ea402a8ed5009e015400086a506823f82027c0550002013c3528af917fa093c249821108ba0de41d7879f082a324a027c001189e01547d4804f00aa291c81e404f809e015400086a500b23b141dd8da880b3015481c80550d4a01640358f1680b3015417b8fe0809f013c0008a2900aa40f2027c001009e015481c8bfd0d4a2be4127849300aa1f4c43c903e809f01547d48c9300020154027807f00b23bcc14484bd029e030a02ccc93003a1d9c4548059018612f484b900117b237e2061c6a5018501fe0278055154e3a74762826717e236a2035c3bb1b6101660198fe0809f015476a800117fa1a9457c824f092601543cf8f1c80030154027800106ce404a000c055009e0d9c76a804f00d6013c523805506ce40f4027805500b20d9c7f0825f00010166027805506ce016403f80bd802e391a03fc36700aa3c7462d8ce120750166027836700aa01647d4805500fe0d9c7f0825d000101fe02a83671c8e005c2958ce10fda40ec153885312b901ae02a806a8003375c0c080011c8d016602a804f06ce01647d4406b86ce3ea202cc04f06ce324c0358055148e0b2400e82e900b24bda035c04f00aa291c02c801d05d221d41b3879f2376124c14b874f195a1a5c84d405986ce0732027c04f1da20164035804f02723c62035c059009e026c03f84e50ece3dba02cc0552026013e0278edd009e016402a80bd1f910166027805900d604e4792407f8a6623b41e385c904b501ae02a806b1e690166027805904ba01fa12dcbf521fe106c12d407f97e2377a02cc04f00b201fc1bd8a472146402c1688f93078e1a5c850850b05d2005c74542d1803a0b2427890d119f60b4203fc04f00b201fc2128fe90e3232e400b8e2b078e1a5c744407f80b2013c1bd906280b3013c02a9038809f013c757804f00b201fc09c8e9680ff01540358e9c80b301fc027805905c10d76118876310d10b865238ee080b3098417087d307422d3c249823105920e2c1c6874f225e106c2e486970792016475542e186f63b8a03fc04f00aa3b52027c04f00fe0b84189c1391e0d0b8603f805500d63c2a03fc2e10626291c1ae8fb5013609843e9871909263e643c8837b19021d3c1c5838d225e172403f83fb0836163421783c9009200fc2368a0d0a661e121aec37b1f6d0c4e02a8fa8809f291c027831306ba291c09c83f486bb0154592806b18590c4e170804f809e0d7418981391e290c4e1ae804f148e04e422d8f2919020fbc0bd90dd02c208c4793815b0a660c4a22dc35d02720dec0278f2a827312fc625912f11b246342e4841b0d4e14cc09c894a86bb013c02a8f1d00d7312c46c836f00d60e3c453835c809f013c205c719061b005c719426b86f63fba12dc32b0ad214f406884ab08d9013e027825b04d209ac523830d1efe0f1c34b83fd997241921e3c83911da14cc3a785cb08e212dc1e3898c861b007416482e910ea33ec186426b84c21f4c38c8cb90926005c3a786971ca109a638c80171ca9096e0278a4700aa096c1348719002e39d2134c26119721f4c249874f0d2e40ea12dc055207d01ae235838d225e2672027c09b148e0154350837b0e9e124c25b804f19264a9c29a80930655013e00e811b067e09a43cf852b11520fec20583fd049e098412d880310220e240bb81791ac2357c053838f02f606fc1ba83730a2e37e4027854d09c601ac13544318746252a212c01d0f110fde34e85ca87eb071c5928a6504be30921c2c53302b50c5627c85fa86273204272817b1096058411885471e06316c7be42d185920b4493c84ff02b64282186c2c905a213fc38d42f784ce2c92170c25d16490aae298860d0d42172c1708ba30b8212dc2c486bb0b361db420783cc854f40d40d18dd685133b140198eb484d31e7c88e82f683df0b946048176839b098481e40d785762d3a054c2c921d102267d686131b7901be0a7837480af0f842e14055811201bc0198eaf00aa0224037805701ae015c054806f10f233c404480330d4211741bc8f07181a324427f824f117d035e0198ce91e1d015e04483b300de02a443c8c930236007c27b912b00ae015408440a9803e022402a806f00661a841d980a9097a) (q (ReplayFast.packedGroup 6 0x124c214808f086e13943018815128e1f7405586ef23c604643c781bf00c619ac4c88690811f099c21b84e5128e1f74530857680f700040448c1b0926028c04f8131021202a4047800f8852003c03d8c1a826300042148c1b096e124c564838f06ce1a5c4238853153e017c0308119037e04c43da81c19e3a107479141319fc210747f340a99e4e3ca4790825f1181027e0518089013e02a203dc4930c8200f403d41099fd63c547f288091fd902a60008429001e306c2498641007a04240988f031e5202a4795413184ba01ec7bf8b4720d101ee12e90e910fa28f41b783a1063a1eec40b90b7015642bc18b81ed00f504267f78f151ebe23ac7f6409f8002306c2498ac9071e10a4304809f021207047938f2902623c820e0c0331f5a3ed412e80331f662cac6de41099fd63c547f28fed0bbe098443791bb1f31027e0008c1b096e2b242148521013d02260448f190112042480b901f04ce28f40c48dd28213028c7ee808981123ca405181091e2904c64e58dae82133c8427287dd13b636ba044c0a301123fa4827810920be2a3c7d841099fd20974084831306d240e2084c10905a1022617380a301123fb4047d05320ca2a3c7da4089814604c4173808f04c228f44bf8088811f09847f58fe5011e49ec249880882630b9c05181c102623fb47bf80ff20d104c617380a3038209840988f771efa15f47c0408f811e3fba0e0c375038208d481e41c186ea1cac1b080331f5209848748a3d086e0c741d0829b102a42dc17591cf23c607140e086c9196a0b321b0c3751fd63f947af83611fc10dd6000841f0a6235fa1b0c6a100422024249847324561e54719431390a6000429988ed06e244fc44442e781460b9c429869706260d821b4c31d0e3242dc00d8d932446392a1b0c0010e9e0dc424984ab096e308c54f83b10fe2018408c81bf0f6a3fb443d8fee8627000442992a708ea0dc41c7806e85ef38cc60b8f9885cf0b8434b8001083e110c92c85c5096e2f5c28f8487079e159c67a42e183fa3dcc27287d51c8d08d63648f7e83fb178438c40ff84ba2d1a051c00101fe028c21491790ec9028e07f81b7014640e40fe801b1c9d07f62eb83df1c9d07361b0800081ff00040e6841f0886496414480fe839b00045bc80a32036028c0e6800116f240e48308f25209e08d41b788a703fa415c92d8dde839b00045bc80a31e4a00045bc80a3039a0b467bd906311d641820e6c1cd00022de411ad05f19723ec20e6c73900022de481c8f7b20ae00840e140c393362da431b40a38186028c78c41b78ede08d400040a3818606dc0e680a31e0609cc168428b851604cc08142d19e523cac79384e51902212c0bd857b1e0d073606181b7014600047818f291e563c8421b836f19020c744a388a702f623dc3ef8f270d2e214c3a78c2306e2124c2558c9d071e457433b844f0fe21a2c1ba80610e1a04cc791847503a217443c18a130db1030e0e68289018631ac80940c3836e0734061876f04e60a2414b8fb5207a419428582e90557006c72942738ada00020fec261074208ac1b788a700021a5c42985d10e9e0dc4249838f06d239a41ba40c3839a0a240618001036e073414482730c8207f414b85af0b6e12ac3f083710e9e2d5c1f885e70b92266a0fec437128e098432080010d2e214c2e8874f06e2124c1c78aef0bd2087c0fe8fb684e7073414481b70c82183c1398be10ede0a5c8348fb520b641943b1823110d2394a14bc00104c210dc86882970fa60a9e249838d0e120f0214bd06723763eda144c001088617241e3427384e6416c81e905306de0f746f188a717c909ce0db836f04c219045ab81bf04e617a482a8493220a10ba139c273206e059c81f4273914e09cc92d81671bc909ce453905d1f5e3774217833b076a2f9212dc607088507360e680a300021dbc6498235883e110c056881d0b922f6a0e6c0a30002324c20f9259071212ac3df41b7836e190405182ab0d423c0c0e686110c0a172c08782279e3a006c48d836e839b190415592a708ea0dbc4538f1d248a3c8a0dbc6410556028c0db90131ede407c9538475039a405c3168629203107367d292a708ea24ac80e87c51ba506de05181b7039a3dfa0f0cbad069907367da892b07f906de13086410556028c5a782bb1926064629a89c3254d028e0c881b701463c7478c8f291e560b2406641b78322028c78e8f19004206dc39c87f6836f070c791419181a6000420f844324b203fe2e484b717ae147c91040a3814603fc834903d0a2623341fd8389071e394c09fc3df0eb6142207fc0ff18262f2c7d240ff814604c434b80fe8263098467f83a119820b24118906681ff028c13080d30e9e124c67f87d319822b8460b903e819b144c2ee40c3a07a378c8298ad31ca5028e35080d300022eb43a78c2306e212dc04fca9f0de1023e7f28fed0afa3faa03fc0190e3101ae00b8e2280b30ad48994055a4f614d40db404f82620e32004c01719c1000602783670002002402a805900d63b8202cc0091d5e000400480cd0002013c004805906ce3b743528ec117fa215c57c405986ce0aac7714009809e01fc00480590a6618547da40598002013c03f805900123ed430a804d0a3e3ed47a784bd0e2e1d9c07f400986f200040278367001201fc02c809f0626013436f8191011e34da04fc07f009e) (ReplayFast.packedGroup 6 0xc4e00d8e2e85ef0a1468242f188124a62173c2e705e210f47de42f185ce3ea47cc8fad09ca1f741f788f30c1623bc1ca83fb109a36f2173c2e71f510bae204801d11150b9e7cc8fad1f623e9c6de839503120dbc34591ed13690b463038b61125a0f42166c39b10690abe02c82b5050a1f244bc42ad80e6042438c40738e32006c1568ad9063a0fbc11787ed11ee43745a88e4b00e6496c14b42ad851e1c620a4c29f006609941bc82ad055e41a44028477030214341f78bf106de10dc53287eb21ba096412e825121f625843ec91ef25c608bc10981eb128647142ba84a911ce469c62380c702920032157c0331bfe14341b788c50a12367a156c25f17e20a3c5e542a78a1a007c441429f83ea0dbc084833a827f0aac834813f1ca50a6e286883c85172ab476f42378ec21bb20fac1f504ca175459a836f063a10dc56c90fb168225044b0847908ee0a2c14d828d0e32006c15588291caa450c2868e4f0a2a1e442ee9175046e0a7a144c975025e0764144429b979e107400d838f194a3952146c28d06de2f341ef8e4c851709941b7872d22520a6c1458a190eca3b7a14dc61104ca44a438c801b1a5d0a2e132836f168211d456c822b0e5a44a414d8bcf083a006c1c783890e560a2c72884170b9e1a5459186db0e421dec1e0429b8e320a3600d8e4c851720a414641b592ea0a2a039c39f083a063c1b784e5063a1fcc453872d109623dc5f28bf322462af42f183d905e619d40da886512ce01cc008428d86de2f3c5e683df053507d614681f51fca2b4c71941f5851a099400091291796007c00d82ab18ae392c0028805031e0e7c23c8477083a0dbc2728d2f0fe6229c87d884b1caa00445f292e3224607d421f849923950a6e7028e070e72382214bc18f073e448c5f280110bc62b7443082f0851b0a34147c01b1b250a361b78bcd07be364a144c5390abe03ea139c9d702e909960008518849b450c3b242458ba240da11ac50d0a1107f600d803a83db006c09f41e198ca38ba09fc50d07be04fc92780dc8397452c10c415588f60ef205bc0a11e0d003e0f683188003003c627800f097e000492c81cb016e05547b941cb801e12fc0008823071a0e2c897842709f609320aac0b720260554000800f097e306c05b88d9071e291c0378475185e13fc81f81c58592064681c85dd207902de00784bf076600040c8838d084e0ab438480b68323003c25f8001071a0e2c63184270b5e337c27d882322f50556674800e80f30f8452b400f948e01e4000800f0d4a1d3c1a684b70ede2eb40fe842903c208d203cc00f032201e481e82ab19b6394a0a5c2ab207902a61c780a88213006c71940899b0e13c203cc0890212000400786a50e9e0d3425b8079048a003c352814b0e9d022600780010d4a0224084414b82ca08d2084c00f0d4a01e40e580010296306c249836702120eec6d78ddb0ca637820a5c07902ca003c352814b0b4a16bc2d88bad134a48840fe894b046a18ba0a5c00f000201e40a587cd16d617d424283c101a20e1c92c81550a7e00cc0844155812e1fc407c812c8297000424984ab096e03440a586c3089e0dc20a5c00f00f21a9408480330296305c0aa4079801e1a9400080790e9e12dc1a681c5048b10a40fec5b10d4a00044d28bc0838b07f403c81c5001e0004352874f069a08d62d8800f0d4a00044d284892442157c11a8d21045209942ab82e300ba0d44041423595fa079404c823f051e0d4419792e883fb01e400780010d4a1d3c1a6876f03c32be402c82790d6a03a20e6d03f0fa640e20e2c00f00021a9404440e995f209c415480e9010106de0e8817183fe05d203cc00f0d4a00040b88f991f5a2ff45bc8af909263ec412788c10fa63ecc03c8fb682e3003c0b881918002207420f8bfd051232742d88bd682e3003c0b88191039606dc81a8921207506de007800102e2072c35286d1192626940db8bfd16f22be41b884ab055d06de35282f6832306442498bfc832300046e38a4516f2093c10f4171801e21e417040798a4201e45db4155a07e3c740989038829739547078e4f0263099c3e941099c5e25447d440a989ca1f74133928113a621f2051c45307f101ee62389370871003e03d800f036e149c809408f8036390a007c00f00f600040478c1b096e2b241c78429036e0d6c070903d20b60f741558154801f01ec0db8001011e2b241c7800f0852306c25b835b01c20702007c0a3011e003c00040a381463fb405180a91e290386160833712bd02a603d808f01460004564838f036e17547f080a9195a052a054c5d501c22c22047c08f00f606dc81e82ab0e31023e054808f04be01ec000876f01460a347928131013e3cac3c88109054e0912084cf2b02123c0a098c0331e0d02a6047825f00f606dc051828d015204c4139876f07420a5c82f82311f6104c609880008153097c0b8809f00d207f481c903f1ee61e44054417180663ea431686a104be07341b784e50742229c32c8f790d5e3df2047c0a31fda028c0478f14826349ec953819109260d342b282bb14de49e408c8a58811f098403d80a3051a00047f4808f1fde1e4404f813102e23f845af87d282e300040b88fee82633fbc7af810980d202a61648b86813f459c2c6838c811f0004350808983c21d3a03dc07b1e32000403d808901463f7480f82671836))) (q (ReplayFast.packedGroup 6 0x2b620abc58102ad06d60bc82d9066209ca099c17914be0d240da40a78a76028c0488133064e04640538133064e0464320831d10220c0c21a849f0772098426c43278ffa040c1a78351064e075c68543038d0210d2099cce5098e046409982d9037e0c0c81785471e360d5c13085cf07ca0fbc5a78b8116a20aec08081110102066454587230cde17fc326838f0e660dcc232908286070b640df8cb9063a0dbc56c881121f614bc109855709fa119c26583028aaf1a04793452f8c8210d41dc8cff207913f62e7831d21720f945c082bb02020444040819915161c8c33785ff09ea19341c783ff0e66243479c44c78ffa075c1394091814614ec320809123c2131c27f852f0f62155c08c80f50abe1c4c56c854708ea08ac349809911e22bf427e87028abf158465c871315b20b9423a822b049e02642658afd09fa157c38144698a4e11a44f945578c8247843d8827303a21584389836f15b2151c23a90fb04561a4c23384930aad158665c871306de2b6423a90fb0456119c249849f0aae157e3498f268aaf1c2c381828309fa044404c4547997240b2263c09123c2028c29d86410ffa04d43d88415049e131c13b853d1972150c4c383712059150e1f78b4f21ba0aec0af810102f6044456d81748a7b32e456c8b4f04560aec08081130222024c56d828707f62d840228f2706e21c7c46a44c7a3c233941b580d78102044406b8100882b05e4478805b15fd029e78d8437205e12841308d86812310540998119014614ec16c81d100b6024427f80f5014e131a1abc5151e35029e65c871315b210dc23a822b10e6026423384fd093e127429e88011e9502461ea83cf0b8a172430383d7014e024c04881210db632e421b881520ca40b424e891f0a8604de3e98f2a814f040415d82df06ae0c140538349130e05dc0bd8d1c814f32e456c843707de08ac40a887316a22d3c2a18547093e31c409b80a68a8f2f446d945438b92171413086bd08ea1b6c793444f822604441fc8081089e06642fe453d89c60c0a20ac0a304e6075c3fe84ff082a131e78d8515205d105621b887308ce127c181c49d1e51028e09780a3082a02ec051812f14121e9413981d10102044407d80fd05760c0a20ac12f0c8233949068a090102044407d80fd05760c0c56b84c70a7216c44b58b02860710549418b10819f12741ff82ab0785028e097830309fe149405180cf017702ec4bc87a503a20692067c30309fe04bc25e834d049e0a0406782df01f602140dc8822819f04bc08880d701f5028e09784bd19ca48345048081022203ec15d80a303722c42051c12f049e30842498823019e0b445b080d10146019462187f108b217144c7453b8c8214d60ef8fa68a4f4784672836b15760202216c4ff0859148e0c78cb6891312240db4519883e12dc242c41f0712121492c44359e3a3ca479584351e49141e84e8f3b136e37ea26cc6ab2121001e26c800689f743ac0ed8a0116ae082c8b044f98bb6392227ac64f063913b68fb887c89b309e413884d889c7127c21b804510e617ca26cc34916090c5618a85fc899f108c0ed84bf18f10a1e8f08a3f02f2297414340a39886028c1e844cb893e150a25fc06117da05d2093c103024e03f225ec5a908424a8a199c4a101120ccc441440d8ece103225dc42f21ce01ba25bc38d02ae2a6225ac27b03de42f2255cfa9036f05742219259083e17241c48af909da09ec0f284cf036e35d42bf8ad1079d12260ae844324b2107c2e4838915f213b413d8157099d0ad615a8080820f2ad41068c9e816f324c578810700d2122405b44998712258c64e448999260b24681809f176a1e447da44878b0214e2242c12f06061fc4292899688ff13d438140578036015a235c4a315dd116e299859888a70e5c5ae443f896a2c4220dc9eb083510f623d8c68887322c48f3443187fe0dbc4628672885328c440c891e8263128c098441d850a02ec4bc82e51a0e02d20d7c017035d106e5bb8333150d10562bf85390b5e132a1fec58702ad077e0ef8fb087b30e54207437d916a231c454837c83bf077c1ec86a108290f660ef83d907fa1a9420a43fd9f6e0ff47d24417872e103a1fec3fd0d3a105620783971b79103e18e90b9070249fc03743fd9e0e3ed41fac4a310f50f661ec8fa91b7a0c4c4a643f1972636f21ecc3d91d5e10246868dbc87b3077c1d783d91e9d0f8634b84830c450f663308718860704bc4ba918f06060b7c1938af4879325d48c78303175e0b7a1e3c4a311090f064d88be30f990ef6299847108e613ac269858714810ec623a84ff11110ebe2998687231e36042368471022617242b9438791de3c321bac8ef1f5909061208d5885eb102417a43718c0e446a0efc1df1f610806249836883bf3eac0ef8f071b7a0e5c45d890c83bf36f40ef83ff1a19077e7d581df1e9e38bc6de839700321f5441a8201115212747cc89ab14e63ed431f8fb323da224c44842018a5620d43f68493093a0da47da41df9b7a0dc468683fb08123abc0978ab3188608040ef832917890dc66de8d0d1f5236f41cb83fb08123abc5598c4303a238bc0418453027a47b40a78a7286d30a14312897886c3181c2e6911286b729fc5d883fb07ae287a1a6c12f24ca2c4219bc24f174d0cbe2c28beb00c90c662608a68862f1a74371811d05e906be03381af0a55) (q (ReplayFast.packedGroup 6 0x395447c903e800f00bc00390250cc6057478f8dd9136e4122003c1d9000e002c81182211c89002e017866302ba002c06e81db21d609cc0bd8135039e0644500820d0cd6199c1fd8603008a0fbc86e8f2302be06c470740dd82ba062c24f821301ba440c72740dd87be006c06e42139bae26dc81e418b82ba10d2005c18b03b62f74139824f0232002a0c5c18b042640fc613906284273a340928e7683173ce470f8c271e91001e0ec8007005d02ae1eb8dd517ca409a003c66302ba02ac0e8800704263c6c817818b2059084e10984d5093e1edc40383971bc1084e7948daf023e3c9a055c4cf0cc605740ba817904e605ec1278119044a02ac78d902b205e12843e940ab843e084c24f80ab102a10da109ce190426387210fc235093e02ac044880f21ba2d440af802d06e60e5c10f8de2846b3c941098f28844b40c4005d0691e56379424e800b18f5084e24e87d283b300bc0ae86630a6a076c8758273026a073c0c88a01041a19ac1fd8fa7008a0e1a0c8cbdd04f2076c48590eb0cc6057467282a90692090c0888235020102462678534805f02440c8802f03730994819402f83220934048844304b6107c92c8519090a17141c484b100b200bc292899707463eac72490430bb641020c8c1910122392481990251bb20f7c00d82b68323024480a8091099e028c0c881d91c9240946ec81b906e20fbc633904283b30764822902520920fd478f41d98a0e42120c8c12f097a024426787a5141209cc0e88081022203ec15d83051306064405d8933014606e665c904683234a0c1a640a383be3efa048c0910322028c810901301af07b472140a3812206440b280a317ce06e489481d90426391c72880d70559084e5f381ed1bae40ec34980d7206a0e7c0c785db048a298a06bc52701ae123c29c40d786d6149c04b80d683b33954110903e83733edc7178fa901eb0f7c61440a3832203d404884b7014e0fec21381bf03ae016c3fe84ff0a72028c08991bc832303d4048824d0886096c20f92590a3217141c4849309620164216802fa5260f3c0178c33097e31bc672836b089e02644c1810081eb02441268769025e0f24139848509fe07640df82890a720aec2d88b0307f6028c810901b1246407a051c24d02ca028c14f8191207d028e7db8fb112463ed2048c0a3012203d4808901b03b609cc08c913117ba093c78c849f0996022427f85a102af390c00d901281eb02448088091014603d421b881510e6055c0dc84ff0a9e3c620dcc6930c8247842638119026a1ec4478824f0d023c620abcdd3203a25dc78c40f5825e0f2456b84ff0371028e0489011063a42e46e98c7b203d024604880a3044a13fc0ab82770426076c5ee90eb04e6093c0bd811901ea08d411590ab10da437413a81611f4d09d6265876b1e0d08d626785390b5e156402c8098842747843d8902b09fe077c13a91e109fe33941b58469010204441408f25093e119c46d88770e7e084c11a42819e4a127c2658c21023246f213bc12f0f4a0a148988ad70176283c249811108ce03ec46d82bb05fe0c1443b8933046a077c7e0423599f6417a112c091036a40ac0da80a30122089427f81b5046909d68278acd1e4908d67928a2b072e377a112c157069a0a0413a812f09fe089415d80fb02220214040882303a233942498ab3209e119c1fd8395106508961278c21093a41820dac1db014f06d40978272814702441e480a323c21ff409a80a71f4e40ac0ed8bdd21d6297c127817b0ed608ac118902d0d26035c500828706b2106416f810102260344246871f0dae1b642e8878a81af4784672893301020c141878100814f029c1e480a323c21ff408c809101ae08d413b81db17ba0a1c12783fb044a383c47c8f1c84ef413c5588f24846b47843fe8119079233941b580810222040415d82ff060a24cc11a8bdd21d6093c0bd821b0ed621bc11888110aad08d67928ddf12ee417a06bd1e10ffa04641e481df03b62f7412780d704360aec08081110506480414381cb87f60dd206bc86f10221a0478340a78792028c8f087fd026a02442d087b1082a40ac13b824f0b4247843fe83c903be14f42d081df049e046467282830222040415d8541060a086c499886f1022029c865876b16fe05ec0ba805b07aa181c45b40a783be08c43408f4681470f2404881b503b640ac792849f18b2377a048c0a70122028c29d80d70c820c0c27f91e102ae14e43d885af0b62044c2ad855d0ab2016404c822b192a072c14381d10b5a1a3c0d2863b02ee093c2b089872195072e32091e102ae1ec427f8ce508d2158439f902d11b643f206bc641014e47843fe81350f620244051853b01ae072c11a8547086e1a4c86888f104ee0cc211ac53b0146024405391e10ffa035c0e58641026a1ec421b90d1066209dc478869304690cc60e88adb034a04440bb8c8b0201072e1b58adb0222040415d82ff060a24cc11a902d046211ec67d85450e7e072c436898711521c3486e85cd13562a740b0423599720c7485c8f27077224341cb8df681af47843fe8119147e05e40ba824f02f6035c672828707f60cc4813854707ca150c3498217130e1744531839f1be637d411a8d968663089418e90b9064f25c46d740d782f2093c51f80d6860725ac24340a7814e0244051853b02ae14e42d781130ab2016416cc0990456) (ReplayFast.packedGroup 6 0x1df43aa411398ea406a06ec0912022024402d9013203640641ff836f118a067472140bb82f625e2048c0bb0122001c7d387390a8d033e8f08ce506d61c742e7808104961b5205dc09101763e9c8148a17205902ee02d8091000e1a548118fa7205202ec067902681b340a44c386491c89033e2ed8e44817740a41f7891509ca173c2bc873f08ea08ac36d8987046d024602d8007012203740db80bb1926033c06c81db134219fc3418a0081b31ce4010850f18ea417c60f81f0819f001c6498605019e076c5ee90eb049e05ec39c80d90042280434186670cd21e3c1fd81231bc61f5c82940d98c8a1e3c09181dd20c9033e00380cf1925035e39c8006819f0084287873918ea418482f849d022502ee00380dd0c0a033c34d91e10176076c5ee90eb13421e9c52f868313460b4c3ab40bb81ba001c06781b70122036439c80bb1972035a06cc69b23c21814672836b05a602043bf875d09fe036439c87a301af417c0928f26819f001c06e80cf03b62f7487580d714be0174105812709f61814322867f0b9a1d0c31b82070c69033e0db81c5000e0dbc459818706de43ec462812f04e6074408a80ce838b0dbc4598187024a0ffc193411589fe04520dbc0dd0122016c0db8006838311ec16541b79bae0e5c39c903b04621d444d5413f893a201c16541138462430c6a440dd80b6001c06e81db21d6182408987a7015e2cfa089c1b519261b240894123893a048c37740dd80b6001c06e813f05c106464139056827f062c1b790fb03220ee409f4191850a04bc56b82e5092646fc08a418ba06e375c1b788a713c6391a06ec05b01ba324c089850f0042065463a90608227375c63e903c81bb034c002805b000e1cac089836f116603740c3413f9b5e0e5c0e040dd87fe0dbc87d88c50772033c27f813f12ea0aec5a7824f01b90456097811512e9061e8308c7b1bbd04fe791819d1c1d033e0678466822734246eb903d093a065435e836f129e22cc26f8399070615bc28d40bb825e02ea06ec34d07fa2c42048c00703be076c875817b012203747d6811313421e9c337880d0fd1044e0ef800721d6076c52f80dd1f6a3eb40bd81a51b7a1a0c1028bbd099a3eca06bc1db01ad03760ef8bdd049e076c003864505821e9c1fd87391f6a28447d9409183be2f7412780070c12076c0488b3f0f1e1e9c21b8fb5128e1274377409183be001c30490eb03b636f463e80911f6903660978858815f1824048cc732291016e02d901500b64094267805b0146001c30680910e72411c6ec8231157e1be2048c0070c1a410c7248dd9135a0f9c1cb809125f6410411880d88123061c891405b8122001c02d90110c1a0374630860d01ba3914814902d0bb61114813405b815e016c003860d1c86044c6e940af80b6024405780068227006404ec397013a0ada057ccb9063a0fbc1b790b916a202bc3e78e50815f183422286950b9602bc3e7810e815f02bc1eb83e707a211346c940af8f1a213a02dc05b000e044c7b7860d0a6e29fc5d890ff08420fb406880af027e0a1421f41139ede183429b8bb121fe0fe4089918f015d016e003805b01210376118873f0309016e3068cb900b6452456c84e307de08ac86e8b5101ba0dc47be8611158e293c5d840dd8c1a1a6c0c5853701ba30d4672836b1375062e44e815f02f625e478140dd8c1a14dc5d890ff07f216bc33c8113055e026202dccb90c1a016c39c80dd027e36e463e8f94827f14dc053812f12ea074408ac7a505a50376271836f0c423d2a02dc4cf07de2d4406e805b1b723e444f18e2c80b7183429b8a7f1762029c87f805b23fa0fe206ec3ef21ba2b64115860d0d2a172c06e889d02be05ec0ba817703ae07441278b4f057648ec08b877d0d960ad404c40dd8c1a14dc53f80a7186a021a06bc12f22a902de23d8972815f138c78c40838b1a4a4c3d640078106001c7ba807f1c91020e00380dd0106324c05780b7166a14440ae802f0a2209ec05287a3207502de59a903e815f02bc00380dd0106324c05b80d71a062cd480980a11e39035e288824d022a052406b4115838a404a05bc165192640840508f2b1a060a7c81f40af81ba020c0038c93166a001c06e824d010612ac7db8fb1016e3e92041c0dd000e096c20f81b724b20e2424c8493071e258c1d28ce5010635d403081e50b16075c0bb80d1015e05ec0cc8081022a04fc0c581911a563344468847521ba28da0c8ce2311021afc7bc418ba042334423a82d8827f3edc5cc8f4e81bb037400382e081bb001c26780dd02ba04fc0c58511032240bc81585dd0f460aec3f3902c831705740c5413f82ba3e048188e5520d2379400c849d1465037626780070a6a083409f84cf043e14441108b17202240ac7228dd50142333478d902d12f20dc40bd902907ce32dc28e80dd204d0886288807f15c2390c6c98ccd072e39441b784370e2626d434984750b8a336210fcf711ede388c6da836f19720e5c4538f7d14e60dc47bc420d827e062c2888191162e076681785dd205506465d0807f1ca5062e7b88f7f1b6a19f462c413f9f0201fc72a40dd88ea149a017cf1d0a2a40f2005c0210e81001e017815d0cc6001c24484b707f6002c72488f92065002e017815d0cc6001c25b83fb0912093400580dd031604fc81e418b8942337481c85ef039903761138e0e8017))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4481b9023206a2a5c723408780ae0144003869700020454003800101ba001c0518001010e04cc20b902b204e148c814413389ca21dc6f282c90436093c0bc81bf1bb637740b38dde8147001c00083af0779015e00386970b9e172c30780070d2e339400080570146045680884171ba5028e34b8001010e028c06ed02f082e378a051c6970002028c20b9031162e40ac19c85dc81470f9488b815b09fe377c6f2890516e9021e0008f7100b7105c6da40578d2e00041d785330266222423981d709061ff409a84d280a3001c0008534800f021c00380510c0a015c39c8611049a16ec02d86a316e602e42e581e703a205d40bd80a301ba045409f847b06ee2f1c452822b10e62e540f88c92827f2b1c6f08125829e2f9208acfb301d311ec0a840dd800e014402d86050d46172c36080a2819f0f7c08740a380ae001c02d824d00a2181405c8b730d46172c0f381d102ea05ec39c86110b7640f46eb903b0382332c560405b800e014402b87390b76016c067869b228a028c039901d1ba602dc80b40cf80b6001c02b8051019e052463540cf8e7216ec051c49b2025016e003805700a21ce437e85d880a3015c00385bb0372028c02d8051000e015c2dd816502ba406481b82ad2252033c82c40a380b6015c028800702ba028c1ee80dd1722390a06ec05b00ae01440038165055a44a406780d794aa3942051c15d0b76404c894903b019e40d42ed8e4680a30144043c00700ae16ec0dc4051810e015c1468050810f015c003805b00a205940fa8c6b0d462be41389159010e286c04081d102ea082c03083fb07de23e45a88d9324b6392a043c087000d014600380570b7640dc02d800700ae16ec81e800700ae16ec21b8873063a25041f7891516a243740519013181e3c74250818700a1028e00380570b7632e481d8e470bb60f9c0d883cb14e640d430e809182f60e3c2e7866f0bf9021e3518c0f22b2286c074405b800e015c2dd81e11f510146272884b206e391c81a80511bad015e003805b010e015c05181db17ba43ac8e6813f181e09e40b8817b01221e3c812904920823c7c823839509462c1a051c087204a411400380570c0a016c08a9041014640cc4de8dd88147021c003805b00ae181408a90410e72411c0ae9049204a028c6ec8395157e063c488927280af021c003805b00ae473460784cf204a410c78f90492066128c1ee89cd1bb1015e0439045204a410c06b903307fe015c72440d7810e410c003805b0146183408a84f92081021e043800700b6057406b8bdd21d6303c12780dd027e02448178f1b204e051c81640dd81ae2f74127805b000e303c30481db02ba021c8178f1b0942037459f878f024722b437740dd81ae43ac02d8123000d035e02d808701ae001c06e8739205a181408a902702ba40bc6ea847b0f89037602d815d010e035c003902b205e0cf4439894701ba408c6078f1b0942061c06cc0d9204d03760ae902f20520fbc48a90dd0c1a0454813898501ba3c6c28a84ff163e35fc1eb84210c361d842a540dd8d461b841158abd1ba9021e06b800700b645640ae808703b62f748758c0f024a024409f817101ba41948298aa11e510496043805b01ae001c092860903b62cfc60784cf02ba037481e83b91e5103763c790eb02f62f74127849d0dde24fc86e8a350f1e2f7412781db21d619542c8820b00c60fec06e4125800e016c092808682e318243338299134504fe607860921d62f740ae915919ca19fc2e682a90caa1dfc1838636824b43ac091cbdd181e05748ac8a1b0551037624e86ef241e2522043c05b02ba035c00380870c0a1ce408a80dd20c2419482981231e52127c09283e92079048e0ae86a30dc208ac6f1818f09d10376003805b010e035c0b980dd093a048c649849d06de43ec4a9813e8247181408a815d172a08ac0e2812281bb1814310815d0c0a212406e817103a2079c8ab823f1305037606e865482e7001c607805a824740d44558dd6810f016c0ae8007010e048c830903d06de04944628f29181635cc6494123800e016c06b808702e60fbc86e836f21f612740918c9312a6233c35e4187a2b21a8c6728af90caa093c138821d0dde02043c7830b240905ce5db81d119ca0fbc86e836f21f622cc24e81731926254c81a91ad1bad05ce5ca817184561f8a043c05b02ba035c003860d022a021c830905b20a619c40b8906506de229c54a417182ba183408a9053176645645db81d11302134479481ff14a6127c1078de3031e2c2a043c49d0c1a04540ae86a309c60dbc1f788b321f643740b88bb70caa079c1158d2102c205ec0b9846709fe2c7c6bf8cab010d05c60e881711e4246b46d741718dc2223c4bd4123a2b246645ca82db04e208ac0b0817b02ea07440408309237e040208ac15d0d4633940f38af881bb2ecc0e88c0f02e1035e7d3800700b6077c60784cf1f520ee478340918c122edc2e887790d061ab202dc091202a0374048805b204a40cc7d590eb02f62f74127811501ae07748234115a0860f741b788a717a2376206ec091204a024402d90452066309c72440d79626001a048c091022a037406b856a822b024402d901281bb024402d800701ba404480990191f4a0454505901c822b406408a901f07ba12744e68dd2822b1a5430490eb17ba076c8f0913113421e9c4d18b3f08d2) (q (ReplayFast.packedGroup 6 0x212c116822f058a364c1cf818f01aa2f9489180110bca178c03681f70f7645ba06ac18f073e0dbc27283ef114e212c4798924818b05941568dd680ab207c02a40af80ce0d8a047c00104ca3bba01dc1ef02f10026004901100123e9476886f70076407439c89d920322b7c2ed8e42807700ec1b74057803a055201dc00101e64052004c0091d5e00ec16e8fa880773abc6de8aa71e9e14dc53f8bb107f60f5c71789ff002e019c08c84f7131603f2004c057001200ec7248e011b2644a472887391c9a2ab47238367088a393c2918e4a80773914004c057011e00ec00480af0e7211140628edb0bb63b62062c0c507ce25bc2ed8dda818b005c6ee80a3209902be0b68ede801344a40048ed680771cac0dc9129015e0284062873900763b540fe8eda8077005c280800305d243745a1887508ea1bcc115803b01aa375a01dc50116a2052401d8bf3159637741cf904c818b0a2c81d40af815e1ce406287690292375c76a80d593f240da062cf1d1d2e36bc6678f22815f40ec79387690291023e02b8ed3204a005c6ea852b0fda068c81380af2046111404740af802e13dc3fd83df00720682051c1530345015e0008e4500ae00047699023002e1704245808f99c240b202bc08f00ae1a8444b408f8002391202bc001003e3b4a028c08f0056001c028837b0146390c809801b015d014604780511c86001c015808f099e404c34e83b680a3023c721808f00a2309c80d405180a2023c7214051811e015c80c8051005606c48108dd307ce0e5c4fd872f12ca0a4480b81ab2039015e01591e1000e015c80940afa0360ffc18b40a383b643ac30482fb13421e9c0578b3f0fd206cc2568354811f028c0158051011e001c5ee824f21d605ec062848114aa169a062c0070ed608c438c801b1c9a39444df848b0a4e392a051c02b000e1a7405180a7882e377a051c02b011e0ffc003869d062e105c147408f8056001c047869d01b9023e028802b000e1a7438c8cb9082e364c6f0801902b614cc6da40578d3a181c2cc851f0a520b443d885b7095a11fc4f4405183be00ac0ed8a3f21d6001c34e80511f5e12042f581a503961dda028c051000e1a741898b8c80a3028c0ef402b80ae001c01586a100a2000430f8007010700047d3405780ae01441d981b510fd015e003802b0d4201441d98057192600840418b9b1bbd020e02883b3000e00ac02b8c930042343a02bc007000249ec953885d09d60ff4269402b8056001c000901100a20ecc003808f00ae13ec649802b21d605ec0ed8083000211745ab809b2042407c6e9901706de23ec2a983ef13be16544e083db0fe60352047c02b000e00048088051076600ac02b81db17ba30140478c932042144c80c80791c85023e0da8056810700ac7d2405780a20ecc01580570106324c01085130225020e02b802b00a2020c80f901b1e320ffc25183c7223a10e2041c02b00a2023c1e484ff0056044c0284057a04200ae02883b310fe06d402880830766001c000802b205e40c41b78437118a43447228c1707be142434b89df09fe40b464983c923f23c6a015c02b0c22014404183b306de10dc41688c512c2015c6498021018a0b242898ab90e760d1407783df0649015e1f28b8106de229c06280571c9e377c1cb8bf280af029c0df80e7184e394a015c0510766001c0008057192600ac817903120562c5c066402b800e01441d9808300ae324c06c836f118a00840ad80c509fe00ac0c840d987ca085c06c802b01f5036665c906680af0144003800100ae048406c902a8243015c0288083000e10dc1f28961042e2e04062812101f604bc82c904d09923772097c3ff033a364c4de8e4a8243056c27f80a7037e048482d80e720ad04864df904f04aa414a02bc00700a2020c00080570a8e0f945c080a7037e031407d83ff01ce0aac2cf905a81f7417c727905716fe1e82073c3ff15ed03168318c271ca9020e02883b3000e000429a8bdd049e020c6498cc1169d020e0038001036a14d202bc0510766001c34b85cf0b9606d4307405180ae0144809800700ae0144041862d018a000481e9023206a1ce481d870f138e375a062c05700a23ea2041c05700a2404c02b8051000e020c5ee8b21049e3ea492883a08107001c000805700a204cc062823107de139486e8877207e40f460391f902c23dcc78e817b010640d42648dd68107139443b8ce5241a28240bb8081049e044410a82bb0105031602b8051000e000481d81472045020e09780fa80a3001c028860700020dbc8088abf1ba501460288cb9000e020c303800106de40b455f8de08107181c8d74051899e014202bc0570106404c06290eb02f62f74127805703ba015c0418fa8818b001c02b8083000204cc80984e5109640dc118823d1c8d020e003837b027e406400384cf027e0f941b7831d222e22cc4a09021203e406c3b1879122ea1cdc27f82bb01063dbc07387188107407c81084cf20361e44000901101060ebc41c810102063c640908135094603145ff92ff0dd20e3c26990170e1a16dc591413f899e001c0008cb90a69015e02b8007000240b482c836f114e39444f18de08267077c7de405780ae04fc09941478d2e037209fc9f5000d015e02b84cf0267001c08ac6970002408c06ec4171bad028e2678fa8810f23741e8405780ae021c003800107de) (ReplayFast.packedGroup 6 0x328c249849d1d2e3b747708693050a07e43858ee30f1e30da01fc015001200fc029869700d3105c6d24053807e00540048ed701423a5c0368ee300a62e842e280691dc101b66d280a11d2e183422280691db23b8424e8d270599014e28882c917423b843498b19067900fe0048015007e369476f823100a63b8c1648d27074d014e7008d27169a145c76d818f0c5a3b6201fced71b4a3b7c11880a1023e13a474b80bb1dc100560048015192600fc036833f118e007403980ad00a6027c6f240ad813e375a04ccacb206901ce46388b500e6100404c837d1bbe2c846568b8f1bb902660628d1917f6376c1ee862d1bb901ce34b89c880db00fc004801519260074278882b0ee221d419f88c711b601b4039805305da412a039d033207e028406c8f1c80db324c354833f115222d403682ed1bb20e5c4ad859680db1a546498dd72066031463d80a1207240f478e87a7050a35f420e403f80120054649806d067e00fc00e903b1bc210041be406d80120054649877110ea0cfc45488db003a0de4315806d046233ec8dd87870a2e0b0c15e81f3052a01cc8198dd91a220e5c8bf8bf312b6237a039c1f113560e5c6eb406da0762e5c6f0401580da0054004809900e636d43058b2117c23de47bb874b0c4d01ce0398db4813301b47be806b19c101ce1cb80731ef501b6004801500da026404fc697003a2e6a04cc06d067e22a462f84750b820e5c3b8887510921cc483382c90436093c0bb817b015e3942047c60b0b9501b6036833f011e377c3058be114ce376a047c01d0e960bd201fc7710a15005600a8f75002a00fc004407d8736063c92f807c807f36d41cb803f1e0601cc7bd860b011e3dfc4bc806902f62a347be408f86f219f4035883480e71024035888a807f0e5c0358758806f11ec62f401580120264039877110ea212419f88a9003a023c1cb8c5f05d6411430586f30456392400a89f9006e410401f904280e70074278882b0ee221d419f88db116a01cc04f86070ba220c4056873918f6036483440c5881225c2056c33f116a028463d8f28813f0074278882b0ee221d419f88db116a027c06c8c7b14d6111420e905b13f2394a04fc01d01420adc79183e71c1d01ce00e84f110561dc443a833f11b622d40568611013e03646708e5118f600545638072815b007467080a3a0b227e4728409f803a33840508f2681333764004877110ea212419f88db116a0074278882b014236bc06c8de50e6237842228ddb083a28146f1408f99c2411a03ec39b0bca2d743ac82a480f73c842228f2a80e7419c642906480db1dc443a88490e623782034c8930839014e20081fa8013118c00480531da500e60ce87ff0071019e16e902280a700241a98e44807f19fc0bd8159021608ec1eb86b8806f11d400b85010ff214ac3f68067015e00341b680bf175600da00ac017014500260048ed100120d4c72140098012005401f808f1dc63b540f68e00807f0d9c76e800106ce00fc0568ee31dae44a476f85cf1c02014c77083710e3a310476d8793164605ec1f3871080a7000476b91291dbe31fc00285d50f220dbc64084e507ca0c7456c8b4102f6065c0cc884b17022504115822d045e11d41e5815f1db606a40398e9700a605e4493824f01021bac386914680a71e440df81e3085e1934188807a807f00041b381071dc6001476c8ed718fe44a41b784e507ca0c7456c8edf114e2d044258b81222e2504116822f1c02176c76d860706e217447708791075a057c0d381a90c7218dc1eb876106e61cdc8ba839d058a14147014029873e1fcc453801100522f9200ac00900a601b401f809f002a09940a4801f18a60cec001884910ea2d0c379847504562b2c14d9066802b00040dc9129207e40e481d8e47002e005419d903d109221d426e807d0de50056900801700ce0cec00184f10a02212443a88db168620ac3f586f308ea08ac11680c51e3a483458680d90102324c088806901320fec05f80150711036616485111a56039c10d40c5814209843ba80d91925027e6f28dd70536099201fc053001203c404f800900a601b400081b9018a03c432080012252001481d803f0b9e40f457988930e3a183c1508a93091e1e0448140f185ba40fa062cde51bae027e669826480fb08ac252407389422bba036c053018a01cc81a839f031e02bc723405380a6000402cc16d1c91014e03680ad06ce002402c91291bbe418c82f8e4f00fa005c033833b0006212443a88db11522d0c3798475045608b4565809f20c2014c03483fb07120e341c783a507d629cc82b406981a6005c28087eb00ce06bc4ff81bf023205d40bc921702f6065c1278127001a086c27f812906bd014e0298069059234ac51086e7043501660568367225209a402480f105462bb402c80f31ca2383c57980a11526130c711852510b503ce57682a32252005c033833b000613dc424887516861fec37984750456026456581051e4e2aa401b80a120b20f5c5418f7c81e30004002803f01df0d4c72940e78dba03c2024c16d1b2500fe3c8836f19020f9438c8ad90fe6205c0bd8b81045a08bc01f83fb00821e641c4403f8ca2192c024803f0392262448f800d002247ac27340d985760cca036c00900d902be00b80ae80db0d9c01d824f06a639547258001000a0c741b784e515b22d3c3f688f7114e))) (q (ReplayFast.packedGroup 6 0x1e441b78c810fa60fbc453817b09260f9486e815f071a0e2c5c083fb071e192c30b837281170024011809d015a11ec045836f114e43ec4d58377071e0f5c1c5849308c213fc1e985c915f233f412781368117002479290bd04f64abc405808b066902b682f90670f223c9c1f290bd19fa2e040df85c90ca20fec1e240a38c0e4c2a04ec0ef013a40ac2509031100e1f4c04fcc552059027638c80171c9e128404e869915f2093c3e98e54813b32ec728402380122ecc0118718812709ec586920d2402024c04040998c1a12743cf824f0171024e1678aea80973c7400f84050b7e3caa024c4b5001100e66ea9023205240ac20280391c8900de5538f70802b0e544574009802a3e9400a8eaf002a012401b80091f52007c0018401003e0df46de4049801200540ef860b006e012459383d717ea0fec50f8dbc8093002400a803700923d3c0ef869d011e0cfc30580a103d21662024c0151e9e00540498009003a1dc466088750436093c0bc817702f6012405a80bf08a636f2024ccc1003a012478987751fb501267da84251e0d00de00a80370092002201bc009002a024c04f8fab009602640ef860b11263c1c37e80ed127636f43fa83fb072e00dc1b4409983be182c7da8a310876000a025c1df0c16012c44982528097077c305809d1f6a026420d842904c20aec0258332813f002400a81df0c161e5c7d6409d8136027204ccb711461024e0048015013e024c04c40a1915222d40a140938012027c0498d28813f002400a80a3013e3ea400f840107e1027e7d5844503be027c5d880ad07ae3ed424e8ae51f65027e7a78445003a028419f80d3018a027a069c44503be0a74783409f9b8a027c7ec40c591b622d463d849d1a92370a056c5370c121a6c15991451869028e0518009002a012605680490e3102b61768fa88147002400a80a314fe2ec41fd83d725923eb2051c01500123d3c19f88b501463c1c20e8fb51f5628147d640a39f562b3c7d6409d9f6e3eac7a78f070592279a04cc6a101763ea2049c015087501ce7be84451eed012600f9032808b40ec04c903c8083349c75440239a4e01aa00ac0231da2002400a8401003e008c0394015808200240118015008a01246e990130c06028a024c015008a010400480231ba6024c02490708127181c0514045804601146e990130012008c0208603013a390a022c041004600246e98093015a0dc402240ad86de22cc056409381260314022c04520d903163038d308127012404940ad818a02b2049d07720f2047c83d40418012008c0208401003e2e4c4d38dec8083008c00a804101a6024c34b80772025024e011901301a61aa402080230012024c3058de90f2e37ac59785ec81a7010401180150012374c06990130c16028a069c009002a008c0208dd301a6024c839906f20da2fbc23d8a151cb1034e809835b0011010601180091ba63434204901a806f124c69e40238046010401b800880ab17445908054806f36941b788a711661c641cb8971076a0dca011c03700461a5c00a804100120e1420b8da88047010400480231b4a3b5476e80938c1634c2011c041002a034c00483790c563b5c6d28c7f1daa0fbc1cb8d3106de1c645a883732602181c459854d08ee3b6c4b889e307c6101c01185a2808300dc004804101b2024a05dc401003e02ea06ec813023a31d206cc01f08021a5c05dc3470926221c2394093806e010400a80930011029e38e86970da62aec2f840938d2e024c06e8077014d024e3a587ee80ef20e404740418012010400f852b2172100417689711bb1010603b804100f901161cb836f11661fcc062890d0702080479a4041806e00240228719002e392400b860b012602ec44980408177182c59780171ca5024e3058b2f1bc6224c3cb8dda808b1c6400b8e49002e364c04980bb1c9e102402282f71c1d02ee00b804186de22cc3f980411c95024e00b836f1166393c1788e5280ef002401b8077002901f605e87188083063c1cd801100820dfa03bc077017a01dc354852b217240cc6eb807d206a03141cb8c7b207220d4072903c80fb14ac85c82e9122201f203bc44514fe2ec41fd83d7143e4b246ed403780ee00dc76a88290e3101de16e803700ee02f46704077806e40ea024c8bb018900de00a8009006e012476f82310a6601dc6d283970a66317c1b9847507ae2f7a03bc8a9114e212c53a8161057605ec080810302ee024c5c2846c809301dc02440af89261fba03bc37b00ee01b4051c39717ea2c9c1fd83d7140d01de118837902ca37943158d931856005c3c380bb0a2e20fc1748003035206b46ee829510ea181c67d8a67058a2252024cde11ca2005c4fc82b720b20f5c3038b26806f002402481651dae369401b8ede80930024051816500920e5c01b8d310c162aac8224037872e08c4274803708f625dc08f8cd5031e22a4452849510ee241c67d80772375028e0048de1014641643038e51013b005c04e40a38c22028c6ce8017015d02ee00b8b36815f140486e8de10462058c0d88d92815b41dc63d907a813f0e5c01f4015802a3dbc00a8aa71da101ce5c98dd280db172420b4053872e22d445489af12e100fe2da89aa802b00547548015001200fc76a8da511c213c4280887312c22d446708edf00a63b5c4a683971dba256c5908eda80a73b548c18ad50a1e) (q (ReplayFast.packedGroup 6 0x11d427f801f08020f0c45e8b51002a491482985eb20b501260178347001200fc01c80230d4a01dc109802e807300e40048023145e2a9c7814039805e00e42518aa71efd00e6004802300721a94017805b003a012a01cc009004600fc517802f0072324c0248f1d0d4a02ea024c01d0072012424984a30f9a40f427f84010dc5012608d8049080233ac5aa40498072007435289c8807f0024011802f0092013c029805700ce124c1a3803e80cf09ec0a087cd01f22c6a02bc0491e4a012401780230012013c02987ef09261f3427f8f1d003e31d2029c5330f9a28bc0578f24809f00240118cf10092013c2498b1b1e4a01240178009004633c4027849316362dac23a84090b7a0e5c6d7404f8012008c01780490fde28bc792404b8d4a1e7c1278a4d0282348411582e30a2e0ca40bd8ab6809300240118a29005e002401186a50092012c05d903c8097012401780230012012c29987cd015e4182025c049005e002401186a51efe00745cd8de2809300bc67c802f094600fc01780230012026c3528001077a128c3f784e50ece3dea01dc001204500e63048cad145e000429885c117460f0413784eb0b4a16a43d4879b120100be16e802e806f000478d402f8012008c01c80230002408c017809b0076008c0008009009214cc817803713610126000902f1ee2235c270827d003a08ac0a0851705c605ec1948898805f002401180012046000436f809b005e14cc4d8826f08ea23741e7403b804600045e1403180622e2a01cc001145e3c6a01bc8d70e8a0254195402f800200da011c02f1dae008c0178aad206500be004802f007600e4024807316623b8a024c04900760ee401c4049805e021c004403b807200bc1b78ed304c6380201cc02f00463b52017c00902ba00ec01c801f080200bc02485bf20d1012601d8039029a00bc0048c0f1e5100fe3f79038807700e401780090076057401f9069053640ba01fc01f239a182481784f10a0221cc5a88b3b20ca022c64d905b24b6378a01cc02f004600240ae903c805f00bc24e8347004601f2017c009004600bc01c803f00923c6c811903104f62c34064801f0a1a0904816847b01623912024c009004600bc01c803f0092007c025869919362be413d88628097012c23d8b828097330c83340498012008c0178039007e3c7413d8b0d0192090481d804904f62c340648241207611ec04983212069012602b8c92807f00fc81182a7206100fe03e801f05361c1c8338c9b0386417201cc03f0012008c6078038807f002401780230942182405c824f0f3e324c16d8b95045600fc00f80bc807f1824441851709fe05ec16b81d302e900ee0178023001200ec817902320561a7c13e8cd30bee08a481882db192500ee0ae903d003e0a6c278850120d2175c4398b5107ba2cec82d873920c900be0178023001200ec01f804904f642f40bb92af02f6202c111822b09b501260258f24807f303c64c8f251e3a2efc791403b805e008c0248039955a3c72017c023001200bc2508aad039a1ee4127847b014a40ea017c023001200bc64c86a309421b7c01f85c500722be4127803b176e065c0ba820309d900ee25086df03260a84591838f19a211ec556903a805f128404d86df00460024033804f00762e14127879f19260b6c5e5801f020613fc017403f81724564351824f03ce1e7c1ac8c9305b62e5491d89350d9a172a011c0231dae0164011c009004601ec01f805300e7057477040538112014c08f8da480a73a5c13d8b0d0192090476f403f80f601cc01180090132014c051803f013e02ac0ae80ad0126414a056c60b0f2d00fe23d801d007e10341cb8de48147127430583e880a7014c0518699011e1bec055c15d1e51028e0ae9064813f05747bf4053813e127408680a30c16014c34c812b011e1bec6d78c871e41014e3058f271bc2014c04987f520a2068c72840a39e0626047be409fa0ce3cac34c86fb011d026603d80890045022e829812b20c9022630584e280f7008c1b38ed300e6008c1b3800900f63c6c13d86fb161a03240bb8179048205ec1b3902d08f640c4305840d1ee2061449d884b0cba05840af822b034e088c16780c3130d01ee004815d06ce40bc1b3860b00f6005c722407b8006220c38388a909fe40b41e9812b015501ce011860b00124734607808900e600245d98ea91dc23a5c5288ed9088a3b7c693870680e747343058c0f17661cac0398f031e521d9c24e88b511b628146a4807b1e4d01ce5d9849f011629441f4807281171d9c04c88b511b62b3c5529053088a4192044c3671da60d9c5d991cd181e40bc7b88f1b003a046c2508707013e0222011c0230012022c0ae8ee1063a127485c91411b49022e004815d01161c6404ec0171c9d022e0118bcb002e1fbc24e8e52810f303c74b4023801205740118ed31dc2021c004808b1dba002474b90bd037e3b8c25d847b13023b7a045cedd0942022c34c8af90d8e3b8a045c4a1100e3b7a043cee10012303c3068e970942201c76f91fb0e723b6476d80d51b49008e045902f0046022c004809d010e260478d40878046022c004809d20563c6c004827b19fa05e42e481bf206240b4217847b07f6021a045c00900460274045800901461a6457c827b1e51028e65d906481170024011809d01161a6457c80a3049e09ec7958f251e46) (ReplayFast.packedGroup 6 0x5345908bdd03b600fc015824f01a202cc58b803f0002021c81180012052086c43b8aae80433f847f3802118310536649814d0d923f820a6c00b0aa905260008f9901563e9a068c521195a280c3d3895508fa03442568a7a828f15547f3414580c604ee3e0813a820f43ac0ed810681df0c7485c8bf5164e14cc1fd83d7070603bc0a8414384622fa209fc6290ee610c209bc3ef21ba06c41f38c6902c61ac439340dd80360372087c279045104363a284b90b05042e22a868c81f7000448b84171fe103ce34b84830db213bc23740eb80360ba205bc0e5000d00163158001000902ce6498021204502ae07d8fa8812b00cc0ef407584be0e8202bc89f00ea26c201ac4971ebd009605b80ab004a3fac02a8605018600d2012c605004a173405b80ab00aa452453f853714320bf201ac0b7004a17340598137021a0152012c0eb01e6095c0128033006a3f1c1bc8056806b03ac01280f304ae00cc1bc803500ae36fa01ac02501d6000401a803312e611ec04a40f38222009605580b301d60de40128fdc81d702ac0758fdf009a00cc02b8fbc81d702dc05580551fca29fc0758bb0816f00cc059800f1f4902ae0b280b3000e00fc0008025202101560278718804b181402a810b004a446c7f580ab1fc2314c07940ab80aa0094302869b0b96042c88d8feb0a6e2ec412d86311d82118c186875d046202aa012c0550216009412d840b1d81009602a810b0e723fac00080b71976009471d40b79fd63f840a480f31b7602dc7ce40559fbe043c0598611000e04dc1bd92a700aa32847de90811be611d44644139a3aa1c62094d02715a63912087c3b30166043c00d83df02721734003802b254e11d41bb88a3042e0efc1fd82c70251043e308810f027302cc09bc81f005502ce5d98879026e00cc71789f101663ea209bc13910f20b6c003913d1fd62ecc7f0813f172a08ac1ef80731c7604dc3b0814324e104de35186050eba04dc31a820922a1050e4838436827321e4003913d1fd6181409c413f90f2001c89e860507ae050c7f58139800e2e5411586a305b604e427f875d0ec204fa0a1c03313e2054209fcfe308f61d4c9384139800e26cc7f141378c7a18dc2288b8882530004094803f1baa39148138ad3204504a635080010e5603dc0ef80330251017e5fc805e82573f8c000812b1fbd04d67f38fe31c66176c7f2811d1fbe02646e3413389ca19641bd8fe0825f13943ea8e3282570dbc4538dc713c638ca094c4171b8d04967f0811d1fca0f7c0928dc6823b009422e80fd023a3f9c0948ec113f2371a094c3e7083e0e241c7890e823b117407e825b023900967cc804f1fc200047f183df004a3f740a480b308ea11ec7f5869310762b2c124885f149100967f083df009e17540008fe302523fbc2868077004a26cc23a88c31fd62c244b086990fce091c36d82bb0ec21cea094c0011fc632647f38a9102523fac89e87c71ebd04a623d8969106e29e47af41279fc603a47f541238d4a105a090c0011fbd047e2968135020504761a98ec08237013c5e541198d4a0372089d1c1031a1c92088c03308c504361bd8fe28217000400340f781ee3f7a084c109145e001a084c015226200aa073c6a5123a039a083c1ff1401041635285ea812b1ce47d9400f806601340078fa88113173404485a10a520252080c4cf002902862f580a11fc903f60038f9881f736f41cb88e9121d003e02b803301f63eac0ef8cc906f218ac304864108c600f439583b3063a10dc85c8873001e3ed434d87a702d603f4127825d03f21c1478384930706254c23383fb192613fc33689190c860acc0ea82b9132903f618e90b7169e03f41d0400f886e434418e90b704be065424e90e9250a49bc8578503001e048a07ec16f215d03ee3508033076e38ba02bc0330e5603dc02b8faf07ba0c4c2eb405780660ecc02b800113e2201207cc2bf045e086207bcfa7006640c2053c48b0b9e1d1c05340c388f6030a079c00104ca3ff2078c38f14e503be249814481db06041cb8b3c81cf215442481810fa21f62072c0a501ee2bf422040e1830608cc37240bf8a1a02fa06cc2d10a3e197a047c5cf011d0356303813881a71f0c8294093a172024c19b9140819f196c1d881508193391400c8f70818b1bd47bf40c38e26100c0a840bf8a223dca05ec01b18d21dcc41340b58ec61b3c1f740b1911a3942057ce5500323e02056c26d1e3902ae15d832c815314c418c404189820102051c4b3150612441f684c4813f062401440418d2e0104239406d80da0dba04cc14f13c5025621180e0812742e485b864712e1022e6f08de322fa376a044c60b07ed021e000901080fb14cc2d0407b8c0e116a036c06d157d01de286805280e70f740674071a2223a5a00ec01d05d101ae0108fa880d300642aa40679c9e071c700400b801617847b9405b905202f476a4057800206e2029c01b016101063498070803b0074020405180020f02027c1091fc1012e0268c9280930004137401d803a01aa01fc051002900ae0158014800f001c00a4039894602a43db402f8c1604e2011c2430101005600a80091d5d00562198009802a0024011801f8d4a00040348ed2802b00240118a290012008c01f8a2f005e1a9401c8077002a02ec78e4015801200fc01c80230d4a01dc01780490926128c5b587cd207a)))) (q (q (ReplayFast.packedGroup 6 0xe408281df0d4a039c6eb8d9301ba377a018c0390d4a00c400080559f4e00ee1dd8dd4806f00040ec9030806300e40908a290d4a00ec1d98031006e04b437082bb002a324c02a8105020d01560128001206240bc066902a806f00e41218121007202dc01b915300a900de018803b07660054012803900ae1a945178af9192a015413c80371346020409d863b0416018c2dc82f880ab00540ba8c95006d00c601c82b100721a9401d83b3163a00e435280150cc601545148081006e00c4096827300931f045998050806305d40128039002a0124514821d023e300c352866300aa00048a989a30416018401891b3085500c601c8025000200c42238b6b113e18ea024c663145205044f6820b13ae0184599804880ab0b54087403b80aa00ec035c0d50071015600080c90e31014e303803900a6206a01cc03900aa021c30880011fbe3e9c03585cd00f640bc34e83f70c3e477a03dc00104be2fc46ea406b8002409c0c184db046240b45d28697128a375202ac039008f00040158009811a002201cc03f008e00e40a484630006016c2d080b300a70f8403d40479f4a00e602a80392036011c8098c271c85011e02a808280730154029806b0d2e1a7480e901f0072405c0c1839513c100e602a805306de22cc27287dd0fea00e476880471ba500e602a805301123dbc035869d203e171c01c8f19063a024c6e9408980aa014c0348e4280d701542f583d9202d0156029805b00aa180c03582c9011217ac1ec84171bb502265e586970112097c64b8bf11bc1022634e8f7f01de052a035c34521d201ac34b869d20c901ae2f583d901a6414202ac02500aa1a5c34e9067196241a202ac0250bd60f6482a4053807e3f7402985cd0ba23f947f584c91b8d014e02a80251fde10dc86880f907de23cc1b788a709ca212c3fa86110c82180c6e38c5f18b20e5c14b841708ea124c1b98fe50d2e11b41eb867f180100d600091d8806316a44124025804a0224035872b000200c40ef80f680631a8400085eb076e0b9a012c08900d60094350803300a600d404d8031182e3f82018c60500022e8c2e084eb08ea00c4269409b811200cc0358605004a1a840008343013614c45d185c10e8a124c2568475125a0f341fd812f1ec225b47b3409b99263f841ef809b09fe11c423a8bb906ed026e7f086ff0a11014e019808900d6026c4728319015211d427f80531fc1026e39c806b0112026c0198605004a1a847f58437182e241c7f08531174617042c484750ec2045c35b822b046203ec5118a4c813700cc03586a10112305c7f0853103763074208845e811338bc0358033004a04cc710406b800201ac514808d007e0026004901080d70054015915901121ecc590806a811300ac00a8605017202240e881db03cd0226015860501721a8467e9159004a00540ba817103fe079a035d15921d6076c5ee81710d4217ac012878f0f4e01ac0848107002901ae350806b00023fac0448ffb082e3742044c00107de022404d8dcb0b2a3fd204dc31d1282105c6e6855324fe4bfa044c0011b76105c7cd406b809a00cc025806b0e3101ee059807b01121a943194089810e020e0368dd280f7020c63c83d706f6022404d824f04220dec1d7836f09ca229c43b807b215601b44dc867a813712bc4ee407b842212bc0008b1700f5020e1d7821106f6000402d8b17095e01ee5a7824f13b9016e02a81df00b61554001831d01da0a3c6eb83af1b6a01a46c9405b80aa077c2aa805b013a3b7202dc05b000a000c04d845d00f6071c204836f09ca0f945a58a6509ea22cc43b8b8104be0964128817d0f7a0bbc1bf80e3072615d425388e71172311c4be80f9063d01ee76a806d1b49016e1d9805b1795015607981df023601b46e340038422000c01f8008806f07440eb80808013020c000800300120844015869d1c8a0edc811400980060004722800906f60404108802b23c21a7401b824f02ee04340bd87b10e1612b406c8bd5205100de0008e45006e40b41b890290bb6029c8134037800208c4867883f130e01ec0644003806e000c02a825d01ae020c00080df192e40b206fc00117960e1406440d780aa155402a8003006e035c299825d25ae10dc07782bb102a172408180df08e503fe23185a103bd035e02a8003006e013405780ff00da36d202ac003006e048422e8f991c6609ac02a8fe9086e13944a387d508d63d7c7f6845b0c0e04ac7f340559c6609ac30580551fce176c7f28be106ba3faa02ac60b01ae01547f240d78bd62f8434e8364816714a406c40558f2e17241ec40038006000409c90228007015401b80b3022a000c34b8441076e124c4098e4e816709740558c9701ae40ea01bc0b3006e3c72079c211007d00de01b806d1b5d034620b8dae8167084401b803f076605240568bca8143445c1f240738c1603ba010c0010316408a001c0210292056c27f81150006338c6c940038882124c24581150d2e000400185d10bd604a418080a08007000c0ad852d0882124c2458021022a214c34b800107e601cc2e780a709a613bc07981690da501ce34b8001033e0eac09480a10602063c1cd80731601028613f8718804304540008b2101ca00fc01580a702523752001c0d10166005464985630d2e000c01085630aa90086050802081a3324c00086c9204502ce34b800101ca) (q (ReplayFast.packedGroup 6 0xa4c18d91ef035a06a41a5917f23ae459438c8027005a004400680e909ce032c11c40038032000c89e801514aa395200ac01900361a6400a850d003e0f9427282171096142471780e11c95007e00a850d00321f9c15d80a10e761d8412386990b9e48642a880148033006c00a8c531f66394401983df0031006e00a80030002001c71983df024a006c7ef913d048e1e347f78fe500ee2cc423a8acb1fd9006e0008126803330a40749066802b000481980010f95000e00080031926002c8198fe31f560f94019821720960304724400b800621fc7f08fa9006640fc05f87a3001340ec39a8dd68007001c000c36f000620bc00180010032364c4d3806d1c8d000e004801f0f26002c00a800909ca212c8f78da4800300240008ed30016000400180870032039481681371c89000e001801b11ca11d400080190f3a391200dc0390029006600f80012052002400f8edb003e006400d8697082e377200dc01f20b10066011801f05ba40dc00c9019005e2a9c01840198046182c00480150222007c005821104620d1403a8c1508b6416a005c46300130004004800b1c5e00847d3400b802a1554012802b002a00240198023015e002c63c83d70036139443b8035036200643978f7c806b390c5708cfb1ca1006e00a80470035009600d8035004a1a9400a800900420eec6c94035802a006c0048003063a00840498d928057006c34b836f123a010a00dc0011c8a002400d81372059006e0008e4500120f9c00d8035019e408a00dc697000239140048023011e176c8134009803e3934004807f1ef200ac81b801b028d00ae03e8022802b0024090803f00130024015808d000600540124009801200ae0158015804600dc43c8a4504f228a4352801521d6076c01d81cf008219ac58e89a28083008c5178a29006e005487581db00761f040288049025a00bc1fd84ff045605ec3528001012e11bc2498a81006a136c3718fbc8077019402e8419175100de011801503b643ac5228279145e04ec4eb4023804600ec0a08a4d143a012c01b8041012a00ec0119199025e324a020c02300760294025803b0082007c81f903700a640ea025c0230076029401b804b03be013401d86a500aa0eec6f2405580aa00dc01d81df0d4a0eec6f04055806e00ec00f81df0d4a014c1dd8ddc80a7008c01d8a4d0456050415d86a5016a4a24435404b807e00da011c03b004600dc0ef80478d4a0eec021c01f1bba00846c94023806e008c01f40418d4a00dc00f84171bba04fc6ef403f803e3f9c0108e328047008c01f8036807700dc02d8025803e40640108e42804702dc0128a2f1452008c09680490d4a09e4138801519ca02048cb8655022600ec020819b13ad01062e28025002a33945148a2f008216c42d48051008614fa011c27904e2009400a8ce5004500ee5148271004a00546728279145e00ea021c41300be04f2020c025003e000434680410c0100ee08980810d4a009400f803b0336010c59185f90896116458e81448087000427983a90892115c030403b862a042c2ff403780760024021824f006d010e5228046801300045148008806f00ec0128037005609e4138801519ca008c32a4037807600ac01d8279006d010627983a8806f1a94000902f206240ac00f9029007600947d38015067a33943e98961092611cc27f803722ea0aec3b18b05205900ee0008fdf1f4e010401c80870d4a00ea020c041010e1a7400080551fbd01060008fa701ee007c814800311ca010419e8475205a241c0a140418632130401280410e9a224a012c025000239140008025003e40a481385db1f4d00e6000902f00f63e9a012c039004a392a01cc02507b21a9402d8e42804b0094010801f2032008400f8bbb209900c600f8f78804b016c010807f003e3de41b780eb00e640da010c02507ce01fc01884ff00f2008409b80390a66010c7af403981563f82010c03f006200e4299801f017a0082021c01f009622743978f80807301fc04c8db48063009452a813701fe3ea2012c02508ea31a2012c3e7121e0e5c1b788c51bc20e5c03f888909fe14246da85331bad007e0188039003e04145128afa803f00c401c801f1452014c3528025082e10dc6f28ddf1bc6251c3c88057144a376c037804325fd015e0188039003e28a418e90b90d4a105c6f18ddf0b9a28bc06885cb16ce28e200fc01f00ad014e00f805300af371c01881230071014e01c80b7006200e435284171bc1007e00f8031177600e200fc057003e3eb401c86a50776376a00fc24f169606fc01c8105003e014c01880390d4a077c1dd80891bbd014e018836f00720414012806b06c2186406c8053010601a472a80631ca501a63038039103601ac018831d21720cbc1fd871900d20e0c06284a31e05020e0418e4e803f00c45a5831d216e0dbc01c86a5020a007c03380bb21da40e40358082811300c401c8d931bae006c08c405780ae392c04480571f5a392c7bb8019179502267d680390d4a01ac60b903480af00e40a082bb149a08ac3528d21006200140128611020a077c02b82e30622210c49c83bb081e0f941b7817d02fe0e4c1c88b81222e364c0d68083013a022404d836105c102763e78f80811347142ce808881371f3c7bf4089a38a1e445ba87370c961524203889a81071f3c7bd40638262383a02bc06b0062) (ReplayFast.packedGroup 4 0x1c0088daf1e4631b4707400b8002002c02c8ed68017000472480150002001c0088e491bb2006c820800b18da410a005c001000e004400c800b06c245f480a86c5208d006e000801b2086181c22187970019006e00080070022060c72489ad07ce036c4228b9e803300040038011001641241338bf11bb1005652a9032801700040058ed71c920054006800107de2d44632903304b625640789042802b00040038011063a3c7c0768dd88017000402c40098002001c0088003001611ec004400b8002000c003801106de002c723882f1daa10dc43987130d1213fc2498015207a1a7c1a04015a51a3c748c780851045004e27287dd06ce004c53280151e4a028c8274015a5e623d40518ed8802706044bf80a31b5d00161b78005003a36d400084e5109600cc8f7889d0c0e34c4438800c800b00cc1b78015086e21cc27287dd10961fd400287d50a2234ac6778c570f46135c23c8e511b2606048f78bf1037a1f6439a81eb05e60c6c1498e4315c247a40659285128647ac47180c70aea0c8c00983990951005605782e880231c6402780111fce181c00a836f1c66371c55f800d0032063c0144019823a3f9200ac0011fc5004630880010269003600080071fbe04e481180011c8a3e9c6ea8181204a340400284e517e2299426d87f51096))) (q (q (ReplayFast.packedGroup 3 0x5c2aa401380020014009800d000e0044005839714e2155418e849f01da01c2002c013001a002c00280151bba181c3cb80c3165e022a00ac00b07de24545a890dd1b26176c21e83e7036229cc1e5861d1bb602446f040058002004c00680070022002c1cb831d000a34c453880930c0e127c00a40138016006c0098d9306a63692009c001000e0044009800b0e6a0eec5e580b10b92030a009c001000e00441b38013007a2f2c27280170fba364c03381bc80270004003801100160dbc00d8da51da2380438c809f18da032c00280131db5006e21b8873083e25641c7890f07ae16cc92c4019801600240ab40158002) (ReplayFast.packedGroup 2 0xcc0048013002a390c72a8e47179620a42f0843717e221cc127825d25c62e9c05640158002001c00880130302002c0028bcb09ca0fbc1b784db10961f745a88029045647bc016837714aa00640748475250a0112009c0010016001400380110066364c6eb80f51bc900160008007002200140098d931b4a)) (q (ReplayFast.packedGroup 1 0x36f47178463000e00041b7801b001a14d43058abe8003000400280fd000e3ea40018ce31f4a14340078fb6800f00047d580058002001400580070022) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41841 : (runProg 6 (evenMask 217) (s41841,get4 s41841 0) p41841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h73 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s41841 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3382,Z7610,(R u1 Z13 1)⟩,⟨(R u96 Z1235 96),Z4763,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,Z5863,Z1990,Z1990⟩,⟨(R Z2679 u115 115),(R (R (R Z6889 u21 21) u70 70) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z404 u68 68),Z3572,Z7773,(R Z404 u68 68)⟩,⟨Z1403,Z5127,Z1403,Z1403⟩,⟨(R Z2159 u10 10),(R (R Z6124 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2869,(R Z7022 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3767,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5373,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,(R (R Z6459 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3044,Z7170,Z3044,Z3044⟩⟩,⟨⟨Z992,Z4033,Z992,Z992⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5652,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6688,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3201,(R (R Z7433 u21 21) u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3436,(R (R Z7642 u21 21) u85 85),(R u1 Z212 1)⟩,⟨Z1287,Z4858,Z1287,Z1287⟩,⟨Z2018,(R Z5968 u68 68),Z2018,Z2018⟩,⟨Z2763,(R Z6933 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z522,Z3633,Z7849,Z522⟩,⟨(R u32 Z1430 32),Z5160,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z6270,Z2205,Z2205⟩,⟨(R u113 Z2936 113),Z7063,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z738,Z3821,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5453,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,(R (R Z6480 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3092,(R (R Z7337 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z4245,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨Z1843,Z5720,Z1843,Z1843⟩,⟨(R u48 Z2467 48),(R Z6732 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3234,(R Z7499 u82 82),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z304,Z3488,(R (R Z7667 u21 21) u85 85),Z304⟩,⟨Z1337,Z5012,Z1337,Z1337⟩,⟨(R u48 Z2047 48),(R Z6018 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2787,(R Z6969 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z573,Z3665,Z573,Z573⟩,⟨Z1476,Z5230,Z1476,Z1476⟩,⟨Z2231,Z6340,Z2231,Z2231⟩,⟨Z2984,(R (R Z7095 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z777,Z3852,Z777,Z777⟩,⟨(R u32 Z1631 32),Z5480,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2346,Z6576,Z2346,Z2346⟩,⟨Z3133,Z7386,Z3133,Z3133⟩⟩,⟨⟨Z1155,Z4489,Z1155,Z1155⟩,⟨(R (R Z1896 u33 33) u53 53),Z5758,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R (R Z6800 u68 68) u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7535 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3528,(R (R Z7683 u21 21) u85 85),(R (R Z349 u67 67) u69 69)⟩,⟨Z1376,Z5070,Z1376,Z1376⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6072 u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2828,(R Z6989 u70 70),Z2828,Z2828⟩⟩,⟨⟨Z632,Z3716,Z632,Z632⟩,⟨Z1515,Z5272,Z1515,Z1515⟩,⟨(R u48 Z2254 48),(R Z6400 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3005,(R (R Z7116 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z3870,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1653 96),Z5561,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z6623,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3158,Z7414,Z3158,Z3158⟩⟩,⟨⟨(R Z1197 u85 85),Z4685,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1934,Z5813,Z1934,Z1934⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z6826 u21 21) u68 68) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3333,(R (R Z7570 u21 21) u85 85),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3394,Z7627,Z160⟩,⟨(R u96 Z1242 96),Z4775,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1996,Z5869,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6900 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3589,Z7784,(R u74 Z498 74)⟩,⟨Z1408,Z5138,Z1408,Z1408⟩,⟨(R u74 Z2169 74),Z6150,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2887,(R Z7031 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z680,Z3774,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5388,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2310,(R (R Z6463 u21 21) u85 85),Z2310,Z2310⟩,⟨(R Z3050 u115 115),(R Z7309 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z999,Z4105,Z999,Z999⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5671,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2433 112),Z6708,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3207,Z7441,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z251,Z3445,(R (R Z7655 u21 21) u85 85),Z251⟩,⟨(R (R Z1306 u73 73) u81 81),Z4903,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2022,(R (R (R Z5982 u21 21) u68 68) u85 85),Z2022,Z2022⟩,⟨Z2771,(R Z6940 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3641,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5183,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,Z6282,Z2214,Z2214⟩,⟨Z2946,(R (R Z7070 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z747,Z3825,Z747,Z747⟩,⟨(R u96 Z1600 96),Z5458,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,(R (R Z6486 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3104,(R (R Z7341 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z1107,Z4333,Z1107,Z1107⟩,⟨(R (R Z1866 u68 68) u98 98),Z5733,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u112 Z2474 112),(R Z6740 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3251,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z314,Z3495,(R (R Z7671 u21 21) u85 85),Z314⟩,⟨(R u74 Z1349 74),Z5058,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2061 112),(R Z6026 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2807,(R (R (R Z6975 u21 21) u70 70) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z590,Z3672,Z590,Z590⟩,⟨Z1485,Z5247,Z1485,Z1485⟩,⟨Z2235,(R (R (R Z6355 u21 21) u82 82) u85 85),Z2235,Z2235⟩,⟨Z2988,Z7103,Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3856,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1638 32),Z5502,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),Z6584,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3140,Z7394,Z3140,Z3140⟩⟩,⟨⟨Z1168,Z4541,Z1168,Z1168⟩,⟨Z1905,Z5779,Z1905,Z1905⟩,⟨(R u113 Z2515 113),(R Z6807 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,(R Z7542 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z357,Z3540,(R (R Z7687 u21 21) u85 85),Z357⟩,⟨Z1381,Z5083,Z1381,Z1381⟩,⟨Z2110,(R Z6080 u70 70),Z2110,Z2110⟩,⟨(R Z2836 u115 115),(R Z7003 u70 70),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z639 u9 9),Z3733,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1519,Z5293,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6414,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7125,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z958 u51 51),Z3875,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1657 96),Z5578,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z6632,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3167,Z7418,Z3167,Z3167⟩⟩,⟨⟨Z1201,Z4717,Z1201,Z1201⟩,⟨Z1948,Z5831,Z1948,Z1948⟩,⟨Z2667,(R Z6832 u68 68),Z2667,Z2667⟩,⟨Z3341,(R (R Z7574 u21 21) u85 85),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3424,(R (R Z7634 u21 21) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z1254,Z4785,Z1254,Z1254⟩,⟨Z2006,(R Z5879 u70 70),Z2006,Z2006⟩,⟨Z2734,(R Z6921 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u74 (R u66 Z502 66) 74),Z3614,Z7806,(R u74 (R u66 Z502 66) 74)⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨(R Z2183 u98 98),Z6164,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2892,(R Z7035 u70 70),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z703 74),Z3799,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1572,Z5414,Z1572,Z1572⟩,⟨Z2314,(R (R Z6467 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3055,(R Z7318 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z1010,Z4181,Z1010,Z1010⟩,⟨(R u34 Z1819 34),Z5704,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2437 112),(R (R Z6718 u68 68) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3222,Z7480,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z262,Z3452,(R (R Z7659 u21 21) u85 85),Z262⟩,⟨Z1316,Z4916,Z1316,Z1316⟩,⟨Z2027,(R Z5994 u68 68),Z2027,Z2027⟩,⟨Z2777,(R (R Z6956 u70 70) u82 82),Z2777,Z2777⟩⟩,⟨⟨Z548,Z3647,Z548,Z548⟩,⟨(R u96 Z1451 96),Z5189,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R (R Z6301 u21 21) u85 85),Z2223,Z2223⟩,⟨Z2965,(R Z7084 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z763,Z3829,Z763,Z763⟩,⟨(R u96 Z1604 96),Z5462,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,(R (R Z6491 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3115,Z7352,Z3115,Z3115⟩⟩,⟨⟨Z1114,Z4361,Z1114,Z1114⟩,⟨(R (R Z1870 u68 68) u98 98),Z5744,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u112 Z2478 112),(R Z6771 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3261,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3501,(R (R Z7675 u21 21) u85 85),(R Z322 u3 3)⟩,⟨Z1362,Z5062,Z1362,Z1362⟩,⟨(R u112 Z2070 112),(R Z6051 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z6979 u21 21) u70 70) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z616 u68 68),Z3697,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1499,Z5259,Z1499,Z1499⟩,⟨Z2239,(R Z6372 u82 82),Z2239,Z2239⟩,⟨Z2992,(R (R Z7107 u21 21) u85 85),Z2992,Z2992⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3860,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1645 96),Z5516,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6600,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3147,(R Z7402 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z1180,Z4605,Z1180,Z1180⟩,⟨(R (R Z1920 u69 69) u97 97),Z5792,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2553 113),(R Z6816 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3322,(R Z7555 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z372,Z3557,Z7708,Z372⟩,⟨Z1388,Z5097,Z1388,Z1388⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6096 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2841,(R Z7008 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z644 u9 9),Z3758,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1523 32),Z5305,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6440,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3026,Z7149,Z3026,Z3026⟩⟩,⟨⟨Z967,Z3879,Z967,Z967⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5584,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u48 Z2404 48),Z6656,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3180,(R (R Z7425 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u32 Z1210 32),Z4734,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5835,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2671,(R Z6837 u68 68),Z2671,Z2671⟩,⟨Z3355,Z7579,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3430,(R (R Z7638 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4803,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2013,Z5951,Z2013,Z2013⟩,⟨Z2754,(R Z6928 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3618,Z7815,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5146,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,(R (R Z6245 u21 21) u85 85),Z2201,Z2201⟩,⟨(R u113 Z2928 113),Z7057,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z3813,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5427,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,(R (R Z6472 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3077,(R (R Z7332 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z1024,Z4205,Z1024,Z1024⟩,⟨Z1825,Z5708,Z1825,Z1825⟩,⟨(R u48 Z2461 48),(R (R Z6724 u68 68) u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3226,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3460,(R (R Z7663 u21 21) u85 85),(R Z270 u2 2)⟩,⟨(R Z1330 u10 10),Z4957,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2038 48),(R Z6006 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2783,(R Z6963 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3658,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5211,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,Z6305,Z2227,Z2227⟩,⟨Z2973,(R Z7090 u82 82),Z2973,Z2973⟩⟩,⟨⟨Z772,Z3842,Z772,Z772⟩,⟨(R u96 Z1608 96),Z5476,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,Z6512,Z2342,Z2342⟩,⟨(R Z3128 u57 57),Z7376,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4417,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1886,Z5749,Z1886,Z1886⟩,⟨(R u112 Z2482 112),(R Z6790 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7518 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z336,Z3510,(R (R Z7679 u21 21) u85 85),Z336⟩,⟨Z1371,Z5066,Z1371,Z1371⟩,⟨(R u112 Z2076 112),(R (R (R Z6056 u21 21) u70 70) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2821,(R Z6984 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z622,Z3704,Z622,Z622⟩,⟨Z1508,Z5264,Z1508,Z1508⟩,⟨(R u48 Z2247 48),(R Z6390 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2996,(R (R Z7112 u21 21) u85 85),Z2996,Z2996⟩⟩,⟨⟨Z894,Z3864,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5543,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z6608,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3154,(R Z7406 u82 82),Z3154,Z3154⟩⟩,⟨⟨Z1192,Z4645,Z1192,Z1192⟩,⟨(R u34 Z1925 34),Z5807,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2646,(R (R (R Z6822 u21 21) u68 68) u85 85),Z2646,Z2646⟩,⟨Z3326,(R Z7564 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z389,Z3563,Z7727,Z389⟩,⟨Z1397,Z5107,Z1397,Z1397⟩,⟨(R u34 Z2141 34),Z6120,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2864,(R Z7016 u70 70),Z2864,Z2864⟩⟩,⟨⟨Z660,Z3762,Z660,Z660⟩,⟨(R u32 Z1533 32),Z5337,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3032,Z7161,Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3883,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u48 Z2409 48),Z6672,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3189,(R (R Z7429 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R u32 Z1218 32),Z4754,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1976 u70 70) u98 98),Z5852,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R Z2675 u115 115),(R Z6861 u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3372,Z7602,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3384,Z7611,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1236 96),Z4768,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1992,Z5864,Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R Z6893 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u70 70),Z3574,Z7775,(R (R Z405 u68 68) u70 70)⟩,⟨Z1404,Z5132,Z1404,Z1404⟩,⟨Z2165,Z6142,Z2165,Z2165⟩,⟨Z2870,(R Z7023 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3769,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5374,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2306,(R (R Z6460 u21 21) u85 85),Z2306,Z2306⟩,⟨(R Z3046 u115 115),(R (R Z7295 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z993,Z4045,Z993,Z993⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5658,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6692,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3202,Z7435,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3437,(R (R Z7652 u21 21) u85 85),(R Z218 u21 21)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4859,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2019,(R (R Z5974 u68 68) u82 82),Z2019,Z2019⟩,⟨Z2764,(R (R (R Z6934 u21 21) u70 70) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z531,Z3635,Z7851,Z531⟩,⟨(R u32 Z1431 32),Z5167,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,Z6272,Z2209,Z2209⟩,⟨(R u113 Z2937 113),Z7065,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z740,Z3822,Z740,Z740⟩,⟨(R u32 Z1581 32),Z5454,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,(R (R Z6481 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3093,(R (R Z7338 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R Z1040 u68 68),Z4249,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1850,Z5721,Z1850,Z1850⟩,⟨(R u48 Z2471 48),(R (R Z6734 u68 68) u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3235,(R Z7500 u82 82),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z308,Z3489,(R (R Z7668 u21 21) u85 85),Z308⟩,⟨(R u74 Z1339 74),Z5053,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2048 48),(R Z6020 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2795,(R (R (R Z6971 u21 21) u70 70) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z574,Z3666,Z574,Z574⟩,⟨Z1478,Z5234,Z1478,Z1478⟩,⟨Z2232,Z6344,Z2232,Z2232⟩,⟨Z2985,Z7096,Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3853,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1632 32),Z5484,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2347,Z6578,Z2347,Z2347⟩,⟨Z3134,Z7389,Z3134,Z3134⟩⟩,⟨⟨Z1165,Z4501,Z1165,Z1165⟩,⟨(R (R Z1897 u33 33) u53 53),Z5759,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6803 u68 68) u82 82),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7538 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3530,(R (R Z7684 u21 21) u85 85),(R Z351 u67 67)⟩,⟨Z1378,Z5071,Z1378,Z1378⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6074 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2833,(R Z6990 u70 70),Z2833,Z2833⟩⟩,⟨⟨Z633,Z3719,Z633,Z633⟩,⟨(R Z1516 u85 85),Z5280,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2255 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3006,(R (R Z7117 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z3872,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1654 96),Z5563,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z6624,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3163,Z7415,Z3163,Z3163⟩⟩,⟨⟨(R Z1198 u85 85),Z4689,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u34 Z1936 34),Z5814,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6827 u21 21) u68 68) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3335,(R (R Z7571 u21 21) u85 85),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3395,Z7628,Z161⟩,⟨(R u96 Z1244 96),Z4779,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1997,Z5870,Z1997,Z1997⟩,⟨(R u113 Z2719 113),(R Z6917 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u74 (R u66 Z499 66) 74),Z3591,Z7788,(R u74 (R u66 Z499 66) 74)⟩,⟨Z1409,Z5139,Z1409,Z1409⟩,⟨(R u74 Z2172 74),Z6158,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2888,(R Z7032 u70 70),Z2888,Z2888⟩⟩,⟨⟨(R Z692 u10 10),Z3793,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1558 96),Z5404,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2311,(R (R Z6464 u21 21) u85 85),Z2311,Z2311⟩,⟨(R Z3051 u115 115),(R Z7312 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z1002,Z4109,Z1002,Z1002⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5679,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2434 112),Z6710,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3208,Z7455,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z256,Z3446,(R (R Z7656 u21 21) u85 85),Z256⟩,⟨Z1307,Z4904,Z1307,Z1307⟩,⟨Z2024,(R (R (R Z5983 u21 21) u68 68) u85 85),Z2024,Z2024⟩,⟨Z2774,(R Z6942 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3642,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5184,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z6288,Z2217,Z2217⟩,⟨Z2958,Z7079,Z2958,Z2958⟩⟩,⟨⟨Z748,Z3826,Z748,Z748⟩,⟨(R u96 Z1601 96),Z5459,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,(R (R Z6488 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3105,(R (R Z7342 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z1108,Z4345,Z1108,Z1108⟩,⟨(R (R Z1867 u68 68) u98 98),Z5738,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u112 Z2475 112),(R Z6745 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3258,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z315,Z3496,(R (R Z7672 u21 21) u85 85),Z315⟩,⟨(R u74 Z1352 74),Z5059,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2064 112),(R Z6038 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z6976 u21 21) u70 70) u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z591 u10 10),Z3675,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1487 u21 21),Z5252,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2236,(R (R (R Z6356 u21 21) u82 82) u85 85),Z2236,Z2236⟩,⟨Z2989,Z7104,Z2989,Z2989⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3857,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1642 32),Z5505,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z6588,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3141,Z7395,Z3141,Z3141⟩⟩,⟨⟨(R Z1170 u21 21),Z4549,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1911,Z5785,Z1911,Z1911⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6809 u68 68),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3319,(R Z7545 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z359,Z3542,Z7699,Z359⟩,⟨Z1382,Z5091,Z1382,Z1382⟩,⟨Z2121,(R Z6084 u70 70),Z2121,Z2121⟩,⟨(R Z2838 u115 115),(R Z7004 u70 70),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z640 u9 9),Z3735,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1520 32),Z5298,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6422,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7126,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z3876,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),Z5579,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),Z6636,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3175,Z7420,Z3175,Z3175⟩⟩,⟨⟨(R u32 Z1203 32),Z4721,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1953,Z5832,Z1953,Z1953⟩,⟨Z2668,(R Z6833 u68 68),Z2668,Z2668⟩,⟨Z3351,(R (R Z7575 u21 21) u85 85),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3425,(R (R Z7635 u21 21) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,Z4794,Z1255,Z1255⟩,⟨Z2007,Z5883,Z2007,Z2007⟩,⟨Z2748,(R Z6923 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u74 (R u66 Z503 66) 74),Z3615,Z7810,(R u74 (R u66 Z503 66) 74)⟩,⟨(R u32 Z1414 32),Z5143,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨(R u113 Z2921 113),(R Z7054 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z704 74),Z3800,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1573 32),Z5416,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R (R Z6468 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3056,(R Z7319 u82 82),Z3056,Z3056⟩⟩,⟨⟨Z1014,Z4185,Z1014,Z1014⟩,⟨(R u34 Z1820 34),Z5705,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2456 48),(R (R (R (R Z6719 u21 21) u68 68) u70 70) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3223,Z7484,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z263,Z3454,(R (R Z7660 u21 21) u85 85),Z263⟩,⟨Z1322,Z4926,Z1322,Z1322⟩,⟨Z2028,(R Z5996 u68 68),Z2028,Z2028⟩,⟨Z2780,(R (R (R Z6959 u21 21) u70 70) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z557,Z3649,Z557,Z557⟩,⟨(R u96 Z1452 96),Z5192,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,(R (R Z6302 u21 21) u85 85),Z2224,Z2224⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7086 u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z3830,Z764,Z764⟩,⟨(R u96 Z1605 96),Z5463,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,(R (R Z6492 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3121,Z7365,Z3121,Z3121⟩⟩,⟨⟨(R Z1117 u21 21),Z4389,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u112 Z2479 112),(R Z6777 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3262,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3503,(R (R Z7676 u21 21) u85 85),(R Z323 u3 3)⟩,⟨Z1363,Z5063,Z1363,Z1363⟩,⟨(R u112 Z2071 112),(R (R (R Z6053 u21 21) u70 70) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2815,(R (R (R Z6980 u21 21) u70 70) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z618,Z3699,Z618,Z618⟩,⟨Z1502,Z5260,Z1502,Z1502⟩,⟨Z2240,(R Z6374 u82 82),Z2240,Z2240⟩,⟨Z2993,(R (R Z7109 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3861,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1646 96),Z5537,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6602,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3151,(R Z7403 u82 82),Z3151,Z3151⟩⟩,⟨⟨Z1181,Z4613,Z1181,Z1181⟩,⟨(R (R Z1922 u69 69) u97 97),Z5794,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2574 u82 82) u98 98),(R (R (R Z6818 u21 21) u68 68) u85 85),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3323,(R Z7556 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z377,Z3559,Z7709,Z377⟩,⟨Z1390,Z5100,Z1390,Z1390⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6098 u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2844,(R Z7013 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z647,Z3759,Z647,Z647⟩,⟨(R u32 Z1530 32),Z5306,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),Z6446,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3028,Z7150,Z3028,Z3028⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z3880,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5585,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2405 48),Z6664,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3181,(R (R Z7426 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u32 Z1212 32),Z4742,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1973 u70 70) u98 98),Z5836,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2672,(R Z6848 u68 68),Z2672,Z2672⟩,⟨Z3357,Z7583,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3432,(R (R Z7639 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4805,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2014,(R (R Z5956 u68 68) u70 70),Z2014,Z2014⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6929 u70 70),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z512,Z3619,Z7816,Z512⟩,⟨(R u32 Z1424 32),Z5147,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,(R (R Z6246 u21 21) u85 85),Z2202,Z2202⟩,⟨(R u113 Z2930 113),Z7059,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,⟨(R u32 Z1577 32),Z5429,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2319,(R (R Z6474 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3078,(R (R Z7334 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z4221,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨(R u48 Z2462 48),(R (R Z6726 u68 68) u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3228,(R Z7492 u82 82),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3462,(R (R Z7664 u21 21) u85 85),(R Z272 u2 2)⟩,⟨(R Z1331 u10 10),Z4978,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u48 Z2039 48),(R Z6008 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2784,(R Z6964 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R Z563 u67 67),Z3660,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨Z2228,Z6307,Z2228,Z2228⟩,⟨Z2978,(R Z7092 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z773,Z3847,Z773,Z773⟩,⟨(R u32 Z1627 32),Z5477,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2343,Z6528,Z2343,Z2343⟩,⟨(R (R Z3130 u53 53) u57 57),Z7382,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4445,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5750,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R (R Z6793 u68 68) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7520 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z346,Z3512,(R (R Z7680 u21 21) u85 85),Z346⟩,⟨Z1372,Z5067,Z1372,Z1372⟩,⟨Z2079,(R Z6057 u70 70),Z2079,Z2079⟩,⟨Z2822,(R Z6985 u70 70),Z2822,Z2822⟩⟩,⟨⟨Z626,Z3706,Z626,Z626⟩,⟨Z1511,Z5265,Z1511,Z1511⟩,⟨(R u48 Z2248 48),(R Z6392 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2997,(R (R Z7113 u21 21) u85 85),Z2997,Z2997⟩⟩,⟨⟨(R Z904 u2 2),Z3866,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1650 96),Z5547,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6610,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3155,(R Z7408 u82 82),Z3155,Z3155⟩⟩,⟨⟨Z1193,Z4649,Z1193,Z1193⟩,⟨(R u34 Z1929 34),Z5809,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2647,(R (R (R Z6823 u21 21) u68 68) u85 85),Z2647,Z2647⟩,⟨Z3327,(R Z7566 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z3564,Z7728,(R (R Z400 u68 68) u70 70)⟩,⟨Z1400,Z5110,Z1400,Z1400⟩,⟨(R u34 Z2144 34),(R (R Z6121 u21 21) u85 85),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2865,(R Z7017 u70 70),Z2865,Z2865⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3763,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5353,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3035,Z7162,Z3035,Z3035⟩⟩,⟨⟨Z989,Z3884,Z989,Z989⟩,⟨(R (R Z1786 u33 33) u51 51),Z5623,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z6680,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3190,(R (R Z7430 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨(R u32 Z1221 32),Z4757,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R Z2676 u115 115),(R Z6868 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3375,Z7603,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3385,Z7617,Z158⟩,⟨(R u96 Z1238 96),Z4769,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1993,Z5865,Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R Z6896 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 (R u66 Z496 66) 74),Z3578,Z7781,(R u74 (R u66 Z496 66) 74)⟩,⟨Z1406,Z5133,Z1406,Z1406⟩,⟨(R u74 Z2166 74),Z6144,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2872,(R Z7024 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z671,Z3771,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2307,(R (R Z6461 u21 21) u85 85),Z2307,Z2307⟩,⟨(R Z3047 u115 115),(R Z7307 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z996,Z4053,Z996,Z996⟩,⟨Z1796,Z5661,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z6698,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3205,Z7438,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z249,Z3439,(R (R Z7653 u21 21) u85 85),Z249⟩,⟨(R (R Z1304 u73 73) u81 81),Z4863,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2020,(R Z5978 u68 68),Z2020,Z2020⟩,⟨Z2769,(R Z6935 u70 70),Z2769,Z2769⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3637,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5173,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2211,Z6274,Z2211,Z2211⟩,⟨(R u113 Z2939 113),Z7066,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z741,Z3823,Z741,Z741⟩,⟨(R u32 Z1582 32),Z5455,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,(R (R Z6484 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3101,(R (R Z7339 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4297,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1852,Z5727,Z1852,Z1852⟩,⟨(R u112 Z2472 112),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3236,(R (R (R Z7501 u21 21) u82 82) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z309,Z3491,(R (R Z7669 u21 21) u85 85),Z309⟩,⟨Z1340,Z5056,Z1340,Z1340⟩,⟨(R u48 Z2050 48),(R Z6022 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2796,(R (R (R Z6973 u21 21) u70 70) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z586 u10 10),Z3668,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1479,Z5236,Z1479,Z1479⟩,⟨Z2233,(R (R (R Z6353 u21 21) u82 82) u85 85),Z2233,Z2233⟩,⟨Z2986,Z7099,Z2986,Z2986⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z5486,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z6580,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3137,Z7390,Z3137,Z3137⟩⟩,⟨⟨Z1166,Z4509,Z1166,Z1166⟩,⟨Z1899,Z5764,Z1899,Z1899⟩,⟨(R u113 Z2507 113),(R (R Z6804 u68 68) u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7539 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3533,(R (R Z7685 u21 21) u85 85),(R (R Z352 u67 67) u69 69)⟩,⟨Z1379,Z5072,Z1379,Z1379⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6076 u70 70),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2834 u115 115),(R Z6991 u70 70),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z634,Z3722,Z634,Z634⟩,⟨(R Z1517 u85 85),Z5283,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2259 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3009,Z7122,Z3009,Z3009⟩⟩,⟨⟨Z936,Z3873,Z936,Z936⟩,⟨(R u96 Z1655 96),Z5564,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z6626,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3165,Z7416,Z3165,Z3165⟩⟩,⟨⟨Z1199,Z4709,Z1199,Z1199⟩,⟨(R u34 Z1937 34),Z5816,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6828 u21 21) u68 68) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3337,(R (R Z7572 u21 21) u85 85),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3397,Z7630,(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z4783,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2002,Z5871,Z2002,Z2002⟩,⟨(R u113 Z2724 113),(R Z6919 u70 70),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 (R u66 Z500 66) 74),Z3595,Z7790,(R u74 (R u66 Z500 66) 74)⟩,⟨Z1410,Z5140,Z1410,Z1410⟩,⟨(R u74 Z2178 74),Z6160,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2890,(R Z7033 u70 70),Z2890,Z2890⟩⟩,⟨⟨(R Z694 u10 10),Z3794,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1560 96),Z5408,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R (R Z6465 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3052,(R Z7314 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z1004,Z4117,Z1004,Z1004⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5692,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),(R (R Z6713 u68 68) u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3210,Z7458,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z257,Z3447,(R (R Z7657 u21 21) u85 85),Z257⟩,⟨Z1309,Z4910,Z1309,Z1309⟩,⟨Z2025,(R (R (R Z5984 u21 21) u68 68) u85 85),Z2025,Z2025⟩,⟨Z2775,(R Z6943 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z544,Z3644,Z544,Z544⟩,⟨(R u96 Z1446 96),Z5185,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,Z6290,Z2218,Z2218⟩,⟨Z2959,(R Z7082 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z749,Z3827,Z749,Z749⟩,⟨(R u96 Z1602 96),Z5460,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2334,(R (R Z6489 u21 21) u85 85),Z2334,Z2334⟩,⟨Z3108,Z7349,Z3108,Z3108⟩⟩,⟨⟨Z1112,Z4353,Z1112,Z1112⟩,⟨(R (R Z1868 u68 68) u98 98),Z5741,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u112 Z2476 112),(R Z6746 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3259,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z320,Z3498,(R (R Z7673 u21 21) u85 85),Z320⟩,⟨(R Z1355 u82 82),Z5060,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u112 Z2065 112),(R Z6044 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R (R Z6977 u21 21) u70 70) u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z594 74),Z3677,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1490 u21 21),Z5253,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2237,(R Z6360 u82 82),Z2237,Z2237⟩,⟨Z2990,Z7105,Z2990,Z2990⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3858,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1643 96),Z5506,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z6592,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3145,(R Z7398 u82 82),Z3145,Z3145⟩⟩,⟨⟨(R Z1172 u21 21),Z4577,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1918 u97 97),Z5787,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2549 113),(R Z6812 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,(R Z7551 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z360,Z3553,Z7705,Z360⟩,⟨Z1383,Z5092,Z1383,Z1383⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6090 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2839 u115 115),(R Z7006 u70 70),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z641 u9 9),Z3739,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1521 32),Z5303,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),Z6424,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7142,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z3877,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u34 Z1723 34),Z5581,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2402 48),Z6644,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3176,Z7422,Z3176,Z3176⟩⟩,⟨⟨(R u32 Z1206 32),Z4725,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1958,Z5833,Z1958,Z1958⟩,⟨Z2669,(R Z6834 u68 68),Z2669,Z2669⟩,⟨Z3352,(R (R Z7576 u21 21) u85 85),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R Z167 u2 2),Z3427,(R (R Z7636 u21 21) u85 85),(R Z167 u2 2)⟩,⟨(R Z1275 u9 9),Z4799,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2009,Z5930,Z2009,Z2009⟩,⟨Z2749,(R Z6925 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u74 Z504 74),Z3616,Z7811,(R u74 Z504 74)⟩,⟨(R u32 Z1418 32),Z5144,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2191,Z6168,Z2191,Z2191⟩,⟨(R u113 Z2924 113),Z7055,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z716 74),Z3810,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1574 32),Z5417,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,(R (R Z6469 u21 21) u85 85),Z2316,Z2316⟩,⟨Z3061,(R (R Z7320 u21 21) u85 85),Z3061,Z3061⟩⟩,⟨⟨Z1015,Z4193,Z1015,Z1015⟩,⟨(R u34 Z1821 34),Z5706,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u48 Z2457 48),(R (R Z6720 u68 68) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3224,Z7486,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z267,Z3455,(R (R Z7661 u21 21) u85 85),Z267⟩,⟨Z1325,Z4932,Z1325,Z1325⟩,⟨Z2029,(R Z6002 u68 68),Z2029,Z2029⟩,⟨Z2781,(R Z6960 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3651,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z5197,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2225,(R (R Z6303 u21 21) u85 85),Z2225,Z2225⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7087 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z765,Z3831,Z765,Z765⟩,⟨(R u96 Z1606 96),Z5464,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z6500,Z2340,Z2340⟩,⟨(R (R Z3126 u53 53) u57 57),Z7373,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z1119 u21 21),Z4405,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1875,Z5746,Z1875,Z1875⟩,⟨(R u112 Z2480 112),(R (R (R Z6781 u21 21) u68 68) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3264,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3505,(R (R Z7677 u21 21) u85 85),(R Z325 u3 3)⟩,⟨Z1369,Z5064,Z1369,Z1369⟩,⟨(R u112 Z2073 112),(R (R (R Z6054 u21 21) u70 70) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2816,(R (R (R Z6981 u21 21) u70 70) u85 85),Z2816,Z2816⟩⟩,⟨⟨Z620,Z3701,Z620,Z620⟩,⟨Z1504,Z5262,Z1504,Z1504⟩,⟨Z2241,(R Z6376 u82 82),Z2241,Z2241⟩,⟨Z2994,(R (R Z7110 u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3862,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1647 96),Z5540,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6604,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3152,(R Z7404 u82 82),Z3152,Z3152⟩⟩,⟨⟨Z1184,Z4633,Z1184,Z1184⟩,⟨(R (R Z1923 u69 69) u97 97),Z5803,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2628,(R (R (R Z6820 u21 21) u68 68) u85 85),Z2628,Z2628⟩,⟨Z3324,(R Z7558 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z378,Z3560,Z7711,Z378⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨Z2136,(R Z6100 u70 70),Z2136,Z2136⟩,⟨Z2847,(R Z7014 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z648,Z3760,Z648,Z648⟩,⟨(R u32 Z1531 32),Z5309,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z6448,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3029,Z7159,Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3881,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5586,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2407 48),Z6668,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3182,(R (R Z7427 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u32 Z1215 32),Z4751,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1974 u70 70),Z5837,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2673,(R Z6855 u68 68),Z2673,Z2673⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3433,(R (R Z7640 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1281,Z4848,Z1281,Z1281⟩,⟨Z2015,(R Z5958 u68 68),Z2015,Z2015⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6930 u70 70),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z518,Z3620,Z7832,Z518⟩,⟨(R u32 Z1425 32),Z5148,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R (R Z6248 u21 21) u85 85),Z2203,Z2203⟩,⟨(R u113 Z2933 113),Z7060,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z736,Z3817,Z736,Z736⟩,⟨(R u32 Z1578 32),Z5432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2320,(R (R Z6476 u21 21) u85 85),Z2320,Z2320⟩,⟨Z3080,(R (R Z7335 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨(R Z1037 u82 82),Z4237,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u34 Z1830 34),Z5713,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u48 Z2465 48),(R (R Z6728 u68 68) u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3229,(R Z7495 u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z300,Z3465,(R (R Z7665 u21 21) u85 85),Z300⟩,⟨(R Z1333 u10 10),Z5001,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2041 48),(R Z6012 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2785,(R Z6966 u70 70),Z2785,Z2785⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3661,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1472,Z5217,Z1472,Z1472⟩,⟨Z2229,Z6308,Z2229,Z2229⟩,⟨Z2979,(R Z7093 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z774,Z3848,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5478,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,Z6532,Z2344,Z2344⟩,⟨(R (R Z3131 u53 53) u57 57),Z7384,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4457,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R Z1893 u33 33),Z5752,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2484 112),(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7531 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3514,(R (R Z7681 u21 21) u85 85),(R (R Z347 u67 67) u69 69)⟩,⟨Z1374,Z5068,Z1374,Z1374⟩,⟨Z2083,(R Z6059 u70 70),Z2083,Z2083⟩,⟨Z2823,(R Z6986 u70 70),Z2823,Z2823⟩⟩,⟨⟨Z627,Z3708,Z627,Z627⟩,⟨(R Z1513 u85 85),Z5266,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2249 48),(R Z6396 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2998,(R (R Z7114 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R Z905 u50 50),Z3868,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1651 96),Z5550,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6620,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3156,(R Z7410 u82 82),Z3156,Z3156⟩⟩,⟨⟨(R Z1195 u85 85),Z4677,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u34 Z1930 34),Z5811,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2648,(R (R (R Z6824 u21 21) u68 68) u85 85),Z2648,Z2648⟩,⟨Z3328,(R (R Z7567 u21 21) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z3566,Z7770,(R (R Z401 u68 68) u70 70)⟩,⟨Z1401,Z5116,Z1401,Z1401⟩,⟨(R u34 Z2150 34),(R (R Z6122 u21 21) u85 85),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2866,(R Z7019 u70 70),Z2866,Z2866⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3764,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5362,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3037,Z7164,Z3037,Z3037⟩⟩,⟨⟨Z990,Z3885,Z990,Z990⟩,⟨(R (R Z1787 u3 3) u33 33),Z5648,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6682,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3191,(R (R Z7431 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R u96 Z1229 96),Z4758,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1987,Z5860,Z1987,Z1987⟩,⟨(R Z2677 u115 115),(R Z6871 u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3378,Z7605,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3388,Z7626,Z159⟩,⟨(R u96 Z1241 96),Z4773,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1994,Z5868,Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R Z6898 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3579,Z7782,(R u74 Z497 74)⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨Z2168,Z6146,Z2168,Z2168⟩,⟨Z2885,(R Z7027 u70 70),Z2885,Z2885⟩⟩,⟨⟨Z679,Z3773,Z679,Z679⟩,⟨(R u96 Z1556 96),Z5386,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2308,(R (R Z6462 u21 21) u85 85),Z2308,Z2308⟩,⟨(R Z3049 u115 115),(R (R (R Z7308 u21 21) u82 82) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z998,Z4073,Z998,Z998⟩,⟨(R (R Z1812 u97 97) u115 115),Z5662,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2432 112),Z6704,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3206,Z7439,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z250,Z3443,(R (R Z7654 u21 21) u85 85),Z250⟩,⟨(R (R Z1305 u73 73) u81 81),Z4900,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2021,(R (R (R Z5981 u21 21) u68 68) u85 85),Z2021,Z2021⟩,⟨Z2770,(R Z6937 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3639,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5178,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2212,Z6278,Z2212,Z2212⟩,⟨Z2942,Z7067,Z2942,Z2942⟩⟩,⟨⟨Z746,Z3824,Z746,Z746⟩,⟨(R u96 Z1599 96),Z5457,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2331,(R (R Z6485 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3103,(R (R Z7340 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z1095,Z4309,Z1095,Z1095⟩,⟨(R Z1865 u98 98),Z5730,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2473 112),(R Z6737 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3248,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z310,Z3493,(R (R Z7670 u21 21) u85 85),Z310⟩,⟨(R u74 Z1343 74),Z5057,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2058 112),(R Z6024 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2797,(R (R (R Z6974 u21 21) u70 70) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z588 u10 10),Z3670,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1482,Z5242,Z1482,Z1482⟩,⟨Z2234,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2234,Z2234⟩,⟨Z2987,Z7100,Z2987,Z2987⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3855,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z5501,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6582,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3139,Z7392,Z3139,Z3139⟩⟩,⟨⟨Z1167,Z4537,Z1167,Z1167⟩,⟨Z1900,Z5767,Z1900,Z1900⟩,⟨(R u113 Z2508 113),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R Z7540 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z354,Z3536,(R (R Z7686 u21 21) u85 85),Z354⟩,⟨Z1380,Z5077,Z1380,Z1380⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6078 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2835 u115 115),(R Z7002 u70 70),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z638,Z3724,Z638,Z638⟩,⟨(R Z1518 u85 85),Z5287,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2260 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3018,Z7123,Z3018,Z3018⟩⟩,⟨⟨Z941,Z3874,Z941,Z941⟩,⟨(R u96 Z1656 96),Z5569,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z6628,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3166,Z7417,Z3166,Z3166⟩⟩,⟨⟨(R Z1200 u85 85),Z4713,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u34 Z1943 34),Z5828,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2666,(R Z6831 u68 68),Z2666,Z2666⟩,⟨Z3339,(R (R Z7573 u21 21) u85 85),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3422,Z7631,(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z4784,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2004,Z5872,Z2004,Z2004⟩,⟨(R Z2731 u85 85),(R (R (R Z6920 u21 21) u70 70) u85 85),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R u74 Z501 74),Z3613,Z7795,(R u74 Z501 74)⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨(R u74 Z2181 74),Z6162,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2891,(R Z7034 u70 70),Z2891,Z2891⟩⟩,⟨⟨(R Z697 u10 10),Z3797,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1561 96),Z5412,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,(R (R Z6466 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3054,(R Z7316 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z1005,Z4177,Z1005,Z1005⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R (R Z6715 u68 68) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z261,Z3451,(R (R Z7658 u21 21) u85 85),Z261⟩,⟨Z1312,Z4912,Z1312,Z1312⟩,⟨Z2026,(R Z5986 u68 68),Z2026,Z2026⟩,⟨Z2776,(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),Z2776,Z2776⟩⟩,⟨⟨Z545,Z3645,Z545,Z545⟩,⟨(R u96 Z1450 96),Z5186,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,Z6300,Z2219,Z2219⟩,⟨Z2962,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z761,Z3828,Z761,Z761⟩,⟨(R u96 Z1603 96),Z5461,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2336,(R (R Z6490 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3109,Z7351,Z3109,Z3109⟩⟩,⟨⟨Z1113,Z4357,Z1113,Z1113⟩,⟨(R Z1869 u68 68),Z5743,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2477 112),(R (R (R Z6767 u21 21) u68 68) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3260,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3500,(R (R Z7674 u21 21) u85 85),(R Z321 u3 3)⟩,⟨Z1360,Z5061,Z1360,Z1360⟩,⟨(R u112 Z2067 112),(R Z6049 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6978 u21 21) u70 70) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z595 74),Z3680,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1498,Z5258,Z1498,Z1498⟩,⟨Z2238,(R Z6366 u82 82),Z2238,Z2238⟩,⟨Z2991,Z7106,Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3859,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1644 96),Z5508,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6596,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3146,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3146,Z3146⟩⟩,⟨⟨Z1173,Z4585,Z1173,Z1173⟩,⟨(R (R Z1919 u69 69) u97 97),Z5788,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2550 113),(R Z6815 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3321,(R Z7553 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z366,Z3555,Z7707,Z366⟩,⟨Z1385,Z5093,Z1385,Z1385⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6092 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2840,(R Z7007 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R Z643 u9 9),Z3756,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1522 32),Z5304,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6428,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7145,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z3878,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5582,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u48 Z2403 48),Z6652,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3179,(R (R Z7423 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u32 Z1209 32),Z4729,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1971 u98 98),Z5834,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2670,(R Z6836 u68 68),Z2670,Z2670⟩,⟨Z3353,(R (R Z7577 u21 21) u85 85),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3428,(R (R Z7637 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4802,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2010,Z5943,Z2010,Z2010⟩,⟨Z2750,(R Z6926 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u74 (R u66 Z505 66) 74),Z3617,Z7813,(R u74 (R u66 Z505 66) 74)⟩,⟨(R u32 Z1419 32),Z5145,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,Z6244,Z2193,Z2193⟩,⟨(R u113 Z2927 113),(R (R Z7056 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z721 u70 70),Z3811,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1575 32),Z5420,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2317,(R (R Z6470 u21 21) u85 85),Z2317,Z2317⟩,⟨Z3075,Z7324,Z3075,Z3075⟩⟩,⟨⟨Z1022,Z4201,Z1022,Z1022⟩,⟨(R u34 Z1822 34),Z5707,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u48 Z2458 48),(R (R Z6722 u68 68) u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3225,Z7487,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3456,(R (R Z7662 u21 21) u85 85),(R Z269 u2 2)⟩,⟨(R Z1328 u10 10),Z4955,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2035 48),(R Z6004 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2782,(R Z6962 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3656,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z5203,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2226,(R (R Z6304 u21 21) u85 85),Z2226,Z2226⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7089 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z771,Z3832,Z771,Z771⟩,⟨(R u96 Z1607 96),Z5473,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z6508,Z2341,Z2341⟩,⟨(R (R Z3127 u53 53) u57 57),Z7375,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4409,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1880,Z5748,Z1880,Z1880⟩,⟨(R u112 Z2481 112),(R Z6787 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3506,(R (R Z7678 u21 21) u85 85),(R Z326 u3 3)⟩,⟨Z1370,Z5065,Z1370,Z1370⟩,⟨(R u112 Z2074 112),(R (R (R Z6055 u21 21) u70 70) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2817,(R Z6983 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z621,Z3703,Z621,Z621⟩,⟨Z1505,Z5263,Z1505,Z1505⟩,⟨(R u48 Z2243 48),(R Z6380 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2995,(R (R Z7111 u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3863,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1648 96),Z5541,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6606,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3153,(R Z7405 u82 82),Z3153,Z3153⟩⟩,⟨⟨Z1191,Z4637,Z1191,Z1191⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨Z2645,(R (R (R Z6821 u21 21) u68 68) u85 85),Z2645,Z2645⟩,⟨Z3325,(R Z7562 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z379,Z3561,Z7714,Z379⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨(R u34 Z2138 34),(R Z6114 u82 82),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2852,(R Z7015 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z654,Z3761,Z654,Z654⟩,⟨(R u32 Z1532 32),Z5312,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3031,Z7160,Z3031,Z3031⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3882,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5597,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2408 48),Z6670,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3184,(R (R Z7428 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u32 Z1216 32),Z4752,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z1975 u70 70) u98 98),Z5849,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2674,(R Z6860 u68 68),Z2674,Z2674⟩,⟨Z3370,Z7600,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3434,(R (R Z7641 u21 21) u85 85),(R u1 Z207 1)⟩,⟨Z1284,Z4854,Z1284,Z1284⟩,⟨Z2016,(R Z5966 u68 68),Z2016,Z2016⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6931 u70 70),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z519,Z3632,Z7837,Z519⟩,⟨(R u32 Z1426 32),Z5152,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6268,Z2204,Z2204⟩,⟨(R u113 Z2934 113),Z7062,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z737,Z3820,Z737,Z737⟩,⟨(R u32 Z1579 32),Z5441,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,(R (R Z6478 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3081,(R (R Z7336 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z4241,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u34 Z1834 34),Z5715,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u48 Z2466 48),(R (R Z6729 u68 68) u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3233,(R Z7497 u82 82),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z303,Z3467,(R (R Z7666 u21 21) u85 85),Z303⟩,⟨(R u74 Z1336 74),Z5007,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2045 48),(R Z6014 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2786,(R Z6968 u70 70),Z2786,Z2786⟩⟩,⟨⟨Z565,Z3663,Z565,Z565⟩,⟨Z1473,Z5224,Z1473,Z1473⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,⟨Z2983,(R Z7094 u82 82),Z2983,Z2983⟩⟩,⟨⟨Z775,Z3850,Z775,Z775⟩,⟨(R u32 Z1629 32),Z5479,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,Z6574,Z2345,Z2345⟩,⟨Z3132,Z7385,Z3132,Z3132⟩⟩,⟨⟨Z1148,Z4465,Z1148,Z1148⟩,⟨(R (R Z1894 u33 33) u53 53),Z5757,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R (R Z6798 u68 68) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7532 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3527,(R (R Z7682 u21 21) u85 85),(R (R Z348 u67 67) u69 69)⟩,⟨Z1375,Z5069,Z1375,Z1375⟩,⟨Z2084,(R Z6066 u70 70),Z2084,Z2084⟩,⟨Z2827,(R Z6987 u70 70),Z2827,Z2827⟩⟩,⟨⟨Z628,Z3710,Z628,Z628⟩,⟨(R Z1514 u85 85),Z5267,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2253 48),(R Z6398 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2999,(R (R Z7115 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z3869,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1652 96),Z5557,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z6621,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3157,(R (R Z7411 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨(R Z1196 u85 85),Z4681,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u34 Z1931 34),Z5812,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6825 u21 21) u68 68) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3331,(R (R Z7569 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z3569,Z7771,(R Z403 u70 70)⟩,⟨Z1402,Z5122,Z1402,Z1402⟩,⟨(R u34 Z2153 34),(R (R Z6123 u21 21) u85 85),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2867,(R Z7020 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z667 u73 73),Z3765,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1546 96),Z5368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R (R Z6458 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3041,Z7165,Z3041,Z3041⟩⟩,⟨⟨Z991,Z3886,Z991,Z991⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5649,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6686,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3193,(R (R Z7432 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u96 Z1232 96),Z4760,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1989,Z5862,Z1989,Z1989⟩,⟨(R Z2678 u115 115),(R Z6883 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3380,Z7609,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41841 ok41841)
