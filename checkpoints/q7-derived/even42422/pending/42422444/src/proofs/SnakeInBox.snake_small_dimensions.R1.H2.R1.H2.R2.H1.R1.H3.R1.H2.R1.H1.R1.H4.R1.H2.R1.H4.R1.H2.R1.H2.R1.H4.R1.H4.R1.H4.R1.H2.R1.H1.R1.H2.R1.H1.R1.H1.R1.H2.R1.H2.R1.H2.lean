import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31480 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 6862891436130552741904) (lf 90119) (lf 90119)) (node (lf 102266259734666) (lf 9371900864724097204300) (lf 102266259734666) (lf 102266259734666)) (node (lf 114912858300615) (lf 135251071401992) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 16375513114) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797121270329483274) (lf 9372080980121890029592) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1098981675520925860) (lf 909815644810723340) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 990910679573217476) (lf 882796795825520652) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372081034554964132026) (lf 1126015366704611410) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 47830836387863) (lf 6862945487022662680606) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 141303619682330) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051466) (lf 9002749776382260445198) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3457297) (lf 1099008064738984044) (lf 3457297) (lf 3457297))) (node (node (lf 34636696838159) (lf 7379508373079091216430) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661167575234) (lf 16510402721) (lf 117661167575234) (lf 117661167575234)) (node (lf 1925349) (lf 107762206408726) (lf 1925349) (lf 1925349)) (lf 3342675))) (node (node (node (lf 1006706695) (lf 8043591143241168617488) (lf 1006706695) (lf 1006706695)) (node (lf 11611185293) (lf 9372081013107238862932) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 1098987169857306632) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461525) (lf 7453367401470543560740) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 25840603766799) (lf 9371657643955939688476) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287311014) (lf 91270270795790) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 118211661586583) (lf 7748515293456293724172) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 111063962566706) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532435) (lf 7527109338470707314718) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 1157559255659610148) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 135249460084750) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 1126035160329830474) (lf 3293467) (lf 3293467))) (node (node (lf 1319065) (lf 9150503893848021368884) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 17248911468) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 991305) (lf 129752439291926) (lf 991305) (lf 991305)) (lf 3178869))) (node (node (node (lf 110510650499205) (lf 6641530511643681980440) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226767) (lf 137449759055994) (lf 12819226767) (lf 12819226767)) (node (lf 50033618231379) (lf 639588114645499916) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310192311) (lf 115459727441956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 927837190414786698) (lf 7379508363183486566428) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622837) (lf 1125988427059118094) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 129751768203276) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 1099008059235991602) (lf 2105599) (lf 2105599))) (node (node (lf 972878685320454280) (lf 9150566932148176764958) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105533) (lf 2105510) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 8707809036785230168078) (lf 14967070927) (lf 14967070927)) (lf 3227955)) (node (node (lf 810742502202318980) (lf 9372080996614564446262) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8634058124478159274122) (lf 891789701160206344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 107763280150554) (lf 62129722466349) (lf 62129722466349)) (lf 3342715))) (node (node (node (lf 1812062219) (lf 7379481339386699038744) (lf 1812062219) (lf 1812062219)) (node (lf 16174686381) (lf 1125988426656464904) (lf 16174686381) (lf 16174686381)) (node (lf 8929206034056095482002) (lf 82472767504396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827377979451) (lf 13154697284) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 8043681221830785957916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074909) (lf 11141390362) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 738668406630465550) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 115461874925636) (lf 3547567) (lf 3547567))) (node (node (lf 4093878299) (lf 9372026945722454507560) (lf 4093878299) (lf 4093878299)) (node (lf 178126521434181) (lf 1157540566109143108) (lf 178126521434181) (lf 178126521434181)) (node (lf 106390194915959185433296928) (lf 8707601875600417259542) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227973)) (node (node (lf 92919941079177) (lf 9298276008120105762874) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849541) (lf 675614714251886600) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 945863679390810138) (lf 139104127393965) (lf 139104127393965)) (lf 918841536836894748)))) (node (node (node (node (lf 1597573) (lf 8043483056850111528976) (lf 1597573) (lf 1597573)) (node (lf 128655344124042) (lf 9150666036628746534988) (lf 128655344124042) (lf 128655344124042)) (node (lf 113813078204559) (lf 1098953083654127624) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 137455463251994) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552868493) (lf 6641539521041959993372) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520925860) (lf 1157554856002420748) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 1062940780920668172) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084845) (lf 16375922804) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47830836371463) (lf 7527046288075924013086) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 141304022384666) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 909818393724010510) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 2015430) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802154638) (lf 9150566940944269787182) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5973286981) (lf 1098989370558283850) (lf 5973286981) (lf 5973286981)) (node (lf 1925315) (lf 909835986446925846) (lf 1925315) (lf 1925315)) (lf 3375457))) (node (node (node (lf 1122313) (lf 7896107262643771342864) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 9150666044325327929434) (lf 15906218125) (lf 15906218125)) (node (lf 7583965201) (lf 8707773004689676255240) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513076) (lf 945864784405479460) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 43433863536647) (lf 8043537106642709839900) (lf 43433863536647) (lf 43433863536647)) (node (lf 8120639543) (lf 882794047180668942) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 945864782794866700) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872510601273245884) (lf 134153707094066) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 963857191877664914) (lf 8043618172535514284062) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516145) (lf 1157562554194542628) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 107761669537806) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 16510500946) (lf 3490079) (lf 3490079))) (node (node (lf 160532187643941) (lf 8043735278220454035508) (lf 160532187643941) (lf 160532187643941)) (node (lf 50032947060747) (lf 17248977012) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121098281) (lf 16510009366) (lf 8121098281) (lf 8121098281)) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 7895909108658213191704) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 725162012505718792) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 7231763265011608305676) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050661371592886) (lf 129753378816036) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 9346855575561) (lf 9371756723147742019612) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 141298385469462) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 1108019658147921932) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 135256305729586) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397643) (lf 9372080983420424912926) (lf 32437539397643) (lf 32437539397643)) (node (lf 1450145) (lf 137450094862458) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 9003074035555431710734) (lf 17114587351) (lf 17114587351)) (lf 3359031)) (node (node (lf 1026919682631049348) (lf 8043699252721969889338) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 59928551710789) (lf 5534662808028219293704) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441399271468) (lf 1359898) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3441021))) (node (node (node (lf 1155211) (lf 8043591147639215128600) (lf 1155211) (lf 1155211)) (node (lf 168228903354419) (lf 725162012774154252) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158341) (lf 76969169600524) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702429936633724986) (lf 1622182) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14094090387) (lf 9371864809538799108124) (lf 14094090387) (lf 14094090387)) (node (lf 8389107741) (lf 107762944606234) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 909805195020681230) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211529) (lf 134153572876356) (lf 3211529) (lf 3211529))) (node (node (lf 103364831715468) (lf 7527109346167288709164) (lf 103364831715468) (lf 103364831715468)) (node (lf 112713432342661) (lf 1098986072023400516) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 91269531844630) (lf 2105567) (lf 2105567)) (lf 3162443)) (node (node (lf 828759099802173604) (lf 9298077857433082495048) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 121509793849485) (lf 1107967980832210952) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007368015970476) (lf 115462009143322) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 878300895061114926)))) (node (node (node (node (lf 106662426919044) (lf 6862900443329807499280) (lf 106662426919044) (lf 106662426919044)) (node (lf 59927477723173) (lf 9372062994310682837068) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 8707745983091911983112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407238955171892) (lf 1062940782531280932) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7526974222789667537028) (lf 7526983236581629083676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437260579666835947542) (lf 1157559254048997388) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 135804250415315) (lf 882782497342373900) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672121417788) (lf 1126034058402283636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10256777044238889312262) (lf 8043564129339985739806) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325111) (lf 882795697723179044) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 135251071451150) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 115462277578826) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843072142) (lf 9372080992216517935150) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 1157554860700041298) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 135253219000342) (lf 15906676901) (lf 15906676901)) (lf 3514795))) (node (node (node (lf 40133852209159) (lf 9150566924451595370512) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304812884133) (lf 9372063002007264231514) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 9224281838754483224584) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040562678857908) (lf 135253219115044) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 81605370723245044522893318) (lf 7822194192156302082076) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8120639529) (lf 945844441963970574) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 135253218918412) (lf 5973401685) (lf 5973401685)) (node (lf 1720445434923302974) (lf 13556596786) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1253401) (lf 9371783745845017919518) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 141300398866500) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 1062958373240930318) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 16510713964) (lf 3260709) (lf 3260709))) (node (node (lf 125905692598437) (lf 9150566944242804670516) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486237360290619402) (lf 17249026170) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906726091) (lf 91270471254042) (lf 15906726091) (lf 15906726091)) (lf 3449251))) (node (node (node (lf 900803498022609028) (lf 7379409281792660979736) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703081) (lf 91270270746632) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 8707502790911056789516) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554777) (lf 107763280150578) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82208726765350394861289480) (lf 7379535384781250838556) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845873339) (lf 1157540563022135318) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 7231799294908138962958) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 13289160772) (lf 3293443) (lf 3293443))) (node (node (lf 50029859659787) (lf 8043618178033072422952) (lf 50029859659787) (lf 50029859659787)) (node (lf 1614019) (lf 111061479538738) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 137448483930126) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 12215189671) (lf 8043735281518988918842) (lf 12215189671) (lf 12215189671)) (node (lf 51132458639373) (lf 891790800671850504) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639725) (lf 111055640870938) (lf 139104127639725) (lf 139104127639725)) (lf 3359103))) (node (node (node (lf 1663115) (lf 7379535382582227583000) (lf 1663115) (lf 1663115)) (node (lf 3557187621) (lf 738678858970333196) (lf 3557187621) (lf 3557187621)) (node (lf 6241820741) (lf 945832893064888332) (lf 6241820741) (lf 6241820741)) (node (lf 139105067032763) (lf 13557350474) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5704687645) (lf 8855419025868775440412) (lf 5704687645) (lf 5704687645)) (node (lf 16980091067) (lf 141300800765978) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 1098956382188814350) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260685) (lf 1062960576022282314) (lf 3260685) (lf 3260685))) (node (node (lf 990895282853224588) (lf 9150503889449974857772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8412670172896167502018) (lf 1126007669787672644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105565) (lf 882787994900512790) (lf 2105565) (lf 2105565)) (lf 3342667)) (node (node (lf 11745468555) (lf 9298239987019668127816) (lf 11745468555) (lf 11745468555)) (node (lf 121509793800333) (lf 9127018504) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663525072) (lf 16510402586) (lf 140753663525072) (lf 140753663525072)) (lf 1144046259834699888)))) (node (node (node (node (lf 11074117765) (lf 7379481334988652527632) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 9150566961834990714964) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 999912930287337614) (lf 909835985507401736) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028053) (lf 1125991177314582564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7527046286980976582788) (lf 8043492070646436053020) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015642742935) (lf 725162012908371982) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 9395650572) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067245757) (lf 945863679390810162) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118207768879251) (lf 8043591150937750011934) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292335) (lf 945846092506480676) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 909805195020877838) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 9003074068540780544074) (lf 3473689) (lf 3473689))) (node (node (lf 270361) (lf 8855337974269622157364) (lf 270361) (lf 270361)) (node (lf 972891882211819716) (lf 1157559258746617938) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1099008066820014244) (lf 1107996569074483222) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 9372062961325334003728) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 9372081028500401651824) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 134149546344456) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 9002920925262728740900) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198697611) (lf 6862972507520915324956) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639129) (lf 9530515470) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 8707809035685718540300) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 1098993765584617522) (lf 1056895) (lf 1056895))) (node (node (lf 828750302635278472) (lf 8043735266125826129950) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105535) (lf 115459862306898) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 7748542316153569624078) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 99517413499013) (lf 8043618185729653817398) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058124478226456770) (lf 141304023400570) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925323) (lf 11006148634) (lf 1925323) (lf 1925323)) (lf 3219847))) (node (node (node (lf 1138699) (lf 7379454317788934766616) (lf 1138699) (lf 1138699)) (node (lf 11879702673) (lf 945844441561317384) (lf 11879702673) (lf 11879702673)) (node (lf 8929206034056162730178) (lf 747680010911006732) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153058410315055288) (lf 1359922) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 79724190736521) (lf 8855274910680699322396) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124077) (lf 141303754178582) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 8707538820807587446798) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 8707773037675025088580) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426366930954) (lf 9371864816135868874792) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1613893) (lf 2105394) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 1125982378402201622) (lf 761937) (lf 761937)) (lf 3522881)) (node (node (lf 3825541157) (lf 9298140900131284402234) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114897932) (lf 78074452492296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 16509190170) (lf 132507057627309) (lf 132507057627309)) (lf 3506559))) (node (node (node (lf 42333143965709) (lf 8043681219631762702360) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171301) (lf 141296639819788) (lf 7852171301) (lf 7852171301)) (node (lf 121510330785989) (lf 891802895568371724) (lf 121510330785989) (lf 121510330785989)) (node (lf 138004481663163) (lf 1062964971921309778) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 151738242203676) (lf 9372026939125384740892) (lf 151738242203676) (lf 151738242203676)) (node (lf 12684992669) (lf 141303082745882) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 891802895702589454) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244303) (lf 1062964974068793426) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915351) (lf 9298239971626505338924) (lf 52228882915351) (lf 52228882915351)) (node (lf 8412670172895966150788) (lf 115462009790546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777825) (lf 1125982378402398230) (lf 1777825) (lf 1777825)) (lf 3162451)) (node (node (lf 15772000395) (lf 8043735291414593568844) (lf 15772000395) (lf 15772000395)) (node (lf 8707854109071898132620) (lf 882796795557085192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 14093533210) (lf 16577896691) (lf 16577896691)) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 17314168838) (lf 7379400270195359711248) (lf 17314168838) (lf 17314168838)) (node (lf 128655344124076) (lf 8855419052257054507084) (lf 128655344124076) (lf 128655344124076)) (node (lf 114912858300559) (lf 909801896485994504) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 2015258) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797121271134789642) (lf 6198817663272125448220) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134153036562613) (lf 945844441829752844) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716114) (lf 108862792368140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298289549712696230074) (lf 15839051884) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30238247673863) (lf 7379454321087469649950) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228341807) (lf 16510099482) (lf 4228341807) (lf 4228341807)) (node (lf 1126020867820241098) (lf 1107975677816373262) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490065) (lf 135255769530476) (lf 3490065) (lf 3490065))) (node (node (lf 52228882882575) (lf 8043591159733843034158) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570228418) (lf 945866983227408458) (lf 117661570228418) (lf 117661570228418)) (node (lf 1990885) (lf 9002893895968383074326) (lf 1990885) (lf 1990885)) (lf 3359063))) (node (node (node (lf 1543577607) (lf 8043618164838932889616) (lf 1543577607) (lf 1543577607)) (node (lf 15906218149) (lf 9298140915524447191126) (lf 15906218149) (lf 15906218149)) (node (lf 7583965261) (lf 135253218885640) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461493) (lf 7748515306650433257508) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 43432789811215) (lf 6641584557038233780252) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287310998) (lf 141298385403918) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164759) (lf 107761535320076) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131196) (lf 115462009143346) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782145171) (lf 7600896314765679738910) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 135250937389092) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 891820487888896014) (lf 16980353237) (lf 16980353237)) (node (lf 3326235) (lf 129756465823826) (lf 3326235) (lf 3326235))) (node (node (lf 1319057) (lf 9371864822732938641460) (lf 1319057) (lf 1319057)) (node (lf 972891882211803272) (lf 141303754883180) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 991273) (lf 9003074039953478221846) (lf 991273) (lf 991273)) (lf 3277173))) (node (node (node (lf 92919001325701) (lf 6862891440528599253016) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105872015) (lf 725156514947497992) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 6051171644292049518604) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371822294) (lf 9002956954059747770404) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 927837191354318991) (lf 7527082315773431414812) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 88520752578582) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 134149814779916) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 16375513138) (lf 2105597) (lf 2105597))) (node (node (lf 17044376608779) (lf 9298140884738121613342) (lf 17044376608779) (lf 17044376608779)) (node (lf 1515697) (lf 134151559979124) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 115458251046926) (lf 17114587355) (lf 17114587355)) (lf 3277107)) (node (node (lf 1026919682631073957) (lf 8043681238323460374586) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1679437) (lf 7453115184498247565320) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 13288914970) (lf 68726792233005) (lf 68726792233005)) (lf 3375485))) (node (node (node (lf 5033287691) (lf 7379508360984463310872) (lf 5033287691) (lf 5033287691)) (node (lf 11879653521) (lf 1157562552315494408) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 9002686724887965515788) (lf 1744981) (lf 1744981)) (node (lf 68727731871803) (lf 1126007670123216964) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850312) (lf 9371846795140289593372) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107765) (lf 17248337946) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 91268994777102) (lf 67626072694859) (lf 67626072694859)) (node (lf 3358983) (lf 1108000970208067652) (lf 3358983) (lf 3358983))) (node (node (lf 6241361947) (lf 9298275998224501112872) (lf 6241361947) (lf 6241361947)) (node (lf 178126521466949) (lf 1157554859760517188) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827037) (lf 90170020102166) (lf 1827037) (lf 1827037)) (lf 3260741)) (node (node (lf 97318121824393) (lf 9372062984415078187066) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871749) (lf 891795198718427144) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 13153894426) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 981891931620196380)))) (node (node (node (node (lf 1204363) (lf 9371648630159615164432) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9298239989218691383372) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 891820487486242824) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867061) (lf 882796797436133412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552835717) (lf 6715326497336932417564) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 10805673996) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 11141218316) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 2015398) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 47832447049751) (lf 8043555122140730982430) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 91270472278052) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1062940781054885902) (lf 8389369947) (lf 8389369947)) (node (lf 3293461) (lf 16778838138) (lf 3293461) (lf 3293461))) (node (node (lf 999887088878010510) (lf 9298140893534214635566) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4899512329) (lf 135253487525962) (lf 4899512329) (lf 4899512329)) (node (lf 133056612303042) (lf 945864783465955350) (lf 133056612303042) (lf 133056612303042)) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 8043681215233716191248) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318390243469) (lf 9298239996915272777818) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 111059801817096) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618382004) (lf 1062958374717325348) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 43433863667727) (lf 9371702679952213475356) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 1157532865903755278) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 1062958373106712588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 137452242026546) (lf 2089087) (lf 2089087))) (node (node (lf 963870386017198226) (lf 8855274911780210950174) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499769) (lf 11141390386) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 9224254820455253835790) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 137453047332946) (lf 3178789) (lf 3178789))) (node (node (lf 160532187676709) (lf 8855392017465150701620) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486237360290627659) (lf 2015393) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7583899689) (lf 137449020801046) (lf 7583899689) (lf 7583899689)) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 8043483061248158040088) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 88519813054472) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 891790800940285964) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050111280234678) (lf 134151425392676) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 26939175854093) (lf 6863008536317934354460) (lf 26939175854093) (lf 26939175854093)) (node (lf 67624059232283) (lf 88520752775190) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 1126035156169080844) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 909835989533933636) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442059) (lf 9297933724652820332584) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105521) (lf 107762944606258) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 9224434964440348983310) (lf 14967038111) (lf 14967038111)) (lf 3522871)) (node (node (lf 100617059377319) (lf 8855355991966666555450) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 639585915622244360) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873101) (lf 134151559610394) (lf 132507057873101) (lf 132507057873101)) (lf 3473789))) (node (node (node (lf 13624254603) (lf 8855247886883911794712) (lf 13624254603) (lf 13624254603)) (node (lf 168229171789875) (lf 1157507577001721868) (lf 168229171789875) (lf 168229171789875)) (node (lf 5704933445) (lf 882782497342177292) (lf 5704933445) (lf 5704933445)) (node (lf 140204713140467) (lf 134153707503732) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3557007385) (lf 8043708243428550230044) (lf 3557007385) (lf 3557007385)) (node (lf 12685107381) (lf 141300398063642) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 945833992576516110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 16510386244) (lf 3326217) (lf 3326217))) (node (node (lf 120957017759884) (lf 8043618180232095678508) (lf 120957017759884) (lf 120957017759884)) (node (lf 125908377215173) (lf 1157559257807093828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826977) (lf 11141300246) (lf 1826977) (lf 1826977)) (lf 3244363)) (node (node (lf 828759099802173576) (lf 9371864833728054919240) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130305886871693) (lf 9224047651573859532808) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 129755660517402) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878304193998700596)))) (node (node (node (node (lf 9463472261) (lf 7379409277394614468624) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 9372081008709192351820) (lf 59926403915789) (lf 59926403915789)) (node (lf 936862535504150670) (lf 107761266884616) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664576213) (lf 11141414948) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7527046280383705464964) (lf 7600770212876601507868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1396149973103861782) (lf 135250735890444) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 119311441748119) (lf 108861046800396) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 137455463612538) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10256777044239291965446) (lf 6862999530218191224862) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325103) (lf 1157532867380150308) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 1125991175838187534) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 9002956974950468698186) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 7822239241346715402292) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 14094180434) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 8707773012386257649686) (lf 16443547845) (lf 16443547845)) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 9298140877041540218896) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488437388) (lf 9372081016405773746266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 115457848393736) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 7748542328248197529636) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 96216999387275) (lf 8043555121041219354652) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639513) (lf 1157540562485264398) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 111060070252556) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118423230) (lf 1098989367538040882) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1677910025) (lf 7600959365160463040542) (lf 1677910025) (lf 1677910025)) (node (lf 1564857) (lf 13288915105) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 13288718350) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 137454792163436) (lf 3309861) (lf 3309861))) (node (node (lf 99517145063557) (lf 9298140896832749518900) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410416455883) (lf 141303754948724) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941739) (lf 909817289648668698) (lf 1941739) (lf 1941739)) (lf 3506553))) (node (node (node (lf 900812294115631236) (lf 7526983234382605828120) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583703057) (lf 88519813251080) (lf 7583703057) (lf 7583703057)) (node (lf 120410953375891) (lf 78074720927756) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554745) (lf 13288914994) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849072140) (lf 7527109337371195686940) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845889723) (lf 10805755926) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 891795199121080334) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 1098987173883838532) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 9297996775047603634216) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630403) (lf 141300800766002) (lf 1630403) (lf 1630403)) (node (lf 778333) (lf 1108019658282139662) (lf 778333) (lf 778333)) (lf 3440961)) (node (node (lf 12215238823) (lf 8043744288718243676218) (lf 12215238823) (lf 12215238823)) (node (lf 59928551661581) (lf 7453124191697502322696) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 129749620244506) (lf 139104396091621) (lf 139104396091621)) (lf 3383707))) (node (node (node (lf 1155085) (lf 8043618169236979400728) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 1157515273583230988) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433477) (lf 9395453964) (lf 7852433477) (lf 7852433477)) (node (lf 140204578791643) (lf 1098989370893828170) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 151736094523416) (lf 9150566931048665137180) (lf 151736094523416) (lf 151736094523416)) (node (lf 12685058221) (lf 115459526115354) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 1125977980355690510) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 13557612618) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 9371864818334892130348) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 1157562556342026308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810593) (lf 1062931982679687190) (lf 1810593) (lf 1810593)) (lf 3391821)) (node (node (lf 15772016813) (lf 9372026963314640552008) (lf 15772016813) (lf 15772016813)) (node (lf 8707854109071898132676) (lf 1098953083653931016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140753663525040) (lf 1062960569982205978) (lf 140753663525040) (lf 140753663525040)) (lf 1144052856904466556)))) (node (node (node (node (lf 13221601413) (lf 7379508356586416799760) (lf 13221601413) (lf 13221601413)) (node (lf 11879686309) (lf 9298140914424935563348) (lf 11879686309) (lf 11879686309)) (node (lf 5436465229) (lf 945864782526431240) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 108862657413156) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 8855148809891132719132) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 88520215707662) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068499) (lf 135249325867020) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104664527069) (lf 13153894450) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 118208171548823) (lf 6863008537417445982238) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 11007172644) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1062927584633176078) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 134153975529546) (lf 3195163) (lf 3195163))) (node (node (lf 270353) (lf 9150485879449511854132) (lf 270353) (lf 270353)) (node (lf 7969930299079227113608) (lf 135254024396882) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 991345) (lf 115458787917846) (lf 991345) (lf 991345)) (lf 3375473))) (node (node (node (lf 9740205152083120300038) (lf 9372080975723843518480) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318524477583) (lf 9372081032898448162936) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 16509894664) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 1107996570014007332) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198828687) (lf 7379481341585722294300) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 17248141326) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 115458116829196) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 135254023749682) (lf 1056893) (lf 1056893))) (node (node (lf 972865490711134344) (lf 8855392005370522796062) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548473) (lf 141301338390610) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 8707773007988211138574) (lf 6376054815) (lf 6376054815)) (lf 3522861)) (node (node (lf 125906229502117) (lf 9298140897932261146678) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 5534653800828964536328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1098968476816801818) (lf 1941613) (lf 1941613)) (lf 3244411))) (node (node (node (lf 1006739467) (lf 6641602569237720039448) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 10805641224) (lf 16174686383) (lf 16174686383)) (node (lf 8043744303020015894674) (lf 7231799293808627335180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410180837560) (lf 134151559610418) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 114910844559497) (lf 9150422815860589019164) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124061) (lf 1125988427595989014) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 82472901722126) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 111063828348996) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426501148682) (lf 9298140890235679752232) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1459212463857270853) (lf 17248993330) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056857) (lf 7231862349700968775702) (lf 1056857) (lf 1056857)) (lf 3547567)) (node (node (lf 2751766537) (lf 9371927876426256826426) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 9002650693891923230728) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 137447141163034) (lf 139104127590605) (lf 139104127590605)) (lf 3539327))) (node (node (node (lf 42334217707533) (lf 7822338305145354944536) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025317) (lf 882794047046451212) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 7748371178268217606156) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372081034555501134042) (lf 14094221394) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1237015) (lf 9372062967922403770396) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 1318938) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 7748371179367729233934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375377) (lf 14094483538) (lf 3375377) (lf 3375377))) (node (node (lf 34636696870927) (lf 9372026947921477763116) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 1622177) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 891820488425766934) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 12550791307) (lf 8855392030659290234956) (lf 12550791307) (lf 12550791307)) (node (lf 8707854107422429315212) (lf 945847190340386824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846332147) (lf 1098993765584617498) (lf 16846332147) (lf 16846332147)) (lf 7379382255796850196496))))) (node (node (node (node (node (lf 1138821) (lf 7600761199080276983824) (lf 1138821) (lf 1138821)) (node (lf 128654538801290) (lf 9298140910026889052236) (lf 128654538801290) (lf 128654538801290)) (node (lf 114912858267791) (lf 1062924286098292744) (lf 114912858267791) (lf 114912858267791)) (node (lf 1126035163149394130) (lf 16778215450) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 95117487743115) (lf 6346391615862070296604) (lf 95117487743115) (lf 95117487743115)) (node (lf 134152768102564) (lf 1157540562351046668) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098997070630109380) (lf 909818393589792780) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372076526007534436538) (lf 1099008062591500396) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 47832447000599) (lf 8043537107742221467678) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 17248993306) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331868874) (lf 91268994973710) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522833) (lf 1126029662503256172) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550765582) (lf 8043618181331607306286) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 1157554860163170378) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1107993270539550742) (lf 1876163) (lf 1876163)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 7600959357463881646096) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 9372026971011221946454) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 1126008767621578760) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 107763145932836) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43433863553039) (lf 6862945485923151052828) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 88520215904270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 9224254819355742208012) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 129755660517426) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 7822257243650597011486) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 141303754293284) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 7453367389375915655182) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 9003074072938827055186) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 7822347327737772490804) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1157562559026380908) (lf 1663051) (lf 1663051)) (node (lf 598057) (lf 9224434968838395494422) (lf 598057) (lf 598057)) (lf 3309941))) (node (node (node (lf 110512261111941) (lf 7379400274593406222360) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780697969049742) (lf 1157502079175065608) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823237144659) (lf 747675612864430092) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050661371822262) (lf 1108000968060583972) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 927837191354310794) (lf 7822230220953321111580) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622825) (lf 738678859641421846) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 16509927436) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 2015282) (lf 2105593) (lf 2105593))) (node (node (lf 32437673631771) (lf 9371927861033094037534) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 141303620092020) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 9002956941965119864846) (lf 14967070879) (lf 14967070879)) (lf 3309875)) (node (node (lf 1026915284316102788) (lf 9298059835337991585850) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535388921925) (lf 8707493781512778776584) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639378441600868428) (lf 111061815083034) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3391869))) (node (node (node (lf 5033385995) (lf 7527082313574408159256) (lf 5033385995) (lf 5033385995)) (node (lf 16174686377) (lf 725157614727577612) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369477) (lf 9224047653772882788364) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827243499579) (lf 111063963320394) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252833928) (lf 7822338307344378200092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 10804936730) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 78068681228302) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 9224317900536851087428) (lf 3383707) (lf 3383707))) (node (node (lf 6241624093) (lf 9372080988917983051816) (lf 6241624093) (lf 6241624093)) (node (lf 117111747322053) (lf 13154656324) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 9002749780780306956310) (lf 1827033) (lf 1827033)) (lf 3293509)) (node (node (lf 101716168335497) (lf 9372080998813587701818) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713566560397) (lf 7748308125674411048968) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 135253084110874) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 878304192522305566)))) (node (node (node (node (lf 1597579) (lf 6346391609265000529936) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9372026965513663807564) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439662223) (lf 7453367386077380771848) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528305913909) (lf 108862792564772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112711552966797) (lf 6862900449926877265948) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796951) (lf 17248124940) (lf 31339772796951) (lf 31339772796951)) (node (lf 1540282755513507862) (lf 135251071434764) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 114852675792889672658419772) (lf 16778575994) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47832446984199) (lf 6862972508620426952734) (lf 47832446984199) (lf 47832446984199)) (node (lf 8523341871) (lf 141298385584164) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 11141234702) (lf 6241869853) (lf 6241869853)) (node (lf 3326229) (lf 135256306401396) (lf 3326229) (lf 3326229))) (node (node (lf 999903581619609750) (lf 9371927869829187059758) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912455614661) (lf 1126010968322555978) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 1062958373777801238) (lf 16443613413) (lf 16443613413)) (lf 3440993))) (node (node (node (lf 22541129293831) (lf 7822338300747308433424) (lf 22541129293831) (lf 22541129293831)) (node (lf 130304007577765) (lf 9372026973210245202010) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448521) (lf 9002920909869565952008) (lf 14027448521) (lf 14027448521)) (node (lf 9150688575524852891828) (lf 13288898596) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 81604190059559036492267526) (lf 6641602571436743295004) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8120639541) (lf 108862456840206) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 13288701964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720445434923532350) (lf 945866977925742642) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 963870386419859607) (lf 9150422816960100646942) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 499761) (lf 17248337970) (lf 499761) (lf 499761)) (node (lf 9298154428528259072156) (lf 909835985910054926) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195173) (lf 1108019662845542482) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 9150539922645040398388) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486230763086635018) (lf 2105590) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8120770601) (lf 1108019658819010582) (lf 8120770601) (lf 8120770601)) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 6641539518842936737816) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 141296371187720) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 7453124193896525578252) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 16510124068) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 7379517370382741323804) (lf 26939175854089) (lf 26939175854089)) (node (lf 67624193450011) (lf 141297310908438) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 747680011045224462) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 945864786552963140) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 7379508369780556333096) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 141300398063666) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 134149948997646) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 100067236446375) (lf 9298077849736501100602) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710733) (lf 639585917232857096) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 16510140442) (lf 132507057873069) (lf 132507057873069)) (lf 3506557))) (node (node (node (lf 1171595) (lf 9297969744653746339864) (lf 1171595) (lf 1171595)) (node (lf 168229171806259) (lf 88520081489932) (lf 168229171806259) (lf 168229171806259)) (node (lf 7852433491) (lf 108861046603788) (lf 7852433491) (lf 7852433491)) (node (lf 140204713140459) (lf 945866983562952778) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 5704491033) (lf 8043735265026314502172) (lf 5704491033) (lf 5704491033)) (node (lf 12685107373) (lf 13288874010) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1062927584632979470) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 137452107808836) (lf 3178765) (lf 3178765))) (node (node (lf 120958896832669) (lf 7527172396562072010796) (lf 120958896832669) (lf 120958896832669)) (node (lf 117111478853765) (lf 135253084872772) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810649) (lf 135251071516694) (lf 1810649) (lf 1810649)) (lf 3260747)) (node (node (lf 828759099802157192) (lf 9298140907827865796680) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 130306155323589) (lf 91268592123912) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 1622042) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 927848737702264884)))) (node (node (node (node (lf 11074084997) (lf 8043492064049366286352) (lf 11074084997) (lf 11074084997)) (node (lf 11068316686594672459788) (lf 9372026966613175435342) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378728590) (lf 9002893888271801679880) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664576181) (lf 1098969579550310436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7527046286980976582794) (lf 7822131141761518780444) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107859607) (lf 1125988426924900364) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 909804095509250060) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245805) (lf 108864805044274) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87421443301523) (lf 7379508364282998194206) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819325087) (lf 108862658322468) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 882783596854001678) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 1108000970610720842) (lf 3408153) (lf 3408153))) (node (node (lf 270367) (lf 7822257255745224917044) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 17248698450) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 111060741341206) (lf 16443547813) (lf 16443547813)) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 9371927853336512643088) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9298276037806919712880) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 129751499767816) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538359) (lf 8707773020082839044132) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113809185431691) (lf 9297933718055750565916) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639157) (lf 1062938032275816462) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 9002920912068589207564) (lf 8120901719) (lf 8120901719)) (node (lf 1153061708849987774) (lf 1126010965704917042) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 3825410071) (lf 7822338308443889827870) (lf 3825410071) (lf 3825410071)) (node (lf 1564849) (lf 111061815795786) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 1098987170259959822) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 16510779508) (lf 3326245) (lf 3326245))) (node (node (lf 125906229469349) (lf 9372026952319524274228) (lf 125906229469349) (lf 125906229469349)) (node (lf 129207314800843) (lf 1126034058066739316) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 945846087204503578) (lf 16846250187) (lf 16846250187)) (lf 3539321))) (node (node (node (lf 900812294652502148) (lf 8043492068447412797464) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702701) (lf 882794046778015752) (lf 11879702701) (lf 11879702701)) (node (lf 133605092909203) (lf 9002650696090946486284) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315284664) (lf 111061815083058) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849072136) (lf 7822257242551085383708) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705696443) (lf 17248206870) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564270233) (lf 7453160223793056235534) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 135253219377220) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845128286218) (lf 9371783751342576058408) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1663171) (lf 115459526115378) (lf 1663171) (lf 1663171)) (node (lf 778329) (lf 10066542614) (lf 778329) (lf 778329)) (lf 3473729)) (node (node (lf 1384489) (lf 8855419042361449857082) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 7748272096877392019464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 409626) (lf 139104396091597) (lf 139104396091597)) (lf 3408255))) (node (node (node (lf 42333143932939) (lf 7822320290746845429784) (lf 42333143932939) (lf 42333143932939)) (node (lf 7852171315) (lf 91270270779404) (lf 7852171315) (lf 7852171315)) (node (lf 119311307530437) (lf 1098955282677186572) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204578791611) (lf 135253487566922) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 151738242007064) (lf 9298140883638609985564) (lf 151738242007064) (lf 151738242007064)) (node (lf 12685058205) (lf 141301337702426) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 747687707626733582) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326221) (lf 1098989373041311818) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 8855419034664868462636) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412634141899923931268) (lf 111063962566689) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1777873) (lf 10066739222) (lf 1777873) (lf 1777873)) (lf 3457357)) (node (node (lf 12550774923) (lf 9298276015816687157320) (lf 12550774923) (lf 12550774923)) (node (lf 8117504253868195217548) (lf 90169080578056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753663295664) (lf 13556596762) (lf 140753663295664) (lf 140753663295664)) (lf 5756068777307456864272)))) (node (node (node (node (lf 13221798021) (lf 7527082309176361648144) (lf 13221798021) (lf 13221798021)) (node (lf 15906250925) (lf 9150666041026793046100) (lf 15906250925) (lf 15906250925)) (node (lf 5436465225) (lf 1062958372838277128) (lf 5436465225) (lf 5436465225)) (node (lf 136905641205973) (lf 945846087204618276) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 17043571204107) (lf 9150296715071022415900) (lf 17043571204107) (lf 17043571204107)) (node (lf 135801968320663) (lf 141296773840910) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 891820487754678284) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664527037) (lf 135253084110898) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118209782161559) (lf 8043600158137004769310) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 17248321572) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 9529868302) (lf 16980353243) (lf 16980353243)) (node (lf 3244315) (lf 16510435402) (lf 3244315) (lf 3244315))) (node (node (lf 1319071) (lf 7822338320538517733428) (lf 1319071) (lf 1319071)) (node (lf 936859236700815496) (lf 141303754670162) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 925769) (lf 9002956946363166375958) (lf 925769) (lf 925769)) (lf 3457393))) (node (node (node (lf 9740205152083657170950) (lf 5829873772398985314328) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819226791) (lf 88520082333708) (lf 12819226791) (lf 12819226791)) (node (lf 8855378520966094717072) (lf 137448081276936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310421719) (lf 9224281854147646013476) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 783713206245908618) (lf 7822203199355556839452) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416622761) (lf 1098966829294845966) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 9002956940865608237068) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 1126015363751493682) (lf 1056889) (lf 1056889))) (node (node (lf 972878685320454294) (lf 8043744273325080887326) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548465) (lf 129753513468012) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 111060204470286) (lf 8523603999) (lf 8523603999)) (lf 3162419)) (node (node (lf 125905692565637) (lf 9372026953419035902006) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 747674513084350472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 1125990074983677978) (lf 68727060930637) (lf 68727060930637)) (lf 3277179))) (node (node (node (lf 1812045835) (lf 7527046284777389129752) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 1098966828892192776) (lf 11879686313) (lf 11879686313)) (node (lf 8929188018558074372242) (lf 7748308127873434304524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 16510140466) (lf 2056315) (lf 2056315))) (node (node (lf 6493974569610265067656) (lf 9297996768450533867548) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107771) (lf 1157562553255018518) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 9002686725987477143566) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 9002920942854914785348) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 9371927866530652176424) (lf 1286173) (lf 1286173)) (node (lf 1459212463857270853) (lf 141304022384690) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729121) (lf 7453223278585886048278) (lf 729121) (lf 729121)) (lf 3178821)) (node (node (lf 97318121824421) (lf 9298239979323086733370) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 1107963582785634312) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 108864805044250) (lf 139104127590573) (lf 139104127590573)) (lf 878288799225069596))) (node (node (node (lf 42334217805837) (lf 9371864807339775852568) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 1157532865769537548) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 90169349013516) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034555501134010) (lf 1098993768940339282) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 17044108140551) (lf 9372080982320913285148) (lf 17044108140551) (lf 17044108140551)) (node (lf 16980091037) (lf 2105370) (lf 16980091037) (lf 16980091037)) (node (lf 999920078253867210) (lf 8707601871202370748430) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408145) (lf 1098993771087822930) (lf 3408145) (lf 3408145))) (node (node (lf 52228882915343) (lf 9298276000423524368428) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 2105542) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1712289) (lf 7453367393773962166294) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 15772115119) (lf 9150539935839179931724) (lf 15772115119) (lf 15772115119)) (node (lf 8707854109071898083468) (lf 1062940780652232712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 15838576666) (lf 16443662547) (lf 16443662547)) (lf 5829873768000938803216))))) (node (node (node (node (node (lf 1204357) (lf 7822122127965194256400) (lf 1204357) (lf 1204357)) (node (lf 128655344107658) (lf 9371927886321861476428) (lf 128655344107658) (lf 128655344107658)) (node (lf 122609439695047) (lf 9127215112) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 1126034055449444378) (lf 2007157) (lf 2007157))) (node (node (lf 112710479126669) (lf 6420178592157042720796) (lf 112710479126669) (lf 112710479126669)) (node (lf 134153036538020) (lf 1062938032141598732) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098999269653364932) (lf 945847190608822284) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 135255769268332) (lf 2072701) (lf 2072701))) (node (node (lf 30238650327047) (lf 6862963501421172195358) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341883) (lf 137449758998554) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 108862792384526) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 16376184948) (lf 3178773) (lf 3178773))) (node (node (lf 105014031999119) (lf 7600959373956556062766) (lf 105014031999119) (lf 105014031999119)) (node (lf 5436416069) (lf 17248632906) (lf 5436416069) (lf 5436416069)) (node (lf 1990891) (lf 9224254824853300346902) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 1179955197938565127) (lf 7822320286348798918672) (lf 1179955197938565127) (lf 1179955197938565127)) (node (lf 15906349229) (lf 9372081014206750490710) (lf 15906349229) (lf 15906349229)) (node (lf 5436416017) (lf 7748542312855034740744) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513108) (lf 909835987386449956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43432789794823) (lf 7379454319987958022172) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825655833) (lf 141296774037518) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 909835985775837196) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 1622066) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 819742003801809042) (lf 7896044219945569435678) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 516153) (lf 1125990077601628196) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 7748515294555805351950) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 134154512400466) (lf 3408159) (lf 3408159))) (node (node (lf 160531650773029) (lf 7896161325630509187124) (lf 160531650773029) (lf 160531650773029)) (node (lf 50033081294923) (lf 16375881844) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121098313) (lf 134150485868566) (lf 8121098313) (lf 8121098313)) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 7600761203478323494936) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719405) (lf 725157614459142152) (lf 3288719405) (lf 3288719405)) (node (lf 185823505580115) (lf 639588116256112652) (lf 185823505580115) (lf 185823505580115)) (node (lf 1117028513516011702) (lf 9224317882944665042980) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1187857) (lf 8043591149838238384156) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 91270270861334) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 137448349712396) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 16778215474) (lf 2105585) (lf 2105585))) (node (node (lf 50029859676187) (lf 9372026940224896368670) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 17248993446) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 129751902421006) (lf 14967038159) (lf 14967038159)) (lf 3326259)) (node (node (lf 1026919682362613892) (lf 9371846811632964010042) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 51132458688581) (lf 76974940848136) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639371844329504812) (lf 129753513033754) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 7822230218754297856024) (lf 9597722763) (lf 9597722763)) (node (lf 1378133375436881971) (lf 1157503178955145228) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51132995625029) (lf 91268860559372) (lf 51132995625029) (lf 51132995625029)) (node (lf 1702428837122097210) (lf 129755660992620) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14161207443) (lf 8043699236229295472668) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 17247387674) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 108861180821518) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 7822230229749414133804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 17248583748) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 1107975678353244182) (lf 1827025) (lf 1827025)) (lf 3342661)) (node (node (lf 6789194545579406164104) (lf 8855355999663247949896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629963) (lf 82472499068936) (lf 130306960629963) (lf 130306960629963)) (node (lf 8855504637150434525356) (lf 1126007667169984538) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 981891931754414110)))) (node (node (node (node (lf 1597587) (lf 6641539514444890226704) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 9298276018015710412876) (lf 59926672416805) (lf 59926672416805)) (node (lf 999913480378728646) (lf 7748515291257270468616) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1675405039931916340) (lf 909818395200405540) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 6346382602072256233604) (lf 7379409283991684235292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307680279) (lf 1098966829160628236) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748167) (lf 1125991175703969804) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 135256306139252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10256777031044749778950) (lf 7379481342685233922078) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341855) (lf 90170758414372) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1098969578073915406) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 8707809069770579001418) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619609742) (lf 9372026949020989390894) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125765) (lf 1157562556744679498) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 13288783894) (lf 15906676933) (lf 15906676933)) (lf 3490145))) (node (node (node (lf 40133315338247) (lf 9371864802941729341456) (lf 40133315338247) (lf 40133315338247)) (node (lf 103915460010125) (lf 9298276025712291807322) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 1107996568134959112) (lf 16174948559) (lf 16174948559)) (node (lf 9298262528114529304756) (lf 1098987171736354852) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 81605370723237347941498886) (lf 6862963500321660567580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3825541145) (lf 909815644944941070) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 1098987170125742092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893577273406) (lf 1062960569982206002) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 963870386419851410) (lf 9297996769550045495326) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 96718788214909369626001440) (lf 107763280912452) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 945864782929084430) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 134156257230956) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 9298113875234985246772) (lf 95119098552453) (lf 95119098552453)) (node (lf 1486237360156401674) (lf 16778535034) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846266603) (lf 9224470997635414523926) (lf 16846266603) (lf 16846266603)) (lf 3424633))) (node (node (node (lf 756688309946753156) (lf 6862900447727854010392) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288670225) (lf 738678858701897736) (lf 3288670225) (lf 3288670225)) (node (lf 120410819158163) (lf 7748272099076415275020) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710125068344) (lf 137449960325156) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 44533509398537) (lf 8043600157037493141532) (lf 44533509398537) (lf 44533509398537)) (node (lf 67623924949019) (lf 882794047717539862) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 675618012786769934) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 1062958376864809028) (lf 3260675) (lf 3260675))) (node (node (lf 32437673615371) (lf 7822230227550390878248) (lf 32437673615371) (lf 32437673615371)) (node (lf 9445588753034933305504) (lf 13288874034) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 16509943822) (lf 14966972575) (lf 14966972575)) (lf 3375425)) (node (node (lf 11678318759) (lf 9371864826031473524794) (lf 11678318759) (lf 11678318759)) (node (lf 59928820162629) (lf 7231763262812585050120) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 13287964698) (lf 139104127639757) (lf 139104127639757)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 7379517368183718068248) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 141296639623180) (lf 1482805) (lf 1482805)) (node (lf 5973385285) (lf 909804095509053452) (lf 5973385285) (lf 5973385285)) (node (lf 139105067163867) (lf 1062960573874798666) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 5704687641) (lf 8043744272225569259548) (lf 5704687641) (lf 5704687641)) (node (lf 12685107357) (lf 111061479538714) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 9529671694) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 945866985710436426) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853224588) (lf 8043699245025388494892) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125908377247941) (lf 141303754555460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 1125991176375058454) (lf 1810641) (lf 1810641)) (lf 3293515)) (node (node (lf 12550791341) (lf 9371927884122838220872) (lf 12550791341) (lf 12550791341)) (node (lf 130306960629957) (lf 108860778168328) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577380161132188794928) (lf 134153707094042) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 954870335466537012)))) (node (node (node (node (lf 13221568645) (lf 9371702673355143708688) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865974057410572) (lf 9372081009808703979598) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 999913480378695822) (lf 9224254817156718952456) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 134706483601589) (lf 135251071631396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7527046286980775231620) (lf 7895918118056491204636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 1157562552583929868) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1062926485121548300) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245789) (lf 909834881834975282) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100615582834835) (lf 7822230222052832739358) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325179) (lf 909817295487451172) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 108861181018126) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 129755928952906) (lf 3424537) (lf 3424537))) (node (node (lf 270365) (lf 8043618184630142189620) (lf 270365) (lf 270365)) (node (lf 114912455598217) (lf 1098993768604794962) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 9002920917566147346454) (lf 15369543845) (lf 15369543845)) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 9372026932528314974224) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702695) (lf 9372063014101892137072) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 9003074032256896827400) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672215) (lf 111061680865316) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113811198713999) (lf 9371720694350722990108) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 10805690382) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1107996568403394572) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 14093533234) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210760) (lf 8043699237328807100446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564833) (lf 141300801519690) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 1126008768024231950) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 16779231354) (lf 3391789) (lf 3391789))) (node (node (lf 125905424130181) (lf 9372080995515052818484) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410416439435) (lf 1157562559563251828) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 1062939679260966938) (lf 2056427) (lf 2056427)) (lf 3187075))) (node (node (node (lf 900812294652559497) (lf 6641584554839210524696) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 108862456791048) (lf 11879702697) (lf 11879702697)) (node (lf 133605361344659) (lf 6051207673089068548108) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445854497302812229816) (lf 129753513033778) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849055752) (lf 8043618171436002656284) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 135249997602838) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 7748308128972945932302) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 7748542345840383574084) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033204142090) (lf 9371846801737359360040) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1728707) (lf 1318962) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 1098960780235325462) (lf 761945) (lf 761945)) (lf 3506497)) (node (node (lf 3288670245) (lf 9150566947541339553850) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 8707502788712033533960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 134148203626522) (lf 139104396091565) (lf 139104396091565)) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 7896107267041817853976) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639461) (lf 88520081686540) (lf 3825639461) (lf 3825639461)) (node (lf 134704738771155) (lf 747687707492515852) (lf 134704738771155) (lf 134704738771155)) (node (lf 138005018534075) (lf 1126010968658100298) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 151738242203672) (lf 9371927859933582409756) (lf 151738242203672) (lf 151738242203672)) (node (lf 16980091061) (lf 129753177489434) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 738668407570071566) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211535) (lf 135253487829066) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870935) (lf 9298140892434703007788) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412670170696942895236) (lf 111063963017290) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105561) (lf 1098960780235522070) (lf 2105561) (lf 2105561)) (lf 3490125)) (node (node (lf 15772115117) (lf 9372081006510169096264) (lf 15772115117) (lf 15772115117)) (node (lf 8707800064226900869260) (lf 91268592320520) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153054011597390000) (lf 1098989367538040858) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 5829855753602429288464)))) (node (node (node (node (lf 882795696314450053) (lf 7822230214356251344912) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12684992677) (lf 9372026969911710318676) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 13288669192) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 11006263332) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 17043571204103) (lf 9297870667660967264284) (lf 17043571204103) (lf 17043571204103)) (node (lf 855785096552431766) (lf 738678859104550926) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116164807) (lf 7453367388276404027404) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664395965) (lf 1126007667169984562) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100615985488019) (lf 7379535385880762466334) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 1098968479837356068) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 1098956382189010958) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 137452510462026) (lf 3277083) (lf 3277083))) (node (node (lf 1319069) (lf 8855355988668131672116) (lf 1319069) (lf 1319069)) (node (lf 972888033719779464) (lf 1157562557281550418) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 925737) (lf 9224317875248083648534) (lf 925737) (lf 925737)) (lf 3482023))) (node (node (node (lf 92918464454789) (lf 6346382606463792283672) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419407) (lf 10805583898) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 1126035155900645384) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 8707809048879858073636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927828394321764490) (lf 6862999529118679597084) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622745) (lf 1157559254183215118) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 9224317869750525509644) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 15838576690) (lf 1056881) (lf 1056881))) (node (node (lf 7969822190145161576584) (lf 8855419026968287068190) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548449) (lf 1360033) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 9002920913168100835342) (lf 14967070935) (lf 14967070935)) (lf 3195187)) (node (node (lf 125906229436549) (lf 9372062982216054931510) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058123378647646346) (lf 630578717978099720) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930605) (lf 11140481050) (lf 68727060930605) (lf 68727060930605)) (lf 3309947))) (node (node (node (lf 5033271307) (lf 7822194189957278826520) (lf 5033271307) (lf 5033271307)) (node (lf 11879686289) (lf 1157559253780561928) (lf 11879686289) (lf 11879686289)) (node (lf 8929206032956583854226) (lf 8707538819708075819020) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827377979483) (lf 945863685028069444) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674566190327676371080) (lf 9371783744745506291740) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094074925) (lf 90170758299674) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905947) (lf 1107967981234864142) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 9224281871739832057924) (lf 3514795) (lf 3514795))) (node (node (lf 1946378253) (lf 9298239969427482083368) (lf 1946378253) (lf 1946378253)) (node (lf 178125984563269) (lf 909834887673495620) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056849) (lf 7748371183765775745046) (lf 1056849) (lf 1056849)) (lf 3195205)) (node (node (lf 101716168335525) (lf 9372026955618059157562) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082829) (lf 675614712641273864) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 909834881834975258) (lf 130307497500845) (lf 130307497500845)) (lf 878304192388087836))) (node (node (node (lf 9887797112474236461066) (lf 9372026936926361485336) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 103366442524836) (lf 108862456823820) (lf 103366442524836) (lf 103366442524836)) (node (lf 9003002018649834406084) (lf 91268860755980) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372081034555501002938) (lf 135254024437842) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 30238650343447) (lf 6641584558137745408030) (lf 30238650343447) (lf 30238650343447)) (node (lf 9298010295745849426076) (lf 134151224066074) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126021967399051474) (lf 90169483231246) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3440913) (lf 15839314028) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431771) (lf 9372080991117006307372) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263121064130) (lf 134153707462772) (lf 113263121064130) (lf 113263121064130)) (node (lf 9445732885817342951584) (lf 7748515298953851863062) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 15772016779) (lf 9298113888429124780108) (lf 15772016779) (lf 15772016779)) (node (lf 1695823) (lf 11141185544) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 1099008059235991578) (lf 16846348531) (lf 16846348531)) (lf 6641530507245635469328))))))
set_option maxRecDepth 524288 in
private def p31480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42809c6c50d820d1c19c829f054217e4807c4a70c8528061a583410466401404845c38d8e1b0c36085c3140228e2803c5ad12c1400e2ca81c692af16a44ab4a11874628362d389f6940317044bf45c38d8e1b042e149eb8d8e1b143608a3712c216b44f945c38b7a170c4bd49bf92b20d7a4d1c347068209fa4b9c36312b326fc0d448e9847e073a417c6e10e09086636286c114221b1c506900f043220bc1a586c10d8a28443638a0d068e07b44d18a0106820d2c10c8233002640142b8834d009605b4048482f8432280436086c514221b0c50986c7141a15c41a6834b068e0d044b985a70b5227ac4ac81ed00960114417900311d205bc7f5c0690125086636086c514221b1c5068219201d2dbe1a383410505086636086c514221b1c50682191347169c4f5487d8d8a1b0c2bb85710c5218ac2fe848084332dbc03981a50d821b0c50986c7141a401c014804b105e066c129842901ae1bf436c873710fa268c0d689730b7e0b9c10c487d8d82401c0268feb10f940362bd834d0696026404b806701c5401e5b780190d8215ec2bb834d06960d1c803882f01c6019c80888e9012e06b480689a2a0230d342b8834102d9401e5b780190ae20d341a080c7200e06b40b68098a00f1b042bb834d068e268c8088feb8d8215c41a6834101d6401a5b7c6c50d8228443638a0d0aee15c41a683470682169c2d489eb12b23fac0d689a302e22dba806c14101d621f27f5c6c10d8a28443638a0d0b4e27ac2d489591fb220bc50086c3142615c41a6834112e616fc544807702e223a27ecc57b069a0d2c02580e496df23a4075887d009a0502500ca01164316347ec4a01a01a09bc36186c70bd2082c36086c51422284c506857b0aee15c459086091402404c7ec85830b1e11fc2d389eb07323d2c5b78feb1649404e36186c7044617a2808c14110f92c8680686c30d8e17a436086c51422283459081ad201f16a44ac500d8d861b1c2f486c10d8a28445098a0d13464024305822316431b0c36385e904162c847ec858f16d6169c2d4900b86be26fc0d350098d8e1b14361858d0c52161c2f1500782da23a23cec6dd0f39281e1a38341139f181c14445ed939e198c50345e98bda16042f4500586960d040348232a007057410585bf00ee0264544500183da0742318c6c50d821912315c6310b0618aa464c0ef01da23227ffc01900213ff600980109ff700540084ff9835a09fa7fbc1ad0511022e04580109feb0d942444ff380d60042171c2e30d253fc63d68fef8f8e1f127f6c57b069a0d2c04480e49fd70d6c3b38fe98dae06aa4dfc7330ecb1e1c3b249bd8d821b144df86c70b3626f27f3c06307593f96224877d80061df43cc86ce9fc715ec2bb801b00260e8a7f0c133000600f436486e78f6e1b9a7efc4a10efd3f7613c81aa9fb716941b04fd98d8e1b0c2d985e29faf1b042a6857e9fab09740d681e6916b3f5416e82d911693f5645782e711b93f4e35e84b50a5e15827e8c3390ad2063a7e7c51f1f9b0bd47e34fcb833e14940b64fc985de3f1e0cf816c9f8b067c1778311069d24ce49984fc88230d4421685411f7e10442bf83b3099a0de27d4c6c71f5129f653d8a7d069d3f0e2ff82a29f830d9429083f48bef1b1c2fb4fbf8a32146c1bc49878ea20cba208c42d082215fa499c45b08ba180c280490f92660294051890e926724cc05089869f7b0d441bb4fb59f6a0cba7ddc5f90c89062e0ce818a88230e3c2084fb98dc21e4a36dc6db0f5d3ede19782150ea21e3e3e387368dbf1b7c3c785608eef144c2e1821907b21ce43c887769f6b1d3c3e8c7d30fa11c6e38d870f8f721c3a7d9c1d303cd38f672384e51c793ec626986589f5f1dec38ec7a90e393eb603480109f5710fc0744fa9887217da7d3c5af0bd529ce12e82f3035a29c65398a71069d2c9e5938b29069d3e960d0813f0aee0d3a7d1c1ad03d93e862ff858a9f3f06b417982809f3b16442cb83f28273068409c4189833a06227cdc5af0b153e661a980109f2f163c2c5413f834204fa7cac3af1f271dac3bd4f918b6e162a7c7c5b90b153e363d486f89f170d542dc83c086fb0d4c1be46b18d721ac27c4c77b0f771ea43dd4f8780d208840474f858b2a162a3c1c7d30f051dfe1a983828da7111c3bf86110da61e923cac7b70f291c463cc87109f0715ec2b88011002e004c1fe4f8186960d0400e8f7f803608ca7bec57b069a0d2c04480e09eab3d541d846cd8d9a000a7bdcf530e391b4600186d30da13de60ba815b01621c6c37bc7b90ded2d4e2fd86268ed71ea43b5475d8eba1edc39e473596a6139457346d78dae1cd27b1c6c70d863d8a7bbc35500360f941bc4f759e9a1de27b9c05d1e893d9636386c31ec93d260018f4903551c1e3db87069ee301740af81589edf182c3048f6d84d63dae7af84469ed31e1c3bf4f678f321df27b2c2230bc93d8e1f185e29ec311241368f5f8efe1e1c3a24f5d82be03e27adc73d0e571edc3954f5984e609aa376c7b70dd91d0e3cc87429eaf0ebc7aac0030ed63d4e3d486cc9e9f3d3c1af476f8f0e1dba7a8c3c9075d3d3e3b48f4d8f6e1d727a5c6c50d82127c3214f498e561edc3644f4780ca084c1e68f4582be020a7a1c06700213d0657e8b8709ca2e5279fc4a108c13cf62e085c314553cee1a58347039607a279cc37b0731) (ReplayFast.packedGroup 6 0x86408d82470d8a28dc03c88371fb2168c4b042a98b2e0dda08dc119002a011c36c87c50d861b043638a3905d2145c3f886c5146e1adc4f5811b136a182c075868f10fe0854008865d0d861b043638a390ae215a41a0833905aa277c3318a2d00e2140210ac34d068e15dc08a813c8237069402386d90f8a1cdc36186c10d8e28e41748517048e1adc2bd857106820ce40d6897b02362dbc303868f0d2619742dd85c3043201b41fc85b9027f0b54103411b8d861b043638a3905d2091c2bd834d0696038441b8077049a085208cc0470db21b0c36086c714721b1451b813f0c0e182c4da86c70d82032c50f857b06960d3412380e5106e1dcc3618a390a2e15dc2b8834702320504244887f06b20d9410c8079084a046c1ec413f8d8e1b0402386d90196287c2bd834b069a091c07288370f8a1b0c51c82e90a2e1adc2bb83470d26050443f80eb136a04641d18365043201e408dc5c3148a06b4019896082331b04363834d068e15dc0a0887f01d626d42bd834b048e039441b89f313d603340d6807712f5032e36386c10aee0d341a380ed0195033636086c70af60d2c1a6824701ca20dc2bb8347148a00d4065c14110fd011e36186c10d8e28e41748197048e1b1451b857b0aee0d341a58715019626d4023887f09860acc09b802901da039450f8837006600d44b089f3019a06940d6897b00ee0e8c126835906ca08642128776819b0d2c1a381ec808f15dc1a68347027a091c36086c50d8e28dc2bd834d0696033441b804701c9033636086c50d8e28dc0668a25019626d408c813f0562046c4b0413f8d821b1c06589b5019a28943d683470d821b143638a37096a1adc1a082830c0e193a08dc34d068e15dc0a080290d821b143638a37096a1e2c37e86c31472145c0cb86b7009a27cc213856101aa14ec04d8fd1128d046636386c1068e0d04127824d12c23fe44bd40cd8d821b1c3a886c314720ba40cb86c5146e1adc08d8119023a251c4de82a906120cbc36086c70d8a28dc2bb834d068e05040668047106d033636386c10fe2093c126824912c225ec4c7804303e20042065c7510e4e1b0c36086c714720ba40cb82470d8a28dc35b857b069a0d2c15680eb10fe1b842aa84b5097e28944f9901f023604744a389bd06120cbc0c2809b01c220dc06686c70d8215dc1a38329049e032c4b08185009a251c08d813e819b1b0436386c5146e1b8425f89f3096a28942aa80eb10fe0ab43a887270d8628e41748197048e1adc535811b023a251c4de8309065e061412780cd12c2013452246e18d821b1c3628a37055a1b0c51c860b0f5a18c635b864e808f011c0248956848f1b1c36086e110fe40a41238749068e0d045b7827f0b2a08840e24293893e0a8a123c7490d821b1c14989470c621b8443f857b0ae20d341a58347068209fc14181a503c206b44bd8247137a03fc0e987ab15b2049c005816d011e08fc07147ab8d8a1b047dd42e78d8a1b0c23e85fd0c4d091e36186c10d8e28e41738293128e18c43628a370dc221fc159819900e61adc0e5898f0616091c7db4753865e04dc3a987178f621c5a3a4c34b068e1eaa149c6e50d8e1b043f8834b068e0ce414987490546047c00887ab8032004c7f181ed13d51d2614986310ad20d3419c829d03190a4e4de86e50c621b0436387f10526004400c80130e911d2e3a9832e8e930d2c1a390008dcb0d340338fd0852715a41a68339031a03ec36086c50d8e28dc370887f0566130c3618a390d6e15c41a6834106721d2c0b6860711f2193c28b82e90f561eb437286d90e921f14149868f06021974464c2d513bd18c636386c10fe21b14817863100d200444648947023e04843248b4695470b3c4ef48c98d821b1c318902f0fe201a400886e110fe1d2c30386c5146e0acc26186b711921b643d6864e91931b0c36086c714720d04318902f0fe201a40088571069a05b447c82e90a2e1b8443f874b0c0e039c0cc80730d6e15a439287c502ce1a3c0a3865d09fe28b23a5c6c10d8e15dc2b8834d068e0d040738283090605b44648a1e8c6340bc36086c70dc221fc3f8834706822b248168aa300221d2c8158283054b1b1c36286c30d8215dc2b4834706721654152829f0c4e26f40828a25089a18c4256502b8d8e1b04814c9b50d821b1c2b8834d068240a23a5c6c10d8e1b8443f8571069a0d044d1902a854b1b1c36085770ad20d1c19c85f90bfa0a94256874aa05f0d2c1a380190026079c7f189ea9547019c551502d95921b0436386e110fe15a41a683470672026c0c8894701fe0a7c4de502b936a40a60b680eb11f1408638b87b10dfd1d2e512810513791b8680f9021022b03ec36386c10d8628e43628a370d6e04548088119022e039c4a388f9144a26f432484b505520c245828b9d16b6051c0a28f6f0c9e1ed414986e10e95408681086c70d821fc47d650278a0228b2812c7d30e91408e303860b050626d2810c577069a0d1c0098140a03f0d341a385770279401e037801088371b1c360842308362852171c60b05c5255e36386c112ae169c80349578d8e1b044ab89f2a03b0d2c1a38fa28f1b158438b87b10f191b7636e8700a0371b1c36186c1129216f44a3501983c2400a7afc6c50d861b042fc86430c8a18a4245828b04de11147af8268a01f1b14360900ea02f16543145015a00a)) (q (ReplayFast.packedGroup 6 0x5bc0b383530d821bf406682150b06161c2fc8209054a0da458282e785ce23dc46f815311410da61a9857b0ae215a41a68339031a3f4405d86e107060dfc1fa812106d20042173c4b51262051c4ed42a58ae20d041a6816f008e1b1c36186c104320efc2f182a50a7616f417383d4854b011c36186c111fa23dc46f86630b7a2e9210ac6fd019a15c41a0834d02de1b042bd844b0b6616e41fc8219042a170c57c853b174a2e1427488f6842b15c42bd844b0b7216cc1fc82190d8a1b0c2c086290dfa03341a0834d02de011c360834b03e608cc0d681cf054a404c3d58ba30b7a0f5410a8bb90db228ca225c16706a6081c39b858a85cf28cc0a689e4854b1cdc2bd85710ad20d3419c8679031a0b9c1fa844b05491cde1a583410e4f16542c682328dfb1b0c36085fb0b6e19f2066c1670af615c42b4850109fe16e42fe82070dfa1c9c2c980cc8e4f15c42b485010b7213fc2fe872586a6162a37ec3531f0a0a92370c3530d8a1b0c2bd857108120eec1e085810b0e16c41bf862706ca0ff236cc4e702be2a1233cc35301ce17f479f416780da059a08ac6c30d820452318c6c70d8619e20b3c16700e218c233cc58d0bc918c62bd834b069a03842b8834102de1b0415683f90432170c29d8a89048e202a29dcaf902be2a22156c6c70d8616342d985e482cf0d347e8857b069603842b8834102de001402386c50d820d1c03881f5055a112c11982a50b1a0fd417381e90c6219e429d81668cf3011c36286c1107216a440b46318722014a29dc5710ad213f41a68fd10d8212fc25a8a6f153a032452644bf808e1b1436089e30b52255225ac14d028a2512225c57b0ae2088c80983f90432112c3d58ba2889715c41a0834d02de011c36186c10b7a0f5480d88fd028a2792156c0710ad215ec0f8841503f20d4c0e98383039e0a2c24582ad0b260b9c2c585fb15fa2ec45ac8f41172a106e1678f60855b15ec2b883f5054a06c40d6887c854b0d2c1a08b210465091e03c807b116d085602386c50d82059e47d85a91155011e36386c10ae20d341a08247008e05bc47c411b8722014208ac5af0d01011e12386c10d8e15ec1a6834b068e0d0419c804701f6046c0728fa5106e21fc08a821900f204cc52241198bd2170c54441158d821b143638a3706960ce41a08347008e03ec08d8fa510fe15ec1a6824701ca20dc08c86c3147204540b386090c16287c4da8fc113e627ac01a8a4500ee3fdc4bd4167822a1b04363834b06720d041a3804701f6046c7d2887f0266297a08ac57b048e04642b883f90b761b0436286c7146e0d2c19c8341068e011c07d811b1f4a21fc15984c30d8628e417485170d6e181c08a411b82321b0c36086c714720ba428b82470d8a28dc35b857b0ae20ab443f84c30566112c303811b04320fe42dd8115822a1a4a08dc44b032e1b0c36086c71472145c174811b143e085420d8167055a21fc07589b5008e03ec12387f10af60d341a5834100f201f441b897b01c212d4119806d002a06b400888e9054912d61e18b2108971b0436382ad10fe03ac5b789b488371b0436382ad10fe03ac4da83470682106c303828288371c9436c87ad0d821b1c156887f0d8a28dc26182b30c610f5657883cd14dd085608c804701f61b1c36085770ae215a41a68347067206344a38145028e277c51685010cf2085208dc6c10d8e0f5208cc04701f61b1c36186c10ad20d341a38339031a251c08c8a2d028e0ab443f80ff137a046c58485b51f8619ea08dc6c30d821b1c51c83410672197433188c88233011c07d86c10d8e15dc1a6834702361b0436385b9023203b450f43d5855a03b443f42ad808e03ec80f42158232046e09e887e82331b0436383390ad2011c07d834d031a251c3618a390fe21b1451b86b70aee15c426182b3020203fc51289bd089612b427f863f0cba162c08c86070c1611fc4da85971345046617485170d1e04567f8864e819b16341fe40cb88961202023c6c30d821b1c51c82e90a2e1b1451b86b7068e0d0402386d90f8a046406585bb05c61a4c4e789b48197046c12386c70d821fc42bd857107fa0fe410a8071022a3e0c06580cd143e0d944f941158d821b1c1238a6b02320d1c1a0811510fe09fc07589b4842b085436086c7048e0d041a58119046625ec2b8857b02360fe41a68077042620dc07085b900e2081411f8b0c842b1b043638119008e1b643e286c314720ba428b86c5146e1adc1718693140e26d208dc119048e1b1c360834b0682086408d823312f6170c03e8a888237046402386d90f8a1b0c36086c71472145c3628a370d6e0d1c1a085bb16420b8c14489b48233011c36c87c50ee61b0c36086c714720ba428b86c5146e1adc2bd85770ae215a408c811b042a16ec2c886930d22181c304865d143e0ab410c85e30b6212241ac8391081e285420d83d5074e409a156c6c70d821b0c51c86c5146e0ba402386d90f8a145c35b82150b761a4c3048a1f0c0e046c2bb85711fe9085608d81190d821b1c12387f10af615c415683fd07f20d9450f80ed10fe08540388f8287b301c400842ad8d8e1b043618a390d8a28dc1a3834120460ab21bbc06d00210ab602386d90f8a1c9436186c10d8e28e417485170d6e1a3c156865d0d861b043638a3905d2145c0cb824706820ce40b382d5154629e2156c6c10d8e) (ReplayFast.packedGroup 6 0x9405880031ea61be22e1c6130c42162a29dc25f01c10e7e2a186b4873b0e742ba839e897710cc28d857e889f10ec070424b849617ba225c6c30582186c32b442385d21a42066c11d057203321c1c58f06e90db62c7837886d3158c2b383f884a3131c2a3842d0afd05c60018f7b02a905b603583ba819b132c09e40498d861b0480888fd019a012436186c10aee15c41a38341091228840788368819b1b0c36086c51476011c1a6857b0aee15c41a0816d019a28842d385a913ee25941d0804d07062202066c17102da033404d80490d861b043628a3b0fe6011c2bd85770ae2169c2d489f712ca0e841b2836d009600a41288a13002220ec211819b01aa1c143ad8793090611342278a27146614247e9416d808e1b0c36086c5147605b45064247847e08220b6c39100921b0c360834d0aee15c41a38341028205b4141844b110105c603680cc82cb0e440f640cd848e03340b280490d861b043628a3b008e15dc2b8834b068e0d0414489b70b5225940f68391009a122444080ef144104662d985911ec9033636186c10d8a28ec023834d0af60d2c066883b0c62038a082c283039103360b280490d861b043628a3b008e0d342bb85710682046400a80cd02e223f41238391091214ec5108a9101e216a403b89b712ca06b44bf40cd8052011c214825303361b0c36086c5147601cc06b87050e021d6c3cf87930e322834014816500921b0c36086c51476011c35b834d0aee15c42b483390722122451084bb0a762afc5b585a908e225942b0804d110203341598105026d14ee36186c10d8a28ec02485770ae212245108347068218341b4c283136d046608c801906d112d63008f4a86d31b0c360836913ee0d341a385770282220406380490d8a28ec0238571202223f40768a21091212d42e143698d821b0c3628a3b0b4e011a08cc6c10d860d341a38577028222040d28049008e15c41a0817111fa03b40758a21136e122408c807700f225fc50981ad06ca0da208cc6c30d821b1451d8047068e0ce452285a7006627dc4b2836514e604621eac3e500d602420b2c1650d821b0c2bd8577008e1b1451d85a7074227da0b2c6c30d821b1451d8047069a15ec2bb8571068200a42d385a913ee25941288399009a012c02288811076066415984c308520f5406b87030e0a1c043c8875b0f3e1d5c3c98719026e05940b684b580921b0c3608347068223f407680eb144226dc1b28289035a02620b2c6c30d8215a419c834d01f606444a486b70ae20d0453381710302060c47e832f02ca15821eac6c10d86011c3628a3b0b4e27dc2d48965009620ec25a81e107a912d603980470d821b0c3628a3b0b4e27dc2d48965009a220402486c30d820d342b88347068205c4144844b91fa03ac4db4251808e1b0c360825104a62594025883a87ab15ec2b4834b0672105c12286c30d82285c4c880a515750ac63c8870281a7094c21480d2820b06440c18948819b1b0436188810fe60d342bb8571068205b447e80ed1442120407384a100221b940944049869a15c41a0816d0d821b0c3628a3b008e15ec2bb80491422012436086c311fa065c30386c51476011c35b857b0aee00a408282b30986169c2d489f712ca0e6402580cd107601cc129842901ae1c0c3c887b30c9d041636186c10d8a28ec0238881020a091e36086c30d8a28ec506804680931b0436186c51476011c50686c10d8601244db88fd0d8a28ec023834d0af615dc1a3824702820e8444080cd00360ac4806901d0b850ac636186c10895091e36186c10d8a28ec12382b1056625940268880848f00a430386c30d821b1451d80470d6e091c44084c30b522594025883b07aa193a225c36501da28821eac0470852094c36186c1032e1ebc3d886ff01ae01e40768a1306ca2882123c6c30d821b1451d8047020b01342e140498d861b0447e81050d8a28ec023826f10fa18ac07588810b4e27dc1b29009020a21f41a683470aee050400b86c30d8a18ac36088fd06ca01240268a131076400c03c8a0101320462082c6c30d821fcc362834d0aee0d1c19c85830b2a16341ea8247096a112c29d897f202a039c226813d0c86220415181048a7716542c9834d0ae20d0433c816d0a7519e636186c10d8a28ec2bd857706960d1c0f683a312ad14ee12384b5041616342c9857b0ae214ec1f9806b011e1b0c36086c51476011c318ca0d0d861b043628a3b008e012c2e1c5a912c914ee10586c30d821b1451d8047201a02642d385a913ee012c4b242478b261b0c360834d0ae20d0439b824702e225fc509811900fa23f225ac6c30d821b1451d80471fc62832225c341068e165436186c504fe18aa1eac5930d861b043628a3b008e15ec2bb8571090228842d385a913ee25941d1804d11021b0c360834d0ae20d041c1c0ed02da23f2082c10513810da64b285ab13ed0ab611f80c48433128409441198d8e1b0c08c8218854b0d4c00b839106e9091e2bd857107ea0ff42d88630820b1b0c3608105144d08562fc8f5f08c6189a0b7c5f90b1504160828ad8819b0d0419c80cd05aa03341a985fb042a17ec1a98167008e08642b88341069a05bc36386c50d861b042f485c30a762a2447d8247101616a42d388ab1fb2238a10ac57b0ae2059c15683f907fa16e40fbc5930b15059e39b81f70b1503362b88341069a))) (q (q (ReplayFast.packedGroup 6 0x262e2b884b50ad217fc27d86c30af620cc4dd80899fda022431f8a2707e9262636286c30d8226344c4898b1fab19847b740c396fa1b1c36185830b0e17942f1837f0efe2d040e981cf0186012c7f640c38ad20ce4061812503191f5e125879d0fad3f4e0f081ce9fa307540e78b409f8716c403583eb07791eb62c787ac9f830d2c1a381ed0026036480880909f7f16c41de4fbb85761962499c56d0aca134426589329f7314642804fb780e208241de80bb1f613ed600e83749f67096c2fb4fb1863e063a7d2c04d05860502555caa9155615fa455c23511553e7e1d1856709593e2e18c82a29f0f0e141c04f85899605027c1c68f1ef73fbc4c34f6587920d8c1d7846309b2117a7b1c28b03a13d7e0738d749ea7118c22c4f4b85ee0a0a79fc0250fa52ee62398362974b1b3c38f815697470bcc12a834e970b11cc65e4a338d0a19f428e8a3295eb2bd4579834e96df11a43084b0d872207aa584c3cd079232024f8c3c9075b11a41adc35b0ec21dac1d683ff13e21dfa57cc2610bed2bae217837e95b33ed435748df8716237a564c76b075d2afe15e81ea9547122c3bf4a9d92f62322548c0191e852a162398a4486b70d6c1c2838113e3122c4f84a79888a29ce1c28a6f89160e02535c42b0829299e7d981cc94bf1d941b14a4d80461b32522c3c906c51f4e36689e50ed61f4a3aec75d04d528ee3a186ce813302640028094947308d4306439f8d0619f418e839e946f1a1433d82f10d5128ce17b86a8945b0ffc1d6801707860dca513c3910701289626c845f08c628864bd8362943f0d7c3e9c7d30759285e501845e89eb13bc27a857e942b1a0c35483310d6928462c98374941b11f4503c45d1407001c1bc49f78c0611824f9cf4d06bd27c6222877b0ef21dac7a683ad0fa60d6a4f5c38506fd27964bd835e93c7008c36749df87623e4c22349db88da11124e7cf930761270637a8766936f1dfc1c083ff070a26d67a783ac9347005c1c88fbc8d030e341bf467f8d02161c33f49919ece11224c7c729065d25fe139826892f73d34001496b89b20eba4b2c28b12c307540e8495f87162fba4aec1e103811fc63f881e104fa073c0e88319069d255e08887110d9d255601086d092931b443a28268928f09ec0ef900291fb09d413447918b2e1e4247dc43701c523e6335858a91ef07740e748e38eae1cf21f8c3f106f1237e1e4835e91930f242358362916f076c0d348ab8516074a450c3b11103122c43fc3ff0efd20ee272837f07020ffc24583b11f261d3241cc1d5039d20de01186d0902f3da4399480b84e21ea23e9c38507fe0dfa34bc5fb0d2e1a0a3e3c46b0f0d1ee601080c90d9a1bbc04047b784e61ea613487a39eb606aa0fbc3510bf607da3d0c26f041607223cfc46908891e6636f87d88f2f165c1bc47938b2e00741bc4791803a07223c3c4451eea0d8a3adc5fb1f091d36272844884971afc12544238d76108a171c6bd05c51abe35c86ae8d5b1ae435640d183360342327c6bd0c9d1a3635d868c81af066c06b4137833204da347c6bb0d1d1a4e35d86928d171aec34546918d761a422f7c6bf0bdd1cee3ad873a8e531e4439446d58e9a1b523a3c74d0e8d1c8e3a687228e1b1d3438646f58e9a1bd2375c74d0dd51c863c387208e171e1c38546f38f0e1bca3bac79f0ee91e163e38784804f1f4c013478b8f321e8a38fc7990e3d1c263cc87088f131ea43cb46ef8f521bba374c7b90dd11d5e3db87a08ac31e4c2b047558f161582371c7890ac10cbe3ab832e8d931d5419740278dc6009a001c6c900051b5636a80028d971b2c00140d5833603520c2c19503090e7e360839e8fe71b147d8453b834614ea227c1a3089d0f5600d83d485530074154438386a20e0a0b6c35502d90db61a8836c81a7066c06947f1802a40623e2c3511f7d1ef615e8fd48f6300647c347af857a3e7a072c1a301c9037e0d180de81bb068c06e40e38346038a1bac35106e903860d180e082d7067c0b54169833e05a21dec355077906460ce8190831b06740c645f58d8e17d22f9c6c70be517c636385f086e70d441b9437986a20de222ec35708b9116e1ab845a88b30d5c22c437186a20dc21c0c35307010dfe1a9837e88bf0d5c22f446186ae11821dcc35507710f061aa83c0828306840a0413b834204ea09ec1a102790eee1aa83ba877f0d541df47ad8b623d8a354c6c30d51196e362865a8d6b1b0435a46598d8a196232bc6c50cad19563628654831f06740c746b38d821aca353c6c30d4d1a9636186a48d471b0c35146a18d861a823a4c0690e9103360d080cc8f5701c47c547778d0e1a0a3acc32f0ac23ee43ac47738a520fca3a7c74f065d1d46197875b0eb1019e03380d90125106606c80bc882710642b38412855b01b4156424780da091a3a4c5b30452081a367c6cf00051cde11f81d28e0b0324057460d80c218321a6c34d0af60d2c071801301c11c0e3cc87bc808f1b143608047146216a44ae47018d8e1b0c0238a2b0cc2275237fc1ef0bc91ade57e8f71151918c62b885690a021b1c3618ba1170e18c435b86128dfb019427483b08df31b1c36286c3146a257c2d689f08dcb199433180488dc30f2457546d9828e25aa35bca8d079a2e8233cc96b0cc225da318cafd09d22ec2052c0a3014a2442309ca05140616fc4b7460d82ea) (ReplayFast.packedGroup 6 0x1c6e23483608df31d0c1344047975a1adc5d886c50d82160c322828b0c86122c1a68b8716fa252c4c884b5008e138c16489ba8d6f1b1436085830c8a0a2c321848b0b021b0c33d867d09b20b245be84b5137517064c6896c869b2eb42c08b7d0b06403c56a86b70b8201c41a689e70ae215a45a081cf03de08fc55d84ff15fa0f041ff89dc8d6f16045be834d03622c740248341069608cc0ea89ef0b822ec4038820b13ce15c42b484ff15fa0efc27383c307ca2d9c0d3900b0e660e147b48a6f0891170638d8bac869b279c2c085710ad201c41a685c1078628722e0c9ef0b822d9c2c186c50d821f1c245864317590d362e08b670b0201c410382c9040a27bc2c186c30d8215c41a0867b09b22d0411f834d1f8e11ac223877b0ef21c747a686b706c60f0c04b434d8ae20d041a68fc708d6111c3bd87790e3a3d3435b8363078602622e0cbad0f5a164c5d485970b0201c410280491742160c36386c50d861b04322871b1e762ec43448a3512fa1be42e089f506ce283a3d6c5931752165c58e858100e208140248ba113ce160c36286c10ae215a45d686451e761c6c5d886890f5a084c54683e5143b13fc1df471b8b06160436186c10e3619ea4f7c9e71729106e273841a93db1e242e349e980e20efa38dc6c50d82160c3228643091613644f385810d8615dc2b4867d059227a4255856906720634145834b068e0d0414f89ed13de28747b08ab30e362bd250ecae70e362a9a4f7c40905591c6e0ba802500c2056c38d811293db2b447b08acc93d3160c8078b7c93cf262c5be49e180c200947bc49318cbe24c24eec581147227124e6c06113c9271e0388206938b01c410449c380d60f941de499b8b8216fc4e64991975a12d45ca498d8d8e1b0c4f385bf13d125e65718b3b166e20ee032883a92c7088400c81c492b726447c847a985161cda380c347067212d425082a28dff15ec2b4823f08291b8600a81e100a9182600a8608822b0d4c7c840c38dc22bc2024cb7d0af604540618569082a263402446f9870a1b1436186f90b56169c4b1411593d60452304c1e10389059613c81a8823308a41fa41158186012436386c50d861b042bd8571175a2df42d98119096a252c08a86090e92059437f83f50bc6160c321864509163cec0238b8f173e2dcc54b846907960d7c7ba84448dff059430386090e9216cc0618bad129604545be81190d8e1b1436186c10b1e179410586ff008e2e3c5ae8b29152e09cc380805f072206ac3d48a630e660a2c41b8649094e2b7237fc11916fa030c024857b0ad20d2c1a381e903da08fc1c886e482cb18243a485b301862eb44a5811516fa0d4c08c857b0ae20d2c1a3895b07ea163c2c585f9176e1bfc0b2804692b7012436386c50d861b042f18b210b062edc3228f3b008d18262d980c3175a252c08a83410c1118fe31f8b6b12a711cc2368b6092972df425a85710ad213f2380c6c70d8a0d1c1a08281165209cc4cd894d0b522662372c41506fd12fe2c6858a808f1c0425f86e5008d1eb636386c3129616a44bc47018d8e1b1436187010dca197c4ee89e10b52254a380c6c30e021eb42d4895b0cc225423d6c6c50d8628bc33089d68dff163c02486c70d8616cc3d685e503de1bfa3d6c58f06a6197406180490d8e1b0c2b885690b66162c2f281ef0f5a13ec2288380937b082c0d346ff8dca1b0c36086fe8f5b1b0c36089c313de19844f646ff938e197c4e2447f9e9a0d82221c3c306bd030e5be87ad16ce110c30387ad0d8e1b142bb857101862eb425a847f0b4216745ca84691439030e22185b10d8e1b1436186c10dfe17a42f283c30b062eb425a86430c8a122c1458071040e0b244dd84d90cf62e545ac80c3176126ee5ca8f6116b11bfe36286c10dfe160c5d686450516110c2c8820b163a1edc5ac49918bfe2eb237fc20b0b621b0c36385e30886046437f498d847e2d0237fc3c30dfd26260ea81a68dff2c741af8b590ece09cc7f44443975216343d681190111045602486c70d861b0433d81150b061bfa0b3c9910ec501264c480710b622df41a980490b1608142ef83bf09b2082c104887d02ce04643d68b67163a2ea47e881a70e661d947b4898b172a11a41b08a730885262e25a8bac931301245be83530d8e1b0c2bd85710b6604642c5858f0b1a21f41fa85e904162a345c38b67163a2ea41e58fd1034e1ccc3b28bb890fb16cc1148069040920d608f818c8faf16442c547b98096038a3cdcfef0ea918fe239846b1731182619c82d48497016c3dc4089868e0d0413f887c80932df42c186c30d8e161c2f18049170e1eb45b3808916b20f0c5d684b50bfe17e45ca8bb11752030e23483630ece1d8c3a38f6704da1b9422340498092022614581d3168101261d28b7d0b761b1c36285710ad22eb425a85ff0bf22e545d884fb16b22ea427189890112012418680c30cc23f547b08a290a7210a43eb86b081870c3436386c3137628ac31f84291446092c29c879b0fa21ac2024c6c50d820124518860b0c123dac134408996fa2eb425a8b950bfe2ec42718571074a15a427d86c70d86160c2c385e50bc61b042bd80c3106a02244de40c396fa160c36186c70b0e178c2f283a5175a12d45ca85ff1762138c4c58b590bf22ea42b8856909f60f0c36286611faa09b441887451efa1dbc06183ff0755)) (q (ReplayFast.packedGroup 6 0xa1a4f3c47306c1272e223870d0f0126ce0d181a1002a078402749b1834606744cd49a1931a0d8a4cdc23f017926461e183629317262c552806115c926367ba84469317262c11f8b2a9317068c0ce80bc92f317942f382f70a4e1a924bbc42f04b617d24b8c5eb12b717944acc4350be9254e21c85f0929f152c0c548a3898a22062a3834c8fe3122c098828b02551ee627c83be8f1f0c542a2818c8e6b0be47e340df81ca037c12c89dc8e030aec32d46ff899219622aec5570ab6157433083071f051b1e07384a30c021172362c2c50cb51b0e3c782168d83152c092831b031901fe1f18fbe80030004015807e8cef0bec2f086a689af135c16381408c7f129c3bf45c189ae196a2bfc857129e03b4451457b80d2081418982068aef146c290845e8ae3025c048825f01c515a601286f70e1e02c44408112808f011c5d144f5808e1fc225dc04709e912d602384ba84a3011c1284411808e10421a7c0471f890d36023857e850f011c1a74285850e0cec14242158bea17c412d821d040901260238205039e074c10e82b7069d011e10a804700920d544ad434b92f60d821a3c6d7034d0d063188942842b2eb436382150bf20d045d8868917510d061a082150bf22ea21a0c2150bf227bc1a3834105062d6413a85770ae210fc24186c312ed0ce60a388dc842b01241aa80471f1d04863a3826a818725641b0408983c20742024c21516fa0d4c090804913660222024c0490af615c41fc801b07e502260908b87008e1b1436185770ae215a419c801b0032120427e808901862d4c2bb8571090218fc5cc8b0109ca27e2061c5770ae2120436286c3068e0d043038953051227fc4b889fc81131b0c36085710ad213f433f81210672006400d86c7170e011c1e480c30e022cc458984e50b8212d40f781d301122d3414587b716d50ce636186c10ae215a419c898b0aee04840248341069608cc00a8f810af606bc1d18b7d03de073c4bc433982421b1c0028b7d06a6011c7c885b7040e19dc2e0804716fa0d4c7c885ff170e0ce42728b0486732df41a980471f2217fc5ce41218d8e0ce40908b7d06a61b0c36085710ad226cc00884fd0cfe07d439a433982422df41a980490af615c47d683f882430ce409080490af615c41fc8b7d06a62e1c02386c30d8215dc2b483470682039c27e8f910cfe17ec164848305060de41a687b913360e0437f899116591bfe005857b0ad21bfc4c681cf082a047c7ec80bc93231b145a2899104ea26824cdcb7d01ce048c1bd898d12f11ee65be86c30d8215c42b480e709fa19fc3bf848b02461ee40f781d316761f1c59847b98ae215a427e86c70e6b3d042e0412180162df41a98b87008e1b0c360857b0ae215a41a583410e6a0ce407384fd1f8e3e442db867f0bfe17ec164899b06fe1dfc091812116b6264415681d303a207bc3dc808e93372d642b880e70ad213f40058b8713221bfc4c682050516082c110899a932315dc2b884830d862cec5a28ae309ca11b47b78a1a8e6b011c5be83531f2217ec2ff89b30aee15c42b48347068213f47e38483050626445ce834706820a0c5c386c509ca1cd4580846d04ea26b24c8c6c5143223cc07889b0842b08545d8433996fa0d4c02385770ad20d1c19c89909367011c4d7c6031f21267e2ff8f9093372d6c5d987b7164926467c886030bfe12b4151877f168e263637f81d291cf239c49b81451391242e4cd89ca920f2214485814d120d262e27e867e92ef11b44d7497581b201424b8c60b133925be4ce85bd13551b1e0248ba08b831b1c36184b512de25dc2de8974896b082c36386c31e7a12d227dc01d038908565be898b00922e842b8865d0ad213ec4b88b95175a17043448ba9042a2d622e0c6c70d8a1b0c2e04215808e1b14361821492e32e1c2718b949297008c7f0470180922e441e48b608dcb1d941b046b7894e0a82318c9d9028a23d2309c4a108c11706517859b145512d636386c30c250d361a5834706820ce42e083cd14fa0f242e040478af615dc02384b5069a165c1d181e1168117060248b6307962a221a6cb7d0dca15ec1a68569096a011c1a5834703d207b402285c10d6e01b420a877f131a012c7f585830b02012436186c10e02074c0fd867d0c611ade35b8b7c8dcb12d41a38047069607b45be85c1009a07a41a685830b021b1436186c10af615dc2b8856906820ce4372800b00da105427e818f0efe19ec16a82030396191409384ac8dcb12d41a38047069607b45be85c1008a07a435bc34d0b0a160c2c086c30d820d0419c8205040e004437f877f129619ec16a45c1808e12d40248347069607b40258045131a15c41a08fc7140112d61a684b5170d019e0098066896b0d3402380490af615c41a58347096a164c2ca83f303d2279c023834d0af615a42e086e516f917060248341069608cc8028fc0896b011c25a81b50af60d342b88f9d0362165c0248ba917422d9c1e486b712e2169c2e049718d8a1b0c50785bf12e11ade36386c50d86282c504860b133d12d61a3834d00921b0c2b8856906822eb41408b1d17422ea435b8b5916fa2ec413984b513221a2427184fb1365279e1a685810af615a45be837f082a1bfc4eec06d040926ee2728446931b0d34024857b0ae20d9c1f9497d8ed625b603283b092970d342b8856908a613f23d6c9eb06c1) (ReplayFast.packedGroup 6 0x6847fc888f114e079c43781cb024e233407f827f033e23041388aca90df067c0ce888f0ebe0d140d1833f017a22ec0508aa510c309fc13888c08ebf0d140d1819d033e0d240d08a4f026600cc56281270ebe223c45381e7039602f443088ba8ebf06840ce8a4f02662b140938033068a068c1a480eb0ebe253448a81e7039602f44c0886181422a7a3afc345067e09fa0d9c81b068a068c0ce819f067e0d2419b8a7b10c21d7c409888f10de240c0758ff9122a06cc538475f800e21843af80fd14d2067c0d18961100629dc0d0819d024e0a2c4ab826d0e8a1d9440d8a7b01da0d824b0c00703420674430875f01fa29a409380050346027c0158a65148602f47f1805692af001c0d0819d10c21d7c07e8a69024e068c0cf896110063f644378fe3114d1d7e430881b14f60d140d1819f067e0d2419b875f12c2200c7f38a6d10de290c0a780151526000a3afc861103629ec0d1819f1fc2200c3af80ed14ee255c7f6c6e50e893f867f08a7495272a4c5384fe190c221bc40d8a7b068a068c19f8349066e06847f68a431366015c5388ff91fb2072c7f04fed90c23f9c3af8fed20061d127f6c95714ed2a4e7a6872b06c203bc0d4495781d6099a437c1a3034207540198057148521860d1819d033e06843fd884510a229d43af8fed10de21840e5805710b2290c0168a93053a29a44ab848b070229fa4abcff712ad25860a28a6c8ebf29d4003819d03420a2c0938a691fe225843af4ff1833a0684083810310a11d7e00381a1033a0a2c0938a691fea29d440d8a7b1fe207840d98a43026600f443186e901e21d7a7f8c00703420674145812714d229d440d8a7b068a068c19f8349066e29c47fc87fb10a23fc40858877019621d407881a90e66400e3688ff7813a3fdc5324ff981da03ac0614ff7800a26c27fac19d0342240c07f88589fdb00140d1819d1fd9032e2bc857301953fc60d0819d10a221e40a38a6c8543128c15046758cea1aca7f6c235014202f45324fe78346067c0d08803108a00cc4538fd91fc23f8e0e58a749fc306840cf8845033a223c0038127119a03fc5344fd9833e067444781a3100600147ec481b800e00141a281a3033a067c1a481a1003a005c00d8a431036200c4478845026600cc53488a7024e079c0e58fd9817a3f8c45d481b802e006c521881b03aa3f6240dc0170036290c00e8007000a0d140d1819d067e0d240d08fe1026603ac534812704fe206c48a894d03ce072c05e89811fc702845324fe1803600747f04fd980360cdc1a48345067e007453881db1fb13f8619b8349068a0cfc53881a104fe29dc13888629fb30d1419f81a110b203ac13f894c9fab2cbc00d8a749fa30e2c52b4fc587d601ac2f48671077d3f060f28b9f00ad2d6e2188b5a9f7f0af415a81d09f771c2c3b286d101ee00c601883609f53139c2244f9d809e015421d853a9f030acc2618137204203527bec2b704ae072c0f54f798566193a7bac4e7088d3dbe26684c5070108c628185010a8212643bf422f8ac615bc20a422d846208b4143422b845608bc1434f6b888a3d067ba83609e7b01bc20483bc9e770d4c1bd82511f6a14841544aeb88722bac2fa4bb99f522bac2fb4bb786fe1dfc26383a284b7096c4bb843906fd2ece14c81d297631c343b34bad8876038a5d4c52b1f8d10be21785f09747165c0e34ba1802a2e645cfc2b903a12e7611082069733013c22786e0972b0e8c1c04b91864615440c74b8f8a3a1a9a5c3c1b3039d2df64ae82b501112dce1038209043e086c5b5c23d050d2d761108b5c96cf10bc4bb82050436088c2fb4b63844616442f34b618b2a05ba5aec205040e15ec57e4b5b84b202dc0704b598442088c1fe4b5389a6133c1544b4d8b720c6418889c4968f0c845314b458cfe1a142fd86a8960b00742cb80710b722b9c0e481c5040e0bac5824b4185e2081a59dc0710b721e5e3cb83fa966f14fc1a684c7098a0aa2128c2510a8e0aa4262834c8f2f00742cb8797077e3ed426685410a3210b41a64b318b720fec3d58b2d86fe1dfc25ac53f09692ca621b80e4964b088c2c885ea8a97152c7d84afd803208844b18add15fa0722590c4e313bd2c763cd868e962708d41024b01840e08140e281c915ce0bac5804afd85d62bf2582c5b9138e0814580c31315fb095c143475f8ebe0d82578c70d01f12b9e0e482bd03892b8e1c5835e95bb088400c8963057a072256ac7230ee12b46064803a887310e42fa4acd802a07845594abb8a420d32559c1c505e6071a553c4a7025525c62c885b3043e0cf4103800503920bdc4b843fb80e20ef21fbc3fb0ade0fda54bc21f0f62006417a81c892bb00544ae4a8d8f62006404b81c1086e07840714a898c8a192c264865a94fb153435946eb8dd61d9a531c54d0d6928e61618126946b07940e64a31826600f250dc4e3143527d64fa8246945f13e44fb4a2b84120bb41024a29846e288e13281ce943b13b41a644b5898e12d250dc3b114333e4c2244a0f8b66162a31ac2bb1f76196c31a84be9417089c504c2d1040d28063b0876b1fcd27ae0e789eb0411025611487491f9202524ffc3e1071e0d324fcc0710b7227144fac1cf13d7081418882b713d5064610489eb0409049618d81250a9606424f7c31b0a9e104c20a8191085a04941c049c78b72271a4f5c25d05da)))) (q (q (q (ReplayFast.packedGroup 6 0x15f41a487af04a61f523d7c6ad028a407c0ce82db096215e40c987510f9e408c48c87af12821b14303861b0d621a3c4a147af8d5a05140ce9023123219e40c9901f05b6405449f87510f9e0cfc2b987af0d5218940768938a0471ab407586788f5f1ab416d8145096206740cf86b11286108c347860b0b7e181c48c87af120d40860af80d6a03f067435f901da02a24fa3eac5f7127d1ab633c819f067e15cc35688f50d521f5480dc61b0c32231c07788ec8fab067c3ea50198eb607a2479c5b70d091ab60cf86ad0fab23cc0cf83490afa17dc2cd88f08d5b0b7435d819d033e226418281a3101219e42588579068a064c2be834920320b9c2fb865b11e2181c12986ad0faa1f6c7f787510d1e0aac28788c70c3e23b280cc56b066e1ad4343819d033e226433c84b1034218cc31c8637119e04b407f8adb15f316dc34144b18ad60cdc32e86b30961274e0d1819d1022094c49548db833a067c496814711b50ce60ce819f0671210e0ce819f0342210c0a3884e81a7057c069485591e605144a046b1828a145c4a14679833a067c0d08855028a212a258c573067e197435381a3033a067c2be82e72026404441184b1049a094c33c8af913a912c60cf88d70ae60cfc32e86a713b2145c174819d125214f418786b9032612c43a887db0d611e662fb89d489630674494853d061e068443981a310461ae42bc834503260a9c15982ab1372275c4cb901513aa10a432c8fe70c76274435889d309621e6280ac57d069217da4c7c0ff054e263c0c25013833a067c3328661068140460ce819f0cbe0ce619c892ea01f15ac2be806d00e21052806c1a3033e0cfc1a4823300d2006c048500995de29b41e68af6a00b0f9400d89c3077e3cf42088374a00716dc30184f90f56298c3424ff9801616d427c87b908b214847fbcf6f06993fd607883629fe309541194f6b86fe1dfc1c2848b1ed51cd628f873492fb25f43bd4b9589a22e521fdc5b907f53f9e160861f0cb5097e12f80e49fc7018436a4fe187c60efa268c381085a1dfa265c13b0996134422c4fd985e609fa25fc5f9097d3f562ff85af0d093e261df842b07813dfe2d785fb0d2a1a0a567c01706e52aae28d83f895271b3c384874301f203d60a6826a8003000407a4a7b9ece240a120c01506ed08e61208239050d0fc600d83f094d3161c2c08627058218ba4c5c3e50775260648183a906c52586138895783562536135820b122b0b2410348a38b6a28da2bbc42b0c0615dc30189f71146117a481c46b088d233624f877e85530d4415448c18e121cc245dc0131e85229e271888f888e3e24333469b85f6148c293869b06f21e4c7bf487980fe15041df48778bf616347c84875800e0242438c2c91ed921be10981a690c70d1419f8349066e29c402d8a9e90c301644c546b7868a067419b81a1024e1adc094480390c2016c401486194ca017454d4859870a0dfc53f485180a200540f4482b859209aa414c5730afa15ac2bc8aab00e6004c1d18a47104f0e2c013481b8d121b4a401c06114d902fe0d1819d017d1fee2bc81a30afa06840278057002e0e623afc1a3033a11fe20480be86970754027421984322bec0308ab68433086402c81a30b7206741a58f3d16f50d2e1d980be843308641a58aaf00c22bba1a5c21900ca018c54d421980b226c459a806515c1079e138826a836706740d080e70431032e2bc856b0afa15cc555846b1561009e0d1819d033e0684003881b03660064009802710061fec40980ed104e0d2c065882b028e2ba452581e715bd0d2e0d1819d102606843fd819f100604a44148101158a292456781e783b63fe2016c2e90d1d009e0d9881b033a067c0d08027108a2144016814315d206840ce802710a2067c422881b036600b40a1801915be06840ce802710a2067c422881b036600b40a181a1033e21140d98019068a0cfc43183610ece1c3407b827115c900b600380190026079c0d0819d10a2067c422802d10f2051c56f834b000a068c0ce809f15c2266c54d434b8ebe000c078847e805b079c0d0819d10a2067c422886f10c203c443a80cb10ee21c442c834b021200b45244871868a0d240f64861868a0cfc0d088608ebf000c39581a3033e27940d583c3041602620f3ca551622079c3af82c910de2b3c41b80230e8a000c373803d03aa2cbc0e8828b169609c4133486f8342067c4228345033a0cfc09480cb10ea218e078886184fe218a3afc1a1033a21440cf884510e2051457441e783420674428819f108a21e40a38ae8804f06cc00980191036001c002875f004e29540158133159e079c4308271169521860d0819d024e0a2c4a48b4a83cf001c0d0819d004e206c0d9801314aa04cc56781270066001400c875f0af215ac1a281a3067e15f42b98fd5169609fc1388915129a02740e580bd1555009e002800703660064009875f03ce00cc43080eb1176009c437888f14a1009e0ce81b300320d1419f8027013e229a013c033049e034401386fa917706cc00280070032004c3af886101d6079c0198345033a0cfc528888f10de03f4453c27f1229223e0d1819d111e01845254861800a001c0d980190026079c019875f068a067c19f886114a5223e4cd8a4690df068c0cf86d5000627943b3872b07860d8404c80ef041606aa0f3c75f068a06740cf833f0692) (ReplayFast.packedGroup 6 0x34c0a2881505b600b42dd819f084a10a447389390bb2241c03b86c281a7068443982e910aa130c35e86ad0d1a068c411819d12522bec0c9893113aa094c21480d302f605dc18583091f0226140bf882085d315e41a2865b15f60ba4356879b0d1a068c41181a110e60674494802d0b76064c0cf8f7f0c460b9c35c893113aa094c06987510aae12f43e789d10d2618644ec46ad834221cc15982ab10aa265c4c1861f0d59260e0d088730566215415388210af21c024a8c6030b1525162bc83450cb51e6e30381a110e61e6c07589968f370d1419f82828d1b058457d468b8d2610943cd45558baa4042157cafb055e210c0168f7f0c0e16ec0ce819f0c460b9c2aa819d033e223418785350672404428589450d150abe0168f7f0c0e2bec2dd819d033e05340a9862305ce19942998307055e227c16e868d128b1f0c4a0c7d10d5d0abe0ce81a1033e20f430c861b055d24fe0ce819f15f600b47bf862305ce19e480d9012927306740cf88f1028a24fa498c57d069217d242acafb10aa275a1a0cafb033a067c1a0492f8af20d1419f857301da03ac14184831329246e1a48337040e080c036824491bb088c10148cb9eba1c1c0014897828a231a42ac19d033e2152410cafb033a067c4dc891b028e232a3efc19d0342001c09447db80d60efa2edc5af0bb623e23ecc6830cfe17fc53147d59232208405089828f33180424f84608d1f29b40648a4a8cdb16c403583eb077d197e0938ac28c6f032454d439b8736009a2f6c5ed140a199450945ed8bda197c33089c88c4715ac19b86b28c43013c525455d94320eba25bc20b040d12c65778af70346067c1e19009079202643d8900d15d10b8617086630cc22512170c931125100b60168afa849f3fbc348402d89620cfc2b9802d0d520b842b9833f0d52408a016c621033e093c0168153034606740a687fd202a226c21482530d7e068441e84b10326181c311889f0a160b7434787cd0dbe12f425b84c3112a225c44e861f0c6e222417382ab0ab9188e0cf824f005a054c0ce814d0fba0cfc2b986a70bf619b43118f908cdb15cc19f86a7049e00b40a9814d0cda16dc5a2466d833e06744448573067e1a9c3ee81a1107a19b42e180ef11291886127802d02a6067c0ce814d0fba068441e856b067e15cc19b852f0a66138426f8531112e0b9c44986b50d6618f42ad85b50b161a0c35486210c460abe44a80ef111100b6127802d11b60674157857d069217dc2cd892a8c6320bc810455b8ad615f4207849f170500b62ad819d055e093c0cf86310f3200b42978533124e18dc173455b833a0abc2be83490d7e156a3ccc19d055e067c446824f108615e425e89251fce193e07589128c6306740d188110afa0d24214855a805b093c0ce819f055e223428681930dbe1f34016455b8bee24aa016c24f033a067c157888d0a1a210c2588579068a00b4303865a805b06740cf888d067e15cc016892f0d521864288c0ed12490abe1278843033e0cfc2b98147055e1aa428888db0aab186430d88d501de22fa288c19f049e051c80a859b11b10abe15784b105c319fc5d742af833e093c0a3857d06920abc2fb88d8855f093c0a3856b033e0cdc35a86b30bfe0b8446d85110a16237433682ae8a23093c42184c30566068c0cf8147100210a435f853503260cfc2b986df0f66193c30386a915f10b860cf8147108606740d086390c6e232c09680ff15a50abe0cf87df067e15cc285850711ba23542e186a8849f093c2be83490f3206841278873055e275c26182b30ab6067c46b81a310460674494819304a610a4170816101a50b860d088730346208c0ce892902f605dc18583091f0226144dc817f805200cc7be895081a7034c214825302c61d62069c25302fe05f419782b101a50abe2ad824f034221cc0cf81a31046067449484b10af20b842aa82af054e0aac4a889b9132e405431c89d505ce10a429e86c5034221cc0cf88d7033a24a40c986070c3e186c4e886310a2212f458e455b849e15f41a486bf0f31155612782e905c215540d08873033e235c0ce8929096215e41a28193130e3fbc07689d10ab6196a174c19d1252067c187830905ce18e44dc42e1833e093c46b819d12520cfc2b982e105d2265c81386308d5b03b44e8455b8c0e186431885170d1d15560d1882304a640544ea424f8962068c0ce8193033e19e4356814505b6205412785550ab612f425b84c3127224f44a087af0c6e0b9c3ea87d90ea2094c80e47d98af2067415782ab120a246430f86c48fab1f6c35746378ad60cdc31b86b48f5f06740cf8301060e247431c82e6849f067435681450346205416d86790326067c3d789050faa0b9c80a893f0d7e10a41278301123a18e42d48940849f0abc1278033065e0ac481047d58cf20abc0d1819d028a2054127803305b6064c2be83490d720c1c197815f0562035c21487d48f5f067435681450346205433c84b10326067c19f8573203e1ebc19382a705660aac48e89411232405449f84290c720b9c80c863b127a14e435787d90dbe1ac4813c61b0d5140662bc83450cb118e62b583370c721ad23d7c6ad028a06743f3819f0f5e0c0c1808307122224741739019204715ac19b9022a033072c1a2833f0ae60d2435386a90cda4062811c6b50d6617fc57c47af8d5a05140d1819d102a)) (q (ReplayFast.packedGroup 6 0x5fe0ce817f1202034c0ce85a9126224aa0bfc57d069205fc068819d033e223428681a31022034c57d884305661af401685bb0326061417382af05621094214841f124224ac49185d90baa25dc4838339121a0b94348830d1ef50ac657d80d1033a067c17382af0a66223428680d31086130c35e802d0b76064c19f85730dbe1f3421183390d4a16bc3428603125d0abe19f85730cba1a9480842ab806a109c153c6310ac10616068819d033e223428680d315f6210c26186bd005a06140ce87e5033e22340d188110afa0d2415385f512550a9e2b5834503260d2419b84290ac218c435a86b3005216bc2ff82aa830b06743f28afb01a200b42b5833709c2137c298852f1246249c35a86b30ab618f42d782b10d0505fe2fa89d281a7034457d80d3028e06740a6892d0342213c0bf80ed124a187c327417f95f60344069814d033a051c4a2892c81a7034457d8579068a034c157865a82f7129c1c040d3833a067c46d81531139034606880d315f6067c46b81a31012094c498893881af05d40be878d026d034e0ce819f01a222640d0884b0346202446b87e315f600b41a2834901a6035c04d8175014623ac165817b06560b6416b88b3118e05fc42a84c3030a04dc01480331f4622a20c2c02d033e03443f180d301ae026c0ce88990346202405188eb0596235c57d82e7030a05f418289410e2505ee0ce819f15f600b406887e301a6035c04d88990346202405188eb05960b9c35c818502fa05d446b83050342212c0c982a7059a21540bd8ad8859b130c1598752859715ac2be83370d661054158c5db0b5e403c1df42a7830a067c068819d1132068c40480d715f605f406988d7060a068442587e3005a0d140c98349005200cc45482a710aa1af4159874f0e961f4436d82b10b5e1abc16682e6830b067c068819d11322bec06988d7060a06844258193067e15cc0c240d781a6067c06888d715f6067444c83050342212c0c9833f0ae6035c0c2c65d05961a94303862305ce1ae449f885509860acc3a586db1ef1035e069819f01a2235c57d819d1132053c0d0884b0346202401680d7005200cc01588a90da21ccc0c282d905ae22cc0d388c70ba21ef40d68247153d06160d0819f01a2212c06981a31012035c01988a9054e215415986bd11ae067444c8029060a1f8c016834503260d24197874b0e521b6c15885af030a0b3633582ab8fae07b20c2c02d033e034446b819d11320c140d0884b15f60d140c9833705ce3f5429e8185131e03ec15542b18342067c068884b11520a9c42a84c3067e15cc35286071ef10a9e0d0819f01a2212c2bc901b0d89035e06980d7033e034446b819d11320c140d18809005a15e41a2819301aa0ac415382cd10aa195c0bd844b1efe231c52082d7065d0b360cf81a301a2202406b819d113206844258345066e3e0407d80ff05570a8c46742a7833e068c068880901ae035437d87d10562235c0ce8899060a06844258afb054e21547c080ff020205e446788ef0d5e190417342a781a6067c06888d7033a226418287e3005a064c0bd82a7065e0b6416b88b3118e17442ee817f0c66162a153c19f01a2235c3f18afb005a067435f86b9148224e417385af0cd6174c2c5417b8342067c068884b054e0aac46788c70c7205fa069c0d7033e034446b8afb033a22640a78305034620241a0817b0aa6144c28788e711da034c81182e70cfe0b3417080d512821bea170c1a1033e212c0d18809006a00ac47089e505b70d945b842cda04619fc0ce819f15f605ec06980d10682143c476851311ce22640d18809005a15e42b5857d0ae6026c0ba80a315b623ac20b841503660f8c240417b868205ec069c65d0ad60cdc0ce819f15f60d0406880d311ad05ee0cf80d111ae0b7435d819d11320c140d0884b15f600b42dd81930d221f0c3e787d10ea20a9c15988cf10aa18e4173853d0d5d035e0cf80d111ae067444c83050342212c0d188090fc62bec01685bb0af2064c2af8559084a10a447389390bb2172c2ea8341116a035c34887cf0ea20a9c15988cf0c6a215206bcafb0ad606740cf83370cba034e33086b305cd034657d802d0b76068c0ce80d30cf2051440a82e1061205ec19382cd06061ebc42a84c301ae0d0435884230f921f2c3e787170dba0b6c318813702be107c30680d085b72bec0698145033a068c40a867905c20c240bd830312220c0429c891c81af2bec0698679028a0b84184817b033a067c18382e706062444180891d0346205416d802d0b7612f449c80d7120e17740ce87e70ad60cdc18540d7885201dc10b87390562035c29cc02900663df448244bd833a1f9c2b583370ba60c2e359899f0d690c260d1819d15f6034c0a28815005a067c35f86bb1272250c2ea85d7126e026403c8a3c85c3068c0ce8afb01a6051440a802d0ad6067c19b824d04a6241c49c85cd0bae0b8435986b505d317fc34142e18346067457d80d3028a20541298939005a067c12689070bb224dc03c85d7068219fc1708749152905ee0ce8afb01a6051433c802d0b76067c0bd82a705660aac48e8855123218e4173817f06821ac480984230f861f443578539127a18ec80c417f805a15e419f85730896186c7ea86a482f7034c16d81930d92261c3ce817b15f6034c01685bb0afa0d242f785f5127105ee0d1819d15f6) (ReplayFast.packedGroup 6 0x13e417285770781170628c834c8b531d9c2ad45a38b46183a2b0c72b0e7a3d622afc4e500ca3d5a2adcf8706c11566105891504cd121e3be8f74890b121c2b684848aaf0a2c13345558592154e11a82088a7b20ac1034539891614d6145864d0c8d14ce136866905161aac3254531844a035a28bc3e90699144e27f802c8a230b3c2738f6c8a1f11cc6a2450789b2141a286c3bd0a172cb41e0450787860efa282c0f91fba057410580968a070f0c1c289e489bf1df422340498b66012226ec1e1173112f61108a8c842f148410b447f859217b2225c06b200910a60f08ba0884b006c41444238b5e3f1220fc5971e750d961a88b36812b01a404a434186262bf2128c35104a10ce61c689fe865b27ac0e9432b8b723eda069c42b01a50ca61f18878864f164c34d4325847a073a06fc25f01bd0c3e4fc81d2861b08dc47b430b802625d2184c59314190c1e2d988dc860b16c47f0430380de11fa180c0e70c250ba6035898a85cf16dc50542e58b6a1ee2171c06d13610b86036899a85bb145c21142db8b7227a216cc06f0ebd0b5e26986c4858f0b1c2e042cd86a22d4a165c5270ced0ac62dc89c4855f13547d242a78b2e3ed2148c3551f1d094e1c58360849b07440e981df03ba2daa124c2c30279038621880e0842f12042ba83fc830b0bec0bfc5230d4d035e2db8a0881ab09c40d440d38ade15d4216837506e6164c24140d18a0a158c28140cf853a074a01ac4cf0cb500b62b5819d033e0cdc0168afb01aa0b9c01a86b30d6a16bc1744035833a067c57d80d505ce034401a8153029a00b406980cf09c2068c3fe87dd0c4616bc33585db0b1622442ee8907013201ec4e38a8081a7197431140cf833a067c57d80d505ce034c0688035029a06840a9883d0986068c3fe86bd005a16ec2b58193066e035c1928249019e227c34887cd0dbe1094214841f1122226c44985cb0fb21aca067c02d01a61af457d80d1006a05340a9819d0342067c41e84c301ae0c9406a82e70602222c18188870492033c39d832903461ff43ee85bb0ad60cdc0bf8891042e0614483421780f6085a0bfc19d033e17542e785e102fe226a124c19d033e1f7419f85730a161424283889f112222542e785db0b861a920bfc19f033a16a444181cb1235035e0ce819f15f6035417380d301a200d40a681a102a620f426187dd0d7a00b42b5833701ae05fc48382d9019e142c284889f1122176c35940cf8f9e16ec0ce8193033e158434880cf113d05fe0cf81a3033a1ff40c9817f0ac2109421488910bb2226a0bfc19d033e092206bc0d315f6034401a814d033a06840cf8153107a0acc0d187fd0d7a00b40c9817f120e035c124c50b0a12227c2f0889081af2bec0cf819d01a200d40a9819301a61af40a681a30ffa068441e82b302fe241c06a82e70fba00b42b5833701ae227c0c2c5d10bba23e4359417f85b209343a840d781a62bec0688035029a06740d0819f02a620f415984c303461ff435e802d0b76064c16e86910ea21f34129824d0dbe226c48384250bb2224206ac0d315f6034401a814d033a06840cf8153107a0acc26181a30ffa1af401685bb03261994299830701aa227c28582dd0d221f343e786df0ea21094214824d1122226c2ec890681ab00d418380d10a6619940698afb029a06740d0819f02a620f415981a30ffa1af4016819301aa142444885d50bc2226c483825305b22b6206ac02d15f6034401a814d02a6033c18385330cca034c0ce81a1033e20f426186bd0326250437140cf833e068c0ce87fd084a10a444885d5113500d606986bd01a22bec01685bb034606740c9819f1086130c0bf86071efe033c0a3850d1022188c173853301aa00d421382ab01ae1b7c196824d0f9a1a4c48385d706710356068819d033e2bec016817f1efe033c0a3862305ce14cc0d188110a1a181c069884309861af40c980d5084a1b7c3d98f7881ab034457d80cf028e06740cf802d02fe16347bf87e50c460b9c299850d01a6210c26186bd1242035406b85cb01d6244c076858b0c2e249206bc19d034620440c9892b13a610a415340d5833a248448f85790afa00a41d183650a21033e016817f1efe2bec0688843034606740cf8801111a054406a80350056234406785090a0e137446989e505b62352067c0d115f606740cf888d03462004421802d02fe3dfc31182e7061e14d430380d30566130c35e8193019e035c3d987b50dbe1d44212842911a623642ec85d51169035e2618f78819f067c0d1880115f6034442180d5006622940ce888d005a05fc7bf862305ce0c3c29a80d309861af42dd819304a6093412480cf11b222bc45c86e30dbe175c81287cd06720b8c06b40d5833a067c57d802d02fe3dfc31182e701a2223429a81a31002181c06988430566130c35e85bb03260a4415788d901aa0cb412688af0bb2175c469868b067103560cf81931086068c400819d111a14d415788d9061e035421281850aaa234a157c25308520352148c19f15f600b40bf8f7f01a2142c28484db09ba0ce44698b8d0bc2271a0bfc19f01a22bec0bf8147126223642cd80d281af067c0688afb028e068c400815101a6210c159802900563df436888210e8a03fc135829081ab035c2b0882f01a906160d1819f100216ec0c98559084a234c2ec85d5116a0ce43a887cf0d21))) (q (q (ReplayFast.packedGroup 6 0x5c438f82c902ae082426c8896921b01846384905920a390c2c88f24920b16542c68e3e920311cc31848fb9382020a47cc2710fa123de1098fe891df153c0c648eb9002314a473cced1002371a03ac27908e603e403a836291c7181c1ac81a50b3123864008dca91bb09e476048db9a3e200472d48cb80ba09e446548d99b7e200467248d787a6017451048d580ba1b52469cc7f1002311a468c2131fb9233e13a82f982be23120b4c16905de0be410348c1861a078426e811703a122fe6d8880119c122e6621880118ed22d607d80e8915308140d881ce914b3d6c135489f84e6186a44ec46d1eb91b963728854904311ac2c088210bda226e3b385079206141c1b1489980b62792349c4730d25225e1e08893846a0ffc306488f840a22362bd888387d23f24441488b8b02002c427806102ea0ffc3668f4907821c7410584d9040e0b240ad40b78b02002c110820507d22e747e487b104b215ec003880101b202dc1e084f905aa0cec2f781eb0381221e13881ab1eb6099a211c5811f8619b4114874910fa15044bb83e9084613fa441c7b104b20884003800b048a1ca425e8b7d110317bc141487f8786297a349c2750d2521e6003800b07d63f0c439c2290e9221f44bb86ae90ab09cc3e8484f80c2160400585ca905f160c32886428b973d242e5860c905309c47a447d18e661d143e847db84e21f921f4c00700160fa43ed851f012d1dde26c87770c2120862c085e18dae1782400c00b1001206e13a8f6c902b09c430d48118e8a1ccc2c089609013074c15b81ce81630ffc05846f7852e074a058c6f70e1e02c4455811290030b8c3fec5810fcf08fc4fa87368fcb1b5c3a387d08fc708fc06747dd839e074c15b81ec8dd73d7c75b45db86b216ec2cc45c780a2013c1c281d5201516ae2e385ab034d167e2ed900b06be167c37547cf820e3d822edc5a50b3a069c2ed85c6810f001c00583bd0f9e10c40718571067a021a3ecc29d03a11f46005858112ad1f3e003800b011b024c04882f901191f3646080f68f9714d469347c38daa1ef65498781088d1ee6099827908da076c07b88c102c9092606c800704910c2e272806509bd092618580538492014a207c5630ade103a3dac27908e603dc3d9cbb106c51ebe09c804e8dd727b43b0403d83b6008c099838b04a61bac01e4505800e002c13c85048f3b094c011897a8f370f041de84d9078626823c6cac90ec102367e3808d0f19021e7e380870f1b147c3ed4139827204f426a80528957158c2b684aa8ebf023c04985291f8d1d4e3b2876f143d1d463b28f690e9f29e41b0474b89420e021efc06b07be0d3420083bc8e770f243e94739880e0f7a394c08f11f6025a389c24504111b6e160865a812b0fac04a8fc281870e2c0ed80c2886f067c0d1808e85eb0bd41798437067a0bd417980e3011d1b1626284888d870ef42a084fe8d5b138c40d40958a82025433cc56f082d17be17982eb138d17a634486668b9306ac2e485db8f121cba29acd0d0a6a173c2ed8d330d861b6c28784630b0617a433c845c8bd3143c2f484630b061b142f7876f08e634fc35684d908a61b7643f896c8d5b116433cc49f0db917be34587330e8a17bc33c45e980d60fac7e1866d09da100420386ad069a001c2298381072a15c47e382fd05f20cf457585e88df728ec135443d882610f237ccd3508d234ba36ec4731aa51b6e2398cf08d93081c3648fc907e6025a364c2071f9210de04b8437011d145e188828687bf0f7c28b46c588e6347a361c4731a01143e235850e8d1b0c4434646bf86620cf419d82a320011aae2c186aa8d7b1af435f8889029a246235fc153112d1af645f8997028e244a35cc39507011ac62b7822f176d1a8633886a08d5f17a404b82f117511ab62c28583002210941a686ab891e3dbc22e46a185e21a9234dc3c11f122202349cfed04d51a4614a8a3903a11a3618981d28c27184c14346398ac615942444613852e168e0f281d08a8b15140c5455b857204f229acd0d0c2618e429a8d030ab63484346855b04d20a2c0e881d50352030c398878b0b451a363a2873d0eca1d5c1b085a38b42183c6a9455b84f2354a29ac49f07020e1429a868b06c2030c3b3876303aa1d1c3c581d1051609a42d18d1e8a6b160c6808cf70ab609d43b387630e8e1e2c13485350c1d1a2e13c82711a3d19e60d480d504f2347a309cd3519f2176c68b82790c2609ac16487488c27184c39e453180d214c233bc1a90df21cc2335c3210d6519a628e86a08ccb057404b4661926604f204ac541012a10c420b46399a1a34cc31c8d428caf082c16489c68c9f1b5c3a386168c830fac12d85e88c7b139441d8447070a3d0231cc6391a9918ce52283c90ece18cc4b9463986b2166467f82790c721d9c3b186d70f16168c0d4463984f20d8c1b083c3070a0e041bf848b0c721de422246398e561d5c0d481ab0c2207541058687039e25dc2f4463584e6185a319c7470bdd18c63958f4d0eae06a41b085ad0c1d188e47186108c3f13941d7461b8e6618663a286178bde06a2309c72b1e9a3f6c0b245ef83aa3d8c13445ed8b021de43c0872b0bc31d1c4b045dd8d12223a2edc3590b31176628c8521077d175e34482cf0ccd17562e987810e99174e03286d48ba3139448145cf88e62af22e6c5851ff9172e1058b128aef) (ReplayFast.packedGroup 6 0x5de1078087051e009403081750da21b2c399817704222c741d3820b034e075448f8e5b0b1a395a108c177041e021c4938eb082ef05dc147420f810e3a9a0bbc061004a1604445855501e2225a043c08702ee3a0c2c68e8882f3342c2c68d0e82ef021c14788b50b5620bc4008d470b1a3532043c28f0b56021c0bb817900ca39c20ecc1db01a905e6138817883330f243a941799ce20f243a987d082ef021c14788b50b5620bc1468940829f118c5044087851e22d42d5882f147634342d5828f116a20bc2dd81a506b233dc0ec80870b3104d60ce8189047a0cb2043c5590eca0f3c237858100ba1c2c51d827101f6002c55c8ab711d61434203818b026a053c5ec80870716110a0a7c00b0b0228ec55b850d0802101c19689d7122607bc1f4834d091e1ae209ac2710332053c0a1817702f203cc07c813501fe11c444386df041e084419741d98ab21d943858a3b0b7606941ac86d10b3211bc1e781d90ab220dc3908a1c99ef17bc596cfbf04fd287651d85830b02002c5ec8ab70a1a0cb420384011372275c0ad84d91a9e282624f845893af08f455b82c9059e35442e2900283b309c40cc817702f2041c07e80f701e611c40b0814504ce221c39e820f0e5603540ec8ab90eb10f3e1c383cf06bd213e24f89b1143a1162332c3c30cc920be03080250da209c42ac888b1e92213c10583ff105e0e9e03080250d9e1c7c0ba85810016081c10282c9046a056c30683a71409247e0e881cf05162822417c77f093e39d22d5c5ab13ad1e261098f47123e06aa2d5c28f0f12019401286d10b56205441745ab851e22d43c48065004a1b3c3888fe30ece1dc40ba8583079229141d7846309b21164245810f148a0f2403280030b02002c2d5820b040e03b416481709657399c4008d308f131e244eb482f9cd616347334789804a09c43c4888b1cc91e26030872f804a1aee3688814894b019439d440d894a10343bf46639e46163479345c5846e160c30989b105a21a641a684f115f116763bf84d10b061672237c38908de0d822cfcefd0b1a3be22cec4071ff10d3e4178f0f14763502147cdc916560d3c6f6828f051a2362147c02500c6249c368881516590a3640a870b04e206643b78765079218cc1af859f08e20e142d2859d0422083c1bf80d507fe1cbc39883ab0f121d0c2e2826904d61aec331828f051a3e0a493c3c914090f7e01286d0869f37246f6834f0b7616344938b2d147633c401288150da2016c43c8c74869f37b468f80fb004a33dc02d8df5034a0d642cc80e91bfa16040058afb18e614341968407047a2bec2c0834f1c0613b427c845307bd347e6fa8a3b19dd33de36888151ba932f62c68f13084632f2417c58d1e2628ec6a243df8d6620bc1ef4ce9870a20ea626c46904e618c439e8779189a000a670c751102131c6164874918ed3136222810d04d126063b28f6913012c4e3b38b12988f1d4440a478d8f1a0d8a621c27517511b7627286dc975f139403286d50dbb1e043b8874d09161b724bec4e512fa240a5d4c0f7020609a25d0c6d513d52e662c88dfc971b08dc3094b8384e61f925b5c2791eb91a5e168869696a7392459bc58d1c952cb66eb858d1ba52cae6fe858d1c012c76759858d1d5d2c4e3d38afd86c22bde2d0860e95b338bc4108ea8959301746264a8d9a5a20047324a798426297a309c23d0c25298e0318a9c94bf017447dc3d302be23ec1b14a4187a6016c51045558b02002c012806102ea1b3c510871f07860efc1de84d907fe056c2aa860c9477160400589f494730f241ad49f382b60b245ce4795879227ca2d5cf4d06be1e5439585aa8a1716040058b2b0a16341239cc73909ee13c41ef4a299662224c1964a198a6a311a4e6c0251399284e0128a0d9a2e2004729410b82b6042c1364a0b8e3e056a504c2350ad127ce30f883b0ed20e144f94a0580c63cfa39cc3c10e720efa4ffc2c916e527e62ca8f1a93eb0b6428549ed88120b6459849eb8f021d9c3a7475188d61d424f4c0251fc5276658d850b19fd274e67f8b1b13a5275e73489d5900234ca4e9c409166126e62c0800b13710d3e2c18581000e002c1e083bf08120f0c57d8e031b92167c105821318e60cb41038739046e125432883810c8e0e5414b834f0e512746323831d863a29f24e4c49507012716109824a938310fc45a49b98bb23fda4d8c4950d71266e2c0800b0bb23dbc240450b9e7a1024285499780ca13947a8461f80ca187a4c7cd7101ce3a624c5c46d088d261e2398a20924b0f2449248d191a2247c7a349859c46039c6ad49838b06160451b49458da221524a1c96504cd25064008d3c927f28a42f9493d927a16442ca8f18927b38d42c68e38927338cc0738d5c925324a40738f0f0b1a3c4a0ccc197033203ca49bc15b09b21162482c90501ce24dc2c8858d1ac924de48280e7126216546d14933926616442c68dba926736dc2ca8dfe926338fc0738d608dcb11cc372414981f20524135492f9ed2186a496c80119fd24ae73788011a7524a66c9858d1b2d249e6f9858d1bed249603284e51f2a11a44dd492387a61ece3d98f5c9243057c461491f8de61cca2acc2710e6615644b280d4923b2004736491b90562e722acc58100161ccc3a28559035523864708cf0923333a44008dc4922316ec1ac86070b31225e0ba800b0d9e)) (q (ReplayFast.packedGroup 6 0xa3409c8473059228845ce805f18d9040e05883a500ea16542c8806701f61604003800b06b201940818f0108e609d43ce834b183a32ac1108b9d0d920b242b6856f04d60e64124874507be34c2081c0b10792019403a806702060a344c341038b2a3c1a03ac22700cf019c03a8e1f00ce01d46dc80b10422019c45a807500ca0ea4303847304ea0a141a5828f004a22e429a88011c2231c4081428f8162019445a85d315261d9c1b08385051e0e021d4c21100ce01d45a94211916a02c41e4807500ce281445f8065136e127c70b88011a05019e1d485950b223cbc1d485911bfa16042c883a9016211bc239827500ca0d2c252879d097a20046448bfd0442019c1e18210897b16446a344a5800e002c04d802502ea1b3c54987090e3e056c07b82c9026204cc1038b9d0436322426e8bc488df164475f43a981620f242ca88b5140a0ea4237806511c111be1e48595136e127c74788011aa50ea61d480b107921604005828d0272084425282c900be2e7463943a981620f2445a8a050b2a236446d84a500ca26dc24f83a910023482081c26b0e8a1d1c38586d10b5203dc22680fd0206245c3608992842311cc3e9821106c50ea61468e5c865f0e2c01189e4851b11cc52282118ece1c34197413988e609d43ae8a44816f114c1c040b1816204e42ca80b70b223a147338e6f1b8e11cc51d85551a1502de09c80b1116a084405b8e711476343205bc5951cd6341c7328e531b8611cc05b82751246320a108c1390b2a02c42c0800b004a08446e28e551ce601840ba827508e61b344918a930e3a27cc64242118b2a3a2423985551b9104e605888b500ea160c2c0800b1c1a383c6d88b0b14762cc467a83ff080e1004012855500c205d430689b90d9a1b2c44b82350e3a1c3c0768209021e0b242458936816302c414683a90b2211bc473892b0b2a16441ac80fb0b02001c0058a3b04222ad468d8d49080e100419689b9061a09d4239823d097a05a46288b5b00ba057c3ce88c517ae06d47df813909b911be23784730a0a00942c88df300c205d4365879d123e078461445058b2215546fe44bd80161412237c07508de24ca058c28d075202c425e850b10023472285c27508e6200469e8559100233bc491850a8ab3160400588a88a1720042ca8581001608f462985058442220c5ce44bd8b2a20046a640b18b2a160404d8025097a11cc520850b0a0a01840ba89e90d961d9c0584505801637446348ae50a09142e25e8473004a09d428589e91625142e2398a41013637d42ca858100162bec6398505865a08844468b9c897b0f3c237c0250b2a160403081750d96247c0da81dd0362009403086cf0e3e05d404d800b040e0814164823502b6055430684d902ba057c1ff84bd078232d21e7c5951c010ea61468075125a01d46dc80750b02002c71b8b1b14510a3600582270b2a0a346e78ea11d522d3c23987fd0aaa345a146c28d13aa0e9e0308dec851b089c2ca8f0704ea0a3401289d4865f1d1c621428d88e61b3c36a878b0ece2bf2113c0751c5902c61b0838507020dfc24580b084231604005877f06fe0ef428684c7086626cc1d1413584f211cc1a540879cfa163473c4075851a084403a8087026a019413c8473044e008c197834b87961eca197c1a5000e234c197880117ee03641a583c307923fac1148e56869711cc13c80070f6a25cc098834a865f181c50c422788e6232c2398279000e1b4436a800314421ccc3b38707078605941b080f70a0a07541c2813102660cba09ac28d044e021c30381a5050a084403a800b04f211cc1d38a3b026a232c50c43a79a3239545a887fc826b03ec2c0800b1476142c55281350a1a101c20089b9122e041c08480fd1326269c0668866865f01545df428d804a084403080030e0e1b4439986cb13d21d9c0ba822700ea021c003827908e605941b080f703aa0e140988133123e01545fb4227842201d4043828d044e0184506428d80ea284a113c47311962884368800319260f0c39987070a09084603a8dd482971b5c3a3863480eb021c03a822710aa1c2c1398607034a0844142828d0dca11cc1c280f90702052c147c453089a26a2146c8550e160f3c4a24211810e01d410882270c0e06944e08359051e270404380750422089c42a8607065e39ec0d2835910020a3469c83cb0ea50cbe51d8d4280eb089c04388550e162e0c3b3832f04e6181c0d2858100160e9c14280750dca11cc1c2836307020f0c229844d079e0efc4d489450752246203ac08710aa1c2c5c1876704e6181c0d289c106b2001c3728473070a03dc0988133079e251403a828d10022fec4ba8c86879f09cc23983ce874f2e0c3b38581000e002c012894500b6018c1d38dc515de31bc6f98473065a1d24114836304b60f0c35743a78c0e06941428b830f4e09cc471887914da319c1878b310dca11cc12d84070802183c4dc85a71355089e1978087044e084442a870b04e62cac2398f5d074e2a340328945079f2ea4318873c874f21e469988011905089e04388550e160cbc1398581000e002c5768deb0dca11cc1c2838b0c6203dc5f7873d1be204c46e1826b00aa0b240f182070412089c309432f810e181c0d285da851f0174032828d14762472146c7cb189d08460128061128905de1c58a30810f021c0bb8d1d10023962107ca3b1a39) (q (ReplayFast.packedGroup 6 0x32aa16ec0311c56389c2c68e2f04ea0d2c0b18c78856738a42c88ef8851b02dc073828d056600c400588211df50ace07380310b760d64159846b05ba1664195827512460924656432b80623c1a16ec03102c10ace0188e290b2a3bf4239827512460924654428d816e0a3403283c90566039c0188efa856711ac272878c851b00c4779420f89ca01941e4878c82c3165471640b780ce363c018c0b70062375205bc16108d60a341598031069e083c1c3809b016e02c43a8870d0dae1e9416e8ebf0b1a3b0c13c832b1fba2dbc0ea820b0d0e0e2432081ce87133b245b58c9a870f0d3c146803105ba28ec05b8d2085bb0b740b0846b0c7902ee31f82110176033a107c34f051a083c04d80b700623b12107c1610f2a00c410782dc869f00c472c40b78b06129c108829d016d0cae15981650dae02c2159c2b3065600c4237432b8062387a159c0311baa0584235828d0b7600c42c0800706b23dac15986070b320cac51d8d1d00c22e840108e59180e3f4c0f081d1022e013c1ef8b5a86571e5416ec0311d610ace0188ec30b2a387a146cfab02c300c403386ea8063002c0188ce102c106661e182da806305843a887a508d6066413a860f0c9a02c43a388fd051600c41468e030b06129c323428d9f560582127c32114f9066601883cf1b7105860188067026f35540738df8816f2e44325407587fe25f2018c19908e600c413880b70b7601d403280670dca1f9442a83850ee21d9c3d3870b1f760dfc1b186110c1e03dc07c83ff078e130c159813702c21bf412787148333066407380b70b7600c413887e50162198a0ccc0b700ea01942c68067000e002c0748dad093e1dfc4db83c3079621cc63140318b06003c2c080b70fae16ec03a8067033211cc13a80310696058c62b80e718f5058e003800b0e9208a40b14199816e16342c1800f0b021f5c72540b7851a039c0cc80b704e21f940588f22851b06640338da0833302dc03a8065033223e205bc07500ce02dc2398275069604e40188931049232e40738c5e84931604003800b04422e740b1c2c904d61d14385876501f219941b1413984ea11cc03283c9027229143c68767029a2bc205bc0b700ea01941e489b702c6039c25387951c8a1654796416380ea01941e489b700ce03a424f8dad0b2a359a081c2950b4502de72485951e5d021e239827504d61d1439e870b0eca3eec3ab8f5d01ee03e41b083630c1e058c2608421051901d6043807500621d443d280b10e8e1c3403387db049202da018c7510f4a02c43a3870d08d6019c13a8b6f0c1e040c28887c301ee03e413582b30986053416e89030f921de438b8f4d006204da124c0b10fb6160c2c0800f04921f5c59b4249947602c43ed843f01d2160400382491fc60084195859507be3a144608c36865702c43ed8b52849333f42ca8d48816f11ac49e827516de183c28880f701f209ac15984c3029a0b7448187c90ef21c5c7a68253026d021e03a8387010e09d4239860700ea160c2c0800f00160d64147832b0fae21e41428169016e266c17c8c7a816f019c07380b70492315a195c27508e6181c51d80670b02002c1ac893107be05a41958e79133632e40af88c51f7e2202195c27508e60e6405b824997623d72043c075070e28ec0338359120a069413887d1069e018436883890b320a14124800b0b0221e40b48b97010e32f4598832d0656057c5ad87ff013e22221c4c58d1e46039c6d0434f869e039c66e858d19b10e1e0338929051e24e42c88d9301ce3c3a147c27508e6019c3ed88550dca1d9c3d3870b070e0e241c583630c1e3d7407b80f90a2a0a36159813707ae1dd438c4227851e033a108c29d094e0a340bd4131859209b203ac075042211cc13a892312220e641d4830d0b0228ec303835907be266c23982751246001c65d8c530162089c010870d178e03dc09884dc87bf002c110888f17390ea61cc858104ea002c73d80b10e8e246c645439984ea11cc03385810016039c05b87670e8e23f4135828b0592081c5ce81b103a23162108c0750422019c2ca8581049203a451d800b1d123c9c6a68ba701621d1c7f18021187207840e8828b052a27fc136424981ce369a108c075049203a410880b1001620842dd858106b216644e98b1b1c263f8c196802117ea0e64726421180ea09240748a3b0b76160400583590b32350c0308211004239ec5c98c33065a3ca41ccc23d166210042038583053a129c2e286b30c950cae51d858100160674598832d080e3ec2147c29d094e05ec2038fb1051b0744157812c849301d403380e70492358c13887d10eca02dc23180e71476019c66d8ad300422cc45f38407080236a42c1884e849301d40738a3b00ce358c13887d10da2018466d40b786c60d841e18385016e0b6a03ac0670b02002c03a847304ea248c1248d9501ce3c44058874711fa09ac14582c9040e2e740d881d119090926488807593f2019c03a8f1101621f6c71b422784ea11cc2c0800b00c23f8c36886cf14421e9c3a287090786184413580f905b60ef42de82c9028a15045b3832b1275084636886d5016223e472041038ea202c43a2870d029102c623589ea80eb039c6ca4067816201d42ca859100ce040c6e78ea51d52019423983c914262882081c0750b22019c0818deb01620f2403380750b2a040c6f785810016) (ReplayFast.packedGroup 6 0x1d8c7468f671ee91c5613a8510849f39ec127897d1ce11c1e6b586e5842203a2127c0670b62093a36fc3cb18bd19364bc81c8879f37241088d548753138c1ff89de851f00c400785ff0b1616bc033824f9b42084474140bb899e120205bc7cd0351019e127843f016e02ec1d48066849f02ec72c80e9042202ec76240b781763ac403380bb016e3b12124c5490d6502ee12480bb04e2093c1478067079e145473843cf851e003c0188249135e02ec13880670e8e09ac1678e77016e3a4a147c00f006209244d780bb04e2019c32786930ece14541478f1d093e18043bf8381045e0e141188166833311ac223819906c5092605d82710c9a092433280b11cf509263268249079e02ec13880670dbe1d1c364826b0b6e0b3c74046df9e2a14563b387710a291b2600586d70e8e255a124c0bb00ce09c4005879508d602c428886d70e8e09244b043cf8c9a019c0748031001e129c1c4899f079e02ec138806708d6144473b464d81d21934357c2111e51019e6ea80bb04e2019c357824f8cca1d9c14741679ea60d82033cdd51c06003c0188167135e02ec138800b093e1804033877f0ece1b5c3a381ab04d609a410582c905160804127864a80cf02ec0d28031001e001c005849f0c021dfc1c084d10b160e141b0835f08c611cc1e183d3079211646fb8c6f15de150403385010a3e147404b862f14d23f62033c60100cd199636b87470cc9195e32b826a8d5f1abc45a81368d5f059c6ea80b10e8e1b5c05d82710ccb09ac32b81aa82cf059c75b8df502ce19944938e7b0176350c349c27111d21cdc337c1d5051619da332c13702cf00c400786651ba2059c6ed899f1bb119966e4864d988e02ea318c4090efd044e030802502ea044c367416789c6059a2f6c4e7059e0eae030802502ea282c36741678792059c1ff83ab0ed21db47a68f6706be29cc224416786fe1dfc1c2848b02ce0d7a2d3c9d10c8504e65c5864c817702ec2d38e12817718c409c80b10bda169c4e989e90175044e38881128cc70b3c4f0419989b2066205dcd63017639322f6cdb90b4f18c409c85ed0b4e11ac2ed85b9001600c459f8b5d1915149629285708b8b16d41e045a7800e00c412a8613081216e423585db0062002c2e285a70042296c5ae8bc68bdb372400380310c2616e4204846b04aa00c467785ed148200845f846418ade159c21984ff077518c609c86310c82198c1e4846b000e00c412a85bb06b20c343e3848b09a20e045dc8b950ada3dbc26983f313fa166c4fd46639b9204e431887950c811946235835a8c8319046fa846b0bb6001c0188255001e002c1ac8c2b04a61d8c7b384451eea122c78f8b950b6e267c2bc864d96ba32da320c031000e002c2358dc51caa176c6428b3516ba088412481c904de14422edc031000e01742ed4131851604c231ec2d5005909564d982548c6304e42358e37041e36e2309c46b1ed517b60058afb16ba31ca2edc9230f4223ea2e2c46b0b7200c400588d70b4e01842d5c6d5144216a63c083c31206136416d45a7956e2d7462945a380ba0184629459f844207222acc5b7041115567c680ae830b18b40c2862884ab2b347e981e10c1207440e3825506323efc143445588aa162a28ac3c900ca287a285c433176d041e0ad810704d914167df804689eb16dc3ad44c3847e3f4a18ec6470c860c743bf44bd862e1ad2252c52707f911be0118a30844f2d7411084368273089c09c8df8888700945ea442384fa07220bbc02302ed0f1e317862705821bfa113c3c7027239ec79480e9017702ec11343df8b6a1ce21ebc0211fc5089e113863e878f04e41e343cf9cda3c54108c211019e02ec31f854f1f610f1e78880b71e510e662ec8458827304e46ea813907320ea62dc8031001e002c2c5845508ae0e043bf83bf070a10241e186eb139a34721ccc1391d8a02dc758413982720e6401882910c02380a1ccc139073216e40738031001e002c2c5845508ae0e043bf83bf070a10241e1835f0ece353c4f48da8873300c416ec601052104e616e81391c050b7609c82dd093e1dfc1ff8381070a00c4300835907920d7c3b0876b0756136422c84cd172a36e46e48afb061a3f4c566861285bb37d409cc0e705ba04e46d442498b6e39da09cc031000e393478e83c900ca04e4197824887130f2403289b6869f0b3c34942dd81ce02dc6ca8601016e127c1c083851c6e39c416e834e870f134c5ca434f9e3e0b3c1a787670e8e27a413687a91a790d3e018800700160d7c1b083c307a6118c65984590442025c7e781c885bb00c4159c00f133d02de1e480b6851f00c400585b90522115422b8381077e0e14221428d8b6a2542033c0670975092661d8e8b1e6a2eac4a38248816f019405b89b6849318247e9825509e902de253849f01d1019e23b865108b219bc3134031806237b403380311d4d019e05b80e7051a019c1388031001609242358821102217b438589031eba139465381631de1092613880310b3e3be4239828f02c60d2c6544067806202dc07382b305ba0e9423580670b02002c1ac834f0b221654780848504ea0924655816902be01744628087037624521a7c031016e039c15982dd08d6160400583591c5616342118285090a2b6463c8169119d0b7623582dc865709d471742dd80620b742c885951de23c0413a834b0492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ca085c4e500ca04342ea86cd02161b3a086c4e500ca04fc0ad871d0e821dec136810d0e9904fe08487ce8083010409f80b106b210fc09c80fb1a9e0d543e8806f081218c42da85b106fe131c32084ad0746158c29f88bb07fa0eea09fcf09008322840b080b106aa04e403885b9027e0d6421f80fb008205240b7859513b10526038835502720044287805d102211a44f5870d0e8e09d40a4450f86aa04e40388011087e143c4f585ab0f3a1c343a38c431a0200545ed43038716076c568413f827e16e403885e08083220c3e8806f081218c4206882f0b6a0dfc24a818d0c820e8c020830282c3228403885b90322200445086f70df216e41aa885508d23c1c0b0816e8df301c42dc819106aa04e421f8cf9110216ac5b086f89103008c008801517a11bde45080710b72064437b880180c234ca37bc8a100e216e40c888010b7201c41aa8139004a008c0088bd1002622046254191847e0b8c37b819091433a2c73488a10b021f444548d0d10aa11a470985951d112286734835513da0a444cf85f9114211a442a8d0c915322a473485810fa234340308025100102c64f480b0915322e4454488188d609c44408f5c91730d544cf48a9915217e414848a9915219944f688a09153199473548a19d2217b4687489b80c234f23fec2e30ff912de16484b71e91204621f8c5500323404287868b1021225e0348b5c8ccb16e42348664911f139403282cf0dba1c8c3a38107820e174a446c015038d222e03682068ffb01b43fe453988d209cc30784450a7209a20c8c8e9047e20bc0c8466580e209cc33288878f02226a441c355200d215603080250b55204633289ea8b4b01b42d247d180de27d209cc7d1027237b22edc6951f4d04e63e881391d4d141e2db8695045217aa09fc7810ece066209cc46b0a0e215440885db041e04fc2db813f0062003c0058fa10271204609f85b7001e00c409f85071f4206943e88810844f16dc11340bb8b6a17ec05d4855827e16d428381a508d61f44018800b1106176c42a8b8116ba32c2441c00f1f422042439c92f1205141e2838873027e16dc3e88031001e09c43648781120613947d08ef691031c24385873110f31d144b04507827e16dc28388738fa2003c018813f0b6e3e847184821959a26cc0f086090436208242ac13f0062003c7d0450788d609c4283484f838e07240ef822a905f0a6c12181d28cdb138c3364821864a0a1a283c6c90a0d04fe3e8813f1bd919b64c68a448a0f1d9c3c0800b0a0d04fe09f87d11e15169611f8a2b0b49025604a866c8b4b091c39b851186220b521f4c385139904fe23584e712061de47a682530fa200c4003813f07d214447348255183d144627389030ef23d342358873148a14421f4c13f08d6139c48187791e9a0d8c1e182530ef61c743e88031000e002c21f85b905b60fec2a084ff0ae60fa45ae85a507a62f0412a8c828b4b3a944178caa87d3213c2dc846b09ce240c3bc8f4d06c60d8439587d1006221cc1e985a510420a441f485f90416069c718413f806216cc09f887910a9144675085111c4d21e6018813f0b6611ac27389030ef23d341b183c30ef61c743e8800b087e0b6c1fd854109fe14742f585e3045225dc410820905923dc242ac43f01a21f440078855097e3a9c2888e30909f15cc2dc846b09ce240c3bc8f4d06c61f44018800b109e2d7443c83d319261c5465748799d4a1c54780484f88d6139c48187791e9a0d8c3e8887307a620841f4820b109e386c38a8e2e909f139c48187790e56213c0d548739d4a1444715485588d6139c21f8359090a0a144d4884f0656386a427c51104f23aa209fc5b300160f3c111813e905f0b3c7b848219926144463c481197023c0c1e78e30900311ac2d547d1887e1f423abc1050ead0ea623483a88fcb098c07147d1820a03a472c87cd84223b123abc0671d7d15ee012824f80c61b420b1c47305f102ee34a80ba820b04141278f28820b1d5c082827100ce02c436485b31d0504163ab81051b62019c70885b308d600c400781631c2a18a470c82cf09ce3dd43bd87790e3a3d347b88c7704521d242bd82d50d3a26442f5416380ce384423582750162058c3868f5d18ed18a62fd8f90817718bc31485d901751d5e082824f0ead1e8624b86b88eaf311c726414b88d2052c4f546139f5e3dc2289c46b0f350d7634a862e820b184c01881050f4216e41ae89ed0062019c00382550a261d5c1eb8d46820b003c1e78223020a0cdc19f89c709ea0b523e5c4070efd1f262348f3486bb11ac00587810ece240c22284d909160efc1c083c3070a0d722b4c1750ad11ed61e58c888c27093c30983ff0f691f0e27e802c8f6b380c4be8f1c827f0cdc19f813e8f6716cc25f4105800e04123d4c27104d21d1c05847a180ce3a0a082c3cf04460cfc1a281048f0705d40ad43cf8b660f3a3bac3cb0fa51d767a4874512991d5e0338c348ea31d1c36e410b8e3a1d0c08542f585ea0a0a3a7cdf700c633c21d4c3a91ed51ce623489ea8e330f2c1ad471789c61c1e36a8fe50ee22282127c8b5049d1b96234874e8a27019c6fe448d8f061232288c27108d614421e7c0070016088c580434f8bfe3e6a147c3370ae60cfc16a8512849f0a3c018800f079e1b94383863f02f60ffc1c2824f0b1617e438b8e81069e39f238bc46b06c2) (ReplayFast.packedGroup 6 0xdc5248a991596008405f8ac2806f068c0ce82e10416067c0d0809d10c2294c41b80230e661b544f28f491442069c3b38ff501de00dc3fa409d868a06740cf833f034202745238a9b004609fc09982711e9221340a18840813b00941a281a3033a0cfc0d0827f0232292c09982710ff23d2404e884c8233009405fc0611051022e1a2819d033e0cfc0d08a4f158a2a7c13f8adf02660f5c0ba884d0ece3fd441e40878272001c0d1819d0342014402782d7070a2c640738adf158a021c17089cd153d021e1a2834903d100be08c807106aa0d642be857316b2082c1e1856b034606740178087011600b43d581ef017e02f435b8416817f068c0ce8011002602f44018b0b01762a840128ac68117046403883550116004205dc1a30342279400183850e56262402b408b805e04641d9808704160f0c0098071017e086426c85b900e20cfc1a48337011613e416a8712811716e4038851315062ac405d81f4810f0d642be857316b200bc08c835500e2004404581a3033a0b8454f801310c60cdc19f8349068a29c411985df11ae082c1e1808709b20ecc56f80bb8346067c0af80830de21bbc38f86cd02ae027c0538804810f2c3c1a2833f04fe16ec0388359066e00b416482d515be0c2405d8b19163e0104043408b86b215f42b98b59067e0d24017811906aa01c400880130466177c0d1819d05c2082c1e1808b076600b416481ef1006073c0e981d50516069c39987310de61d0c1368a771e8a2b92045c5b900e20f0410c833f06920d5400880130466068c0ce82e104160d140d0827f01162a6c57282711e92202c012828b0cbd07d62898af2811716e403883c1043213641aa801100260d642b5857303ea13fc05d81a30342022c02b87fb03a20e143bf828b06be122c3b18f6708922d543db8b9683eb16e403883c106aa00440098a0f04320d140ce833703421804228812905460744045c1d52016069c42c87330de63d12040c38b11c2402a017c20b06b215f42b98b59023207d410c83b3011600bc1ac857d176e295a017c3c301021fdc0178733116d1fde03880be81030d1419f8349066e29c41258a9f05b22c52017c6f30eca1b441af8021005e0204532408b823201c41aa808a8073068c0ce81a113ca000c39581a715422b1c01b803902ea1fda08cc3590afa15cc08c41f5805a07d41aa808b06b215f42b98b5911b523860ed8b0a91b70d6400f80b091b3068c0d080509033298441b8ada902700c400840ab903202ac40948d786b215f42b983a5023304641f946db89b20b2401645c78ad615cc27e42d7834606842e342cd859a0b5c36d87e68a43148424144ad8a8e12b218fc8d303a60c7c14344cf8cb21bfc267845c91a7074412b81d2919f1a8c5c788a10d4d131e2638f388f0b098c07244c5898a148c1a6418b863604ac0c546a585ee1a923aac4811422120a275c7550f0a13aa465c591038923062cb81c48d5314ac35448bf89ca055a45dc1cf053d045e08b8010915301a41108200914311ec37c4517856a145a447c46d13963d72441c6950b5e3dfc33e85430a3213f238ac46d0e291e0e030878281eb03d4223485590aa220644084e509ce3b7a440cee509d23b5a42acde71bc2138c6ef484f909e36f46da84e31b65213e71e84e909ce38ca408c9ef0a9e3ec40e948019fee105a3f3c01d17451f3e03885b916e51f267468dc909d239c234dc5d90d351f162d98b248f2b01c42dc82048e0b1c14068477b8f8a13fa382c4ff0a360fea060c0bd11de0302104c2330b66082237cc5fd08bd03de09980f68def125c0a081268bcf179c2f182fb0a461a9236bc5fd08fa117234dc4c50d35075e0eb81a88c831464262853f069917562ea8fbc8c2f017c1e583ae8bdb1d347c9861e8bab0de425a845e8ba33ef41ba84c5157516ae1f283748b4b3e34382459d88d2221a05dc58d017515de6a3805b1981143e00c884e8a0f10b432044298b3a28ba1f4c58d0a0d089e0348226851b0d5414643d98b6a15da1e7c343085106460368190865316441e7430986ae26ba155c5b10651046e00b811a833717f4184417983360aaa0a4c6d70e8e04fe138861682170d4c7a140b186aa0f62020c041027e02c40bc87951e62052408585b705c602c40bc841b1a9e00943e4830a821702c40bc888f1e6d02c60bc810b0592052407d81390a1e16943ca83e90162351a1f4c3530b6e17fc09c80fb02160b2428787b30e921f5c2d5802506161754234848b07d2330a2d5cd4d029633fa2d2c14902f204e407d810b0592143c44780b11aa10fa61c083cb07d1143e1a9840d00da08fc474882f002208040c6825d035e0b8401fc03f0fb9106e2fd85af0b1a1c920bcc1791e390b8e171806d0fcd05e60588178870f08d42ac4179829205e42db83531f421ff469e417982f217b478f41799e3e052407d813906b234f41a9840d00da1cdc47485a5105e00441458587031a106c15682e10916169c01f8387070105267458e7106a6052401289e906161dc423489971d121ecc741414982160b3c03283531d1a17fc2db8f9102921e540bc8d0b189a1f5c67a414986a617fc7c885b702160b24032813900da1e5400882071d0606f425f8e13189a3a2209fc13f13d21e042e8814882c31a5433d414980823bca09fce6900823bcc08582c9059e3c2c2db810d848e)) (q (ReplayFast.packedGroup 6 0xe603481a3033e026411481b304160aa416b819d034202840ba8b3d00722c5c52783c90266214a01cc06105ae00e408c8a52807300ac01c83c9166902860158aaf153e2ad45238065079200e2045c07901460b24050802d04321b543b387710ad615cc27e86030346067c53a808b013208a459e8f6516690d1e7b28a868143068c0cf80a10f622a2a050c2c9005a086436580030e562a2c154802d0432068c0cf809900d2082c2ac8235163606ac0d381d5068e0284552434785ae2dec7b1856880f30aa416b80250046028c5508aad148e2abc4d98a9f00f20d1c55a841b157a01a409a8a64868f0b5c0128023148e06840d18005009e075455089b3153e2ab4557834700d2299203cc2d7004a2a840118a4713662a7c55680a3067e0d240d081b314ca0f2c31a841b04662ad4109885d01fa01e231ac9b3153e04d455e434784260d1c28a46218046009452344c185b229fa0bcc4c102f1169627483aa80f3068c0ce819f1212221403c880c87ab057c149c02502ea2e92147cfd1051d07a636a859c806f068c0cf809907aa11040f78036815f169436640a385ae15ac0d1819d067e15cc19b82d5005a136428083fb05620ffc11a80a316962ba45b882cf13c22aa41708b2e81470cdc19f82d50ad615cc0168501056208d41fd83ff05ae028c572860d154a0b645a740a3866e0cfc16a856b0ae600b428082b1046a271c1fd807109b207a405185fd015e197c149823507f60ffc31b8620852708d41ff802b0af215ac1a281a3033a15f41a4833705c218d420b83d5088207b45ca829303a1197e0398291067e0d24393462185ae2a843068ae0815f0b5c1fd83ff03460674583860d0cbd028e19b833f05aa15ac2b9802d0a020ac411a89c7041601c41fd821909b200ac2bc8345015e18843318a9507aa1104140881909121ccc051466385ae0ac411a89c704160fec1ff8071005a086426c8579068a0cfc2b986370c6a0f5422082810912198c5258adf004609d47a4466385ae0b3c30680a10b9e265231ac2d714da198c532462187f60ffc16b8aff176a0b3c4f08637157902be16b8337067e0b542b58573005a1404158823507fe068c0ce80af15fe183455e82e1168502be16b8337067e0b542b58573005a1404158823507fe086431086371536009436886cd0e661d147c680af0192292c57089b30c6a2b7a32fcac105c22d2231bc1a3033a0b8416c8b328c4315e41a2819f067e15cc0af827508e60a0c24488c4814709d42398fdd014626522efc0670021171e2c68a0e8a27068c0cf85128883004c22081b28b7717ec2be85730b1607dc2c683f28b5b003400484368aff16bc1a88f968a270244220c02f086d0f560d1819f0f610ede2ff86468737088c46541eb868a068c1a481a110a207aa16bc02b15a50aa60d1819d05c22cfa150c05d0da102fe05f803a851f01cc2bc857d00360e6a015c02b16ad06ce0d1819f002602420a3c8ad107e03bc458402b805606cc073819d0342051c093829d1701051e01580e7068a067419b81a1028e04a2144c5b703f60e7a0fac4170f55055e138867682a30f8c1c141478542049a051c345067e0d2419b8b27059e2b7a050c271153d00ce4cf81e880570a240158033001e04e40f481f516c900ce5bd802b0d6e08440198b6d00561adc144819d0342049c108812909160a2c01980a108d611143bc87811e9a1d1c13682c9005a171c1db87ac81430a2c1a9801103d2106c050802d02ae13642da84490eb61e043a3826904e22c8a050c28b059209b47b084f50b6e1d1439e8f690e561114050801308d62c440ec8a54814313642be857307fa0efc2358ae909ca2d7a019c35303ea07a2015c33f068a0a0c2b9857909060a242b581a3034200ac5768aff04ea11b440f886701422b7c05184fd005a0b2413587450e7a3da439584450352122c0ea80330fbe1882051c1a3033e068433282d915d22a6c08d83d50d1d02860d1881f033e23142be857303421ec4536807700f2259c4ce8b590446046c1fc8a4b05b218da015c2890346067c015827104ea2c7c5bf80a102be1ec454740a184ea09c458f85730af2120c0d1819d033e0d2419b80a3100e22540a384e517120b643d88abd151e028406488bd14ba26cc1224147833e067444a81a3100e15ac2b988ed088e086427e878105b21b5404f8abc81470cfc1a282830ae615e4241856b034606740cf8349034211ac0778b690fea20f400e87930552165c3f38b0d0392051c42584fd07660b6442380a31579051e0d0819f033a20f42728153108611045c481ef109202c409181d280570cfc1a282830ae615e424181a3033a067c1a481a1051e11ac2368b6916fe046c52e814710821ffc4448033005615fc0f6879305ae054c0a886fa85af15ac0cf8573118e086427e83b315463f920a3c56b034606740cf8573034203b40af884d151e051c1ea84fd10d10a3e0ce819f118a245c0a381451ed90a265bc8b3904222e6a0fac5930c5107a62b5828e82af15ac2b987c282870f2c4c340bf8dd21b2a04ec5af0fad022e0d1819f001621d2043c0090b1502061a2833f0512067c0d0838b149e29742398279135a16b42bf4037868a0d24533402f878615f42b9835916b200bc09c803701ce2d540828b78806f082c043803716160204528403783460674170820b0116) (ReplayFast.packedGroup 6 0xf7e16980a281db099421c40eb81d6216c076896681d703c4075885e87b3180424d8460876f0bac18980a285d300740e781d10fce230416cc31905b1054603f858f060a03bc0a842939eee0a4c17443b388621e121c3cf8909421024203845b0bb20a1a1b6c4d3085a02ea1b2ce8904e639621a6c1db1c250d261c58e94868f35ec1c58be28317062c0c7434584e223721a0cdf71bf6138c703433f867a0d0c14143378efe13442a080ba810b02140274323866e154419181910d690ce60368b90866f1544191832f8b6e1aca0f2c3530702074c0e88011008a2e542b284d3076e19ac32441e383c60794051432d8a560bf47e3432984e209e4604431f8a8e0dd421582d6861f17f423e802685bf0f244858968804f117401385d485b3009c28242d7804e1742162c02709890ae6013869a8553009c3e74293804e1902147c0270a2d0a1e01388008503009c18f4277804e143a130c027065109460138896849b009c2864239804e2e32116c027137108ae01383de8453009c2144219804e0f62106c027049907ae013844a83af009c11541b3804e2dca0d1c027045906860138238833f009c25a419d804e107a0c9c02706c9060e01383408303009c1284179804e2c120a7c0271675046601383388213009c5984101804e0c3a07fc027065903f601387968093009c0244047804e011a079c027097503be01384108197009c7eb40bb804e0d32051c027050d0286013877f0a82134422e86ab0b8100d614e81d10c8e0b1430e80348133009c1f1858f06da0dc4002838f071a0aac182834d0a3a178c2f582610871022e271855c810304a415c814080f30e443a5405786a2164c0b740398b2e13ea019c60308b1009e0138baa805f084c45b402b87c616c42f14027805600cc0d08027034600ba019c349004e0cfc2c983450b2e0a040f6803316ae2c6c139803903b6296a01cc2d7033a068442b867701fe23fa019c0270b262e9a017c11b16f500ae01383510ad60cfc2b9833700661804148899f0a0218f2013c2d70116009c015803907d62dec16c808116ca0f0c197802f070a015c46c807880af0b5c0458b6500560f0c040832f004e00e41f58b7b05b2015c03cca4300f2291a02bc007005e0e1416b808b16f6068c0d08057002a07540f5837f07020ffc2458099013b18344558112813300ac01383b316f60b645b283c3153e0264399876506c6118c2e786f9019500be5b282d70116009c015803907d62dec16c8081005e0f0c0cf857d034227944e6835f14ca1d840af871d138e0b247b8815509b2042407e87ab1092131c422409981aa2a92045cb65004e00ac01c83eb14da0b5c5bd82d91536009451f80810786068c0ce8193033e068436a86d10ece1ccc0458a4b0132015c02881d5002a2b7c1af8363035202ec25c847105be09dc0778ff5041a20f43fa81830302109c3ac409996ca009c01582d716f60b6454d80250102140a045cb6505ae00ac1e18081065d00e6013808100562d941e182d70afa15cc1fe806b088200e41978a4a80732d9401385730afa00ac1fe806b088200bc5bd82d9011602041e189e50d961c3c5108437000e00e41c2802705b22d9416b8133013a05d404c85ce813b0e1416b8a6f021d0266231802705b200ac06586f907660dfa01cc02b078602040138b65005e15f42b983fd00d611045bd82d90116288423186cb0e1e10dc00382d7148e261c23581750072297452c80ed0bfa043c245845c810704cc4f1870901e5020601380810106200c16c8aec8107020402c802b16ca00bc2bc857d00e6110421b8a4b0746209a040c05900562d940178061010210dc2128b65004e01640408441005600bc21b82d9051d020602e80270982200a013c08300562d9401785730afa0fd42d6807307e615e41a281a3033e0d242d980690f6210dc04c85bb074607b432d84890102009a04cc5730afa00ac1fa83f30e920cfc19b82d48117188416b40838afa15cc01583f516ca01a4220407982be00e2015c02b16c900e616b80250d9e1c7c041403788d61112015c0a300560b5c16d83fb0552136410c84f907fe00dc5588a9b00822a9201bc2d700e2009401b86d50f020cdc19f83450692240c57a403787561834164838680570b5c0d1819f005600dc5368aef01320aa41148a9b0962009403187d315d900de0158039006e0f2c577403980be2bba01bc2a905ae028c0158a9b004a1b543b88781130e15e41a2819d067e15cc1a4833703422bfc2fd8037160600e457a848108d6111443d8101126900e6510814f15d900de4b58aee8057028c0cf807900560174366871d0552022c1e58039006e057c4c387e109ea2af201bc3cb006d022e02e82d7155e057c041c17502aa1b6c149403980ba000c37688d50ece00dc54f8aaf1e8e0d8c0af8ab50b9e020c105802c806f0b5c0ce819f02ea057c448402d8b1a176a015c08b00f20b5c05181a3033e16dc154802b0f622a0453288030ba60eac3b8876709ca2a0c1ab8603013a162c018834680570aa4045807905ae0d140d1819d067e0d2419b81a1005628f45408a6514e2200c2e981750756000c3b3817109c2136c3958a7704fe09c40eb884d101e03b40bc836080570aa4045807900d2144c01c842500d2068c0cf809903660b5c015834506920cdc1d584d9005a00dc0f781ed1175))) (q (q (ReplayFast.packedGroup 6 0x8d41ff8e010c1a369c35d802118720e445138acf0763125c133c3e1017505c601885931e0e10fc07482111e69031e1bf85470c821052056c0310b2e164c14280310b263a2473480ad0efe067c245817113b61f6c3c040ad9cd2031c7348271015a00c42c7842f02e211b43ed89ab0f4e0dac30785a1133105c613880311ce239ec1338e8a815b09c401880c71ce205c42368e7b015a099e073849f1b9235ac51380650dbe2ffa0b8c2710fb61e9c2cd860e818f0ffc13880311476174c203822d1a1a031c73d87db0f02262c26c8e8b076215a2063c5810016039c6e48d6b00c200942e540ad84e200c42c08e7f01ce37346b680650dbe30043648391144e1dc41bf844d145900c60188de30a321a8413887130dc61e5c01280310b02001c005806102ea1b443668f490e661d147c6820b01aa081c10281d5059208d41338171015a0a2c0ae815f018e07440478c808a33146401887268a331c7407387350062378c38986e300c21a8401282750df61e8c164851905161d2228cc6f30e261b8c3508581001623f439f85530a311d260188581001639843a48e248f471c4c37180610d4200944a247978e3a039c39a471d8e3a22d401886f31b021e3e1088eea8ec709c445280d48eb70a2c0ab47598732233230cc0030da21cac30c46f78dee38823a4c1d10362081a39ac0311b011c9e71285951dd11c760188e608e2700c43fe8e608e230f342af46f78b2a3b72379c0311da11bbe774858d1dcd1b8e0188d288dbf18f441b87328db718f44aa87328d6f273c4c546a180623a6a0d5c4e5131503d623680f50c2226ac2df81aa8d3708f405140f58e621d0c399870b08da03d407c40f793c61c2407b43c1853608320cfc37f0b02002c3bf83c1033e0ef2123c5b90f560ab43c7824686870d0c19d82330d2b10b4103468f89da02ea33ec3d3113119de139863c8ceb1bdc09746638d6617fc35a465f863620d2324c29d025d0b5e00b8a270722190416b837e8c83034c34044818902192a31ec1db03510e1e07383868abb220c023430380420c0a1a6c1a5069910e6269843889f7017c27d414780321572075c0eb028d137600a84dc832b01940ca44c5801a1312213c47d084d141600b850488e3180c23840998b620262015c58f0055189e2d98b628b57006c2d542278032089a12ac01504a9144e30085128a1b146c28645e58a3a1a822a4c6470a92191221dc43b00961f9229bc25b039d12f61308010891b005405840ed803a03b4153413f8f021d1c3bc872b027e36e2088c1330dd21c3c2378965022110d61e6805f09c63d5a190c275064110766d38e011dd20104793435d88da11cc74c432b85e63aa413c8e1a864309c472542d38a6e0b4a179c27106550b4e259841d05831234371421d9a8e314c1e98d28808f16342fd80471f3508562a484bc808f0d7410a85fb0b1a1a5431382c1001a0bcc2d7821d01460b4c33e85590642011a10ac877001a00b42d7858d0d2a179421a821489e3150427884010175188e311826a832709cc10987a31eb106060a783db07c2064c0c087aa895f14fc257856d0a010a6e14d82970145042e009810a8c27001c16b83808ad3001c00583bf0b020de228cc0610ad10e6603885b906aa180424f858b0452169c28c84ed0731146624f840706da0e02182c7651ed21b92155c60108c10a1e27386131ee901fe4f680710b62174c18282ab00fe026428c8286830716443a4818310f903b62d9839b01da2d8a31bc353020a004231ac00b000a0c3e2c9830e8c4318846c1846b1b39188623684731afd18760c7812c8bd709c413c8d76869b0d345ff4405867e070a1bec405071a0df22f1c3db01750d762fd858d06b9176e003829d09ad05862fd85af02c1175623e86f88ba7100434045d1893211e405d45cf87923d3c1d743b187c20f6c2038119139202ea083c2cf00ca13a41d8876d0ee21c7c3a181068b83024439a80928b7716042c3862c895b0e04256837e832f1c440874195832e065445f44d78256135c32345ad8daa1ce22bec58303a2071c0e782d9038915e61218bb28ae72f545e48bcd00822f2a2b5ca970ebd157603482270b0a204a2a8c0e30ade3f1a295c3551fe50f5602d83d485271dfc34082928a2f05cc245812e8a27001c288c49f0a1f1184191c45d0efe13442a085191ede02ea18bc5870efe192c2a683170ce908ae1918b9080d701ac115428f85d60a3a286c541085602ea16bc54705ad14162cb82548a0716d40fb44fb879626d2270c5911b8d136e1a88010898f0ad415889c7169a011a262c5890b0a081c10281c915ce095c1db419d86fe0e04215819c898316d42fd8724818b02f41d980c4897701c410c44b987921b7a25ac38b03b626fa258c35f0716306a01ac583094600d43634489891236642508ef68913127c2518d888143160c050846089031dfc26880ca88e313e422f444b84b22eb2220c2eb0a2110e62ba84c90702105a21bc541082910b616a8313040910a635182fb1681109e2c985fd142d109621280eb00fa01dc40e4425828e1ffc03d88c2881f11e420f841106f610941bc8a17000a161c207442588f2104420f837b0b02160c22f800b081f0efc207441f86e60dc4003858308bd104622c845b0b06280a1ddc3b907761604002837887eb0bc405143eb84f211cc3f742ed85da) (ReplayFast.packedGroup 6 0x163c65140b3816633042c68cc2816702cc139825912fe240439e4259816609cc48080b304b2075414581d11906160c39e8779191a028464383050f4a14e212cc4730166096413981a90e621e2c57b425984e606a4399876513cd02ce2c285830b0233043eb8c7c80ab00c42c28ffa809f001402a804f0166096422740a18062127c05042a5802614aa149c58108d6221a133c46b09ca268212dc16b0a3e2282116c6cd0daa1dac112c7671ec907ae18983f483570af41db41a78e1a057c00088d481ff0cd407f419f8ac219da0cbc38b15a105b66af8db5075633ea0b2c031000e002c1f28f770b5605940b682a51ede0e3420484070a4a02ea0b2c03103d60ed414941119f120efc1f380ba81f7102c05d408388ee124422c4031822203ec04180310b2e384c6b182111c9904ee1c7848f070103ee07d80310b2e020c70f411782ea0184099819713c503ee07d81118062165c0418e2c81f7020c01885971c9a00c42cb85930106392c2c781ab01f604442c1809113823904142849f07021344513827506ce0dac5fa813b08b204cc079866910ca21ac2de886c822300c42c7859701063922056c06100423f8c3de4083810602b475340ff84c6030207bcce300ca3422075c46d00c603da071c165102e276a041c083015a3962048c38f139102361618b9e81071ff40888083070210bc1bf4083822200c404180070c821ff4005858101fe08dc27680e9011a038c11e85970b260a142c780ad06ce0dac08b81d5039607b4157833b012205a47f880ea81230cec07480ad0062164c2c785830b02001c005875f0122170410581ef045a3f1c34185630c3a122c0918eb708921de439581a68247048c75e84e91d59048e27284e71d69045e01883670106001c32087fd0016160407f823701d20234071823d03a20a540518117044a3faa08bc7fd0062020c0038641022213b407481d102461dfc21b811f0016003c08b836b06ce160407f8237011a038c2cb8593050a163c0568169033e1af40f780ea822300c404180070c821ff4005858101fe08dc27680e9011a038c2c980ad02220d9c1df84d90b82067c7618eb7111e32620cfc2791d8504460cf840700620bf41c0408d80620e44513837f0a8e0cdc23740838016160407f823d046e1ff401880e70106174c0cf840707320b940468391144e096c2478266811b1ff4018858f0b2e1604003800b01c61afc051834307ca0232041c0e709da002c2c080ff047a00c42cb8593050a1ff42c780ad08221dfc1bf8681119a122c24c8453089a123c1c283670722112c35f86b501760cb421482d50a5a081c10580830d1617ac1948025116e0444396408382ba039c018841106fe0e446ba83730106301a196c58301ce132c05680310b26163c2c08007001619ec342832d03de15c4075c0eb068a084c64c4345868a109464b4411806210bc1c084d106ce0dac21b841085cb00c42c9858f0016067c1cc84f905ca2d1c1f0898289db02b46ea43b183a620243ee833505450dce032889a827f008430c4121872220ea07ac5830b021ddc22340d38dba0b3c09040ad8062163c05680d31dfe1ff401885930b1e034c1a28581001604fc1b985d3080e193c3c083b107020d9c1c783bf017613b479180310b26163c07a8f2e876300c42e9840706f6096c1f080bb091e125c0744373827e11bc01880d30b1e0ec461a83731a8d10be1bd842e88df00c41c88a27085f096c2a38a6a876300c4069858f1e2d04fe01885930b1e034c1a2803106fe0e442c7813f18690dce031836f80421aea09fc37f070a00c42c781db0c7a1cb439986e908de351c09f8954866f00c41c88a2705fb0ec412dc0310b02001c005837306fe0e047b7844d0eaa1764117422d85fa1aa20d5c953085e0dfa069c0d303561ff41d38d3283571ff406980310b2e164c142813f01f608b4030806300b603a40188581000e37d40d58c72845b09c401885930b1e16040038d4d127e193c3c087a70b42350c67780650b4634f40d5c3e51386174c203822d0ad20dcc2768453071e0cda09fc13f19b605c61088d4e827f00c42c9859700c2018c09b8df5027e03d470040d38062164c06987fd1a9a1cbc6d380e702e23c9a069c0310b2e164c14282710c9e1e043d380d303560dbc12d85a1000e1aec28c80250046154c1c88a2706fe151c2cd8373089a1ff46a1459b8ffa29aa2a9c7fd17b114662a9859b0a31168623689db0c22122c1c0836706d625ba2cdc0e70ffa336a2a9c031013600842a980e717ce0e44513837f0a8e11345358ace8aa71e9c3c080310b26163c00386410a3211b44c589db0c22136424586890efe289c1c0822f187a0e3c06589828a331abc6cd41ab84e2193c3c08ef30ffa1aec2a98ded01ce06ac77d40d38ffa146435d80d301d2154c0cf859b073236a22cdc0250732353a2a9cd33004a363a07ac0310b02002c4c589db09b2122c1df83670701034e0698ded0422380a069c0e70ffa00c42cb8593050a034c07a436f84e2074c33781ce81eb09c432787a70f0200c42c785810016067c1de8efb06de24fc07a40d381ce09c432787a70f0200c42cb8593050a163c003842f01a6154c2b18565080e120c07a8efa8aa700c42c7842f01ce09c432787a70f02105c116821101ea3ca228cc0310b263c1c3fe81010ba6067c203822d1a9a)) (q (ReplayFast.packedGroup 6 0x18c2fe822d0bfa0d4c2e38f308b833b1412785bd9c9a227c79a45a380ce3d922d0c5970601166e500835e820f041c74583b186a60e36050899e820f3a2c1c68d051a2618041538ccd093e1dfc6e483ff020d0e361c68e8a82cf1b547aa876709b2059a1c6c601054e127c3bf83ff071a00946b5438d80c60e943e48f5486eb395c0c1877518fd03de03180f68287017c0a1435d86b20d7217dc60107610b2e16582fa82bb0e341ba414582ba051207fc25701fd0e1e1c38fde8267039c09941178042045a21cc5650871163602a882088a716cc229457f8b2a36e21f7c35707dd096602f82588af70d4c3d944c5801213120d5c257035515c62128414845b019c116456997d2008466f456197d604fc6d7455d804a35d22acc559179a00945f045598042008c667455380da15622a6c46310e1150e138846b018514be77d80e71b1d0d761ae846b1d7114262358eb689d73afc43b8ec28967017c3ba42158cf6085434144758daa1dc41e58a250c2d0be623682f88843016c653434580c6016c64f432d8eca3da41b18361088a111c29785090966108427541619efe08540b042b380620aca099c0170c06163c1a28337004e11d4196410f8916127c099810e8a73328c6098ed100d214b61a98ffc8a570c2c23183790786157a292c5ff0afd14862fd855c8a3301046d0427984f2223a288c06500c22b22286c4bb051b00c414640ef803603bc2d5441787fa158c20b45058062184a279c1f705e513b61da838306e5136e23585e1110d12de368874504e612dc7ac449d989e0f4c6a0444d8e16227220cc73310f1054600b8150876b101c27b87aa86d728bc1b58499091e0c121d8c49b0c7211621b5c471145e180c27c85b50f3212641da85230d060dac33d432d81ce0cb2024c0491bd90ade2b286b28093127415b8dc90092380c10884db06a237d41d8801706020e44513803106fe122c0088df907fe016450d8e04876333bc0318e0517e237e46aa84e303210ade6e480491c0612746f6860109b6032e0cd813b093e2334268844f045e032a104c8e90e6e08fc03682b707620a8c18d8419041101e609d8fdf00f2204422641ed811a07b226dc8e90ffa08fc03683010fba0cd4265c33d04ba0b54100449d9bda36e40248dc91bea380c2db821105c607dc2828dd51c0209cc6778d55004a18620f1c23d03c50ea61808341806217320c8c0230e0d01266f18ded1bea06440248dc90996380c09c8211068213b424e434184220d4c417840d031a00fa024cdc90996380c0c88db9009237b421f8df506a608443d984db0752052c6ab834119e2009438343a99bb60ea46eb41919c0637242798ded042237d42db8191093a14162db819100c633ba24ecd551bfa1274677450187860fa2279cdc9099636e46f6841b1baa052c70040498b6608fc036873710fa28ac104804889df00840318706827f09cc09f425388d6094a276c06319da0c8c67944db9bea018c3a7814b19c9132e6fc8de31c0618041ab84cb0062283c6fe831f1bd913361398618899712446f644278946109a01fc2e1047e01b44748263007e0042252c0691ff912761e48f3e877b09cc2bd861a83531ccc3a289430351020e300856d0aca1404041432388d619b218fc06709210c0600b8a2707220c7c1bf419b877a066a153c4a10602039c191419d824e152c0954187833a0a9a05ec1870179109e300835701ce1b1c14e80350556192c2c585430ce63ee21f6c97b04a5066e213819b027614343bf43bd893e1264247859308fa0fb41de80ba846317f4023823108b11246300851089070d4c2ef40b7877e3e24252405384e202da028c05300a111e62a1864a84931914124864688df09c437d445b8a8e02ea22ac54d0829062e53d86ce8253062c09442b98c02117c15c82aa88a7088c445444f8c861c04325444d8942039c04042fb85f62e3c16d444b894e04ba224c33d048905fe178817e885f0b3c135440f8b62179a07dc40301f50dc615387930a0a13341d0436786e20d9a1ccc5630aca120a1c6c3fb01de0b6a1b8c475071e0e64355837086cf0e342e9840f0652101c1b3438d86f616042c38a0708ea11e41c0838d0f9602ea040c081025d10ae2cb896288533ad43448eae826704cc617440b881632ea213c47d0bfa1162212c46108b617f431c441f802e004220ec4070d720c12208c01709b50eee7858eff0d123c1a1bdc3bb0932123c1c1840106f61744194841e87771a0424c848f0706174419483ba881f174c19483b88817350c0648c32881305941fac01b0a550c9e19386a687e3006429543ef806211521f6c5930bfa0f1c293851d084d0f9e23c83f087bb17dc7d98a22877b0e341b8842b0d010ed651b821514290e6600380311f790e5e7f8855887070f842f1437387f613c416d4111860a16c408883bd08020ca21b5c49f04290d9e20780ba868b0fb41cb801707050d0e23e8046866f163c30183ef08f213bc50b432d8c0602ec079849d08c108963b88224865313cc347430587ce0f7405d4145920e051436c42fd804219f2104c31906220cd41988209040107760ee81df014509de0ee81df0b2a09dc13e80a285cb0084388407d9f7a14841ba407b802a071203bc077100e01ec472407780ee01f441642bd883a3b0a157c061188909660328063188102ce64c80b31982) (ReplayFast.packedGroup 6 0x233430080a10612169c1b684d306a6162c248800b01061804329847b08b21474317827f1fb20cc4175832f0402192c11f829e82330b242ab83168107113c041865a81ff08ec07f81ce822b0454019806d1ad239547288c7f00be04645fb8023149a050c36a876b1cb61d9c2fe85a306e904661a98015090612f472b40d9802a01b411080d90ad504564f68032822300cc0478e8a812700642cf408f85c608242c0806d047e23a439b825510120a8c346831b11520312046c3cb1e89019e1e58f4f0c2d00ee00a8fd303c2013c008403380ce34340338033022a046401d8d4e80cf00cc08c806700661d64701406780661d64038835300ce039c088801080cf023c0198093011a059c1118221041605546468e8700ce0f4c246824b1801059e03885b90f2a271c1898449085905560468e6081271434019408d806601c42dc811500760404126823507fe18346d4408386661aca01dc601093e023c466838101420c74268825508720e8a019c033011a024a019c03b006639c4047803b01063c72019c03b02aa00cc24f8f1c82ab023c1a984f480f301e43bf408f811e046401d808f011a3c7208cc37b06ce043e1c0877f080e0462047c08f0a26043c690810f011e00ec0aa8eb1022235d20aac10f00763ac472c81379baa04a60b38108821f023c2898d4f011e144c726808f0252001c0878137022235ac00380051aaa0184167818300422f9c1528c6104e2057c0d487210b7204040848cf702d205545ad809f0ffd04de0038005043204446d5410f8076043c6ca41298252023c00380050432144c79b81e71d1504a604785130125043e250810e8223001c00284a1054e13443a58fdf0b0e101c1c381290651043e15384d11fbe15c4228877f09a210da047c1111cb204447098111011e043c0588d0d01ce3a346e481371ad504ee300858a826f0184167802508dd04460478111087e347474d813700621bac0338dd513d23afc3b385b107de1c941c085fd070a279c761413789223b12088c1110276023c66d80e701610446088813b011e10fc09b803101ce261403389310b621c943008d66826f02c404741118276023c087843f0162002c01880e7022204dc6c0827100c20b3c03381a91b4225542d88be707de0934392841d08ae0efa088c0e70062002c6ac8d8700c2019c6d285b107de09343928381080e17f408883950ac104ee04780b100620b746a7808f02763894058803100ce39242d887250c02393209dc10f011e04ec0bb803105ba079e701802500c2060e16786d1020d05de01283530022016435d413b827602c20b3c893020104ee0188eed00ce3ccc2d88f370c021c9204ec2cf03cd023e01d8e71007638dc01d808f021e02740248511027605dc758413b8a22039c018803b06a6127c30088cd0702134450783ff070a10dc09d81670c1a116401289e9046a118c0018767039e1cac1b081d5193e21bc76c417781ce00ec6ca8d3d004a1b4479082cf020f09c40d4409d8922024e01d8f1c811f00ec08380e71b2a041c018804900760d4c0478e2100ce38d450786011c75023e01d808f07021dfc26883ff045e34f403080250c1a1b4411a873310fa073c1f981d5087626f47f5408f801600ec24583ef0b66059c089809d05160ffc0e881d306fe10ec0f98093011e10cc3b9410f821e0a3425d810e822b13e42da860306a61c940508031045211c424c82150b860b141b584010771043e08a810f007639c2087c03b1a7a180c287803b009212241a98603002201642878499091e122c2488113013a00940ba828b07fe1b2c0e9837f0e1e08f40fd86b511e603cc1c9810e822b00c4301811482cf34940338d3a827735f40338d92820f0d4c7d6407989a201e2065c94f0a8a27da046c60101950216083825503c23f4c1a081d106320a8c5be808d0109041e0f083cf1fa63e2c0e840f7874a03da070c1db02ed00ee1a980e1071a00ea019c77f09a2105421b86390065038608383a50076127c30088cd070213441ff83850106012422a864b0c860a5c269865b033603840b386fd01b61da468a8f4d063e0d8409d8d1a82cf127c1c08601074a2334268835308aa190c269864b052e196c0cd8d2b063e1ecc6a540e1893e18041d288cd09a21154321838109a6192c14b865b0336020c1c283ff054e018c07081831d3e35e401281668307018c1d284910092180424f8381070a23341ff82a7087e13a437e8f550ed200947a6898f063e0d846b9813b88c608bc11840e1893e18041d288cd010601241ff80db093e180446684d108aa190c1c084d30c960a5c32d819b0af63bb418f8f3281b713a437e82cf0eda1d0c38185328107127c26883810142095406d819b01060e8a06dc49f09a20e044668601093e0c7420a8437059a0bea01dc03b1a9d01462fe85c6807700ec083818300a101e65ca8565082901461d280511fbe128426880e7082a10dc03c842480a300941d28d850ad20d4c09d8a270602005c1c8849900620dfc02884a5082a036c0704183807600840128353187636a4073874b1fbe12941c283ff09f63312094c4d5025100ee7628183020e0f9c03180030dce3bac2cb82e90602061c0ea8c3b070a10ec01d80c9045a33121f3c24f0b7a066c775422d87ce08843d88fcd0f21060e11680630e763cc43e983cb03063312116c1070b82)))) (q (q (q (ReplayFast.packedGroup 6 0xa7425184d681f70a2c28b406f80de03ec2e24121859e139c7b841158cb62a242b2866a811f01141d2804902921b7201dce8b022a0e9401d808f1a9d045608a81208287042c20c412380c604fa090c3a5007630ea08ec4e309dd046e138846b13023eea08ccc471dd50456022806300421b541d286dd009104466238c12821700841274045874a0112047c08f01ef0b8c474823f00da16dc5d984cb0fb9031606281ce808b00cc0248e7b008a00a401980db03b603dc6a1875b0e6d03de03282710db5036e0198c3281b304e474d4029805237d401dc03b0b4200a4024408b88d61c62042c1a10aa500ee0148dc9007600a412a804880cf0f2c02f8650807f017c27183cb00ce29cc045403b805200c406c803b007e021408580db1612370407b857f18ce372c02f83ac807f00a407b803f02220f24018804d005200cc024857f00aa01641ad8469057904465cc8048807f00a46f1403b80761ff401481111b8200fc70b4111805203de0d2804881b71384024403b81b200a401d8085809203dc6e085950b22372c4f88dc6807700c42c1802906a6012400a859100aa3f4c0f0808503a2040c18c80db07260f7425281fb03e20c3401d83f712ba028c08e82f71bca1dfc6fe828905be0f245a3843708fe382206dc1e103a20e0408e86e081b300a405ac0331bf101360bd87d9053a0134553404580663902014c029002e0d4c022837700620c02022c045005302d40148eb0818f11ac05cc2cf050d02d60148e71005202d476d8041017208446ca40b980523c7205ac02900663c42027c0a3009708f45d9402980960484014404b8052012c06c839100660b5c1c0837f0062104405c80b503a6033408d4045802e0e440198044809700cc01480170722011606383808053012c02780290222396412a85950b22046201fc03306a6090406d87568053013c0258029022204e472c835306ee23a439b803f008a1b041c0411180960272027ce9b0097013c014804b022200cc082810b10760e14272806719150446019810506a623a41bb80451075012e02780291cc201b411f88e910763bac025882f0422030206dc2610481013e014804f0066130c73d404f81b200a40198353014210344178211031a036c082803e805300a402781110b22095472c41118222013c01481151cb209542ca81199d7e24947614115809e3a6a088c04f013901d6023854d0a41013e088804f022a398402080751ad504560278e8a8223013c06c40838b22088c0e4404f8052013c7e981e103a20a2c12a80550ea209a413781f112b9013e01482551fa607840e88055014226c4108808300e6156c0274083806200cc1a984a5197500a60418e59005200cc0418123013a044410880650e0e157468e411181063b1204ec0331d6d020e0418029013a03640888115059e1b743a3826d0066041403284e50e46056c0b9828b089601046b54115808235bc03ac0750c7d0446041809d01b2045468882cf00821394019810500ca20ec36e83850e461d1c7f1819502b60444136411580520274749410782b203c421740d9806639ea04ec0290106036404e84e5006604140328e4f059e20ec36e87230e8e056c1368173051607440268127022902760208033020a041c10881190dba1d1c04e411989ca0d4c2528c6519d2019a083c04109ca00cc0828065020e0b3c41d86dd0e0e0e143918747032a056c1368d4f02230a2c0b9806502fa029c50d8b210b36122c2338465078a04bc56b82c0820f00cc08284e506a620ec1c28067094a332a06cc0331a8600cc06c884f1c8e0b3c083821102d9041e0198e4481b302841088033020a01941a980d9059e16942528c5d07961d4c08340d98066041403283531b3e00943e983cb094a32fa041c0290106394470580d90dba1d1c04e8e6281b300cc72f4083806600a444080831dd63a6c10886dd0e4634a477682cf0f063602041c0331dca349c74c82cf010608441d58d7e810700cc7714029810600a470940838052044406c82110106045670f80411ac5020e71280298052396404181110052036402089b10bfe35ac253863f045e120414587a881073984014c11101b200a410880831a3a0d4c6ba802513d20c2c28a846909d5020e108814b008204e40198353057a16dc25284bf0972020c1c4848b0bd900a606c81111a523a6c108806506a600a44cf8d81004a186438882730ddd00a601482b30a7104460198e4101b200cc73d80331d6e084401980db022214546a189e91b350446019821106a6020c43b8d431b360ef479340db80663b8206cc0a11dd639347628e8b027213940328353029620ec1c285cf00ce03642528cc881b312940598628814300cc79440838a323c8a019c08301ce1244745808301ce128401982e30b0e143a046cb090f69020e0198111093e180420688cd01420e04318808d01b2169c26981430106066c5ca82551ce1020e269808281b30ec4088408d8066044424f83810142233420686010612169c26980830286044424f8381119a180405083090b4e134c0cd8b9504aa37240198111119a127c30080a10612169c3298143070210341b6847b08b21474317827d034209bc26c84d303362e5412a849101b20d4c2c5800b07fe25b43b4876d0dda1d0c08a806501b60464100820b191e023473141438066044424f8381081a) (ReplayFast.packedGroup 6 0x40411b823d00e204242db87a1020613c405180b705a219fa032c109080204041da85b700ca025e4d8823909e21a5c05d4065854a014c01980b50252366a029c41b00e2042401985b70f42040c1b9865909e2085c05b862a80a3016c486402f820208dc0588071003e14c403581e5187609c408c803300a237e200dc013006616dc014801b03ee00bc0478d3f1a722f4c23687b903b6014c66a80e30fe2055a017c08f006a30aa00dc0130052006c019808f17a634942a18d388037004c014801b005e00d61b78061009100be019802f008a309a017cc470a71006e02d836f0066023c0178c47184d004e009801b1a6600d428182f2806b0d44038841f006a025c6f6403586a201c420f84bb04fe01c42db850300ea12dc0108c1b17de113420c401b80260d4400d80cb0b6e13cc01a80a900c63bca00dc01b002600d469985b709e616dc0fb806480e711b4056406580b601d4032813f1831006e009803506a20994039801b0656025c065c1831895025e03080a880370c3c00d809681531b6c1a88183178101ce699803500e5025e2db86030b2618d42ea86d708fa0d0c02b83c70d3219c41cb820680e701cc13240758db63082039c05d04e21b6c60f403586a2129401a8cad1de616dc03281f71e0d01960248efb09ca09e201ac04903e60cac1428d3306a212946568ef303e600d403287891e0101961a8858f069e3c3201ac351094a057c01a88d11dfd00d61a88133066e163c1a780cb02d622240ba8d90802716dc009803500e201946918c0b1bba01844aa841880cb12ec00985b704e20a1c6978c1b00a237a201ac0351da1011e11a80ae806b004c2db865d006a09c402380651dde2dd45bb8d2d1832329c23580ad00d20cb420c4065806a004c2db807500e60194034814300d216dc60d8c2108d617843b388c906c6140460e40738b6e004c01a807300eb34bc5e88c4b023601a420c40738b6e018c0328069096e008460f4065824632a2023c27104ca011c6968c1900a3018436d404784e20194023805117a234d462584b507860f241f48d3080a316dc6568069183e0084085875c808f181c0238c4b0a6a0c22023c3570b6e098403484b7004a00840088be302aa308a01ac013006a011c6968c1904fe0dba023c049079609c409a834b00e6118c23580471a5e306c4e28ef8806b099401a82691a5900d630182710696118c09a805d044a3c1c0238efe802716dc028801309760a9465482871939004e768803500a2058c144804904e216dc03a801300d214c42528b2d08261fb41078eef1a5a11ac2f0841900c208643f787670e161b447e5836301f202a41e1814d0fd2025c0f787ea841f3bec272821880eb329c654846b09ca083c03a8caa85130cac1428caf1dfa1214252846b0fdd058e1ab828c80a301440b18ed10b6e3bec143c07109b5058e028803500e6058c02482711d963b3427280750f123b3a0b1c04902c63bbc23582711eba29e43858ef10e8a20ac290416384e20d2c231846b008e1e2477c407386563b4c77a8efd08d60d2c024405182c63b4403984bb04ca1444143805104de3bcc25d8603044a0d2c231845f008e13641ea8d8d084e3c0a143c0730a22180c69682710696089423180471a61014625d82651de609c41e5807304b612ec1ab807300a20fdc490422591ee08920b1cf07006b16dc3038285006a0a1c03882a502d2058c65486651939058e139864f0f021d9c0b18ddd033237a20b1c607090a0a14139816305f23b320b1c607050a09cc0b142878c0e00d424282871a4634b41f584a5189604d4024428784e600d43038485050e0a24146c4a519590a263f78ed108d63bea143c0350c0e121413982871dde3b2c209846b134a2ddc5ba805b04e6193c35d87810ece00943cf871b06c60f441694287850e012201ac357097609942528261006a348c09a8d2c84c33274653847304e60c2431980b2806b12ec1328511006a0982143c1351da100d618484cd004a0a1c01a8f08850f04d46bd427f80b601746734123994e312c5e0806300421b343b58123195e0124185899708c6011c655402f9a4a303402d8955027e1ccc76e841b005e3b62134c05b1832008436586e90605099625d804884c300cc25d8ef2849f00940118bd080cb00cc031806519cd08ee0188290846700cc7844231983e1e746c7406f89ee01ba117c7bb0bd10856036823f01820ecc3c28215055908b65718c2484530114788419b8336387207fc58905c503de11480f7047e0404014806d01fe1f720c6c18d055903de114823f020200a407b42299c5a1a4c753421984e221ca0a5c355029508562b3818c8293039c0a441e5892a0acc14d81e4841314dc1328aea83db13a40f641f3802e0c3a0f6c61715aa3dc20f3c3530722141420f41a188d60c2a083c061059e139c01083d70da21b3c3c087450e3e041c7ba419b808a38ca057c021015d056611a83ff015d03c60788158832b164c14840c5847e03120c1c01b1f5902062b285470a9e02020bec2db0f563e2420b417b82ce3fc411982b1066a0b520bbc565028105ce14e80cf0fb2234c0f6819c82db16e40388331067a091451540af80b602ba0b0c5410cf213fa021c4a3053a1f640218154825716bc30189f708be058410a85230d89010e021812a82ab180425185da829716c425f41498c02)) (q (ReplayFast.packedGroup 6 0x4665738f4a822300c41f840f18f2a271c189824504ae1012026c2cf09ce013403086cf0df61c7c07841098586070a081c47304ea040a083c09315ba0bd2082c05f0e31040e311826b0d0e1d1443f87c481f713642eb40f99d4a3aa45428e9480d70f3403540f78daa1d9c25840b7803202da077c575027903ae09c8e6081c7139c6fa40e187320da41bc40db8be610f206cc58104de06ec29e40d583761a52065c51104b237d2064c9790bea25642b786a50f89031602f8474817f088c1cd84c5097902e60148c0281670f241e580b2806b0e941a28034816f075c0e2408585da0212037c56500dd005e028801680db01b47cc40b580da0312046c3590119020e0028082815b00840cb40a9806612b2053c4dd002502860198756813f0f3c009409d8066041204cc0f70025025e223805b0ef902560098e12811f159c1fe40798042014a03ac0210a5501ce13a8072808b0a6c0e881e303a5007e030801e806b017c624401f80b631a200bcceb00ba313a009c0171c5a005c70f8033002e007c0098029054a10240828e248027004c00b8cff00662fd472081071b71004e00b80131c9d007e00b8013003e31f47278db90066390405c8715018e118c7258e250b26268a00fc0170026007c0228e4f19fe04745fa401f802e38dc67f8bf5006a31f200bc01f002e3a9a024c0cf053a0672015c71f0e8600aa01ec3510305005e00f8d33007a004c00f80171de63c2c02482cf0b4a363c02bc4271e1100f600b801f007a3bcc77d806309c637b440a82cf00f100f6009801f1e15006e01086d10216108200bc075002e007c00d85fd007a08ec152403d84e2307c01083a700ad006e00f8017003600f477d40758026007c00b8ded012a01d400d85991df60b7478440759e160b3c030809509ce006c03a8f590cca1d041178ece80eb3b4c09c82a500e9006e2dc801b07e9010e11a83ff015d005e00f8cad002e007c02d827100ae00940388355011e004477d8d8f00863c22047c05b00ae009429740578da23d243a28656802f007c00b803d8b720a1c7684017803e005c60f8cad00b60dba00bc013003e005c01e808f195a084c2dc80b1006205741e182710b923c2402b83ba811f3bfc01ec07102a1007e01e801f1a3901360308486807b00f400f809c807b007c047803d003e013408e8eb0809b00a4603403d813a0134204803d01b20a9201ec4090066301c74d8509007a1f346ba404d8132025c64c813900e216e4019805b0a12221c36a80251aea01347624099812e028474d4097980e00d464c408f80263b1c00fc013003e025c0478d3c812f00cc04b8c471a8500ae7b3802a812f3544694807f1a8e1024629821300e2174c08481e717b216e445b87310e86353c02b8d4d04e610bc677402b859e139c7d4809704d9007e0158033045200ac00f8c47013100ee010803a8133023c76d409781f6056a01dc05b007500ae00f8033002616e40388101021208f4203802b012e3cac77081050a5a2d6c65d8cf704e237e40c78169059e057c0d487ff1112027c1504097988e378c03086bb1dd600941088d80805700ac06d80331dc23ca40ec82110e5a366c37480e0806b0084054402b82220dbc0308c471bc5007e01580350052007a015c013012e0284104802b0812029c04c40a98202056408440a7804233042bb810102120324366823507fe155204cc209186a00ae1a985b10b1e0f8c04c802b0b86103a04bc013012e028600b8301006202c204bc409012e02842dc80a700c231ca053c409027e331402b8cc2814310245e3409780b60dbc04b85b900ae30ea04bcc3d1872064c1678bf081230bbc394407585e601d203cc7210ede1b440ad80a712d901ae1e58ece80cb00841f6403b819202fa00fc08f1855004e00f801305663b1200fc0131d4e004c01d801e80a701842d6401f9a3a00cc75b801f0092018401480790916014c0108c0680a71b543c0874d1d61007e68e8065003e0a9467b80530212100408083b50b6e025a029c05300d5007e1da81011f6201ac0808237047a02c434880a30a62007a032c0651d8901ae09b8d7480cb040411b83b500e222e42cc82e703ca02b201dc0131a3a027401d80291d8a05cc2ac804900c21b5436e8eb0807713b40488ec4803700c400589c307ca03bc1df40138026006c0078031133e3c22017c05b00c231b200dc00f0062267c005801b0066001c31b8eea803700c4007899f00763c742e9810909da0e3c2824013802638b467f801b006600bc0cd80291c4a38dc5fa806300421b5454e87810ece3924372841b1c9500be03883b5020202c46dc8fb1047a08dc0948d6304221a4435a80a30a620b9c054801e803733fc019801b033600a4726801b0b6e07dc0b98e371c960c845fa80eb1ac5006e2db81f7006601c42e9810903ce36e47208e4b064201cc5fa40138026006c080810900e21004017840900fe13b40f3838f01220e0424b86bf1fe2271c164827104d61cf439580d503b630ea017c013003602c401781090202019400f8b5b016a02846a74065820208dc038853100d607946a7402f8026006c67b8109020200bc1528b5b016a019408c80a18bfe26c445c823909e21664168869915f101960848101054a2d6c05a80650b3222e405040b5820208dc11e8071076a0b9c0518fc1072a02b618283728153) (ReplayFast.packedGroup 6 0x942ac8beb17762f7c0638be480a302ac510878700a102ae08082350b7201c412683ff0c4204dc09480af1bf211a45f9408f86ba007c510407d87fa03d2021c5b9027e013404d800104a201c40a8830d00fa087c165808f064a028c02180530e4a074414d8295057618140548f6f0c55010e2dc80010066010a047c30d011e0742029c0710b72014a047c28f098d01f600080710b721a542f781c2809b01341aa85b900023e840a78181021e3c22026c04d029e060408780710b7203f400e809b000209440a8835500ca15941d08f09003a05bc03e4079921e02ac41240658ef607d2026c14f0302043c2dc800100870d54017c13b1e1100ae02185b9000209440388151061a00ac126810107fe08d40178c13004202bc6488ca1194a0134635402b813616e4000825100e200ac09f805382fa05841fd87050a36023a015c5b900020d547d08ed48003165c02e830d000200ac017c08503be0cec0e8829b1dd500ae000805d0ffa165c017802b1a4600cc022402b800201c402a8597182600042cb802b008700cc768402b8002165c6f1805d0002165c74d859700623b44030802100e216e4126810107e20ffc11a8129015e1b3c6508c5b00563292017c0710b7217bc06a40018b220174000850d0b2a01c402a80330ffa00c46f68d3300663a9c0198c1f006601c42dc83d70f823c247838eff1e1603ec15c400180e2017402a87fd0b2216540008d4d008600bc6ff8c3707ae0a4a017c05d0b2a1ff46a6807100aa00bc61c804787160bf2017c59500620fc466140018b220004023802f1df1011e000807100ba01543fe85910b7211a4443879b0e8e0ffc02980d9008a04440808cc1008e30d2029cea51ba6301403c8d1a80030004021cefb005f01c402e80550ffa00c42dc824d02020fc46198cbb0086350a000c07100ba01543fe80310b720d542348111005e00440de81bf036e16744e3804503a21bd4386874705920a2c1368dd51932301c02983d302be0002017c11108d201c402e80550ffa16e42ce87471d4e03640a3804517de00bc03241478e8e01543fe80d9008a01840328c1e80bb39a42cb8e6100ba27b40a3819a80bb00c424689ed1a1a00cc2ca8e8900ba00845ff419b8442059a02ec0710b7201740f48e7a83332fe438c8bbc832f20cc3058830832b0cc418d828082a713140e24145828a241c4578153116506460198e68829b161412a8098808b004c6a78d3304220114098c14d1a86004c2ca8d4d007211a439c87470262016403885ad030e008c2b9418799b228e466a4131802600c42c28581002206dc0de8d1d03a204c4103414d8026165c6944045861a011410f895c81532e547cf80a882971bfc3f98380807f10d462540399a6605340c88d4d0066106c01f81870026251c01c868d02d101063588bb7082a159422d8b94807f350c00481951aa2004c00c8c531a3a0534009801d0012065469981911a9a00646a78211029600d401f804119a9061e10480130b6604fc0c38626832b064443b8d4c829b05340094191802616440c88005061a064e11185b3040e081406f817303d5064669981910026181c1048192830f061c53585470aca2e520c9c591044616cc32641918b5e0d4c00985911f42353a01ac033006a349a0c3c50b06fd00d66958bcf1a4a33442718035032106167fd8012813f027c1414183849e334a0bdc0331a6505d60f0888c82e7077c7df81c282db0c340ab8168808301046fa4169861a0c1c4b8869a82c708fc4ee415d84a20262097c1870131049e13683488213049c0978f85057e042205ec2430179056e0108d2c81fb15d42b3838301f902de00c8595128e09dc05b415183c201542c68015038e027c15a823f039904fe18682230b221e544e380df03d6077c0e1827b0191037e2c8822312b61f12042c30d02ae0aa2037c30d00e20d5400e8179029e0f6c1f0801102a2037c037808505da0aa2042c35500e2007400881810a1a0ccc0ef89470afa1f9c15a82bf01d204b430e822b027d01be186808500de08fc17081df0cbe07320a8c1e102a216343f3823f056a28d20acc1b302af0b441ef4155861a00540f0857d02a2002c0068069013e029c7e981d1047a07c40fd80a312ba0bdc1cf86830fb219820a8c0550b1a089c04f40f381e6117a077c7af1f3a03bc29d414d8b22095201cc01d128e068c01c879104fa07720a1c1ef007206ac3c8413f8ac613dc45140f58d860efa061c0c3034a0262069c8e9105e1f8c10a40c39cb201fe09f8e69006603d42bd8e7b06ca3a2403f8e7100522ffc0618e610a4a3a340698dc8818715ec74480331cf611a4061407f806639ec03f86651cc103d609f8e6900660d4c73d8e83028639c40148bff04e2054474685b7133e053473081f71d1211b433b819f0e661cc41648f690f1603d20a8c34d0ec60b3c6e4414d91be1d843b589971b91050e73480331cf604fc0d280710b7227b40b68d0d08321d947b481991cc2050c0a68e8917fe01cc6e4414d93da01c44d883a909da05ea0a1c5f9032904fe0d280991d15017602e8ce300b6319a02ec05d055d04de2358b8481c7138c071413583720612099c1051919048e00c8595044201a4049896304fa2afc131875e810f12fc043800d017d021610f8084820f01a400c8106823b08842158791067e2afa08dc4690209))) (q (q (ReplayFast.packedGroup 6 0x74c0e781b104060b2414587fd001e056c367874304da3a8203cc1890d9e01e43a18126808f011c65340919e1230ec7758cc500ff0084259406d81fe01ba02fc3f701ba0e7406d405980fa3c2202ac0990015003e005809900b2002c000830d00da017c2c087fd00aa003c01e80cb04420064048869480bf016402f82210032258c262801080bf002c02c807f0b1a0004065823f01fe01bc47481af04021cdc1888215053a3c7402f8cc480ff002c00081df15ba23a4065406d80b2002c00085b701360ccc0ef800f12c605440658163047e073414a80c104be159c218818c801f002c19d830d00b200043fe80550196088400c87290aa21d7a005c0c31c2639a40d280c50016003c0d280c5001600740368d0d000201fc0148bfe80ff0004738802101aa0f0c076807f1d0503562af8dc8818b064473d4081859e07b2003c007010102f60038108816f001c0c240b5800e03ca036c00700d9012600380488163001c09540ab800e1292050c00704b502760038674812f001c3244095800e0f62046c0070555009e00380268117001c4674085800e1be203ac007099d01c6003824080df001c1bb4065800e1172015c00708bd005e00384608023001c00840018056000400b8e7a80bb001c2fe84770c5a132422e401780560644000c0170b7200040298efb002f16e404c80330fa2005c6a1400180020262015c02b00b901860d7821f064a028a01cc44f1e1100ae0038099061a01c42dc8355000205740a8802b06ee058c11f81af043e0c940e680a3052a091c060840301c900ae04c80171a66001c04c80710b720d547fd87d107e202c400e8061002e00e46948bd918a60874235802b13d5018e19d82950419018604c85b90fa2005c677405d800e017405881a5003a002c734405d8186384a02dc0070189014e1ab802e8027055400940518b66037a026c21b00a500f60d9809880630ccc0ca402d822a1952015c6f5034d003e003803c80173984005800f1c2600ac00383531522019c2358031078602343e284530d0e0b244538c8f005a31fc0818e888063099c633400f8016003c709402b93da39c2007c00700da088c0dc800f13da39c4003806d037a088c1a98a9108d600ac0828c88805711ac1a98323020a3e44647400f800e0d4c548858713da39c41fb800f1d122d842358132801f0234019860708d2121408d899d04ea31fa005c09500160884686820b0446003c003848d1a1a00ac5fe8bbd08d6297c5f6402b8042322c02d824b0daa16a2007ce710052018c046800f0042092c5318c88801f022c5de400b812a3434005800f005639c401081a11b9100ae1a9816700ba18a4078400f801e39c4003848d17fd003e6868063074a00a423581988017001c04a835300d23ffa003c02b018606440198e2d1e12001c018800f00160c344cf8053038a0724573807d066209f41758201040e072c2c38a89022a1524197402b916a00aa025c1ad03a20b640e7402b80c2012c01580e71cf5012e025802b1cb1012e01580511c2600ac025804d00ca05940148123023901960158dc9009a00ac0328e7100a2012c014806f0062001c29584e517fe0084686800b017e01d404287690eda1bb47b3874d1376122c231837d06f217c41e18aab07f2149c2948c8b02be3dcc47a85bf11e1021630f807f879a322a03ac0070056002c028806f017e3a0a037c02b1c25019601580511c260134032820b02f10196032802b191600ac0288e13009a00c40a783c31ee61bc438f81211d1622e4746406580563722028c02b00fd013601580ea809700ac734404388da1772015c08500c202640288043042204bc174838503aa0134032804b0132353c0158017187600c40038021007614ac659406581ce1aba021c52f00c20214032805100860264015800700623c247798c1f0fc601d469940658016001c0738099017e00c4007899f0b6e089c04b809b00de0ccc0ef8947052a038435a857d039a050c51940519bda0214030809905d2013467780e70132002c17481df01363814026804b0056084400b8df5019637e402887168097026401580310096041a026c099005600c411f87370af2047c0ee80b501260bac4544043813201342dc810d0016039c04c85b901fa05e410f802b0086053c1868b29030200c400382d5062a0ccc5a680bd025a05dc032409b861a16dc0ac40978b6e00c4003800b0392071c12e81df02b102160308085012e3a541088e9c812f0184073808502723a8c1088eba810b021404e81390a5d0216030878f1da1012e02580b680fb0c341e0404380860262030c0e90066363a029c21f0781010e018800b07ca010c2d5401f803e060a021c50706e100ae0188254802f000400b80850056088c0b9402b802e1434000808503be0cec19983550b723e84128807102a2013401580430e4a0934080840703a213040b9866303de0a54054856d168a136402880ab1e52025c6624051804230ea021c01700020d542dc8fa11e11007e04d824f00422f8a00bc3550b72000400b8033005d005e03885b90086077c0d982c9027e00041288151009a00ac04d835500a609340808401080e028434681ef0396063c084807d0ada02a45ca816f091602bc055805107860b6c26c801f002e37e436781290e3e3dc462e401f89be018402d801f103631d2057c09b0042) (ReplayFast.packedGroup 6 0x2c015809b000e00cc00181cb001200f42c3802d04923c22004c003000e00cc004801703fa00ba001c02100aa007401a800b006e0cc401c8005000e00cc00a8019001e000410082c903a60a2c7848149042a000a01bc039005600140058055061a028c11e82010622083201ac039006e00d201cc02b001601541868060806f00ac0058055061a2e1c13e869a806b001c2fe8055000a002c0158033002a007400c8017061a003c00081c3073a00dc03a814900fa0cc401a820103a608540bd82c9051618ec06e8413003e023436884d90e8a37b403c826d07562f8201ac0550016001c2fe802b006a00dc03a807d002e01740e180210066005400e8019061a000411f81fd0396017c01c80bb0d3e028417f4039812a126c23c40378056015400b8007001600840028035038617f404d85bb202e022c0bf83310402072c1248232806b001c2fe8055000a002c015809b0042002400b830d007a05bc03a8135040a07ac1db90168057002c003803300aa0cec02c4021800e002c0028055003a005c18685b304460144102820703d60bc40ef807d038609ec2f280b10041001e005800500aa005c1868193000d008602a82230b66002c00b830d0191001e015803f007200dc003800b00aa005400e8019001e00047688eeb042200d4010804310aa1c1a01fc0070016015400a801d0032034c7754039800e015400e80011db500de0038055002a0074609400780aa00540038c3b000e015400a8009002e00044cf8c2b186a30cc1918c3c800f001c015c00b002e00244cf8055000a026c2db8f0905c6018c01f40078016001402a801500320004003823f0056073c0e981af04020c4410a87e31e523c740338cc48057002c02a8007002a007400c800f000200ac01b87e31e5100de01b80f71de601ac65440378046362a015c0370046363c015800a806f003c36a876704a500ae3f18f08800f003c01586d5000e1d9c1298efa800f001c007802b0daa1e0402a8015003a000402084d1091600dc00780550032000401c804380aa005400e8001008213442458df9022e366a01fc055002a0074000803b808215d40544007801e00ac0058055002a006400080070d5e3bea01ccd39093a1f4a003c6d50ece1e040c5846b088a122c003803900763bc45208ca68077138c4648f04807334dc698803f1a59001e3bf84d1000e1052015c00f00020084011802b007205c4005403999ae11ac0c3402b804234bc0ad8d37064634c2014c5f9002e01542d980868037005c02a800b029a02ac0388175159a027a00bc58500161ff400b80b70036011402a80110032165c000802918763bac662807f1e3900a600587fd00aa161400b8011036e074400d8597016e000402084d1024a122c022828b0b0206f410382c900321654007807d052e084406b80291bea044c6ca402980ee00ec609401b8016005c02a8585002206dc0e8828b0b0206f410382c90ffa02dc2c885950b2e003c0008f090fb2000e00f86cf00061d0c7a6826d01f23a8200bc0550b2a002c3fe8581061a00040028069003608f40f880910052005c05381e10026022416380cd1e12160c3ec8643056e04f200bc00b0ffa34cc02a859700d200042c8801718323b2c0238ef0802f01a402a859700160c3411e80a303f607c401580171da100ae00587fd00aa16542c183391f62152c2b28038802f02cc000800b00aa0c343fe85910b2e017c2c1800f002e13643c683af08c61da43b88f4d06be257c4f4802b0086019429f80bb09260d1a021c4fd0a7e023a015c0b309b20ebc3b48f4d0eda1d0c3c684630b0615b428f851d02820bfc137802b0092023a015c35f12be02d4116842f1d4d005e05980550b2e002c3fe85950b06003c00b80430ada0504024802b0a462be47858ea71bda020465640498ada158c25580490951005e2c18017011f3bec784846b012e08c2021c58309161b1401587c71df500a60058055000a006c0f88091047a07ec03487fd0b2e0c3400780010052010c02080450ace023c0c780768123077c7df81c0811f304c01080331dc22ebc6f14077806602cc3e98a05004201dc04e829d187501de5f2826717bd0116019800b0ffa01540228d4f036a1f6409840439bea165c2ca8033090a16441fb802901ba1ac4020816b0ace063c27e814500862f0c6168c0d08e601da021cdf50066165c0d280431d2e1bdc69280731dad010e2cb80290082134424586b102d616540198df5090a16441fb8043011e070402281df0396027408b8d94811f09bc0da81d1051625240108d3c808732541ae8076803701a402a800b0ffa165c2c0830d001e00044048fd3039e074c0ea81b1036a0a2c10182c902ae006c0198045008637d404780210d9e1b2c3a186e904da32540568e96811f00cc5e180b9181a30c40638c268087160402a800b061a20240e981cf0362080c00d80330b2a055c3fe81b5008a0b2414580690b2e3f4c2c8800f000200ec02180b30fa602bc06780908087305c60a8c1110aa010c607403b80660084085874504da00ec42a87071d3100ee059808e8037160402a800b061a20240e981cf0362080c0ab82c9051606d40ea80690b2e3f4c3fe80010132030400d874504da345c64983490075006e00d817b008903066058bef178207b4612409980aa002c7e980011832000402a85810016)) (q (ReplayFast.packedGroup 5 0x4bc1c280330daa252c221401b825e0e1401987811e52005622380e3129630fa009c0550006002c00289470022005c186800f039209bc13e80a3047a004c0e9828b002a36a4011802517b90066019803a802b25247624013801601541868003000a251c00b81c904fa013a003c0550006002c00289470022005c186800f000216cc11180bf00a20e6c0418169005205b430486870d3a189430a81dd04de0b2422083150e4a02f400f86d10f7e006400380130029006603284af0109005637d8eaa8027038c33340078df63aea002c00300aa00440038005017d0046001806d0015001e0038001002603440088f2b1bf23c4400b80550036041c003800b061a037400184e91e5201f402681c905d63adc20582cf1045004600b80550036041c00e80130002004478f8c3d198e38141728f32802300040108f1b00aa004400b800b159a041c01080190039004600b8055001600440ba8093005500460018017001601541868027002200b405181dd002900b6199828280570154005807d0042007400080191e39008600e8013000e000c02a800b002e0c3400080d10042024c0ba81c9038e037410f86a303ba00c4000800300aa002c00b81c9009a071c10f81dd1e3a08f40ef865501c61f5400080e3001e065c05286b68043004c13780210006009c008806904de0004071846d0d5a37f44478cc0804f000c00b80550016012c0a940218002038c6fa800108da1c5421486d2803b004c00580550006001c00b80011a9a353c02682550392041c1378d431a7a3544271801d18a2223c676401d88da1ab2009c00700aa002c00b80010b6e089c009800d133e3c746a78ec51e52006461d80731c0500667978c3919860b94700400d8006005c02a800b001a026c0ef8fbf038d001e0018357002200cc00b8019000d002614a82990145001e0058001000e109c11940078006005c004801d0b0e009c231800b06ae00440ff81d3051601543c8826f00de006c0348033001e000400f86cf0e1200cc0038ded1eba326200ec0170066014a004c00300aa0d5c0088033002e00240e4801983f2014a004c00306ae004400b8055001600240ef801595ce0ad40f881cc801309bc001805500160d5c008806f00d2005c007800105060cc410f8acd15660bac00a828b0396080c2c38008802b002c1ab8033002e3c24300899f049200b40e940078066252402b801e800b000c00b800b00aa0c3411180510232020a001c017001601540078001000a006400e8015000e00ac01c8037000623a40e1826f05d600f42c381d1051600260198f090292007c4a48c991de6016c7684003806e0cc401a8055000a) (q (ReplayFast.packedGroup 2 0x7c400481cc800f0014001801700aa002c03e804d0845000602a8003001600144a3830d0026087c051823d1766000c0058055000a251c1868013043e028c11e883900aa000c0058005128e0c34009821f0022001c00780011e12052c00c804b064e18ac2318da9025e0e1400d801d002a3d9c4f18c3a803b) (ReplayFast.packedGroup 1 0x2a8005000e000c000800d09e9000e02a8003001600144a38011002e0c340a680ab03c22b3403d80b701de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31480 : (runProg 6 (evenMask 217) (s31480,get4 s31480 0) p31480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31480 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4757,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5801,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2004,(R (R Z6816 u19 19) u59 59),Z2004,Z2004⟩,⟨(R u113 Z2933 113),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z270 u2 2),Z5056,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1355 u89 89),Z6070,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2184 u74 74),(R Z6961 u19 19),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3155,(R Z7617 u19 19),Z3155,Z3155⟩⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨(R u32 Z1573 32),(R Z6340 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2345 u77 77),Z7092,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3395,(R Z7788 u35 35),Z3395,Z3395⟩⟩,⟨⟨Z741,Z5511,Z741,Z741⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6594 u35 35) u59 59),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2507 113),(R (R Z7358 u55 55) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1127 85),Z5852,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),(R Z6853 u35 35),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2989,Z7523,Z2989,Z2989⟩⟩,⟨⟨Z308,Z5072,Z308,Z308⟩,⟨(R Z1408 u89 89),(R Z6118 u19 19),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2230,Z6994,Z2230,Z2230⟩,⟨Z3205,(R (R Z7697 u35 35) u89 89),Z3205,Z3205⟩⟩,⟨⟨Z551,Z5259,Z551,Z551⟩,⟨(R u96 Z1607 96),Z6392,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R (R Z7126 u59 59) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3447,(R Z7817 u59 59),Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5622,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1869 u116 116),(R (R Z6676 u55 55) u119 119),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R u51 Z2636 51) 52),(R (R Z7388 u55 55) u119 119),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,Z3842⟩⟩,⟨⟨⟨Z180,Z4908,Z180,Z180⟩,⟨(R u85 Z1188 85),Z5951,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2084,(R Z6886 u77 77),Z2084,Z2084⟩,⟨Z3044,(R (R Z7548 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R Z349 u67 67),Z5117,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1452 96),Z6166,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R (R Z7027 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7724 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),Z5304,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1651 96),(R (R (R Z6436 u19 19) u55 55) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z7153,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3557⟩,⟨⟨(R Z930 u81 81),Z5707,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1923,(R Z6722 u35 35),Z1923,Z1923⟩,⟨Z2750,(R (R Z7413 u19 19) u77 77),Z2750,Z2750⟩,Z3872⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4969,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1242 96),Z6026,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2135,(R (R Z6928 u55 55) u119 119),Z2135,Z2135⟩,⟨Z3109,(R (R (R Z7593 u19 19) u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z403,Z5152,Z403,Z403⟩,⟨(R u32 Z1531 32),(R (R Z6298 u19 19) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,(R Z7068 u77 77),Z2310,Z2310⟩,⟨Z3339,(R (R Z7750 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u10 Z677 10),Z5414,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6544,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7315,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3635⟩,⟨⟨Z1018,Z5750,Z1018,Z1018⟩,⟨Z1955,(R Z6768 u89 89),Z1955,Z1955⟩,⟨Z2780,(R Z7446 u77 77),Z2780,Z2780⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5811,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2016,(R Z6836 u89 89),Z2016,Z2016⟩,⟨Z2958,(R (R Z7488 u59 59) u77 77),Z2958,Z2958⟩⟩,⟨⟨Z289,Z5060,Z289,Z289⟩,⟨(R Z1359 u74 74),Z6084,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R Z6966 u19 19),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3163,(R (R (R Z7627 u19 19) u55 55) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z530,Z5213,Z530,Z530⟩,⟨(R u32 Z1578 32),(R Z6348 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R Z7099 u19 19),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3417,(R (R (R (R Z7792 u35 35) u55 55) u59 59) u119 119),Z3417,Z3417⟩⟩,⟨⟨(R Z771 u77 77),Z5578,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u52 Z1832 52),Z6618,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2516 113),(R Z7362 u35 35),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩⟩,⟨⟨⟨Z141,Z4862,Z141,Z141⟩,⟨(R u85 Z1131 85),Z5863,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2050 48),Z6858,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2994,(R Z7532 u35 35),Z2994,Z2994⟩⟩,⟨⟨Z319,Z5083,Z319,Z319⟩,⟨(R u32 Z1420 32),Z6130,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,(R Z7002 u35 35),Z2236,Z2236⟩,⟨Z3210,(R (R Z7702 u35 35) u89 89),Z3210,Z3210⟩⟩,⟨⟨(R Z560 u67 67),Z5263,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1629 32),Z6400,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R (R (R Z7828 u55 55) u59 59) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5633,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1880,(R (R Z6692 u55 55) u119 119),Z1880,Z1880⟩,⟨(R u52 Z2646 52),(R (R (R Z7393 u55 55) u59 59) u119 119),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3854⟩⟩,⟨⟨⟨Z185,Z4915,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5966,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6891,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),(R (R Z7557 u55 55) u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z354,Z5126,Z354,Z354⟩,⟨Z1466,(R Z6244 u19 19),Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R Z7034 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R (R Z7730 u59 59) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z626,Z5312,Z626,Z626⟩,⟨(R u96 Z1655 96),(R Z6446 u19 19),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z7164,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3572⟩,⟨⟨(R Z934 u81 81),Z5720,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1930,Z6732,Z1930,Z1930⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R (R Z7419 u19 19) u55 55) u77 77) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4986,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6038,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R (R Z6935 u77 77) u89 89),Z2144,Z2144⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R (R Z7601 u19 19) u35 35) u55 55) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z5164,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u32 Z1535 32),(R Z6310 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R Z7074 u77 77),Z2315,Z2315⟩,⟨Z3352,(R (R Z7763 u55 55) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5455,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1751,Z6558,Z1751,Z1751⟩,⟨(R u112 Z2475 112),(R (R Z7321 u19 19) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3661⟩,⟨⟨(R Z1037 u116 116),Z5759,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1959,(R Z6777 u59 59),Z1959,Z1959⟩,⟨Z2784,(R (R Z7454 u35 35) u77 77),Z2784,Z2784⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4773,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1113,Z5815,Z1113,Z1113⟩,⟨Z2025,Z6843,Z2025,Z2025⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7496 u19 19),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z295,Z5064,Z295,Z295⟩,⟨(R Z1381 u19 19),Z6092,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2218,(R Z6982 u89 89),Z2218,Z2218⟩,⟨Z3182,(R Z7631 u19 19),Z3182,Z3182⟩⟩,⟨⟨(R Z536 u9 9),Z5230,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1599 96),Z6362,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R (R Z7105 u19 19) u59 59),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R (R Z7799 u55 55) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z775,Z5586,Z775,Z775⟩,⟨Z1848,Z6636,Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R (R Z7368 u35 35) u59 59),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩,⟨⟨⟨Z150,Z4895,Z150,Z150⟩,⟨Z1139,Z5867,Z1139,Z1139⟩,⟨(R u112 Z2065 112),Z6862,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2998,(R (R Z7537 u35 35) u59 59),Z2998,Z2998⟩⟩,⟨⟨Z326,Z5095,Z326,Z326⟩,⟨(R u32 Z1431 32),Z6142,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R (R Z7007 u35 35) u59 59),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3236 u55 55) u59 59),(R (R (R Z7708 u55 55) u89 89) u119 119),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z565,Z5267,Z565,Z565⟩,⟨(R u96 Z1643 96),(R Z6412 u19 19),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z7140 u35 35),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R (R (R Z7844 u55 55) u59 59) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z922,Z5644,Z922,Z922⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6700 u55 55) u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R (R Z7398 u19 19) u77 77),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4927,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1219 32),(R Z5978 u19 19),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,Z6896,Z2121,Z2121⟩,⟨Z3081,(R (R Z7578 u19 19) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z374,Z5138,Z374,Z374⟩,⟨(R u85 Z1501 85),Z6268,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2281 112),Z7058,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,(R (R (R Z7737 u35 35) u55 55) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z633,Z5368,Z633,Z633⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6502 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2437 112),(R (R Z7169 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3615⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5733,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1942,(R Z6739 u35 35),Z1942,Z1942⟩,⟨Z2769,(R (R Z7436 u77 77) u89 89),Z2769,Z2769⟩,Z3880⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5002,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u10 Z1315 10),Z6046,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u10 Z2154 10),(R Z6939 u77 77),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3141,(R (R (R Z7608 u19 19) u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R u10 Z478 10),Z5183,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1549 96),(R Z6320 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R Z7079 u77 77),Z2329,Z2329⟩,⟨Z3376,(R Z7771 u35 35),Z3376,Z3376⟩⟩,⟨⟨(R Z723 u74 74),Z5478,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1759,Z6566,Z1759,Z1759⟩,⟨(R u112 Z2479 112),(R Z7343 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3670⟩,⟨⟨(R u85 Z1071 85),Z5784,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1968,(R (R (R Z6789 u55 55) u77 77) u119 119),Z1968,Z1968⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R (R Z7459 u35 35) u59 59) u77 77),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5844,Z1121,Z1121⟩,⟨(R Z2029 u119 119),(R Z6848 u35 35),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2984,(R Z7500 u19 19),Z2984,Z2984⟩⟩,⟨⟨Z299,Z5068,Z299,Z299⟩,⟨Z1403,Z6106,Z1403,Z1403⟩,⟨Z2226,(R (R (R Z6988 u55 55) u89 89) u119 119),Z2226,Z2226⟩,⟨Z3191,(R Z7690 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z542,Z5242,Z542,Z542⟩,⟨(R u96 Z1603 96),Z6374,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z7120 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,Z7809,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5613,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1865 u116 116),Z6644,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2574 u116 116),(R Z7375 u59 59),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨Z161,Z4902,Z161,Z161⟩,⟨(R u85 Z1177 85),Z5871,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),(R (R Z6878 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,Z7543,Z3032,Z3032⟩⟩,⟨⟨Z342,Z5104,Z342,Z342⟩,⟨(R u96 Z1445 96),(R (R Z6155 u55 55) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z7017,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7715 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z612 u74 74),Z5293,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6422 u19 19),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z7145,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3533⟩,⟨⟨Z926,Z5658,Z926,Z926⟩,⟨Z1918,(R Z6712 u59 59),Z1918,Z1918⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R (R Z7407 u55 55) u77 77) u119 119),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3868⟩⟩,⟨⟨⟨Z194,Z4942,Z194,Z194⟩,⟨(R u96 Z1235 96),Z6002,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2130,(R Z6919 u19 19),Z2130,Z2130⟩,⟨(R Z3103 u116 116),(R (R (R (R Z7584 u19 19) u55 55) u89 89) u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z380,Z5144,Z380,Z380⟩,⟨(R u32 Z1521 32),(R Z6288 u59 59),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z7063,Z2295,Z2295⟩,⟨Z3331,Z7743,Z3331,Z3331⟩⟩,⟨⟨(R Z643 u9 9),Z5389,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1712,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z7306 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3619⟩,⟨⟨(R u52 Z1004 52),Z5745,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1950,(R (R Z6744 u55 55) u119 119),Z1950,Z1950⟩,⟨Z2776,(R (R (R Z7442 u59 59) u77 77) u89 89),Z2776,Z2776⟩,Z3885⟩⟩,⟨⟨⟨Z262,Z5016,Z262,Z262⟩,⟨(R u10 Z1327 10),(R Z6060 u89 89),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2167,(R Z6950 u35 35),Z2167,Z2167⟩,⟨Z3151,(R Z7613 u19 19),Z3151,Z3151⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5189,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1559 96),(R Z6332 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R Z7086 u35 35),Z2338,Z2338⟩,⟨Z3385,(R Z7777 u35 35),Z3385,Z3385⟩⟩,⟨⟨Z737,Z5504,Z737,Z737⟩,⟨Z1763,(R Z6574 u35 35),Z1763,Z1763⟩,⟨(R u112 Z2483 112),(R Z7352 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3697⟩,⟨⟨(R u85 Z1078 85),Z5797,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1974,(R Z6808 u19 19),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R (R (R Z7470 u55 55) u77 77) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z4758,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5807,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z2007,(R Z6831 u89 89),Z2007,Z2007⟩,⟨(R u113 Z2936 113),(R (R (R (R Z7484 u55 55) u59 59) u77 77) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z272 u2 2),Z5057,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6074,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),(R (R Z6962 u19 19) u35 35),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3156,(R (R (R Z7623 u19 19) u55 55) u119 119),Z3156,Z3156⟩⟩,⟨⟨Z520,Z5198,Z520,Z520⟩,⟨(R u32 Z1574 32),(R (R Z6342 u59 59) u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2346 u77 77),(R Z7093 u59 59),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3397,(R (R Z7789 u35 35) u59 59),Z3397,Z3397⟩⟩,⟨⟨Z742,Z5516,Z742,Z742⟩,⟨(R (R Z1817 u67 67) u115 115),Z6602,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2508 113),Z7359,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1128 85),Z5855,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2044 48),(R (R Z6854 u35 35) u59 59),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2990,Z7524,Z2990,Z2990⟩⟩,⟨⟨Z309,Z5075,Z309,Z309⟩,⟨(R Z1409 u89 89),(R Z6120 u19 19),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2231,(R (R Z6997 u55 55) u119 119),Z2231,Z2231⟩,⟨Z3206,(R (R Z7698 u35 35) u89 89),Z3206,Z3206⟩⟩,⟨⟨Z554,Z5260,Z554,Z554⟩,⟨(R u96 Z1608 96),(R Z6394 u59 59),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R Z7128 u35 35),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3449,(R (R Z7823 u55 55) u119 119),Z3449,Z3449⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5624,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1870 u116 116),(R Z6684 u59 59),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R u51 Z2637 51) 52),Z7389,(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,Z3847⟩⟩,⟨⟨⟨Z181,Z4910,Z181,Z181⟩,⟨Z1191,Z5954,Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),Z6887,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3046 u115 115),Z7549,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z5118,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),(R Z6234 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R (R Z7031 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z620,Z5305,Z620,Z620⟩,⟨(R u96 Z1652 96),(R Z6438 u19 19),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R (R Z7154 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3559⟩,⟨⟨(R Z931 u81 81),Z5712,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1924,Z6723,Z1924,Z1924⟩,⟨Z2754,(R (R (R Z7414 u19 19) u35 35) u77 77),Z2754,Z2754⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4981,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1244 96),Z6028,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z6929,Z2136,Z2136⟩,⟨Z3115,(R Z7596 u19 19),Z3115,Z3115⟩⟩,⟨⟨Z404,Z5156,Z404,Z404⟩,⟨(R u32 Z1532 32),(R (R Z6300 u19 19) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R (R Z7069 u19 19) u77 77),Z2312,Z2312⟩,⟨Z3340,(R Z7752 u59 59),Z3340,Z3340⟩⟩,⟨⟨(R u10 Z678 10),Z5415,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6552,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7316 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3637⟩,⟨⟨Z1021,Z5751,Z1021,Z1021⟩,⟨Z1956,(R Z6770 u35 35),Z1956,Z1956⟩,⟨Z2781,(R (R (R Z7449 u55 55) u77 77) u119 119),Z2781,Z2781⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5812,Z1095,Z1095⟩,⟨Z2018,(R Z6839 u35 35),Z2018,Z2018⟩,⟨Z2959,(R Z7491 u19 19),Z2959,Z2959⟩⟩,⟨⟨Z292,Z5061,Z292,Z292⟩,⟨Z1360,(R (R Z6086 u55 55) u119 119),Z1360,Z1360⟩,⟨Z2189,(R (R (R Z6967 u19 19) u55 55) u119 119),Z2189,Z2189⟩,⟨Z3179,(R (R (R (R Z7628 u19 19) u55 55) u59 59) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z531,Z5217,Z531,Z531⟩,⟨(R u32 Z1580 32),(R Z6350 u19 19),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z7102 u19 19),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3418,(R (R (R Z7793 u35 35) u55 55) u119 119),Z3418,Z3418⟩⟩,⟨⟨(R Z772 u77 77),Z5579,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u52 Z1834 52),(R Z6622 u59 59),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7363 u35 35),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3759⟩⟩,⟨⟨⟨Z146,Z4863,Z146,Z146⟩,⟨Z1133,Z5864,Z1133,Z1133⟩,⟨(R u112 Z2058 112),(R (R Z6859 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2995,(R Z7534 u35 35),Z2995,Z2995⟩⟩,⟨⟨Z320,Z5087,Z320,Z320⟩,⟨(R u32 Z1425 32),Z6132,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,(R Z7004 u35 35),Z2237,Z2237⟩,⟨Z3211,(R (R Z7704 u35 35) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z562 u67 67),Z5264,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1632 32),(R (R Z6406 u19 19) u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),Z7136,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,(R (R Z7829 u55 55) u119 119),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5634,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z6694 u55 55) u59 59) u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u52 Z2647 52),(R (R Z7394 u55 55) u119 119),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3858⟩⟩,⟨⟨⟨Z186,Z4916,Z186,Z186⟩,⟨(R u32 Z1210 32),(R Z5970 u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R Z6892 u35 35),Z2110,Z2110⟩,⟨(R Z3051 u115 115),(R (R Z7561 u55 55) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z356,Z5127,Z356,Z356⟩,⟨Z1476,(R Z6250 u89 89),Z1476,Z1476⟩,⟨(R u112 Z2275 112),(R Z7036 u59 59),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,(R Z7733 u35 35),Z3319,Z3319⟩⟩,⟨⟨Z627,Z5325,Z627,Z627⟩,⟨(R u96 Z1656 96),(R Z6494 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z7166,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3579⟩,⟨⟨Z967,Z5721,Z967,Z967⟩,⟨Z1931,(R Z6733 u77 77),Z1931,Z1931⟩,⟨Z2763,(R (R Z7420 u19 19) u77 77),Z2763,Z2763⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4987,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6040,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u10 Z2145 10),(R Z6936 u77 77),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3132,(R (R Z7602 u19 19) u35 35),Z3132,Z3132⟩⟩,⟨⟨(R u10 Z471 10),Z5167,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1546 96),(R Z6312 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2319,(R Z7075 u77 77),Z2319,Z2319⟩,⟨Z3359,(R (R (R Z7764 u55 55) u59 59) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5459,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1752,Z6560,Z1752,Z1752⟩,⟨(R u112 Z2476 112),(R (R (R Z7328 u19 19) u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3665⟩,⟨⟨(R Z1040 u116 116),Z5760,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1960,Z6778,Z1960,Z1960⟩,⟨Z2785,(R (R Z7456 u35 35) u77 77),Z2785,Z2785⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5816,Z1114,Z1114⟩,⟨(R Z2026 u119 119),(R (R Z6844 u55 55) u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2978,(R (R (R Z7497 u19 19) u55 55) u119 119),Z2978,Z2978⟩⟩,⟨⟨Z296,Z5065,Z296,Z296⟩,⟨(R (R Z1385 u19 19) u59 59),(R Z6094 u59 59),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2219,(R (R Z6983 u35 35) u89 89),Z2219,Z2219⟩,⟨Z3184,(R (R Z7632 u19 19) u59 59),Z3184,Z3184⟩⟩,⟨⟨(R Z538 u9 9),Z5236,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1600 96),Z6364,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R Z7106 u19 19),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,Z7800,Z3432,Z3432⟩⟩,⟨⟨Z777,Z5591,Z777,Z777⟩,⟨Z1851,(R (R Z6638 u55 55) u119 119),Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z7372,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩,⟨⟨⟨Z158,Z4896,Z158,Z158⟩,⟨Z1147,Z5868,Z1147,Z1147⟩,⟨(R u112 Z2067 112),(R (R Z6865 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,Z7539,Z3026,Z3026⟩⟩,⟨⟨Z329,Z5097,Z329,Z329⟩,⟨(R u32 Z1432 32),Z6144,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3261 u119 119),(R Z7709 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u10 Z567 10),Z5269,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1644 96),(R (R Z6414 u19 19) u35 35),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7141 u35 35) u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R (R Z7845 u55 55) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z923,Z5645,Z923,Z923⟩,⟨Z1899,(R Z6704 u59 59),Z1899,Z1899⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7403 u77 77),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4928,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1221 32),(R Z5986 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2122,(R (R Z6897 u55 55) u119 119),Z2122,Z2122⟩,⟨Z3082,(R (R (R Z7579 u19 19) u35 35) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z377,Z5139,Z377,Z377⟩,⟨(R u85 Z1507 85),(R (R Z6278 u55 55) u119 119),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2285 112),(R Z7059 u35 35),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R Z7738 u35 35),Z3326,Z3326⟩⟩,⟨⟨Z634,Z5371,Z634,Z634⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6504 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2456 48),(R Z7170 u59 59),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3616⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5738,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1943,Z6740,Z1943,Z1943⟩,⟨Z2771,(R (R Z7439 u77 77) u89 89),Z2771,Z2771⟩,Z3881⟩⟩,⟨⟨⟨Z247,Z5007,Z247,Z247⟩,⟨Z1316,Z6048,Z1316,Z1316⟩,⟨(R u10 Z2156 10),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3145,(R Z7609 u19 19),Z3145,Z3145⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5184,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1556 96),(R Z6322 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R Z7081 u77 77),Z2332,Z2332⟩,⟨Z3378,(R (R (R Z7772 u35 35) u55 55) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z724,Z5480,Z724,Z724⟩,⟨Z1760,Z6568,Z1760,Z1760⟩,⟨(R u112 Z2480 112),(R Z7348 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3672⟩,⟨⟨(R u85 Z1072 85),Z5785,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1971,(R Z6790 u77 77),Z1971,Z1971⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7463 u77 77),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1122 85),Z5845,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2032 48),(R Z6849 u35 35),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,(R (R Z7513 u35 35) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z300,Z5069,Z300,Z300⟩,⟨Z1404,(R Z6110 u77 77),Z1404,Z1404⟩,⟨Z2227,(R (R Z6990 u59 59) u89 89),Z2227,Z2227⟩,⟨Z3201,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3201,Z3201⟩⟩,⟨⟨Z545,Z5247,Z545,Z545⟩,⟨(R u96 Z1604 96),(R (R Z6386 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R Z7123 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3443,(R (R Z7812 u55 55) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5614,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1866,(R Z6646 u59 59),Z1866,Z1866⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7379 u55 55) u119 119),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,Z3826⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4903,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1180,Z5872,Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R (R (R Z6879 u55 55) u59 59) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,(R Z7544 u59 59),Z3035,Z3035⟩⟩,⟨⟨Z346,Z5105,Z346,Z346⟩,⟨(R u96 Z1446 96),(R (R Z6156 u55 55) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7716 u59 59) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z613 u74 74),Z5294,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1648 96),(R Z6424 u19 19),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z7147,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3534⟩,⟨⟨Z927,Z5700,Z927,Z927⟩,⟨Z1919,Z6715,Z1919,Z1919⟩,⟨Z2734,(R Z7408 u77 77),Z2734,Z2734⟩,Z3869⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4953,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1236 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2131,Z6922,Z2131,Z2131⟩,⟨(R Z3104 u116 116),(R (R Z7585 u19 19) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z398,Z5145,Z398,Z398⟩,⟨(R u32 Z1522 32),Z6290,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2304,(R (R Z7064 u55 55) u119 119),Z2304,Z2304⟩,⟨Z3333,(R (R Z7744 u55 55) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z644 u9 9),Z5410,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6528 u59 59) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z7310,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3620⟩,⟨⟨(R u52 Z1005 52),Z5746,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1951,Z6745,Z1951,Z1951⟩,⟨Z2777,(R (R Z7443 u77 77) u89 89),Z2777,Z2777⟩,Z3886⟩⟩,⟨⟨⟨Z263,Z5022,Z263,Z263⟩,⟨Z1348,Z6062,Z1348,Z1348⟩,⟨Z2168,Z6952,Z2168,Z2168⟩,⟨Z3152,(R (R (R Z7614 u19 19) u55 55) u119 119),Z3152,Z3152⟩⟩,⟨⟨Z512,Z5191,Z512,Z512⟩,⟨(R u96 Z1560 96),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,Z7088,Z2342,Z2342⟩,⟨Z3392,(R (R (R Z7778 u35 35) u55 55) u119 119),Z3392,Z3392⟩⟩,⟨⟨Z738,Z5505,Z738,Z738⟩,⟨Z1796,(R (R (R Z6586 u35 35) u55 55) u119 119),Z1796,Z1796⟩,⟨(R u112 Z2484 112),(R Z7353 u35 35),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨(R u85 Z1082 85),Z5798,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1975,(R Z6811 u19 19),Z1975,Z1975⟩,⟨(R u113 Z2924 113),(R Z7471 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5809,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z2010,(R Z6834 u89 89),Z2010,Z2010⟩,⟨(R Z2942 u89 89),(R (R (R Z7485 u55 55) u77 77) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z276,Z5058,Z276,Z276⟩,⟨(R (R Z1357 u74 74) u89 89),Z6076,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2186 u74 74),(R Z6963 u19 19),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3157,(R Z7624 u19 19),Z3157,Z3157⟩⟩,⟨⟨Z522,Z5203,Z522,Z522⟩,⟨(R u32 Z1575 32),(R (R Z6344 u59 59) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2347 u77 77),(R (R Z7096 u19 19) u89 89),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3399,(R Z7790 u35 35),Z3399,Z3399⟩⟩,⟨⟨Z749,Z5537,Z749,Z749⟩,⟨Z1818,Z6612,Z1818,Z1818⟩,⟨(R u113 Z2509 113),(R Z7360 u59 59),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1129 85),Z5859,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2045 48),(R Z6855 u35 35),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2991,(R (R Z7527 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z310,Z5077,Z310,Z310⟩,⟨Z1411,(R Z6126 u89 89),Z1411,Z1411⟩,⟨Z2232,Z7000,Z2232,Z2232⟩,⟨Z3207,(R (R Z7700 u35 35) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z557,Z5261,Z557,Z557⟩,⟨(R u32 Z1627 32),(R Z6396 u59 59),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),Z7129,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,Z7824,Z3452,Z3452⟩⟩,⟨⟨Z883,Z5625,Z883,Z883⟩,⟨Z1871,Z6688,Z1871,Z1871⟩,⟨(R u52 (R u51 Z2638 51) 52),Z7391,(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,Z3848⟩⟩,⟨⟨⟨Z183,Z4911,Z183,Z183⟩,⟨(R Z1199 u119 119),Z5956,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6888 u19 19),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3047 u115 115),(R Z7550 u59 59),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z5120,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1457 96),Z6238,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7032 u55 55) u59 59) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R (R Z7728 u55 55) u59 59) u89 89) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z621,Z5306,Z621,Z621⟩,⟨(R u96 Z1653 96),(R Z6440 u19 19),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z7155,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3560⟩,⟨⟨(R Z932 u81 81),Z5715,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1925,Z6726,Z1925,Z1925⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7415 u19 19) u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4982,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1245 96),Z6030,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2138,Z6931,Z2138,Z2138⟩,⟨Z3121,(R (R Z7597 u19 19) u35 35),Z3121,Z3121⟩⟩,⟨⟨Z405,Z5158,Z405,Z405⟩,⟨(R u32 Z1533 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R (R Z7071 u77 77) u89 89),Z2313,Z2313⟩,⟨Z3341,Z7753,Z3341,Z3341⟩⟩,⟨⟨(R u10 Z690 10),Z5417,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1749,(R (R Z6554 u55 55) u119 119),Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z7317,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3639⟩,⟨⟨Z1023,Z5752,Z1023,Z1023⟩,⟨Z1957,Z6772,Z1957,Z1957⟩,⟨Z2782,(R (R Z7451 u59 59) u77 77),Z2782,Z2782⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z5813,Z1107,Z1107⟩,⟨Z2021,Z6840,Z2021,Z2021⟩,⟨Z2962,(R (R Z7492 u19 19) u35 35),Z2962,Z2962⟩⟩,⟨⟨Z293,Z5062,Z293,Z293⟩,⟨Z1363,(R (R Z6088 u55 55) u119 119),Z1363,Z1363⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R Z6969 u19 19) u59 59),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3180,(R (R (R Z7629 u19 19) u55 55) u119 119),Z3180,Z3180⟩⟩,⟨⟨Z532,Z5224,Z532,Z532⟩,⟨(R u32 Z1581 32),(R Z6352 u19 19),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7103 u19 19) u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3420,(R (R Z7794 u35 35) u59 59),Z3420,Z3420⟩⟩,⟨⟨(R Z773 u77 77),Z5580,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1845,Z6626,Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R Z7365 u35 35),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩⟩,⟨⟨⟨Z147,Z4869,Z147,Z147⟩,⟨Z1134,Z5865,Z1134,Z1134⟩,⟨(R u112 Z2061 112),Z6860,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2996,(R (R (R Z7535 u35 35) u55 55) u119 119),Z2996,Z2996⟩⟩,⟨⟨Z321,Z5089,Z321,Z321⟩,⟨(R u32 Z1426 32),(R Z6134 u35 35),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,(R (R (R Z7005 u35 35) u55 55) u119 119),Z2238,Z2238⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z7705 u89 89),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R Z563 u67 67),Z5265,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1633 32),(R (R Z6408 u19 19) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2399,(R Z7137 u35 35),Z2399,Z2399⟩,⟨Z3489,(R Z7830 u59 59),Z3489,Z3489⟩⟩,⟨⟨Z920,Z5635,Z920,Z920⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z6696 u55 55) u59 59) u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u52 Z2648 52),(R Z7395 u59 59),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3859⟩⟩,⟨⟨⟨Z187,Z4924,Z187,Z187⟩,⟨(R u32 Z1215 32),(R Z5972 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,Z6893,Z2113,Z2113⟩,⟨Z3052,(R (R (R Z7562 u55 55) u59 59) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z359,Z5128,Z359,Z359⟩,⟨Z1482,(R Z6252 u89 89),Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R Z7055 u19 19),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3321,(R Z7734 u35 35),Z3321,Z3321⟩⟩,⟨⟨Z628,Z5342,Z628,Z628⟩,⟨(R u96 Z1657 96),(R Z6496 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R (R Z7167 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5723,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1934,(R Z6737 u89 89),Z1934,Z1934⟩,⟨Z2764,(R (R (R Z7421 u19 19) u59 59) u77 77),Z2764,Z2764⟩,Z3878⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4989,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6042 u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u10 Z2146 10),(R (R Z6937 u35 35) u77 77),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3133,(R Z7605 u19 19),Z3133,Z3133⟩⟩,⟨⟨(R u10 Z472 10),Z5173,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1547 96),(R (R Z6314 u35 35) u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,(R Z7077 u77 77),Z2326,Z2326⟩,⟨Z3372,(R (R Z7765 u55 55) u119 119),Z3372,Z3372⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5464,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1753,(R Z6562 u59 59),Z1753,Z1753⟩,⟨(R u112 Z2477 112),(R (R Z7330 u19 19) u59 59),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3666⟩,⟨⟨(R Z1041 u116 116),Z5781,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1962,(R (R Z6780 u19 19) u77 77),Z1962,Z1962⟩,⟨Z2786,(R (R (R (R Z7457 u35 35) u55 55) u77 77) u119 119),Z2786,Z2786⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4779,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u21 21),Z5834,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2027 u119 119),Z6845,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2979,(R Z7498 u19 19),Z2979,Z2979⟩⟩,⟨⟨Z297,Z5066,Z297,Z297⟩,⟨Z1394,Z6098,Z1394,Z1394⟩,⟨Z2223,(R Z6984 u89 89),Z2223,Z2223⟩,⟨Z3189,(R (R Z7688 u35 35) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z539,Z5237,Z539,Z539⟩,⟨(R u96 Z1601 96),(R Z6366 u35 35),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R Z7118 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z7801 u59 59),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5601,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,(R (R Z6640 u55 55) u119 119),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z7373 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3810⟩⟩,⟨⟨⟨Z159,Z4897,Z159,Z159⟩,⟨Z1148,Z5869,Z1148,Z1148⟩,⟨(R u112 Z2070 112),(R (R Z6874 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3029,Z7541,Z3029,Z3029⟩⟩,⟨⟨Z330,Z5100,Z330,Z330⟩,⟨(R u96 Z1440 96),Z6150,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z7013,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3262 u119 119),(R Z7711 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u10 Z568 10),Z5278,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1645 96),(R Z6418 u19 19),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z7142 u35 35),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R (R (R Z7849 u55 55) u59 59) u119 119),Z3496,Z3496⟩⟩,⟨⟨Z924,Z5649,Z924,Z924⟩,⟨Z1911,Z6706,Z1911,Z1911⟩,⟨(R u113 Z2724 113),(R Z7404 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4932,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),Z5990,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2125,Z6898,Z2125,Z2125⟩,⟨(R Z3100 u116 116),(R (R Z7580 u19 19) u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z378,Z5141,Z378,Z378⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z6280 u55 55) u119 119),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2286 112),Z7060,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3327,(R (R Z7739 u35 35) u59 59),Z3327,Z3327⟩⟩,⟨⟨(R Z639 u9 9),Z5372,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6506 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2457 48),(R (R (R Z7303 u55 55) u77 77) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3617⟩,⟨⟨Z989,Z5743,Z989,Z989⟩,⟨Z1945,Z6741,Z1945,Z1945⟩,⟨Z2774,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z2774,Z2774⟩,Z3882⟩⟩,⟨⟨⟨Z256,Z5014,Z256,Z256⟩,⟨(R u10 Z1317 10),(R Z6050 u19 19),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2164,(R Z6943 u77 77),Z2164,Z2164⟩,⟨Z3146,(R (R Z7610 u19 19) u59 59),Z3146,Z3146⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5185,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1557 96),(R Z6324 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R Z7082 u19 19),Z2333,Z2333⟩,⟨Z3380,(R Z7773 u35 35),Z3380,Z3380⟩⟩,⟨⟨Z735,Z5499,Z735,Z735⟩,⟨Z1761,(R Z6569 u35 35),Z1761,Z1761⟩,⟨(R u112 Z2481 112),(R (R (R Z7349 u55 55) u89 89) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3675⟩,⟨⟨(R u85 Z1076 85),Z5786,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1972,(R (R Z6802 u55 55) u119 119),Z1972,Z1972⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R (R Z7464 u55 55) u77 77) u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1125 85),Z5847,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2035 48),(R Z6851 u35 35),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2986,(R Z7515 u89 89),Z2986,Z2986⟩⟩,⟨⟨Z302,Z5070,Z302,Z302⟩,⟨Z1406,(R Z6112 u77 77),Z1406,Z1406⟩,⟨Z2228,(R Z6992 u35 35),Z2228,Z2228⟩,⟨Z3202,(R (R Z7695 u59 59) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z548,Z5253,Z548,Z548⟩,⟨(R u96 Z1605 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3445,(R (R (R Z7813 u55 55) u59 59) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5618,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1867 u116 116),(R Z6648 u59 59),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R u51 Z2634 51) 52),Z7380,(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,Z3829⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4904,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u85 Z1185 85),Z5879,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2079,(R (R Z6880 u55 55) u119 119),Z2079,Z2079⟩,⟨Z3037,Z7545,Z3037,Z3037⟩⟩,⟨⟨(R Z347 u67 67),Z5108,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1450 96),Z6158,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z7019,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7717 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z614 u74 74),Z5298,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1649 96),(R Z6430 u19 19),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R Z7148 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3553⟩,⟨⟨Z928,Z5704,Z928,Z928⟩,⟨Z1920,(R Z6718 u19 19),Z1920,Z1920⟩,⟨Z2748,(R Z7410 u77 77),Z2748,Z2748⟩,Z3870⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4957,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1238 96),Z6018,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2133,Z6925,Z2133,Z2133⟩,⟨Z3105,(R (R (R Z7586 u19 19) u59 59) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z400,Z5146,Z400,Z400⟩,⟨(R u32 Z1523 32),Z6292,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,Z7065,Z2305,Z2305⟩,⟨Z3335,Z7745,Z3335,Z3335⟩⟩,⟨⟨Z671,Z5411,Z671,Z671⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6532 u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2467 48),Z7312,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3632⟩,⟨⟨Z1016,Z5748,Z1016,Z1016⟩,⟨Z1953,(R Z6746 u59 59),Z1953,Z1953⟩,⟨Z2778,(R (R Z7444 u35 35) u77 77),Z2778,Z2778⟩,Z4124⟩⟩,⟨⟨⟨Z267,Z5028,Z267,Z267⟩,⟨Z1351,Z6064,Z1351,Z1351⟩,⟨Z2170,(R (R Z6955 u55 55) u119 119),Z2170,Z2170⟩,⟨Z3153,(R Z7615 u19 19),Z3153,Z3153⟩⟩,⟨⟨Z517,Z5192,Z517,Z517⟩,⟨(R u96 Z1561 96),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2343 u77 77),Z7090,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3393,(R Z7779 u35 35),Z3393,Z3393⟩⟩,⟨⟨Z739,Z5506,Z739,Z739⟩,⟨(R Z1812 u115 115),(R (R (R Z6588 u35 35) u55 55) u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2485 112),Z7354,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨(R u85 Z1083 85),Z5799,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1976,(R Z6813 u19 19),Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R (R (R Z7479 u55 55) u77 77) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5810,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z2014,(R (R (R Z6835 u55 55) u89 89) u119 119),Z2014,Z2014⟩,⟨Z2946,(R Z7487 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z288,Z5059,Z288,Z288⟩,⟨(R (R Z1358 u74 74) u89 89),Z6082,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2187 u74 74),(R Z6964 u19 19),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3158,(R (R Z7625 u19 19) u59 59),Z3158,Z3158⟩⟩,⟨⟨Z529,Z5211,Z529,Z529⟩,⟨(R u32 Z1576 32),(R Z6346 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R (R Z7098 u19 19) u35 35),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3412,(R (R (R Z7791 u35 35) u55 55) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z767,Z5543,Z767,Z767⟩,⟨(R u52 Z1830 52),(R (R Z6616 u55 55) u119 119),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2515 113),Z7361,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z113 u19 19) u35 35),Z4861,(R (R Z113 u19 19) u35 35),(R (R Z113 u19 19) u35 35)⟩,⟨(R u85 Z1130 85),Z5862,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2048 48),Z6856,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2993,(R Z7531 u35 35),Z2993,Z2993⟩⟩,⟨⟨Z318,Z5078,Z318,Z318⟩,⟨(R u32 Z1419 32),(R Z6128 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,(R Z7001 u35 35),Z2235,Z2235⟩,⟨Z3208,(R (R (R (R Z7701 u35 35) u55 55) u89 89) u119 119),Z3208,Z3208⟩⟩,⟨⟨(R Z559 u67 67),Z5262,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1628 32),Z6398,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z7130,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3462,(R (R Z7827 u55 55) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5632,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1873,(R (R Z6690 u55 55) u119 119),Z1873,Z1873⟩,⟨(R u52 Z2645 52),(R (R Z7392 u55 55) u119 119),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3849⟩⟩,⟨⟨⟨Z184,Z4913,Z184,Z184⟩,⟨(R u32 Z1203 32),Z5958,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6890 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3049 u115 115),Z7551,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z353,Z5122,Z353,Z353⟩,⟨(R u96 Z1458 96),(R Z6242 u19 19),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z622,Z5309,Z622,Z622⟩,⟨(R u96 Z1654 96),(R (R Z6444 u19 19) u59 59),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R (R Z7163 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3561⟩,⟨⟨(R Z933 u81 81),Z5716,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1929,(R (R Z6727 u55 55) u119 119),Z1929,Z1929⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7418 u19 19) u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4984,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6032,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2141,(R (R Z6933 u19 19) u77 77),Z2141,Z2141⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7600 u19 19) u35 35),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z5160,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1534 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R (R Z7073 u35 35) u77 77),Z2314,Z2314⟩,⟨Z3351,(R (R Z7759 u55 55) u119 119),Z3351,Z3351⟩⟩,⟨⟨Z695,Z5436,Z695,Z695⟩,⟨Z1750,(R (R Z6556 u55 55) u119 119),Z1750,Z1750⟩,⟨(R u112 Z2474 112),(R Z7318 u59 59),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3641⟩,⟨⟨Z1036,Z5757,Z1036,Z1036⟩,⟨Z1958,(R (R Z6775 u55 55) u119 119),Z1958,Z1958⟩,⟨Z2783,(R Z7452 u77 77),Z2783,Z2783⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5814,Z1108,Z1108⟩,⟨(R Z2024 u119 119),Z6841,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7493 u19 19),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z294,Z5063,Z294,Z294⟩,⟨Z1372,Z6090,Z1372,Z1372⟩,⟨Z2217,(R Z6970 u19 19),Z2217,Z2217⟩,⟨Z3181,(R (R Z7630 u19 19) u59 59),Z3181,Z3181⟩⟩,⟨⟨(R Z534 u9 9),Z5225,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1582 32),(R Z6358 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R Z7104 u19 19),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3424,Z7798,Z3424,Z3424⟩⟩,⟨⟨(R Z774 u77 77),Z5583,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1846,Z6628,Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R (R (R Z7366 u35 35) u55 55) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩⟩,⟨⟨⟨Z148,Z4875,Z148,Z148⟩,⟨Z1138,Z5866,Z1138,Z1138⟩,⟨(R u112 Z2064 112),(R Z6861 u59 59),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2997,(R Z7536 u35 35),Z2997,Z2997⟩⟩,⟨⟨Z323,Z5091,Z323,Z323⟩,⟨(R u32 Z1430 32),Z6138,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,(R Z7006 u35 35),Z2240,Z2240⟩,⟨(R Z3235 u55 55),(R Z7707 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z564 u67 67),Z5266,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1642 32),(R Z6410 u19 19),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z7138 u35 35),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R (R Z7843 u55 55) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z921,Z5636,Z921,Z921⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6698 u55 55) u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2712 113),Z7396,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3860⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4926,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1218 32),Z5974,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2116,Z6894,Z2116,Z2116⟩,⟨(R Z3075 u59 59),(R (R Z7563 u55 55) u119 119),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z372,Z5133,Z372,Z372⟩,⟨Z1485,Z6254,Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R Z7057 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3323,(R Z7736 u35 35),Z3323,Z3323⟩⟩,⟨⟨Z632,Z5345,Z632,Z632⟩,⟨(R u96 Z1658 96),(R (R Z6498 u35 35) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7168 u55 55) u59 59) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5724,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1936,Z6738,Z1936,Z1936⟩,⟨Z2768,(R (R (R Z7435 u35 35) u77 77) u89 89),Z2768,Z2768⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z6044 u77 77),Z1307,Z1307⟩,⟨(R u10 Z2151 10),(R Z6938 u77 77),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3139,(R Z7607 u19 19),Z3139,Z3139⟩⟩,⟨⟨(R u10 Z475 10),Z5178,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1548 96),(R Z6318 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R (R (R Z7078 u55 55) u77 77) u119 119),Z2327,Z2327⟩,⟨Z3375,(R Z7769 u35 35),Z3375,Z3375⟩⟩,⟨⟨(R Z721 u77 77),Z5476,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1755,(R Z6564 u59 59),Z1755,Z1755⟩,⟨(R u112 Z2478 112),(R Z7331 u19 19),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3668⟩,⟨⟨(R u85 Z1070 85),Z5782,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1967,(R (R Z6784 u35 35) u77 77),Z1967,Z1967⟩,⟨(R Z2864 u55 55),(R (R Z7458 u35 35) u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4798,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1119 u21 21),Z5837,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2028 u119 119),Z6847,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2982,(R (R Z7499 u19 19) u59 59),Z2982,Z2982⟩⟩,⟨⟨Z298,Z5067,Z298,Z298⟩,⟨Z1395,Z6100,Z1395,Z1395⟩,⟨Z2224,(R Z6987 u89 89),Z2224,Z2224⟩,⟨Z3190,(R Z7689 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z541,Z5240,Z541,Z541⟩,⟨(R u96 Z1602 96),Z6370,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R (R Z7119 u35 35) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R (R Z7808 u55 55) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5603,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1857,Z6642,Z1857,Z1857⟩,⟨(R u113 Z2558 113),Z7374,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3813⟩⟩,⟨⟨⟨Z160,Z4900,Z160,Z160⟩,⟨(R u85 Z1175 85),Z5870,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),Z6875,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3031,(R (R Z7542 u55 55) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z336,Z5101,Z336,Z336⟩,⟨(R u96 Z1444 96),(R (R Z6154 u55 55) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z7014 u59 59),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z590,Z5280,Z590,Z590⟩,⟨(R u96 Z1646 96),(R Z6420 u19 19),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R Z7144 u35 35),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3528,(R (R (R Z7851 u55 55) u59 59) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z925,Z5652,Z925,Z925⟩,⟨Z1912,Z6708,Z1912,Z1912⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7406 u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3866⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4939,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),(R Z5994 u35 35),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2128,Z6918,Z2128,Z2128⟩,⟨Z3101,(R (R Z7583 u19 19) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z379,Z5143,Z379,Z379⟩,⟨(R u32 Z1520 32),(R Z6287 u59 59),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z7061,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,Z7741,Z3328,Z3328⟩⟩,⟨⟨(R Z640 u9 9),Z5381,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),(R Z7304 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618⟩,⟨⟨(R u52 Z1002 52),Z5744,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1948,Z6743,Z1948,Z1948⟩,⟨Z2775,(R (R Z7441 u77 77) u89 89),Z2775,Z2775⟩,Z3884⟩⟩,⟨⟨⟨Z261,Z5015,Z261,Z261⟩,⟨(R u10 Z1321 10),(R Z6058 u89 89),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2165,(R Z6946 u19 19),Z2165,Z2165⟩,⟨Z3150,(R Z7611 u19 19),Z3150,Z3150⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5186,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1558 96),(R Z6330 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R Z7084 u89 89),Z2335,Z2335⟩,⟨Z3384,(R (R Z7774 u35 35) u59 59),Z3384,Z3384⟩⟩,⟨⟨Z736,Z5501,Z736,Z736⟩,⟨Z1762,(R Z6571 u35 35),Z1762,Z1762⟩,⟨(R u112 Z2482 112),(R Z7350 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3677⟩,⟨⟨(R u85 Z1077 85),Z5788,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1973,(R (R Z6807 u19 19) u89 89),Z1973,Z1973⟩,⟨(R Z2892 u116 116),(R Z7465 u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4831,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1126 85),Z5849,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),(R (R (R Z6852 u35 35) u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R (R (R Z7518 u55 55) u89 89) u119 119),Z2988,Z2988⟩⟩,⟨⟨Z305,Z5071,Z305,Z305⟩,⟨(R Z1407 u89 89),Z6114,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2229,Z6993,Z2229,Z2229⟩,⟨Z3203,(R Z7696 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z550,Z5258,Z550,Z550⟩,⟨(R u96 Z1606 96),Z6390,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R Z7125 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3446,(R (R Z7814 u55 55) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5621,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1868 u116 116),Z6652,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 (R u51 Z2635 51) 52),Z7382,(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,Z3830⟩⟩,⟨⟨⟨Z179,Z4906,Z179,Z179⟩,⟨(R u85 Z1186 85),(R Z5895 u77 77),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2083,(R Z6883 u59 59),Z2083,Z2083⟩,⟨Z3041,Z7547,Z3041,Z3041⟩⟩,⟨⟨(R Z348 u67 67),Z5116,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1451 96),Z6160,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z7021,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z616,Z5303,Z616,Z616⟩,⟨(R u96 Z1650 96),(R (R (R Z6434 u19 19) u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z7149,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3555⟩,⟨⟨Z929,Z5706,Z929,Z929⟩,⟨Z1922,(R Z6720 u89 89),Z1922,Z1922⟩,⟨Z2749,(R (R (R Z7412 u19 19) u77 77) u89 89),Z2749,Z2749⟩,Z3871⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4959,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1241 96),Z6020,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2134,Z6927,Z2134,Z2134⟩,⟨Z3108,(R Z7590 u19 19),Z3108,Z3108⟩⟩,⟨⟨Z401,Z5147,Z401,Z401⟩,⟨(R u32 Z1530 32),(R Z6294 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2308,(R Z7066 u59 59),Z2308,Z2308⟩,⟨Z3337,Z7747,Z3337,Z3337⟩⟩,⟨⟨(R u10 Z676 10),Z5413,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6538,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2468 48),Z7313,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3633⟩,⟨⟨Z1017,Z5749,Z1017,Z1017⟩,⟨Z1954,(R Z6764 u77 77),Z1954,Z1954⟩,⟨Z2779,(R Z7445 u77 77),Z2779,Z2779⟩,Z4148⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5053,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6066 u35 35),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2183,(R (R Z6960 u19 19) u89 89),Z2183,Z2183⟩,⟨Z3154,(R (R Z7616 u19 19) u59 59),Z3154,Z3154⟩⟩,⟨⟨Z518,Z5195,Z518,Z518⟩,⟨Z1570,(R Z6338 u77 77),Z1570,Z1570⟩,⟨(R Z2344 u77 77),(R (R Z7091 u55 55) u119 119),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3394,(R (R (R Z7787 u35 35) u55 55) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z740,Z5508,Z740,Z740⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6590 u35 35),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z7355,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨(R u85 Z1084 85),Z5800,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z1977,(R (R (R Z6814 u19 19) u55 55) u119 119),Z1977,Z1977⟩,⟨(R u113 Z2930 113),(R Z7480 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31480 ok31480)
