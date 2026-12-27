import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35990 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 981874339434151964) (lf 7748524321546269409330) (lf 1335435)) (node (lf 102266796662946) (lf 6862963501421172195358) (lf 102266796662946) (lf 102266796662946)) (node (lf 999913480378728646) (lf 141303619682318) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507191877809) (lf 1071941381091704846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801187861) (lf 1135002774548742190) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124083) (lf 7527091331768779194412) (lf 4094124083) (lf 4094124083)) (node (lf 1761367) (lf 115454224138273) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9002704743684521541652) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1135024764781297750) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564861) (lf 1135006070600597556) (lf 1564861) (lf 1564861)) (node (lf 138003676356763) (lf 1157555959272161348) (lf 138003676356763) (lf 138003676356763)) (node (lf 3391773) (lf 8560090975604278968346) (lf 3391773) (lf 3391773))) (node (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 1135024762298269782) (lf 14027399365) (lf 14027399365)) (node (lf 128658162860194) (lf 9002677717688710758412) (lf 128658162860194) (lf 128658162860194)) (node (lf 3416479) (lf 1126008766681628708) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624254603) (lf 927831144039825438) (lf 9076897060438632464434) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 7527109338470707314718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448525) (lf 945844442366623764) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028069) (lf 891803990382395406) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905055) (lf 918834390481076278) (lf 14429905055) (lf 14429905055)) (node (lf 1126004373065261210) (lf 9150503889449974857772) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038163) (lf 137449758998564) (lf 14967038163) (lf 14967038163)) (node (lf 2072701) (lf 7305658332095684329492) (lf 2072701) (lf 2072701))) (node (node (lf 12819095707) (lf 6420151563962208682000) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 8043735281518988918842) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 1157562556476244038) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 9076689881661633511450) (lf 3359031) (lf 3359031))) (node (node (lf 1433647) (lf 6715326497336932417564) (lf 1433647) (lf 1433647)) (node (lf 120410282221707) (lf 141303753916449) (lf 120410282221707) (lf 120410282221707)) (node (lf 136904835899561) (lf 1107962482066227212) (lf 136904835899561) (lf 136904835899561)) (node (lf 756694357259911184) (lf 1126030756914511908) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 95118293082253) (lf 954855490918711336) (lf 8781560015069509140550) (lf 95118293082253)) (node (lf 135802102669479) (lf 8855419026968287068190) (lf 135802102669479) (lf 135802102669479)) (node (lf 6040502355) (lf 1157522971104264218) (lf 6040502355) (lf 6040502355)) (node (lf 69827109511223) (lf 909834881834975246) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 9150666019036560490540) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 1071947978161569825) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634747998) (lf 7748542319452104507412) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 28590255439909) (lf 6862900443329807499280) (lf 28590255439909) (lf 28590255439909)) (node (lf 1026932878649893058) (lf 9150512912042392404040) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967070927) (lf 1157560358258262098) (lf 14967070927) (lf 14967070927)) (node (lf 3375445) (lf 9224480007033692536858) (lf 3375445) (lf 3375445))) (node (node (lf 130854635823270) (lf 6862972507520915324956) (lf 130854635823270) (lf 130854635823270)) (node (lf 5436448837) (lf 945844441829752844) (lf 5436448837) (lf 5436448837)) (node (lf 8389533741) (lf 9002812825677532119052) (lf 8389533741) (lf 8389533741)) (node (lf 734173610880778264) (lf 9076680881059448520742) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 5301985295) (lf 981879287706239020) (lf 8781695129655400267858) (lf 5301985295)) (node (lf 3825639449) (lf 8855419032465845207080) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 1157562553523453978) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295481) (lf 1044950569250865166) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120409073901723) (lf 1080976071694614604) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 8855364992568851546158) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978123) (lf 909824992068845618) (lf 67626206978123) (lf 67626206978123)) (node (lf 3514795) (lf 1107970178647621658) (lf 3514795) (lf 3514795))) (node (node (lf 10920724719606218145828) (lf 1080943083862753296) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 57729259987013) (lf 1135019264740130892) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 76968229978124) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539297) (lf 1071954575231434788) (lf 3539297) (lf 3539297))) (node (node (lf 11879686313) (lf 9298077833243826683932) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534087) (lf 141298384551950) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192090799) (lf 9076870017950147264524) (lf 132507192090799) (lf 132507192090799)) (node (lf 1135014318682636312) (lf 9002956955159259398182) (lf 1135014318682636312) (lf 1135014318682636312))))) (node (node (node (node (lf 581647) (lf 89620667678748) (lf 9224263847445717893170) (lf 581647)) (node (lf 29140480991253) (lf 9297933719155262193694) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978770998051014) (lf 725164212334313492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731607728) (lf 97859890610190) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 99516339658901) (lf 900818892459933748) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840795) (lf 7600896322462261133356) (lf 3959840795) (lf 3959840795)) (node (lf 65426781003847) (lf 127550328438817) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 801722100888141844) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 720662262378037388) (lf 1117024659922944112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2105535) (lf 9150512902146787754038) (lf 2105535) (lf 2105535)) (node (lf 138003407790235) (lf 1157560357318737988) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359007) (lf 7305793443383040573466) (lf 3359007) (lf 3359007))) (node (node (lf 3020201997) (lf 8043492068447412797464) (lf 3020201997) (lf 3020201997)) (node (lf 15638077641) (lf 9298276025712291807322) (lf 15638077641) (lf 15638077641)) (node (lf 134155989721284) (lf 7305604284502109274124) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359103) (lf 1098989367538040868) (lf 3359103) (lf 3359103)))) (node (node (node (lf 24740957921293) (lf 981874339568369694) (lf 8781541999571487998020) (lf 24740957921293)) (node (lf 1499191) (lf 8043618172535514284062) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 1098959680723755028) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 1071947978161569806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117659959279768) (lf 981884785264377910) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124085) (lf 9298086849239174463532) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 882796790993436705) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566557) (lf 9002758786880050085908) (lf 8389566557) (lf 8389566557))) (node (node (lf 1318945) (lf 8043465042451602014224) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1157552661139882058) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 8560235090792355086362) (lf 3408193) (lf 3408193))) (node (node (lf 7449468967) (lf 7600770212876601507868) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478226456770) (lf 141296639524876) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789159081) (lf 7305658327697637818380) (lf 132506789159081) (lf 132506789159081)) (node (lf 819744752043212816) (lf 7305712385186817523750) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 774704907479523466) (lf 1134999476013858856) (lf 9224317901636362715206) (lf 774704907479523466)) (node (lf 16577388723) (lf 9298239963929923944478) (lf 16577388723) (lf 16577388723)) (node (lf 119860996235458) (lf 891801247240732698) (lf 119860996235458) (lf 119860996235458)) (node (lf 65978684325942) (lf 1107993268392067086) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 50031738740763) (lf 918844286085726280) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 1116987274044571692) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 1098969576328445985) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711701987074490430) (lf 9224443974938138624020) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368103) (lf 6420241635954756255760) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9298276015816687157320) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 1157560359734657128) (lf 14966972575) (lf 14966972575)) (node (lf 3424599) (lf 909818389160312868) (lf 3424599) (lf 3424599))) (node (node (lf 3288719377) (lf 6862999529118679597084) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 1157560353560641548) (lf 114912724082885) (lf 114912724082885)) (node (lf 8322416684) (lf 9224254819355742208012) (lf 8322416684) (lf 8322416684)) (node (lf 783715955561054232) (lf 8781541983078813581350) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 10035389081661512728588) (lf 94568939765804) (lf 9003083092232709718120) (lf 10035389081661512728588)) (node (lf 8120639513) (lf 1080956278002286632) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530389) (lf 141298384551972) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445950812216) (lf 1126015363751493646) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983818403978) (lf 963883580894396494) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325087) (lf 9150548926545760272430) (lf 12819325087) (lf 12819325087)) (node (lf 67626341195803) (lf 1157552659529269298) (lf 67626341195803) (lf 67626341195803)) (node (lf 3408145) (lf 7305658335394219212826) (lf 3408145) (lf 3408145))) (node (node (lf 128104984289447) (lf 6346382606463792283672) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532535098593321030) (lf 8855419053356566134862) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1826977) (lf 891789696731037708) (lf 1826977) (lf 1826977)) (node (lf 3457393) (lf 945863679390810148) (lf 3457393) (lf 3457393))) (node (node (lf 16174686377) (lf 8855401011470265925660) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 141300398063630) (lf 52232104534031) (lf 52232104534031)) (node (lf 131957436268718) (lf 801722100888010766) (lf 131957436268718) (lf 131957436268718)) (node (lf 756694358065217564) (lf 9076843010646034153510) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 13490266257) (lf 783715955963707422) (lf 9002920932959310135346) (lf 13490266257)) (node (lf 64324987297813) (lf 8043564129339985739806) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 747678904554364948) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 115454224138254) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 98966516727957) (lf 963869287243235380) (lf 98966516727957) (lf 98966516727957)) (node (lf 94905178124558541550665754) (lf 7896107278036934131756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12618104422856315822162) (lf 130852689133604) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139105067032763) (lf 945837291111481364) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302559) (lf 131954482593904) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 1135007170112225334) (lf 2105533) (lf 2105533)) (node (lf 1126021967331803290) (lf 1157536168196784198) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490079) (lf 9002893898167406329882) (lf 3490079) (lf 3490079))) (node (node (lf 4094009381) (lf 8855419023669752184856) (lf 4094009381) (lf 4094009381)) (node (lf 49483258363979) (lf 1117024657439916144) (lf 49483258363979) (lf 49483258363979)) (node (lf 62129453998121) (lf 801717702841630732) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473791) (lf 1071972167417741348) (lf 3473791) (lf 3473791)))) (node (node (node (lf 41784394776589) (lf 89620801896478) (lf 8560235113882099269700) (lf 41784394776589)) (node (lf 34638307680295) (lf 837756400565698590) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 1157560354097512468) (lf 14027399313) (lf 14027399313)) (node (lf 134705544077493) (lf 882803388063301646) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028833030774804) (lf 107214598553654) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094074925) (lf 954857687458938924) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 891803994342080550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754468946164) (lf 7453286327881157722132) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 270353) (lf 6420169578360718196752) (lf 270353) (lf 270353)) (node (lf 5637734469) (lf 9298239979323086733370) (lf 5637734469) (lf 5637734469)) (node (lf 6376087583) (lf 1157560357721391178) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 8781695098869074690074) (lf 3522881) (lf 3522881))) (node (node (lf 91277957943850287122137102) (lf 8855148809891132719132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 141296639705100) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 9002758782482003574796) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 927831143100301328) (lf 9002812839971183280166) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 918828892453732493) (lf 819749701120606252) (lf 9224471024023693590598) (lf 918828892453732493)) (node (lf 16577388711) (lf 9297933724652820332584) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610195) (lf 1157536165243994138) (lf 64327403610195) (lf 64327403610195)) (node (lf 16645021878) (lf 1044943972181000206) (lf 16645021878) (lf 16645021878))) (node (node (lf 87421711769739) (lf 981894680869027912) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564735) (lf 7600896323561772761134) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1157560355305472038) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 801725399423025178) (lf 1056889) (lf 1056889))) (node (node (lf 29689901285415) (lf 7600833256674315042832) (lf 29689901285415) (lf 29689901285415)) (node (lf 47284235075655) (lf 9298113888429124780108) (lf 47284235075655) (lf 47284235075655)) (node (lf 778321) (lf 1157560360137310318) (lf 778321) (lf 778321)) (node (lf 3440987) (lf 1098969576328445988) (lf 3440987) (lf 3440987))) (node (node (lf 7583703085) (lf 7600896313666168111132) (lf 7583703085) (lf 7583703085)) (node (lf 936861435992506508) (lf 84671052595214) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 9076689873965052117004) (lf 69826572574799) (lf 69826572574799)) (node (lf 837759151089598488) (lf 7748542329347709157414) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 11879456909) (lf 900815593925050414) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 7527055302971760164908) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 107762944606244) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 1126030756914511886) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537051025429) (lf 113260637438030) (lf 33537051025429) (lf 33537051025429)) (node (lf 860289795624386718) (lf 9298239972726016966702) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 67626072629275) (lf 1157562555134066738) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522833) (lf 8781397861293667696666) (lf 3522833) (lf 3522833))) (node (node (lf 15637815465) (lf 7379400274593406222360) (lf 15637815465) (lf 15637815465)) (node (lf 128106595147973) (lf 9298276019115222040654) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 1107962482066046988) (lf 2105553) (lf 2105553)) (node (lf 3375481) (lf 1107993268392067108) (lf 3375481) (lf 3375481))) (node (node (lf 31889461510195) (lf 981870489130188828) (lf 31889461510195) (lf 31889461510195)) (node (lf 114912858300615) (lf 111061479538702) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 84664811470862) (lf 1974385) (lf 1974385)) (node (lf 819744752848519196) (lf 9076897053841562697766) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 13423149200) (lf 837759151492251678) (lf 9076743938051301589042) (lf 13423149200)) (node (lf 134702591025301) (lf 8043591150937750011934) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 891801246838079508) (lf 5436448785) (lf 5436448785)) (node (lf 68177774944340) (lf 135247849357326) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 116560313417877) (lf 1135006073083625524) (lf 116560313417877) (lf 116560313417877)) (node (lf 138001260109979) (lf 7600977387255553949740) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384967) (lf 134151224066084) (lf 14564384967) (lf 14564384967)) (node (lf 138555311210682) (lf 1107966880112738324) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 10551960966121102983182) (lf 138551552360572) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1450145) (lf 9298077849736501100602) (lf 1450145) (lf 1450145)) (node (lf 8389369947) (lf 1071965573770756166) (lf 8389369947) (lf 8389369947)) (node (lf 3522857) (lf 7748524308352129875994) (lf 3522857) (lf 3522857))) (node (node (lf 11812577420) (lf 6198817663272125448220) (lf 11812577420) (lf 11812577420)) (node (lf 120410416455883) (lf 141300398063649) (lf 120410416455883) (lf 120410416455883)) (node (lf 61579698176040) (lf 945832893064970252) (lf 61579698176040) (lf 61579698176040)) (node (lf 878285499884830736) (lf 1071984262045827108) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 112709673787531) (lf 837761900606865448) (lf 9003083072441500418116) (lf 112709673787531)) (node (lf 11437260579666835947558) (lf 8855364983772758523934) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 50033618231379) (lf 141297579229210) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027413064843444) (lf 1071954575231434766) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1515673) (lf 954865386523361338) (lf 1515673) (lf 1515673)) (node (lf 8389107757) (lf 8855419034664868462636) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 945847186716147745) (lf 8120901719) (lf 8120901719)) (node (lf 69827243729007) (lf 8560181044298291658772) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319057) (lf 6198817656675055681552) (lf 1319057) (lf 1319057)) (node (lf 125908377215173) (lf 8855355999663247949896) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 1098993765584617505) (lf 8523604047) (lf 8523604047)) (node (lf 3457353) (lf 9076870025646728658970) (lf 3457353) (lf 3457353))) (node (node (lf 1071961176731410598) (lf 8043537106642709839900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5167996997) (lf 1157532865769537548) (lf 5167996997) (lf 5167996997)) (node (lf 16040943819) (lf 7305712370893166362636) (lf 16040943819) (lf 16040943819)) (node (lf 1116982327450206224) (lf 7453367402570055188518) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 43432789811215) (lf 918841537910636588) (lf 9076743951245441122378) (lf 43432789811215)) (node (lf 3825655849) (lf 7600959370658021179432) (lf 3825655849) (lf 3825655849)) (node (lf 46734814781461) (lf 1157555956453589018) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 945866977925742606) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603019) (lf 109962102554696) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309039) (lf 837765196658720814) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 891810587452260385) (lf 14564270233) (lf 14564270233)) (node (lf 2105585) (lf 945840589646364698) (lf 2105585) (lf 2105585))) (node (node (lf 100067236438178) (lf 7527055287578597376016) (lf 100067236438178) (lf 100067236438178)) (node (lf 117661167575234) (lf 9150666036628746534988) (lf 117661167575234) (lf 117661167575234)) (node (lf 729169) (lf 1157562559563251828) (lf 729169) (lf 729169)) (node (lf 3440993) (lf 891810587452260388) (lf 3440993) (lf 3440993))) (node (node (lf 11879702701) (lf 9150422815860589019164) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 8657338382) (lf 1695823) (lf 1695823)) (node (lf 69276749652046) (lf 9002920912068589207564) (lf 69276749652046) (lf 69276749652046)) (node (lf 918841536568459288) (lf 9076707902657212792870) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 1220629) (lf 963865988708352046) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 9150368781461153497132) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 108862456250404) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360888) (lf 7231817312605183361044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280084) (lf 1135023665269669972) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466993) (lf 8043618184630142189620) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 1157536168062566468) (lf 138003676356819) (lf 138003676356819)) (node (lf 3473689) (lf 7231925402294775332890) (lf 3473689) (lf 3473689))) (node (node (lf 3892690988) (lf 8043483061248158040088) (lf 3892690988) (lf 3892690988)) (node (lf 128107668906183) (lf 1080980467258097748) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 7305577262904345001996) (lf 1876163) (lf 1876163)) (node (lf 3506553) (lf 1044943972181000228) (lf 3506553) (lf 3506553))) (node (node (lf 102816619602099) (lf 1134992876461064220) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 141302814277646) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584161841) (lf 891797393312530446) (lf 7584161841) (lf 7584161841)) (node (lf 918823944650850332) (lf 7748515314347014651954) (lf 918823944650850332) (lf 918823944650850332)))))) (node (node (node (node (node (lf 1597579) (lf 981891931620196380) (lf 8781541989675883348018) (lf 1597579)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 1071971074416656582) (lf 135250735710222) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132506789224625) (lf 1107970178647539726) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 28589181566997) (lf 95668451393582) (lf 28589181566997) (lf 28589181566997)) (node (lf 4094124059) (lf 7896026213243641315372) (lf 4094124059) (lf 4094124059)) (node (lf 65426915254355) (lf 115459526115364) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827377979483) (lf 9076491719979493965844) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103914386186381) (lf 117658683949142) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 8043618185729653817398) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 1098986069003108385) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 9002812833374113513498) (lf 3440925) (lf 3440925))) (node (node (lf 3288703013) (lf 6420178589958019465240) (lf 3288703013) (lf 3288703013)) (node (lf 128107668906181) (lf 9150666044325327929434) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 693631310845132812) (lf 16443580645) (lf 16443580645)) (node (lf 3473789) (lf 945866977925742628) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13624369291) (lf 954852741804097566) (lf 9224480020227832070194) (lf 13624369291)) (node (lf 1098979476296319124) (lf 7600896314765679738910) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14027448521) (lf 1157540562887917588) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 909818389160312846) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12215107736) (lf 927841589735833654) (lf 12215107736) (lf 12215107736)) (node (lf 1126003273486450842) (lf 9298077842039919706156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135804116164807) (lf 141304022384676) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615733) (lf 7453232284685629177876) (lf 8389615733) (lf 8389615733))) (node (node (lf 14966579355) (lf 6862873421732043227152) (lf 14966579355) (lf 14966579355)) (node (lf 1630403) (lf 8855392020763685584954) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 945866983227408458) (lf 8389369933) (lf 8389369933)) (node (lf 3359035) (lf 9224263834251578359834) (lf 3359035) (lf 3359035))) (node (node (lf 3288719375) (lf 6862900449926877265948) (lf 3288719375) (lf 3288719375)) (node (lf 129206375243915) (lf 141304022384673) (lf 129206375243915) (lf 129206375243915)) (node (lf 128108474212521) (lf 1125976880844144652) (lf 128108474212521) (lf 128108474212521)) (node (lf 774708755769425936) (lf 1108019656671526948) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 112710479126669) (lf 963862690173468712) (lf 9002920943954426413126) (lf 112710479126669)) (node (lf 12819292339) (lf 9150566932148176764958) (lf 12819292339) (lf 12819292339)) (node (lf 120410953392339) (lf 882794047985975322) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 945863679390810126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 1116994973108994106) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 9298239971626505338924) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1071947981584711718) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634747966) (lf 8781559987581718446100) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2953117733) (lf 7526983229984559317008) (lf 2953117733) (lf 2953117733)) (node (lf 1026937276696404162) (lf 9298086864632337252424) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967070879) (lf 1157562557281550418) (lf 14967070879) (lf 14967070879)) (node (lf 3391829) (lf 801731996492808228) (lf 3391829) (lf 3391829))) (node (node (lf 1450033) (lf 7527055294175667142684) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 1157540562351046668) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583932461) (lf 9224173754562449391628) (lf 7583932461) (lf 7583932461)) (node (lf 878288798956634136) (lf 9224254833649393369126) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 43433863667727) (lf 1080958479508570156) (lf 9224444009022999085138) (lf 43433863667727)) (node (lf 8120639541) (lf 9298140890235679752232) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400518164) (lf 91262015537185) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306077785) (lf 1071972167417741326) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 837756402579759242) (lf 1117004868713644108) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341855) (lf 9150512897748741242926) (lf 8523341855) (lf 8523341855)) (node (lf 51133398212635) (lf 1157536166854606898) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 1125984577425539098) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786848227366) (lf 1134986279391297552) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 57729796874311) (lf 8855392031758801862734) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827033) (lf 747674506507698188) (lf 1827033) (lf 1827033)) (node (lf 3375473) (lf 1125997771565187108) (lf 3375473) (lf 3375473))) (node (node (lf 11879686289) (lf 8043708243428550230044) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556295) (lf 97867339808782) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191861423) (lf 9224443970540092112908) (lf 132507191861423) (lf 132507191861423)) (node (lf 89620399243288) (lf 9076743931454231822374) (lf 89620399243288) (lf 89620399243288))))) (node (node (node (node (lf 581671) (lf 756694358199435294) (lf 7748542335944778924082) (lf 581671)) (node (lf 64324987412517) (lf 774706005782396958) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 81366276644884) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 107756703219726) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117108525703317) (lf 918833290969448500) (lf 117108525703317) (lf 117108525703317)) (node (lf 8254873651) (lf 8043618180232095678508) (lf 8254873651) (lf 8254873651)) (node (lf 65427317907527) (lf 127552006717476) (lf 65427317907527) (lf 65427317907527)) (node (lf 69277555056730) (lf 882786895388770324) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 846764701413228692) (lf 1135039058432458864) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548473) (lf 8855419040162426601526) (lf 1548473) (lf 1548473)) (node (lf 1126021967331868874) (lf 1157562556342026308) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408159) (lf 7453367395972985421850) (lf 3408159) (lf 3408159))) (node (node (lf 368677) (lf 711652312464211992) (lf 368677) (lf 368677)) (node (lf 8560262142083443769540) (lf 1117012562812010586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 8781343810401557757964) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 1107996566926999588) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143965709) (lf 1080953531370700830) (lf 9076689904751377694788) (lf 42333143965709)) (node (lf 31339772796967) (lf 8855274911780210950174) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 1098966829697499156) (lf 16174948557) (lf 16174948557)) (node (lf 139104664461525) (lf 1098969576328445966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14362787998) (lf 1080963977066709046) (lf 14362787998) (lf 14362787998)) (node (lf 4094124077) (lf 927836089694666796) (lf 4094124077) (lf 4094124077)) (node (lf 14967038151) (lf 882796797234806822) (lf 14967038151) (lf 14967038151)) (node (lf 8389566525) (lf 9076545763175022510100) (lf 8389566525) (lf 8389566525))) (node (node (lf 270367) (lf 8855121781696298680336) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 1071967769371164705) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 9002956948562189631514) (lf 3440961) (lf 3440961))) (node (node (lf 7449600047) (lf 7822131141761518780444) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 725164211797442572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835670185) (lf 7453232280287582666764) (lf 136904835670185) (lf 136904835670185)) (node (lf 837759150552727568) (lf 7453286337776762372134) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 918820095555379338) (lf 92369916510248) (lf 8781695123058330501190) (lf 918820095555379338)) (node (lf 12819292327) (lf 1080950780444147742) (lf 12819292327) (lf 12819292327)) (node (lf 119861130453186) (lf 891797397272313882) (lf 119861130453186) (lf 119861130453186)) (node (lf 69277219209270) (lf 1126007667169984526) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 31887850700827) (lf 918844288233209928) (lf 31887850700827) (lf 31887850700827)) (node (lf 12684992669) (lf 1135001672554086444) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 1098969579348983846) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 9076897043945958047764) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 6641602564839673528336) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302198343) (lf 1135017065716875336) (lf 5302198343) (lf 5302198343)) (node (lf 1004422578034032798) (lf 1126027460996972648) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490135) (lf 945847186716147748) (lf 3490135) (lf 3490135))) (node (node (lf 7583703087) (lf 8043591149838238384156) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082829) (lf 1157562552583929868) (lf 114912724082829) (lf 114912724082829)) (node (lf 7516815404) (lf 7453376395475658784780) (lf 7516815404) (lf 7516815404)) (node (lf 878297595049787416) (lf 9002902911963730853926) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 82209907429036952849072140) (lf 810743601377476654) (lf 9076870068527682142312) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 9298275998224501112872) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 97859890610209) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 1071984262045827086) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983952621706) (lf 1080977171206242382) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292335) (lf 963865986225324078) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 1157555958064201778) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440913) (lf 7453232287984164061210) (lf 3440913) (lf 3440913))) (node (node (lf 12416524455) (lf 6420169582758764707864) (lf 12416524455) (lf 12416524455)) (node (lf 12101532535098593321028) (lf 9150666037728258162766) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1777873) (lf 945832893064790028) (lf 1777873) (lf 1777873)) (node (lf 3482023) (lf 1044942872669356068) (lf 3482023) (lf 3482023))) (node (node (lf 16174686353) (lf 8855419025868775440412) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556239) (lf 108862456250382) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913600174) (lf 891794094777597966) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 774708756574732316) (lf 9003083055948826001446) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 13490266265) (lf 878297595452440606) (lf 9224281861844227407922) (lf 13490266265)) (node (lf 93091568025198314593222676) (lf 8855220868584682405918) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465169) (lf 747686058761961492) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 127550328438798) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116558702772373) (lf 981883685752750132) (lf 116558702772373) (lf 116558702772373)) (node (lf 138001394393267) (lf 8855337969871575646252) (lf 138001394393267) (lf 138001394393267)) (node (lf 12618104422856315822150) (lf 130850541649956) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 138004481663163) (lf 1044916484390027284) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870927) (lf 1135043456478969976) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 8043681238323460374586) (lf 1515697) (lf 1515697)) (node (lf 1126020317460381850) (lf 945864784204152902) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522847) (lf 9076680874462378754074) (lf 3522847) (lf 3522847))) (node (node (lf 3020201997) (lf 1080947481909264408) (lf 3020201997) (lf 3020201997)) (node (lf 5235114059) (lf 1135039055949430896) (lf 5235114059) (lf 5235114059)) (node (lf 66527500509225) (lf 882782497342259212) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506559) (lf 1098993765584617508) (lf 3506559) (lf 3506559)))) (node (node (node (lf 41784394874893) (lf 774711505823563816) (lf 9076743947946906239044) (lf 41784394874893)) (node (lf 65425170161715) (lf 8043681222930297585694) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948497) (lf 84664811528218) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982748884) (lf 891810587452260366) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1261056277933719577) (lf 900822190994817082) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094074909) (lf 8855401020266358947884) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 1157533967026012198) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975676) (lf 8781451901190661357588) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319071) (lf 6862891436130552741904) (lf 1319071) (lf 1319071)) (node (lf 5637767237) (lf 1080966173606936634) (lf 5637767237) (lf 5637767237)) (node (lf 6376054863) (lf 1157562556744679498) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 9003056027753991962650) (lf 3547567) (lf 3547567))) (node (node (lf 131403519221927) (lf 9150296715071022415900) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 747686058225090572) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020815994978472) (lf 9076545758776975998988) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 954852740864573456) (lf 9076599816266155704358) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 2080514063) (lf 837764099630121004) (lf 9224480031222948347974) (lf 2080514063)) (node (lf 9076653869361651925158) (lf 8043618178033072422952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972369429) (lf 1157540563290570778) (lf 48933972369429) (lf 48933972369429)) (node (lf 136356019486902) (lf 1071965570347876366) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 102815008792731) (lf 1080973872671359048) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 8043618181331607306286) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 1157562554328760358) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 882790193923653658) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 7822194185559232315408) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 8855401037858544992332) (lf 118211393167559) (lf 118211393167559)) (node (lf 778273) (lf 1126030759531855982) (lf 778273) (lf 778273)) (node (lf 3539291) (lf 1107976775717404708) (lf 3539291) (lf 3539291))) (node (node (lf 3288670225) (lf 7822257242551085383708) (lf 3288670225) (lf 3288670225)) (node (lf 114362968260748) (lf 141297579147278) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574767) (lf 9224263826554996965388) (lf 69826572574767) (lf 69826572574767)) (node (lf 878304192119652376) (lf 8560199068592405823526) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 14026940557) (lf 918829992434565166) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 7600842279266732589100) (lf 12416622761) (lf 12416622761)) (node (lf 119311307415701) (lf 107760797122596) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 693635708891643924) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237069845) (lf 963886879429279828) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 1080959576537169966) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961242) (lf 891820489163980868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375385) (lf 9002758790178584969242) (lf 3375385) (lf 3375385))) (node (node (lf 15637881001) (lf 7526974227183351070744) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1117005965742243918) (lf 13490512069) (lf 13490512069)) (node (lf 1712289) (lf 1125976880843964428) (lf 1712289) (lf 1712289)) (node (lf 3424633) (lf 1126007667169984548) (lf 3424633) (lf 3424633))) (node (node (lf 3624304691) (lf 9298239962830412316700) (lf 3624304691) (lf 3624304691)) (node (lf 131405666967755) (lf 141300800765966) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211049) (lf 747682203089190926) (lf 7584211049) (lf 7584211049)) (node (lf 837759151358033948) (lf 9224471006431507546150) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 13423149208) (lf 878304192522305566) (lf 9224317890641246437426) (lf 13423149208)) (node (lf 134702859460757) (lf 6863008537417445982238) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965257) (lf 1157533965818052628) (lf 7583965257) (lf 7583965257)) (node (lf 68177774944308) (lf 137447141048334) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 12282224793) (lf 98966986276916) (lf 12282224793) (lf 12282224793)) (node (lf 855787295844221082) (lf 7896125292435443646508) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577667287) (lf 134149076582436) (lf 16577667287) (lf 16577667287)) (node (lf 1135045110511911098) (lf 1125981278890655764) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10551960982613844549658) (lf 5756068777307456864272) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105521) (lf 8043708259921224646714) (lf 2105521) (lf 2105521)) (node (lf 6241869853) (lf 1157555959406379078) (lf 6241869853) (lf 6241869853)) (node (lf 3359023) (lf 8560181047596826542106) (lf 3359023) (lf 3359023))) (node (node (lf 103365905588364) (lf 6346391615862070296604) (lf 103365905588364) (lf 103365905588364)) (node (lf 129206509478091) (lf 141300800765985) (lf 129206509478091) (lf 129206509478091)) (node (lf 65977744687144) (lf 1044912086343516172) (lf 65977744687144) (lf 65977744687144)) (node (lf 734172510832263184) (lf 1099005860212703268) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 95118293049483) (lf 900812295390167080) (lf 9224444001326417690692) (lf 95118293049483)) (node (lf 101717107957927) (lf 927828393113272350) (lf 101717107957927) (lf 101717107957927)) (node (lf 49483795300435) (lf 747682203089248282) (lf 49483795300435) (lf 49483795300435)) (node (lf 1135041811574325428) (lf 1098976173398310926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1777817) (lf 963872585778118714) (lf 1777817) (lf 1777817)) (node (lf 8389107741) (lf 9150566939844758159404) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 945847192018108454) (lf 5973401625) (lf 5973401625)) (node (lf 69827243663455) (lf 8781541973183208931348) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1368227) (lf 6346391609265000529936) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 1098993768604794962) (lf 6375989279) (lf 6375989279)) (node (lf 3490121) (lf 9224443978236673507354) (lf 3490121) (lf 3490121))) (node (node (lf 130853696299174) (lf 6862963500321660567580) (lf 130853696299174) (lf 130853696299174)) (node (lf 42336231399437) (lf 891801246301208588) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 7453286323483111211020) (lf 16846250187) (lf 16846250187)) (node (lf 89619862372368) (lf 7748515307749944885286) (lf 89619862372368) (lf 89619862372368)))) (node (node (node (lf 43433863553039) (lf 927836092177694764) (lf 8781695125257353756746) (lf 43433863553039)) (node (lf 3825655833) (lf 8855355982071061905448) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158293) (lf 1157559254988521498) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 1044946171204288526) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073885339) (lf 927853684363739212) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 8855355985369596788782) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 891810593559330866) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 1044919782924910618) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 8043618164838932889616) (lf 1384489) (lf 1384489)) (node (lf 117661570228418) (lf 9298239989218691383372) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056857) (lf 1126035157578367094) (lf 1056857) (lf 1056857)) (node (lf 3473761) (lf 909824986230177828) (lf 3473761) (lf 3473761))) (node (node (lf 11879702697) (lf 9297996768450533867548) (lf 11879702697) (lf 11879702697)) (node (lf 44535523139655) (lf 17247272974) (lf 44535523139655) (lf 44535523139655)) (node (lf 69276749652014) (lf 9076707888363561631756) (lf 69276749652014) (lf 69276749652014)) (node (lf 927831143637172248) (lf 9224281855247157641254) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 29139004497941) (lf 981880387217866798) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 9297942734051098345516) (lf 16711622825) (lf 16711622825)) (node (lf 972894631594852500) (lf 108860308766756) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302812229816) (lf 7305604288900155785236) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 116559172321364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466977) (lf 9150422829054728552500) (lf 466977) (lf 466977)) (node (lf 122610245066907) (lf 945863679390810145) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 7305712378589747757082) (lf 3490073) (lf 3490073))) (node (node (lf 376876) (lf 8855139800492854706200) (lf 376876) (lf 376876)) (node (lf 14564270279) (lf 1135023662786642004) (lf 14564270279) (lf 14564270279)) (node (lf 1876131) (lf 7453151215494289850380) (lf 1876131) (lf 1876131)) (node (lf 3539321) (lf 1071965570347876388) (lf 3539321) (lf 3539321))) (node (node (lf 837769598330101922) (lf 6862945487022662680606) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 131406606491851) (lf 130850541649934) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991730552880) (lf 909811792090447886) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 927831143905607708) (lf 8781532982476628590642) (lf 927831143905607708) (lf 927831143905607708)))))) (node (node (node (node (node (lf 13020446858) (lf 1080953531236483100) (lf 9002902918560800620594) (lf 13020446858)) (node (lf 31339638579237) (lf 8043555122140730982430) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065200842) (lf 141303753916430) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1153054011731804368) (lf 1125984577425457166) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46182978224149) (lf 819754099167117364) (lf 46182978224149) (lf 46182978224149)) (node (lf 4228341811) (lf 819749698637578284) (lf 4228341811) (lf 4228341811)) (node (lf 65426915254343) (lf 115457378631716) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827377979451) (lf 9224065672569438814228) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386137229) (lf 1135026963804553306) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564849) (lf 918834387998048310) (lf 1564849) (lf 1564849)) (node (lf 120410684874907) (lf 1157559257807093828) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 9076599809669085937690) (lf 3490077) (lf 3490077))) (node (node (lf 401453) (lf 6641539518842936737816) (lf 401453) (lf 401453)) (node (lf 14564270277) (lf 9298239996915272777818) (lf 14564270277) (lf 14564270277)) (node (lf 15638241477) (lf 6125012663782550487052) (lf 15638241477) (lf 15638241477)) (node (lf 3506557) (lf 1044946171204288548) (lf 3506557) (lf 3506557)))) (node (node (node (lf 111061010317451) (lf 954870333990141982) (lf 7453376426261984362564) (lf 111061010317451)) (node (lf 1098981675319574676) (lf 7822257243650597011486) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16174948559) (lf 1157552657516003348) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 945847186716147726) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14362591384) (lf 954863187500105782) (lf 14362591384) (lf 14362591384)) (node (lf 1126004372998078618) (lf 918828890439909420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14430134471) (lf 801731996492808225) (lf 14430134471) (lf 14430134471)) (node (lf 8389615709) (lf 7748380189865518874644) (lf 8389615709) (lf 8389615709))) (node (node (lf 122608365592731) (lf 7526956208386795044880) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663171) (lf 8043744288718243676218) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 1157540566511796298) (lf 6241755165) (lf 6241755165)) (node (lf 3522875) (lf 9076707896060143026202) (lf 3522875) (lf 3522875))) (node (node (lf 7449485359) (lf 7379409283991684235292) (lf 7449485359) (lf 7449485359)) (node (lf 129207314800843) (lf 76968028651532) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803273) (lf 6567788564747913576460) (lf 136905372803273) (lf 136905372803273)) (node (lf 783715955024183312) (lf 1126034055449444388) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 112711552868493) (lf 1080956280485314600) (lf 9224281872839343685702) (lf 112711552868493)) (node (lf 12282388647) (lf 9298140884738121613342) (lf 12282388647) (lf 12282388647)) (node (lf 981902380739748034) (lf 1157532866709061658) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826975031351) (lf 1044942872669356046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859676187) (lf 1135009371618508858) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 1080958477025542188) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 1071947979437228070) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 8781596016378737475604) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3489988645) (lf 8043492064049366286352) (lf 3489988645) (lf 3489988645)) (node (lf 1026937276964839618) (lf 8855419050058031251528) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967038159) (lf 1157555961688080488) (lf 14967038159) (lf 14967038159)) (node (lf 3424597) (lf 882796790993436708) (lf 3424597) (lf 3424597))) (node (node (lf 3288719405) (lf 7600842270470639566876) (lf 3288719405) (lf 3288719405)) (node (lf 6241755205) (lf 1157552656979132428) (lf 6241755205) (lf 6241755205)) (node (lf 8389238829) (lf 7453367388276404027404) (lf 8389238829) (lf 8389238829)) (node (lf 774708756306296856) (lf 7453376409769309945894) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 1187857) (lf 1116987276527599660) (lf 9076897078030818508882) (lf 1187857)) (node (lf 3825541145) (lf 981877086199955496) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 91270269943844) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950943320) (lf 1098993765584617486) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 981871590655615114) (lf 1135019267223158860) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325111) (lf 9298086850338686091310) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905995) (lf 945853789087875122) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 6567788572444494970906) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786848227364) (lf 5829873772398985314328) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 57730333745223) (lf 9150548944137946316878) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827025) (lf 801717702841450508) (lf 1827025) (lf 1827025)) (node (lf 3408241) (lf 891820483057057828) (lf 3408241) (lf 3408241))) (node (node (lf 16174686381) (lf 8043735265026314502172) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 97865192325134) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407411798191) (lf 81366276538382) (lf 131407411798191) (lf 131407411798191)) (node (lf 734173611149213724) (lf 9224317884044176670758) (lf 734173611149213724) (lf 734173611149213724))))) (node (node (node (node (lf 11342651537) (lf 774708756708950046) (lf 8560199075189475590194) (lf 11342651537)) (node (lf 64324987412501) (lf 6862972508620426952734) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465229) (lf 88520618442772) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 108856349065230) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117110136316053) (lf 927840490224205876) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924949019) (lf 9297996777246626889772) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215151174) (lf 141302814277668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68177976049722) (lf 891794094777729044) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 846764701413228684) (lf 1135039060579942512) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548465) (lf 9298239977124063477814) (lf 1548465) (lf 1548465)) (node (lf 999919527894007962) (lf 909835981346619425) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440927) (lf 7748515301152875118618) (lf 3440927) (lf 3440927))) (node (node (lf 499757) (lf 7527046284777389129752) (lf 499757) (lf 499757)) (node (lf 1663051) (lf 1135026961321525338) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 9224065668171392303116) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408255) (lf 1126010965704917028) (lf 3408255) (lf 3408255)))) (node (node (node (lf 42334217707533) (lf 1116982328389730334) (lf 7748542345840383574084) (lf 42334217707533)) (node (lf 65424767508531) (lf 9150422816960100646942) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432081) (lf 1157559254585868308) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461493) (lf 1107976775717404686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 1116992774085738550) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9150539918246993887276) (lf 4094124061) (lf 4094124061)) (node (lf 16577716439) (lf 1157532867514368038) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792889672658288700) (lf 9224119715764967358484) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270365) (lf 5829873768000938803216) (lf 270365) (lf 270365)) (node (lf 46184589230149) (lf 9298140900131284402234) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087631) (lf 1157555959674814538) (lf 6376087631) (lf 6376087631)) (node (lf 3473729) (lf 9076743924857162055706) (lf 3473729) (lf 3473729))) (node (node (lf 7449468943) (lf 7895918118056491204636) (lf 7449468943) (lf 7449468943)) (node (lf 8634058123378647646346) (lf 76968230133772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621449416) (lf 7748380185467472363532) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 900809545336029200) (lf 7748434242956652068902) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 918828891648401546) (lf 783720904101576748) (lf 9003083073541012045894) (lf 918828891648401546)) (node (lf 135802505322663) (lf 1134993975972691998) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1157533966220705818) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 909835981346619406) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 49481915793435) (lf 927851485340483656) (lf 49481915793435) (lf 49481915793435)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 1157559255793827878) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 9224470996535902896148) (lf 1056895) (lf 1056895))) (node (node (lf 3154452519) (lf 6862963493724590800912) (lf 3154452519) (lf 3154452519)) (node (lf 5839069255) (lf 8855365009061525962828) (lf 5839069255) (lf 5839069255)) (node (lf 778333) (lf 1157562558757945448) (lf 778333) (lf 778333)) (node (lf 3359067) (lf 1044926379994693668) (lf 3359067) (lf 3359067))) (node (node (lf 3288703017) (lf 7379535384781250838556) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 88520618311694) (lf 112713566560397) (lf 112713566560397)) (node (lf 8322121772) (lf 8560181039900245147660) (lf 8322121772) (lf 8322121772)) (node (lf 810737553325326360) (lf 9076689888258703278118) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 10035389090458612408334) (lf 819750800632234030) (lf 9224471046013926146158) (lf 10035389090458612408334)) (node (lf 12416639145) (lf 1134999473530830888) (lf 12416639145) (lf 12416639145)) (node (lf 117112149942421) (lf 141299189956644) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955257345633878072) (lf 1099009158747635726) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 1117005968225271886) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 8855419035764380090414) (lf 12819292319) (lf 12819292319)) (node (lf 50033349713947) (lf 1157559256599134258) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457297) (lf 7748380193164053757978) (lf 3457297) (lf 3457297))) (node (node (lf 128105521160359) (lf 6641530511643681980440) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 9298239990318203011150) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 1071933684510212108) (lf 2105561) (lf 2105561)) (node (lf 3506545) (lf 1071964470836232228) (lf 3506545) (lf 3506545))) (node (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 141300532297742) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436039342) (lf 1071938082556772366) (lf 131957436039342) (lf 131957436039342)) (node (lf 783715955829489692) (lf 9076870032243798425638) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 11275534480) (lf 810737553727979550) (lf 8560235103986494619698) (lf 11275534480)) (node (lf 134702859460787) (lf 783713205037154334) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448841) (lf 1157522970701611028) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 130849265975310) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087519273109) (lf 1080962877555081268) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001394393243) (lf 9150485875051465343020) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748167) (lf 141303216980004) (lf 119311441748167) (lf 119311441748167)) (node (lf 138555311341786) (lf 1071938082556903444) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 52228882915343) (lf 136350381621368) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9298059835337991585850) (lf 1515681) (lf 1515681)) (node (lf 6241869909) (lf 1157540566243360838) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 9224254827052323602458) (lf 3424553) (lf 3424553))) (node (node (lf 103365905588364) (lf 1116976278928293912) (lf 103365905588364) (lf 103365905588364)) (node (lf 6040420427) (lf 1135043453995942008) (lf 6040420427) (lf 6040420427)) (node (lf 65978214719560) (lf 891789696731217932) (lf 65978214719560) (lf 65978214719560)) (node (lf 3539327) (lf 1108000964973576228) (lf 3539327) (lf 3539327)))) (node (node (node (lf 86321394720907) (lf 783718705078321192) (lf 9224317900536851087428) (lf 86321394720907)) (node (lf 65424633258023) (lf 7600977379558972555294) (lf 65424633258023) (lf 65424633258023)) (node (lf 8855378520966094717072) (lf 88521021095962) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982748852) (lf 909824986230177806) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10330573028833030774804) (lf 918836589504331834) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107765) (lf 9150548925446248644652) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 909818394999078950) (lf 5973401685) (lf 5973401685)) (node (lf 140754468946108) (lf 7453376399873705295892) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1319069) (lf 7600761199080276983824) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 9298276008120105762874) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 1157552661676752978) (lf 8523604055) (lf 8523604055)) (node (lf 3375433) (lf 9076843004048964386842) (lf 3375433) (lf 3375433))) (node (node (lf 131404458746023) (lf 9297870667660967264284) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448843) (lf 801729253753634828) (lf 5436448843) (lf 5436448843)) (node (lf 1117024664621220008) (lf 9224119711366920847372) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 963859940119330832) (lf 9224173768856100552742) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 5301739535) (lf 900814494413422636) (lf 8560235117180634153034) (lf 5301739535)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 1157552657918656538) (lf 51132995625029) (lf 51132995625029)) (node (lf 136356019486902) (lf 1098987168514752526) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 120407194837147) (lf 1117002669690388552) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 8855274920576303972398) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 882803394304573490) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 891797393312612378) (lf 2105597) (lf 2105597))) (node (node (lf 95668787273890) (lf 8043555114444149587984) (lf 95668787273890) (lf 95668787273890)) (node (lf 963883583378350274) (lf 8855419052257054507084) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761945) (lf 1157562559160598638) (lf 761945) (lf 761945)) (node (lf 3375457) (lf 1125991174495322148) (lf 3375457) (lf 3375457))) (node (node (lf 7583703081) (lf 8043618171436002656284) (lf 7583703081) (lf 7583703081)) (node (lf 112713499443340) (lf 2416189454) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856700463) (lf 7748542315054057996300) (lf 62129856700463) (lf 62129856700463)) (node (lf 900809545872900120) (lf 8781559997477323096102) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 14027202705) (lf 927837191689322542) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 8043564137036567134252) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771093) (lf 141300398063652) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641107641) (lf 6125012668180596998164) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025421) (lf 981901277938794580) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 1116988373556199470) (lf 516145) (lf 516145)) (node (lf 104576584825608357357895706) (lf 1157533969039278148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 9076545766473557393434) (lf 3408153) (lf 3408153))) (node (node (lf 1044936280432255142) (lf 7600761203478323494936) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035271) (lf 1135020364251758670) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153043564894748832) (lf 666609713080860684) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3449251) (lf 909835981346619428) (lf 3449251) (lf 3449251))) (node (node (lf 3892740147) (lf 1080949680932519964) (lf 3892740147) (lf 3892740147)) (node (lf 131405666967751) (lf 115459526115342) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211025) (lf 801725399422943246) (lf 7584211025) (lf 7584211025)) (node (lf 878304192388087836) (lf 7305793456577180106802) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 109962438312080) (lf 900809546275553310) (lf 8781695112063214223410) (lf 109962438312080)) (node (lf 846777897163571348) (lf 8043600158137004769310) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 5436416017) (lf 909815645347594260) (lf 5436416017) (lf 5436416017)) (node (lf 65978550091828) (lf 801731996492808206) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 14429708441) (lf 837769597188259894) (lf 14429708441) (lf 14429708441)) (node (lf 1126004373065261234) (lf 8043699245025388494892) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976631495) (lf 141303619682340) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135045110511911098) (lf 6567788569145960087572) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 86441664369572614550798350) (lf 5829855753602429288464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 8855364999165921312826) (lf 2105505) (lf 2105505)) (node (lf 6241820749) (lf 1157559257941311558) (lf 6241820749) (lf 6241820749)) (node (lf 3522863) (lf 8781541976481743814682) (lf 3522863) (lf 3522863))) (node (node (lf 12617883788) (lf 6420178592157042720796) (lf 12617883788) (lf 12617883788)) (node (lf 113813212455051) (lf 141302814277665) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803301) (lf 1071933684510392332) (lf 136905372803301) (lf 136905372803301)) (node (lf 734173610343907344) (lf 1126027458379579428) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 112710479093899) (lf 918826693899681832) (lf 7748542346939895201862) (lf 112710479093899)) (node (lf 12416639155) (lf 8043735266125826129950) (lf 12416639155) (lf 12416639155)) (node (lf 5772050515) (lf 747686059164614682) (lf 5772050515) (lf 5772050515)) (node (lf 2023543) (lf 1125997771565187086) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 981886984287633466) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 9298140892434703007788) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 1157540564095877158) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227999) (lf 9002902902068126203924) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1466531) (lf 6420178585559972954128) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 9298077857433082495048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 1157559258746617938) (lf 8523603999) (lf 8523603999)) (node (lf 3359055) (lf 9076897047244492931098) (lf 3359055) (lf 3359055))) (node (node (lf 130854635831471) (lf 8043555121041219354652) (lf 130854635831471) (lf 130854635831471)) (node (lf 6241755211) (lf 1157533965281181708) (lf 6241755211) (lf 6241755211)) (node (lf 137454927306954) (lf 7748434228663000907788) (lf 137454927306954) (lf 137454927306954)) (node (lf 734172511369134104) (lf 8781532975879558823974) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 3154370575) (lf 954857689941966892) (lf 9076870052035007725642) (lf 3154370575)) (node (lf 8120639543) (lf 8855364989270316662824) (lf 8120639543) (lf 8120639543)) (node (lf 48933972254741) (lf 1157560354500165658) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393785) (lf 1071967769371164686) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 102815008776331) (lf 954875282128011340) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 9298077843139431333934) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 891810591411847218) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1071941381091786778) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241189) (lf 7600977371862391160848) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 1080976069211586636) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 1157562559697469558) (lf 729121) (lf 729121)) (node (lf 3490145) (lf 945853783786012708) (lf 3490145) (lf 3490145))) (node (node (lf 11879702673) (lf 837755301054070812) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806795) (lf 91270269943822) (lf 61028331806795) (lf 61028331806795)) (node (lf 61580100878382) (lf 8781695091172493295628) (lf 61580100878382) (lf 61580100878382)) (node (lf 954852741401444376) (lf 8560235097389424853030) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 46731190542357) (lf 1080959579020197934) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 783720901618548780) (lf 16711622809) (lf 16711622809)) (node (lf 1098997070630109332) (lf 141300532297764) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302006923448) (lf 7748326146669990330388) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736230924) (lf 1080981569252753494) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 401441) (lf 8855419039062914973748) (lf 401441) (lf 401441)) (node (lf 138003676356811) (lf 1157540566109143108) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522841) (lf 7453286331179692605466) (lf 3522841) (lf 3522841))) (node (node (lf 475180) (lf 702645113209454616) (lf 475180) (lf 475180)) (node (lf 15638012103) (lf 8855419057754612645974) (lf 15638012103) (lf 15638012103)) (node (lf 1925283) (lf 7748299120674179547148) (lf 1925283) (lf 1925283)) (node (lf 3375485) (lf 1098987168514752548) (lf 3375485) (lf 3375485))) (node (node (lf 100067639189666) (lf 8043537107742221467678) (lf 100067639189666) (lf 100067639189666)) (node (lf 131406606491847) (lf 141303216979982) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192074449) (lf 945840589646282766) (lf 132507192074449) (lf 132507192074449)) (node (lf 954852741669879836) (lf 9076680887656518287410) (lf 954852741669879836) (lf 954852741669879836)))))) (node (node (node (node (node (lf 319503) (lf 1134996726765027356) (lf 9076689894855773044786) (lf 319503)) (node (lf 33538661834789) (lf 8855211861385427648542) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071978771065200838) (lf 141304022384654) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1153054011731804336) (lf 91262015537166) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 46182978256917) (lf 837768497676632116) (lf 46182978256917) (lf 46182978256917)) (node (lf 4228341787) (lf 7527109346167288709164) (lf 4228341787) (lf 4228341787)) (node (lf 65427317907539) (lf 141301337702436) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727731871803) (lf 747678904554389524) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6936696433977169445004) (lf 119857707204698) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564833) (lf 7896134305132256542774) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 1107993271278157892) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522845) (lf 9224173762259030786074) (lf 3522845) (lf 3522845))) (node (node (lf 4094009381) (lf 6862900447727854010392) (lf 4094009381) (lf 4094009381)) (node (lf 15638012101) (lf 1080983765792981082) (lf 15638012101) (lf 15638012101)) (node (lf 16443547845) (lf 6567734521552385032204) (lf 16443547845) (lf 16443547845)) (node (lf 3539325) (lf 1071967769371164708) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155085) (lf 963859941058854942) (lf 7748524331441874059332) (lf 1155085)) (node (lf 1098981675520925844) (lf 7896044219945569435678) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448465) (lf 1157555956050935828) (lf 14027448465) (lf 14027448465)) (node (lf 136905641205973) (lf 1044926379994693646) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14362787992) (lf 963870386754863158) (lf 14362787992) (lf 14362787992)) (node (lf 1548349) (lf 8855364991469339918380) (lf 1548349) (lf 1548349)) (node (lf 16577650899) (lf 1157522971909570598) (lf 16577650899) (lf 16577650899)) (node (lf 8389615677) (lf 8781397857995132813332) (lf 8389615677) (lf 8389615677))) (node (node (lf 999903581619609754) (lf 7600743184681767469072) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1728707) (lf 8855401027962940342330) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 1044946175029739594) (lf 8389369885) (lf 8389369885)) (node (lf 3375425) (lf 9224281848650087874586) (lf 3375425) (lf 3375425))) (node (node (lf 3154436111) (lf 7526983236581629083676) (lf 3154436111) (lf 3154436111)) (node (lf 120410416439435) (lf 88520081391628) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 7231871351402665394188) (lf 136905372803241) (lf 136905372803241)) (node (lf 810737552788455440) (lf 7231925408891845099558) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 112711552966797) (lf 1116985077504344104) (lf 9076743949046417866822) (lf 112711552966797)) (node (lf 135801968418983) (lf 981871588641816606) (lf 135801968418983) (lf 135801968418983)) (node (lf 117661972979906) (lf 891797393312587802) (lf 117661972979906) (lf 117661972979906)) (node (lf 69277286588502) (lf 1071964470836232206) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 50031738724379) (lf 102265521160250) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 9298276000423524368428) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 1157555957258895398) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186097745982) (lf 9076870022348193775636) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3490021413) (lf 8855148803294062952464) (lf 3490021413) (lf 3490021413)) (node (lf 1630279) (lf 9298239987019668127816) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1157559260223012968) (lf 14967038111) (lf 14967038111)) (node (lf 3359063) (lf 891803990382395428) (lf 3359063) (lf 3359063))) (node (node (lf 3288719401) (lf 8043564128240474112028) (lf 3288719401) (lf 3288719401)) (node (lf 5167947789) (lf 1157555955514064908) (lf 5167947789) (lf 5167947789)) (node (lf 8322416716) (lf 9076680866765797359628) (lf 8322416716) (lf 8322416716)) (node (lf 878296495538143256) (lf 7748524314949199642662) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 10035244966473436872716) (lf 1135001675037114412) (lf 9224480037820018114642) (lf 10035244966473436872716)) (node (lf 8120639529) (lf 9298239969427482083368) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771155) (lf 91268122460196) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943288) (lf 1108000964973576206) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983952629915) (lf 112161125810252) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 927837189206294574) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195859) (lf 1157540564901183538) (lf 67626341195859) (lf 67626341195859)) (node (lf 3375377) (lf 7231871359099246788634) (lf 3375377) (lf 3375377))) (node (node (lf 11879653543) (lf 6198808653873847435288) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095364) (lf 963883578411368526) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2105567) (lf 882782497342078988) (lf 2105567) (lf 2105567)) (node (lf 3441009) (lf 909834881834975268) (lf 3441009) (lf 3441009))) (node (node (lf 11879653521) (lf 9298113862040845713436) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330891) (lf 107762944606222) (lf 61029271330891) (lf 61029271330891)) (node (lf 131957436268750) (lf 747678904554258446) (lf 131957436268750) (lf 131957436268750)) (node (lf 878288799225069596) (lf 8781695105466144456742) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 13490135185) (lf 878296495940796446) (lf 8781560004074392862770) (lf 13490135185)) (node (lf 31339638464533) (lf 7600842271570151194654) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 141297176576020) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 111055640756238) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 117110136348821) (lf 117110136348821)) (node (lf 8254873627) (lf 7527172396562072010796) (lf 8254873627) (lf 8254873627)) (node (lf 12617996333166656897094) (lf 130849265975329) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69277487677498) (lf 909808493555646484) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 846764701413179532) (lf 131952335110256) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1548449) (lf 1080963974583681078) (lf 1548449) (lf 1548449)) (node (lf 1126021967331868826) (lf 909835985037639750) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473695) (lf 8560172040397571784730) (lf 3473695) (lf 3473695))) (node (node (lf 368653) (lf 8043618169236979400728) (lf 368653) (lf 368653)) (node (lf 50033081294923) (lf 9298276037806919712880) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 747674506507878412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3441023) (lf 1044950569250865188) (lf 3441023) (lf 3441023)))) (node (node (node (lf 42334217805837) (lf 1134996726899245086) (lf 9224281871739832057924) (lf 42334217805837)) (node (lf 65424767508519) (lf 9297996769550045495326) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 1107974028952256532) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 1125991174495322126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056276323049492) (lf 100066497904694) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 8389107771) (lf 9298113870836938735660) (lf 8389107771) (lf 8389107771)) (node (lf 16577650887) (lf 891803996489564198) (lf 16577650887) (lf 16577650887)) (node (lf 139105067245757) (lf 7305712375291212873748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 6346382602065745772560) (lf 270361) (lf 270361)) (node (lf 5100863557) (lf 981886981804605498) (lf 5100863557) (lf 5100863557)) (node (lf 8523604059) (lf 1157559258209747018) (lf 8523604059) (lf 8523604059)) (node (lf 3506497) (lf 9224317877447106904090) (lf 3506497) (lf 3506497))) (node (node (lf 61026049777679) (lf 8043492070646436053020) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634058124478159274122) (lf 88520081571852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621449384) (lf 8781397853597086302220) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 918823943845543952) (lf 8781451911086266007590) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 918828892453707914) (lf 810742501865848876) (lf 9076870049835984470086) (lf 918828892453707914)) (node (lf 16577454263) (lf 7895981175048344272936) (lf 16577454263) (lf 16577454263)) (node (lf 48933972369477) (lf 909815645750247450) (lf 48933972369477) (lf 48933972369477)) (node (lf 16645021910) (lf 945864778902454286) (lf 16645021910) (lf 16645021910))) (node (node (lf 49481915809819) (lf 963880282359513160) (lf 49481915809819) (lf 49481915809819)) (node (lf 16980091037) (lf 9150404811357684154414) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 1107976778603741222) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 747682203089272858) (lf 1056893) (lf 1056893))) (node (node (lf 3691372583) (lf 7527046280379342618640) (lf 3691372583) (lf 3691372583)) (node (lf 5839118407) (lf 9298086866831360507980) (lf 5839118407) (lf 5839118407)) (node (lf 778329) (lf 1157559260625666158) (lf 778329) (lf 778329)) (node (lf 3391835) (lf 1071947978161569828) (lf 3391835) (lf 3391835))) (node (node (lf 3288702993) (lf 7527109337371195686940) (lf 3288702993) (lf 3288702993)) (node (lf 114362968260804) (lf 88521021014030) (lf 114362968260804) (lf 114362968260804)) (node (lf 1957999) (lf 8781541968785162420236) (lf 1957999) (lf 1957999)) (node (lf 819744752580083736) (lf 9224263840848648126502) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 10035389090458612408332) (lf 837765199141748782) (lf 9224480056511715786868) (lf 10035389090458612408332)) (node (lf 12416639129) (lf 6862972516317008347180) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319253) (lf 107756703219745) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 1108016358136594446) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 1135020366734786638) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 9150666020136072118318) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694811) (lf 1157560356110778418) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490065) (lf 8560036932408750424090) (lf 3490065) (lf 3490065))) (node (node (lf 15637749927) (lf 6862891440528599253016) (lf 15637749927) (lf 15637749927)) (node (lf 119310502125765) (lf 1080977168723214414) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 1098955282677088268) (lf 1777825) (lf 1777825)) (node (lf 3539313) (lf 1098986069003108388) (lf 3539313) (lf 3539313))) (node (node (lf 32439284441139) (lf 9298140883638609985564) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 111055640731662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407344681134) (lf 1098959680723648526) (lf 131407344681134) (lf 131407344681134)) (node (lf 810737553593761820) (lf 9224443984833743274022) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 13423018128) (lf 819744752982736926) (lf 9002956961756329164850) (lf 13423018128)) (node (lf 134702322573461) (lf 6862999530218191224862) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965261) (lf 882786895388745748) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 134148203511822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116560313385109) (lf 1116991674574110772) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001528610971) (lf 900814491930394668) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384979) (lf 134148203511841) (lf 14564384979) (lf 14564384979)) (node (lf 138555311341754) (lf 1098959680723779604) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 52231030431771) (lf 138549404876924) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 900822188511789114) (lf 2105529) (lf 2105529)) (node (lf 6241869901) (lf 1157552660871446598) (lf 6241869901) (lf 6241869901)) (node (lf 3506473) (lf 7453376403172240179226) (lf 3506473) (lf 3506473))) (node (node (lf 12617908397) (lf 1134990677437808664) (lf 12617908397) (lf 12617908397)) (node (lf 6040436811) (lf 88520619204628) (lf 6040436811) (lf 6040436811)) (node (lf 65978214719528) (lf 909804095509135372) (lf 65978214719528) (lf 65978214719528)) (node (lf 734170311808974864) (lf 1126015363751493668) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 95117487743115) (lf 810740302842593320) (lf 8781695121958818873412) (lf 95117487743115)) (node (lf 65425170161703) (lf 8043708244528061857822) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 84671052677146) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 945853783786012686) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1253525) (lf 927843788759089210) (lf 1253525) (lf 1253525)) (node (lf 4094009373) (lf 9298122878036193493036) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 1157536166049300518) (lf 5973401673) (lf 5973401673)) (node (lf 140754468896956) (lf 7748524305053594992660) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1319065) (lf 8043483056850111528976) (lf 1319065) (lf 1319065)) (node (lf 125907840344261) (lf 1116994970625966138) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 1157555960211685458) (lf 6376054815) (lf 6376054815)) (node (lf 3424585) (lf 9224416956638909235226) (lf 3424585) (lf 3424585))) (node (node (lf 104465417232550) (lf 711654511487467548) (lf 104465417232550) (lf 104465417232550)) (node (lf 51132458688581) (lf 882794047046451212) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846282987) (lf 7231925394598193938444) (lf 16846282987) (lf 16846282987)) (node (lf 1080953530431176720) (lf 7305793449980110340134) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 25840603766799) (lf 918828892922937388) (lf 9002956974950468698186) (lf 25840603766799)) (node (lf 3825655861) (lf 837761898123837480) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 1071945232335880218) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577642678) (lf 1107994367903711246) (lf 16577642678) (lf 16577642678))) (node (node (lf 102814874558603) (lf 1135017068199903304) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341883) (lf 9297996778346138517550) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 1157532868319674418) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 909811792090529818) (lf 2105593) (lf 2105593))) (node (node (lf 100066833784994) (lf 9297933711458680799248) (lf 100066833784994) (lf 100066833784994)) (node (lf 113263121064130) (lf 9298140910026889052236) (lf 113263121064130) (lf 113263121064130)) (node (lf 761937) (lf 1157560360539963508) (lf 761937) (lf 761937)) (node (lf 3408225) (lf 882803388063301668) (lf 3408225) (lf 3408225))) (node (node (lf 7583703057) (lf 8855274910680699322396) (lf 7583703057) (lf 7583703057)) (node (lf 114362968211596) (lf 10804822030) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826438094895) (lf 8781559983183671934988) (lf 69826438094895) (lf 69826438094895)) (node (lf 918823944382414872) (lf 9002920926362240368678) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 936845490254913676) (lf 954858789453594670) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622837) (lf 8855220876281263800364) (lf 16711622837) (lf 16711622837)) (node (lf 134704470204565) (lf 108856349065249) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360920) (lf 6567734525950431543316) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127537679366701088780) (lf 1117009266760155220) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516129) (lf 1135002772065714222) (lf 516129) (lf 516129)) (node (lf 122610245066955) (lf 909834887673495620) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 9224119719063502241818) (lf 3424537) (lf 3424537))) (node (node (lf 3959808045) (lf 7895909108658213191704) (lf 3959808045) (lf 3959808045)) (node (lf 14027399367) (lf 9298239993616737894484) (lf 14027399367) (lf 14027399367)) (node (lf 1925349) (lf 6567707499954620760076) (lf 1925349) (lf 1925349)) (node (lf 3473785) (lf 945864778902454308) (lf 3473785) (lf 3473785))) (node (node (lf 3892756531) (lf 1116978477951549468) (lf 3892756531) (lf 3892756531)) (node (lf 122609439695047) (lf 141301337702414) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584161873) (lf 882790193923571726) (lf 7584161873) (lf 7584161873)) (node (lf 900809546141335580) (lf 7453367409167124955186) (lf 900809546141335580) (lf 900809546141335580))))) (node (node (node (node (lf 10403029131) (lf 918823944785068062) (lf 9076843017243103920178) (lf 10403029131)) (node (lf 1098981675520925874) (lf 7379535385880762466334) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7583965201) (lf 945837291111456788) (lf 7583965201) (lf 7583965201)) (node (lf 68177573347380) (lf 882796790993436686) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 14429905049) (lf 900819991971561526) (lf 14429905049) (lf 14429905049)) (node (lf 9224227824150620029082) (lf 8855355984270085161004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653068499) (lf 141303753916452) (lf 135804653068499) (lf 135804653068499)) (node (lf 138004414546106) (lf 7231871355800711905300) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 10551960982613844549646) (lf 6346364587667236257808) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 927843786276061242) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369941) (lf 1157560357452955718) (lf 8389369941) (lf 8389369941)) (node (lf 3391797) (lf 9002902905366661087258) (lf 3391797) (lf 3391797))) (node (node (lf 103365905588364) (lf 6641539521041959993372) (lf 103365905588364) (lf 103365905588364)) (node (lf 129207314784459) (lf 141303216980001) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835899593) (lf 1098955282677268492) (lf 136904835899593) (lf 136904835899593)) (node (lf 878288798419763216) (lf 1099009158747635748) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 112711552835723) (lf 927833893154439208) (lf 8560199086184591867974) (lf 112711552835723)) (node (lf 12416639143) (lf 8043744273325080887326) (lf 12416639143) (lf 12416639143)) (node (lf 6040485971) (lf 1157516374034399258) (lf 6040485971) (lf 6040485971)) (node (lf 69827109511255) (lf 891820483057057806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416393365) (lf 981891933633462330) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 981879285223211052) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 1157552658723962918) (lf 8120901717) (lf 8120901717)) (node (lf 69826975227967) (lf 9224263830953043476500) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 29140078370853) (lf 6641539514444890226704) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965122) (lf 8855365006862502707272) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 1108000967859552338) (lf 14967070935) (lf 14967070935)) (node (lf 3457359) (lf 9224470999834437779482) (lf 3457359) (lf 3457359))) (node (node (lf 1071961176731410598) (lf 774704906270769180) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5167996941) (lf 1157536164304470028) (lf 5167996941) (lf 5167996941)) (node (lf 8389533773) (lf 8781451896792614846476) (lf 8389533773) (lf 8389533773)) (node (lf 878287699444989976) (lf 9002893904764476096550) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 5301854223) (lf 963864889196724268) (lf 9224480033421971603530) (lf 5301854223)) (node (lf 3825639465) (lf 9150512894450206359592) (lf 3825639465) (lf 3825639465)) (node (lf 64327135043605) (lf 1125988427864424474) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295513) (lf 1126010965704917006) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120407194820747) (lf 963882481382768716) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 8043708253324154880046) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278219) (lf 1157533967831318578) (lf 51133398278219) (lf 51133398278219)) (node (lf 3482023) (lf 1098962979258662938) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128485) (lf 9298239956233342550032) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 9298276018015710412876) (lf 48933166964805) (lf 48933166964805)) (node (lf 663585) (lf 693631310173945868) (lf 663585) (lf 663585)) (node (lf 3514795) (lf 1044932977064558628) (lf 3514795) (lf 3514795))) (node (node (lf 16174686383) (lf 7822338307344378200092) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139599) (lf 91268122460174) (lf 44535523139599) (lf 44535523139599)) (node (lf 69276682272814) (lf 9076842996352382992396) (lf 69276682272814) (lf 69276682272814)) (node (lf 963859940656201752) (lf 8781596026274342125606) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 46732801155093) (lf 1116988376039227438) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 9297969755648862617644) (lf 1531963) (lf 1531963)) (node (lf 1098997070629994644) (lf 141300800765988) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445854496202495295672) (lf 8559982885914686996500) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86322065875085) (lf 1117010366271782998) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 1080962875072053300) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245001371) (lf 1157552660737228868) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 7748434236359582302234) (lf 3375389) (lf 3375389))) (node (node (lf 475182) (lf 6198817661073102192664) (lf 475182) (lf 475182)) (node (lf 128107132035269) (lf 1080981566769725526) (lf 128107132035269) (lf 128107132035269)) (node (lf 1597603) (lf 8781316788803793485836) (lf 1597603) (lf 1597603)) (node (lf 3391869) (lf 1107994367903711268) (lf 3391869) (lf 3391869))) (node (node (lf 102266662445218) (lf 6420241643651337650206) (lf 102266662445218) (lf 102266662445218)) (node (lf 8781650092566125297862) (lf 134149076582414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074417) (lf 1044919782924828686) (lf 132507192074417) (lf 132507192074417)) (node (lf 963859940924637212) (lf 7453376416366379712562) (lf 963859940924637212) (lf 963859940924637212)))))))
set_option maxRecDepth 524288 in
private def p35990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b743a286e1047230fc4589185013e0f3c5bf832908ee12e42318b788dc31b5436c8b930dae2e44308861316f2023457f4693804e1b6448789110ace0c7418d83110612001400f802122c244844fa8a4b16de08e4458809f16fe14dc37080c501862e1c5998511053642043498245036e2f8457985e90dcb06b466346e18daa1b645c982bb0a4e04b43658311061203ec37f87050dca1b84384878502361ab416a868105422cca11cc6d50db22e4c15d8527025a1b2c2b382db047203ec37f87050dca1b84384878502361ab429886810a222e1a11cc2db0dae1b645c8825d0daa2e4c15d85270d96159c1888309018a030c5c38b330a220a6c340908103da1ab411c877d0f161c8261fc6d50db22e4c15d8527063a448452586d717221b2c2b383110612316c60080c50186044c5c38b330a220a6c340908103da1ab4666877d048a1b94458872104ba08e25b7c6d9063a448452586d51726244436b8b910ada159c18b83110c1e18443098b7915fe11f41108b6f0156112c12281f90a222ccc84080c3187d2dbe36c831d2242292c2b88567088612945c38401018a2dbc5e98c5107ca31328b0c6d50db22e4c01e803b22c22a9287cd0f901f5467e2b88701232a009c1eb519d84d219a405a919b8ef241de3af86fa9967466c659836120ee32fa659ccb30352346a8cdcd01035232b28cccd171a520f8c6a2519784a219428cac2bb01f9464e131866ca323158403586df0eb5463e8c58754a2930c74188914901251bb637b87750eb11b7e36f86eca31b1b8c3a9518b8f161c228c4c0b7132d461e2528446a2af02d48ab80fca30b2a948c1d15122c5460636b864f22ff120421e517d8ae20c7418d8017006a01da8bdc6d722e945e609d8217048a07f28bbc01f224145d6257864ea2e702dc05351718dae1b542bd8634a2df0d341985165864245328b1c6d90daa458c8b28b92a2db1b5c36a82170c6945ae2758440a2d334241dc8d30a2cf1b5c36a8635011e18ca8b2c5c31595458e36c85bf22c31714562514d88ee45328afc3870681457636c86d702de16ba378c6e30de12a968a88aa4a2b709fc0be4b5da21e042a552c6d916ba1b545b085c115491dde3bb866ca2b312e433651578e021e0437a51558dbe1da28a9c0370009454618d8311032d450e36c86d70b5e004c2d651338cda0dac3bb8b0f8ed61ce2582c07908fd2a16371871891631b6458786d5162216fc58285c1150a22bc45891432265453e18d831103350d0e1a190e90b0e351a8a6c5870689452e0108004a29304348a3c0230009451603786eb0dba1bdc0595143807e00128a0c1d7083e01ba89fc4f11a4944f609780b48eff1e043bf46fd8dc61bf2618cc310cb6309289dc7010db61bd405a51399ab20a2c6765137a21e0a8289ac0b7014544ce36c8b0f0daa2c4418d83110b82066c5425131827a0a64100512f8af60802896cd2107c63552895c4a506b544a61088146a24f0364086512585d2037409351238b4e19fa1adc32306b544062b39100a2430c242b3812681af035c002511f8b0a0d1288ec01f009943de2b090f708c544662b091190d89446e2b086c9223343bc3aa4bb9826a2ee288bc7890f161df288ac13505820b9418f5113888e1432839c313060641ca888c1d90335443e00f8004977315042ba460d8db210bc3064bb7976e2ee418f510d8db21832394c72905fd442e1fe8574a21317cc2ee5105884644142ba510786420d0a878d0f105fd44161b78400a2070c8c00251018802101c2dc85e8a1ff16f42c049958d9a1b444ca50fd8dc61d8287dc6dd0ee543e62b087010f021d5a87bc7570e871e043a1475d8dc21d742b050f58ac61002879c2ff0d9243c639390ef8f161e22876c3990a193e5e7cb84ed1f191c7e3c0871ea1d731d4638831ea1d316141a150e7897e118a872c5ab0cfd438e5d88baf063d32866508ca3063d4386162821ea1bf0b140f0831ea1bb0a247d350db85ca0a6a868c32121a11c8e3c58722a1b316dc2c0435586460d52364c6cd0d91435e367852705fe03f439490d58f021c02396c6d30bf60bfc3b4876b0e59434e36786d30b91434623684488e8f1e2c3a350cf8ec643363c5873ca1971b6436a8b750ba62db256ec6d514f62b72864c1a702fd431e1ec8396a10342042db81490db20c6c18490c5836e17a2861c3e5072d430636c85e6a17f082c0a3508384fe41e2840d0810daa420c34b50bd864a0f341a250bb88ae10fa066c0ef019942e62408440a16f17dc2ca50b585124292859c1a902f542c622b8332a15f0e8400250ad85361a5a855c15d028942a66a883e31a3d429e1df8394a14b08d40fb50a38dae1b5418b83110c6a427c10e50a1841607d284fc6d70daa11bc319509d841a07d284dc3b1072942663228af4a117190c5b9508987c60e5a53dc6d90daa422c53d50818daa16ec8418699211213740a48309063606e41ca90990352420284cd08b02f5425e1dc8394a12b1b5c251864ea1270a240fb5091866a0f3a847c6d7211b129c327508b8db21b542e185c515e1422669681a902f6421e0c58c7e94f729ec2df8a76a10709fc83c9082a10b0f8c2ee508384fe05fc840c1a717f941fe0c58c94a0fb1294225507b8b8617145c25079835205fa83bc1a91a8941d669b81a9197941ce09d81b6a0e3106c0ea85910bf5) (ReplayFast.packedGroup 6 0x1b5c5ca82390d960ca45c886671696106c2c684c3184a34d4558836b05e60be412e826704d21cd439d8737162229b44cb878b0ebe1dd400687090ef21bac4b1809f013619940378b81149a03bc243811a8ccf1b544fc86d50dae2e54333826704d229b400989968ccf0dcc5c8803f0c1e1b5436b8b9504721b2c3338997098e2edc2c78a6d0022258c0eb841f188219a46638b61066a2dec03e8c2316ba306a663c12d00564512620c239083e075c36a86d7172a131c09687730ef21dd43af86eb0df601bc05a802b00fa2d8419a8b7a976f1b5436b8b950cce265c2638b8d825a183c365866d0ef21d7c37d80b28ccf0dcc5c8812d0dba183c36a86d7172a08e4365800f0026258c53681d7083e163c69a8d1716ba199c3b986330eea0cd43758b61005601ba5aec6d50ada159c31e848909622e02558c41b0b1a130c8994a698dba1b5c36a8701840618d236ec6d50dba454456546dd8daa1c0401f891712320c741888b5d0e02160c0c085870ae21c141e7802100921b544fc86dd0c622c0401f86d7172a08e45348b4b0b1a3234612813f00f629b4006899694d3160c36a86d7172a08e400886dd14da18c42c78b01027e3232382c6d50472170c5b047018b0e453c5db8c5a8dbb1b5436b85830b0e2e5411c85710ada454456587050dba1b5448c91868dbb160c2c3803f0daa1b5c5ca82390ae215b423d8b7b01ee16342c78b4b14da0e2c0098011132e258c0eb8239083e1b5436b8b9504d212fc01f891712320c7418883a1004e1c8403e8b5d13f103de6128cff08b234d201fc6d5122e24642b89185007e15dc2c38a6922960f3a01fd16d21461b742c586d5123200fc8c28701176e438c0138079122e159c00291670042331c01c89f90a1a29344b180f717191b7636a803f0e021b7456586d7172a08e42b8856d0e0b0e2c5a5858d137d1c0636a86d7188100fe01f914e8dd3160c2c0403fa30a00fc3a240f78472107c0eb81310daa1b2c2b885670a36031407b8c510e0a1c043af87810eda1ba42fd806b0b9e0fac2028b748e8b1b5448b891900091c0e02c8a4c8dbb46141d080270daa4384010803d0dba2b2c3a28703137f062c6464745a30a1b6436b85710b0616b41b883ce8e071b5436b8b95230a08e42b8858d16960dcc1e746dd847226fc8c280790c1e08e436b8571025a149c15d80fd0e06170436e83cf15921d14194847721ce2ac2870d10304721b5487050e384721b5400f800521c3245c2e0886887431b5c36a83a1230a2edc2c38c4188ee18ca1d0c3a10646310261fc13d187d41f625280a4988330c40028c3f862e0c4410e9170986304f40024b3786462cda5dbc57107ad2e462c391a2970f46045b7c44d0c652cce0978269098e02c48cd866c965f1e143af870494d315c4599858093e3161c2c049dd94d227c44ee80c9136d29a65348a31018a2cba59bc37306812cce2c383d695ff0cd41eb4ac5864641f2395c72b051e0a24678491181923182371c6e30e251cae630828b18810e86488831b0612453c3958c5b07420e741d190c1037a0c4418e810d04721b5456289f9137f17044df4ac5863a44842b8831b00ee08e436a8ac50b82258c57b8b750052016c5d44ac584722aac53e8a0b157e17540628c588e5715c43954a5784721b5c59b858f14ad29a606380c3148d27d6147817c8d270dcc00b423984721b6418d831706220c240cf8ac50d26062c87146938db208e4188831b033e1a4a4c9c3b9176d24462b8831b0622008c0cd872b87a6316a349c18f158910662638269016508e636a86d917261b5c5c880270d26264c09784c704d208e457f913b0db2243c4889161000908e636c831108320c74488890f0e562e1c5348005003e042c4fa80210c1e45dc5258027047209144584a6988321b64487891114d2001436c831d0622007c010810b187e27d2534c4190db2243c488831d0622001400f802102162dbc4fa4961986230b236dc6d7048e194220cc6d70db22e44349899304d2131c0978027121e1b545c9891100f22ccc00280b50dea1bdc36d86dd0e021bac8ca89f5007600d401e8ac512c22a940e7841900dd1cae87086d914d20c5c188872b0439455e097915696671b5436c8b930a4e147c4fa808f16f11cae03c86d922ee292c36b8b910d26264c13484c7025e243c36a8b9312221b2c18883090162001437b801f0dba0a6c3958b33055e0b5417f81d3039a258401b8ac4a1c31b648bb8a4b170e1b5c5c88693132609a4263812f0daa2e4c3658317234e01e48cf90e1158a0ae405880a30dee054c36e8af30e560b7c0e282fea33f469c8c280790dae1b645c88693132609a4263812f121e1b545c989110162001437a803d0db627d4049852708ee467a8d3c317062208728d2c6d70ca1468e36b86d508d618ca8d0c7750ded44ee4fa852700f644ec8ca51778db2331c488890f0009333639582fe998f0c748bb4b878db2243c48880050db20c7418d8309003e2e1c0db912115e6292c02b8961007200dc62dd16315492e1e36a86d91726159c1888309003e00845f09081054214446038b330d0e2e1a626c5850b592dfe36c8571220217b23bec33508fd1c8609780b500de1b8637b87750dd51a4e01386d9121e1b545c989110dae2e442b8831d000a1a4c00f802122c201e489089f5149604b429391950e06)) (q (ReplayFast.packedGroup 6 0x29ca488c9111555283e0d3817a932f05dc3428ae4922315c41c683d30db22a645538a730ba629b218ec31b061206f41c6856706220a842888911063a2b4458d81ad141d0c761c685670a220c7489083eb141e28a40318ad292230e342b38511063a448436a895d035a0fac4cb8ae715ca2b7c342891095ef1a0c5464ae98b822c62567c3b107252b2e1b0832e9563063c5e34a6d877e2f1a534ca8b0d0a2af251dc5d70baa08e2507cc5909e235524aecc59051e35524acc95912ba018c4a149f9800e32da4cbc6d9147628e42e98a0e92c713c41ca496196ae2d542e08a9c92332a9436c86d5169a1dde2e88a990b822d3a05ac12d00fa099405a47738c5616023b4c1e300ed1d16567909915d102fe05f8096848704f4121820105d2028a39cc2cf0d691c6621485748bf71b4c2fd4713886201da384c6d504ee189433d410f826a043a382c1e303351c0e2c2915e8df715941e946f98996151421185748def16942d380188ddf04ac20680630ddb15848c7811e8dbb1b4425f85608ccf046c279918d0e251566098802b0a4a03f22abc20b04223aba20cc32708de1122058c5610dda02c20dfc6d90dae0dc4626403f837e1b741be86dd037e00fc36a86d7172a08e42b6831b062e0c4420c82270dde2c042c78a6d02ea0dcc009855908fe265c03f8b7a88331b7436a86d7172a08e420c858f14da06fc1b986d50022258c03c87450aae1b5c3338b94883301e436e86d523121b5436b8b95098e06fc1b985570daa1b5c5ca8269191a2e741ae81bf04721b2c05a874506e61bec67f875f0e2e1db42fd85cf083205240b1832f0b86050a36ec1bf068e1b5436b8b9504722d2c20d858d09860da439c876b0df21b745ce86ef00f21bdc4cb826901691bde36a82390dae2e545a5858d0dba02dc377c03f1a8e323436a831706221dda36ec2390daa2d2c20d86d7172a130c0df83470b1a0da439d875f0ef200fc36c86cb062e0c442d685850dba089c3b9919316011b7636b86d9037e16b42c286d512320d6401f89170ada129423c80b7012645f400246678026265c13484c70e121c8220ccd4517f21b5418d8309197e06bc36e41bf8daa1b5c5ca8239037e16342c78b4b14da1d140098011132e258c0978269098e107c8a2802704721b5436b8b95037e16345a5858f14da00444b1841f0026265c2638269025e15c42b6858b07161d1448b8919063a159c18d8317062205d420c80b50dee1dd4375806d0ab2199c00280932292043420080d10e062dd2333c0270daa0c6c18883350e09156601f86d50dae2e5418b831112c230b41138c0f0db62c041058c14883300fc36a831d062e0c4403c810f044e27e403d8b00837f199c3a28419070e155c36a855912c604c40df875f0dde01bc384c0270daa15c418d831107ae1c160cf8b61005a2b2a0dfc6d50ab2258c3338419070e155c3a286d7172a08e436587170eda17ec2e781bf029205bc536826702c5156636a891712320c742b8831b00ee156438291531595156636a8917123200e40024557807e1b5436b8b9504720c742b8856d063615642ab841f082e258c5b080770022003c0228043004e29b44cb8acb13f2099c15b915700fa1c2220cc6670e8a08e436a86cb063a15c42b6856706362fe41c58d1714d210642fd841f0822105c4b18b7516c201dc1e684008833199c01f8d470e8a1b5436b8b95062e0c443b4876f0ed61ccc38c8419132e004c536826702ca02dc3bbcc25044e084458044198df22e7436a86d708322e523a2c2390daa07540eb8a6d0022258a333c03f0daa1b5c5ca82390d962d2c20d84c30e8a265c05b87771a8e2fe468b8c250cce0dac39d875f0eda29a42fd907103ae29b4006896294d31b542b885670b9e0fb42038b748ccf00fc36a856d0652117c33347778daa1d144cb80b70dae2e545a584c30472106c01f86d90d960c5c18885b502de003411389631602075c13181bf0b9e17ec2d687690b0a1dac3b98776837f15c42b3831b061206fa3a2c6d5122e246405680170e8a00123b9c03f0daa1b5c5ca856d062e0c44113847f160218545bd47458ae20c6c18e80770daa00e401b916316c11c2603c866788fe2dea0dfc407037e199a36ec1bf15ed199e36a8b7504722bdc2ea86d516ea1b6457b85ed00b62ff2332c76d07431d7c37740f783ae107c035403f81ee162c36e803f0c1e1b5436b8b950db21b2c18e831107421c2408789f90e8a265c13484c70cda1dcc3ba86eb0cce04b411c86d506360c444b181d7083e19923a2c0f70dba450a384c0f70dba1b543849143132d1c2601380f70b16183c36a86d7172a08e4365812f04d2131c33687730eea1bac384914112c51c2636b80f707421b7436c8667802216ba332c06f0052067c56543a18dae03dc36e86d90b5903de188803f063a03dc087810b003e1d1207bc6650daa27e409686d7172a08e42b8856d01ee09a426386670b1a163c5a58a6d071600441d08963004e075c20f91448ccf1b5436b8b9501ee131c1348b8d13f103de33286d513f204b401f860f0dae2e5411c86cb0ae215b44cb86670716003c00983a112c629b401381d7083e163c133806f01ee1bbc252875f17021de48ac4667807e1b5453486dd0dae2e5411c8b4b0b1a18cc2268085184903de36a856d08f603dc5bd46658daa27e4096803f0c1e) (q (ReplayFast.packedGroup 6 0x433610181fe988b13b422041a38346062c0be8b3383de051a0d1c18b0d02068c0bd46678256199a3c5c6d123391e0609690d686870c841a147758046311205ac4c101691d863688b328ebf1b5c891475b84e6437a399c6d721c919b6368866c8cd71b4433540fb825a03ea07cc12d01f103f609680fc8d8b1b3436246c78d9a1b1a360c6cd0d811b0e36686c280cf04c40334069826201a2334c6d10cd101be098806e80d704c403540af825e02ba059c12f01651ab636786ac8e4b1ccc392471d8e661c72383c7330e0d1d2e3af874a8e771d7c39d47118ebe1c423a4c7750e911cde3ba87368e9f1e043a7474d8f161d322b0c7610ac11d663ad85608eaf1d642b047558eae1582397c7550ac10bfe39782fe823304ac08c411b8256046a08ec12b023901b6098806c823f04ac08f4c258b76309239cc6d50e711da609c87688e2704e438940f7826203da865c321223d42de09a9126a0e304cc8924cc5864243a23c4ca3b2195042e09a810a86830c841a04077827201da084c1350211041e09a8106821b04d408643ab864a0eaa305c6d90c15182636c86088c0f1b6430346058db2181219fc321067d0d161908344888f0c9c2234445864e11123a0c6d320e10cf6190833c86b30c8c1ac435786460d5a224c3270891112e193844a87530c941d443af864a0eba0aac13b02a90eb619283ac8d6f1b5435b467f8dae19fa100c13d0401055e09d815682b304ec0ac467d8dae19f233dc6d70cf519e636b86788cef1b5c33b41fd827a07f20fdc13d03f507fe09e81fe824f04cc09346b58daa1ad2359c6d50d651ac636a86b08e070c8438147158eea1c52393c6a10d39068e0c581f703e6081410582090e4e07cc10181f7050a0a0413f8feb034610f43248441089a196426e86390e6315dc34f41a3998a3304243848909063f24191874109be38a40d182ff0f121cc42e687330f0e1ab23a0c43f072a1d0428e81a30f111c9e13f81a10316455c393500d8b960e4c664c5f107b217aa3c4c3b1076a0ee43c48c1185fe158487e87308f1332a4664914d18211c9e1cb80610e810f7e7a68f4b1e863d3c2db83df02fe09fc36e871b8882137434f46dd98d2319480643df9e9e318c63390cd046608b48828185031a0bfc39387310f161ccc3c4871b0ec206c485b843d0882145427286c70c8e1b741ef9159876a0e4a882c22d0466318c633817d0502381c0d182ff0e4e1cc43c587330f121d843c390b7087a110428a84e50d8e191c32d86dd0d5a0ed42e650b798c6319c24084870912120c3218f4706460d6c1ac83d906ba0e5c85b84df0ac143360d08c6918ca07dc13f817722c2403624084891e8e0c8c1ad835907b20ff41c983b9220a3d123b5c76b219a403489d8f5aa19b08d4866915922cf001c70750cda19a069c7075161a2ae11023b5c76b22c2405489d8f5ca2c345848b3916d831605ea8b3cf5f1ec21cd60bf827f02f6002c003873f0e6945868b090cd831643328b0c1a71c11457e39382fea2b305440bd813f03e5450e17f87330e611dae89f91430ed645260038e1097ab069c708476ba27e429413f91490016001c39a8e150e7f137439ec5b70d3d1cd6220843f072a0e5c2438483076a0ef41dc85c307de1cfc39e876b0f161d6c39a83670b2a2f5436e5149a14a09fc89f817b034e38540bd81a10b6e45248abc4dd22a716dc34d86a10b92453e2f885e8a293069c2208395072e121c2448483081a0ee41ec83ef0e7a1e2c39a81a1029a0d9c2cc91458be217aa8a1d13f2283001c709513f831605ec866c14d02851d061ca8441072e44fc206848709120fbc8668740a27f0e54220843f077a0ee42418462a2770574458c18b028510262758396880706a471341c18812159420141bb83760c140e04745916228ec3a247638ec61e2c38d50998dae19441149098a26700245f951218012301a873c4ed072d2c1e26e8396916322c436b8b06a1c71ae42f98238a1c300245fe509983ee2b9c220508b8daa1a5a626c6d71899331e3518d46984b1b5461241418416050265fc31b062e05d2629c5710ada0ce41c54c4d84921942584c5710ada0cdc1c548b18dae2c2484588b0961318fc3228b08968317cc68d4b3f8cb6192252cc6d914b22d042c9858f167d2d0636c86d716d616445a04c458a0a0eba5b3c6d50a061a52583cb0716cd305660a8d5094b31b6436b8a58984b142434a4c1b9a42306c6ae4c0f984a303c68d4c418db21b5457085c115c91b960d386e4985b062c0be4c2587d60fb46884c1b8912350a60acd1b091234da607c3e51a592ede1048146972b2e5489f8c52972b13bc2758c5094cb1b5c11c8b8b0b1e29925c6c6d90daa08e45c2868516512e0626e844096f71a8c346468f8d721a3a5bac5bf15492dce1ae815b0b692d9662a8d29168b13c41cb4a618db21b5c5a28b830b262982571cb7315c6174c5b54b61831205f2583cb070c822d925aec1a102fd2d5e6949199072d2d2e1ec8b1f834217b2580c6d90dae1b545804b1d8ba605fa575ca3b0db22c742e98b1e94bf08a40fb4a5d8d060e5a52cca5d14be163452c4acd8d72177a3a2c6d70e8a2bac320863f15992bae36b87451162190c5754b199aae35045c88d08962309fc0bf4b01971e299c2c98b4695cf1a24343803e95bf0a3c0bf4a9987723112539ca770ba2) (ReplayFast.packedGroup 6 0x45141d8838f23ee0cf2907c18b0b6e0d741c3920f24270f648a29211871e1102907c35123623eda906c44d0689482e59982852406482c1ab83d923623d14905835707b21614658520b86ba0dc487e8f44a407062c87451f5998a13242ba51df899a19ea658c393194b0ec48f0833c8ecb1d04356877f0ec92cce14285b70912120c24392031e8e477c7db8585031605f41c691fb027a3ea46588b33220e0d0422683b1087e13748fa4b3396663292901c48106b20d6c1b8873587b21cd40c583970726477c0be817b21a6051c0a184df076a32a415482d3038e097c60851fb864216142c050cb816e006a652d1cb1d420dfc0f9820304163f2c23b90cb013203fc1e94735a3623d1234dc25304de0292316c1350ae90a162e781a30b9e0e3421b876b0b6e47ec901913b0d360a14622862d194a482a316d1fb0b9e0e3421b876b0b6e480c89d869b050a311409e83230b0216243168ed3237639cc10b920d03fd18b68a682990c5a1a5a142c13d0902122439a8d951eca0ee41ca84ed050a3b5239ac13d0b6e0c8c1ad858107b216241cb839309ba13b41dc8ed3229a0a64316869c8d3744ec2db92030e6a311434d520b8016482a34dc13d13e21a6c76f865b0c9208a4100920d9be209fc864469b864204f48988229167e1a6a39ad13b0b9e12249048e0d034e1cd2905d13b1da94826240920586e60d628fdd1fb0b9e0e3421b876b0b6e48146228ca5240f002c78d520589123de40c5817b034e39428fed0df229947ee2db85cf071a10dc3b591fb188a47f2901c18f077e48068fa91ff89ba0e528fecca523f947ee240835b07b20e5c1c984ed077e47ec8fecedb1bfe062c50751fb827a45348d1820323f3062c0a351f7889a10ea8fac17d0b9a09fc39351f3877247c61c983d923df0d5c1ae90fca3db0dcc1ab51638c92458c114815b02ad47ae12281fca3d3196c30e51e7852e1cf28f2c3b921614786226843c85270a4c0ff4c9387721c6e2768394852f0a5414b45f9841a07ca14bc297063d0a0626d8096845b0b3c0874213842604ec11691dd05023dec2448c451dba10f4220844d09ba17e40c78d9d0e363a5489180ff04fe0a6404c8f61040607d238dc45923523db22fcd1dd05023dec0be817b04fe0684244813b02b208a42fc4281a3ba04ec1918281031e36746498c450e35324e191848106b60f641cb84ed0e37443c76e4281a3ba04ec0be817b04fe0684169815902aa08a40ad82810bf3192432c865b1f3e17e42bb871b048a3d8238dc43d03e6113410186388bf327c434f8f6d0bef137484b4281991e324c2408483090e0d641ad835d07b209142cd8599072e3d8433085f90bee137c1408c10845b47747cc4213845a16dc109914f03421c6c0bf51638b2e17c42e19161a2ae179a8a7c1550bde17a42128772a01b1924114815702b6166c2cb835d0b862de68ab83568ee707a48864213a3ba04ec244877316f2063c6ca8213034205fc13f82851daa1c7e14491b31eb10a168d491df1ec9084e8ee84890ee62de40c6818518ee31ec2db813b02b20554114824502b63d6411981f303ee196c33082851efa1ca44f8871f1eca084c645c3b9172711641994b798b6e04ec0bd81a102aa056c119865b1efa27c47b283b920191dce24091dd0b6e04ec191835906b60d741ec83f507fa0e5c1c9843921d206042e185c50b2a166432d863f02b6458c0aa85e316f22e4c2688773193215d234dc9f1221e367a119d14f0b2d08b68ee822d1db613b46228397090212241ec835b1ef108b62db91dd23c23de4244822d194a3d7a116c13b23ba47847bc84890882137c27284dd087a322c6449161030a063c0c68d9b23523dac1dc844f07260f641ed869b0eba08cc11682fea2c305f40bd827f034245828f1c22902b1478609d91dd21d2063c8d150e982fa05ec13f81a121d1477e1dc833308720e528eec18b2359476e0ad8142a3b331148ebc39723ab12048c351d389da431e8638356a3a3051c13f90cca39f0d741974cc982f60e4c2e581a11991473616686b6a39708240f951c988b610f28e3c229238b05648e1c1a102f54706114817f034205628dfc3d906ad45160bd85cb034245128dec44d067d46ee22c843ca373082c0f951b7848a05628dac27f2367091410051afa35e3d7a8d8c3b9072546be1229130a35b050c0bd91ab82b606840aa51a9803e469e1908004a347447c6cd49f1864227c28cfc457087946762fc81850b9532c67748cb109da0a241ca8397019e05fc1de86ef85be1bba8cac0b70125464e3ae8792a31f0d741ab471b84fe1c6a34dc5b703ee09fc34d85e7231b1a842f885c6a31316542f885e6a30f0f641ad517d8af2443a8bbc3b906651b760c783bf0b990f7e32d86190b7e16520d1c1a3071a10dc3408f4f07be1b7476784ed188a0e5c240848907b20d6c7a346dd8b6e0a6438d838d0db945c61ad915787b20e4a8a6c29903fd449e1a8839306ba44961d88340a247007c07f80e8a23f0c8c8875105877e0e4a87ec3b9065d329614c871a8347062c0d1817b02fa068413f8ca522c2435c7d750e98b6e454c2f790e589ba431a652c18b02fa09fc2448ca521ae3ea2652c487090612040c5817b02fa0b4c869814704fe1a0410182a903fe32941ad83d9072e0e4c27684df076a0a443928560a1bf080c0a350d7828e)))) (q (q (ReplayFast.packedGroup 6 0x121e76a8c0b18fa31e46ca801f072a13740b7815502ae06d411f831f052e040c07443dd87ba120e2438483091212041178285077231cc6378f6506b2176c918837d1ed5176e0d18285045e12241dc8f6509020d641be8212845f1d8c11785db0cbb0f8c1c945db8ec6322462281a3050a176c32e900d2357063c91351a388561822806c13b194932263b18285045e176c32e848924911c7e13f871e8ec732242ed83b10b0a1d8a652c3211b2a443c76a4c89877e0ec40d182850bb619742c28321027612246ca910f068a3b5422682368cbb0dc48a2835707b219741c94c7b8b5a31de21286088cbb16142408ca48bb70a14194822f0bb6197463d8c45034604ec913818f18ee0e4c92285d70342478c3254c7b877e0a14194822f0bb619740d1813b23fa170c6228c77076210f4220844d071e17740d0815502b632a41ae833e98ef0c8476d910f1b3519762448483090e3de463b8c7b246249222edc65d031e46bc2ed8c45034608bc142813b07260f641ab835d191217cc92291ab0b31197691385dba35e068c1178329050a47f40c2818d0b8648f42ed865d201a161c919465da47a170c1da83bd0cb932268d18eda8cbb10f42208451071e17642ee86cd0342056411486490cba196c6448c10a01b0d1c64d8f9b0cbe40328fec17b02fa068413f81590452192c2eb85d323fa0e5a8d7c48106b60f641c981a309020d641ae835b07b208bc14292130b860e5c2ee85d909da05dc322863f03ee16548d78edaa42712041ac835d02f606840d681551c26056c6544c9b9f36325c64d9230845f08bc0d19213042548461c39236845f068c14282132422063c6338585064204ec2448d95221e3b54276839509da0ec4117520ba4160e4a91bc44d198948469089226a46b05bc0aa5227872a05f492185cca423068c9058212a41f16dc4f851fd89ba1a6435085c8995317cc2cc4c0b836605a40aa4735859e1a72316c62d01c91c8e1c38cc4850b47740d1423789da10fa117c3450397113421f41a3a3fa072c0d187350d020a1465481a9241e31141ca839302f605fc26e8185031e063413f92390da617443258235046e08bc1488723244e457c8dd8c33175a448c605520f890245c492551fd83460a140e58735195248441dc8c6f18e612042448483090e3d9491892191ed532a67b683b923620f641ca84dd09da002c76e8f7b195246ec74a91fd02f605fc0c7827f224636728fec1a71c2932a61dc8395090210e41aa8c6386ba0cb239ac18b02fa09fc39a83950b9a137491a47358316068c0bd81a9034e072c142872d8772391a0d1c1cb050a068c7a78f45077248da107c5cb0b8e063435641a383960a140c581a302f648ac1dc820f08a73edc1f1920e841f062c0bd83b919520efc6d383b5077a05f413f81a50356434c91e872d188a3b9c1078e9f1702448a107c43d028e114c10782a918211cb691e848109061cd41ad41a38316068c6608fbd0b160ee4616817b05a6051c0a1832f0b960aa412f81c708361cb21eec48122e1072e14281cb07ba318c8fe92412422492a926c1dd0371492e1c983e3249149068fe8489248249261c9924787d63832922c5f3072a05fc2e3924389ba09fc91a5241891231ec63b848709060ca41d892310e063de291fc36d06ad47f68fe81a902fe09fc9088393072a0f641f584dd247217cc709923b86e20d5a91cc5c7246b1a8434c5211835205ec2e192110bb947f624081a9228a47f42f99140a3fb12042ee83d906e60d52658c00b1ef5318e1ee80071c290f7621b83dd188a484c63143dd83160f740bd81a9034e122472943dd886e0f746228c6318cf16141b8835707b22ccc1c94c63831605ec0d4838d0ed644ec8fe8f3087bb062c0be827f02f606a421b838d0902451486b876a86cf06b40bd41cb850a072c7a783671e8e12241f1922f072631141ae83bf1d9e44946c7857b23510d9e14281cb1e9e48e41a3832906ce32c47a64367850a3d3c91e8c6718c617cc2ed923b246a48c40c2818d07260e541ee84df06cd48f627283e7072d48ee32f8595097a10f291cc34718ce318c19484810906121c8a28f4d246e48c62f992350bb606140c69230a46f0e4c1f58e06a4630ef491845db83561afc2ed52358be605f40bd85c90b960b4c0d28523055e48c61da836798221d643308b0f06ce1652900d20b24552cce1d88b3683972ccc0c5920102fa05ec16992310b1616140e5922b24670ec43b1d20d0879072e7e4844124660e4c2e5800907b6072c2fd8763036148ce892838f06ba0d42918c18b02f6068c915818b02f6068c0d683b1087a113419f835d1c4248be1f18350a4032ccc9008cb18b0a0dc41ab83d9196148060c5817b03464804915c3930baa172a900c3b106e6478419f51f583164802599c48924123f240c5817b035a3882142c285166647d49018007245648b60058e0ca457487c914c37d06ad489e6398c6f22bd489638882fea44704f42c052218772382a90fc3d92362382a8fac285166647d4901800b2435487609e91faa3eb480c1b881bf228a0d5c2a283f5000e2f5c8fa521b800e383290cc37d06b1485e2db818b1992482e1d88702a28b0dc41ac4b33850a2ccc90591451e8e48560048e06a4270e1c8f08cc4a28b16dc0c591452426483e8d88fb70012387a8a2d20f031616dc2c28cb107b2) (ReplayFast.packedGroup 6 0x141c27c8395072e0ec41ec90c1000a0cfc0128497070206c42ba43758346332468c848b0c560dd42fb844d22ee43922fbc4490bee4372315c1a3199204ec19385b70b02122c2c48baf0c56403434e827f02fe06848a74baf894a111a245c1a3199204ec19385b70b021c7468c90e906760ce48068baf091543a686985b7089213741ca839707620f6486090d7175f06c45d750e586ea16dc09d91fb18e231d4252837986b2112c1bc83d4a1bb31c463a90d78892111c24a83d4a1a70fd491f509b87aa15d424e844aa0c31a7c34a903185861ada813c2c90d6d403626e84431fbb461c1cb4e6184e219ea1eec3dd00950dd61fa837506ad34668ee81a2891716dc24586d50d2933260d1818523ba3e446648f6923620f648f78d191eed39161b090fc999316dc09d818513e23e4c6648f8f18ce3ddc9058d1987ca3842664c65b046606840bd8e1122c6120466480091eed33261ad835907b20d741c985c30b292de659b837307622de2119c15502b608ca65cc22903e532261b9835707b20e4c1d8833e845f384c32d8e16834708bc00581a298cb112419e84dd21350f761658196834708bc1ee81a3243530de144909c8e3b16dc0c783bf199108be1ee81a3030a3d2c7a78f47045e3d1426fc3b907bf0e5426e8449089a0cca117c1851e9616dc11783df1e9a137c26e8449089a11ac7a8865b0c321a8434a44dfa186381a1efc585243a33148928f4308da11ac1ca8e871ea2137484e827f0d3d08be2db81851e963194634835d070e3d3411783d907be132c8c4865b1ea20e0438e43df86ba06147a5844b09ba0e54223844d08d60f7c7a8422f86ba0d44117839687bb47cc1ee81a309bd2f562359106952f4394225471d88d60f5422444df89be1c747b68a8386e6293e25283588e3b1c748958007243d1c7638e876b87261d961ec912a8e3b42041d88373000e2f5c24545f189ba112a26fc1851ed206147c885b7071a137c1c983d906ae0d741b88f8f0ed6462409e865b13e23e4a26fc3b109be16141b8834089bf06141d88f910b6e0e347c7876b027a27c47c9865b09be170c2e285950c320d748de44df97aa05ea1eec1a31e9e0f748f98f4487bb06147a58c6918ca0f747a690e909be0e4c1ec835706b60dbc1b6849d0ae9137e6328c690762170c245835d0b2a196c7a8858708d60d12245c35707fa0cfc1ab846507ea15d21eec58506e2441c1ab846507ea442a0d1c6810316068c1dc83950b9a172c1978333028e050c28a82b50c2e1d92117c4dd0902112a0d1c18509be068c117863d07ba17c4245800b2051122e0c5817d02f6069c13f848b0a0e435c38e473180f644f22f8c18b0b0a1c0c1d883950b9613742f88449066a119423584e58b6216b413d867a87bb061426f81a3045e062c1ee8fbd02fa05ec13f81a122a6062c0be827f0a0e3b9c86b90dc87bb062c2c2920307ba112426e8485872a0ec41a2422f845e3eec0059026845f062c0bd9217041f3f7c0d38e628347137c0c5863d03460c9c242817d02f609fc107822f186e137427c8395072e42041d88c8908da119423584430e6219dc527857709c9293e31e8a4f152e0ce42c0813d0d2e1adc180830b059a094c434864510a1293e31e86970d6e0c04186830b05920b340ba81ff149e094c0a58a82952f0d2434b86b7059a2a5431f8a9699130cfc22384cb001634641c08574986f062c224846d08d6002c398cebb22524132107c18b02f6069c0be827f0b6e47d41d8820f2276391238ecdf7051238c2107c5b72102068424584dd072e0f6410785ea89cb0d041a284d107020f5409b831902720c540ba8014841f139419f8465041e443418c83d489cb18342178319070a0f52245c1a122a512160d184df0316480c7e4822f07ba112426e90c31c510f76236846b07b90f5627c8574841f10cc3008019038f005c13c817483630c6418781350272065c02841a389be06140d1903122763eea0d1c18b030a05ec0d1820f1f8e062c0be817b05a609fc86985b719920ec41de83b503620f541a0833f0b0e11347f086190d421a5a0d8ccb906ba071c1a8848b090a06c438e8560838f0f9471241b18012050c0e381b089bf137c9018c67227e3ef226fd203031605f413f822f06e60d5c1ec8393072e0ec426e8731166d0f767f591291d4d0f567ee865b1fc20a162c38340845f3ef489d9036842711ac223420f834e44ec73041a3830a3f7c89d9060830b08bc0c291b107d60f8c1ec828523de38320c2c22f07aa0f746228285034604ec34082130b1646c49138185072a139426f843d089e115c6448edd186630dc76f85b70dd20c8c76a83db0eaa1d643bf91550bf6083a644c3dd045e0e5426e81a304260a148f88c888433086431c4c89991245c40048e1517ae2f6c806517198f231f47bd900d9816479a42cc18f1b21120e2db86e8845f0a1411783dd09063d9442c8392890708bc14281a307aa0f746228ed3090646ac6c94c8982da08fc0ab485987ca382a1eec285045e0ee41ee87639eca176e0048e0a87bb0f54622822f07720a147698285045e0ee41df8d9306460f740d144878cbe48c2241c32307bb04ec88743d5850a1204244848307aa45c492443d58906122411782850346084c1ee8f7b0e36302c2db8f6502760e342438027031e06641998f6508ae3df437483d510b1)) (q (ReplayFast.packedGroup 6 0x1a52915c35d0dae1b5458085910b1a29aa913c17500312cd6108814494cb159c221850a94c746046a14a578cb634ba52aca5514ae2b9c5324a518db21b54528858f1585295636c86d70daa298c573868316622cd42c78a5494c71b545c692270b1e298c3428a52a44f1b5c36a8b890d0a2caa58bc31b0612055c0dc4b1595ce1b5458b868316292fde0048bf6a1170c6c18481b6984b0c44184908b184a0a6a910c3250009347636c83f90bcd300660080091a39487e0aa8cd0a43b185c0a3521782b605740aa8cbca427115c21d520b87760e4a901c8451096174c41a51fd9106174443e51f582fe28ec1cb51ef95ce05fa874c3230ae20c6c87451e78efe1d528f1c44d06612bbe32d8d4e830b06142cd4ae395de1b6436b8ae295e3174457851d995ce05f2669ccd31aba08d46784ad58732142a568cad515a146d6257835a95ab1b6456a8ad8a35f12bc1ac51ad86fa16b28d5cd410d72350a56ac5d115a946266a686b91a9119562578654a30f0fac1f18bec97c306b40d48be094fb1b6453e5171831246b257ac4dd04fe1a62577ca3b0db21b5c57785d115e9458e6948d1106c233e28a9c4dd0d2945066908d0b06c2353253ed13b14e629f289dca3b0db22a9c2e98aaaa24b06240a1510b851607da874d10f00ed0be609887590eae1b7c8d0806d05f244f2872c07703ce006a86ec109021a0b1c04b50d785820432867c1df0c11431e0dd81bd03b6055a84dc2ef024d42162f985ca97d32f9c5f48574a01b141c2244f9f87c638827bcc2eb1e3b09bc1294e958342478a68cc579000933261ae8358994b1ab43bf872899370fac64bc1ad076b0ed40bd4c9180123802644ca5f02ad32160c7817c990310842024c7b85d20a6a63ac507089531ce0058ff498e30a6c34f4c6f80123eda633c765236117c62f8839498cb443418686b697870c9c8874bc187ca46c25d7cbc317820c7a1f7c3ef219e17ea576c65b0b351a76317869c952f08d40f9461b8cb6186a3b5c42b22191d8e0c7817a8e3f12c4052465f88ae3aa2315c3bf0772369a2fbc137026a15bc23c80928bb3080c0f9448783ca1822229c0b7012d100e1f2839287cf002c78e43798016394a1bad0f10d8d08ce27691d8834710b43b4418d887a06161ae848106b105a60b4818506f2068c0c6823302f60dd41dc85c3210a3d92119c18d034605a40c2837904660dd61c9839507c613741ba8f648467068c0d6818d06f248820c6c1a302d20de40c68232876b0e4c2e185dc831b068c0b48379035a06340d28392831b0ec40d181ad02d20de43818e13031a06961f18e0c831b06140d1839709ba1124235844b09020f9c2f985d90d9a1af40d185f3076a0ef40d281ab03420de40aa91fd02b606342cb86610cb6197c64b8c1087cf068c0b48379080608ce0bd924b0b8617741f1924682d305a40c281a30ed6121c0bd416987ce06840ac82290346114c0d183e7034205540ad8169030a0de41dc8c7318e231d4637823307720d1c2f98ca90b2e0d74261835724620f6435e85d882d306143b581a302d205ec0c284878b861d942ee416983460f9c0d08159045205a4229c39307b2175c1ad84810c9505a631e818507ce068c0d0815502b2056c0d68329068e0de42e781690b1617cc654859706ba130c32d835707b20e5c2ec84dd0d7a11242358c9a82d3384c2c28371228a48ec632846508d60d4c7308e130b0a05a463d43e7830a1dac22981a3030a0de41dc8f4518e231d40d4817b0b8617741ec83e7090e08ce1198f6a890f0ee46378c73068e121a229c1a306f2100c2298393248a0f6491d91411e99114e0d1840302f606141bc85cf0b8617741ec83eb071e06ec5eb8bdb06ae0dc41b7836d0c0a0f54576440383460de40d481ad1c0d06161bc81a3030a100c7bb83e323623da49058f8f0be617740d68e1088070de40c2845303460de40c2834719023214194840318ce3e3c2f992450bba0f641f3848786ae48c41ae865f0b29100e19481a306f206142018f4b068e320464281a102aa05640ad82290bee1204324864b0bae1af41c98c67090e3e3a2fbd14506b23e3c1ae8ca888a747cc7b4440386f206148a4437983460de420191dd0bee062c0bd922b077206a422945f7831605ec91583b9035a06a43158e1e8807068c2fb818b02f605f413f91ad031648ac1d88703031606b40d484030be617243508e2107c60e5c38ec4dd0d3117de1bc81a3031605ec0d681a90bee18ae8fe8481152e0d6a2fbc18b191211b42358de7225238aa1bcc1a3031605ec0d681a9030a46b47124375889206c62269176834734640d881a31ef608be0048e14834706c468c8cc9034647cc7b68c95192218f41178f9906ea1134236846508d63a5484d8f9f06da196c1ac861d0902080c10686491ec208a40fe43758892435c26e836d218d08ce252912b06b2108c1bc422f8b0a45141b8849506ae08bc235909b084a16c42d6816d0cf508be86b8421067906c61ba8cc91a3206c4117844d046600248bb8e0a846745dc7b2422f889213741ca83b90ec506c60d18d190b6e332409d91fb13e20dd438e81b108da17dc226862b0012384c1178e17046618740d0820d02fe46d4704462b8b6e04ec4f88f7d1ef2329432d871f16ba08ca2fbce8d091700246f241b18346332409d83270b6e0e34224844709ba) (q (ReplayFast.packedGroup 6 0x2e0e1ae83631a5a46fc2f991090b2e06840d4815b16ff055465b4b1993220d8c1ae8b19164e05a46964b278be646fc1ac91090b2e12040d0815b0c9205540a58169196d2c664c89095163217cc6a84991864616dc4c88b238276160258cc323212a0d8c1ae86d90dae24242cb858102b616dc6a891bf221206840d4921e961b1b945fe4b0b83422bd636a817f15ea0e5a57ec6d502fe2bd42204ac99a660d5c1ec839315770ec459b870093231b6418d83090d4f16dc86246a586360c5c1888309031632821b1c35d0b1a0d8c1ab83d904721a9429784c309ce1b6436a86cb0ae2159c18d831706220c240cb86a7080a173c2f485b71a662e8c650818b158629dc28c82e10d8e1e4c8ac875c8d4f0d742c5858d0b2626441b1832306ae1a9c2c04a998316063c5d846a78ae2159c2f2840486c7298c36a86a509ba0d8c34a85b70dae194434c827f0b1616342c9899106ba15c454c8c4d0d4e094455d91a907a60d0255dccb302fd2a6636b908d06c529960d68ae094c7139c52ed1211a4129265c88a6286c7163411c84e706ba162c1b191411aba441c32d863f089a35645c8843d1a8519860fb8cec86c71b5435284dd0d2a16dc524836302d234421b1c5b714920d8c1b0858d0cc215c42b386a509860d742b68a5d00120d045f44a5d847214bc36583b114ae2e6c69685c7233a172c35f85190572304252bc00907260f8c5fe4a498ae2159c1ff858d04721a9429784c309ce1b6436a86cb174234c468f8d5121520d8c5b685190bba1d7417087930d891dc63b890ef0d891a9e36a856706221a9a4c8c6d906360c5c09d817510891a9e28690db0d311a962c6835d0ae215b42b386a70b8e0ec41a086a507720e5c1ec835715911a962c5835d07620d0436c86d5170a458c67c832b16ee0d6424084430d4a3492353c59306ba1a9c1d885c506822e2c486c3b902f60e5c4fb8a3b1a011c0669983b91a151a9e1ca84e71a6616341ae85710d4e0f3c883844d0e0234bc5c8843f1a491c0622686d70c1e196c3098d310ca2193c240870108763492380c6d90daa0c5c188844308da1a6457e81f904411a9e2c6835d0b161b6436b86d516aa0d048b18cf906b212043528d25212a110c3198a571a611a9636b86d50876484c2268a4889cf0d7436b86d50d02139c11c890d0d061a8c35286a70e0226441ca8a498c6634ba4c8c6d90ae20f3c5aa82390dae1134532864f16a618fc1998d088e03441c4c88701089a0ca45c88a49090210ec1ca8d24949308e436c86d716fa18fc327843f1631264634085670a162e44380c3951a5d1a9e36c86d70ae2159c5c1890916b214441e991a9079d1a9648684e70db21b5c2e286a522a22b02352c90d09ce08e434186810ace0c4418486a5018214441508b8c8d4b0d7427383b1121a0d0435182390dae1b54352853913220ee435387011a5d264611c8a5d19f11a9e48685c50772051c63f46a586ba0ec4486834113d2292426184150d4a1b2c3aa899121aa1a9a524cb9907722e6a4f4ca9918a11a9e340835d09ce08e448686830d4a1a9c52486a30b161b5c36a89e90772458c697863314ca0d624f4c2390db21b5c36a8cf91a0a0efc31980fb14ca193c4f4863f22d129261d886d913d60d0407d83c7077e33e24c8c90d0d4a130c36584150e5e462c3ae86a309ce08e434186851322243427382390d061b6452480d301b62904171811a94930ec448686a309ce08e434186850d020d7436c86d70daa2e341a091690c7e2c9c532863316460cac68249918ef21e4c11c86810db2159c31e866905e609a412e82630d92173c4c8850b01b60c9c46090fe93231b6418b8311171a26445858afd011227ce0fc821c921b139c11c86810db21b5c36a86cb0ace2e3c261890d0a162e14573852f172a2cc406085c70b92105428b82b713e6034c55d8a48856f04b415b802f21f12aee09582e312bf046c3718560921b1b5436c84e7121a242c2c0858b06ba2c0455d86810ae20c6c18883090b7a2c3459882a1246e2f0c0cd83d31586257c5ad4b0d8daa1b64273890d1216160434085bd0b160d745808abb0ace2b9c5c285110b8e1724527835d1602257e36c86d512162f0c36a86d70db22e3c11c857106360c245bf8077036e257c0a9802d161a19045e44abb8daa1b64340835d0dae15c42b68567212a193c55d8b3115ce2e1453285c7220e2ddc1959163159333d48618be895770c6c18b831106120a7436d817489cf139c5c4858d0be6170435185bf15921a0c84386810dae15c42b3831b0622065c55d8aa1079e2e442854ac98dae0c6c18881971591421e5a58d4e8c8f1ae43234b8989ce1634340835d0dae1b542b88567210e17cc2e18b5f079e441c91c850b171213ac8ec8d36a47311342b886d50dae2d7c1e78b910c32353c8ecc6d907260e541ec8ae716ba17b2843c5f30b9a0ec41dc83411a022d2e8ec89f78db205ec5a5839689cf16342c886d70daa15c427383cf13ee2d7c2e18b8b828631fa4fbc6d70b8216fc8a88aa089cf2e6c2c6841b0d020d7436b86cb0ae2159c84385c10d4a1a9c35185bf247234bc5648aa51722441c1e98d250a1611340138047171627dc27784e701f610f486a84b70ea9421e1ae83410762421c2e652398d061a8c6978b911a4a072c883523786ba293a919c28b02fd48c636a8b07960e) (ReplayFast.packedGroup 6 0x2342e389ff0316321a2e3c57713fe2bac53785f30b8e0ec43ba8a9900420eb426e8ac88eeb29bc2f9877504721ae457889fe95d71dd453785f304721ae44ff8aeb15e3062c64f4aeb8be608e43418ac894df1dd44ff8a6f0b062bac351818b19391b6e36d821e95d71dd401f86b914de160c2b6808d0b0a11e44ff86d90daa2bac6ab8d0908ae2ddc2e1833295d71dd44ff86d70c9e120484c8c4d031631b2568c03f0db21b545788ae494df26fc4ffc77513fe460c53789ff23062a942bd85790ae21614543d14b07ad27fe046877513fe1a042bb856715a234d42f985cb07622a1c2878023190e0eac1ec85dd0286068490b4ad1811a1dd44ff86810aee15b42b3831b062e0c4418485850b0611e467e8d3d190e1a8c2e683b1078e2a1c5d79129028e143c6118203155f03fc04c49ff93fe2abc3ba8ac90d061732564c6d72172193a557c7750dae27fc32784810aee0ec45c08a878d021b5418d831106120eb401180210542066c5348ae715ed27fe3ba8681011a15dc36a831b06220c244ff83b123061ae48d58a87075a008c01082a118ba066c2778a68950f1a044ff918323561ae436a856d0ace0c6c188850f150e355c3518ac90b0a342423c8457032e2aba564cd490be61722543c57b0af2161c68483c7221e2f224ffc6d90dae27fc35c803f0d4629bc2c285831a0a32740a18b73065d29be11c85f30dae1b54537858719fe32340a3833314eb080c226863694df08e401f85f3198d27fe8428d490b9a160c3518d568eeb15dc36a87750d2a2a1c2e7856706360c4418480230042318409382a1180e06f45e5819b035a063c4ff8a6f019229d2543c6d50aee1dd434a83ad07621a94543858515912a1e36a85770eea1a5404683ad07621a945438583159342146a64a879a16350c8588d588eeb1dd4543808d0aee1b542b3850f0d2e420413f817f02fa06840c591b718d12a1e04685770daa159c18883090eea42b428747758af615e48a34667835a05fa046c57716ce15e418d831106120234860877522560a84333872b037a2b244ddcaeb15a1199e0468b3c874f00841e683aa811b15dc5b384370af615e436c86d50ae2159c188830916821294046829d000a008c010839d074e1cac88081272222043462d8a99150e2a344dd8a8b1402148c2978683018a0b8c3334ae98b862ba25a0c57b0af22de4225408d8af615e418b831116d62d1c2c38b41044e02345a64b47894a2d1a5bcc3a700092dae2bb8b670af60c4418481ff05422d8e0119220969b00141d38448968f15dc5b3857b0af215c41888309168e091489782a10a0a443c01183d707592d1e36c85712116440259ec57716ce15e42b8856706360c4418487752256049c15081ff225e2cf4122809f16822d1c618802100ee00542d18016968f32fc2b685710716006a5a0c57b0af20c5c1888587044e11b400284490126008485b4b3d862e0c4422380a50c620234113432da30e173c1c6832d0ae2159c1ff85f30b16183c36c86d70daa0c6c1888b6d16d618445b191090342065c2c48a7d067617145a6491186360c440cd89111882063c0d68bc696170c6c188819b07d62ac44a7805b14e12b8e36c8ae3065a2c2c59c85e70b6e44840048b4b03162f6a59cc5710ace1002585c32d15c615c42b384010db2179c2db8d211696062c63e4a8f8db20efc5478bcb0b6e2c2c2f44a8f95322d2a532d1ef0729295e52b8b3d077e2ef252bc31b0622066c52b83e31622246252bc31b0622066c36b86d50d962f1c5368b9f0726063c55283db07c22a8c5328aa0865b15c42b383ff065a2a3c52b8ae294cb1a8c354865b0cc6464c3604a578db20c6c1848a5716722d0468d8bed037a0fac5324b3996222ce436a831b06222d1c2e185bf032e2aa25a3c6d90dae2dac32d8d510c9e12048934b118db21b545884b3d8db21b545a08d1b16b62d343518a3b248a44b252bca571a360e4c1f58bec96730f945fe432d865a3002588c5f307c62db42e28afd22112a3e57185970ae20f3c2b6858b07162a3c5888b198daa243426e817d04fe2b9c34c870096231b6436a8b38951f0c6c1888b19032e2a3a196c5970b161b6436a85710ada0cb45888b91079e0e2c58c8b398b8617145a34b198db21b5459c85c116792c4636b86d50c66113458891a504a2460468a800b19792c4619686d70daa18cc226818b18fa327c6438a49891210f24fbc3e318f91c762e18b8c865b2b8c1968327213e2e4461f85810ae2159c0bd81a10e3a0ffc58884df1a011c7636c85b7169617b43809156865b1b5c36a8633089a2b8c2cb86d9065a2d2c0bd817d13ee068413f84dd0bda1a641ec8d2107260d443808a4918350cb636b86d50c66113457185970ae2159c1ff8b111a6e05f413f871d1a020ee4196471d8dae1b54319844d064211dc61f85810b7a1c7421f4b1182f62bf618d8311032e44ea57ac1a103522dfa571d1331a21165e36c85710ace139c2cb8ae30b6e10042f34ae389ce0c6c18483630ae2159c1ff8af5037a2b8a57ac4e71593438468d4a63962246ca2cbca6309cf0d742738597159119261ac8481095e19246ae459786ba165c36c85b70bd20d6424090c107b2068458c8af515fa34922cbc59717060d741ab83d923622de4680459786c60d742f991bf164e44242cb81a102b605540d4917b19a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c32790950902110469249ff93fe08e42c3815f0676171c5358a7914ce356253cc6b90d06355c84a8ac91a7929ae0af89ff0d46299c0af808d0db215c42b3831b0622065c3528405154d299e36a8577160d27fe2c3858502be02342e385770daa17cc2df8d291a8e1a8c6a6869509ba0e420afc15f07b247b419d415f8b8e023436c86d50ae20f3c0af8aa513fe17445ad415f8ae2171c0af83eb0ada159c1dc8be893ff171c2b8808d079e29ac1ec833b06360c5c188830906ae0d744ff832f21d527fe2b8808d079e1b6418d8311032e1afe0c58a9e87830df42da4267a1f61d5a0afc5c707b20cec04686d90daa2e6c63f89ff007e174429c8a6706ae0d741b98cf902be0df46944191811a478c67c415f8db21b542b8808d079e2d6c1e083c50dae2e3c133858b02be16248f1860f0daa1b5c36c8b8f007e1b2c5bb8637097e080c3ae85610ef219a435f81470322450a4ffc3d9067647b42e3808d0ae20f3c4ff8a6b8ba22dd24ffc08d18fe33e436c86d713fe296e69785890b6a0d7419785c5028e185c19849ff811a33e42b883cf07b21b6436b85831a5227fc2e28a5994b62d642c9832e93ff023467c8c7f06761b5c36a8147040618dc226898da31e0cc219dc08d0b8e15dc36a833b0d2e09fc4c68a3b13ee062c0bc49f793ee31fa4c6c3110636065c04685710ace0ffc2e386d90daa26345548b6d0be6170c5a783cf0b0a26fa4c6c3110636065c04685710ace0ffc2e3898d0b8a24641e783370b0a29644df498d8daa15dc19d869509ba0c4418d8197011a15c42b383ff0b8e1b6455385f30b7e24641e7858516ad0cee188831b032e02342b8856707fe171c36a8309067631fc699818b14fa2c5c0dc898d15522aac1228685053a2a224c6c08d067631fc0c58d3306220c6c0cb85c70db215c42b683430d4634bc2c38583071646648b185f315250d0e36c86d506850cee2e3918706750d0e01f85d115850cee188831b032e02342b8856707fe171c4c6913b0f121a942e286a312320f3c19b833b14b20d0a4c6c3b50b8d1d963b283968eeb34a46978cf90db21b5c36a85710ada2e3c580865b071634c484a8d2508f2115c5bb46db8daa15dc34a84dd0ba20e422e3cc9503161b6c2e38d51192a1dd46aa8d45011a34b42b3915b14aa137428590951a36430c5fe47758aee1b5434b827f1859171e36d8d450db21b5c18d83110eea161c6a7865b0b8e26342e285bf032e2b024c6c7750db6351464a85871a9e196c36b86d514d6186c09f9151158d171e36d8d450eea161c6a7865b0dae1b542e38337131a3554351922b169126360468d2d0aee1b548ff86948b8f1b6c6a287750b0e353c32d86d90dae1b5418d831116be171c5ac4775811a34b468083b90ae20f3c36d8d450db21b5c36a8c950b1245dc197844d245618dc1018147028a17042c98b588db7161468086d90dae16d41ae808d21fa34b22e3c5c1032e2a82046d1510119166e2bd917c811b171c2bb89ff1a3a1b6c6a8808d0b3616142c38aef1a89166e3ba857713fe34742e3859b14f21b646808a87131a2a7c55983c7178e00841d583ad06a6137454a8a92931b2a1c2bb89ff1a3a171c680808d0eea1b6c6a8859b14f21b545488a7f178e0f1c8dd8aa50c822a0404f8333065e263422b858d0ec12a56195843a95232adc2df8a9a950f15c41eb8a7f804229462bd8d18811b27fc53c857b0af21b6436b86d50ae22b1c56085bf15422a1c2bb89ff1a3a171c0468a790dae1b6456086d5158e16fc5508d45066e325454a86e58b22050a36dc9ff14f2171c2bb8d1d0db21b5c36a86db158e2b042df8aa10dca161c19d8c951a9e487455646e58b8e15dc4ff8d1d0eea166c36b8651045234048dd8c27087a1dd42e386d70daa113422b8d4f156a18da046c9ff14f215dc68e87750b8e023436b856d0b0a160c68084791a9e115c55646db8eea15dc4ff8d1d0b8e166c36d8d450b0a160c37246db8eea15dc4ff8d1d0b8e166c53c8a910b0e353c21e858b0daa0c6c18b83110c2218545288a7f0db605d2548c7750aee27fc68e85c70dae1944114859b0daa34043728a91089a116431b8c27156b080c10b81f319d52a462bb89ff1a3a171c53c8c951522164c0a14a918aee27fc68e85c70662340253cc5c70aee347483f46e59a02467c6a7459b8b8e15dc4ff8d1d20fe15dc4ff8d1d0b8e120436b864f1aa20d6c36a859b0c7e460c55283990d2a2afc0be8ae71aa9166e2bb89ff1a3a0c6c18484810b8e1b5c0de8bfd06b20d7453c86e502aa056c2d1859b1a8927fe2e385770db227fc68d85e9034205ec2bd8579031e452c5de49ff8eea171c2bb86d90dae2bac2f489ff0c9e3134612848119d642646aa49ff8b8e15dc36c8aeb0bd202344ff87750ada159c2588c1520fe2acc2df8a9b152216142c18d012162353a548c6d7156a1b645598d45161216345484aeb8eea422c57b91c315d612245784aeb93fe470c2e086d90ace15b4046857721162bdc25885c516a608e436a8aeb0bce0e6434a8b7d00121a0c60349ff8b8e02342bb86d913fe2d0459e85e896831b541888309168231346128ceb053a35541458a8c96831b542b685670962305455b4b3d93fe470a57bc6d7232d2bae2e3907e94df17a483f49ff8af615e48a58a988eeb02342bb85c71a6e34745fb8d148b8f) (ReplayFast.packedGroup 6 0x1a322cdc3ff00a2166c1ec835b0902168c2e385f507620d142268637087634d231bd12b07fd17d62d185e5872a0cea2e3c5a30676425c67f45a387fe166c1ec833b0daa15c41c784eb09e22b9c69a8c55212a168c1e78aa50d0632144728bc31789168e34086d91722351c351803f231235142f681a114c9166e19d86810daa0c441848393072e2d948c183bf09d62b9c3418bc51a6a2f0c09e829d11890ffe2d1814906761b642b8856706360c2420081b70bda171c0a4831b061206dc36c86d507fe166a2e3c33b230e303c5fe45a39672168c2f285c706761b6436a831b0622065c5548a59154d17960288ae31a2e0cec1f28bf88b8f014457189be8b47168c19d80510db21b5c2d6835d070e43f465645a380a245722cdcae5072616fc57043ff97c22c3219dc05106762b8c69486d90dae31fc2d7815b11610cee2b8856707fe166c67c83730675166e2cd85a31a5d166e2cd8d2900a2165c36b86d516de0cc22d1c32907fe34b42cd8d290be601442cb860f066232a42ca861102b61dd22cdc1bf19f231fc02886d90dae16b41ae85af02b61b540a18145065e0cc410185c30b8a113431b8b8f0c2a34ba1ffc3ff0b3605540ad88b118fd166e1ff8323027601442cd8d290b0226442f285a3225634922d1cd3303420ffc2b384370a1605fc13f828b14aa338c0a982008b370ffc02886d90dae16bc0a98c7f0b13062c8e2457987b2442219bc4af04a5064636b8654811b2cb406189ee80a302340c880510aee1b6436a83370d2e34cc2f481a102fe05ec147818f18a2166c5df43ff93f22fca19bc57704fe1b640288b5d0bd106462bb86d900a2179c1ec8acf0aee1b6402885e707b20e4c2bb86d900a2179c1ec85e9034248c40c886a502f506460c885770db201442f383d9011a2d1419b858707fd0cde19b85850aee1b6402885e707b22d140c8808d07ff15ec2bc910f13d10cde2bb86d900a2179c1ec8b450322162419b8c3903162d2a19bc3110636065c2c385770db201442f3808d0af615c42b68567003e013c20080ff06e62f0c23e833e863b1b6436a8960832306442bb86d900a2179c1ec8a8e832315dc36c916100a1057e18d831706220c241df899280a306440af85a3066e15c42b6831b062e0c4418481750022004c0cb85c70716314c2c3831d1532014488e81bd0216056404b8245043d0c762b8819102be171c046856707fe0c4418d819700220cdc2bb86d50bea44741968d2d1a362ff48619153063917d62b685710322057c2d185c70716161c046856707fe0c4418d8197062e05d419b86d70d7629f40a986510d7615c42b383ff06220c6c0cb86d90dae17d435f8d291a5e34c42f9865b15811afe1df8bc516222ef235dc5710ace0ffc6968d4514ae353a2e3c3110636065c0c8815f00220cdc1ae808d06e61aec2e3911d15320cb22e3c08d02be056c0c8835d0b460dcc35d85c7195234a22e3c191011a1b542bb85c70d2a1a5c13f84dd06ba0dcc8fa86bb9a5a43f468045c78ace023418483110542057c0c885a3062e0c6c0ba8571080a06f40ac82450e5626ec696831d17f90f0612280a2865b15c42b3831b061210140de8a7c83230234196819118fd0cb60468571065a16142c183cf07820c4418d81970dae1b546a78c951a020ee40c58aa30b8e2a821e0c32d06220c6c0cb8571011a16141e783c1077217d41ab8571011a159c20245f5954a1b6436a85710ace0ffc48c87770d7e27da1e0c32d06220c6c0cb8571011a16141e78317061243ac0c583c1062e0c4418d830921d6062c0468b188b8f184419943c1954a1b6454f85d107250cb61968587078232542e38d00878317d42f983c08beb0cb42c38c8d0b8e33fa1e0c31b062e0cb42b8808d0b0e0f3c8a886d90ace0c44184823907820ee4875818b080a06f457e8a728b8f0cb436b86d5036218dc101815f02b605121e0c31b011a1b642b88567061210140de891914762b6a196c08d0ae2159c0c88c95193a3234196833b880a0d5a0c8c18b23b6057e04686d90dae171c0af83c1007e1c042f985d3032216d41da8d2883231c042e383c1007e174c0af83b506ba1c042fa85c30b8e0f042f9815f0676023436b86d518fe34a42c2858319f234bc0c88331028e115c30a8d2516e20d4c22345f58b8e1c042f9808d0db21b5c2fa8d290b0a16d48e78cf88beb0f040af808d0daa15c42b385f5066e10145a74337811a15c419b83ce8beb0f040af808d0dae1b542b885670bea10145b845f58db21b5c2da83c102be023436a85710ace17d42028b428beb171c38085f3173a0f0401f85f502be0cec1a386cb09860da458786db1a9a0e4435d84e10eb11c061e0815f011a1b6436a85710ace10145b643c186761b6436b89ff0e020f042c447018e02057c52d8a598b7e0e4a380c70114b6057c53347018472160c52d8571011a27fc1e7815f0676171c36c86d714b24624380808d0d721a0c8b4839094b308e42c18571011a0f3c36c8567212a142c52c8cff1a9a0ee43418b5494b302342b390950a161b5c32782390ae20f3c36c8a610d061c06685870114b1298636c8b6906a6298252dca5b0b06171c0468d2902be2bd48844a5b811a31fc4ff8cf90db21b5c52d49ff867602342e385850b0e27fc6948d2f0d4634cc5358d310cb60dcc5934a6b8daa15dc34a84dd011a)) (q (ReplayFast.packedGroup 6 0xc7e01f8718863b00fc37c431b807e2ee218bc03f0eb50c4601f9114861300fc2ba42a5807e0c7a151c28b051e39da112c2a306020a92111c2250616088a0afc023053505060c58140807f0c240af803f0b763092184c15f007e16ec19d41bf811a29120bcc193028d054606289da80a32b5c56c868315a500fe0bc803f02be01441928151027a06fc2c04239864a30c20dfc15f0b7206fc558817c837f04f40af8191864a452a0bcc03f02a2057c0288325027a16042dc914712b9054601f819102be0c9402886d506360c44184829d02a205e42c0819710a621a4342886682f300fc0af85b9032205e43518d4f19d61b5c02886d50c6a080c1ff819082f300fc0af85b9032233ac145831106120a740a886d50636065c5464151865a057c19280510db2160409d908b14dd00fe0c8815f064a014436c86d506360c44184815115ce00fc2c0813d032e0a7442988c10b82231201fc19102a215f401f868302be46141d1922102bd00fe0c8815115ce173c0af831b061206fc01f81b904720e6c56e818102f100fe0df819102a22b9c36b9197032200fc35c8af102f106fe0c8803f0d72054457386d90daa0c4418481a10352174c598829d236e3134668415182a231340df42398f122b420dfc19102a201440af8325027a16040df86b906360c440cb8af1063a44ec11c868502f108e636a8343155106fe0af831b062208e401f91850b820d8a0a8c191037e1a8c01f86b906220c2414e86d716f60a2c3958cef0c9e194424083170be6174c2e88ce900a21b6436b85ad06ba16bc0ad819106220a2c11484810daa0c6c0a88351194e337c0a98353032e265c53e431783221a8c0af832500a21b6436a8b8d121614142c08ce7073e484c21d859719ad06fe0c880510dae1b540df864f074a18d4101831719de0ffe14581f4862f1b5c32785cf02be0c94028831b062e0c2435c8239007e46142e083ff04a606e43a2839b0732241c2c043ff82be0c94028831b062204ec2c08363873e065c55f41bf80a21b5c36a8363074a18cc31a844d0406064427381bf05160ffa0dfc56d0ace33bc66b90e3172206fc67444e78322014436c86d707fe0a2c67790e30d7233a48c18c630b5906fe0df84b087ff064434781f519dd0e960c88d5722721a3a1b1c6d70ca208a41b191390cc10d8e36b865106220c2414e85cf00a21b542b3831b0c6618d42268af70372423c0508363074a143c3958ad2874b057c19283110046038c047810f187e443a1b1d08f0b9e460483a432d82be16e483f431d82be0e6c1d2831c832329740c885c71a990646196819106c6356432d8c4d1ab90d8e02886d70daa18d465186a521bd0646196815f032216e46aa85f30472014436b86d519e245ec6ae865b0c8235642ec8634865b057c0c885b91aaa17cc196419186360c5c188830906c633c41ff90951a86166c6ac84e719e207cc114819089cf082c65043ff86c633c40af8d1d1aaa17cc11c8d5d07fe139c31f86410b2a15c46a1459580a2428a2b8c6d70daa10f453a81f289cf0d8c0af8d1d1aaa17cc18d83090b2a0d74324822919a606f40ac43ff9aba057c68e8d550be60c9402886d90dae356432d89090b010d8e0af833b864a0144911432d8b2a0d748df9109035a301a0afc32d02be0ffc2b88363079e06fc6a683b106761b643528393210a0f646aa8b1f02f50d8e1ff832d02be0d8c0288aba86c70cb40af84e706c6166431b44e7865a139c2cc815f065a0d7431bc32f1a150d8e196815f00a21b6436b835d06c616b46a6432d87fe0cec18d83110eca0cb40008655032e45ec31b804f1532215c1df86ba865b0ffc028899106591aee19d816917910cb635d831b061206f41ff833b0622447c874819b065a0efc53d8a6d035a2ea235dc31b0622065c1ff85710ace1014895850d06b612bc3b2833b063a1aec27686da8ecb24343b24849909221142e088328ecb0ffc2b8833b0ace10143b2835b095e05a4602490d87fe01444c8476587fe15c419d8567080a1d941ad84af02d23542458c45b087d1dde29e82e322311dd617186c68ecb0fac56744e782be0ffc02886d90dae16b459d84e71a991c7624091c88e03141c072432d86360c440cd85710ace0c2420281bd0e022ea45fe818f06591c062b883d306762c2c48846db867605a46a046cb933628140638a008d7f110c28646bb86360c240de85710ace101419d8bd318b20fac0d68c4114f9195636a857d0d2918de36a8311061204f42be869701b60a6a2f2c57d0d2a038434b45c780a21b6436b91ac863b1b6436a831d153a2af42df8ab8863b060436c86d520f60c720afc6d70db201440af85ad06fa0ffa2cdc0510dae1b545c3459780a248320afc59b0b8e13742f280510b2e1a041ff815f0c6e19541b98b148c6f15c41e9859987fe014459b415f8b8e0cec36c86d50ae20c6c18883cf0b32057c0cd8aa50d062a8c5ad83930ba2476455845998ae20f3c2cd85c709ba179457380510b2e1a0436a817d0c6e056c2cc8ae90cab0ffc1918311061244da31bc59b0b8e13742f2868107fe0c8c1888309226e29522f2c68106360c5c1888309027a04ec14e817514a9171e19d868107fe159c2e387650a15171e19d83950b8e179419d45f5872e0f6485c835a8bcb168c486827f0e39171e2f283ff00a22cca2d1c17d0b8a) (q (ReplayFast.packedGroup 6 0x15cc18c86cd05ae20048a182ff01de1e541d0806f0aa2107c3638a410b9e18220dfc1330d52030c09c894500d201440948135061e1dec14382f304b609a41308a1d148628645558a41083e27741ea863d0c9a28fc29a86c50f261d740df86bd8c4a1ada1eac133026a030c4ee8139128a107c156856f062a04a4384867d1cc206fc52286990b16183c6ad86ad0f061e148aa875d0d7a27a2143c2870d52030c3bd8139026625140288129026a0c3c2b983190e6207240eb8a1114820f5430489af0b9e178c5198a3713ba1a7c20e85390d6a1b1c0df919293731ab452247318d52030c0998731143201a409c894502521dec1568ccd23420bfc1d08937146626bc520830f13721adc31789bd14791cc609486a901861dec1568ccd23421cc403449bd80fa44f24dcc6a9018604cc09a830f063229142e081970d9526be2b983190b52443249bc41d100744f4077806e8ef704cc36986d114822aac52146a980d204e40998129026a0c3c09b89af126e0b5435489ef0d6e1dec3128623139602544f282a904c201fc2608b97100226e455589eb03ae2952400c1d314a91dee09a8139126e0c642b986a913de01a44f68269098e200488689eb03ae1b4418786b70c1e04cc4d782d500a204a44ee853d0506450c3ca877b0d8e17cc3364801826a27b4368830f0d6a1adc3078133135e0b5409c89371006200409485730632162c241866d0c121dec4f581d722860aac0cb89bc8d5304cc09a89af05aa01a41578aad13da09a426386cf026a04e449b8133135e014409485730632277429e86a90b1644344f581d70be60dd2354c133026a26bc29e86cf027224dc09489c713d6075c20f914318221dec354866c938f04cc09a89af0a7a1b3c09c8937025215cc18c86090b9e1b1c3c787930f2a43ec8a1866d03921aa44e3875d0bc6104c4f14aad855e1b3c3508133026a26bc16a8139126e01a4028856f062a04a42b983190d322774554910d0cfa19fc6a589eb0c7a183c2f981d70d861e343ca877f22861ab4130851f139618a44f24aa9827204dc55085ab00292a8609c8137002d29a655585a5003928b63ab89d98e9212424c4c139026625040eb8a2a890f04cc09a8a2d018a27620a8c133026a054217cc133026a04dc4b780c5130d03de07b80ef227906fe0618527148901a60998135026e2624061897880a30c3c34086b5027204cc09481350ae60c6409b89dd0d9a06fc5508a2912b62cb44ea898f0a7a149c5548aad039e075c0e981c914d22ca45298051090e44342d385a90bc62cac5898b1b098e107402c875905f21b7c0778068955b04d44ea830f0d021ad45968527057604cc514853d05c604dc4c7813912b61b34094857306322ab48a187950ef61b2431e8ab1165244342c58ab316561694589841d098a3042559c30f0d021ad45968137131e131c351866c956304a48a1876f026e263c09c895b0ade0c5420f89e91822162c263867d16552ab60998a290a7a0b8c09b898f0272256c366856f062a04a4132825b04d209845298b0316562be45558b29083e2ab433e8a890c7a193459086c9164a12d48c94aad8b1616ac2fd8b130eda13143ae4aab8ae60c642d3910c95530c3c34086b5026604d44ee81bf154215cc18c85cf0c122ca42e98051154f0c6418381bc954b096c912811e954712bc12880a8837f04cc09a86890d0a06fa550c133026a1a0c0a8c151145d2a7e1878319032d2a7662783bf17552a6e24491c895332a6474b84591edd2a6622b845b1d152a560968131025624b400789a4952706b42ee4a91859e022c0874a8f81aa0432546c047021d2a2613b86290cfd11c62388308950f0d64211835a95030b1410e4a7f875a10841d74a7d8332215a53dc5050895166e210844b0b36112253cc465198929d622c843e94e715041d64337862a04cc183813701460cdc0524a6f89020292536c133026e09440514a6b82b616ca533c57323f60f5a532cd130a0a3122530c20903e92976099813720f9296e35185cc94b303e452bc11b23161bfa52ad13d2342333251dc2bb0d5927fe213891093f309cc13581568d7f14fc35f419d83fa0af4100419983320c340ce49f7803600542658431061127a60eb841f0bf51b8613484c701661b8403649db80ae0b7c08f49bf87660edc3ab49bb937e08041748127094226ea4dfc2ed0142049c4ddc5430895265e277843e93271344264835893231be43058961886600624aec24b02b1246648c895d07d60fb47ff495da01e0f9480149199c7238cc1f18e349223077403b490d869211023c4c5e70ecb17bc3adc1df2219192629f86488e8b151c84d47338d46187a395d1e70d591c66275843e8df310bc30546db895e029a36cc6510cae133433f46d784f2028a36ac5410a8a112a35dc36106611a96281844a8cc310cc32ac1eb0c111926265831e8c6f0fac1cb462d8a9217ba2f0c1e1057e0a921e0c133026e0f022ecc29d01c5171e21786048b3713242ccc5450611165e28183ac8b2b19347304575899a19f22b8c5550ab6157434282d7194915b625384468acf09ec39944e7859a1ad221dc4cb09b2029a1eac5e10c110e96886860907471ad42db86e90d6d0e7e082809086c71c0c23f43518a8e41c21a1c4db0cfd0cee2bd85ae82db05b41208156807f00fc316432d807e0f5214bc03f052d) (ReplayFast.packedGroup 6 0x277416b828305fd03c605a813500d2023406481390266031c49680951362075c369813712ca01440948319060e267c154826113ba0b5c8a187950d8e174c0de899c816b01a409a8133022502560348133026a044c034808d0192031c0788095026604d43f387e50ae60c64304910d01e626d415785190d9e162c09c813700a204a43ae85610eae1e1437e87370d5a02d44d2836b065203dc4d98aab003903de3078133026e04d44b2856f04d2184489e8b05135502d630780f1026604d43f387e50ae60c64304910d01e626d409b8965062a0c3c05a89b304d2184c4cf913d00f2089a078c133026e04d44b284c5098e269405a89b2812b023409980690192031c09a87e70fca15cc18c8609221a03cc4da82af0d9e173c09c892d026e259402881290aa2104c20e89a9134a178c05a89dd133a26cc16b81c904d20dd2046c06900a204e40998129026a0c3c2b9831905f2023440d89a3128220640df8095090e09a40788551083e104c5158a230c12178c1d285cf13ba28340a882e103920aec1ba40f180d20be404a8487098e09a40df8133026a02344d1851b0272250402881290ae60c644ee852f0eba15843c980f70c12173c36382f501e103de03482f9012a121c2638129026604d404689a30a3606fc4ee852f0ac209a409c8941131203c637e86f1100502560df8133011a01a409a80f101ee0254089c52f13b903de099808d026a268c03482f90ade0c5426084bb098a28945138a1f13ba02d44c480f7022619f433f8a890c9a188c50b8a1b02a20ad403d826105ba1e02089c0b5131204cc51580f10272250418c83070b1616ac4fd826500de1bac1d087150eda058c2fd81490b9e174c0dc8a0c81ef04cc09c8941026a268c2b9802700562bfc51040b58ae60c6405a40f1826604e44a085730632107c20e8a2b143e02d62d2910c812b01a40998135011a268c28d813912820be4094857306321d742b087850de21bf404a8a2b221a2aac2d289fb143e074c1328936812b01a40998135011a268c28d813912820be4028830f03ae025430786b702a2170436581330272250405a802700dd02d61878319033d0256099813513460c3c51d8a2f0d6e188c3128a25142e09844de408d80d20be409c8133025204d41878137018a14c449989dd0d9a02d44eb841f011a1ad435b869f0c1e16ec07884870c4618944e989c9012a1454260807f0eaa30743a184ed08c103c6187808d0d6a1a7c2dd85770d6e183c09c813500d2031449980b513ae107c09989dd0d9a14c417c857304d2131c07b81130b1a2734078813500d2031405a89d70a6204cc4ee86cd027224cc20f82f9098e0144094875d0f262c7407a41138252349c33684e304cd03de32c8139026a24cc4eb841f025215cc2c585ad0cda1de43ae80f18a2e14544e7909113a502360788139026a01a40628933016a275c20f81d702662774366808d0a620be4028812902a21a6428c8d530be6352c554848704d2131c608875d0d561de433640f1827204d403480c5126602d44eb841f03ae04cc4ee86cd011a14c417c80510ade0c54094830f0b9e1b1c3c8879322aa17ec2c5873d0d6a054428c875d098e121c33f860f0f1a1dfc3c98129026a1464356875d056a13044e4862913a502d6099813513ba1b34046813900d203143fa87f30a620be40288573063204dc304910d0b9e162c07986c702a21e3c3c987950a3243ec05a8a69090d02d609c8135126604a413484c70cda1d743558413228627440e485e31381023609a81330a9d01a6099813500d228a42a7813500d227540998a29117e22f42b9831901e22ca4304910d01e6023415d85270b9e04dc4c780b51656131c13481bf0272256c028812913ba14f436387930f2a1d748a1841303922c6c2f18ad281eb14f43ba40f3861e0e8a078c13700d2263c05a8b2b098e09a40df813513aa04e44ad8133145204a40eb841f01ee03cc07880f50e4103de09b898f0272256c0998a2902261b82079c0f7083e075c60882ff01e641dc89e40f783ae045c08a82ff074241dc07b40b5837e01a409b898f026a275409c895b026628a4028856f062a04a418782b3016a09941308a5315f22aac59489dd083e14f414386b70cf6159c046863d1626149c2628776850f04dc4c7813513aa04cc51481290c1e18a43128b21011a1484260872a837f04cc09a86cd13b902d6034855b056606fc09b898f026a275409c895b026628a4028856f062a04a4187831905fe1ca41d0907705e61dfc58983d514a602d459082870d6e19fc04685a51652107c2e0806f1516009c0cf43d580d2156c15981bf00a20f522adc133145204d42a7c2e313b90ace09a806913aa04cc514830f05660aec57c86bd01190f5609b898f026a275409c895b026628a42b7812905fe1ca483b877f05e62c4c2b38287164213044de42f3a0ee0e842628936850f183c311808d0a4e1ab20dfc13912b6074c0eb8a5315562ca2034c051027204cc094813500d21aa406182ad128a06fc2a7855b0aaa130426284c7147a28cc521828713ba0bcc1ea914303a6075c4fe89af14810f562b7813304ca09844fe8a190c52159a179c56f062a04cc3ca87870d8a18f433d860f0c4626e2143c133026a0b5c4ee41bf82661aa40618051026a06fc4fe89dd00d2099409c8133018625140e982ad0252)))) (q (q (ReplayFast.packedGroup 6 0xeec1994a21860a065a4abc509075917761f585dc87ef0fdc27e89568b6b16d490c43f7875e0fdc1d64a1f85d606da4d2cea9000e37ba0c6c459031a269250ec3b12109286e1e38193210928660f581e90031285e138867e942b062c509d1c72395054676d85831dbd02ce0a8919b016528461a5832e941b00247074a0b80163d22502c5871da528060048e108dcb06241e386e493fb09448e249fb851232124f9c3c7066527be22c89eda2de10f24f5c1e705f12796277828d16f5278e00a8713003527761048d808edf1d040b18a850edd275e1e38aca93ab115c35d49d382de32224e8c509075d273e1048144939b00240058e1e8e4f1374393861e9397002c7a249c9831627d24e3c4fd080d2706144817c8b1309442c449bd840605124dcc49b0c9d26d68e780168dcb1b9419749b384a2055a4d7c18b176d26ae2118016934f084422d8084934b116419849a383ba0a92372c6e50b951d962bb876507a9268622d8236933f132423d498f821601224c4c5410a21256e05b91730e8a028a2dad22902de05540ab83510b69255e010878106120fc41d5495583ca07ac0264953875e14fc28743f787ee1e02162c2c5032d253e10f82c70125253626784cb012600d400b494b84ee19fa4a2c4c908fd24de2768c45069e0e5a499c2bd043d24be1249130921b48b4703480380e60132400c24d036a05623fac2890316297c8e247e7851230b23c5c38900311e1e06d87768f0b0f3c027478385ca0a923c0c3cb06111dee1bb80168e630b94398437b86f60d623bbc2c102151dd624a8993088d1d7e1448757a38207da3a9c289214119761dc865c8b330ebc53f85988e9b443c0934737847e1b5c0ab473185ce0562394c56308fd1c962b5847e8e1305ac0ab47078cb62bea37fc04b0596013237ec16f02ad1bc609b86f08deb38e41058e6c8de304d404845b586a61bc42da46eb8dd637bc1048e3a8b6b0d4c2da84250bc61822378c1df0b691bae10582111bd11b8610582f385e60512365c24703f91af6128865702ae194424d85a104f619fa35cc37706ad0de61bc8e288d570a3c83c46a98cb2187234ec4cf012d167e8bf859e8b37140c1d2859b075d19ae89f8e2a8c970f648da459f99920cc22cbc37d235d1656226856c8ae313ac1dc8391121a0cba2b3c4eb212d15861458c2c8ab7082c8fc43ff84160ffa2a7c50f00a1146e0ef81b689c704bc552436389aa0d8a262c12b0eed0ade29282b6807f007c01f44bb825e1e2a159c421056505462638150890f149c51d44618b0e11dc88343d58b6e179a1c1c38314f10e962dd8596874709ec3af43a185962a321cdc4d70acd0d0e13e834286a313342ca42f9884e01da17ac32316450bce0ad8cb902ad0ad60c78d60856715ac2118341067e161c23e4291816e45cc1a880a2850f09440ac4283849207f2133c4c30b1a19aa132c1d9036d08867288e6b07c6396a0dfc1db05d6054c0db419f86260c344f9415184d219aa08bd13d08c61d0c37a411580420eb2089c4a70895039e35c864a80a70a2c0be4051826604d4073805100a6062c61a4053861e0c640cb805280d31d3437f40538226009c0298051026a01a409c894d12aa24bc16a85310a360ab452b80fa8227014c0288133026a039c09c830f0ae60c645d5819b031e044c1e98a9d129d044e099813501ce01440298319061e066c5d5818f027225344aa81130d0224bc156851b00d214c416a8137123e0c541c685bb09ea1d4c3928707052203e40f6807900f601f44a589530d3a0882089c139061e1ad462f868712ad014e099813501ce01440348053179d03de28c868709e903c62c1866f0b5902d62c1866f0b5d02562758394811b0fac1c94069811a01a40288133026a039c39e8c57012a28c42e98aa714190256099813501ce0144034808d0e7a1a7c2dd8319060e02540de8133061e0c6450a8177032e282a04acc4f18ae174c2e883b4811b04cc09a80e700a2317c04680690b820c3c18c80950d0e065c50240958266023403485c1061e0c640cb8a00811b04cc09a80e700a2317c18786b5012901a60288133026a039c18780690d6a317c0468095948a28bc3448a4c811b04cc0348051026a039c62f808d14521a0c518408d82661a1c3428a4680d301a409985690ae60c6439e869f0c1216ec2028a3880d30144099813501ce15cc18c83070e7a182462b8a4b0bae06f450940518ade0c5409c8133025204d4187813700a201a404680c9018e2594496809513621b4c0eb841f016a03c42e789dd0e7a0b5c35a86c7136a1e343c890ef0a320abc3bf91550e5e1ab42fd84c70c1e162c33f89b281e72fac0058bdc81e302d409a8069011a032409c8133018e24b404a89b1083e075c36987e7026e25943f28051061e15cc07886b7136a146415789dd0d320b5c6a985bf0ba217cc4d389a91a9603cc26084c5098e26ac4d289b3066a167c1e7839b0b0103ce0998137026a25942b781290e5e3044877825b04d21b144d089b30c7a3982078c0b5026a01a404680c9027204cc063892d012a26c420f81d70da604dc4b280510252183c07889b50a320abc35687850eba130426389ab136618a44cf89dd04c215c2078c0b5026a01a404680c9027204cc063892d012a26c420f81d70da604dc4b2812901e2189431789b3135609a426385150eba) (ReplayFast.packedGroup 6 0xbdc3cf80048477248448f817712450656116803500760bb409482cb16da0c4c0ca422d813600ea01ac03b013600ec176812f025208b4020803500e2010c11d823f054a0b3c11e87c3000a2bc43e28a1f0f311f0e09787d90f8e17143f0423f807608b4038823b006a0104176812f047a1f0c00282f7047e06da3e1d0730f3f1f143ccc1770f910bde3e381770f9508f63e887d3000908ee5b7823d062108b601d82ed025e04a4098879916fa00543cb891f04da06fc49081771246034c1888127000a07a42a18549007a008449585ed1252249c49285d5071e34aa01dc12f045a04ac11d803b003e0bda11dc12b025e08b43cf87c3047626023e1c2cb03291e7e098812b025e08b448e81e303ba26044c18177130e00ec095812f045a1f0c3e080d6845b02dc116455385d6268a116c553045a1e7c2a9880f0256043c18682cb141201dc5a0842d140616fc503480f8aa608ea3cfc553021e0b2c0958131047624ea2a9c03b026204ac2a9803b04de1e7c4078103025204ac0388311054a0bac49e881b02ee204a49ec12b003e443c49c882582ee2042407c12b101a203c887479f807604c409580410aa71e743cf910e85ef1f0c3e080048477062c0c78bac807708ec05b823b05ee00ec084803500e2154c1378311025620940bb89399032206c0024825825624e22a9c2f7021201c401a823b104a0b1c2a94939901a203c002455385ee042411d803500e2154c412c26f025204ac15282eb1049154e11d82f70212010c0388035001e04ac18082cf0aa6209640988110009154e0db813b0aa61354528800506820c9c23d455382560cfc2a9893916e620945784939864e2bc22a9ca510c750bde17b855302110bde098812b0f3e1e7417b8943007a001217bc13102560bdc4a087770aa702dc11d42f7807608ec0958131127605dc49e81bf12720bac13782f7061a0b1c0db893f048a2e1217bc12b026224ec0948b3d0b86251a01dc13102560b2c17b879d0f3e043401d8004847704bc098812b123a08ec17bc2cb0082043211dc131025604bc48e82fd05f60bdc2a9812913022e0c4c38177130606fc17581dd037a06dc4bf85cf029208ec15282c7130a04fc0b0871518661e3c14786c7131508ee095812f130209ac11d8985170b04fc619828918d52e0e095812f026224743e187c121ae00d4002476980821da25bfc04302192df600a826d16d92dde216804307a52dd61958b5a968310cc5a04b7396e633ec60f845f1a712dce5b98c1708b6340a5b9c45708b230a25b8c2c704392db616582a503c22db25b7c0d30582436a5b6c1e300292dae163810e96d30b7c08e478384d61e0a5b3c1b512b92d96086809096bf37f472c84f11cd12d6e5ad8b5f09da13bc8174b5fa06a13c48164b5b9e2a3c342758f0a96b32d647718ed909d63b5a5accf9709e213bc7c14b579fde3bc42788fd4954b2a947f28eed09e23f42552caa509de13ac7754aa5954a3bda5aac4250bc6433a5a9c3990a212d3e1248656969b129c12480aa9697197c7dd8fbf08b63a7a32fcb4b0cbe3a925a5c45f08b23f825a3c2a9168d2d26219860a968f097c8af4b438112042a5a0c1eb00ed2cf617581df054919de26b86769677193c86c865704e2161433f4b398992166259bc5b70d292cce45d834f116d2cc6264853f06112cb62138356965718cc164821c961b2c348834b29885a005a593c423164b109c00b4b2191ca29f42e088e0963f09c40534b1d899a19c458c4b1b8176029a58cc67509b6029c0528b1785da094a345c4eb0d15023e31a86330ca60b1c135808f04392c5614e82e501552c4e112829d05d20392588c00101fe0392586c3450c921122585c54301492c262bd827304ee16ca583c889111a0d244484b05a20e2c0e26483089603064c42a44e58af6139257fc5c111c92bf6071854301d12bee1e6834095ef069c0d68fde95eb21f442685c111012bc609d800495df085c5574aeb8042008c6c14ae994fe0f5a271c2db09c51bbe29d86ee929b13244a644c58d9a13122cdc5bb0b352aee2c18aba95cf04ec5e149578046255a4e8c02313a12b9609b81350126304a571c275043d13fe27f83ae95c30784166819a95bb0afc14d4adb86fa16ca374c325027616ec3744ad989da417a56bcf5515a7001c70d4ad187c610f4917832b07252b3e1b0901e959312248cf49578b76255a4e8c5bb13a12b1e226863a958710fc2758f74958310ac55fc1e90c112af60048e1a957719bc3194a3f83ea28fc3464ab987c6439a55bc4ef20892ad613682529567006c00b81e702e92ac624c837a955b14340284aab88f618ea25dc4c709752aa63a38492954f13ac8eb916a8a9f13ac85d429f860e0c3c14f854e954b13b47ed4a9d818202a23abc28b0ead2a360f182c495173ebc0038e389513001c71a4a85831642ca53cc6a10c7529a67ea85b71fb5297e3648a57823e1b8e371879494ab001c6f64a538cde18e2526c0071bf5292e337864e948f001c72c4a4588f618e2521c28b1ded29060038e3687ef16ec1fb40a981520a1c8da8549213528fe35082030c7528f61068f7c9477001c7264a39835a2b7a51bc4a306b128ce11f87089463115c2cf4a2f851207dc0a7817e8153094425791af02ae004c0544a2b800e37c2514c35b07b246c2513c1ad2211289650a8e7a9447)) (q (ReplayFast.packedGroup 6 0x17660038169180503ce14f83c114ba03cc52e83c10ea90a7e001829f19ca137409981372172029219bc18913e90a7e0018a5d003b336c0048be2800704cc09b800314ba00740518229053e0cdc283909318910cde00e800314ba07b463c80510abe09fc5b08bba853f00740018a5d026e04cc0518229086e07b41878307053a014414f909314c90a7e09b8133000602940f6830f060e0a740288443003a297463c8569026a1764288801f01262eec60c8189176d007609b8133000602940f683070272297400e83150146129c12980170ade04e42b981370e75057e187830702bd0076001801d026e04e400a815b00122f344e78bd6803b04d409b846d0125000e14f8003003a29b43e54003853e000c318801d026604dc05182510016247c5724003853e000c00e8a6d0016332a00ec29f068e0cda001c29f068e0cdc0f68767053e0d1c53680030ade0c5409c8573063204dc2c3858307160072001c5f714da0a7c3e58133026e02942408a6d0ae61c5c0008003003e008c86c83d30de2247c1a246f1801632ac6618ad1196917de14f83470bee0cda00ec175003917de09b813303da0294240830f060e0a6c02884dd0882206a14fc133026e028c491829f18321bc42fb81ed062a04cc1878137066e0294326821d1236113422c86390b0e33ca19bc56f0ad204cc09b871e853f1bc42fb81ed026604dc19b80a3014a04ec3f082290902248414f8767124a249c3cc8cf6924f2d8c8498c42924b07b419b85f7124604cc09b80a30fc202942408229027646ec0f68767185e24940b48c1c924b2d8c8498c088e2f04cc09a8924853f04ec0f68133026a0a7c8d48717124b2e04072471782760a7c2c3857300460f4c1a2429f8e2e0a7a491c135026e024c490c91f0bed1bc62fb8135026e1bc4049891f889a246e099813722fe0292378c6f1185604cc09b80a3045246e4606471d8b0a29aa378c6f10412083464c46f1826604dc65c80a28c6304cc09b871d014917de09981371a2617dc11480a28bef246c3f08d3f02760c8c0f68135026e24842fb89231842024c37886310b02247c3b3492383e6082464145f79a7617dc2fc8c20924304dc09c86928ecf0a7c0998135061e0c1c3b3829d0046038a48fc5bb02d2348a48ec15b16691c5e4f885bb0e2d0a7e2b4829e923707b419b481b826604dc05180a504a212bc65d800b1a251f1e09981370f8d204e1df818f14b5203e0038ba68f3f04e4099879f101e204c017893b00c62522409c139026604d449880631259203e0998135005a0164015899a8f3f203c015879e901f04e409a8951005e24d23f0c133026e2a8a3ecc1ad15991f4e0048bdc8f97002c65d47c78492028a3e1c0f30eab001c0048cae8bb31d542ec87668f7f001c657479f826604d44e2805713511db63b68cb48f3305a4683476d800e2fc23aac569061e0c1c3aa47678ad20c3c183829d0a16014238bc569061e0c1c38b45d9826604d418783070e0217623aac2a10a22014239dc01502de0e2a38bc29b1559157e2b7856902660c3c2b9830700a200fc14d455d827204dc4da447388e60c221b4c09f00350d562c285b28503134c1404243816e090a1a6c2fb02b20bbc15242fd89a6111a17dc15703b60562142c4cf09aa111a11dc4cd129508b67118f9f1c5107e6147828b1da1065617582e706060c04100821c82cb0bb405341638a721b340eb85d121e5053629a86850d8a445c356412988f60a1423e4107820e3c5c55b903c820f037482484f11e31037627684eb1e4500ee1c78517006f1d543a784f4806b00dc01a812d026204ac06e803b125a2a540068b41133226c42c8810713520be44ff81e3133a266c09487150ece1d040d6818f174904a617e82fb02c605940d381891749041e095812d136e16442af855d05fa17442fd876d0e760d2c1b440dd806e026c01b8035025a04c4095892d152a00340398071133203742c58591221a26c206ec12d006a04ac01b8131125a00344cc8071152a041c06e812d025626642af855d05fa0bec0b187170e760d341b44107806e00d4096812b0136027c4d640dd8292287c0a6899c8077026c01bc035025a04bc0958965014225dc17687bd0262246c3df8005007625a40f1803700ee0be43898565085a25d41aa8971024e25cc1a4802301be34341c78978807704bc09680350f7a1efc0958965000a04c448d803b002210c44b38107168201dc4bd830d03ba25ac0bb896f20e2037486d854903f225f42f6897512da174409f8c8e820f04b40978131006a246c3de87bf02562594050800505da443c01c8021024e25cc2a1854912f225d41c78bef06b60024686403b825e04b401a87bd0f7e04ac4b280a112ee0014098891b12e2006c0f381bf12d605dc4b790710aca150c2a4807712f225d41aa803900420d244b9838f1a1900d6116803500760bb40978129020e09ac16382a5032a08ec0f187c7021908ee116803b058e04bc098819505da04a413582a50f862db411d419583f22dba083c10705820c340ca822d006a00ec176812f02621e7c0df879881a30344093479f845a00d44f14799847601dc2b2812701a20bda083c03b0f3e0654116803505da04bc0948799020e0a943e3c0d1047a08fc0ee87c383b600523cfc22d006a0c4c13689e2820f2d94083479981a6435a17bc23d047f) (q (ReplayFast.packedGroup 6 0x299e31f86c49257188c33d44bf831624aa131c4bf04c528b621c852b14590ade0618537056d29961a0801915f62dda52ec4db04fa19ea52dc6450d8928d61a484928eab107c3aa4a098316063c6ca4a07899e055a24fc49f0895280e57b8e2493ef07d421f86170d1927d6343817c938b135c2118156938707540e68862936f21d447585d311e10bde00082f6936b12a41ad49b1802a10c400d49ad9c0e428471549a980b608b24bec57d0bfa179a37ac27b04e209f44be8565062a029a2e8c8450f4220fc09d857d027a212c2f385d1037220d402d86f51c2925f613e8271014e26a413e827112f926a613e8271099a029a4d1c8cd08621ec24cec8a9112607bc45e499b8956055a4ccc57b17a9262e41a813f109925f64be8156930f151c258498590b60d2442f49838fee1ffc1a487fa930301fc03d87fc92ff029c4bec547014525ee0f4813b099e09e40ab85fd02e925de09d813d15691b8e08d86e30d8925d636981d522bd19a629b853d1205098e30a82630cd125c609e8089043925be005896d0a8215242a2896f12e202ac09d80010afa04f4052894904de094c172886f01d61a7c144828b1e8125be09d813d12de25ce05580a505ca3c724b8c1a70352395c1fe8e6e92df00042be869f01d625c2378c001027a089417386f092db04ec000857d001625b429f854712de06ec2f381df036e0b9c34f80eb12e6232c2558f2092e712ac8294971827a408c4658f0492df25b4005896f0956395a4b7c57d12da17bc00581a710ea0fac255904e92db002c1ad896b800e395a4b4c51b0bcd11a6234844692cf229c1a4889e92cb076c0db495989a2132c223495186b20d5c2a2894b87ea055a4a4c13b027a02947bc80aa928f111c29f8448928712741ad85410895250609d8001001a09e405d817502ae0784210804c8f7b020403f87bc9237246c4274913922623e430a8898927f15ec09e822304ea2caa49ec001117a031449c493b8af610a421585ac926b2114423858d107505960b2812692630b0c14e492d918e175c4374927827a249a495c18f1b0524a60c78d74924f07e4493445f95323da47c9845f1d21249e09e8f6305123b8a07ccb2f01f124960c5884e92473e9c490c0071c61247e0c983bf14f9232e27888ca9237217404087ea91970a3c45e481b9d020824781480f8002003402547e1859a1f4e0f2819683c7000415f81990096078c0cb47cb809606623e3c13b03b206e23e1c57b027618ec04c8ea88f7f0c04093479f800204f415e8b128f331e646e182891b191e66147828b1b0d1e0e0c58d930772365a3c0c8c51186184445c402b805200ac42b403b8a5a103401d47758002012c546804e8edb1a0414e4767827a0c34189821c8eab075c036473b88da000a38fc35b150e15040ab4717969a129c09980e108951bc607282c10539192605b80a48c63059c0b581388c4f0b3c0854339867211c41ac45f788420dfc1a045e18a8a0d04210855c8bb3262422545a188d6000a11fc549084e049c84d830106060c1417682e900ee45cc11f894d02ad15ce797828b1dfd0c6e14782892036439c809423f8ae6109c03b80b700f2101c20085b9064a16646188af1000a0d4c04980970ed20c6c10f8315099a183c0ba858b047b08fc11e8761118508fe2cd823f02ee1d84432459b8f921d8443f459987820eb402180928ae702dc24c815706ee2cb43bd40038006111a2b7c423085e0f522b4c8c9119616022afcac5094a04da001c0031619154e00185528abb000c5824473800611ca238c00316050fde0018b3c8783000c59c43a9800616621a9c00316610d360018782865b000c1a6431f80060fda18ec0030b350c660018780862f000c2384315800627da187c0030c910c2600185e0860f000c196429780060a5a152c003063d066e001831c82bf000c18b415780060c2209cc003054904de001835b0a822a1c3ba8308826b09440ab86530b4209ec31384d30cfd04ce124820081e71a1430f40518312270201fc477068900760d3884c8007000c079801d007e157c5da403f80a20f043b681350ae615a4079856f026600fc09b80a509020f0409c8c3d17ba00246578a5d188a32ea09cc1350ae615a4079856f026600fc09b80a509020f0409c8a5d0016066a09cc007179e31145fa4135878200744078bb2803b04d4001831502720c6409b8693154200541c381750782007209ac05102be2fc409a8be682bf04dc0998051014a057c18c8307078206dc2b9802707a22a7c2b485d908020d4c550423988b227ca0afc0510006338466a813587761572028c0f300a20c1c187815f00460a842dd8239075204d40998137014a0f0455083530f8508e60798051060e0c3c0af8023054204d40998137004202943e3856f0ad215cc11c8aa10bee12c41c58335089117de09c8573026e1a4c1eb429f8316173211cc5bb027a299a0afc239026b03cc0288133026a0c3c183829b02be0392079c29f078203cc52e819b00160a7c07983c114ba1f4c0cdc7bf17d503ce099813714de0a7c0798325027a452c18c830f03360a7c18c8307078206dc0798325027a17dc5ee8bb316f20c9409e90af0bb117de26e800708822fd22ecc139026604d43cf89590bb229c401489c28bb3015c02d8a3481e70a7c1e0856901e61434285913104921db42ec8169199d) (ReplayFast.packedGroup 6 0x148c2928806927b207c473883d1116215c095866905c6097c0e683748c03193c32b857d0d2e0b9405284db06ba1a5409e830d053614040ab86011532077446ec1db00311ece46e881f1756239a310c93d018e030c41443c5882a0cac47987b311f612dc09883c50c41232646488550b86234a539c0010afa101c53981c0963b2c740ab4bb185ce1a5a579c54305d2038409342dd85b20b745794baf829617547144bad85ca094a5d5c4bd09891fee40487ed0c9a1fea0f2c1e50c152ea629e8a570d852e8e0058f0896a3002c78c4b2b8a7a29b258fc53f02ad2c6626b838a95ab15048764abb89b602ac2a181568fb3191459546cb9d8a3adc8448ec085f70fb43ec424d9576463407842478d96091c17d4241849a090409c4a5f8a0e40348a682990c5e1a62508c21708de025a4f3c1ed13ba08341058d7493c30efc84249df835a48ca3f4c3450682108c2394773877628441c9476f8b221dba3b6c13b2205054e0ed82eb02a606e22efc6890bbd1d6e05b80168b43161c2d046bd8d7a43623a5c78f0e92124a33cc56315a918b60ac81748c4314d4140459d8b3a188428f852113c118862ce89df0a4e2d422cec51d0a4614944f3427b852a1a5a033c59d0586019c13d81e90c421cc409c40678c5a019a338c1310eb9189631184788b3b1674033c77300ce0c8c190838b0e95167633886250b3a07fc3b986790eb6055233cc4cd163119c631284db099a2c7c33c46258ce231922cec625204d0a06366911a80cf167409e806704ef0b2413b406780ce1bd41408a6b08a51d2e88681eb00311b063c6870b0d8220c444189db0f751c5644d888d102a193443546d9931604fc406886910b6193616f8a5e8c5b136c32640678b3a18b4033464d89ae006a316c0ad0c590bfe5d4864d05fd01f603d807d111d019e2ce8ba90db2136c1a18157095a019a36cc59d0c5b04ec37a8161221a07ac00a42ff8dea25fc36c867102ad05860f4817480cf2ea432b863d0ce2188c0ab8529049e44340f581df00ce1e9c448888f11361f3443584b501360b8440a89db14be1c3444687490a82124421c889280cf44340ef81e903d6070c0ab85290fc2019c434884b11061eec3f182b1027e097c098809b10620b7c4ed805723162f648af40678d9a44340f481eb0386055c29487e100ce262c4268879106a21dc3d287c9056212d412f81310136204417182ff199a1d2c38a849300160582033c6cd221a07ac18681c302ae14a43f082e10c5a026c01a806704be1db43f482b1027e2e8c8a187150f2a05840d486c88fd320344ed87a28edb097c366813d23161c445a387930e8e1b143b6885280cf07a40f5830d038620cc5d587a110161c3c02b86df00ce009c014810f0fd12eae0f581e90f42276c405462d82ae15f4052862d0c092ea637a813b027a15d433e8b190cf12e9e2be87890c092e96195851d022d29b620a851d14d92e8e36682e119990dd6366837484fb136c13e867c8c4309ec0ba459d8b3a0c3435b8ba30c424364302459d9746167486c860a96570b743648b2b0921117e09f845e93bb367c4ee8dc09747443418686b497431a4435a427784ee189410f4b9f85c61b1259cc3ab09fa27120fec24503f92bee2dd83a715f642f42118b38973b11ac22443f187e248fa0fec1fd05f70bec10049f9840607f217dc2bd0e620bec4fc4b9b8b0a1cea30fc45b0422187a4fcc9f90271067e0cf834c879340341e48956822f130408b4b99a20e03c42158316972f12b40ab4b958b0e2f525c8c48122e52e3e26a815692970ff44a54a7ba40a29ec1ab4b8d885a43925c5c359150e10ec0ab4b8987ca10225c3c21703f92e162db83d50bde077c50f4b838a7e14420dac1b5229d2e062408ad096fb0f9464b4b79864e43625bbc56b21e924460b7891096e707640cb44a38a86426a1cec33f073a0d5a09bc4a3026d2dbe1ad8a870a82264c0ab4747839a0ac417f431f80420c7a1a6c2bd0699123e3978747091d2db62a0842102ad2d962a2855c8bef161490c8723245213242a285f702ad28de1b88a36969b16ec4f84b3d856648fa59cc5bb062e0cd427e83ac9223055419083870e0600642168af100722442598c301061a06da33ac3c7031e173210cc67508ea0862589d14524760dc453dc54516250f2628283cd0792008c236846502ae2cc42a38a7a966303ac07282c1021d2cbe19080050af6264c88340d78b0e18ec09e832103fe026416180d702192cb613582530602087a595c7490f1d2c4e1a09107084211ca4aec09704d6253a17ac5bb05e9092e4ae824b05de028a581c0b7012e024c4fc8b02961b02dc223809701261284163821f160b09cc18a494f929e025a581c2c7043d2b961868313043d2b3613580a2878314141e0844a826b129c09a856c956f11bc8064ab5a1ba024a1e0c5770a0a008c1e04aad899e024a09bc13708952a8e28184489543112c1e0c3c108911c5e38b89bb1699299e29a8a6694b714d452d4a9f83d209b409c4a998b6e17a2058c12f0a4201f40584a5f8a7a018c2eb8a5e87df10441f74a9585b614ec08f41bd86020c340de4a8d8412083476f4a7d89561572538c4cb02ad29be172830893d30b0c09c466593d219943aa46f988de111a20bc6cd0ba6105c88d45a983d216a437c4a6d897a0cac87b4a6b8c4619fa2cec59d2219)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19344378b85037513e6340863d0a0214d40cf80a50cae000415c81d392720b5c36287910dbe208409d8013001e202c3ce841303a62e140dd806d00b6204223fc63d02a61a4432786f50d02067c05284db120620c446388f10a6e0b5415680c309f2155425a8a5911f601e43118a6b070e11fa27cc691118e030c16a89030a6e046c38687490c7a0d3c249419f833e240c41888c711e2236429b82d501860d2425b811b03c7124c3a4870c833f067c28081e3116613e440e4501904e22ec27cc0c30571078e00084b703c624e441082d706921d2c36241e3896e0ae45cf80c30f1e22dc3a48a3482a7193c32b863d0afa1a0434b869505ca029426d815316da0d6c27c85230a02067c2a681e311ae240441788ef096e0d243a58b9e8a9b1f943ff819f13061fdc5cf84b70e95148e09e80db11f1067e2a6819e83c713e42be86950c9e195c34b82e5014a136c0a98b6d06b618f434085270a02078c0cfc5510a6a14e40cf88ce83c7193c2be86970d2a195c17286f5014a136c0a98b6d06b61404293812d09f21b3431e813b027a1a040f182b905c62e7c3c687930efe1c44243811f0c1e19fc5c280c105362b74186857b0276287c8d18af50b62193402b800d0f61078e413882103c62072280c6f50af604f421482a50a0213f414d82bd0a4619fc58c83350c75148e21483cf066a1c8a27cc57d0d2a193c32b869705ca029426d815316da18f409e89031062245c478853702561b3c27c829b15ba0c3416088691012149c0f188d90b82243c2d2876a83c712dc1a4840f03c513e63678b6d11e2140406d82a502ae202446c840b0a4e12dc1a481e395521cba0a9c6570afa1a5c17286950c7a04f434081e302a60c3414d80c106d62ed415c8baa86d7207c47382b98cd20b8c371415382a6173c2bd857d0c9e1bd434b86950cae0b940f180a509b618f409d8681062206e415c836b06be15040ab89c50816109c1a084f90cde11e42ce85230b8e1ecc2b445c795ea15bc2e988628adf170c2e2890a8a472eac47344f98276489a15cc6570afa1a5c17281530b9e04ec0dc864f0dea1a5405284db060e0ae40ba860706be108c22fc42700310d7e4db91fd0bae1754487419f91d220840cf88f0857315b4052866f06c5067e25b84c482a715f432786f50d2e1a5432b82e503c6029426d8001027a1a040a982b9033e141c2b6829b0582013c1af867f06c719241b1439b8bfa1a9a1afc57d0d2e195c172813d0d2a141c14d830d09f2193c37a80a509b60c1c2b6863d0276292c235817506be06e40328019138a0e8c1cd88110f4a016443a439b8736015c02d8820874735b41e38e4687371e743dd864d1345019603284270862268c40e88d90c9a21c21afc56f12c21a9a0cfc6810c9e15f434b865705ca1a540f181530572029426d813b027a0e8c1cd8a4b033e0d7c14d830d0d4e44342128b8486bf14040ab856f06bd067e2bd863b0c92067a1cdc6f50afa1a5c34a81e309b619fc1cd830d0d4e169442a85c511ad0e6e26d86f50cfe04e42ff839a883704f449943a38c9e1bd405284db0746106c381867e883715ec1a283410d02193c2be86970cae0b9434a81e302a60ae405284db0c7a04ec09e860f149611dc2e387870702003c40381570a52140414d81bb054e1b043bf86ad078b219c2e1890a8747193c2be86970cae029426d857b074619240cf8aaa87471a04327857d0d2e195c17286f50d2a078c0a982b90af6029426d813b000219fc23c83a307360c3415382bd05820a540dc8099083616c459c850d0a520f145da441b8b5623221e2c12b09b611e437a867f0c7a15ec000857d0d0216c422f8b39001e0b8c28685410e2a174412f89c306e90e6e26d86f50cfe15ec09e829b027214043008157071216c215cc6f50af615f409e8569103e215c472866905722ecc307839b126624f21afc6490251054e291835d0af60d0432780a509b6054c324847e82a7193c32b86f50afa1a5c17280a509b619fc1af857b06ba0d0434a82290c7a1a0422383a30b62054c30083110b3a003430183c511c2106c3d94603827a3fec7b691b920710f1619583c511f60b8443b460189b61bd40b8867e874704f41b5830d0c060a6c280815686d700042be82970c1231dc2b283ab0a190d7e2bd835d068215f432786f50d2e1a5432b82e503c6029426d863d00021a041b586010cde2edc09c8311069a1a9c153804f074617f41af893d060e1054195880708f2208c26288fa86d715ec1ae83410c9e1bd42be86970d2a195c17281e3014a136c34085230cfe2edc09c834d054e1a9c1d185fd127a055c183852908f212f418884db08f2105437a867f0b16201c04c803506d62c3c22f86cd0eb1117e42588fb10d2117c44d44bd897a12dc47946a782761a9a5dbc57b0bfe16c40ed8a988a4715f434b86950cae0b940f180a50c7a148a0f1c13d15ba036c0f145238c1e15f434a86970d022edc3348bb30a4612dc48085c510bd2ece09e88e711ca0b8c07a878d0f261dfc388848702361fe406088f985820a6a291cbb30a3a148c40388f901161e1a5dbc80d105e171440f46018c9e195c37a857d0d2e0b9431e813b00021a04300813902ea0c441a682a7057e013c49e880706be2ecc5dac80d0b8a20ba5d9c415098a2eae43485c5122d0d7e1ae835906be12dc504885e900f) (ReplayFast.packedGroup 6 0x8162239059088e04ec7f184dd00163f7482341bf8afa1a7c2848065006a04ec34081631dea06fc0d382b91292220a0dfc57d0d3e142401a8e0282c719a414488c705c62e7c4a4879310de1c4402e811e825b02ac2be81630d3e137434b844d00ca00d409d813d0d022524052826f09aa094c49582d106020c1409681bf0512231c43781a9034e2ea20dfc13b1ea60a240cb818b10a504b633482b90236240c48a870d097204b20b1c0350185054e11480aa80cb01944118831104e14d401a857d0d02252405580a5102209bc26a82e101fa1a5c34f892b09ba20b431f84b914ce1e3c096c749087e1242094c7e10bd1019601a857d02520194061869e825300d42be80c30d2d03f609d813d1759030e09d813d12e5019641384b510621b3429a80010d021a4449c82d700ca20b431f8a670f1a1e3c3c990d50e8643ec1318815014a0b24226813d127e09d403c8089043e1f94307812d055a14843ae80fd08c6102c01383c306520f5c40f4065815600043488939027a1bd401a813b04a6252418083051022065c0bb880c806b0004340863d0cae193c0a9803500ca209c41885350d9a030c41184b502521a4449c82d70d8a1e4c249854116da055c40f840b084e1474338879c825312d441885350afa04f4340869f10520b0c172829b0a2a10e406084f313b21d42061c0651062209c29a803502a6193c32b863d000215f409e862309a6030c34f844b05860b9414d847d01ca022c05240c389a6188c366813d04ee20542bd80010d021a442a08b6d127227140ab881f06820b5c1548425084e1c94362882b0f3a01e43c6879503ae04c486a91430ab209843f2808b0f81019601a81530c9e1bd432b863d0afe1a0403280a509b604a406181630a822db40ab806d037e23ec88980c1057106fe05284db0dea188c1b18a6a82c718f432b864f0dea054c01a806505d6029426d8129018600042be813d0d021a7c22582c30536030407282b9037d04a6175857d027a1a0420581570a821a7c161829b0aa60fdc06082b9121e107c3dd40c38cae193c37a806505d604ac0a9863d0afa04f434080c30d3e0b0c14d83f701820ae44818907121e12d428a86d31459030e22684470c9e019405284db0cd204ac01a81530c7a1a04348854116da055c212806d0a1a030415c836b1206231c487851d096a0b54369895e80db04ec1f981ba80cb19a401a813d0c9e054c13b863d0afa1a040328301061a0a9c35782cf05861a7c052854109b60d0c4e2815716da0d64205839b038202dc3528129097a231c44d880911f60b54061852101022962032c669006a054c32786f50cae18f4000813d0d0201b40b180650d220b9414d81390182039405281c3040a0ae4483888310960b7c54f81e70236243c3dd870b0e1e070402b841f0e9e1b7c1c6806b09ea009c28a8a9111f501960b1864f02a600d4036863d0af615f434f8541138a0d64249815716da10941a081c10d4a1424312841700ca00d42be869f0a82055c212840b16da193c4e286f50cae18f434080a5049e04e40f08941021a12f448188c7121e21a447388fb101212d436982b6897b0ae425e88b901861ff225ec4f9098a12d425e88ce89f3148428e87f8882f19a409588391096210c41a883b1082211441e82d5096e147420b41638c9e054c01a806d040a058a249c4db014901b60368a98840b19a401a81530c9e195c31e80010afa04f4340834706b2135c4e289430a821a7c172829b0182039405282b91206220c16f811b0e1a1d2424984b5037f23ec311808b08f9058e3278153006a01b40ad80010afa07040b183ad14e62ce422f41638cd204ac01a813d0c9e054c13b86570c7a00042be868107321a7c172829b0182039415c889b1106243c12f82df0da6046c388874710d2011c0cc406d884a019c032c66f0d6d00d609e864f02a609dc37a86570c7a00042be868106b600d434f854b075e0b0c172829b0182029426d815700da17bc0328715025619a415c88f11106246416f80630236462c38881631096097c0df87e110d21b645ec8746837f097c478888300c60b7c2be85ef06be13e41038e1482c715f42f782e50272070c5378a9f10d20d7c1588bfb037e3852032c0010afa17bc1728139075e0d6c09e8829104e20c441088150a562044032891905c2175c4058a6f153e079c406882b0f3a0ac4098805b02c6081470a406d82760fdc1ea81ba80cb2084418840b0386204417085d70d8a1e4436f915500ca1e7402d806c80cb07ac0328741105500d632b824f006906fe102915e833f21ac41a853703aa073443e87e1109900d60a98691027a193c13b86f50cae18f409d8681033e00d40958669037e140436682e3173e43bc5c281bb0ff61c541678139038614dc32688b7168e20fa29bc86f168e20d2280c8c71136202442582d505520b3c12f84f90fc20fdc23f44f991e204ac09d83d5121e25d48c5811f00c606ec44141bf806a054c32786f50d0206fc4638809059e04e40f081db08ff21a40e9c177110506fe32b863d057203040df87fb0c92189a01ac13d0c9e054c13b86f50cae18f400086811272209c41887e5102a0b5c29a82cf0d8a04e48778035101607840ed8825101900d60e186cd05ae00d45a3419f8cae02940a986910c7a0004340819f08fe140429a84f903a618f409d80c3116e)) (q (ReplayFast.packedGroup 6 0x195c04d842905710fbe2be869715e61a521b1c30d03710b7616e842908420ec401a823104ce1bd4543857b00020d8c1e583ef009213cc28087c70b620d7c20145018afa0c240f08697059a04e2201ce6b20b6100c82544f3860228821f7c565006a15fc2be8559024e059418082e90216140434f436385ba10a401a826707de0d8c00c43ef806a2a1c13382dd084210a42798199090e15941f78029098a15643df810c87df0d7c434885f10c6216c42a884d0a6a075c4c2805b07dd13ce0cc801906c60d7c6e785250a6d0b7601a823104ce1bd42b586810aa6195c33d859d0332170401584f305ba14960c58d9c85bb066401584f3081604641af84230ba2243c47e87b711a6238445582dd100a1b3429a8131096e296c29291928ba3170c47385d310e5164e2e188da89e7195c434885f10a219146f081190b2500ae279802b10ad171e09e8c7a8b8315f42ac810d0d5e0b0434b459d8aca00042b7c04d00960b2c2ac8197060a049a2a9c03505da154c2b28001024e1f2c2acc57d01aa034c34f45538afa00042a983ab086a013401a8267027606ec1af838920b63e6448f8ddc8aa700d404d89aa84cf04ec2be8266846300d409d857d0462099e2f485e705de108c21388dd036d098e476858f11d508c601a864f0aa6098c130856f0d0208c408c835e8463193c13182610ab215bc543813b0842108c0dd857b0b5a0d04130864f027608c47f48fc11f9a0d8446c88d30ba621c2118c57b0682098432782310b3a3dc47bf8361035221c2118c57b0b5a0984327813d203e06a4441887910fe21f443688710a6a0974118877104cd16762bd85ad0002057449a82790c5a07840268593001628222c9c86910c6174c426456f950e04ec827800b1fd9098e09d813d05da3c72130c26304c223fa2acc4270aaa0d7c006857d000210b421383ab086215ec1a085ad150e1564039854d0ad3416c81b904b1cd637741f2920a8ab315ec2d6864f1096211c42189350c7e41aa2aac13b05de49322a9c64f006a26c42a880a684c7098c4818641114d1546176897686c704ec17783628a9b1534484859111a915362c7859311a511fe3ef87d508fe1f1211ec001047914de4c2885487030e041a0407b8fd6213c03d87c4878b1d9c049862f078900ae279802b0fd5149e04d82b88a43062c6cc44f38a4200a427945218f3600b43fc4515831624a2280c08b222513ce01587ae878b0004279804f078900be1c78860805700ac01787a289f310a4216801889eb2c84249c56f092513ce000804b16410f160cc83c5033215bc2df8862839301bc0eb81c910f913163f58983141107a60f482d4897b210c419883f08fe20ea25cc433085e005a25ac279002d124e43185bf10cd12462be80010756124442a885b109a261402d8e5702d23932248c57b068215f400083ab1412118c2b4834911b5121e3da87a30f621eb423fc3491411118e0168782882f10cc217816100310dae09d857d084e07742f540f9890e149c07c436383b606e21a1c3431022016c3ce434380c601643d243298dea04ec194433b88661bd409d82d50dee0582194c5a702c10c1e0ae8e1485c304ec000857d102e20440a582e10862108c214879d10420eac4d442e1905615ec09d881d0b6216441568e2685ab10cc217801883bb07740db42b982762aca15bc57b0b6610bc19d42ad834e06b47f34153855a04ec09e81531c390ab609d813d034e06b47d74153835238e208cc13b03750196072829a806b019408c890305c6054c33480350afa1a044a480ab014a21e413780fd0d2e22ec14481770236217c38887e10f2623f42e986c683a7220c31f887e833f231c31f88c28233054c08c80650cd200d409d857d027a1a044a480ab014a09bc07e82530d2e0b441808305032e074c15382ad04ee067c44342ad854e04ac101819f10de214c0e282b1055a03d41ba879304be1c4441c89db001a1eaa156c86f0b9e24b42e988b718ee23020cfc6cd02560a2408d870f23161c4436f87930d8e0ab40cf884d0026003443887a5039e10740c7806e855b173c0bb85d70ba6216c63b8862854f11fc46341d3854e0ab431f81d3118d0ab6461817710fd0aa6154820904163af2154ca3d1d1909d644d863f112d054e01a80ab027604f40a980a504de094c180857d01fa081635b869682a700d408c8153040a0294055826f01fa04ec09e825306020c1413a857d0d3e12240cb82a7014a000409e818b031e3d746c88c75050a0c1c37c8073131d0a9e434863f10c909d62be8697091204ec09e84db1256111c0058fac84c718fc32188ae84c3245432288ac840b00d409d857d027a252405580a504de03f4129869f06020c140f18f59040a065c127c18b1099081609d813d1f52069c71941bf8176055a0b1c35909ae1c7a0a9c15312060194334868110f2058c171813b027a38740d48a5701e9058e032805d10f1054e01a8948825b09cc20d4119815600d408c857d014a09bc07e869f027a02940f190070276002c7d94119806a030c0a981bf027600d40b18fd9025a15f434f820509ba019433490930231058e01a812d0afa1a7c0df820509ba0194334868102c6046412741e386b2136438f4119888210fc003800b096a078c08c424f8d0200d4032857d02c61a5c350813b00023d4c77a80e30dba36cc07f91cb1d55) (q (ReplayFast.packedGroup 6 0x10b41d58b41027a049c35f809d06020c0c86e8ab5043a01f423f415f858a00d42a3807b025200ec01a85470002132426784cb06ae08c406a8093024215bc027831502be01f416281dd025204ec2be85e50bde1f841af84ba8adf08c401a84c90af6132c883812913a21702118c0350996133c266856b0252151c2bd857d0e8a049c2f78303060a167415c412980762bcc16280350a8e00042be842702ae15641188745024e08fc24b849906021a5c0858ad5080e04a40274231806a151c162842702ae00ec284856e807708c401a8547058a00ec213855902ae15f402181150adf12645bb4231806a151c162803b084e156403885c702ae133c18a84cd099215bc2bd800101d20b0c14b82730461171e2f2856e8ab3055c26785c6807715bc01d85e48a6f05cc886407b80e6055a01dc57d0ade0b1401a85470d3e00ec0ab8073058a0ba40ee843306be10c41ab857d0bde00d404e85590a8e04ec29b801d00ea0a5c18a815b04e6024423f807b1412002c8928f4e80770b142be869f05d2077401a809d0a8e15ac01d85c780ee079c18a41dd8276077201dc56f0ab200d42be869f05d2027426480930996151c2bd856b0aba126c26684b300020ebc06085d1027604f434085ef0b82013c01d83150fc2057c1af807d1d663b1c11a8ea68b8315ac1e7456f806a151c2be812705d21a7a29bc2cd0e0900ee3e7812f007512ee753800b1d750b1601a809d0589105e09d813d1ac6359411a8d70858b0b1400b43ef8af604f4049863304450f16212842b075502ce11a80b2858b00d41f785370afa066c2a384cb02ae10a4217819900560b142f5835f00390b1601a8547058a048404e813b036e076c18a42c5858a00d404e857d078a171c34f43c58a8e04ec186830b07890fbe16285370afa156408690d70e690b1629b84bb058a00d404e85470996055c2e8857b0ca20fbc20b830d0d6e2a3c31c8091088629141b689868a6f000401a85470996055c214856e8977000401a85470996055c214856f058a00d404e857d0336151c2658157085210bc09d819909760c342f383ef0d6e1704311802b012214dc0dd835e8a6f066429b44bb8dea00d404e854702760f1220bc199006a151c2658157085210bc0cd857d0bce17fc1f7835f003a00ac2ac82cf021900760cc813b1ada149400e8dae878b132c0ab8315071205d2162c001006a151c265815708520b1437a8417009a0f1409e82770bc9105e09e84f303322a0420b8126858b0b1401a85470996055c214800109760134279812689770b141e2c035013a151c09e812706020c0c1f7821f021a08743178092858b00d404e857d0002066c2a384cb02ae10a4217813b027a04841628079062a0e243bd827302be05d40268ae503b6183c55b85eb130e0f1431e80d30c06180425d87c50fae00b43cb46018afa17ac300887e8c070bdc30184bb0a4a2192301c2f7047a12ec2f98908858b048401a857d0002066c2a384cb02ae10a41d5842f0ba204ec3b381b7058a01345b5802b0afa17ac328835f1bc205a46eb4601833223b4432890911c61ee401685d50a49105e07f877480fb105c03e87ee8bff04ec17781b88ba3028401a45a79636055a2abc2a9200a155c7ac459d8c1216b22bfc84f02ee221a2aac67305711246451886d0bae22ba1bdc37b02ad09ee2bd813d044608743578632846318e435b40bd8d5e09ea01ac2310922055c05e80350c9e136c33984d7057101f620b807d0f9900d601a82310922055c05e8b1b0a4f04ec09e8b16892300d42be813d0a86124434a82e90586048c14d447f827615f42f381bb06be295475342b782763fb44b6905c817b11fc15b8231006a02f4262c12302ad11fe15b830b046200d42e38491017a055a201c13b169622e442e817710ed00ee45688a911421b4401d88a2856f029c13582b706161bd411880350af6100c2e3847f0c72124425ec2ed02ad12462be85430d3d11fe01a830b0d6e11fa20bc7bd13021f72201c231006a1bd4053812302ae09ac15b830b0af611fc35b863905db134400d42b784da029a118c231086610bc00b823103d210ac2bd842f068210cc2128a870ad6159401a813b00020adc17684030fc21adc0268301059e121c01584170bfa06e404d81270cae31d433d84790922098446788df11e60cac6e344178276105a176c03507de0adc11881e9086610ac01a80010fc21abc176804d0b810bb621584330fa600ac000804d0afa109409d813905da0bbc32b85ef0c0e0b542d382611b66001c6b842b7846210bc219842b084a2a1c01a813b00020c4c18586f504de09e40cb864f04c20adc02684bd08fe1adc2e0802b1b4236cc0ae8dde88ff0c2c181857d027a1a5c34a80e105350b7609e8ae284632a1c2b58565006a15ec09e823104ce0b74218842d084e15541a0835f080609dc29385b1001a01cc0b28c750ab20244312857d00020eac57084c50aa611fc03e8ec3123e35fa23fc47f0fb5154e09d8cb11e9d149e01a823105ba10c437a856b0cfa149c32b440387de00d216ec03507de100c01a856b04621bd416e858b0cfe19f432b82ed0136099c543813b027a09dc53586af027215fc4ab81bb0382154a2bfc565024e00d22a9c0970aca00041af8127136215640f08049005614de6bf85251235100e01a856b04621bd416e858b0cfa) (ReplayFast.packedGroup 6 0x1ec4e8803b006a0774094834306ae11fc0a5c2c52062105a094c03b060e01ec000813d025209fc0f780e3059a088c57282c705ba087c07f827313c504a6094817e827f011c42681c3039a074414b883510fa05cc5a4412980760c1c03d89d1008e04ec34081ad05b204a409f8821101a07140c1880b029609646608fd51e9e0fa40c383751061060e023803b101a077434081e7052e095437a827904e620b43e082cd0da204bc158915f21de154c418413f835a00ec18381dd00f6011c031885b030604fc14b86f50a9a15ec09d883f0b5e052c1318fe6827f06b40ee813b027a079c572883f059a052c09f8f4e830700ec2bd843303d6182c14b86f502e6107c2d941298306206203dc03b025201ec33081dc8307018c45b407b808e04f40e3807b0076011c11881c909222134408887510da14ec0c1422b858e2d0a0c1c2db02560aac09d82891be637c45e8811d0456060c912449182760a240d48df285e3052c0a241c990de06a409d89ac838f38240a9824e8253071c09e835f0251071e03d8417007600d42bd81dd08fe12440e386f5099a19fc17885b103ce04e20e3c491006a01ec20b803b03ba11fc023854d0af616b418381c9038e0b342b7c2dd0145124603d857d092215a6164869689230c2c01a807b082e00ec0ee847f060e011c2bd82cd0922133433f85b10a9b0034051449186160c342bd85ad0c5a07240e3447f899610c40ab4417806a15f429f869e838f04ec156813d10de262c0f78f5e80f700ec023803500f6071c20b835f000204f423f804f168207740158d651ade35843a98d5e88ff000409e82c10eee0a6c0868303009a106c219815709921a7220bc1c700f600ec0238035027a158c16282c305360c0c20b84ad0cf5105e1af84910ca2105c3bb80b712fd105e000804f168207740158416838f071c81882c4838f01ec01d80350a0210ac1af407b800200ec01a857d027a01ec0e383af09e62c7c21681dd025338040948e38838f01ec0e38357007600d41a1823103ba10b423f8523858a14060ab84f3899e028a23fc357068608c4279813d05860a6c181841b08fe0b32279c0091ef511fe105800920990b36435888d00c62052118c1291c0101ee0e38357000215f41d5834304621adc09e80010076071c2be83ab06ae0d0c118829b0606106c0238035058a1a5428686bf059a1ddc0868097009a133c03d42cd8af60d04000804f003a028c253802b001a477c5a085b1039215a2118c047007615ec000830d06160b0c160804f003a00ac03b8b410ad6028c00685b1109219fc2a690691e621d4c7cc41c7808e00ec166830d05860b0411881c6859b00d401d8047027a0a6c181830508360b34279847f0076011c0e3808b014513ce00080470132025c086847f001e013223fc6b704610b362658001090215f408581c708520c3c3be81570752251c166841f03b90b367008e5d188a398a0e3c001009e1c4c0ee802b1ad9011e01d8035000215f409e8199008e01040e384cb0862055c29f82c50d3e039416690db083f003c0514307902e228c031886c838f00ec0e3801b060e076415c4343827a0d0a0e3c199008e01040228073060e107c01d8035027600042be813d099e203c0ab85450a7e0b140e3869f01ca1f8416685eb21b60d7c0e486511fce407479890b520d5107e01a86f5099a2e5c2ba43078332011c039857b007600d42be83070b6216b40068173099a055c29f869f14de028a1a1c91902a621d2183c199008e15ec01a80730fc20b140ab84cd0b6605cc2798500838f04ec0e381ba85c304ec0d48e2084cb234c2ea88cc808f00d402384cf0996005a0ecc26d014507262a68934838f04ec2be826517621f842f34047838e1f8416681d9008d065e0d48e06816b06a47154047806a071c3f0857b008e02d40cd82cd0b6207840cb40b5808e162c0e382cd0fc200ec09d813d037607741af8e291c7213cc0cb91cd0626078405a82531cde08d43d486651155011e01d813b008e07840ba826d0dad011e27981c7059a066401d8035000215f409e80190392011c18780e518e107262b787c7038e1f84291847f033200ec00a835f0002009c01a857d027a0eac17081570a5214fc34f8add0182027c255841f03921b9c8c5830710ea208402b8b68860f04ec1a1822d060e39aa20fc13b0f4a171c3d841c98392104c20f88ea85c315f400083ab03321f1c0e387e1003200541af835d0076009c01a813b0d02102c1bb809f05c2170437381c90f4a268c2e3c7a902960d0c11645c1a1de462c07a88af11e20d0c54a447f88fe00d22b7c1c70fc200d42be847f0bcd154e07a86c3105a190440b4523838e0b343f08199004e1e845b98845083e075c01d880b0d0220d402b806b0dce43bc90180f5109512ee09d8e27035239aa23fc19b0031071e162815709e611fc11881c70dea140400c41c7827624ec00c81e1038d11fe0cc84f30002012c1eac57d0d2a148c34b41d9832e07642be85e8858b00d42be853f0d2908c601a857d061e1a520eec34310421ec402b887482bf20643d5805710dd04a673687531c2900ee1628035007604a40af82310a8e15642b5843106ae141c09081dd168212c41ea809d01aa15f4000842d075615ec1a085d1027a17941af8651003a09dc312809100fa154c48f8ec2846315f400085470ab2)))) (q (q (ReplayFast.packedGroup 6 0x109c1a0804d08c61eda0d2c8eb00c6052a0b9c1a1190210ac216886303ba052e0c5819680af011c0ab806f025e00ec01a80010afa0c741d4805708562db4214882b11d60d5c258863d0c9a243a02bc57b000215f41d5819b084e10941a0804d1056218c3db88e100ae00b409483a280df011c01d8035000215f40a5806f075213f40ab8173078a21f20b9c0010afa0ea4426817310ea2db40dc417382ae2044000857d07b20eac214842d0f4a077400b8755013e1b9c436918b152901be01d814b1022011c426812f006a1a040b985650a52151443a888305c62afc43e835f03a2104436387910dbe45542fd858b037204ec131856507a6009c03787a503ce010c0ba830300c905ce023814b109a04bc01d815702e610b421981cc82e721340b98c81085221d40ee8357031638540d28e0e82e71e94426857b00020134439838108c5052e08c812f806a04ec2be812f0a8a0b740ab8697084e109421085e903b641cc0ba819b008e000402680290d5e00d42bd813d12a2005c2d680f1125609dc25880b7201a043c015814b0012282448d8d78829704ec09e8d711aca358c85a8d5e825f15f42f781db025e055c20b826305ce04e40b98788825f15f42f385ef027625f48398160825b213c3e2807f10b902fe095812f0f8100a60ec8259017e00a4096814b05ba1adc162425986020962096c6b7006a133c26481d9017e15f434a86970f0e04b404b425784ae244c308889683b300ec05f836303b200a401a803b017e0ac41b1829705ba133405189b901f90b762be815705ba04ec1834363856202fc0148035027615f414b897b0bd20c1e1738964852f00d42be854504c60a5c03242f189922ab2158c0350296133c2be8697007602fc15880a312ee0c0435b42b1806a13344dc42058ab2005a0a5c417017e00a409d8157040a0c04186830b073605d205fc14b006a02fc265819b0052011c09d857d02ae10a421785eb16621adc249885715fe238212bc617122502fe01d803504ae02fc18682b10d6e148a16cc5450bcd0ac605f830505b200a205fc029006a02fc26782b10602098c0ab82d980320b541b542b1806a02fc26780290afa0b6409c82f102ae151415842f1805215f410282e705bb17a416dc4250bdd0b6605c80be80cb00ec01a8001027a14fc03242b1882e0a5e17385ee817f095c05f4263858a0b0c20b4259859e0f5212bc36900690956754807b80163af2014c035005201ec136826f04aa0b1418a425580f60c2c35b40b5911a175c435406580ca105a03dc035005201ec240813b0afa04f405a8305061a094c04f849b094e12bc12a829b0d6e0f5434a809109ba142423e807d08821b2a12ac0b5061a08162be8204816b00a42be80b502720b94102411f8a7a047a05ac029006a00ec09d80010afa04f41808253095a027c24d84a702ae095416182cf0d3e038c28682570169095609d8029027a0c041298035095a126c0ab84a7013e15f434a8697052a143412a8257885a10a400b4255827600a409e8253006a12b424d8157013e00042be80b58756066c592407b8afa04f4572826b069a15a410f402980f600d40148545008e000405a804d084e055c26780bf8076028a03dc13d04aa02fc572807a817f00d40238029016a02fc12a8257033615ec1a0803b000215f40488099099e11e422187010d3e04ec09e82e706c60a6a12bc9ff0056066c2bd83410a8a04f41118257128a01f4267815704b201b444587831235096609e89e713ba08446c84257827a088c0158d771aea279c4924255817e00d401480b50a8a011c01d8501084e10940158231803a04a40f7c84d039b21f40dcc5c310e504a609d81ad0352358a05fc035025200a40cd857b016a02fc2138017084a06e42b584e5006a12bc05b81c112ae04220e4c1a71e9d071e40680570f4506e609480350052066c2bd80bf084e005c13c813b02ea0c3409fc0b7021d02fe2a2819b02ae132426684cf002e079c4ff859d0c5a0c2c13980bf021d04a601a80290a8a066c00c8315084e281a03dc13b0afa01ec0dc40b5807600d4014854508421402044c00b080500a608c802880f70c0435b8bb08053011c01d813d00f603040948089016a2134408887510da1e9409582db0a76104c0e7811d0e1e462c36f806b00521fb4051813f10d60ac412b915f17fe2f941058bd8816b04a403d803b008e071c13f80b5032d071e0008197038e038c2bf813f0145060e0bb884e827f0b1c16e4089825201ec4e880010076011c01a813f01d6038c20b84dd08fe0d5c1a180890306065a044c13d10da21bc0f7886b04460b1c10f827301120c520c1c47f06ae04ec0e3818305e208b41cb8e22830f06a4723418390a205dc44e413f807601ec09480c1052a060c12a86f5027e15bc0c340b5816a42840a9413f84fe04a409f819702fd04fe0c186f5025201ec01d8047038e2134408887510da04fc43f898b056214ec368827909c61f220e3c153041602d20c3c03b008e21ac4468815110a213c44b819702560b6c29d81c50da22da48c5818722bd060e094807b018200ec023813b08360a5c0f381eb0306071c05a8197041622544468885175e20da0cbc13b032e385205ac13b016a39b20e3c84d102221d4436886b106a21f409582db0a76095c1588975231604720c1c13d1c12054c4c5886a8253) (ReplayFast.packedGroup 6 0xf4e22b89ec878b113422943a9877647c21d1c4cf163d068e17389e8808b01140d1439b8a76046a1bac533069212dc247436f8c62055210cc5870b0a15ec3b2856b03dd071e0e3821886d7002c76a4369851e2dea1b1c1691dad0d0e894861f0b8a1c6a183ce65000e3f8217fc0071f590bbe177901b09e2402a177c4ed09de404a16ec37323a50b6690491c8858b15dc393843e856f01ac00c42b58932055a158c4cf0d250abe2a28b3d08090aae25792048537062c1b34297831e278213dc5830b6909a62d98ac10b59061e13481871c3d09a60d381ad1f7909361dc9177065e11341ae824c830b196c0c28b3e84c712bc8da8649016e096e2a48164835f06bc2ee425984a202aa12bc46d198908669028373167a29f2058c4c1016107be1908b3a829b0abc0a641d983820d0a0e8c02115f5073e29a87d8839b0dbc59741c9889a095a07cc2bb01f1071e1b98a7a81af11dc06b41c5804e247a08fc2e3023d070e33c8b6c83731614589414b89a624aa097c4d314d5045e2a08b5281eb160c52940f185862e8205fc4d1054901ae0cc81e107b9010e1a08b9901e219bc2b28abf06a900ee2668156806b082470a402f885a441c1e7402985de0bac05140118af600d401480110ac6132426684cf0c72010c01d802f005200d400884cd0af6132c2678219008f15ec15c803f8232178c2d6403b805e00a401a8011099a15ec26486330d5e18e40238563099615ac2ae84cf096600042be813d0076213443f87c910e209a401f8873079e0f5c1cc8027160a087403c85990f4a10740e78720807f00d400884cf099213342bd80290c72158c01f8043960a09ea01fc0350022132401d88770a3a132c438832b099e1f24266887f04d200a43078079022d00ee0178029006a0044266857b099218cc357803b099e02fc31c80470ac6132c2b5855d0966183c09e8681007e09cc10e807905e2005c15c81e70b1616b463b81390b9e0b44021806f00d60b940978857103e238c47388b5038a03d436881b8825f04bc46c8915029623ea097c6cd025e207442a88d5116603d40e281b984d20aac878412f825e20b4411814b84d22e92097c6cd0a7a03d4536878f11ee43ec134866c80df02fc3e087d50fba26543f18b2b0fad010e02183d680d7019489e86f320ee43bc3bc85530cda2452032c25b04d222b201fc0110ac600d42678314805f00d401d80110052158c266857b099218e431986af099615ac267857d005e16b42d98b09157e17bc1fb84f2805f0c5413982b88023011c01d8001007e04bc017801100d610cc217804d06ae0194406885b00b21e8a035c02f025e00fc01d80350afa055c20b806b00de19540ee406b8276052a008c02f025e004401480350af600042be842b163e055c1d482c5079e2e9c39183870c4616ca017c12f007e00bc0088047007600d409d857d0d0201ac0ab82d9037620d4408887510fa07741af88831386104407a879122aa1d042fd88710b16163c43f800f05fd01ae097857d0aca179c03540658012282201fc011006a00fc0cd854508be055a01fc02f008e019401f813b037621341af818b1c2901ae0178011008e055c27c813b037607ba01fc011007e01940178047007604f42b28529082e098c8678609109a204443a8883060a070c0f582e305361e940608413023a1c3c36f806b004e015a0d2c57d0bcd01960088035027615f40328157082e0b64037814b85ce146a032c57d05aa179a02bc18b056900be00880350afa0684097802f00de17ac01fc2d502ad00be00081a1025e015c02380350afa065c0a581570a7e0b141d481a5007e0d7c72e818b10b600bc42b403f8052098c023857b00021824182895500ca04a401f810e834b1a841d8829f032d052e09780570022011c27c80010afa0eac401857b070204a2097c011006a15140ab814b0069015e0d08011007600d42be805700de055c097814b8336117a097c57d0bd610cc0ee406f8a8a17ba02bc1ad008e00d409d80010afa069c02b85450a7e0ea47ea81a5095205a415b40578296011c01d8157031620340e38063084e216a008c047007600d4000857d025e01bc0d080570aca151429f8417075209fc55f835f02e607740088357034b052c09d81a71faa3f240c583e510b505ce616819680af01bc0978035090204ec000857d00ae0c741d484dd02e606940d484411c4906962208e6282e7000418e8035090204ec2208af6829706b409d81c880af00ec0378157008e04bc01a857b0002015c0cd8427084201341a08129038e06b40c78524825306840cb81730252064c42b83bf078e390202bc057007601bc0d08157008e04bc01a800102960d7423f842903ba01340cb81730252175442d89a3005a236a0b9ce5d123e00720a5c057007601bc0ab8029008e04bc01a848102e606942e1814b03420774031842d103d069601a84810076011c014812f00de055c02b8173034206940ee842d0b250696097803b00de055c0cb80350052011c02b8481031605ce1ab857b101a215442d80630baa39747298173085a1e8c0d28e47220e2664226843d1cc506961b0866482e715ec1a0872d10ad015e01d806f0342055c023812f006a15ec09d800100ae05cc0d285a9084a10cc1a0835703ba01340cb818b10ae216c1d181a9045906962bd80011056218c47081a50336)) (q (ReplayFast.packedGroup 6 0x4079857d075602fc2b28523002204ec09e86f50232077c208834900ce1ac435a87390cde0c04129827686930d6c008813d044a0d241d944118b4a18321a4c13d002203ec1a486850b2624021a4c9030692236208cc57d0bce046213bc6f506f6148c09e82770296026455d807d05450e4609e8011049e04bc1ad80fb10ea0d3c43c412f849e0dec29180110a82143c223812f11061a1444083910c461ac21c8c24f10f2148c09e864f03a60a3c782412f8a4604f4008837b022e15ec07985410a1e111c1c8834108f22dbc07d806d02ae11a42698467007e088c2a9812f06c22222127c37b01e6148c008857b027a14fc2878443000611e4127811703360e64036848c807f15ec01f424f8a4600442a6841111061a1444084e7049d130e2bd8268882300441bd80f30a7e143c208848d892e055a208c0010afa0eac09d842b0bce06ea1ccc87310ee0cac43843918846104205fc13d00220dec287844716de03ec2a680f3073202fc246831907221e640cc81931309123609e801106f6111c5b780fb08d2119c1118553160d0e46008813d06321e640cc8b00871f21d443c834910e10dee008813d044a0dec45e854d0a46062c43084e7120a1a14483437b802204f4112852306f60e3c0d088c70d062314273885315be062c768438f86f603cc1388523002204f4112813b10de0e3c2778fad034e38da1c7c37b002204f4112886f02763b940d38df486f7148c2a686890d0e062c008891709ce21a2138c0010afa2a82079c523002204f411280f3071e09c41ed837b0bb20e444658efa87231124264813b1296054c0dd888310f61a24437437b81e60f6c138838f0a46004409e8225027614cc45e80fb06f60fd4246437b827a148c138853301e60f6c1bd819b11a2004411288bd09860f642bd855d02ae11e426488f506560e421bdc38f027a004411280f307b622f407d84c3150e0dea261c0f307b609c41c78523002204f4112813b0a8a112c29988bd01f60ff4246c153037621ea1edc011131109c61c78011027a3ffc13889430a22130a1c7c13b027a1234079801107b617642a28511071d0f6e008851304e20e3e005857481e70044079851304e215d4005838e84e30044289813d044a3bf413882ef11790e3e2918011027a089429988bd01f60d5c1ad84cb06ee266a079c56f0a46004409e822501e611241ed84c30a5222dc45e84f1071e3bec45a8943017e0d5a2bac523002204f4112813b11963b92294c449089a004409e898d01f5130e09e8ac51ffd0f6e0798523002204f4112813b07b6232c246c00b1f550f6e09d813d00163b92138c523027a0a3c77e40f3886e15bc2918011027a089426e85110a8614fc4a18947089a03cc77e8fff051e22dc2bf88ba81e71134294856f0a46004409e822501e6240c45d88e9104e1b3416b80fb0d0a04ac1f283db12020dd431188ff06660cc41db84c30dd904be291813d051e3c02079c523089a14a42b2856f01e6004409e8225000209c431e864f0dea15d40978b190766164c367858f127222cc0958349096e12343a489bf0729164e008813d044a231446b834901f515d6291856f002204f41128a4b06ea0ecc2c985751189164e008813d044a148c1d9856f0afe1a8c802458f802204f42bac57f01f50ece45b88f10d0a23ba1bac0110d6109c62268523002204f4112857506ea22dc47886850c8a18fc47788a311da09c40a543758ade04f42bf8cd919ba0e5419883b3076e0dd22bfc349066115d609d813d12de3eca2b7c0f30a46004409e8225027615f423c8ef91fee3e9c45b88cb0a26144429f85650ac6250c45d8ff507c60d247fd88b30bce0e2c2d2819f0c9e25ba2acc57b220e0d1426582a48aa71534291813d051e154c151454d8022249a299c4eb09e23bfa079c53301e615342918011027a089446585588ad3002c07d4559827604f4772800b23da3bea2a9c2111e0515362918011027a08942bd8efd051e22f4177873b173a3ac4111854d202103ce29980110af6144c288853f0e76000c4a18213089a03cc29a454d8422221a29ac13d0446004411280fb0aae221a079c523027a088c008822516660a3c1518f03042203cc44d4533802204f411289270a6622dc28985110a7e250c45d834f1eb114ce2918011027a089476888cb1eb514962be85ef03b10596142849702ca0292291c13d002204ec7da80071c7914863278a170cad146e25284448a33173c0d48a028a03158c23e44f98b720eac1d683f308fd138e0088b78888b11b422342bb88ca11fa07dc0fb05120a3c80440fb9df60a2c79140f788da1112034c2bb0a32031c07b806901f50db60c78520867b0db4271833c89cb0db419f84e3884248fa0e8c58703a11306275843f089a0d141d88094896302dc5084491894e17c2230c37308c10fe62dc83f906ae124421792290f1112a673480071fc9124e0038f4a89230fe42dc85e6891f06dc2f7447f89ee055a23cc28f05163be2139c2731b1d118e1ab835b09560a9222fcfbb000e390a20fd0df01e9107610b81fe88371aa4327441788fa441a209cfc309d63eea208c4d102ad08ee11d865087d3432c1ab89eb0eb509ce0038d6081a302dc3ad801b03ce05d4181827301a202421eec21708a50f5e525872885271adc164829281af085c06b431d80460c721eac01121b1) (q (ReplayFast.packedGroup 6 0x22c08f81c1084a17a2045c0c500b2152484d808b020e06fc09d83f3000e3bc40848666818b03240628059027606ec03683fb02ae133c26d8118819303140458059020e032400381088193004409e8225027621bc0af81a7035a109c778811107f609c445e81571dda133c26a80c8820f022c02c8003002204f4112813b1c0a37cc145886f035238041fd83f30222055c13888bd099e13546fe80c9917610e445c40c581160164008813d044a04ec00083db0192031449c88bd10de04ac29882df022e37ec702811d1be62f4427584e1231606a45af8e010daa1764083811f033637e42058427084a22cc39787ab11820d9433241178192004409e8225018a21bc02c815f034e109c09786d5023d0316008808b018903260458059002204ec09e81bb0192041c07d800b0213000c008813b1485041e1fe83f5023d032609d81bb00b2178c0088b31027a089446080c9002204f4112805901160f6445a8421023e1b5409783931499032600885bf0d6a2312045c0590006004409e82250af604ec144810901920f6c08f88bd084e108c21088b3068222d408386210fe6045c0af8b310216022c2248b751171045e008813d044a000c14480c900b20f6c45e8109023e109c21288c1084615ec2108341116a041c00089390a6218843f985170f56075c36981310816170c42982cb021604340458027089222e48c88b5b089e2d7a083c0590212032408f84250afa426c04d85e9013a2e2c0e040c98212000c1448059002204f4112857b0276032421b828504e2055c08b8425084601b41f98341116a2304459886f030e0cac45c8443117612dc083812d0ba6231a083c0030512004409e822500b20424064828502ae0fcc036886f084e057c0b940c98212000c1448059002204f4112857b0276143c08388bd02ae12cc26784d509b2136c45d88b906b2230c21c84070b9e04b431087f30456032431c8615060d04b60018289002204f4112809b02ee231a084c00305120164008813d044a04ec000857d0ac615142a085490daa22ec45e86210fe604b41fd83ad037621bc0a584391172022c23d83cd0211052e09d8519041d04b6008813d044a000c14480590a8222f436a812f025a232c2778a46825b016436a812f002204f411280030512150445e80071cbe13b45af411f82ae100426784d906b104462a0812c820f0044000857d0aca143c53f40c9910e2054064889280b3000c02c828900b20044062c00302760a2c70280071ded02fe19486f70716006202cc111002204f411280010afa22dc02c83ab075e0314437811f029604b41e58107017d052e008813d044a044445b8059000215f41d583af018a21bc08f88bb06b613dc2a188c70bde24b449c80631ca6398c244864c825b0044287828502ad041e0c0835b000215f41d583cb085a10a40838486823f0e8c1e5842d03321eac429810780b6015a062c57d000201641d783ab022204ec0dd85e7018a10ac1d140c5800215f402c83af0946047a02cc10700b2058c062811f849e02aa062c059002204440b181e3000204f41128107127222dc09d857d10de17bc496806306f101660888011027a089445e88b70002041c49c853b0276231c0ef82e3037641cc12785cf113a03143c9871100b10316008813d044a22f4001813b0d8e1b24341863d046a19044628aa51186052c224405982762cc41718011027a089408f839b00b203143d587f3001e0034865810a820f004409e8225057622f4088812d118e22dc04e809b06b622ec32b889d020e191413b81cf15b2419a13bce0307ca3c920e7c8cb09de4162096c09d08950446008813d044a04ec000857d025a044415285ef04ee22dc49c886f125a0aec45e8b57002204f411281a7039d0aee00885430a210a9609d857d037600a44b44277825a15f415285ef04ed0446096857d022202940518163049e17bc0ef8277054b000c008813b05120a2c7938ef71c0a06a41f5887484ef000c008828905163cea127c13b0afa06ec598907307ee179a0efc011027a089445b857d10de17bc4968063039f380472e88cb1ce105de0e7889c82c700445c1412f8022144c001813d044a04ec55288bd0512290a096c011000215f41d7812d0a1e254c585412d8afa00041d783ab09ee04b40ab82a5165104b62be8001075e13dc0b240f392ce228a001c57d000606840a985ef0006054c1bd80f3002200042a081170a1e059427c4067825a06840bb82f7007f22e403f888680070dec0798011027a0894000857d00ce00fc29f8003075604bc266831902c504be0338011027a08941bd803f000203cc2be800307560c3c459853f118604bc58f8319085624ec0cc88c110a616340c58f5e825f0dec01f80110a7e125c2874003802204f4112806706f600fc29f850f088622e42bd800310de03cc09d8117033601b445a88b302ae0cac24a8c731f4d00fe008813d044a019c437837b01e600fc097854100da143c17e8156825f004409e822500ce22ec45b834f025d058e0cc885303162162097c37b007e058c291813d15be3bea05fc19910a500fe008813d044a019c45d886f06f603cc327819f017e1504036850f02ae111c15d895913263ff4459803f159e401a05fc13d11760d6c45b834f200d019e1bd80f3000215f4127812f075602fc2a1839100ce0466327894880cf) (ReplayFast.packedGroup 6 0xc032800101d6030c02380ff0246024c084806f0626278a049c1570006011c07f80a708760812032c003008e0404008813d01a6012e14e82e50145011e00180110122011c0ab806502161e7c092804a80cb000c0008afc808f024c048813b027a0bc423a864f165a2c6a014c0af0222011c00c80290192194408d811d0a8e15640ab84cb099e0d5c152806501623924004902a8163011c0648651003215f408e80290a8e055c26780af0236132c15285ef06ae044403280b1022e047e0038e6e822f011c0648651023a00a42a3811b0032055c2658357015e133c152811100ca02c41af811703520e6208bc0190afa0474014854702ae133c02384cb054a17bc2618ba6816304ec7e680091c59019600c857d0bde004409d80e902a6019408b823505163fbc0d68e2e80cb006400888a30f9e22b445788a5113e103c03286d10a7202c439c87f0823b032401480030246169a08dc0c90052000c08d8123171e029a064c029015e011c001810904da09bc06481230979046e2a38470821304ec09e82530142193a064c0110af60c2c13586390d6500a60578111008e000c008857b0276000409e80e3059e1acc0848157005211c431c811b04d6032208dc4f30051045e4618641118d04260578109008e14fc014c64f005202aa088c011027a24c2084c0030022000409e80e501d60b3c14e40f185ca25fa074c88310fe190443640c38242000a057c01106021ad2044c35f06f1011e00880470d6901b600c813b059a01b4104898b034e3a9a036c0111f0e3dec7d08b891f2100d601a8dec80b3006400180010afa13fa025c53f0149011e1ba813d000604ec00082cf0586038c07485431639006600c808900da016402580470dea055c26680a5011f029c2aa85268033016400c408980b2012c02380890a8a133459281568113016402580470dea000c000857d014a029c09180d50a4e022453f855502ad022602c804b00060294091835908020704212826680b3011c0cd80591389012e0008089013a000c04780e501c6011c26d80f1000215140ab8421084e012c212808a811f011c26d80890a8a055c21084250006023c08182cb059e13d2047c04709b602242a28157084e1084000813f056e0132044c04709b600640ab805981120164160806c8033000c0088001084a10842138019011e1ce4035911d09e900b63d3884f005a222a047c0010842109c0258425002204ec2be81990056022c35a8b310bd208c2045c19909e901b600180010246150407240598006004409e8123162a0222023c1110186045c0f5808b0ad6023c00d85370116023c00d80c3022e07ac00180110af604ec0ba80470b1601b4090813913d6040c03780a709920bc402c807d0c721ac405780fd8392042444740af8276166c6f781a71d5101be050864f0aa101b609d80c3022e07ac047801b02ea162c023808b156212cc00180110af6000409e80a501461784264849b092e25dc07e82d10602038c07581c300de18e404b810f0082100c036811880df000c060813b027a2cb410e860f00f201bc05787610de62454416918b0a7a046a08cc887030621aa08bc08f002e044605d808a818715ec04785ad0116158c2b5857d01762ac415c90730bd2101a045c08f0006022c0918157084e005c00c82790af6023c001808b0246055c21285ad084e005c210809d0136194c1308019128204ec08881750afa07840ed802b0bd237846b8829b1b41022e04780c300d202240ab842701160062061c08f000615ec00080c30112038c0ab8425084e16b400c8111811e04ec0ba82b9061a250409f40c3811e00442bd813b027a030c2a28157084a109c2d6801902ea041e182830d0539030e08880aa811f000c0cd8423011e055c327812301860222047c00303361364052812108761344008857b027604f4083826b04a6016410e821f01261ce4047410b802204f415e829c820f066c21d800309b20294090810b020e01a4088c64f01f9042e09d813d20e6193c12941078af6134431c819b09b2029421d82290022193c293830b0d6602d605a810702130724489861311ed041e327857b0c72025c08480c5020e074c43c41098c9e15ec31c80971176067c3e8803f1d95041e09d813d020e3ec40d38e3a820f00441458fa523963b32062c011027a4084145906e816b2244443888f10d609d444d889903920b4c28f814c8117109c25a4089800600042a0854901d5019e03382f710ee01fc435406d8016155a034c011027a0c0c185829c80b30b2416383ee808b02d444d4029827604f434d400381160164083808b00b2151418a80590a8a022c02280a3024e0c141818301033600a4062838d0006004409e82250af604ec0ba80170b16109c11f82f902ae0874085802702ca1324266863900fa143c2d686b3133a1f4c153823d0a5e244c0e4878100d21ff2022c0590336022c59280590a8a066c014808b02ae059424c849b008a09b400d4045818a15f400080590a8a004428783ad02ae1334264857b03362d9409e82250276094c180806d008a2dfc178821d0c72022429a406d8116005a014c0c50116016409d813d037641cc036802907f6049c0ab80a50146032624d8252818b022c02c80c50192041e12d80a48193151415a8400818b022c5938058811701642be80c50a92426c04d809d1716))))) (q (q (q (ReplayFast.packedGroup 6 0xa405c80350032006c09d800d001e0ddc01681bb03ba0222016c0190349003600080190afa0eac00d8435001a179c2bd85b1003204ec01f8187005a23ac466883f0b220ab425d402d807e15ec2d8801906ae00ec020883b10160d84031802c808304ec0dd801906ae010440e826500c638a40ae806480830d842c8802d00c620aa01fc13b037615ec2d8801906ae21d443e8871106a164401dc2210076416c1f2904a80770fb41f5903e806b000400c857d0756006c001857b027610bc16a8433068205842fe81bb00d6077488e804e805b0b847294029803202741ad80030242026c00d813b027a02e432b8029036e00ec09c802d04c209f419d838906be00bc0038e531c7208d4079402f827638a40048fc8805b00641ad801b02760004016835f085e0b54219842b02c21bfc381802f035a001c1c78fcc805f066400080190afa0eac1ad8e5702520e3a016c13b005900a632b801b003204ec2be81e90bce06ec1af802904fa0984016c11f1fd900a600d807502e21e2a00dc003003600bc01480ab01761312014c0190afa093c2f78029060a00b4304835e805b000400d809b000600a417280e304de02dc09e8301043a0064127802f06b602ec0ab80590a4a152c27d857d0bde00fc0ee8041001a01b2014c019049e00bc1ad801b0176055c02c85250006026c2a584fb016e15f42f7826f005215ec09d8001027a094c327804901c600b401a80470c7614840338119008a0aa40ee838f001a06b40364047827a2dc201fc019005e0d6c2be824f0bde04ec1bc4035805a000400d809b00060124071802f027a04ec13782530c9e0064127835b0176055c02c8525016e15f42f780110af60e843b4834503ba02fc01a402d8002006c04d80030092038c017813d027609bc129864f0032093c1ad80bb02ae0164292854b09f602dc2be85ef00221404337802d0ed207940ee803586be00fc032402d803602dc00180bb02ae0064017809b0a9613ec23d80010092038c127835b00b214942be85ef002200b4186810f00e201340ee833500ca2864023402d805e04f409d801b04de094c32780030176055c00c809b0a9613ec05b85010c5219bc000804901c6093c1ad80590a4a15f42f7813902ea2644081835f00ee007437d806d006a00b2024c02f027a04ec00d826f04a6193c00c824f06b602ec0ab80590a4a000c04d854b09f602dc2be85ef002209fc0258311069a0a7415f80490a0219bc0ba899106be01b401a81f4809300bc3278019049e0d6c00d80bb02ae016429280030136152c27d80b70afa17bc014857b0c76148439180670092003402282cd00da0aa40d6838e808b006c05d815700b202dc00c857d049e17bc017835b027a01943758b07008a394a024c01b0176055c02c802900021bdc02483d10115019e00c824f005e0d6c00d80bb02ae0164292809b0afa17bc00885a5001e0d7c0ee8e151ce20ffc736404f80ae04a4426403b8032000c09d857d0242123a017c019005e0d5c2be801b099e055c29f85470022000c00080eb0de217bc02c803b03ba01940ec804b0c12011e1af803f8ac239c201dc01b099e055c02c853f0a8e0044001800101d61bc400c857d0bde00bc1ab81d900d203941608971009615ec03b8041001a299458884ad094218244cf835f00da00ec70a402f8036133c0ab853f0a8e0044001800101d61bc400c802f001e0772017c01b099e055c25580190afa14fc2a380110006000407586f10bde016403284a1005e01a407282c112e200a42bd80b7007611f423d8635070e09f201dc0030036133c0ab8547000214fc075806901ca0b044b880190afa004437885ef005215ec09e863b14ba1bac07e80451cd900be00d84cf172d006e01f86f500ce012c00180010036133401d81570a8e0394188897e8037006c01f813b0dea019c02581750b5600bc03382e9014900be033804b007e1bd400d801700ee00642be8003002215ec000813d053a042c18482c1073e013c05280e1075e0f3c017804702460c5a025c011027a041a00dc01b007e135c0ab80670dea00a400c8015009619f433f89b5163203c4008857b000204f414e810b061a0b0415f863b0e260cd4027404b870e00fc26b815700b2019c008813d0096000418682c1057e1e1438940678006000403380eb007e1bd4091815709ae13340474067807e1bd401d80670a86055c26b808e80cf00fc052803b8a7e00ea032c0191c2a065c7078e0d07c621d2025c0f10539011e37a84d3008e055c23e849f0cf5011e00184d302ae13ec23e403f807e012c050864f0006012c0918157007e028411480290032154429382a500d209ac17680b4807f012c02380290032000c008857b027600042be813d0246029c0ab84c9093612643198223054a03f42f7806501aa034c1d7852500ce00fc06280e905163fcc0d4906c80cf04ec4d24065827a15ec319822301fa01f403d87c280830b2c02087048097000c0088001027a019407280eb0582012a032c0470052006400180110af600042be813d014a14fc1a9809302ae18cc11180fd0146019403e80db0936125c28583ab0742019c17589770035019e09e822300cd019600c83570276095201fc03f0fa1011e01480030af604f4023806501aa01bc3198097159a253a049c53f14e101be001804700ca03541a980a480cb) (ReplayFast.packedGroup 6 0x36a070ce770416036e2b684a701b501b6020803b009e1c5c5a8406b9db228dc1b5403b81c60384020803b1da63c3c77c815d139e39e41318ba280770104035806d01c2011c07580f301d200ea079c04723e6023a075c437008e2d6484b40e381c201040718ed31e1e05744de828281c70104070807b01c201ac020806d008e038c07584eb14ea0a0c1018217215639fa075c0d5011d038e21b8ee316b2005453a8e73042e107413f868d0d422b1c21f40e180da01ac21b8041008e03847698b5b1e2a03ac77c80e31e22082c45881f31cf208a45c8916a81c7038c78a40f18cde45d2075c0d5174503a6325840881c745ac2408a4a81c301ac0368041008e03942cb80e10a9e038a072c24d008d038e2b88f1e81c3479479f40299daa00a48d840db889a106a036c04100d644fc036403ba40e39148bb8c8b1cf6113401d90aa81ab12bc5a7400180022d32069c001234d034600086bc8193000490740c3800207ba05dc00116c502e600091fa816700048d4408b800227c2042c001223d0206000910e800b0004002407f80021602026c18b009901b60238ed300da3b6c1dc91e51dbe01fc5658ed480ff000400a832321b23b742f981af1be101b602391e5049a3b7a035c06b00d901ee141824904762d3a036c0071bf901ae0358ba3008e01041dc849080d704dc0204065831642cc1f3404d8362107a020c04700820194776804d1dee2a9477a85f5013a3ba2032c04100ca3b3c036804700d602ac7798eef1dea3bdc05d8e7504221a8c30d406b82d23bd2032c0411dea01b42fb87231dd211340328a491dd90196020806d0e4611341c38ecf04ae2e5473a8ef30422187432c891d06a90136020806f1de90106036804700d601047a08ee1009a3c140328f3502ba273c741807b1e5a13ac21f916b089a120405b800f12ba45ca03dcee11e6a057478289cf1d06146c03d40659e823c14023807f0b16025c79e820b070e1c8c12b844d1d0618742fc825d010a131c059404d808e01ac0208f411dc201b40268f3d00ca3cd40ae8b351d0602ec79680a500f50196023806500ff01c479640658b0a1cec7418211070e1c8c226861d0cb21c740a2404d808e3d042c380ab1e5a144c275807100923cd4741815d0e3211340a28203010201fc31c863b04fa189c4bc404180d60104045806d008e02e4061804d011e13ac03280c902ba02541d8807511622bb473d835d091247dc19f40c99cfe3c6c54d8f3280cb03240a280650e3103260ae809d1e35031602280c4809b02e4023806d00d60104061804d014a3cfc16c8e84814b0dcc05240c38b0e02d4260808e817301b4020806b008e17dc0478071a4221c62020c08b00da01ac03880b901863ca4795815d15da0d7459a8e7d00822d42062d13522e6151c06840c38abe02ec903815d001602fe73d8b351e3d02ee23690d1088e128428840b980da161c05c800b014e3c6205cc06b015601b2038c04701721c0c1d88071072902e62fb808e811701ac0238ee301162a9c1b540b58b0e029a058c3e3081102be59f85f90902111473940ab84262e0c5ce408b81163b62035c06f00d5029e90283730bc20d5a050c5f716a1025e2358722805f00bc109406d80da3b9c0038df680e3062c4fa85cc80db01b40358ef480db01c404b804700da3bdc04e8aa71dd101b60508071012e011c033806d011e13ac04e8f1b215629d41018e7b078a10fa036c047011e13ac53a809d1cf601b477d843f00ca2a5a036c4eb14ea027473d806d0b06107410b917704fe113453c868c814b0d64240916a814328ac767409d891245aa04dc1a902fe177c1cb4097808e024c89f8a2a8127137c776408f80163c8a045c55f06d501c6038807d80fa011a038c071008e01bc79a83b9159647c4790408987760f7a039ce451dd101c6023807300e201f60b48f1280e3011c0378ee100e2479479e40719dea01c4191807b80163c8203ac00b1e3d01ce023806f1e26137c796407180023bd42418a851e7101be0b4804680db479478f406b800e380a034d1e51de5019e8f9804680cb113401d406381461d140534059800202dc8b9824b014612b43a640479dae4774023400f8002161c19080b7000a11dc1a29195012e0b1c007404f86e246ba026c3730081012e01c875a809300041908587042e107423b809905820d140078004808b1d6c02290ca808f293477540418eb6432c020804583ce09b40ba40418002440c8b991350956034201fc2510cad00f62a186488077080c229403588da2c32017c49d092a161c235833d02ad00b600091028057094437e402987ca37c2013c489167d00760048df0802b183c0a880151daa28144eb8d83140a00446f88bc11dad00660ab894b0d71005600a802700323b5c5758a5080370fac8d84019a3e6281200acd83140a0f1c3078151002a3b7425f9084802b00041fc8025220500460008190801f00f4086400d8886267a001c07102ce0052000c01b001a12e4001802d000200642be801b085a0eac2188357027601cc0dd835f003a003c70a81c51cb9003e003802e8007003400180170002006c214806b1361000e00c802d0276000c0dd835f001a006c00880170852447400e802b0e7213d2006c01b003215f4006842b0bce006c006842d0052006409d81bb03ba15ac231842b0111003600d857b0702)) (q (ReplayFast.packedGroup 6 0x141c52f829905261a62057c5b705b62a62045c5b706420f5404580c316ee0862025c703070e012a035c321026601ac00240ab818a0012052c325000902864f98d94813b00840e6831e8127001c705408f9c1a0fe470a40638022018a03ec18f141d018e005913f24360fe400380631c2901be0038d6480db140c868406b84920a42033d0df0505018e02b90b280b31134242402b841605e2014c459144500761b9920506ae12041ec80be801f003c0148321003a011c143803f0342018c033806b2466091c14381a11366056c128802b224a01646c6406b848e018c05480a5048e3bfa033c0a91dc63b640498ed480c702a414381a1005e45b476a80e31db900be19080c901a100ae50a806d0141003e03180470056003c7828f41051600bc27580ae805f018c0078f051dc200747968067005602ac014400f805e007403180470056003c035807d014a01bc047809d014101be052806f09d60a2c057c5a3012901be0378f22814b3c1c77d8b891be901f621b8ed11dc63b7c0fc8b5913ed01ae007802b00c600bc00e802900fa0294050806b013a023a035c06b1e05029603e80a500763cbc04e8f2a814b00ec77f406b814201ac04ec20b051648cc74a81f080d701ac77d409782b6449203eced11dc63b7c76c81f912223b6c0bf81a102b208a4057400f8056018c017801d008e00a403e8097001e02848b58489144a3bea04bc07d0056018c014800f01563bfc2b98a611cf901f6017802b008e3b54771809d005202ac76c402f80c600a40178ee11e0a02d479e820b00fa0072017c01d00c6011c0158029005e025c06d8017014a028206dc4370056018c7718b591dbe07e45bd40978052161c04b40a19d0a28547834097814e00a2017c02b00c600a400e802f012e2a0c2b98eff21423caa04bc01d005200ac031802f044a3b647688ee31dbe1294527851b03f2451433b82231ce63b6c5468706805f00bc79787571dfd024e5c48df0805700a400e804700c600ac0b48ee11e423c140498f390192019a049cb7d1c05023e40d82f280df28cc05b8a49089a253a015c063003a01bc7708f05031600ac7708f05003a00a42308066802f0dcc1ab9205016e005c58184ab084e11ca03ec2f31dc1019e3708f3c80c707f400e403b88da2c0a015ca131d0500a60148ed30076162400e40298056019c014803b003a091c4f78251050e018c0d080b71d0a01b6151817e8057019c01d8029003a011c015806d0b6e453c4f7807d04a2256a03ece451cfd01b603d8c9080cf00a4023806700da023a033c067005200ec00e8047048e02a477d83b90316311c6258681238a08a48bb832f23620e548dc81f3089e1154296840f040e1cac2e6406d803a02a401d4067807600740548ed4807700a421b806700da00ec789848900fa2d6c220407d8052019c036807d0077011c00e803b01263d0402384eb072e0d3c8b540938912024c04e8f0714920bcc8dd844d0406114c7424093891229248cf845922d63a148bc8f3e8077011c0b4803a80f70f8c56889ed08720e5a033c029008e019c784807b011f037484b407b80de3c82033c029008e019c7898169154e3c5203ac3eb081101ce0b792350b6a0df4914858316aa16c2036c029086e011c7698ee1212e0d8c5ac403f894e00fa035c0091be901a60c5804fa3a205f2014c02923ba0072020c16f15b500ee0048e028053011c7698ed900523b4c6338046803b011c020801d00763bdc027806900d601b47798eef1dee13ac61d863d0d4601cc77480b116f60254204840d077a0f8434582d70502198c228861880e703a477b406d816a3ba420483e51be501ae0388ef680d3013c00e8ecf00823bb403480a1008201d40274069812e2e6c77980db1ce9013e023801d009e3b9c03991f31dcd01962ca86ba809f0074023803b0082013c77380651dd215c477b40659dee3bbc078854f1de5013e00e8eed008200747778ecf00763bdc0278ef30e2e0ffc772404f803a01047678ee7009a011a01dc01d008200ec767818b00ca3bcc0be827f0266013a032c18b01923bc41b38df28077007401d8ee7008e01cc0338ee6809f42fc772403b803a3bbc0208ecf008e00ec77383210b0a0f54778818b240245b201dc04701260394034401d80d6013c0238065007601ec036801d011e3b6c7998f371e02082c27581f3116208a473f8b91088101ee032803b00da01ec00e808f82ba002c77d81411e3d01ee020806b00ca00ec21b804f1db63ccc780820b03e64284114827f01c2195c39e84ad0a1900ee0358065008e00ec03d80f30b0e03f404784eb0e3211342b48a3e81fb001c6fa407b816a00ea032c04f0082019403d401d803a3b52032c06500760104027804701e6011c1908587244616f42c382830266092410a82a10ca20c141738629068a0ec43b591570bd903ce064913f1daa3b74075c1a901c70f8c1da40e19db62a1479840bf887a0e4c1d891bc80d701b40358b50814315b425384650a4101ae050806d00d6013c01d836b240e002c0ae8035017d0286020803b00eb11ac2b6406d80760aac020406b80ca2d4438b804080cb0354020404f80d600ec020804700ca01c4027808e80cb161419083d500da013c032406d9dba06a41da800b07b248ec76a406b8076010403680a100d6161451b873b012e01d407080db8422) (q (ReplayFast.packedGroup 6 0x3dc0a5827f051205340a78e930a2a04bc739414f8b76083422d82c51645053676c836d1f1e04be50e895681ef3e6c6cf818f210a27041d889571dbd033e097813e80db04fc06780f700da044414589df02fa004402b40cf813e2444067414ba13a14540be40cf827e033c01083cd074a04be09781110516277c84e8de482233e740888e1a825f3e944ef8e16819f04fc0678e931d2e14542f989c1025e39cc1e48e9a819f027c06781458b76140c83040cf8642051484e828b0512033c77141459b3e3e940a0c18f00a504561d3811509fa29443f4413f822e04f60048e08825f1a8c2e440f784ae0e0c1bf815708fe128407b411783fa027a021c585070e1c0c02182690ce6105a088c3ed144d041e192808081fb0fb454940f980420f341d383ad0566271a074c0091c31034619280cf80462bc2055d21b1e8d027e0059214811b161c02c4077831204f2039c6ef019d01be0598d6a80ab1d7c0074047871a07b402a40398072004c00b8a888073004c00b8f5b1f56005c1918039008e02040098111002f157c009801700de0074520406f802e004c191892100e602041d4806e80e7005c009803901f9005e01c800f00e617dc1b980130abe0c8c00b8fad014e161c7d882d901563a7200bc0b30bee0dcc009855f038e0d641ab85770b0e15141ec808d013e434c0da80171466042c18680770d2602b48828d911b82269c6bb409f8abe101406082b2811b44146de4073864600e40078081002601cc7d383a91b4901ce191808123e601ca03cc3bb011901ce7ab91711b6d004e02a801322ce44fc009c0730bee01542af80791f063d247c281c70b0e3e2400b8e8f08b6083400991e91f15005e2af81c70b0e005a03cc07300720154023807901a20c8c04080e9014e161c04f8ea305b23f5a04fd20506e6157c59e83570a8a10140538577031217dc0da8a3302160c3417c8693013e4712074c55f1af6071c16c85871bb1034602a8039008e01cc1b9832301020fa2060c37307d101e62af83231fa2071c2c3808120ae0db409e407380aa01e48b3807280f344fc039c03900aa011c191807900e603047a4807f064602046d581891c460d9c2b08a68818303441918081002645c46ed407380720154023832300e63ee47a480811b5606240608117028d030619180811b56030c097407380f203a401c8055008e03041918f670102365c31e807314662ac433e8a311f12167c22686330d4219d2068c0131f1501e602a83230072011c04080e900f23ee47a48dab14623f5c2c1812e80f301541918039008e020407480c11ece365c03c82391d1d01e619180470102365c7b3807914621d5c0c783c70b9a00ce07c8032818301541918039008e020407480c122e2041a060c0e900aa00e402380c1068e45c406841079b8a06346bd40e980aa157c8168fd100aa157c01c80471f0601cc82a83230102157c3728dd480ab0154083855f01d104661b9855f240a0abc1ab4107820e015600e8054820f046402a8373020e0d5a09ed1c72371046601c8055001e157c19180811b3236b40e3858706da284c00b8d7c80ab01548f883b900a90426040800e805309cc0148de4820f0f64882405580aa44fc0494095877e0252076c3bb01290306179805d84060f142cf405580720154009800f0646020431591572369015601c8055001e47cc19180810c56157c7e0816908260e5202ac05d00aa47cc7b88757015305a47b94055864602048f980a9077e064c08c8031220a01540838e4a8153371c0b487571b91004e8d789b304a2004c36d405d801e00e602e810906e60304191835906ae1204002802523c215141b984e5067e101401c82b112950176054805d01da3eac02e80a9151103b602e80a923ba3d6a02eca2f027a0174054875f1c450176054810905121d7c0bf81f50b3e017408b844d019603b48ca413d81521d7c7dc413b8ebe3d22097c6e51fa504262af80a902123f44805855f0512432472c41098152157c3af900a815302a416e812e8153157c09d8e3705fe157c097837306ae04ec05380c10b0e17dc80a83d90152157c80b9019021205a418d413b825e0dcc05385870abe04ec14490a5235e3e548509064827704bc05385870abe1d7c7a587531fc104de919814f221504ce04f835a825f04bc09b81330abe0bbc84b4133826e04bc3af82330266157c09d828d027a38948528e66827b0a3402fc4f100bd04ee2af84a880bf0e5c02f80ce826f04dc119855f08bd04de09782330abe3fe42af8757206904be119812f0abe2a7422f8133895e28a2095c12b1c1104be119812e8263092c0018138825f47cc2af81692065045e08b8f48808309ec020412da3aa191a084cb5d021104ae0038f42825302ec51c8ece824f07e43334125a2e23592091c7571c3504868b88d72823f046c771411da2e2363208dc2890ccd04660c491c50452442a08bc2091d4504468b88dba821f388c89f8e0e821b13c41b4410b827206cc1b740898112358a084c15902aa08a40ad8184820f05a4724410382d23862006c00d07ad04060ea876e81e704ac37640f182d23dfa074d13f229103960b48f9481c30a24007405980b210fa06ec1692055036e3f3800e8087160c1c3804281a340940428dc4806f0ccc198843d087e14ac28b84b7082a00da061d22906fa1d6c4f590ca817f) (ReplayFast.packedGroup 6 0x5a44fe8dd08083094406e4001802a00040088d95064a2bc401189fb1da9000600a8041002200043fa80a900dd010600a8011064a2bc401187e71b1201dc78f40158026005402080a1817602c2020c3f9002a028c0208011014202ac056875f1bfe286c6af40a1a2e2359a00ac0a30026157c1fc80150142032c7c84015814202e417a80ab0ebe005205cc02d004602e43af8a311da502e63af8ede81430fe400880ab014202b63fa91711b1502863af80a081570044054c5bb0a12255c0118ae88147157c0518038813f086c1cf409d816e28cc098409380363dea043cc931ec901f60c589af077245c48e28229072a07dc26e827f00fa421475d91231b9d01f66e691231d7101be8b88d88809f0624027403b8ace3fd200dc5cf0036157c0108e0d00fa020a014caa71ea9006e01480871f06173c00d803b00de035407240298b9e01bc043809f22ce05241918093000e379422c843f005213b40844093813a024c04fc5cf00de021c04e80a9064601f47a2809f1c0e0fac8738a23001e02046c740a98b9e006c0fe8f48813b173c0378119010f173c00d80bb00c6027403e8e071e963b3c743809f035a10fc0bf80c704fe4334043407d8b9e01f204ec5cf00de00ec2dd83f10172027403180a91c0e06ec0d68f4d1b1e173c30281990be6063c53b40a98b9e028c03740a1897e0d9a01dc03b1c2201f4249403b815201f401d80a1000e06a456f8df0815301f401d8ad301433d547678a391c0d00ee03e80a1015200ec56980070ace382a054c01d00dd028603e80a10176459a050c0bb1e9101f600d8245236e431c398819503f501be01080ab00fa006c03780211eea091c078407d8042006c70681ad00c6298c7a3406f80423ddc7c08e8d00de3d9422c8ac300423a347bb806f1eca11647c0807d132e3b5203ec0211eee01bc7b283251d1a116404080a080df00847bb8f811d1a01bc7ba84eb116202347be406f80423e0470681ad01762b7c76a401b80fa157c01080a91eca38347ac806f015a006c7ba40ad8abe383418e811b1da902a603e855f004238347ac8e8d00de00842af80a919363dd2054c55f0a060f245ce8ed5186e3df203ec07d007201bc03180a9015a3d147a5809f002227cc6c740ad807202b470880cb80220db41b340ad807202b47448f5708b200444f98d90815b01040568011031a37940978d74815b382c7b581ad0ebe3b4c2bc89d08083010490c86e906a21bf2054c07d007202ec01c801100c6028c7a18d8f13f63b3a051c3f106e6071c1ac83570a8a1db419c839c80fb00847bb807d1eca028c0108c8b1d19028e7468f771eca11647ba8011014101f6010807d1eea326c706407d804201bc7ac8e0d02363b541b38957079a2822037c02100fa01ba041c0071e8d01f62af808280df01f47b1806f1da228e4704407d814600e405480ad019e004403e80cb13be384203ecde51d0e01f46ba40cb89de0a3406680ca819f1d7c05440cb94723582056c0a90236386a054c06f1dc6049c6f840a380de00847c08ed514723832037c02100de0e3400b8f811eee13ac31b8e0c813f3a1c22c8f4480df008403780d102562b5c14589df20f2381a041cf591f02277c706406f80723dd202bc32115e10086117802100ae19742ed406d89ba18da02bca0d0152015c00880f700de26ec036809f137609148f580cf0012028c1018d611bca37c405680ef010501b62dd8503154601b434a824523d61cdc317819d226a089a037c09f00ae03dc03780cb157a16ec281841920c1032e0fc866701623822037c0f7019600440758abd00de03a2065c4a7050e044c251825880df07e4333806f1c122f646b08df113a603bc7098361159605fc34783310a3a0f0c0d584e908ba03cc06540eb81d62a8a07bc0110a0a1124075c44d001227cc6b040e3889a27ca067c2450402067412182a080df199c6f24057845e2804010805700de19744e5406f815201bc14389b302d6094402b81bd065a2e0412c40a98042176a037c02100ae0f8c03d8f71081202a202bc02100ae01bc7b38a0b048a1bf47c289d513de3e245c38e8e80df008402b85db013e0c94122806f15e20a448d9406f93de122a02bc06f00ae3d6c007800b0275015e02b813c81631d7c6f84057801200446f88057138101be00480bb1c1d01b60319214804308bc03780b103fa008409e403fa26a261c8b9403b9c0e01d47aa4021804201b4037809f07c607b401d80b3122200246b082971c2500ee2d0800f007e2d14067803b1d3605a474c40cf8b42033c61b81691f45033e61b8fa480df00840378a0a80db01b406780b1801202c2067c06d0042282a058c0eb1c0d01b6036802100de2df40b480e303420a1c70c406f92223e142f980fd1c1d01b601085bd122201b47c18f8f07c62df414b839700de2d62036c0b112220c84067828b190a01b2067cf8d1f3a0f8c14b83971b4602045ac40b18642161c591406d864201b40588f8913ca0422036c0b11b2d008608b809f00423d8405d875f1db9008604f8911004204fc04f806d03a21d5c088406d8002033a010c09f122204fc03680f70b7603e401083cd022903e607b80f91c26366c097c18f06cd03e62f980fd00ae42144e083b112ae37c207bc0cf0042034a067c1110516277c02b817c80db01b409f809f06420d1c06785bb01f2)))) (q (q (ReplayFast.packedGroup 6 0x387c0598d63009638ac7118035102638ba025c0490b42387a024c0251be6388c19380810111009671180251c3a01242588de70096387c01a8e2f09e2157c7108bdf12c60e5c1db834b06620a3c0bf845d00e5012e2d08049806a38bc711810d1c55009601a8e2f0ac2001a006c55f1c42012470f800d00ca389a006c00d1ac6063c01a8e2f0e2e014c70e400d809200d400883270ada044c0128081001a1442024c007006a38bc2d08e2b07fe1c5c70e40358abe006c00080071c4201244e685a1009638b438b8e1d006a00ba025c0010036157c7108049139a16840a281691c450126000801b09be388c0088aa301c6358a020c0411c45002e005896a808300e401ec0091f8900ee05d8ef2805f26bc6f3402da20a358a014caaf01320414150402580220c9c0028113094e009406f8648804b044c253803d0a21007e00f8038804302bc2f78b7708021514290401ba27e001a00cc3210096001200bc47701ae2bbc024401386e60d5c90283fd129a0062003c001000e004c708855f1219004e0008007121a001c0008e0700c600e400980070002381c031810f01aa040a009c347000e386c0098e0b002e006c04785671c1d005e00380131c360d1c0008e07002e0084707808f035200949198e08804b00040038e07068e023c841841c8043001c00980171c36000470384eb004204dc7044021800e0004703841d04fe008483c8e148043001c85380211ac1005e0038e1b068e000470380171c1e023c355801f1be1005e0038e1b09d6001c70590bb1c2d004e0038e1b068e004c00d8de5011e383c27588b1016a385a009c0070026382423080071c36385c00b8e0f13ca02ec6f84017800e385c14584eb13ed004e0038e1b0002381c01280131c2a06a400b8e0f0d561d8c6f881071ac1005e00080071c0e004c70a8e171c3603540dc8e191c26196c096809a8027001c70b8e1b07f2383c00384eb0646429c5bd8d61051e02046f840078002004c2498029001200040038f47002e3d241fc8f4f025e00446c740179e8e0e3400b8f4702d203547a94021810a0082014c00700023d540048f4700523d241fc81291e9d00a60048001000e00a47a340258092021406b4021883a2e1c10b82e505420b0404c809108ea252c09940138002157c0048082800713ac458400183fa00048ee813d23ba000c09191dd0026000c0128e0f005a0ee40b484911c31004e8ee8003024647740018e1123ba000c0128e0f005a000401081031c8a0f4c7098e1713a6004c070402da3ba000c70591dd0006048c8ee8003004a383c0008021005e040a012c00323ba0282009c5b70cde02f43288c0b0481000e0048001800600040098f590eae3e02009c0390002000c0098f631c120fe47b0801f024d004e0098039004a0fe4885822902b21c240de832d2269009601c83f90006000470d8fa10176047a009c0030002006c01c83f90eae3e82001c025002600b402a8e33000600045738fff20123bec07d805e804b00b4009804c80070004009802d200200ec02a8fff000600b40098001201213ac0128ff501da36e407f8056804b38cc0598db900ea400c05b8b671466042c1868040800740248008fff09d6144c07d8225117e40247ff84eb1c6618dc8018005016e2d9c5198025000604e408280578396465202ac0bb0002004c01680fb00222d846dc4041812e278a01dc001002600b480090091d5e010402a8fff007613ac1908057010236e202bc189225202348024055802201368b88db88083004c0168eaf000240048048efb09de03ec11280411ffe144c0268a75011a3fd2026c2230aae2be2020c337002236e2016c7570002004c50a8ebf22e2374c05b809d013e1b848284013802600b400080411c7a38d42af8aa71c6d01060088124805b00b401bc011007100b601c801307f245c414d8dbe80271d5c009800106461d7c70280810241004e0098001005a00dc3ab855f07f2418c0c68ec901763cec144805d03e900de3ab83f9207600446f18077135e41b42308ec8805b277c008875f023a007e011802c800300048ee8f591c1200e40088d9107f204bc7b04015871a00e2000c0150002007c7068f75008200dc7bb804d09c604d4078404d9ef6024c0368418806f3dd401b80c90b6e03c40438ed5017a0134400816d181604e2026cf65077216dc1ca84dd229e28cc59b873d0366068a01bc0371c19010600f801500021d7c76a8f7501e201040178f6507720e5426e8b370e7a0a5435b4041803e00547068001006f3dd464d8f7a803f000400a803700aa007c7278e4d0fce003c283900d173a113471f8a2315ce35a200fce4d0fce003c00f81690316395c0268e3f028e080c10480f508ee37aa00fce510316007c72980c91c7e45dc1dc8b93028e11346f58203155e45c46b4401f83160a5c8428d690772007c0204055802a00dc3708e548083015c71f4037806e48d40d0916c806f01bc0008015006e010402a8ae702d2062c4fe9046808300dc0378001002a40f457380da806f000400a806f006e028c03e818b238a08a402081f7077209fc39f839480fb02ac3f3807d001d02ae64d90288147000403787e7014500de05590251a1e3434340818b028e1fd41018209001e3ad4557844d006d02ae0c58367208203248218753014702cc007406f800200548b88dcb0316) (q (ReplayFast.packedGroup 5 0x4c8f98fbe802700347e580231fd60dcc069801307d1008e0068fcb004a3f84011802704660082011cef31ea2008c0168fcb010a36c40c4803c805b00b401a8db0805b00b47d88ff300063d440c482fb00ce3fc2016cff30ac23d42011cef30006008c0f68009003e3f2a011c0231f7e000c7798fb1007602fc0108fe100f201ec6d880851f95008e77980231f6200ec497802102d23fc2011c00301a6008c0108009008e3f2a013c00306ce063c0088db0804b157c0068fca804300940208f4900423ee4013802f1f8a00847dc802d1d463f5c22d821114923f6430e843d0cb212041248652805f00847dc802d1d46010c0108fb9007e01147e980211f7200b4751845b23d200ba022c0211f7200b475191450902009c8e48fd68087084401fc0271fad008601080410b3e115c7eb844d08b20f74751403d86ce000a01ac019010100be06a8fd8804b00947e8402d805a3d24010818b02fa09fc1b98045040100b60dc8020804f000c2c38009014e3f12012c55f004300347e2401980020c8c192801b000600f4000801b00060c841918c6f0002006c0018007031646c4030817a801b0024001c0031c3e006471183b907260cbc1ec835d06960d5c7104003801a389400c8e23004238bc27580030b0e00d2010c0190042000c0648e2106420064711800d1c4a38a41168ab9005a02046f94003803200bc0018e2100430034712801d1c4500660088d630032387400380a5004601446f94019804a013c00340039c46003471280031bce006471784eb004e00846f94027868e009c0068e250c1e110411b8481089a45cc05b806b12b900860068e25064202540408d6280330d1c0018de7004e0064307803f0b6e00840d0916d000d00fe1a3800d1c4a388c714822d157200fc6f94003801a38941a38e2323922a6c4d08003090238b46f98e2f011608b401f4019801a38942fb87231c42113400c8a491c590066024804b001a00640214049809238ba025c58506420f52024c00d1c4a1c8c038844d1c4602ec4cb8df2807f0c84040802c806b003402c8e24804f00347128e2d1c4200d47138027045201240068385007d012606280d2806b38b40068e250032387c01a8e2106460df40618081002237cc8e98e22806b00345648e2480331c0c1c380190eb602dc5c6402f800219ac003400d801a001a012c0111ac5003601a8e2f001a27246f9400d801a38b401a8e2f004a0c9c28283c100fe112c2dc84811c52062c0738229009638ac20c802f0092051a025c0250a0a112c24080351c5e003471683c1064e01fc2dc8e2901ce08a4224844d07fe1ccc024c9f91c3900960128df30092) (ReplayFast.packedGroup 4 0x204774403f800a3f1c010803519263ba2006c9c9000d001600d800d000a001c000855f135e01a400e4005800200342af8007007a3ea4750803f000a1f9c774403f8abe00040068039807a3ea401c8006807b01a4003400d80020032004c009007500c60c5803d151500ae3f3802b00623bc201dd1dd000500e62ad8012800b0c9c002846f083203648ca4031806a36ba017c0351b4d00a60188f55005e00ec014803901823ab201dc03f005100e60148fe505b202d400940299fca00a47568fc3007227bc7e740399f863f940148ead08b20102014cfc31eaa010c014803900761dcc0104039807600e47e74043808a3f9477b8043005300a46da40438076008449b8042808b00ec01080351b6a1dcc021403b801a00ec7e74029805200ba021c0430026085c0ff827f16c101062af804080873f3c2af8fe508ae010a014c55f1fca167c01b855f1fca116475684570026113410b841d170e0b9401440439f9e01062cf8fe480773d5401d80bb1ded00fe01d80b31ded00ee001855f1fca08cc01083f905363fba018c55f005f00347e7402d80023d1a013c0690fce3e9a012c0470041008e018817b00b6000a00ec01b1f51004e0118feb001a3f2c2af83f91fc200840098025003a3efa012c55f0cbe45da009c0231fd600347e583f90042))) (q (ReplayFast.packedGroup 3 0x2e00480058002002c01e801b005a06240028fb700320eec0118392800b001400d8001001a00a47e3801909d6002c853803c801b006c00080390d02006c0168001001600f40c4860f001a3a848b2801707623ea43f38033053d0036006801b135e00b2006c0010019002e00d8019071a0004005803f1f6d002e0008019005a0e34059800f00823a843f3800b00d60072020c00500023f1c276802d06860234009403d800236a489f8d94803300640318a3b003300640008020803300047a380bb1dd200643f38fa8803300440278da8801b00f400e400b801a002c7e6400d80363ea4003804f1b5205a400c8029001a) (q (ReplayFast.packedGroup 2 0x50401480a90049000e001802100d2002400a80048007002400283f9031600444d7800306ce00ac7538461002500460348009000a0fe4018400f80d2003c00f800a801f00643f380171b0a004400740198016005c01b8da4802f063c00b83c7028e0cbc2e5814304be040200bc18b06ce00ea006c0271dcd) (ReplayFast.packedGroup 0 0xd8001000e01a4001800f001a002c491802f006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35990 : (runProg 6 (evenMask 217) (s35990,get4 s35990 0) p35990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h82 h85 h110 h115 h118 h121 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s35990 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4170,Z7698,(R u65 Z29 65)⟩,⟨(R (R Z1306 u73 73) u121 121),Z5211,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R Z2025 u71 71),(R Z6160 u71 71),(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2876,(R Z7078 u71 71),Z2876,Z2876⟩⟩,⟨⟨Z478,Z4414,Z478,Z478⟩,⟨(R u21 Z1471 21),Z5445,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2189,(R Z6373 u82 82),Z2189,Z2189⟩,⟨Z3105,Z7199,Z3105,Z3105⟩⟩,⟨⟨Z703,Z4686,Z703,Z703⟩,⟨(R u96 Z1643 96),(R Z5652 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2337,Z6556,Z2337,Z2337⟩,⟨Z3452,Z7438,Z3452,Z3452⟩⟩,⟨⟨Z1095,Z4922,Z1095,Z1095⟩,⟨(R u68 Z1857 68),(R Z5862 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6914,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3875,(R Z7538 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4222,Z7730,(R u65 Z227 65)⟩,⟨Z1356,Z5259,Z1356,Z1356⟩,⟨(R u112 Z2058 112),Z6206,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2983,(R Z7098 u71 71),Z2983,Z2983⟩⟩,⟨⟨(R u75 Z557 75),Z4478,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1516 u85 85),Z5478,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u75 Z2228 75),(R Z6398 u82 82),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3158,Z7218,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z762 75),Z4737,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2361 48),Z6600,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3572,Z7459,Z3572,Z3572⟩⟩,⟨⟨Z1148,Z5061,Z1148,Z1148⟩,⟨Z1906,Z5946,Z1906,Z1906⟩,⟨Z2669,(R Z6957 u82 82),Z2669,Z2669⟩,⟨Z3986,(R Z7563 u82 82),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z287,Z4286,Z7772,Z287⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6308,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3006,(R Z7129 u71 71),Z3006,Z3006⟩⟩,⟨⟨Z618,Z4538,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5503,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6433,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3232,Z7265,Z3232,Z3232⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4773,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R Z1761 u66 66),Z5765,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2429 112),Z6648,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3707,Z7488,Z3707,Z3707⟩⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z5104,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u54 Z1936 54),Z6074,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2749 54),Z6989,(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z4054,Z7595,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4350,Z7819,(R u3 Z319 3)⟩,⟨(R u32 Z1425 32),Z5408,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2159,Z6348,Z2159,Z2159⟩,⟨Z3061,(R Z7152 u71 71),Z3061,Z3061⟩⟩,⟨⟨Z660,Z4606,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5562,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2303,Z6502,Z2303,Z2303⟩,⟨Z3337,(R Z7409 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R Z1010 u4 4),(R Z4900 u127 127),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1821,(R Z5816 u127 127),Z1821,Z1821⟩,⟨(R u48 Z2471 48),(R (R Z6887 u71 71) u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3764,(R Z7518 u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u96 Z1238 96),Z5163,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1988,(R Z6120 u71 71),Z1988,Z1988⟩,⟨Z2817,Z7032,Z2817,Z2817⟩,⟨Z4116,Z7615,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z4186 u127 127),Z7704,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1315,Z5220,Z1315,Z1315⟩,⟨(R Z2029 u71 71),Z6174,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R Z2890 u118 118),(R (R Z7084 u71 71) u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z497,Z4430,Z497,Z497⟩,⟨(R u21 Z1483 21),Z5456,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2203,(R Z6377 u82 82),Z2203,Z2203⟩,⟨Z3121,(R Z7204 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R Z719 u110 110),Z4710,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1647 96),Z5684,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2341,Z6564,Z2341,Z2341⟩,⟨Z3460,Z7444,Z3460,Z3460⟩⟩,⟨⟨(R u21 Z1101 21),Z4932,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u68 Z1863 68),Z5866,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2574 u82 82) u118 118),Z6937,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3880,(R Z7543 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z261,Z4234,Z7737,Z261⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z6221,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R Z7103 u71 71),Z2988,Z2988⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4494,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1520 32),Z5486,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,Z6409,Z2232,Z2232⟩,⟨(R u54 Z3175 54),Z7224,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z777,Z4746,Z777,Z777⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨Z2401,Z6608,Z2401,Z2401⟩,⟨Z3615,Z7468,Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1161 21),Z5065,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1918,(R Z6032 u71 71),Z1918,Z1918⟩,⟨Z2673,Z6962,Z2673,Z2673⟩,⟨Z4002,Z7579,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4306,Z7781,(R Z294 u66 66)⟩,⟨(R u75 Z1402 75),Z5308,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6314,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7135 u71 71),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z634,Z4554,Z634,Z634⟩,⟨(R u96 Z1558 96),(R Z5507 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z6437,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3236,Z7289,Z3236,Z3236⟩⟩,⟨⟨Z936,Z4799,Z936,Z936⟩,⟨Z1770,Z5786,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z6668,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3719,(R Z7493 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1209 32),Z5116,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1951,Z6096,Z1951,Z1951⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7000,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,⟨Z4066,Z7601,Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R Z375 u4 4),(R Z4366 u127 127),Z7837,(R Z375 u4 4)⟩,⟨(R u32 Z1432 32),(R Z5414 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2166,(R Z6352 u82 82),Z2166,Z2166⟩,⟨Z3075,(R Z7157 u71 71),Z3075,Z3075⟩⟩,⟨⟨(R Z669 u73 73),Z4626,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1601 96),Z5574,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2311,Z6512,Z2311,Z2311⟩,⟨Z3393,Z7414,Z3393,Z3393⟩⟩,⟨⟨Z1022,Z4906,Z1022,Z1022⟩,⟨(R Z1843 u4 4),Z5828,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2476 112),(R Z6892 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3829,(R Z7524 u82 82),Z3829,Z3829⟩⟩,⟨⟨(R u96 Z1245 96),Z5179,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,(R Z6132 u71 71),Z1992,Z1992⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z7042 u71 71),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z4126,Z7621,Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4198,Z7709,(R u68 Z186 68)⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨(R u48 Z2038 48),Z6181,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R (R Z7088 u71 71) u82 82),Z2958,Z2958⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4446,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1489,Z5467,Z1489,Z1489⟩,⟨(R Z2212 u11 11),(R Z6386 u82 82),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3141,(R Z7208 u82 82),Z3141,Z3141⟩⟩,⟨⟨Z724,(R Z4720 u127 127),Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z5707 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2345 u110 110),Z6572,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3465,Z7450,Z3465,Z3465⟩⟩,⟨⟨(R u54 Z1113 54),Z5047,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z5870 u127 127),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2647,(R Z6948 u82 82),Z2647,Z2647⟩,⟨Z3884,(R Z7548 u82 82),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z4250 u127 127),Z7748,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1371,(R Z5267 u127 127),Z1371,Z1371⟩,⟨(R u112 Z2074 112),Z6228,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2992,(R Z7118 u71 71),Z2992,Z2992⟩⟩,⟨⟨(R Z588 u11 11),(R Z4512 u127 127),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1530 32),(R Z5493 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z6415,Z2236,Z2236⟩,⟨(R (R Z3205 u110 110) u118 118),Z7240,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4754,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5748,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),Z6624,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3619,Z7475,Z3619,Z3619⟩⟩,⟨⟨Z1173,Z5069,Z1173,Z1173⟩,⟨Z1924,(R Z6048 u82 82),Z1924,Z1924⟩,⟨(R Z2677 u115 115),Z6968,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z4018,Z7585,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4322,Z7795,(R Z299 u66 66)⟩,⟨(R u75 Z1406 75),Z5325,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2139,Z6320,Z2139,Z2139⟩,⟨(R (R (R Z3047 u115 115) u121 121) u127 127),(R Z7139 u71 71),(R (R (R Z3047 u115 115) u121 121) u127 127),(R (R (R Z3047 u115 115) u121 121) u127 127)⟩⟩,⟨⟨Z646,Z4570,Z646,Z646⟩,⟨Z1572,Z5534,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z6444,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7400 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4805,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5800,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2458 48),Z6696,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3737,(R Z7498 u82 82),Z3737,Z3737⟩⟩,⟨⟨(R u32 Z1216 32),Z5140,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1972 u110 110),(R Z6111 u71 71),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2795,Z7007,Z2795,Z2795⟩,⟨Z4078,Z7605,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4382,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1446 96),Z5422,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,(R Z6362 u82 82),Z2176,Z2176⟩,⟨Z3081,(R Z7169 u71 71),Z3081,Z3081⟩⟩,⟨⟨Z677,(R Z4646 u127 127),Z677,Z677⟩,⟨(R Z1624 u127 127),Z5582,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2315,Z6532,Z2315,Z2315⟩,⟨Z3399,Z7419,Z3399,Z3399⟩⟩,⟨⟨(R u68 Z1034 68),Z4911,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1847,Z5835,Z1847,Z1847⟩,⟨(R u112 Z2484 112),(R Z6899 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3858,(R Z7529 u82 82),Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z5186 u127 127),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2004,(R Z6138 u71 71),Z2004,Z2004⟩,⟨Z2840,(R (R Z7068 u71 71) u82 82),Z2840,Z2840⟩,⟨Z4142,Z7630,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4210,Z7716,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨(R u48 Z2045 48),Z6198,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7093 u71 71) u82 82),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4462,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1511,Z5473,Z1511,Z1511⟩,⟨(R u75 Z2224 75),(R Z6390 u82 82),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z7213 u82 82),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨(R Z746 u11 11),(R Z4732 u127 127),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1655 96),Z5723,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2351 48),Z6586,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3515,Z7454,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5057,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1899,Z5914,Z1899,Z1899⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6952 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3976,(R Z7553 u82 82),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z277,Z4270,Z7763,Z277⟩,⟨(R Z1381 u11 11),Z5288,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2084,(R Z6296 u82 82),Z2084,Z2084⟩,⟨(R Z2996 u121 121),(R Z7124 u71 71),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4526,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1534 32),Z5499,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z6421,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3222,Z7259,Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4768,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z5757,Z1752,Z1752⟩,⟨(R u48 Z2409 48),Z6641,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3656,Z7484,Z3656,Z3656⟩⟩,⟨⟨(R Z1196 u85 85),Z5083,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u54 Z1930 54),Z6064,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2719 113),Z6983,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4038,Z7589,Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z309,Z4336,Z7801,Z309⟩,⟨(R u32 Z1418 32),Z5374,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2145,Z6336,Z2145,Z2145⟩,⟨Z3052,(R Z7145 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z653,(R Z4586 u127 127),Z653,Z653⟩,⟨(R u32 Z1577 32),(R Z5541 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z6497,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7404 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4817,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5811,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),Z6708,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3760,(R Z7513 u82 82),Z3760,Z3760⟩⟩,⟨⟨(R u96 Z1229 96),Z5145,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,(R (R Z6115 u71 71) u82 82),Z1977,Z1977⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7013,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4088,Z7610,Z4088,Z4088⟩⟩⟩,⟨⟨⟨Z459,Z4398,Z459,Z459⟩,⟨(R u96 Z1456 96),Z5428,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2183 u110 110),(R Z6366 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3100,Z7192,Z3100,Z3100⟩⟩,⟨⟨Z694,Z4666,Z694,Z694⟩,⟨(R u32 Z1636 32),Z5603,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,Z6540,Z2333,Z2333⟩,⟨Z3436,Z7434,Z3436,Z3436⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z4916,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1852,(R Z5849 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2509 113),Z6908,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3863,(R Z7533 u82 82),Z3863,Z3863⟩⟩,⟨⟨Z1281,(R Z5192 u127 127),Z1281,Z1281⟩,⟨Z2015,(R Z6148 u71 71),Z2015,Z2015⟩,⟨(R u54 Z2853 54),(R Z7073 u71 71),(R u54 Z2853 54),(R u54 Z2853 54)⟩,⟨Z4154,Z7690,Z4154,Z4154⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4172,Z7701,(R u65 Z30 65)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨(R Z2026 u71 71),(R Z6162 u71 71),(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨Z2885,(R Z7080 u71 71),Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z4418 u127 127),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1474 21),Z5448,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2192,(R Z6374 u82 82),Z2192,Z2192⟩,⟨Z3108,Z7200,Z3108,Z3108⟩⟩,⟨⟨Z705,(R Z4690 u127 127),Z705,Z705⟩,⟨(R u96 Z1644 96),Z5658,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,Z6557,Z2338,Z2338⟩,⟨Z3454,Z7441,Z3454,Z3454⟩⟩,⟨⟨(R u21 Z1096 21),Z4923,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1858,Z5863,Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z6932 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3877,(R Z7539 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4226,Z7732,(R u65 Z238 65)⟩,⟨(R Z1357 u82 82),Z5260,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u112 Z2061 112),Z6208,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z7099 u71 71),Z2984,Z2984⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4482,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R Z1517 u85 85),Z5479,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2229,(R Z6400 u82 82),Z2229,Z2229⟩,⟨(R u54 Z3163 54),Z7219,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u75 Z763 75),Z4740,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5734,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2362 48),Z6602,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3589,Z7460,Z3589,Z3589⟩⟩,⟨⟨(R u21 Z1151 21),Z5062,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1907,Z5950,Z1907,Z1907⟩,⟨Z2670,(R Z6958 u82 82),Z2670,Z2670⟩,⟨Z3990,(R Z7564 u82 82),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z288,Z4290,Z7773,Z288⟩,⟨(R u75 Z1398 75),Z5304,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2110,Z6310,Z2110,Z2110⟩,⟨Z3009,(R Z7130 u71 71),Z3009,Z3009⟩⟩,⟨⟨Z621,Z4542,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5504,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6434,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3233,Z7268,Z3233,Z3233⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4775,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1762 u66 66),Z5766,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2431 112),Z6652,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3708,(R Z7490 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z1201,Z5106,Z1201,Z1201⟩,⟨Z1937,Z6076,Z1937,Z1937⟩,⟨(R u54 Z2750 54),Z6991,(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z4056,Z7596,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z320,Z4354,Z7829,Z320⟩,⟨(R u32 Z1426 32),Z5410,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2162,(R Z6349 u82 82),Z2162,Z2162⟩,⟨Z3066,(R Z7154 u71 71),Z3066,Z3066⟩⟩,⟨⟨(R Z665 u73 73),Z4610,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1582 32),Z5563,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2304,Z6504,Z2304,Z2304⟩,⟨Z3339,(R Z7410 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R Z1014 u4 4),(R Z4903 u127 127),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1824,Z5819,Z1824,Z1824⟩,⟨(R u112 Z2473 112),(R Z6888 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3826,(R Z7521 u82 82),Z3826,Z3826⟩⟩,⟨⟨(R u96 Z1241 96),Z5167,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1989,(R Z6126 u71 71),Z1989,Z1989⟩,⟨Z2823,Z7033,Z2823,Z2823⟩,⟨(R Z4118 u127 127),Z7616,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4190,Z7705,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1316,(R Z5221 u127 127),Z1316,Z1316⟩,⟨Z2030,(R Z6177 u82 82),Z2030,Z2030⟩,⟨Z2891,(R (R Z7085 u71 71) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z498,Z4434,Z498,Z498⟩,⟨(R u21 Z1484 21),Z5459,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2206,(R Z6379 u82 82),Z2206,Z2206⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7205 u82 82),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z720 u110 110),Z4714,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1648 96),Z5698,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2342 u110 110),Z6568,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3462,Z7445,Z3462,Z3462⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z4936 u127 127),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1865,(R Z5867 u127 127),Z1865,Z1865⟩,⟨Z2628,Z6942,Z2628,Z2628⟩,⟨Z3881,(R Z7544 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z262,Z4238,Z7739,Z262⟩,⟨Z1362,Z5264,Z1362,Z1362⟩,⟨(R u112 Z2070 112),Z6222,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2989,(R Z7104 u71 71),Z2989,Z2989⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4498,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1521 32),(R Z5487 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2233 75),Z6410,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u54 Z3176 54),Z7225,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4747,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5744,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z6613,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,Z7471,Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1163 21),Z5066,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1920,Z6042,Z1920,Z1920⟩,⟨Z2674,Z6963,Z2674,Z2674⟩,⟨Z4006,Z7580,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4310 u127 127),Z7783,(R Z295 u66 66)⟩,⟨(R u75 Z1403 75),(R Z5309 u127 127),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6315,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7136 u71 71),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4556,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1559 96),(R Z5508 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6438,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,Z7290,Z3264,Z3264⟩⟩,⟨⟨Z941,Z4800,Z941,Z941⟩,⟨(R u3 Z1772 3),(R Z5788 u127 127),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z2453 u127 127),Z6670,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3722,(R Z7494 u82 82),Z3722,Z3722⟩⟩,⟨⟨(R u32 Z1210 32),Z5122,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1954,Z6100,Z1954,Z1954⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7001,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,⟨Z4068,Z7602,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z377,Z4370,Z7838,Z377⟩,⟨(R u96 Z1440 96),Z5415,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,(R Z6357 u82 82),Z2170,Z2170⟩,⟨Z3077,(R Z7159 u71 71),Z3077,Z3077⟩⟩,⟨⟨(R Z670 u73 73),Z4634,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1603 96),(R Z5576 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z6520,Z2312,Z2312⟩,⟨Z3394,Z7415,Z3394,Z3394⟩⟩,⟨⟨(R u68 Z1023 68),Z4907,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1844 u4 4),Z5832,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2481 112),(R Z6894 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3830,(R Z7525 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u96 Z1247 96),Z5183,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1993,(R Z6134 u71 71),Z1993,Z1993⟩,⟨(R Z2836 u115 115),(R Z7044 u71 71),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z4130,Z7627,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4200,Z7711,(R u68 Z187 68)⟩,⟨Z1333,Z5231,Z1333,Z1333⟩,⟨(R u48 Z2039 48),Z6182,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R (R Z7089 u71 71) u82 82),Z2959,Z2959⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4450,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1499,Z5469,Z1499,Z1499⟩,⟨(R Z2214 u11 11),(R Z6387 u82 82),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3151,(R Z7209 u82 82),Z3151,Z3151⟩⟩,⟨⟨Z738,Z4722,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5712,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2346 u110 110),Z6574,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3467,Z7451,Z3467,Z3467⟩⟩,⟨⟨(R u54 Z1114 54),(R Z5053 u127 127),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z5871 u127 127),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2648,(R Z6949 u82 82),Z2648,Z2648⟩,⟨Z3885,(R Z7549 u82 82),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4254,Z7752,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1373,Z5272,Z1373,Z1373⟩,⟨(R u112 Z2076 112),(R Z6293 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u121 121),(R Z7119 u71 71),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4514,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1531 32),Z5495,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R Z3206 u118 118),Z7244,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4757,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z5749 u127 127),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2406 48),Z6628,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3620,Z7476,Z3620,Z3620⟩⟩,⟨⟨Z1181,Z5070,Z1181,Z1181⟩,⟨Z1925,Z6050,Z1925,Z1925⟩,⟨(R Z2678 u115 115),Z6969,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z4022,Z7586,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4326,Z7796,(R u3 Z305 3)⟩,⟨Z1408,Z5368,Z1408,Z1408⟩,⟨Z2140,Z6324,Z2140,Z2140⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7141 u71 71),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z647,Z4574,Z647,Z647⟩,⟨(R u32 Z1574 32),Z5537,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z6448,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7401 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z4806,Z967,Z967⟩,⟨Z1796,Z5803,Z1796,Z1796⟩,⟨(R u48 Z2460 48),Z6698,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3741,(R Z7499 u82 82),Z3741,Z3741⟩⟩,⟨⟨(R u32 Z1218 32),Z5141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6112 u71 71),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2796,Z7008,Z2796,Z2796⟩,⟨Z4080,Z7606,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4386,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1450 96),Z5423,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2177,(R Z6363 u82 82),Z2177,Z2177⟩,⟨Z3086,(R Z7188 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z678,Z4650,Z678,Z678⟩,⟨(R u32 Z1628 32),(R Z5583 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2318,Z6534,Z2318,Z2318⟩,⟨Z3432,Z7420,Z3432,Z3432⟩⟩,⟨⟨(R u68 Z1035 68),Z4912,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u68 Z1848 68),(R Z5836 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2485 112),(R Z6900 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3860,(R Z7530 u82 82),Z3860,Z3860⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5188,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2006,(R Z6140 u71 71),Z2006,Z2006⟩,⟨(R u54 Z2841 54),(R Z7069 u71 71),(R u54 Z2841 54),(R u54 Z2841 54)⟩,⟨Z4146,Z7631,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4212,Z7717,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1352,Z5247,Z1352,Z1352⟩,⟨(R u48 Z2047 48),Z6200,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7094 u71 71) u82 82),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z544 75),(R Z4466 u127 127),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1513 u85 85),Z5475,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u75 Z2225 75),(R Z6391 u82 82),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3155 u127 127),(R Z7214 u82 82),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R Z747 u11 11),Z4733,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1656 96),Z5727,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2352 48),Z6588,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3536,Z7455,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5058,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1900,Z5922,Z1900,Z1900⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6953 u82 82),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3978,(R Z7554 u82 82),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z281,Z4274,Z7765,Z281⟩,⟨Z1388,(R Z5291 u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6297,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2997 u121 121),(R Z7125 u71 71),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4530,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1535 32),Z5500,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z6422,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3225,Z7261,Z3225,Z3225⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4769,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5758,Z1755,Z1755⟩,⟨(R u48 Z2410 48),Z6642,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3658,Z7485,Z3658,Z3658⟩⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z5091,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨(R u113 Z2724 113),Z6984,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨(R Z4046 u127 127),Z7590,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨Z310,Z4338,Z7804,Z310⟩,⟨(R u32 Z1419 32),Z5386,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2146,Z6340,Z2146,Z2146⟩,⟨Z3054,(R Z7146 u71 71),Z3054,Z3054⟩⟩,⟨⟨Z654,Z4590,Z654,Z654⟩,⟨(R u32 Z1578 32),Z5555,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z6498,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,(R Z7405 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z989,Z4854,Z989,Z989⟩,⟨(R (R Z1817 u67 67) u115 115),Z5812,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z6710,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3761,(R Z7514 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u96 Z1232 96),Z5146,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1978,(R (R Z6116 u71 71) u82 82),Z1978,Z1978⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7014,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4090,Z7611,Z4090,Z4090⟩⟩⟩,⟨⟨⟨Z471,Z4402,Z471,Z471⟩,⟨(R u96 Z1457 96),Z5429,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2184 u110 110),(R Z6367 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3101,Z7193,Z3101,Z3101⟩⟩,⟨⟨Z695,(R Z4670 u127 127),Z695,Z695⟩,⟨(R u32 Z1637 32),Z5605,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2334,Z6541,Z2334,Z2334⟩,⟨Z3437,Z7435,Z3437,Z3437⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4917,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1853 68),(R Z5852 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2510 113),Z6909,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3864,(R Z7535 u82 82),Z3864,Z3864⟩⟩,⟨⟨(R Z1301 u73 73),Z5197,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2017,(R Z6155 u71 71),Z2017,Z2017⟩,⟨Z2865,(R Z7074 u71 71),Z2865,Z2865⟩,⟨Z4158,Z7693,Z4158,Z4158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4174,Z7702,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1309,Z5217,Z1309,Z1309⟩,⟨(R Z2027 u71 71),(R Z6164 u71 71),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R Z2887 u118 118),(R Z7081 u71 71),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4422,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1477 21),(R Z5453 u127 127),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2197,(R Z6375 u82 82),Z2197,Z2197⟩,⟨Z3109,Z7201,Z3109,Z3109⟩⟩,⟨⟨Z714,Z4702,Z714,Z714⟩,⟨(R u96 Z1645 96),(R Z5679 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2339,Z6560,Z2339,Z2339⟩,⟨Z3456,Z7442,Z3456,Z3456⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z4924,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u68 Z1859 68),Z5864,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2551 113),Z6933,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3878,(R Z7540 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u85 85),Z4228,Z7733,(R (R Z244 u71 71) u85 85)⟩,⟨(R Z1358 u82 82),Z5261,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u112 Z2064 112),Z6212,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R Z7100 u71 71),Z2985,Z2985⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4486,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1518 u85 85),(R Z5480 u127 127),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u75 Z2230 75),Z6405,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u54 Z3166 54),Z7220,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z766,Z4742,Z766,Z766⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2363 48),Z6604,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3596,Z7466,Z3596,Z3596⟩⟩,⟨⟨(R u21 Z1152 21),Z5063,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1911,(R Z6029 u71 71),Z1911,Z1911⟩,⟨Z2671,Z6960,Z2671,Z2671⟩,⟨Z3994,(R Z7565 u82 82),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z289,Z4298,Z7775,Z289⟩,⟨(R u75 Z1400 75),Z5305,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R Z2130 u121 121),Z6312,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3018,(R Z7131 u71 71),Z3018,Z3018⟩⟩,⟨⟨Z622,Z4546,Z622,Z622⟩,⟨(R u96 Z1556 96),(R Z5505 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6435,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,Z7274,Z3234,Z3234⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4779,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1763 u66 66),Z5779,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2432 112),Z6660,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3710,(R Z7491 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u32 Z1203 32),Z5107,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u54 Z1941 54),Z6080,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 Z2754 54),Z6993,(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z4062,Z7597,Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z353,Z4358,Z7830,Z353⟩,⟨(R u32 Z1430 32),(R Z5411 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,(R Z6350 u82 82),Z2164,Z2164⟩,⟨Z3073,(R Z7155 u71 71),Z3073,Z3073⟩⟩,⟨⟨(R Z666 u73 73),Z4614,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1599 96),Z5564,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2306,Z6506,Z2306,Z2306⟩,⟨Z3341,Z7412,Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u4 4),Z4904,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1826,Z5825,Z1826,Z1826⟩,⟨(R u112 Z2474 112),(R Z6890 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3827,(R Z7522 u82 82),Z3827,Z3827⟩⟩,⟨⟨(R u96 Z1242 96),Z5173,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1990,(R Z6127 u71 71),Z1990,Z1990⟩,⟨Z2829,(R (R Z7039 u71 71) u82 82),Z2829,Z2829⟩,⟨Z4122,Z7617,Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4194,Z7706,(R u68 Z184 68)⟩,⟨Z1317,Z5224,Z1317,Z1317⟩,⟨(R u48 Z2032 48),(R Z6178 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),(R (R Z7086 u71 71) u82 82),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z501,Z4438,Z501,Z501⟩,⟨Z1485,Z5462,Z1485,Z1485⟩,⟨Z2210,(R Z6380 u82 82),Z2210,Z2210⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7206 u82 82),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z721 u110 110),Z4716,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1649 96),Z5703,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2343 u110 110),Z6569,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3463,Z7446,Z3463,Z3463⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z4957,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1871,(R Z5868 u127 127),Z1871,Z1871⟩,⟨Z2645,Z6945,Z2645,Z2645⟩,⟨Z3882,(R Z7545 u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z263,Z4242,Z7741,Z263⟩,⟨Z1364,Z5265,Z1364,Z1364⟩,⟨(R u112 Z2071 112),Z6224,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2990,(R Z7105 u71 71),Z2990,Z2990⟩⟩,⟨⟨Z565,Z4502,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5491,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2234 75),Z6412,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3181,Z7226,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4751,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5745,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2403 48),Z6616,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3617,Z7472,Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1164 21),Z5067,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1922,(R Z6045 u82 82),Z1922,Z1922⟩,⟨(R Z2675 u115 115),Z6964,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z4010,Z7581,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4314,Z7791,(R Z296 u66 66)⟩,⟨Z1404,(R Z5312 u127 127),Z1404,Z1404⟩,⟨Z2136,Z6316,Z2136,Z2136⟩,⟨Z3035,(R Z7137 u71 71),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4558,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1560 96),Z5526,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z6440,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7291,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u3 Z942 3),Z4802,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u3 Z1774 3),Z5792,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2456 48),Z6672,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3733,(R Z7495 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u32 Z1212 32),Z5138,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,(R Z6102 u71 71),Z1957,Z1957⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7003,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,⟨Z4070,Z7603,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4374,Z7850,(R Z378 u4 4)⟩,⟨(R u96 Z1444 96),(R Z5417 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2171,(R Z6360 u82 82),Z2171,Z2171⟩,⟨Z3078,(R Z7167 u71 71),Z3078,Z3078⟩⟩,⟨⟨Z671,Z4638,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5577,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2313,Z6524,Z2313,Z2313⟩,⟨Z3395,Z7416,Z3395,Z3395⟩⟩,⟨⟨Z1024,Z4908,Z1024,Z1024⟩,⟨Z1845,Z5833,Z1845,Z1845⟩,⟨(R u112 Z2482 112),(R Z6897 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3831,(R Z7527 u82 82),Z3831,Z3831⟩⟩,⟨⟨Z1254,Z5184,Z1254,Z1254⟩,⟨Z1996,(R Z6136 u71 71),Z1996,Z1996⟩,⟨(R (R Z2838 u115 115) u127 127),(R Z7049 u71 71),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z4134,Z7628,Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4202,Z7712,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1340,(R Z5234 u127 127),Z1340,Z1340⟩,⟨(R u48 Z2041 48),Z6192,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R (R Z7091 u71 71) u82 82),Z2962,Z2962⟩⟩,⟨⟨(R Z508 u73 73),Z4454,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1502,Z5470,Z1502,Z1502⟩,⟨Z2217,(R Z6388 u82 82),Z2217,Z2217⟩,⟨(R (R Z3152 u121 121) u127 127),(R Z7211 u82 82),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z739,(R Z4726 u127 127),Z739,Z739⟩,⟨(R u96 Z1653 96),Z5715,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2349 48),Z6576,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3510,Z7452,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5055 u127 127),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5872 u127 127),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6950 u82 82),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3886,(R Z7550 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z275,Z4258,Z7753,Z275⟩,⟨Z1375,Z5277,Z1375,Z1375⟩,⟨Z2079,(R Z6294 u82 82),Z2079,Z2079⟩,⟨(R Z2994 u121 121),(R Z7120 u71 71),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z591 u4 4),Z4518,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1532 32),Z5496,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6418,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7257,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4760,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z5750,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z6632,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3652,Z7477,Z3652,Z3652⟩⟩,⟨⟨Z1192,Z5071,Z1192,Z1192⟩,⟨(R u54 Z1927 54),Z6058,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2679 u115 115),Z6970,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z4026,Z7587,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4330,Z7797,(R u3 Z307 3)⟩,⟨Z1413,Z5371,Z1413,Z1413⟩,⟨Z2141,Z6328,Z2141,Z2141⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z7142 u71 71),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z648,Z4578,Z648,Z648⟩,⟨(R u32 Z1575 32),Z5538,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z6494,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7402 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4808,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1812 u115 115),Z5807,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2461 48),Z6700,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3758,(R Z7500 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1219 32),Z5143,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6113 u71 71) u82 82),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2797,Z7009,Z2797,Z2797⟩,⟨Z4082,Z7608,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u68 Z398 68),Z4390,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1451 96),Z5426,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2178,(R Z6364 u82 82),Z2178,Z2178⟩,⟨Z3094,Z7189,Z3094,Z3094⟩⟩,⟨⟨Z679,Z4654,Z679,Z679⟩,⟨(R u32 Z1629 32),(R Z5585 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2319,Z6536,Z2319,Z2319⟩,⟨Z3433,Z7421,Z3433,Z3433⟩⟩,⟨⟨(R Z1037 u82 82),Z4913,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1850,(R Z5837 u127 127),Z1850,Z1850⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6903 u82 82),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3861,(R Z7531 u82 82),Z3861,Z3861⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5189 u127 127),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2009,(R Z6142 u71 71),Z2009,Z2009⟩,⟨(R u54 Z2843 54),(R Z7071 u71 71),(R u54 Z2843 54),(R u54 Z2843 54)⟩,⟨Z4148,Z7688,Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4214,Z7719,(R u68 (R Z192 u67 67) 68)⟩,⟨(R Z1354 u82 82),Z5253,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u48 Z2048 48),Z6202,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7096 u71 71),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z545 75),Z4470,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1514 u85 85),Z5476,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2226,(R Z6392 u82 82),Z2226,Z2226⟩,⟨(R Z3156 u121 121),Z7216,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z748,Z4734,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5728,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2359 48),Z6592,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3543,Z7457,Z3543,Z3543⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5059,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1901,Z5930,Z1901,Z1901⟩,⟨Z2665,(R Z6955 u82 82),Z2665,Z2665⟩,⟨Z3982,(R Z7556 u82 82),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z282,Z4278,Z7769,Z282⟩,⟨(R u75 Z1389 75),Z5293,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6298,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2999,(R Z7127 u71 71),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z601 75),Z4534,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1546 96),Z5501,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z6424,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3228,Z7262,Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4770,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5759,Z1759,Z1759⟩,⟨(R u48 Z2411 48),Z6644,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3680,Z7486,Z3680,Z3680⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5097,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u54 Z1932 54),Z6068,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6985,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z4050,Z7593,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4342,Z7813,(R u3 Z317 3)⟩,⟨(R u32 Z1420 32),Z5393,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2151,Z6344,Z2151,Z2151⟩,⟨Z3056,(R Z7148 u71 71),Z3056,Z3056⟩⟩,⟨⟨Z658,Z4594,Z658,Z658⟩,⟨(R u32 Z1579 32),Z5557,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z6499,Z2295,Z2295⟩,⟨Z3333,(R Z7407 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z993,Z4868,Z993,Z993⟩,⟨Z1818,(R Z5813 u127 127),Z1818,Z1818⟩,⟨(R u48 Z2467 48),Z6712,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3762,(R Z7515 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R u96 Z1235 96),(R Z5147 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1980,(R Z6118 u71 71),Z1980,Z1980⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7023,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4094,Z7612,Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z472,Z4406,Z472,Z472⟩,⟨(R u96 Z1458 96),(R Z5430 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2185 u110 110),(R Z6368 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3103,Z7195,Z3103,Z3103⟩⟩,⟨⟨Z697,Z4678,Z697,Z697⟩,⟨(R u32 Z1639 32),Z5643,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2335,Z6544,Z2335,Z2335⟩,⟨Z3439,Z7436,Z3439,Z3439⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z4920 u127 127),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1854 68),Z5853,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2517 113),Z6910,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3873,(R Z7536 u82 82),Z3873,Z3873⟩⟩,⟨⟨(R (R Z1304 u73 73) u121 121),Z5203,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨Z2020,(R Z6156 u71 71),Z2020,Z2020⟩,⟨Z2872,(R Z7075 u71 71),Z2872,Z2872⟩,⟨Z4162,Z7695,Z4162,Z4162⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4182,Z7703,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1312,Z5218,Z1312,Z1312⟩,⟨(R Z2028 u71 71),(R Z6168 u71 71),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2888 u118 118),(R (R Z7082 u71 71) u82 82),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4426,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1480 21),Z5455,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2201,(R Z6376 u82 82),Z2201,Z2201⟩,⟨Z3115,(R Z7202 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z718,(R Z4706 u127 127),Z718,Z718⟩,⟨(R u96 Z1646 96),Z5681,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,Z6562,Z2340,Z2340⟩,⟨Z3458,Z7443,Z3458,Z3458⟩⟩,⟨⟨(R u21 Z1100 21),Z4926,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u68 Z1860 68),(R Z5865 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2556 113),Z6935,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3879,(R Z7542 u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z247,Z4230,Z7734,Z247⟩,⟨(R Z1359 u82 82),Z5262,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2065 112),Z6220,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2986,(R Z7101 u71 71),Z2986,Z2986⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4490,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1519,Z5484,Z1519,Z1519⟩,⟨(R u75 Z2231 75),Z6408,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u54 Z3167 54),Z7223,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z774 u71 71),Z4743,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),Z6606,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3614,Z7467,Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1160 21),Z5064,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1912,(R Z6030 u71 71),Z1912,Z1912⟩,⟨Z2672,Z6961,Z2672,Z2672⟩,⟨Z3998,Z7578,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z293,Z4302,Z7780,Z293⟩,⟨Z1401,(R Z5306 u127 127),Z1401,Z1401⟩,⟨(R (R Z2133 u73 73) u121 121),Z6313,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7133 u71 71),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z628,(R Z4550 u127 127),Z628,Z628⟩,⟨(R u96 Z1557 96),Z5506,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6436,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3235,Z7288,Z3235,Z3235⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4780,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6664,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3716,(R Z7492 u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1206 32),Z5110,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u54 Z1943 54),Z6088,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z6999,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,⟨Z4064,Z7598,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R Z374 u4 4),Z4362,Z7832,(R Z374 u4 4)⟩,⟨(R u32 Z1431 32),Z5413,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2165,(R Z6351 u82 82),Z2165,Z2165⟩,⟨Z3074,(R Z7156 u71 71),Z3074,Z3074⟩⟩,⟨⟨(R Z667 u73 73),(R Z4618 u127 127),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1600 96),(R Z5565 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2307,Z6508,Z2307,Z2307⟩,⟨Z3392,Z7413,Z3392,Z3392⟩⟩,⟨⟨(R u68 Z1021 68),Z4905,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1840 u4 4),(R Z5827 u127 127),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2475 112),(R Z6891 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3828,(R Z7523 u82 82),Z3828,Z3828⟩⟩,⟨⟨(R u96 Z1244 96),Z5176,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1991,(R Z6130 u71 71),Z1991,Z1991⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z7040 u71 71),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z4124,Z7619,Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4196,Z7708,(R u68 Z185 68)⟩,⟨Z1321,Z5227,Z1321,Z1321⟩,⟨(R u48 Z2035 48),(R Z6180 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R (R Z7087 u71 71) u82 82),Z2946,Z2946⟩⟩,⟨⟨Z504,Z4442,Z504,Z504⟩,⟨(R u21 Z1486 21),Z5464,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2211 u11 11),(R Z6385 u82 82),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7207 u82 82),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4718 u127 127),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1650 96),(R Z5704 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2344 u110 110),Z6571,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3464,Z7447,Z3464,Z3464⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5007,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1873,Z5869,Z1873,Z1873⟩,⟨Z2646,(R Z6946 u82 82),Z2646,Z2646⟩,⟨Z3883,(R Z7546 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z267,Z4246,Z7747,Z267⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u112 Z2073 112),Z6226,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,(R Z7106 u71 71),Z2991,Z2991⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),(R Z4510 u127 127),(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1523 32),Z5492,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2235 75),Z6414,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3191,Z7239,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4753,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z5746 u127 127),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2404 48),Z6620,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3618,Z7473,Z3618,Z3618⟩⟩,⟨⟨Z1167,Z5068,Z1167,Z1167⟩,⟨Z1923,(R Z6046 u82 82),Z1923,Z1923⟩,⟨(R Z2676 u115 115),Z6967,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z4014,Z7584,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4318,Z7792,(R Z298 u66 66)⟩,⟨(R u75 Z1405 75),Z5321,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2138,Z6318,Z2138,Z2138⟩,⟨(R (R (R Z3046 u115 115) u121 121) u127 127),(R Z7138 u71 71),(R (R (R Z3046 u115 115) u121 121) u127 127),(R (R (R Z3046 u115 115) u121 121) u127 127)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4566,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1561 96),Z5529,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6442,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7398 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u3 Z953 3),Z4804,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u3 Z1783 3),Z5794,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2457 48),Z6692,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3735,(R Z7497 u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u32 Z1215 32),Z5139,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6110 u71 71),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2787,Z7005,Z2787,Z2787⟩,⟨Z4074,Z7604,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4378,Z7852,(R Z379 u4 4)⟩,⟨(R u96 Z1445 96),Z5420,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2172,(R Z6361 u82 82),Z2172,Z2172⟩,⟨Z3080,(R Z7168 u71 71),Z3080,Z3080⟩⟩,⟨⟨Z676,Z4642,Z676,Z676⟩,⟨(R u96 Z1606 96),Z5581,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2314,Z6528,Z2314,Z2314⟩,⟨Z3397,Z7417,Z3397,Z3397⟩⟩,⟨⟨(R u68 Z1025 68),Z4910,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1846,(R Z5834 u127 127),Z1846,Z1846⟩,⟨(R u112 Z2483 112),(R Z6898 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3832,(R Z7528 u82 82),Z3832,Z3832⟩⟩,⟨⟨Z1255,Z5185,Z1255,Z1255⟩,⟨Z2002,(R Z6137 u71 71),Z2002,Z2002⟩,⟨(R (R Z2839 u115 115) u127 127),(R Z7050 u71 71),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z4138,Z7629,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4206,Z7715,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨(R u48 Z2044 48),Z6193,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R Z7092 u71 71) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4458,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1508,(R Z5472 u127 127),Z1508,Z1508⟩,⟨(R u75 Z2219 75),(R Z6389 u82 82),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3153 u121 121) u127 127),(R Z7212 u82 82),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z740,(R Z4730 u127 127),Z740,Z740⟩,⟨(R u96 Z1654 96),(R Z5716 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2350 48),Z6580,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3514,Z7453,Z3514,Z3514⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z5056 u127 127),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5887,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6951 u82 82),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3974,(R Z7551 u82 82),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z276,Z4262,Z7755,Z276⟩,⟨Z1378,Z5287,Z1378,Z1378⟩,⟨Z2083,(R Z6295 u82 82),Z2083,Z2083⟩,⟨(R Z2995 u121 121),(R Z7121 u71 71),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4522,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1533 32),Z5497,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z6420,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7258,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4763,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1750,(R Z5751 u127 127),Z1750,Z1750⟩,⟨(R u48 Z2408 48),Z6640,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3654,Z7478,Z3654,Z3654⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z5072 u127 127),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z1929,Z6062,Z1929,Z1929⟩,⟨(R u113 Z2718 113),Z6982,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4034,Z7588,Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z308,Z4334,Z7800,Z308⟩,⟨(R u32 Z1414 32),(R Z5372 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,Z6334,Z2144,Z2144⟩,⟨(R (R (R Z3051 u115 115) u121 121) u127 127),(R Z7143 u71 71),(R (R (R Z3051 u115 115) u121 121) u127 127),(R (R (R Z3051 u115 115) u121 121) u127 127)⟩⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨(R u32 Z1576 32),Z5540,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z6496,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7403 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4811,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5809,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),Z6704,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3759,(R Z7512 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1221 32),Z5144,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6114 u71 71) u82 82),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2807,Z7012,Z2807,Z2807⟩,⟨Z4086,Z7609,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4394,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1452 96),Z5427,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2182,(R Z6365 u82 82),Z2182,Z2182⟩,⟨Z3099,Z7191,Z3099,Z3099⟩⟩,⟨⟨Z693,Z4662,Z693,Z693⟩,⟨(R u32 Z1630 32),(R Z5586 u127 127),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2332,Z6538,Z2332,Z2332⟩,⟨Z3434,Z7422,Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1044 21),Z4915,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u68 Z1851 68),Z5848,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2507 113),Z6906,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3862,(R Z7532 u82 82),Z3862,Z3862⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z5191 u127 127),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2014,(R Z6144 u71 71),Z2014,Z2014⟩,⟨(R u54 Z2852 54),(R Z7072 u71 71),(R u54 Z2852 54),(R u54 Z2852 54)⟩,⟨Z4150,Z7689,Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z4218,Z7721,(R u65 Z225 65)⟩,⟨(R Z1355 u82 82),Z5258,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u48 Z2050 48),Z6205,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7097 u71 71),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z548 75),Z4474,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1515,Z5477,Z1515,Z1515⟩,⟨Z2227,(R Z6396 u82 82),Z2227,Z2227⟩,⟨(R (R Z3157 u121 121) u127 127),Z7217,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨(R Z749 u11 11),Z4736,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),(R Z5731 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2360 48),Z6596,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3564,Z7458,Z3564,Z3564⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5060,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1905,Z5938,Z1905,Z1905⟩,⟨Z2668,(R Z6956 u82 82),Z2668,Z2668⟩,⟨Z3984,(R Z7561 u82 82),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z283,Z4282,Z7770,Z283⟩,⟨(R u75 Z1394 75),Z5298,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6300,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3005,(R Z7128 u71 71),Z3005,Z3005⟩⟩,⟨⟨(R u68 Z605 68),Z4536,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1547 96),(R Z5502 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z6428,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3229,Z7264,Z3229,Z3229⟩⟩,⟨⟨Z894,Z4771,Z894,Z894⟩,⟨(R Z1760 u66 66),Z5764,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2428 112),Z6646,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3684,Z7487,Z3684,Z3684⟩⟩,⟨⟨(R Z1199 u71 71),(R Z5101 u127 127),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u54 Z1934 54),Z6072,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2748 54),Z6988,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z4052,Z7594,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4346,Z7817,(R u3 Z318 3)⟩,⟨(R u32 Z1424 32),Z5394,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2156,Z6346,Z2156,Z2156⟩,⟨Z3060,(R Z7151 u71 71),Z3060,Z3060⟩⟩,⟨⟨Z659,Z4598,Z659,Z659⟩,⟨(R u32 Z1580 32),Z5561,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2300,Z6500,Z2300,Z2300⟩,⟨Z3335,(R Z7408 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z1002,Z4899,Z1002,Z1002⟩,⟨Z1820,Z5814,Z1820,Z1820⟩,⟨(R u48 Z2469 48),(R Z6886 u71 71),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3763,(R Z7516 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R u96 Z1236 96),Z5158,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1981,(R Z6119 u71 71),Z1981,Z1981⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7025,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4098,Z7614,Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z475,Z4410,Z475,Z475⟩,⟨Z1466,Z5441,Z1466,Z1466⟩,⟨(R Z2188 u110 110),(R Z6372 u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3104,Z7196,Z3104,Z3104⟩⟩,⟨⟨Z702,Z4682,Z702,Z702⟩,⟨(R u32 Z1642 32),(R Z5649 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2336,Z6548,Z2336,Z2336⟩,⟨Z3451,Z7437,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4921,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1856,(R Z5859 u127 127),Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z6913,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3874,(R Z7537 u82 82),Z3874,Z3874⟩⟩,⟨⟨(R (R Z1305 u73 73) u121 121),Z5208,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨Z2024,(R Z6159 u71 71),Z2024,Z2024⟩,⟨Z2873,(R Z7076 u71 71),Z2873,Z2873⟩,⟨Z4166,Z7697,Z4166,Z4166⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35990 ok35990)
