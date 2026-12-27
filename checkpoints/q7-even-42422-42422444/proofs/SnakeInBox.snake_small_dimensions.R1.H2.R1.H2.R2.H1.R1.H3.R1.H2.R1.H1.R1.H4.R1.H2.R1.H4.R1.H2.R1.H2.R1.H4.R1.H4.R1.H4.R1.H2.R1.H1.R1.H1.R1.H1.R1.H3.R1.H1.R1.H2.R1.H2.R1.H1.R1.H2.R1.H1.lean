import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31029 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 756688307798474776) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 9150512897748741242926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893189774) (lf 1125988427595989014) (lf 13893189774) (lf 13893189774)) (node (lf 69826975031351) (lf 1125976880844423180) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87420906365063) (lf 83571340345368) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508503) (lf 963872582355566650) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1157559257807093828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800639) (lf 882790193923571732) (lf 8523800639) (lf 8523800639))) (node (node (lf 1269787) (lf 8043555122140730982430) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 119855224062042) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 1044913185854963720) (lf 14832853197) (lf 14832853197)) (node (lf 3424597) (lf 747680006213517334) (lf 3424597) (lf 3424597))) (node (node (lf 8191210140627843104910) (lf 918826691416653864) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259986953) (lf 1107974028415385612) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129196200) (lf 135247849635848) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 7526983229984559317008) (lf 8707809048879858073636) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 565285) (lf 9150368770466037219352) (lf 565285) (lf 565285)) (node (lf 385039) (lf 1116988373556199470) (lf 385039) (lf 385039)) (node (lf 6040485971) (lf 1157554856941944858) (lf 6040485971) (lf 6040485971)) (node (lf 2039929) (lf 1107963581577723918) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898505) (lf 9150296715071022415900) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577388711) (lf 927851482857455688) (lf 16577388711) (lf 16577388711)) (node (lf 14564384921) (lf 141304022384710) (lf 14564384921) (lf 14564384921)) (node (lf 3440913) (lf 1107975676205760532) (lf 3440913) (lf 3440913))) (node (node (lf 120409073885339) (lf 7527109338470707314718) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 88520215609352) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 738672804676943880) (lf 14967070879) (lf 14967070879)) (node (lf 3408249) (lf 9002920917566147346454) (lf 3408249) (lf 3408249))) (node (node (lf 11544101029) (lf 783720901484331052) (lf 11544101029) (lf 11544101029)) (node (lf 6040436811) (lf 141296774201358) (lf 6040436811) (lf 6040436811)) (node (lf 15906717900) (lf 7748272099076415275020) (lf 15906717900) (lf 15906717900)) (node (lf 819734305474789392) (lf 8560235097389424853030) (lf 819734305474789392) (lf 819734305474789392)))) (node (node (node (lf 10403045515) (lf 9150404799263056248856) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 900819989488533558) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 90168611094564) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827377979483) (lf 7748380186566983991310) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 8043591149838238384156) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 963882477960216652) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 1157559260223012968) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473695) (lf 1126007667169984532) (lf 3473695) (lf 3473695))) (node (node (lf 51129237020685) (lf 8043735266125826129950) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105535) (lf 141300800765960) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 1098962979258581000) (lf 1826977) (lf 1826977)) (node (lf 3539327) (lf 9002749782979330211866) (lf 3539327) (lf 3539327))) (node (node (lf 819750800968704134) (lf 963864885774172204) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59928551710789) (lf 84671052595220) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695729) (lf 6124994649384040972300) (lf 62129722695729) (lf 62129722695729)) (node (lf 6420169582758764707864) (lf 9076743947946906239044) (lf 6420169582758764707864) (lf 6420169582758764707864)))) (node (node (node (lf 112710479126669) (lf 900803496814116888) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 1116992771602710582) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 945847192018108454) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 8707908115977032499214) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 7895918115861830975622) (lf 981870488190664732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325083) (lf 113258020077646) (lf 12819325083) (lf 12819325083)) (node (lf 8191345281055680184474) (lf 747674506507681800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3359035) (lf 1126015363751493652) (lf 3359035) (lf 3359035))) (node (node (lf 52228882915343) (lf 9150368779262130241576) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 725164211797442572) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 1098969576328445960) (lf 16577781927) (lf 16577781927)) (node (lf 13087244400) (lf 9003056027753991962650) (lf 13087244400) (lf 13087244400))) (node (node (lf 128105521160357) (lf 7600896323561772761134) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472097464516) (lf 135250735710228) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727329169461) (lf 7231871351402665394188) (lf 68727329169461) (lf 68727329169461)) (node (lf 8043492068447412797464) (lf 1108013059601662022) (lf 8043492068447412797464) (lf 8043492068447412797464))))) (node (node (node (node (lf 1597579) (lf 6420241640352802766872) (lf 1597579) (lf 1597579)) (node (lf 130304812884109) (lf 954858786836348974) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965263) (lf 1157516374034399258) (lf 7583965263) (lf 7583965263)) (node (lf 69277219209270) (lf 9076743917160580661260) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 96217938911367) (lf 6346391615862070296604) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 981886981670387770) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 111061479538758) (lf 1777753) (lf 1777753)) (node (lf 1056893) (lf 1044919782924828692) (lf 1056893) (lf 1056893))) (node (node (lf 50031738740763) (lf 7600842271570151194654) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 136347764326512) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 82464848642056) (lf 14832738461) (lf 14832738461)) (node (lf 3440993) (lf 7453367393773962166294) (lf 3440993) (lf 3440993))) (node (node (lf 270365) (lf 963862686750916648) (lf 270365) (lf 270365)) (node (lf 99135754527527676485877768) (lf 141296773791758) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250187) (lf 1107996566926999560) (lf 16846250187) (lf 16846250187)) (node (lf 6420241635954756255760) (lf 9076843009546522525732) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 91269532598407) (lf 7379508360984463310872) (lf 91269532598407) (lf 91269532598407)) (node (lf 104465350049934) (lf 7527172400960118521908) (lf 104465350049934) (lf 104465350049934)) (node (lf 133605361361107) (lf 1157560354500165658) (lf 133605361361107) (lf 133605361361107)) (node (lf 113643749955258445950812216) (lf 9002686725987477143566) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072136) (lf 7379454319987958022172) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 963880279742267464) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 1157554860163170378) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 945847186716147732) (lf 3408153) (lf 3408153))) (node (node (lf 120409073868939) (lf 837756399626174494) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819226783) (lf 88520752545800) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 909809593067159560) (lf 778333) (lf 778333)) (node (lf 3506553) (lf 9076843001849941131286) (lf 3506553) (lf 3506553))) (node (node (lf 29689901285415) (lf 7527109346167288709164) (lf 29689901285415) (lf 29689901285415)) (node (lf 129207314784459) (lf 1157540562485264398) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906472108) (lf 693631310173995020) (lf 15906472108) (lf 15906472108)) (node (lf 7600959357463881646096) (lf 1044942872669372484) (lf 7600959357463881646096) (lf 7600959357463881646096)))) (node (node (node (lf 1155085) (lf 7600896311467144855576) (lf 1155085) (lf 1155085)) (node (lf 12550840467) (lf 927841587252805686) (lf 12550840467) (lf 12550840467)) (node (lf 119311307530437) (lf 1157552658589745188) (lf 119311307530437) (lf 119311307530437)) (node (lf 69277555056730) (lf 8560172033800502018062) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1237015) (lf 8043618171436002656284) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1117004865827897420) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139091) (lf 1157559260491448428) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424553) (lf 129749620408340) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 981871588507598878) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 141303082745864) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 90164651393032) (lf 2105561) (lf 2105561)) (node (lf 878301993096364056) (lf 882790194058133530) (lf 878301993096364056) (lf 878301993096364056))) (node (node (lf 1035927981531652230) (lf 1116987273641852972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 91270269943828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 9224047653772882788364) (lf 16443662547) (lf 16443662547)) (node (lf 8043483061248158040088) (lf 9076861041537218084932) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 918820095555379338) (lf 8043708241229526974488) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11363716799950966136868) (lf 900822188511789114) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232641470487) (lf 1157559255793827878) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727329366109) (lf 738672804676943892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7896026205551422750854) (lf 1116978477548830748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 9150548947436481200212) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 945832893064773640) (lf 1810525) (lf 1810525)) (node (lf 3473729) (lf 6051225692985136201750) (lf 3473729) (lf 3473729))) (node (node (lf 52231030431767) (lf 7379517376979811090472) (lf 52231030431767) (lf 52231030431767)) (node (lf 116561655931074) (lf 747686058225090572) (lf 116561655931074) (lf 116561655931074)) (node (lf 66528037642281) (lf 909834881834975240) (lf 66528037642281) (lf 66528037642281)) (node (lf 6420151563962208682000) (lf 7748380198661611896868) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 3959808045) (lf 837765196524503086) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 725164212468531222) (lf 1695823) (lf 1695823)) (node (lf 68177573347380) (lf 8707610877302113878028) (lf 68177573347380) (lf 68177573347380)) (node (lf 711652312464211992) (lf 1126035154961088582) (lf 711652312464211992) (lf 711652312464211992))))) (node (node (node (node (lf 172041) (lf 6715398552731947221016) (lf 172041) (lf 172041)) (node (lf 129754989961356) (lf 963865986225324078) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436448785) (lf 141297579507738) (lf 5436448785) (lf 5436448785)) (node (lf 135805995245751) (lf 738668406630416398) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7600770206283894702214) (lf 6862900449926877265948) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639127) (lf 102263038017594) (lf 12416639127) (lf 12416639127)) (node (lf 8120901717) (lf 127550328717345) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 1125984577425457172) (lf 3416479) (lf 3416479))) (node (node (lf 87421711769747) (lf 783713205037154334) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 88521021857818) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 107756703088648) (lf 8523604059) (lf 8523604059)) (node (lf 3539297) (lf 9224254824853300346902) (lf 3539297) (lf 3539297))) (node (node (lf 1319069) (lf 92367433367592) (lf 1319069) (lf 1319069)) (node (lf 14497161412) (lf 1157509776159227918) (lf 14497161412) (lf 14497161412)) (node (lf 68727060930605) (lf 1108000964973576200) (lf 68727060930605) (lf 68727060930605)) (node (lf 6715398548333900709904) (lf 9224480012531250675748) (lf 6715398548333900709904) (lf 6715398548333900709904)))) (node (node (node (lf 2751668233) (lf 8043591147639215128600) (lf 2751668233) (lf 2751668233)) (node (lf 104465350049934) (lf 963869284760207412) (lf 104465350049934) (lf 104465350049934)) (node (lf 8929206032956583854226) (lf 747687708901818404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554745) (lf 8559982882616152113166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10738606220) (lf 774704906136551452) (lf 10738606220) (lf 10738606220)) (node (lf 3825655833) (lf 1117002667073142856) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 1044950573076250706) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 1125991174495322132) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539944263818) (lf 7600959365160463040542) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516145) (lf 141298250317832) (lf 516145) (lf 516145)) (node (lf 1056861) (lf 1107967979624251400) (lf 1056861) (lf 1056861)) (node (lf 3416479) (lf 9076897045045469675542) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 837764097147093036) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768011) (lf 1157554856136638478) (lf 129207314768011) (lf 129207314768011)) (node (lf 8523472943) (lf 76970511728652) (lf 8523472943) (lf 8523472943)) (node (lf 918813497277120528) (lf 1126007667170000964) (lf 918813497277120528) (lf 918813497277120528)))) (node (node (node (lf 42334217707533) (lf 837753101896597528) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308986039) (lf 963870384137617462) (lf 16308986039) (lf 16308986039)) (node (lf 134704738771141) (lf 1125990077601628196) (lf 134704738771141) (lf 134704738771141)) (node (lf 138004481663163) (lf 1098956382189174798) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 47832447049751) (lf 837755301054070812) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622809) (lf 963883577471844430) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 1157560360539963508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 945866977925742612) (lf 3391789) (lf 3391789))) (node (node (lf 990895282853224602) (lf 86869875228702) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1614019) (lf 137449758998536) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1098968476816801800) (lf 1990887) (lf 1990887)) (node (lf 878304192522305566) (lf 9076680874462378754074) (lf 878304192522305566) (lf 878304192522305566))) (node (node (lf 57727112241161) (lf 7600869301964008489006) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 10805100564) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023667) (lf 7748326142271943819276) (lf 2023667) (lf 2023667)) (node (lf 6641539518842936737816) (lf 945866977925742662) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 1171471) (lf 7896161310237346398232) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 7896134307331279798330) (lf 16443187381) (lf 16443187381)) (node (lf 65427317907479) (lf 107756837699617) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792889672658288700) (lf 909809593067159572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210772) (lf 6641584558137745408030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 981902374027870294) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 78066667864072) (lf 6241869853) (lf 6241869853)) (node (lf 3424585) (lf 9224065673668950442006) (lf 3424585) (lf 3424585))) (node (node (lf 86441664369572614550765582) (lf 837761898123837480) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47284235075655) (lf 88520081850380) (lf 47284235075655) (lf 47284235075655)) (node (lf 65978214719528) (lf 1098986069003108360) (lf 65978214719528) (lf 65978214719528)) (node (lf 6862891436130552741904) (lf 9076680879959936892964) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 475180) (lf 9150485876150976970798) (lf 475180) (lf 475180)) (node (lf 6375989323) (lf 909815645481811990) (lf 6375989323) (lf 6375989323)) (node (lf 136355885498548) (lf 9076680866765797359628) (lf 136355885498548) (lf 136355885498548)) (lf 6715371531134182948888)))) (node (node (node (node (lf 303117) (lf 7600842268271616311320) (lf 303117) (lf 303117)) (node (lf 4228243495) (lf 1116988373153480750) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 945844442769276954) (lf 1728595) (lf 1728595)) (node (lf 1117028513516011702) (lf 909805195020632078) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7600842271574514024582) (lf 7822131141761518780444) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 918844283468480584) (lf 12819292327) (lf 12819292327)) (node (lf 8120901657) (lf 141303082745926) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 909817289648668692) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 7896026205547059920926) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 141303082745889) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 127550328307720) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 1098960780235685910) (lf 3482023) (lf 3482023))) (node (node (lf 3020234789) (lf 7527055302971760164908) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 1157516373229092878) (lf 1663051) (lf 1663051)) (node (lf 68177238007852) (lf 6124958620587021942796) (lf 68177238007852) (lf 68177238007852)) (node (lf 7822203192758487072784) (lf 8707745999584586399782) (lf 7822203192758487072784) (lf 7822203192758487072784)))) (node (node (node (lf 40134926082057) (lf 7600878297068635340824) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 98964503134260) (lf 3288702993) (lf 3288702993)) (node (lf 64327672045651) (lf 882795697723179044) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812229816) (lf 7748371179367729233934) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269907) (lf 7895990175650529263644) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 927853680941187148) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195859) (lf 1108000967859552338) (lf 67626341195859) (lf 67626341195859)) (node (lf 3490077) (lf 1044942872669356052) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 8043708244528061857822) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 141300398063624) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 84667093172232) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539325) (lf 7231862351899992031258) (lf 3539325) (lf 3539325))) (node (node (lf 127005875314855) (lf 918828889500385324) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058123378647646346) (lf 88520752545812) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8456355886) (lf 1062926485121302540) (lf 8456355886) (lf 8456355886)) (node (lf 79173293834256) (lf 9224281871739832057924) (lf 79173293834256) (lf 79173293834256)))) (node (node (node (lf 95118293049483) (lf 8043681219631762702360) (lf 95118293049483) (lf 95118293049483)) (node (lf 133053390700724) (lf 981884782781349942) (lf 133053390700724) (lf 133053390700724)) (node (lf 1098999269854716114) (lf 91270270205990) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138004414546106) (lf 8560235084195285319694) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 118209782161559) (lf 918820094346887196) (lf 118209782161559) (lf 118209782161559)) (node (lf 8254873627) (lf 981897975981359182) (lf 8254873627) (lf 8254873627)) (node (lf 120410684874907) (lf 639588113840177160) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391797) (lf 1044950569250865172) (lf 3391797) (lf 3391797))) (node (node (lf 17044242358287) (lf 7600842277067709333544) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 88520081440780) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 91264163037192) (lf 1990851) (lf 1990851)) (node (lf 112163273293900) (lf 1044919782925189146) (lf 112163273293900) (lf 112163273293900))) (node (node (lf 89464347826477860678565896) (lf 7896026214343152943150) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130305886871693) (lf 115454224113684) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 7231862344203410636812) (lf 2007157) (lf 2007157)) (node (lf 7526983234382605828120) (lf 1107996566926999622) (lf 7526983234382605828120) (lf 7526983234382605828120)))) (node (node (node (lf 43433863667727) (lf 981868289972715544) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 927843786276061242) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 1157536168062566468) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243728959) (lf 1107967979624251412) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 118757994471574) (lf 7895963155152276619294) (lf 118757994471574) (lf 118757994471574)) (node (lf 8389107757) (lf 1117010363788755030) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 882783596853706760) (lf 8389369933) (lf 8389369933)) (node (lf 3391821) (lf 7748371183765775745046) (lf 3391821) (lf 3391821))) (node (node (lf 105014031999119) (lf 7896107275837910876200) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 1157540562351046668) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 115454224416776) (lf 136904835670185) (lf 136904835670185)) (node (lf 702640715162943504) (lf 7748542328248197529636) (lf 702640715162943504) (lf 702640715162943504))) (node (node (lf 3020201997) (lf 7822347324439237607470) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 1157552657650221078) (lf 6375989263) (lf 6375989263)) (node (lf 2023543) (lf 1044912086343794700) (lf 2023543) (lf 2023543)) (lf 7600815246673852039192))))) (node (node (node (node (node (lf 1204359) (lf 9150341748868272947224) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 927837189072076846) (lf 103915460010125) (lf 103915460010125)) (node (lf 122059683872910) (lf 1157562553255018518) (lf 122059683872910) (lf 122059683872910)) (node (lf 69277286588502) (lf 8560235083095773691916) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 96216999387271) (lf 1116976278928293912) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638307581975) (lf 963872583295090746) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 1107993271278157892) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457138711704186634616894) (lf 84667093172244) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 6715398556030482104350) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 1117012562677792858) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 1098956382188716040) (lf 14832853149) (lf 14832853149)) (node (lf 3359067) (lf 7748380190965030502422) (lf 3359067) (lf 3359067))) (node (node (lf 8191210140627843072142) (lf 7896134297435675148328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 1157560353560641548) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355079848104) (lf 945866977925742600) (lf 136355079848104) (lf 136355079848104)) (node (lf 7895918111459421437968) (lf 9002956954059747770404) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 10134610055) (lf 783709906368053272) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 95665968349230) (lf 3154436111) (lf 3154436111)) (node (lf 6040502355) (lf 1098966830100152346) (lf 6040502355) (lf 6040502355)) (node (lf 66528440393833) (lf 675618014128947214) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361882121) (lf 711654511353249820) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388695) (lf 8043744296414825070664) (lf 16577388695) (lf 16577388695)) (node (lf 14564368585) (lf 1157540566511796298) (lf 14564368585) (lf 14564368585)) (node (lf 3457297) (lf 882796790993436692) (lf 3457297) (lf 3457297))) (node (node (lf 102815008776339) (lf 7822257243650597011486) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 141296773742600) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 747680004065902600) (lf 14967038159) (lf 14967038159)) (node (lf 3424633) (lf 9076707893861119770646) (lf 3424633) (lf 3424633))) (node (node (lf 12080971941) (lf 783720901618548780) (lf 12080971941) (lf 12080971941)) (node (lf 120410416455883) (lf 909815644944941070) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906717868) (lf 8559928838321111941132) (lf 15906717868) (lf 15906717868)) (node (lf 8043618164838932889616) (lf 9076861025044543668262) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 13624270987) (lf 819738703387082776) (lf 13624270987) (lf 13624270987)) (node (lf 12550856885) (lf 918834387998048310) (lf 12550856885) (lf 12550856885)) (node (lf 102762089264516544363790356) (lf 141298250596388) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827377979451) (lf 882783596988366862) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 6863008536317934354460) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 981896876469731404) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 1157560359734657128) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490079) (lf 111055641034772) (lf 3490079) (lf 3490079))) (node (node (lf 85835946946058649289785356) (lf 8043744273325080887326) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 141301337702408) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 1107970178647539720) (lf 1810649) (lf 1810649)) (node (lf 878288798956634136) (lf 9076536759274302636058) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 1035927981531660455) (lf 981879284283686956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 42336231399437) (lf 141297579147284) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279994892218925104) (lf 675616914617319436) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 6862891440528599253016) (lf 9224317900536851087428) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 112711552868493) (lf 918817895323631640) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661720085) (lf 100064014860342) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254355) (lf 1157540564095877158) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084797) (lf 9224416950041839468558) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7896026205551489900690) (lf 9150566931048665137180) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845889723) (lf 113258154295374) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675162) (lf 882782497342062600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375425) (lf 1108015258624950292) (lf 3375425) (lf 3375425))) (node (node (lf 52231030431771) (lf 783718702461075496) (lf 52231030431771) (lf 52231030431771)) (node (lf 954875284611965122) (lf 1157509776025010188) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135255501365414) (lf 1107976775717404680) (lf 135255501365414) (lf 135255501365414)) (node (lf 13087260784) (lf 9076861018447473901594) (lf 13087260784) (lf 13087260784))) (node (node (lf 101166412513444) (lf 8043618181331607306286) (lf 101166412513444) (lf 101166412513444)) (node (lf 990904631520952460) (lf 141303753916436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68177774944340) (lf 747674508655378444) (lf 68177774944340) (lf 68177774944340)) (node (lf 711652311524687896) (lf 1099008059235991622) (lf 711652311524687896) (lf 711652311524687896))))) (node (node (node (node (lf 1597587) (lf 7379472332187444281368) (lf 1597587) (lf 1597587)) (node (lf 103365704188044) (lf 954858786970566702) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436465169) (lf 1157532866709061658) (lf 5436465169) (lf 5436465169)) (node (lf 136905775538391) (lf 9076861010750892507148) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113810124955783) (lf 6420178592157042720796) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437260579666835849238) (lf 981886981804605498) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401685) (lf 141300800766022) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 1062934181702746132) (lf 1056889) (lf 1056889))) (node (node (lf 31887850700827) (lf 7895990176750040891422) (lf 31887850700827) (lf 31887850700827)) (node (lf 4228341815) (lf 136347898544240) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 84664140333064) (lf 1826911) (lf 1826911)) (node (lf 3473761) (lf 7748515298953851863062) (lf 3473761) (lf 3473761))) (node (node (lf 270361) (lf 9150548923247225389096) (lf 270361) (lf 270361)) (node (lf 99135754527527676485861384) (lf 725162012908371982) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 137454793089226) (lf 1126010965704917000) (lf 137454793089226) (lf 137454793089226)) (node (lf 7600833256674315042832) (lf 9224416962136467374116) (lf 7600833256674315042832) (lf 7600833256674315042832)))) (node (node (node (lf 1677860873) (lf 7527082313574408159256) (lf 1677860873) (lf 1677860873)) (node (lf 12752117926) (lf 918833288486420532) (lf 12752117926) (lf 12752117926)) (node (lf 133605361377491) (lf 1125988427864424474) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 9076473702282449567758) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849055752) (lf 8043537106642709839900) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 963880279876485192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 1157559258209747018) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 1062940778772611092) (lf 3424537) (lf 3424537))) (node (node (lf 6862900449933387776138) (lf 9150422816960100646942) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 141297310679048) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 778329) (lf 945838390622994440) (lf 778329) (lf 778329)) (node (lf 3539321) (lf 9224416954439885979670) (lf 3539321) (lf 3539321))) (node (node (lf 3087335463) (lf 7600896322462261133356) (lf 3087335463) (lf 3087335463)) (node (lf 120410282221707) (lf 1044923633766301710) (lf 120410282221707) (lf 120410282221707)) (node (lf 8523751503) (lf 738667307118788620) (lf 8523751503) (lf 8523751503)) (node (lf 7600977371862391160848) (lf 1062957271447289924) (lf 7600977371862391160848) (lf 7600977371862391160848)))) (node (node (node (lf 1946296333) (lf 7896044216647034552344) (lf 1946296333) (lf 1946296333)) (node (lf 16308986037) (lf 7896161326730020814902) (lf 16308986037) (lf 16308986037)) (node (lf 134704738771155) (lf 1157554857613033508) (lf 134704738771155) (lf 134704738771155)) (node (lf 69277555056698) (lf 9076680867865308987406) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 30238650343447) (lf 837755300114546716) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 112158642667596) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 1157560360003092588) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506473) (lf 134148203790356) (lf 3506473) (lf 3506473))) (node (node (lf 85837127663781805736230924) (lf 981871588641816606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 141303619682312) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 909817289648668680) (lf 1777825) (lf 1777825)) (node (lf 900827138058944536) (lf 7453367395972985421850) (lf 900827138058944536) (lf 900827138058944536))) (node (node (lf 1384489) (lf 94566322405420) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 141298384551956) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007283) (lf 6051225687487578062860) (lf 2007283) (lf 2007283)) (node (lf 6198817661073102192664) (lf 9224434994127162933316) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 918828891648401546) (lf 9150512885654113337368) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11363716799950764670996) (lf 8043699252721969889338) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426781003847) (lf 1107976778603741222) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 747680004065902612) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13745439023113) (lf 85770229383196) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124085) (lf 116556554960980) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 1044912086343319560) (lf 6241869909) (lf 6241869909)) (node (lf 3506497) (lf 693636810684973078) (lf 3506497) (lf 3506497))) (node (node (lf 86441664234464075638292494) (lf 819747499614322728) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 116561924366530) (lf 1157516373094875148) (lf 116561924366530) (lf 116561924366530)) (node (lf 62129453998121) (lf 945863679390810120) (lf 62129453998121) (lf 62129453998121)) (node (lf 7895891089861657165840) (lf 882795691616272420) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 3892690988) (lf 837765196658720814) (lf 3892690988) (lf 3892690988)) (node (lf 5436465227) (lf 1157509776696098838) (lf 5436465227) (lf 5436465227)) (node (lf 136905641320629) (lf 882782497476739084) (lf 136905641320629) (lf 136905641320629)) (node (lf 6346436649659320827928) (lf 9076843030437243453514) (lf 6346436649659320827928) (lf 6346436649659320827928))))) (node (node (node (node (lf 303113) (lf 6862972505321892069400) (lf 303113) (lf 303113)) (node (lf 1062952877763625100) (lf 981880383795314734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965257) (lf 909815645750247450) (lf 7583965257) (lf 7583965257)) (node (lf 135805189939383) (lf 747675606019375118) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7600842263877932630150) (lf 7379409283991684235292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577405111) (lf 1116994970625966138) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 127554154201158) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 747687700647411732) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769739) (lf 6862999530218191224862) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309039) (lf 141300398063649) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 4697784328) (lf 6376087583) (lf 6376087583)) (node (lf 3408241) (lf 909809593067552790) (lf 3408241) (lf 3408241))) (node (node (lf 1319065) (lf 1116985075021316136) (lf 1319065) (lf 1319065)) (node (lf 15570903236) (lf 738678859104550926) (lf 15570903236) (lf 15570903236)) (node (lf 62129722466349) (lf 1126015363751493640) (lf 62129722466349) (lf 62129722466349)) (node (lf 7379481334988652527632) (lf 882796791127900198) (lf 7379481334988652527632) (lf 7379481334988652527632)))) (node (node (node (lf 22541666230281) (lf 6863008534118911098904) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719405) (lf 981883682330198068) (lf 3288719405) (lf 3288719405)) (node (lf 8929206034056095482002) (lf 747687706754334756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456473) (lf 9002704740385986658318) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 774704906270769180) (lf 10403111059) (lf 10403111059)) (node (lf 8120639543) (lf 1117002667207360584) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 1157552661676752978) (lf 51133398278219) (lf 51133398278219)) (node (lf 3391773) (lf 107756837699604) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 8043681222930297585694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499761) (lf 91270269943816) (lf 499761) (lf 499761)) (node (lf 729169) (lf 738675003700232200) (lf 729169) (lf 729169)) (node (lf 3441021) (lf 9224470997635414523926) (lf 3441021) (lf 3441021))) (node (node (lf 96218610196615) (lf 7527172396562072010796) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478226456770) (lf 1157559254183215118) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8456634446) (lf 909804095509004300) (lf 8456634446) (lf 8456634446)) (node (lf 7896134284241535614992) (lf 7748542345840383574084) (lf 7896134284241535614992) (lf 7896134284241535614992)))) (node (node (node (lf 42334217805837) (lf 7600959361861928157208) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953235) (lf 963870384271835190) (lf 16308953235) (lf 16308953235)) (node (lf 134705007206597) (lf 1157562554194542628) (lf 134705007206597) (lf 134705007206597)) (node (lf 138004951548122) (lf 1107963581578133518) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 29688827412503) (lf 7600959364060951412764) (lf 29688827412503) (lf 29688827412503)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 138003676356811) (lf 1157562559563251828) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440941) (lf 1044946171204288532) (lf 3440941) (lf 3440941))) (node (node (lf 8117414157133615939724) (lf 86869875327006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 141304022384648) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1107975676205760520) (lf 1892547) (lf 1892547)) (node (lf 107214598553654) (lf 9224254827052323602458) (lf 107214598553654) (lf 107214598553654))) (node (node (lf 57728185999369) (lf 7822230230848925761582) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871749) (lf 17247551508) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315731) (lf 8559982881516640485388) (lf 16846315731) (lf 16846315731)) (node (lf 6715326495137909162008) (lf 1044946171204288582) (lf 6715326495137909162008) (lf 6715326495137909162008)))) (node (node (node (lf 25840603766799) (lf 8043744270026546003992) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058213) (lf 8043708259921224646714) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 107762944622660) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672121417788) (lf 945838390622994452) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210760) (lf 6715371534432717832222) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 1117010363386036310) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 675618010907656200) (lf 6241820749) (lf 6241820749)) (node (lf 3457353) (lf 6125057705276382412822) (lf 3457353) (lf 3457353))) (node (node (lf 87421577519247) (lf 7527172394363048755240) (lf 87421577519247) (lf 87421577519247)) (node (lf 5235081287) (lf 141296639983628) (lf 5235081287) (lf 5235081287)) (node (lf 61579698176040) (lf 1107993268392067080) (lf 61579698176040) (lf 61579698176040)) (node (lf 7600761199080276983824) (lf 945846087204782116) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 475182) (lf 900815591442022446) (lf 475182) (lf 475182)) (node (lf 5302214671) (lf 1157536164975558678) (lf 5302214671) (lf 5302214671)) (node (lf 1117027414004367540) (lf 9224254819355742208012) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6862945483724127797272)))) (node (node (node (node (lf 565261) (lf 7822203197156533583896) (lf 565261) (lf 565261)) (node (lf 3154436111) (lf 95665834033198) (lf 3154436111) (lf 3154436111)) (node (lf 50033618231379) (lf 1157540563290570778) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 945833992576466958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 7895918118056491204636) (lf 1187857) (lf 1187857)) (node (lf 12819292311) (lf 918844283602698312) (lf 12819292311) (lf 12819292311)) (node (lf 14564384981) (lf 141303619682374) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 945846087204503572) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 8043600158137004769310) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 141303753916449) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 134148203380744) (lf 8523603999) (lf 8523603999)) (node (lf 3506545) (lf 1107967979624644630) (lf 3506545) (lf 3506545))) (node (node (lf 28590255439909) (lf 7600842279266732589100) (lf 28590255439909) (lf 28590255439909)) (node (lf 50033081294923) (lf 882794047180668942) (lf 50033081294923) (lf 50033081294923)) (node (lf 61579966644268) (lf 7231763265011608305676) (lf 61579966644268) (lf 61579966644268)) (node (lf 7895990169053459496976) (lf 9076680881059448520742) (lf 7895990169053459496976) (lf 7895990169053459496976)))) (node (node (node (lf 9597722763) (lf 7822239225953552613400) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 98964503232564) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 882795695575695396) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302006923448) (lf 8560027918612425900046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14161240211) (lf 783712104586002460) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 927853681746493516) (lf 8120639529) (lf 8120639529)) (node (lf 52232909840411) (lf 1157560358258262098) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359007) (lf 1062957271447273492) (lf 3359007) (lf 3359007))) (node (node (lf 51129237069845) (lf 927828392173748254) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 10805100552) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 909811792090447880) (lf 1827037) (lf 1827037)) (node (lf 3359103) (lf 738675005982015514) (lf 3359103) (lf 3359103))) (node (node (lf 127004935774343) (lf 918828890439909420) (lf 127004935774343) (lf 127004935774343)) (node (lf 8634058124478159274122) (lf 82472029306900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 1107962482066096140) (lf 7584194665) (lf 7584194665)) (node (lf 79173293932560) (lf 8560235113882099269700) (lf 79173293932560) (lf 79173293932560)))) (node (node (node (lf 112710479093899) (lf 900803495874592792) (lf 112710479093899) (lf 112710479093899)) (node (lf 133053122248850) (lf 1116992771199991862) (lf 133053122248850) (lf 133053122248850)) (node (lf 1098997070630109380) (lf 141298384814118) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1130536563082215610) (lf 8707809036785230168078) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 118209782210711) (lf 8043708243428550230044) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751533025091610) (lf 981897976786665550) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407855771) (lf 76967156219912) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424565) (lf 1062964968028782612) (lf 3424565) (lf 3424565))) (node (node (lf 34636696870935) (lf 7895990182247599030312) (lf 34636696870935) (lf 34636696870935)) (node (lf 5704851525) (lf 76974471151628) (lf 5704851525) (lf 5704851525)) (node (lf 133056612319426) (lf 909818389160312840) (lf 133056612319426) (lf 133056612319426)) (node (lf 981897981551394894) (lf 1062934181703106586) (lf 981897981551394894) (lf 981897981551394894))) (node (node (lf 101716168335525) (lf 9150404811357684154414) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793800333) (lf 141302814277652) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 738667309400621068) (lf 68727597867093) (lf 68727597867093)) (node (lf 7600770210677578252312) (lf 1126010965704917062) (lf 7600770210677578252312) (lf 7600770210677578252312)))) (node (node (node (lf 42884040622095) (lf 981868290106933272) (lf 42884040622095) (lf 42884040622095)) (node (lf 1098981675520925860) (lf 8043735281518988918842) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164759) (lf 1044942876494856260) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523833439) (lf 1125982378402168852) (lf 8523833439) (lf 8523833439))) (node (node (lf 972878685320454294) (lf 8043537107742221467678) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107741) (lf 117656200904790) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 78070023307272) (lf 6241755165) (lf 6241755165)) (node (lf 3457357) (lf 8560027923010472411158) (lf 3457357) (lf 3457357))) (node (node (lf 7010483411371519295630) (lf 9150485872852442087464) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259987013) (lf 1157552656979132428) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093896) (lf 127550328717320) (lf 136355080093896) (lf 136355080093896)) (node (lf 6346391609265000529936) (lf 8560199067492894195748) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 7315234853) (lf 7896134300734210031662) (lf 7315234853) (lf 7315234853)) (node (lf 122609439694991) (lf 1157554856673509398) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511255) (lf 1062926485121712140) (lf 69827109511255) (lf 69827109511255)) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 1597575) (lf 756688308603781144) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 927837189206294574) (lf 130304812884133) (lf 130304812884133)) (node (lf 14899863694) (lf 738678859909857306) (lf 14899863694) (lf 14899863694)) (node (lf 69277286588470) (lf 8707809035685718540300) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 113809185431687) (lf 83571340443672) (lf 113809185431687) (lf 113809185431687)) (node (lf 65425170161703) (lf 981886980865081402) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101206) (lf 1157560357318737988) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2105473) (lf 909811792090447892) (lf 2105473) (lf 2105473))) (node (node (lf 50029859676187) (lf 6862972508620426952734) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 1117012562812010586) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1107963581577674760) (lf 14832804045) (lf 14832804045)) (node (lf 3375457) (lf 8707610882799672016918) (lf 3375457) (lf 3375457))) (node (node (lf 1318945) (lf 927833889731887144) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 1157562552583929868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846266603) (lf 1044946171204288520) (lf 16846266603) (lf 16846266603)) (node (lf 8043492064049366286352) (lf 9076743930354720194596) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 11208351879) (lf 783709906502271000) (lf 11208351879) (lf 11208351879)) (node (lf 4228243471) (lf 819754096684089396) (lf 4228243471) (lf 4228243471)) (node (lf 120410953392339) (lf 1157559254988521498) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440295513) (lf 7748308128972945932302) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 82208726765350394861289480) (lf 711654511487467548) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015642742935) (lf 963880278936961096) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1044946175029739594) (lf 16711885013) (lf 16711885013)) (node (lf 3490065) (lf 91264163037204) (lf 3490065) (lf 3490065))) (node (node (lf 102815008776331) (lf 7896044219945569435678) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292335) (lf 10804690952) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 882787994900283400) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 9224281846451064619030) (lf 3449251) (lf 3449251))) (node (node (lf 12081004709) (lf 819749698503360556) (lf 12081004709) (lf 12081004709)) (node (lf 129206509478091) (lf 1157536164438687758) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307833036972) (lf 9002650696090946486284) (lf 130307833036972) (lf 130307833036972)) (node (lf 837748703850086416) (lf 909834881834991684) (lf 837748703850086416) (lf 837748703850086416)))) (node (node (node (lf 13624369291) (lf 819738703521300504) (lf 13624369291) (lf 13624369291)) (node (lf 12282405011) (lf 7896134305132256542774) (lf 12282405011) (lf 12282405011)) (node (lf 102762974726246480931749908) (lf 1157536165915082788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727731871803) (lf 7453367389375915655182) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3556974613) (lf 819740902544556060) (lf 3556974613) (lf 3556974613)) (node (lf 16711622839) (lf 981896877275037772) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1126027460996972648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522847) (lf 115454224416788) (lf 3522847) (lf 3522847))) (node (node (lf 85837127537679366701088780) (lf 981871587702292510) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548449) (lf 127554154201096) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 747687700647411720) (lf 2105565) (lf 2105565)) (node (lf 878294296514854936) (lf 7231871359099246788634) (lf 878294296514854936) (lf 878294296514854936))) (node (node (lf 1035923583082487942) (lf 981879285088993324) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59929625469003) (lf 90170758299668) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577896691) (lf 8707538819708075819020) (lf 16577896691) (lf 16577896691)) (node (lf 7379400274593406222360) (lf 9076843027138708570180) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 112711552966797) (lf 7822347312344609701912) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 8043681238323460374586) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 1157552658723962918) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732019293) (lf 9224480000436622770190) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7896026202252887867526) (lf 981870488995971100) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856923) (lf 1117005965742243918) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 76970511663112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408193) (lf 1126034055449444372) (lf 3408193) (lf 3408193))) (node (node (lf 34636696838159) (lf 783718702595293224) (lf 34636696838159) (lf 34636696838159)) (node (lf 954875284611965122) (lf 738678858970333196) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1908841) (lf 1125991174495322120) (lf 1908841) (lf 1908841)) (node (lf 136352529088632) (lf 7231871364596804927524) (lf 136352529088632) (lf 136352529088632))) (node (node (lf 127555698237606) (lf 837765195719196718) (lf 127555698237606) (lf 127555698237606)) (node (lf 1062970472097464460) (lf 137449758998548) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68177774944308) (lf 7748380185467472363532) (lf 68177774944308) (lf 68177774944308)) (node (lf 9150296712871999160344) (lf 1108015258624950342) (lf 9150296712871999160344) (lf 9150296712871999160344))))) (node (node (node (node (lf 106662426919046) (lf 7600833261072361553944) (lf 106662426919046) (lf 106662426919046)) (node (lf 129754989961380) (lf 963865985285799982) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436448841) (lf 84667093229594) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538359) (lf 9224470992137856385036) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113811198697607) (lf 6641539521041959993372) (lf 113811198697607) (lf 113811198697607)) (node (lf 11437512784544570728486) (lf 1116994970223247418) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901719) (lf 115459526115398) (lf 8120901719) (lf 8120901719)) (node (lf 1056881) (lf 1098962979258581012) (lf 1056881) (lf 1056881))) (node (node (lf 49481915793435) (lf 8043564129339985739806) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341807) (lf 8456732784) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 90162369560584) (lf 6376087639) (lf 6376087639)) (node (lf 3490145) (lf 9002893895968383074326) (lf 3490145) (lf 3490145))) (node (node (lf 270353) (lf 963862687556223016) (lf 270353) (lf 270353)) (node (lf 128107668906181) (lf 1157507577135939598) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 1044950569250865160) (lf 1941613) (lf 1941613)) (node (lf 7895981161854204739600) (lf 9076861023945032040484) (lf 7895981161854204739600) (lf 7895981161854204739600)))) (node (node (node (lf 2751602697) (lf 7600869289869380583448) (lf 2751602697) (lf 2751602697)) (node (lf 11745411214) (lf 927840486801653812) (lf 11745411214) (lf 11745411214)) (node (lf 8043744303020015894674) (lf 1157562553523453978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955257345633878072) (lf 6051225688587089690638) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87970662170764) (lf 7527046286976412385308) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515577) (lf 109959485194312) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 1157560357721391178) (lf 16711884953) (lf 16711884953)) (node (lf 3490073) (lf 1098969576328445972) (lf 3490073) (lf 3490073))) (node (node (lf 8043492070650799079562) (lf 837756400431480862) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516157) (lf 88521021014024) (lf 516157) (lf 516157)) (node (lf 778321) (lf 1044917583901540360) (lf 778321) (lf 778321)) (node (lf 3375485) (lf 9076861016248450646038) (lf 3375485) (lf 3375485))) (node (node (lf 3624206375) (lf 8043618180232095678508) (lf 3624206375) (lf 3624206375)) (node (lf 129207314800843) (lf 1157552657113350158) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523751471) (lf 747674506507747340) (lf 8523751471) (lf 8523751471)) (node (lf 7896125277042280857616) (lf 1098986069003124804) (lf 7896125277042280857616) (lf 7896125277042280857616)))) (node (node (node (lf 24740957921293) (lf 8043618169236979400728) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936851) (lf 954863185017077814) (lf 16308936851) (lf 16308936851)) (node (lf 121510330785989) (lf 1157559255659610148) (lf 121510330785989) (lf 121510330785989)) (node (lf 68177976049722) (lf 945833992576876558) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 47830836387863) (lf 9150422815860589019164) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 1117004866230616140) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066955) (lf 1126029660020228204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522857) (lf 135247849635860) (lf 3522857) (lf 3522857))) (node (node (lf 103914386186381) (lf 1116979577060458526) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105505) (lf 135250735710216) (lf 2105505) (lf 2105505)) (node (lf 1153043565163249824) (lf 945846087204503560) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 963877532842246168) (lf 7748515301152875118618) (lf 963877532842246168) (lf 963877532842246168))) (node (node (lf 26940786663433) (lf 94566456623148) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344237589254090412032012) (lf 107762944606228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846348531) (lf 6125012663782550487052) (lf 16846348531) (lf 16846348531)) (node (lf 6346391613663047041048) (lf 9076897070334237114436) (lf 6346391613663047041048) (lf 6346391613663047041048)))) (node (node (node (lf 918828892453707914) (lf 927825094444171288) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 918836586887086138) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 1157560355305472038) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419804) (lf 882787994900283412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48929945346057) (lf 85770363600924) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124061) (lf 116556689178708) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1062926485121237000) (lf 6241869901) (lf 6241869901)) (node (lf 3522881) (lf 8559982887014198624278) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550798358) (lf 8043618178033072422952) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47834058006599) (lf 882794047046451212) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 1044942872669356040) (lf 66527500509225) (lf 66527500509225)) (node (lf 5829873768000938803216) (lf 7748515306650433257508) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 3892690988) (lf 7600959373956556062766) (lf 3892690988) (lf 3892690988)) (node (lf 5302214727) (lf 1157516373765963798) (lf 5302214727) (lf 5302214727)) (node (lf 136905641074869) (lf 7748515293456293724172) (lf 136905641074869) (lf 136905641074869)) (node (lf 6420223625954293252120) (lf 9224480052113669275756) (lf 6420223625954293252120) (lf 6420223625954293252120))))) (node (node (node (node (lf 565257) (lf 7379481339386699038744) (lf 565257) (lf 565257)) (node (lf 1433647) (lf 981880384600621102) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 1157536165243994138) (lf 5436416017) (lf 5436416017)) (node (lf 1117028513516142806) (lf 882783596853755918) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 7600842271574581174410) (lf 7526983236581629083676) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101717107859607) (lf 918844282663174216) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 127552006717510) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 882795691481792532) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 8043591150937750011934) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 141300800765985) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 111055640625160) (lf 8523604055) (lf 8523604055)) (node (lf 3441009) (lf 1044917583901933590) (lf 3441009) (lf 3441009))) (node (node (lf 1319057) (lf 92367433465896) (lf 1319057) (lf 1319057)) (node (lf 15571026121) (lf 1157515273717448718) (lf 15571026121) (lf 15571026121)) (node (lf 68726792233005) (lf 1108013059601661960) (lf 68726792233005) (lf 68726792233005)) (node (lf 7527055287578597376016) (lf 7748515307749944885286) (lf 7527055287578597376016) (lf 7527055287578597376016)))) (node (node (node (lf 40133852274697) (lf 7379517368183718068248) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 981883683269722164) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 1157516374705487908) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 6125057700878335901710) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237139) (lf 7527055294175667142684) (lf 1237139) (lf 1237139)) (node (lf 3825639449) (lf 109959619510344) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978131) (lf 1157554860700041298) (lf 67626206978131) (lf 67626206978131)) (node (lf 3440925) (lf 909834881834975252) (lf 3440925) (lf 3440925))) (node (node (lf 8043618172539877081226) (lf 7600977379558972555294) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466993) (lf 141298384551944) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 747682203089190920) (lf 1056857) (lf 1056857)) (node (lf 3473789) (lf 9224480004834669281302) (lf 3473789) (lf 3473789))) (node (node (lf 127005338443943) (lf 7600977387255553949740) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043708269824413548682) (lf 1157560353694859278) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8456634414) (lf 945832893064839180) (lf 8456634414) (lf 8456634414)) (node (lf 981863891926204432) (lf 9002920942854914785348) (lf 981863891926204432) (lf 981863891926204432)))) (node (node (node (lf 95117487743115) (lf 7822320290746845429784) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308986003) (lf 981884781841825846) (lf 16308986003) (lf 16308986003)) (node (lf 9003002018649834406084) (lf 882796797234806822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138004951548090) (lf 7748542316153569624078) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 47281013456919) (lf 8043681221830785957916) (lf 47281013456919) (lf 47281013456919)) (node (lf 8254890043) (lf 963883578277150798) (lf 8254890043) (lf 8254890043)) (node (lf 122610245001371) (lf 1126035157578367094) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 1107996566926999572) (lf 3457325) (lf 3457325))) (node (node (lf 990895282853224588) (lf 6862972514117985091624) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1728707) (lf 725157614727577612) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1125990074983677960) (lf 1990891) (lf 1990891)) (node (lf 981891933633462330) (lf 909811792090808346) (lf 981891933633462330) (lf 981891933633462330))) (node (node (lf 89462576903014139050622984) (lf 810743598760230958) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 112713566560397) (lf 111061479538708) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056435) (lf 9002704739286475030540) (lf 2056435) (lf 2056435)) (node (lf 6862900447727854010392) (lf 1062960569982206022) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 43432789811215) (lf 9150548914451132366872) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443220149) (lf 927843785336537146) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748119) (lf 107760797139012) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 1044917583901540372) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107194376) (lf 6862945487022662680606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 117656066588758) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 738668406630367240) (lf 8389369941) (lf 8389369941)) (node (lf 3490121) (lf 7231862349700968775702) (lf 3490121) (lf 3490121))) (node (node (lf 105014032031887) (lf 7600959370658021179432) (lf 105014032031887) (lf 105014032031887)) (node (lf 5771952199) (lf 909815644810723340) (lf 5771952199) (lf 5771952199)) (node (lf 65977744687144) (lf 1126007667169984520) (lf 65977744687144) (lf 65977744687144)) (node (lf 7895909104260166680592) (lf 1044925280483328036) (lf 7895909104260166680592) (lf 7895909104260166680592))) (node (node (lf 1417261) (lf 918829989817319470) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1157540563022135318) (lf 6375989319) (lf 6375989319)) (node (lf 134706416484532) (lf 909804095509413900) (lf 134706416484532) (lf 134706416484532)) (lf 7379454317788934766616)))) (node (node (node (node (lf 303125) (lf 7895990173451506008088) (lf 303125) (lf 303125)) (node (lf 385063) (lf 95665968250926) (lf 385063) (lf 385063)) (node (lf 49483795300435) (lf 1157552657918656538) (lf 49483795300435) (lf 49483795300435)) (node (lf 1117028512710705334) (lf 1044913185855012878) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9346855575561) (lf 8043492070646436053020) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 927851481917931592) (lf 16577454263) (lf 16577454263)) (node (lf 14564384969) (lf 135250735710278) (lf 14564384969) (lf 14564384969)) (node (lf 3375377) (lf 1044925280483049492) (lf 3375377) (lf 3375377))) (node (node (lf 102814874558603) (lf 819742002056183838) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341855) (lf 88520081375240) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 135247849226248) (lf 14967070935) (lf 14967070935)) (node (lf 3539313) (lf 8560199059796312801302) (lf 3539313) (lf 3539313))) (node (node (lf 99517413531813) (lf 7895990184446622285868) (lf 99517413531813) (lf 99517413531813)) (node (lf 5235114059) (lf 1157532865903755278) (lf 5235114059) (lf 5235114059)) (node (lf 68177036410924) (lf 639588117598289932) (lf 68177036410924) (lf 68177036410924)) (node (lf 783705507516235792) (lf 9224254833649393369126) (lf 783705507516235792) (lf 783705507516235792)))) (node (node (node (lf 10403029131) (lf 7896026202248525037592) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 8043618185729653817398) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 1157532867380150308) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854496202495295672) (lf 9076536752677232869390) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1728659) (lf 783712105525526556) (lf 1728659) (lf 1728659)) (node (lf 8120639513) (lf 927853681880711244) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 1157562557281550418) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408159) (lf 1098986069003108372) (lf 3408159) (lf 3408159))) (node (node (lf 33537051025421) (lf 927828393113272350) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 17247551496) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 945840589646282760) (lf 1827033) (lf 1827033)) (node (lf 3383707) (lf 7748371185964799000602) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 927836088755142700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 141297310679060) (lf 1679437) (lf 1679437)) (node (lf 7584194641) (lf 1125976880844013580) (lf 7584194641) (lf 7584194641)) (node (lf 5829873772398985314328) (lf 8707809066472044118084) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 112711552835723) (lf 9150485864056349065240) (lf 112711552835723) (lf 112711552835723)) (node (lf 133053390684306) (lf 100063880544310) (lf 133053390684306) (lf 133053390684306)) (node (lf 1098999269653364932) (lf 909818394999078950) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1130536563082215610) (lf 9002956941965119864846) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 118209782145159) (lf 8043735265026314502172) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107355) (lf 981897976920883278) (lf 12685107355) (lf 12685107355)) (node (lf 138003407790235) (lf 675616911396012040) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359031) (lf 1098993765584617492) (lf 3359031) (lf 3359031))) (node (node (lf 52228882915351) (lf 8043564134837543878696) (lf 52228882915351) (lf 52228882915351)) (node (lf 5704884293) (lf 141296639574028) (lf 5704884293) (lf 5704884293)) (node (lf 16577798375) (lf 945847186716147720) (lf 16577798375) (lf 16577798375)) (node (lf 1117010368419266646) (lf 1107970178647900186) (lf 1117010368419266646) (lf 1117010368419266646))) (node (node (lf 128104447402149) (lf 819750798149206062) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 141303082745876) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 7748371178268217606156) (lf 68727597867061) (lf 68727597867061)) (node (lf 7822131139562495524888) (lf 1126015363751493702) (lf 7822131139562495524888) (lf 7822131139562495524888)))) (node (node (node (lf 42884040736783) (lf 1116976278525575192) (lf 42884040736783) (lf 42884040736783)) (node (lf 1499191) (lf 954865383100809274) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 1157552660737228868) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8523833407) (lf 738675003700232212) (lf 8523833407) (lf 8523833407))) (node (node (lf 972878685320454294) (lf 6862963501421172195358) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107381) (lf 1117012562409291866) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 909805195020582920) (lf 8389369885) (lf 8389369885)) (node (lf 3490125) (lf 9224110709665224228886) (lf 3490125) (lf 3490125))) (node (node (lf 8191075032088930599054) (lf 900812292772921384) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 40136939708425) (lf 1157554856002420748) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093864) (lf 129749620408328) (lf 136355080093864) (lf 136355080093864)) (node (lf 6862900443329807499280) (lf 9224281854147646013476) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 7315365933) (lf 8043708253324154880046) (lf 7315365933) (lf 7315365933)) (node (lf 14899863754) (lf 1157559254720086038) (lf 14899863754) (lf 14899863754)) (node (lf 69827109511223) (lf 1098955282677547020) (lf 69827109511223) (lf 69827109511223)) (lf 7895963151853741735960))))) (node (node (node (node (node (lf 1204363) (lf 756688308737998872) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 9150539919346505515054) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 747686059164614682) (lf 5436465225) (lf 5436465225)) (node (lf 65978684325942) (lf 9002956940865608237068) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 96217938911371) (lf 6198817663272125448220) (lf 96217938911371) (lf 96217938911371)) (node (lf 65425170161687) (lf 9150566947541339553850) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568553951382) (lf 1157562556342026308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056895) (lf 945840589646282772) (lf 1056895) (lf 1056895))) (node (node (lf 50031738724379) (lf 7379481342685233922078) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 119855224160346) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1125977980355592200) (lf 14832803997) (lf 14832803997)) (node (lf 3408225) (lf 882787995034877974) (lf 3408225) (lf 3408225))) (node (node (lf 270367) (lf 9150512894450206359592) (lf 270367) (lf 270367)) (node (lf 99135164195684672269221896) (lf 88520215658510) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 1098989367538040840) (lf 15906726091) (lf 15906726091)) (node (lf 7895963147455695224848) (lf 9224317882944665042980) (lf 7895963147455695224848) (lf 7895963147455695224848)))) (node (node (node (lf 11208417415) (lf 6715425574329711493144) (lf 11208417415) (lf 11208417415)) (node (lf 105015105872015) (lf 8043618184630142189620) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211795902611) (lf 1107974029354909722) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528440295481) (lf 8559964868217642598414) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 82209907429036952849072140) (lf 6862945485923151052828) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322663) (lf 9150548940839411433544) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 1157552661139882058) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 909818389160312852) (lf 3522833) (lf 3522833))) (node (node (lf 120409073901723) (lf 8043618172535514284062) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 17247141896) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 82468069883912) (lf 14966972575) (lf 14966972575)) (node (lf 3473785) (lf 9002956946363166375958) (lf 3473785) (lf 3473785))) (node (node (lf 1368103) (lf 819749698637578284) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 945844441963970574) (lf 113813212455051) (lf 113813212455051)) (node (lf 130307833036972) (lf 675616911396077580) (lf 130307833036972) (lf 130307833036972)) (node (lf 837748703984304144) (lf 945863679390826564) (lf 837748703984304144) (lf 837748703984304144)))) (node (node (node (lf 909811796654784651) (lf 7379535382582227583000) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16308953269) (lf 9150512902146787754038) (lf 16308953269) (lf 16308953269)) (node (lf 102762974726248130400518164) (lf 1157540563961659428) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243499579) (lf 7748515294555805351950) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46732801155093) (lf 7379535384781250838556) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 981896877409255500) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 1157562558757945448) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408169) (lf 127550328717332) (lf 3408169) (lf 3408169))) (node (node (lf 85837127663781805736280084) (lf 9150566932148176764958) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 141302814277640) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 882795691481792520) (lf 1810593) (lf 1810593)) (node (lf 878297595049787416) (lf 747682205236772890) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 1035927981128999046) (lf 981879285223211052) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59928551710733) (lf 141298250317844) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 9076473701182937939980) (lf 16846332147) (lf 16846332147)) (node (lf 7600761203478323494936) (lf 9224416979728653418564) (lf 7600761203478323494936) (lf 7600761203478323494936)))) (node (node (node (lf 774704907479523466) (lf 7896134288639582126104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11363464596172608667668) (lf 900822187572265018) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 65427317907539) (lf 1157554857747251238) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727732019261) (lf 693636807732150292) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7896026205551489900678) (lf 981870489130188828) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126004373065261210) (lf 113258154393678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 909804095508938760) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440961) (lf 1126035154961088532) (lf 3440961) (lf 3440961))) (node (node (lf 52228882882575) (lf 7379508369780556333096) (lf 52228882882575) (lf 52228882882575)) (node (lf 112163609419970) (lf 1157515273583230988) (lf 112163609419970) (lf 112163609419970)) (node (lf 66528037642313) (lf 107756837699592) (lf 66528037642313) (lf 66528037642313)) (node (lf 13087260796) (lf 747687702794911780) (lf 13087260796) (lf 13087260796))) (node (node (lf 127555698237604) (lf 9150422825756193669166) (lf 127555698237604) (lf 127555698237604)) (node (lf 1062970472097415308) (lf 141304022384660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 65978550091828) (lf 8560036924712169029644) (lf 65978550091828) (lf 65978550091828)) (node (lf 711652312329994264) (lf 1126034055449444422) (lf 711652312329994264) (lf 711652312329994264))))) (node (node (node (node (lf 106505) (lf 6641611576436974796824) (lf 106505) (lf 106505)) (node (lf 129753983254668) (lf 9150548926545760272430) (lf 129753983254668) (lf 129753983254668)) (node (lf 7583965261) (lf 88521021374490) (lf 7583965261) (lf 7583965261)) (node (lf 136905775308983) (lf 675618010907705358) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6420178585566483398790) (lf 6715326497336932417564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639143) (lf 102262903799866) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 141301337702470) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 1107970178647539732) (lf 2105593) (lf 2105593))) (node (node (lf 49481915809819) (lf 783713204097630238) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341791) (lf 136347898577016) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 91262015406088) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 9076680872263355498518) (lf 3514795) (lf 3514795))) (node (node (lf 1319071) (lf 963862687690440744) (lf 1319071) (lf 1319071)) (node (lf 127557845983428) (lf 725164211931660302) (lf 127557845983428) (lf 127557845983428)) (node (lf 68727060930637) (lf 1098993765584617480) (lf 68727060930637) (lf 68727060930637)) (node (lf 774698309201002512) (lf 9076897052742051069988) (lf 774698309201002512) (lf 774698309201002512)))) (node (node (node (lf 4899086345) (lf 7896017195049270280216) (lf 4899086345) (lf 4899086345)) (node (lf 12752117902) (lf 927840487741177908) (lf 12752117902) (lf 12752117902)) (node (lf 8929188018558074372242) (lf 747687700647411745) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554793) (lf 6125012664882062114830) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10738606222) (lf 8043555121041219354652) (lf 10738606222) (lf 10738606222)) (node (lf 3825655861) (lf 109959619412040) (lf 3825655861) (lf 3825655861)) (node (lf 9150562459341049888920) (lf 1157562556744679498) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3522841) (lf 1107976775717404692) (lf 3522841) (lf 3522841))) (node (node (lf 8043618172539944263826) (lf 837756400565698590) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516153) (lf 90170758299656) (lf 516153) (lf 516153)) (node (lf 761945) (lf 1062931982679457800) (lf 761945) (lf 761945)) (node (lf 3391869) (lf 9224434968838395494422) (lf 3391869) (lf 3391869))) (node (node (lf 3624255527) (lf 837764097012875308) (lf 3624255527) (lf 3624255527)) (node (lf 120410416439435) (lf 1062938032275816462) (lf 120410416439435) (lf 120410416439435)) (node (lf 7583948847) (lf 882782497342128140) (lf 7583948847) (lf 7583948847)) (node (lf 8043699229632225706000) (lf 1107993268392083524) (lf 8043699229632225706000) (lf 8043699229632225706000)))) (node (node (node (lf 42333143965709) (lf 837753101091291160) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550856851) (lf 963870383332311094) (lf 12550856851) (lf 12550856851)) (node (lf 134704470319301) (lf 1157560355171254308) (lf 134704470319301) (lf 134704470319301)) (node (lf 69277487677498) (lf 1044913185855422478) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 47832447000599) (lf 837755300919853084) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 112158642765900) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356819) (lf 1157562559026380908) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375405) (lf 137447141326868) (lf 3375405) (lf 3375405))) (node (node (lf 121506572230797) (lf 86869741010974) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153025970829459616) (lf 141303753916424) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1925351) (lf 1044925280483049480) (lf 1925351) (lf 1925351)) (node (lf 878288799225069596) (lf 9002893898167406329882) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 31338833174537) (lf 94566456721452) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 141300398063636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880275) (lf 693631313126834188) (lf 16577880275) (lf 16577880275)) (node (lf 6420178589958019465240) (lf 9224480030123436720196) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 918828892453732493) (lf 927825094578389016) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622757) (lf 918836587021303866) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 1157562554328760358) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658419772) (lf 82468069883924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84626873552489231146975240) (lf 85770363699228) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 116556689277012) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 1107962482066030600) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 9076491721079005593622) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 837761897184313384) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47284235075655) (lf 1157532865769537548) (lf 47284235075655) (lf 47284235075655)) (node (lf 65978214719560) (lf 1062957271447273480) (lf 65978214719560) (lf 65978214719560)) (node (lf 6420169578360718196752) (lf 8560172045895129923620) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 376876) (lf 900815590502498350) (lf 376876) (lf 376876)) (node (lf 43435743043599) (lf 141297311072278) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355885498580) (lf 8560172032700990390284) (lf 136355885498580) (lf 136355885498580)) (lf 6641584554839210524696)))) (node (node (node (node (lf 172045) (lf 7527055291976643887128) (lf 172045) (lf 172045)) (node (lf 401455) (lf 981880384734838830) (lf 401455) (lf 401455)) (node (lf 7583965201) (lf 945840589646340122) (lf 7583965201) (lf 7583965201)) (node (lf 1117028513516142774) (lf 78070023356430) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 7600842271574581174406) (lf 7600770212876601507868) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802102669479) (lf 9150503904843137646664) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 141302814277702) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 90164651393044) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 6863008537417445982238) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 141302814277665) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 115454224007176) (lf 8523604047) (lf 8523604047)) (node (lf 3457393) (lf 1062931982679851030) (lf 3457393) (lf 3457393))) (node (node (lf 1351717) (lf 6862972516317008347180) (lf 1351717) (lf 1351717)) (node (lf 127557845983428) (lf 747686058359308302) (lf 127557845983428) (lf 127557845983428)) (node (lf 68177238007884) (lf 639588114242846732) (lf 68177238007884) (lf 68177238007884)) (node (lf 7600842263873569800208) (lf 8560172046994641551398) (lf 7600842263873569800208) (lf 7600842263873569800208)))) (node (node (node (lf 40134926016521) (lf 7527091320773662916632) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 98964368916532) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369477) (lf 882795691481792545) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812360888) (lf 738668408912248846) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 7600842270470639566876) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 8043708269816829296716) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905995) (lf 1157559258746617938) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473693) (lf 945863679390810132) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 918821193858514974) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 107762944606216) (lf 1056825) (lf 1056825)) (node (lf 729121) (lf 882790193923571720) (lf 729121) (lf 729121)) (node (lf 3506557) (lf 6125057707475405668378) (lf 3506557) (lf 3506557))) (node (node (lf 100616656707719) (lf 8043699245025388494892) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634004080183119200394) (lf 1157562552718147598) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7516831790) (lf 1044912086343385100) (lf 7516831790) (lf 7516831790)) (node (lf 981863892060422160) (lf 9076707919149887209540) (lf 981863892060422160) (lf 981863892060422160)))) (node (node (node (lf 112709673787531) (lf 7896107267041817853976) (lf 112709673787531) (lf 112709673787531)) (node (lf 102266796671122) (lf 981884782647132214) (lf 102266796671122) (lf 102266796671122)) (node (lf 990910679573217476) (lf 1157532867514368038) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 138004951417018) (lf 8560199055398266290190) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 87421443301511) (lf 8043699236229295472668) (lf 87421443301511) (lf 87421443301511)) (node (lf 8254906427) (lf 963883578411368526) (lf 8254906427) (lf 8254906427)) (node (lf 138003407855819) (lf 1157562559697469558) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506477) (lf 1126010965704917012) (lf 3506477) (lf 3506477))) (node (node (lf 1302559) (lf 7379481348182792060968) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1157503178955145228) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 882796790993436680) (lf 1925315) (lf 1925315)) (node (lf 927851487487967304) (lf 945840589646643226) (lf 927851487487967304) (lf 927851487487967304))) (node (node (lf 89464347826477860678582280) (lf 7600878309163263246382) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306960629963) (lf 141300800765972) (lf 130306960629963) (lf 130306960629963)) (node (lf 1990867) (lf 6125057699778824273932) (lf 1990867) (lf 1990867)) (node (lf 7379409281792660979736) (lf 1098989367538040902) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 43433863553039) (lf 963853891597418520) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154597) (lf 927843786141843514) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068499) (lf 141300398080068) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523833463) (lf 1098960780235292692) (lf 8523833463) (lf 8523833463))) (node (node (lf 101165808427158) (lf 7379454321087469649950) (lf 101165808427158) (lf 101165808427158)) (node (lf 4094009373) (lf 117656200806486) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 747675606019325960) (lf 6241820701) (lf 6241820701)) (node (lf 3539273) (lf 738672806958759958) (lf 3539273) (lf 3539273))) (node (node (lf 122608365592731) (lf 7822320299542938452008) (lf 122608365592731) (lf 122608365592731)) (node (lf 5772001351) (lf 1157536164304470028) (lf 5772001351) (lf 5772001351)) (node (lf 128108608430249) (lf 111055641034760) (lf 128108608430249) (lf 128108608430249)) (node (lf 8043483056850111528976) (lf 1062939679261245476) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 7315267629) (lf 918829989951537198) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 1044923634303172630) (lf 5302181903) (lf 5302181903)) (node (lf 136355885252788) (lf 945832893065248780) (lf 136355885252788) (lf 136355885252788)) (lf 7527028270378879615000)))) (node (node (node (node (lf 565269) (lf 8043564126041450856472) (lf 565269) (lf 565269)) (node (lf 516143) (lf 1116988373421981742) (lf 516143) (lf 516143)) (node (lf 5772050515) (lf 1062938033081122842) (lf 5772050515) (lf 5772050515)) (node (lf 1112522164304265398) (lf 1098956382188765198) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 26939175854089) (lf 711654510547943452) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282290327) (lf 9150512912042392404040) (lf 12282290327) (lf 12282290327)) (node (lf 16711885015) (lf 141303753916486) (lf 16711885015) (lf 16711885015)) (node (lf 3408145) (lf 1098968476816801812) (lf 3408145) (lf 3408145))) (node (node (lf 120407060603019) (lf 7379535385880762466334) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 141296639508488) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 693636807732150280) (lf 14967070927) (lf 14967070927)) (node (lf 3375481) (lf 8707773012386257649686) (lf 3375481) (lf 3375481))) (node (node (lf 98967590600869) (lf 783720900679024684) (lf 98967590600869) (lf 98967590600869)) (node (lf 6040420427) (lf 88520216068110) (lf 6040420427) (lf 6040420427)) (node (lf 130307900154029) (lf 7453124193896525578252) (lf 130307900154029) (lf 130307900154029)) (node (lf 7896026197850478526480) (lf 945847186716409894) (lf 7896026197850478526480) (lf 7896026197850478526480)))) (node (node (node (lf 13624254603) (lf 8043600154838469885976) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 837769593765707830) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158293) (lf 90164651393057) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 747675608167006222) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 6862999529118679597084) (lf 1946361877) (lf 1946361877)) (node (lf 12416639157) (lf 954875279644983372) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1157554862176436328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440927) (lf 1107993268392067092) (lf 3440927) (lf 3440927))) (node (node (lf 51129237069837) (lf 7896161313535881281566) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 111061479538696) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 1044919782924828680) (lf 2105567) (lf 2105567)) (node (lf 3506559) (lf 8560027925209495666714) (lf 3506559) (lf 3506559))) (node (node (lf 127005875364007) (lf 927836089694666796) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 88521021014036) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194609) (lf 5682272791614206427148) (lf 7584194609) (lf 7584194609)) (node (lf 6198808653873847435288) (lf 9002956971651933814852) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 95118293082253) (lf 900803496679899160) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053390700690) (lf 100064014762038) (lf 133053390700690) (lf 133053390700690)) (node (lf 1098999269854716100) (lf 1157536166049300518) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084845) (lf 9076743918260092289038) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6715326495144419672198) (lf 963856089681149980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16845873339) (lf 1117005965339525198) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675210) (lf 738667307118723080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 1108000964973576212) (lf 3424567) (lf 3424567))) (node (node (lf 34636696870927) (lf 783718701655769128) (lf 34636696870927) (lf 34636696870927)) (node (lf 46184589230149) (lf 1157507577001721868) (lf 46184589230149) (lf 46184589230149)) (node (lf 15638257831) (lf 1062940778772611080) (lf 15638257831) (lf 15638257831)) (node (lf 119859854573658) (lf 1125984577425817626) (lf 119859854573658) (lf 119859854573658))) (node (node (lf 128105521160359) (lf 7527109347266800336942) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629901) (lf 141303619682324) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528305913909) (lf 9076536751577721241612) (lf 66528305913909) (lf 66528305913909)) (node (lf 7895918115857467949080) (lf 1062977062656868422) (lf 7895918115857467949080) (lf 7895918115857467949080)))) (node (node (node (lf 96216999387275) (lf 83571206127640) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508519) (lf 954865384040333370) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917878962176150) (lf 1157554859760517188) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523800671) (lf 747682203089190932) (lf 8523800671) (lf 8523800671))) (node (node (lf 118759605141657) (lf 7527046288075924013086) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107373) (lf 119855089844314) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 945833992576417800) (lf 14832853205) (lf 14832853205)) (node (lf 3391829) (lf 7231871356900223533078) (lf 3391829) (lf 3391829))) (node (node (lf 8191210140627843104918) (lf 900812292907139112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 1157559254048997388) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541313192) (lf 134148203790344) (lf 128108541313192) (lf 128108541313192)) (node (lf 7379409277394614468624) (lf 8560235096289913225252) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 7315234829) (lf 927837188266770478) (lf 7315234829) (lf 7315234829)) (node (lf 122059683872910) (lf 1157560354231730198) (lf 122059683872910) (lf 122059683872910)) (node (lf 66528440148023) (lf 1107962482066505740) (lf 66528440148023) (lf 66528440148023)) (lf 8043537104443686584344))))))
set_option maxRecDepth 524288 in
private def p31029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430486482e9060e1f343f386fd0fb2432c3ee85e1034a079c8638e9ea1970d840d28e94a19306441a750c78af217da862c489093a12a425187df0fca1f7415b85df09ea043a37ec4f90b2a1b5e10083cf0dae1c3c37e46e38dc6430e39e873aa183004400986850d1e1fa43f387e505ea177415b826d0db21a4437283390622042a85fc6850d1e1fa43f387e5063642f617a82b711e71774479417b8056040406a909f019201c40c7817b02fa0ca419d853b0a4e05443e350bb902a01dc42950b98bfa180443a48f185d60abc19c88f104cd42d6412807710dd42a64088077107141661ca846983ba0d442344c53901e01dc41647c78f8201dc3e348f384da0ce4478c6d90e621b92087c68b088e1bfc34887070e4214e4238862881ab056408080c9005600b404f818d00e20044007801301aa18fc08782ad067a0d0c84688f10f960b1c16087d10fa64264173908091e30d0c19e82cd11e20b9c47a410f81aa41640ac80c9005e00ac016809f031a004400a800f002623cc84f87cb0fae043c5ae8daf1b562d6c5ac8dad03ba314c1a790a90fa206743e682f7216a0bdc1b087d909f6052c35b86950daa08042ca87e6a1530c2417990a90fba13dc0a586b30d221b9419c82af056e1f4c3f282a7095218ea854c2f30612128c1b087d909f6052c35986910dca0ce415782b70fa61f94153863a98a742e413981a4821f00ac0648159005e035484f810f02b20324479909f05b21f5419082211dad043e01588f3026e0044009810f215242dc17e8c52a16730f461c834ea15309cc854410f8056026c0088015002642cc74a90b7217201bc1ea8e9909860b6408750b985fe314a85bcbc5178e0d3a859c1a5040642a631f810105ce314e16c87d481ab41640ac8101019200bc015802d00e20044007801301aa314c19e908d210e1f2c6d581db1b59421e1a480c9210d314e06a905902b20324017802b005a027c0c68011002a003c00988f32152424c3e587d721661f3417b8dbd1b56314c85ac7dd09ee052c35b86950daa08043f185910fcd42ce8508dbd1b5a36e617185d505320962629c7cd18a61f643f385951b7216142d350b185c60a64857c5d504bd03de06480f6a153056406490930f9642a484987d721461f441798b5d0fce1a2427e814b0d721a5c39b86710bb217842ee87dd0fca128c856c5790c7942ae5ac834ea15342945ae8dab16b2429e139834ea14b06946d550a3860606745b2cb6716ca0d3a850c303033a082a84fc0c9212542661799098a11f08341ee8e9498a7128c1b0908f1d4531466288c53069d42760c990770a920d3a84dc14b04da1ad439286daa12317342ad5087859a4212479c10100e2063c0bd8101210e041c84848f185da0ab416482cd058623c44799099861614c62988266a12f157c2ad509586060d3a849c19301ed424619f807102fa0ca429e85210a4e41dc40f807710d1423e0ee8396a11b063c0bd508b86c20e5a844c5850ab5421e19f807102fa0c8c194853d0a4e41dc409c84900ee204a842c8f7210712ac07c508191ea0b343ea50718d720ce434b86ea9dcf2f245e5834e92fb201483c897c9daf241c83c87ce81ab416409b81590056026c00890711dce000c00380bd00ce01a48408ed70ba2175406a5081877a004400a80131d2a0f541cf8e989daf0ef4015839f02b2004400a810f05a63b5c0698259033a420475a85890ca942061ea8ea7038e41fe2a786549dcf0564015801120fe17442ea85d701ab3b9c770846f01a941fe83881590056034c12f82d3021d41f60fa907b844207ba76bced707aa3b02838c22120e141e60c984ab01f941de0c980fca0eb0c8417340d384fa034a839c203069d41c608381f283d707d40f5506f831e0c8c0bd506d86a2156a835c5530ac211a6014800c88cb11a42328538a0d31a2427e833902961b94833c7310d65419619c87170e321ba2831c6890d1a1662830c7310e25417e2e8855a8c37174430d505d84ee096282dc2d3209141660169057843606aa298c6d90db61a4434986e50d6a0ce4298814aa0ab2b9c2d68ae093eb402c4fa5053944628742c789f6a0a3151429f80bd0172138a827c3410455413605e800ca097188c6125049843607ca823c3e9074140f6347903ca08b1a3c821c57b20830de41b9503f87022d3a81ec56b0ada2bca813c46b06ed403680690270baa194a814c4591499409e81385450a7e40a42708353201a40ee2ea855aa0730d4c1ea836aa04f40342a89026a06f10ec210503582720432819c5e1084140c610e81eea05f0f4c2d0502d844606ba815ccd108763212814d00d0ba6409e8008654a04b0fb464f5023a03a1682810c68f0a920e442c1501f83ea07c280ec3bd073d406e3008a20a03317fc57250158d1e09dc2f8500f87da0e82805d00f201540362aa85850b12400432b900d096240541d0901787da326280ad00d0962069c1a0822b073e087480781eea02709f4808c0bd04bd403e2c98595143540362a2853f09c21554654821d03de07d40fd8c45017a097c0d0827d039606a2805c9a10b1e267a804c5ab0741401e05a900580460032801c03b001940061698ff49fff1a3c4e88a010bba280a7fec1ff078e26da7fdc615054611fa7fcc5930b2a2bfa7fbc3ed06ed3fd610e81f29fe7090c2f84ff18ac2185a7f7c21d18c5) (ReplayFast.packedGroup 6 0x20e2409c341061206343e38c5305e6050c35986910dca0ce415782b7215243642bc863b054e0792232c0d50022003c0098465177e39f45e190a690231f4c03988108dc73a141a8853d093a0d94741882b1d0d1236262881303d23b5c03a881888cb2efc73e8bc31b5210b683981a486cb10b421785d309c904960ce80668247048c03b8075120d048e498807313d9045e2af81c88227019c0d28dca82230d441b440d381aa0324017802b005a027c050818d00e2004400a800f0026063c74f80d3055a0cf484681830a1614842928527022e0454088811302461fd440387ff0ffa1fcc34383110c8e049416282bf10061fbc2fd82eb05b71a0c3718338824b201c34387fd08861fec32383110fe2180436b86830fde1cec165869b1006186475f8705091a0d8429c84ed0fed048e19e818d00e20b1c16082cf213220c409183650a7a0d441c84123831a314c85486d71025045e0648071031e0cf40c185250a42142c0c68465019201c40c7833d0306149c29e908d055a063416382c1022e0b6c3a59099024604941b2c44500190b6e19e822903be0e5208bc18d216a1f1c62990a905e60c5c29840d39d3e00ac016807101a60ca408b87ed00ee43543fc411780e2435408b417d833a079a0a6c5070a12053c1b28dae822f0534069833b031e045c29d817702a1045e0158e9f01a60ca40098011031a027c1918813064e42a485a86870dae314c01790bb029a0d040c781570192026c0388015001e05f40888113022e0b6c24e84a9094642e430c86e11c12019475f84c520723b3476a81e907de01f2704c4a3093a204c6f88ddf06a206742168dff098a382423681e910390b6e03882daa0d7186483588058c2e173c23f46e19d4236ec0ce806a85b715340a790d0829b034c19183091d3e0354015802d031a0044007814d0f7e201c3f982ed02861ac434d86e105b6190c402414d81a63a7c06a802f0056027c0388011001e053486a8329064e0c8c1a0830921b5437e3e28861108e0bb40a186b10d361b8416d864310bd43762e28616a1b7063485490bb216a204c3e3868705da050c35986910dca0ce415990d90af2079c2548277215943664358077104105360698329064e0c8c74f802b013e01c4008800f0026053486ac5270809426686c886091070d4c1d1806906d636ba0a6c18d2152204c3e38c53055e4262069ce9f031e0324017802b005a027c0388011002a003c009908d030614f429f852701a604440898115029a0c141a7461d8b16156a30cc6190aa218720a6c18d029a1d143f788070ff21fcc006868700ee1b5c3f687f1037a0aac2e8825c829b05343438831110621820a6c18d029a435486b414d80e2053286ac25d0ab2174400681b7055505361a7814d21a336bc82c8daa910715e4856863b0b8a0972232c7bf100e1ffc3fe868709e211940a240d38026003c00880c901a601c4846818f030614fc04d9095101a0d3c428c2731b5520ae23683ef10cd04ce05c8132901b00f403348098b9a1852262c80900ee2032069c0c900e2063c0c185250a42142c74f80d5005600b4050818d002200540078013098a20c406987ef0f7e200c3ff87fd05e620aa069c0c900e2423405c80d290631a1c3458882905713c40a1848d20e11c0e34c871081a7004c00780150022026c74f8071019242340c781830a7e434404f802b0a4e148429e853b02ae04cc004803d008a42946d78dab16b636cc1a782e9040a0f941b387031062034c4154831845207741ca482b831a42a485a87c7055e1b5c18b906910a11c0e418882d073620aa262c0c900e2063c0c185250a42142c0c690d50fde1efc40387ff0ffa0bcc0a1868709e2119635886b30d361a44381870708ca13143208804a1ab01c40c781830a4214fc29e853b211a026c86880b921a9436634390d7906a20a436b8846a1ab04cc004803d008a42946d78dab069e08141f2836721a715e41ca50d1831e049486782ff069d433e03390a49d3f063c06480711d3e0cf40c1853d01f143363498722a10f0514838c5390d661cc43834e9f831e03da221c4eb088505ee838814281ab0324017802b005a027c0c680710022004c080815901aa05ec19e908d210e1f2c16382c1059e1f443e987e50d161b5c08544e989d2140c28387e10fba110e286844291e30d8403546d7861623c2222c1b304510a1e345826d0db21a44372872106720a1c314417b81aa0564080802b005a027c0508011002a003c009909f02f61ef43a187cb03223a7c19d844502a2141c28487dd0fb21f9c866819d0f9a0be436b50cd86d63a5236bc6d70fc5431e0c8850900ca054a222ce9f06760564015800f002a0044050810101aa427c0bd87bd03221f440a884e90a06141c28487e10fba1f643f390c70d12178408586450ce21ccc39a86930d2a1c0437d8445097e0f32221c48b083614e422190c98e0e1cc437f470d8d2e1c3429c50c782b20354175810aa1831a1c4784e9f82b200ac009800f002a028404f802d0202035484f817b0f7a06443e587431d3e0c140a885070a12428c3ec87e70f9a42ce17c86fc8daf13cc2c986d68da71a3c3f387e50fc613d417c85db0922164422382010e021c9436950a3860a428c0ce806506d642ca74fc013001e0054008818d0142027c016802b005e056406a909f02f61f5c3e587bd0fa2)) (q (ReplayFast.packedGroup 6 0xc9439d450b80e603240c680710262203c2858489093a12a4251881d1042206c34582b70bbe110c087881f09e609ac40b450b80e605940c6850b10421a2c15b88230f8b0bd447942db856e1a2c16d47c18a461012285c07302ce05940c880710d1e15e4856863b072e17642fc8883103e2094343850b10450bae00980150022028404f802b005e034c08980f705d60854069802b0a6201f239dc1b1046114c63f485ab0fc511a60c8868f0af20d3c0f3830703490bae3e880c9031a01c40988ed705d643143f342eb8fa242fc3a1819105a21f7c23485310fca1a2c17545318af242b41cb863b0bb217e444187e90fc21a1c288831b0fce142e17a84ef0c8213a634186710e761cf439644698e860b443ef87d10fa6434c3f2868b0bfe1b5c3ea84e906cb0c040c881510232047430c8395072211a475042f3a18e1f62175c2eb09d21532175c2b70d16142c28f87e10fd217ec18d82f30faa0b6e175864705b50bce0c88301063e0d3a168c1910a4615341c8850702f714241b540f7832203da0a2c36509c1044e06980d5005e00ac016809f031a00440078113055a051417987f511ee22a416482d102ca259c0bd897a85e70ab416382cd059e20a43eb87c505e621720a2c113067a034c015802d00e2051429887cb00e608bc3f647bf8d1a2002298c349095b0324841414582260cf415680d301aa00ac04f8071002200540078013058e0b0416682cf028a12b42988dab03b608a2298c09b00e200f4406806906860cf411481db211d12b60c68811095a01cc18987bd0fa205ec3f244ad8f9e1f04407882105e705940bdc2f30d1605ea141c07700ea1f3a0a2c2cd05820b1c19e82ad031a01c473e81db1cfe08a410d88110f82203c14182f30a61044e06980d5019200bc015802d01420634008800f022605143fa88f7115241dc0b38489094e12b44bb897b09ee1a2c84341458226034c06a80c9005600b40c6809b00e2004400a800f002641e43e587bf00e605940b380750fda1fe40a28bc116ba36bc6d58b59034606844418303025e36ce190834e9783004c00780150022032483c87cb0f7e1fe40a2803d00d208bc19f834106420c9409787f10a3e1404068854d093a1ff25adc5c70ab505160648bbf1cfa2f0c7408bc10346068444183030ffe0d3c2788321064a051440387f30fe21ac432380d10d361ff439d849d0a4612142fc868289cf0d841c8411381a60354017802b031a01c4008800f213e044c3eb807302ca2054273822e824b08a40d890d68227044c0698071002200540078125067e0d045ad8daf1b66220c170812e9b67003c00880d3022604945ad909f019200bc0158131064204bc05c812b008a36cc629c4b116df0fcc1d04b5b807a0b8405c812a90a3147c2a64125824a044c04d8011001e004c3e3880d16ba2d641a781250026003c008809b02261f1c40688508287128c22c413182861312097c131000e04ba441c3510a3e11941ff854d0746128c1b547c7833a0c0c85b46e38a3a1532265c3511d3e00340d981e2891b2db45b7834e86130d8428283e2824b049405c8112828701dc03a8ed6824b427c08980d301aa00ac04f8011002a003c00981250286085419086e30255050e0388143007a01145ad830905c21234097414386820cfc04d8071025a050c28f83ff0996220c251854c82870c2434390b4824b427c08980d301aa0324015809b00e2004400a800f0026049410a81430dc700f485286db83ea07ba0a1c12b219e0bfc85b8e9f179e2f341a7412580e2050c01e804516ba42945ac834f05fe04bc092848d8a3e0ffa232c4ff0a020daa092cb5d16b20d3c174818d0f8e04946294143813604b409590cf05fe050c5ae90aa828701c404d8069028609ae28f826787460ffa0a1c18d0f8e314c179812582861ad434986db04ce09ac15b85d921b21a3c25490ac8227427c06980d5005e00ac04f818d013600440078013091a001c23287d700e62054092800702261b8c409c321064a4262232c48d000e035404d8011001e004c23281259cfa04946d444c58fb601cc40c446588ca1234003909f01aa00ac04f809b002200540078013022607d47408da9178201a41de83d51d0a42ec2628309861206343e38c5310260bcc0a184a90d66436434882b712631b9419c46e3977e39f45e190731b51123684f80d301aa00bc015818d0022003c2328309091a1f5c039881509cf0c8486f448d81aa026c008800f002624c473e8da9033a019c037803f077a3a1424684c587d20e72246c0d500220054740800f1b52026c49880131cfa067403783dd00ce00fc1b083db08ca427c069802f0056027c371848d06420c947458e8504be09dc2ea85d71d1a3a4474384e70cbe12f443c448d833a2f041a08309019206343e384c5091a0bdc18f814321521acc34882770dca42b419c82b321b13a7e1a88469001a06cc0f2493181aa03240388011002a003c0098e7d1d0236a41a881a512623a7c1b5903900ba0ffc29e9058a17708540f7508d8b7616da74fc0710022035400a8e81094603240098e7d20b2003c6d4803f00e21002704c25d0bae172c22c493181aa0044009909f1cfa003c6d481a5002a3a041a880c9005601c4498836b20720f6c02e86e320b124c60078011013e00ac84f846501aa2f04251881306420c9412b482b81a2) (ReplayFast.packedGroup 6 0x1c400880150026034c08980d5055a0d2c07b80f90f961fd4039816502ce01d43f687f90f7e00a43fd814d0912127425487fd1006034422187f10ffe0afc3f785df021e13cc13587f680531d141a581910192141c251854d08d2148c3ff88070ffa03443f882c5057e200c3f785fb05b61fcc0148119023903e6038812501f10476283817a8233047408c800c82f70d0c1754125867a08ba07cc2c101ee01c41418811098a03e403980d10f82207207cc0f7050613141608811059e0b1c1a58343055a03240c687d70fa21f9434586d7210203e43ee84910bbe0a1c17887cd024a12743ef8443021e1f84279812105e504963a182d108d21f7c22187e081f30a0c262874305822044167834b00e2141c25182d10fbe1fa4300836481ef064406482cd0586049407b896901a225e425080f8824b0b340c880c9210903de0c884ac81ab044c06980c9005e00ac016809f014206340388011002a003c00980d501ee1f2c3fa807302ca059c03a87ed0ff204940bd86850d1e25f440182670a161fea133c80116ba2f1c5e7836103421fdc103858f17b905ee18281910f7e099c0a6849d02f500a60de802884cf0c140c8850709461534291817b8ffa03443f88325069d049606487ef024a1a14347897d217a200a092c7ef0fea1efc09287fb029a122429e849d09521ff44018443056e177c3ff810f09e6099c3fb414d8ff61d14234814d0ffe110c3fe41258fea128c092414d8322148c2a6817b072104960c880c90a0e153429187fd01a21fc41928125069d04c601e806a824b1fd417483070fd625f437e90cb0fed0356089819101a60354064802f0056027c050818d013601c40088015001e004c07b81310e961f5c039816502ce01d440a8853024a0c14157834f029a0c8419284890a862184423883501a2215c24d849f10aa21742fe84eb10b21b4c245811f001a06cc014448b8a860c14175c19102a10abe42d885f06822d745e18bcf0f8e00f4405806b0b220f745ee414d860a06441a78321064a2184423883501a2215c291814d10ba17f41578855092213ac2348858855f0644283854c829b06443a582af05d605342a642eb86d23a02157c3050322141c2f681510c7202e40a2c5d104bd04960c88829102604941a786850d1e217c85e885c824b204c180885f0d120492098c013001e005400880a1013e00ac01780d3022603dc0c880d50192063404d8071055e0c14175816502ce01d424584890a7a150c2a4849d0952128c09886e5069e0c8419286190dc6132c3a6883d10ee212c85c84eb10e61b4c135814489970c9430c8831060a032406885eb0e92211442086d304d617ec0a2c145023e1b82098c0730192063403881310e8e2074410881b01a21a2c4088443103e1b4c3e2448b80ea059c0b2818d013601c424584cb0d0a1a3c298873b0f8221ac43688650a171244285473b8e761a3c30c87cf107a21dc85c8be28f9f1a3c0688845101e2102371c83b01a221c2298c34116ba2f0c5e787c7007a23c2265c305032203241a78321064a132c29887c110de212441c886b0bfa205c432849109d61b8c4344531860a06441a78321064a132c41886e508d214c42f5883d10ea21dc425887110e6124485c84ea8bd7034441d8443107d14c618281910a0e05440aa803d09d302e409a44cb8af242b42f685eb0c7617643e085f910da21bc42488650d1213a2245c16700e603240c6807102621d1c3e0881d01a220443ec881b0916132c342868f10462084285c5db09ea14e48648446899711a440f84430d12208a175c305031a026c038874305d61cec3e9850b0a7a150c24e84a909461f7c3f287dd0d1617fc22186190fc21b4c3f381458322054c0a28f51007e132a285c73b0fa614c43ed87c10fbe434c3f285ff0a161f4c3ef87e50bfe1a2c23487e10c32110c3e787dc8dc7140c37144eb8d0e13ac32387e38a721f8c3414817860a064428387cf02a2055401e80b920d6147409a44e985de190c27a84e88fcf047c2658ebe8fc7430c38247cf860a0644283815102aa3afc01e83610dc117ae2bc90ad0bd618ec0f281b50c3d0bae0c6809b00e204c4175853d08091f163e7811f075e0512369c3050322046c0a842eb8e861f043ef82eb0f8a1f9434587d90fba110c3f0846906821b4c85187cc8fb30c140c8850702a2055401e82450f9f00340db80288f8b1a3c85685ed08d21f743f087e70d12110a175c7c10fbe1f4c86987e50bfe0bac285c61917c50bae3e987c10fbe434c3f285ff0d160c140c884690fc2110c3ee850705d605440aa87c7007a01ac30c83611d7d11a60c887c485d7141c1b2832a855f004c00a80110142027c015802f01a6044c07b818d00e20bac0b2816700ea142c23484890a92127425484a30f9e1b9439d81910fb220f443a8871055e1a2c2ef86d7050e212c1748db28fb30344420883b0d160adc2ef8443021e20fc279826b106d1b96433873b105511a63ec846921a61f0439d81910dca20f443a868b0dae212c1808321069e186443b85fd17c51b9606888410dca1f8c4228619101f17ec5f147e383220d3c1908845106617ec16d883f0f8b140c42846e5856e1a2c174833910861b942ee86910db209b2234c73b10720abc3f1846910d61a2c3e2886c8fc70c8443790c110911f6641687c10f9f20bc06888270e77))) (q (q (ReplayFast.packedGroup 6 0x1b5c15d82b7055a25aa244c54504ce298c52f826b14820bcc52183e700921a3c5308567069632fc2c889a700c601943d088c50dae0aec15b896b02fa2892199c68f0bde15442bd42f38b1e0d6463f426b8a920e542b282f306ae297c2448a43081e298c2c784f90d1e2984342834b068e09ac02483cf0df21bec34886950e261cd42e18333047608fc33a89a712d617642ee82ac84d71224521834d016209ac3d044898a9213cc244836120420e5a244ca5f09e625ac2758a630a920d341a5873b0b2212244d3473b94c61a3c5308a4d0bb6099c3a18cc88dcb055402d815101660032279c4f304ce1b94664873b0e87099c34785490a7e17bc2e285c9199632d464c847d08d6294a39dc26709e613ac1b0801518fd1b963478a6114c615242a285d90bb62934285c36108bd13ce1338a5f14c615242a285910e92269c16887a109e60f9c1cb804900ca159446286d7149a142c39d84f594c60bec27e8a5f082e09040c6868f14c21a141a684f48daf298c17d84fd14be105c120818d0d1e2984342834d0bb6124427ac62d0e421c8c34886930d661a843848149014e14e4080816100e200b448e44f394be298c2c889a70e921a3c53086850a9215141a6834b068e0d5c1b08a4d0bb6124427a84f30aca18b439086910dfe111c07f884501861b5a279ca6306c229343478a610bb6297c2c889a70696079c0ce85f70b763302275c2670d1e298452f8a630a920d2c27585650ad225ac5a4839703ce16442c789a7148606741b08a250bee17745a5426b94be298c2c7826716fa013c13588c482d3032453186850a7e0d341a084fd05f614e40a4833902d204040bf891c89d7099c3478a6114be298c2a287430b22163c4d38a430e921d1c37283e70092018c03287a1118a063412084fd05f60a1c34f86910d6605240a584f309d51d263478a610a920d341a584688e8f1a3c5308a4d0922298c2ed8a5f0e86163c5218591134e099c34283470c5a1c8c34986a1168e0b445a587a1048217dc2f782870aa2084c3a2c19d0af90a1e02480630f420634143474384ce2d2239dc5d908bd1b961338a5f14c60d84521858f169113ae08082670d1e298452f8a630d0a15242a2834d068e117c0a885d9118a18b42f581390e4616442c78693134e290c35083e700c61e841208287882e02aa133c2670d1e29842a485450b4213ac1438491092a2934520836108ad1b8e2618ca28dc3090420b85c28d5f0bd433a428789d6099c2d085a30a8a0d341a386af050e1b5e462806502a90a1e143858d0d1e298453186850a920d341a585eb08d30af423446af8d1e298453185490a8a17642ed90288bd70bec27e862d0cea1c84298c7310e5d142e3478a6109e71264141884489d7099c2d181f50bae02f412f84ad85a607c2244c2d10f4200cc234c0ff10890b461a6806301610ab61788a24850f0a1c52f868f14c215a44b5856504ce175c05e825b069605f42d1428794be1a3c53085671482099c15685a30b420b441ee836114c61a3c5308a4d0bb60a1a168ca5f0d1e29842b4896b06960d1c16882f1833a09ea174c6990d5d0b463478a6114c628942ee8cb70a92151422a8c81149a10f45ef42ad94be1a3c5308567148215942a4838f04ce168452f868f14c2159c52083610b9617ba133c68f14c2297c1a582ad04ce15942b481e712d5099e13382ad0d1e15542c282e90bde17642a785870b1a15242a282f10af611a422b83dd0b520b445214469889e0bce2a4839085e30d2c347855505d217bc2a4834d05e2113c07f81e7072e2d1c179884485e3329c66385450a7e137c65984bd14b1099e34785550b0a0ab417485ef0b0e298452f85450a7e0d1c10582670b520f8c184844f1482137c2b38a59198e329c25e8cb2855b153c34785550c2e16142c38a6114c61d4c2a48545068e0d0423484890bb2176c1788a4d08b202f412f82e7098a12b466182ad00820034011860909972fe42398c96895b298c3478a610912176c52685d905e211a42c38a5f0ad2159c4b584ad148113162c3854f0d1e15f42bd84ad833a0c242d4448989120474178448b8aca0e5a244c11d050d11a62aa868f14c2298c51285f10bba0bc41434443820e0d963228c2c85e7290401c896a85e316142aa80490b1a1a3c5308a5f14c61a142a4854505d2065c10389a70b5208ec17c820107ba1b5422f8695149a1cd42ed84f50ce90ba61a58347068209ec12d825905b702e417342d194be103c53184f900921a3c53086850a8a0d341a385ef05a2231402f81510f4202e40c6824104be048408a828314b224744228513093214e438586950d46029c03882ac85a313e434285490a8a0d1c1a0818905f619d439a87370d2a1a5c37d86b9079e05241ab810108ae0b9c80842678d1e29845318545068e082c2d185a90a9e15542c3857b07c60d842f78a4d0bb6099a157cb7d03f2312a156ca5f0a7e0d04117840313ba16bc524428797be005c5bf42838a920d341a580fe84d715141a6834702a9099e5bf8347189a082c0fc89a682f702ec00640f98ba603e20b2c5d505ca053605c825e824b0874633411f87da328208ec5cb2029044e0208134821f0b9409540f98ca6136c80640f781760356020800c81a7140c08f8152814306740f1409f8a7e1012016c3410a7e0602014c02f005600b404f80a1031a) (ReplayFast.packedGroup 6 0x1bcc11589f70d1e017c2c18379159608942a4854508b216bc3ac853f157a0ff401f83b909ae0dcc650423b8d1e2b34565805f130215a466086f30e3108060d1805f844a01240cb868f159a2b3c565868500be2a6c24a84130ace08044dd819d1456177417a82b70c5a09a439042018476164417c82010b864184368405f844a13143ac868f159a2b3c56585490a8a0d341a5834700be17642ee85db14562afc0ce89bb0b222d2427980ff02a211645ee8863007a02f4075806b001a2fec363c023015d13ce1a6806f00da00ec057405f844a01240cb868f159a2b3c2a4834d069613cc3d880af0076017c46c806d09fa0bec0ce8a2b056e1b1c06086f08d8f062484d405f869a02bc03882250092065c2628acf15961a142a4854506960d1c02f89bb0476164417c8b191692080436786d50d361a5435d873501fe2f740a8867510c603ac080852917f605ac0b9893689e708942a2834d068e026c279819d00de01ac01e815089e715241a6834b14561bc43478acd056e2b3c17a8197093213cc134c6910db209a2279c68f159a0adc34287210c5a15942994225898a1a3c5668acb0a9215141a6834b068e08942b4898109e60674515815511b203fc43180c10b762f72299c549072913ce56587270f6213145678545069a0d1c4dd859116fa013427942258a8a0d341a382250a6613ce0aa88d8844b1b1c27986f3098a1a3c5668acf0a9215141a6834b130215f42a782250bb62afc22c80b101fe1ec44318033166a2d2407c865f16a50896279868f159a260415d86f3032e0892363c4f30de6065c3478acd0a8a0d341a385d902aa236429989810576089656783470a8a0d340aa88d905f613f40c4854906961c9c3d887171596105c11f8acf0d0a0d040ec86c70d921a44349872f0d421b9c33a80a9067201c4112823120a51c9e1a680b08a6714cc51584c5159e2b2c1a6819d137602c417987b08de71a3c2af81dd0af914ce262868f159a2b3c2ee8533023a3322299cacf098a2b2c1a38591042226ea279cb7b002e2f6a262c3470b5214cc262811d0415131629985a9068e1bcc105868f159a2b3c2ed8abf0a6613cc2d485a1098a1a3c5668acb033a26042b48549069a0d2c0588b470f621c5e01986f08de713cc29985a90d1e2b345658717033a26042d085690a9e15f466044f38a661d643478acd159e2b2c2a48545069a28ac37985dd16fe1c5c2d081a30b0a161c66984f30e3207740588b4b19821ec42b3809d15362ecc1cb8041004a0dac00680bb08b11c661a0822b18d208744fb471796fe006462646f38d1e17c42aa85a08daf1acc39886a88a671a3c5668acf0a66177436b8a2a8a6716a4103834b0de6079c29989808de716a4024858d15961a1429f83410aca16842c285870de6236402f87b1031a090420b85c30e361a5c35280a700e208bc20189f700ee2af2379cacf0d0a151429f83470682062427e82fb0cea1cdc34b86b90292040417384e514de041c56345338b5216343478acd159e2b2c34282bb047e15a4379805f11b213f417d85eb0cea14cc39a85c30df71a5438b46f38d1e2b345658569047e0aec2c686850a920d341a587b1082e170c38a86930e4618b424c86f181fe218a366c34b0d991b5e1a585a9040e1b361a384f58bb209ea279c63f159e151429f834706820b9c2728a6f0c8a2b1a234c34704190bce09b81f50b2201340378b7c85a32cf459c837b168d0ab6316838b0e4e0a1e38c86f284d7081c2d14267804a0032032c34b03c9018e34786850a9215145318a5f14c209ac5208413092a159c15682f300c6269c11d85910b861c5434986f104ce01941c5426784ce0124141884504d629041a6803501621e82133ca5f04d62904209868f14c2159c5318063134e1644342823b0b861c4c34886d105e6099c66485dd144a0be41a583470402065c13d406385e6297c3478a6104d629042b3826714c60d2c1a384690bba28940318a430b1e32fc13d81698d1e06742c1406586ae117a031c68f14c20a0c42282bd031609ac520849514be104c16884f30092019403188c50f420904143869f0d421a8c34886930d2a1acc35586e90e1605a407944f385a21a3c5308a6308d217745128283108a0af452f826b1482159c24a841304ce15141a383e704260d5c0cb819d071625ac37b823f03b2122634c86cc88d31a3c5308283108a0af41798a5f04d629042b384950826099c53186850a8a3324316858f0e4e290c34a86f305a20e2c244835707cd0b46141884504d6290401a82d10f410bce52f868f14c209ac5208567092a104c53186850a920d341a585d905e6269c11d85910b861c54349872308d218b2179c2f30d1e09ac2bd85510be2160c133834709d7067410644898092297c3478a6104d629042b3849508261a1415e862d0e461a4c244818b0d42231402f87a1048202aa244c04914be1a3c530826b1482159c24a8a630d0a17ac27a858f0f42018c5214333816a0032179ca5f14c6099c3478a6104d629042b38cbf0b1e290c2c889a70bb212542a4834d06960bcc024806300ca1e84462846909e90bce52f868f14c209ac520856714c6099c65f8591134e0d1c10842ad84d61d4c1b48a630d1e298452685db14be09ac520856704ce15141a5834705e6290c1f3804909120ccc6648591134e018c03287a1118a)) (q (ReplayFast.packedGroup 6 0xec01e8315045200b450e895100e61ee402b805500be16a436c80a518cd02361418881011a0c4c18a80810ec60034586868f161615141a68347066228e42ee83f517be030405c850b82a223b21fac283011a2204189831501021d8c00683310d1e17c42a4853f06960d042e285c9055612043fd43318a7e0d341a082450172018c0bf80cb12a10c660658062862b2c342a2853f068e0d0401d803d007e2e6480682e709ca2edc548864516010c4e0468081050622043b1853f069a0d04038818312a2032c0ac80630626003401e80a518110c4e2a2834d068e091405c8a3902a22f0c06088ec814b0d04038821b014902368278bed043a2872040c08d04da008c0128083143a020410e8bec81030234141888104da02044a8808515c614640418a1d063200944008565004601c43478b0b057a12640c58049161a1a142a2834d068e1ffc06585f900c618ac38f87210d361a4435d86b302de04040a888ed09fa040c0a58a910182090c51c426d869a02ba052c2311439023628587b9050622040468aaf006a02945918b3d0a7e10141fb8ae2814b1a3c011802500ca2cac3ff855d0af50236285826d0f721a3c585828311020af424c818b161a1a142a2834d06960d1c299856507ea01c40118025011a2b8c2058313143a02244a88519014a0cc411c89cd014228e42ee80c10c5a23b438f81510d3604043e340a58d1e2c2c1418881057a12640c580490d0a0d2c1a080a70d421a54349831501490c4e3478b0b0506220415e849903160124342834b068208d405386a10d2a1a4c18980a58e46018c31585f9055502361fa802500e2142c2998565050622043dc826d0d1e2c2c15e84990316012458686850a92022c0468951143a0c6411a8695014e0294296841101d6017c0b884e70d762bb434d85db0e3e18b234ac68f16160af424c818b161a1a141a586a10d461a4c34a87230dd218b419c85dd05f228e405089cc87eb15241c886dd013e142c3dc868f16160a0c440849903160124586868515c6111450e8077046a2e8405383f507da1a8c5d2869507aa1c2c02f84f90a7111161a084448a171ee41418881031601244c88033047a1bc428586930d4202ac05280710db9142e11e80330d1e2c2c15e849903161a142a486ab0d921c8c07980c9072a15940eb862b034e17e43ff426d8f7209b428584110816105402f8ae3155e152429f839107aa0ff2136c283110208e44e6826d164d142e3dc80010d1e2c2c1418881057a12640248b0d0a9215141a58803006a00cc55789911016078c136806b0da217642ed850b15d91b4608e8bde84db0d2c01989911016078c0cb8035155e14cc2b2868f16160af424c8b0d0d0a201c0508a390bba1b44136480b8a7e0d341a08025004e06cc5c48183143a01cc4a84807961a15141a6834b068e0bec17a82ef11da28e454881510142045401281b312a22e240398a1c9007062c07a80ab0d561c9435048018a920d2c0f283950de11ffe2a4853f06960d0424282ab0ff72bdc06780628e7b130c58046dd869a02bc3dc85490a7e102c20a841115c62abc02f83ff07aa0e42145cb0d05f613f40c486850a8a14fc18a828b02921ac435c869b0d2e1aec39b816d0ce2144c31f84e516010a2e18a868f16160acc58682fb09fa1a142a2853f020a2c04272863f201a19c4145872d0e7a1b723fccb0d05f613f41a6802d12a203243478b0b0d0a151429f8c25176604140af8b0109ca18fc806867118d21cb414f869b00c61b74159828a8fef0d340168951161a1d8c3478b0b0a92151429f85d90bb617745768a3908b2175c3fb80e908660a7c12184e5152240340818c088fef0d3401689510a7e109458083ff020a2b8c5c88c1507de30423fac34d0696152407d47f3a0e205223f8c46d15ed1fbe39487ed8e1e1ab211bc2370b851fae3f287e706f61fa610e8c648fcf087462d47e5843a315a3eec04304cd1d2e2b5874a8fb7325c1f68ca68fb31a3c5858ae50b5e28823ebc5dd056e1abc297862c8e2f0aa430b414b85f6052a357c5dd0d5d0b4638b82d118ee0e0463e47598d1e17bc2aa85a28e9b1d342b387588e9b1d3455747d3869605f23e8c53902de1f1438247cf8a721f3635587250e111f2e34a86a281af15241a580d720ed1f1e35d816e8f8b1cf435d47c181ea1b5c0a547bf807a00b2234c4690db11c5e16883830e2d1d0e64c8cb508d6332a36cc6d90e862c323d8c0b10f711e8658684690db11d662b689908ea732141e08cac8e9b15a44bf474b806e2d1a3a4c5ff15ed1d1e3478b0f0bfe2bea3a1c593139d1cee51185af15cd1c661a583470682009c84e471786fa325a378c68f0b062c2c4408991155e15b401c8b468db3163c2ca89cc898b1a3c2a4834b03c60e442af857a84d3032c2ff8bfe80bf017c2628acb159e09a42c8846913751b4631686d90e621c82134c4c500be08ee625801d17b9089602f84c515962b3c1a382131376164415742018d321a9a02fc05f03420474100822503ea1a3c5668acb00be26042b484c50eb22b3c11d8269197e197c66386d10de227dc1a0822b045e009401d81c7048a0032378c68f159a2b2c02f89810ad20854110821d175a319436ac02503891b462a785510d9f12b432a42698d1e2b34567823b0bb62afc02f84c506821bcc2be854f045627dc092865f0682) (ReplayFast.packedGroup 6 0x12c408c8045026e04cc2588119020202040648549069a0d2c05c80fb062622040608a390486092c03180cf15ee0c6434785490a7e153c30b848481af14fc0648341069a060c347854901ae0094440847f0c2a1ffa18cc53f010203241a0834d0232011409b812d03061d8c1dd808b00190c4e04080c900aa15241a6834b01f62d7418988808233020406480550a7e0d341a0817f12a2046458081050a262d8c1b288810196018c18980c114720c6461685890486196218ccb0d0c8a090c54843138d1e2c2c15e8499161a0bec27e818900aa1a141a681470d661a44354870701ea14e405187b0823302040648549069a0d2c18c8313068214fc04080c9069a05fc4a885490a8a03340658af700c604641988aed084a138c24085890c22195208cc31304d20464576833181862f0a189c3410a7e0204064834d02fe25441a3815d02062a441988aed06ca220406183130c7e0b9a1b2c08101921fd2198c3410a7e0204064834d02fe25440818a9104d215241a58119063303ec4404119868214fc04080c9069a05fc4a887630a9203340658af700c61094240861302310c4e58682fb09fa062402a868f16161a141a685db092219c439787330e6e1a4434986970e0e1c0435c8539088e052c1e4822507462b8c20587b084d30d1c1a0858905cd0466308855a81032c3417d84fd0d1e2c2c342834b068e0204348872f023209a42c686af0cea13d451c4269823201541a583470682084c4e68269062607ec5b2431384d201541a38119042607fc4e6426982320204348872f161a0bec27e868f16161a1435786750d9a28e211cc47b0546186208cc0810d222c343478b0b062617642ee8a39047209a402a834d01621ee458684fd0312020434886b3062617643478b0b0bba28e411c814b009e089408d8aed0a920464845423982362bb41a6805501621ee437c8b0d09fa15242a2834b047203fc22f888106ae0d8402f804f08220c641e7431381021a4408d8aed069a015405887b90e5e1acc58682fb09fa1a142a4834b0cea163418980ff1102030451c823902320e5c1b0805f009e0c6636c8b1f033a00cc4c84239869a0d2c2a480ff1102030451c805501621ee455786f10472067402689cc86270d3402a80b10f722c3427e81890a8a052c027822507ce0d84134caaf069a015405887b90a920d2c07f8b27006a220208dc34d00aa02c43dc872f0dfe1acc58682fb09fa06243478b0b0d0a15142ed84910cea163408d814b088e013c1ab83e70449046e2a4834d0696030c08d4239869a015405887b90a920d2c58f8035023703fc44041198de60d3402a80b10f72020434886f90d662c3417d84fd0312151429f811906ae0d8402f804f082205245b583cd020240341cc8b8509ca1cf208cc5490a8a047422f4081961a0bec0c480550d1e2c2c34285490a8a0d343548721010228e4141888109320af407980f1018602c457687b9006600d44c88aaf0236065c0ce89cd009a08e41cb811908bd08e611c835706c2017c20886fc82371a141a5834704f6079c08cc5d90aca18b2040c68f16161aa402b82831101015e15b8189093203040784055961a1a3c5858049050622040c58499057a09a451c80550626015402b895101020a0c440818b0ec615141a6834702a2040401e811906320034548872d02360c3c34d8b010d76144c0b64319961a1a3c58582691472177417a80810ec61a1401e8119001a2a4408d8b0109de1914338428b831613f4060814a80ab0a0c440805712a2033457b80c904d228e402a80810ec615242a2853f069a0d1c38f8481017a003401d803d0a1603045e18159171109a602b895100aa02043478b0b0506220415e849900922c343b185490a8a14fc1a6834708ae1c7c134811d0b960c64006803b007a17ac0a888ed09fa0bec36b80c315da0a2c06480cd01962bdc0318481084a090c5808657152204141b2428b868e15141a680810ec60a0c44080550e3e09a418c800d007a0544476803f0bb2015c4a880490516018c14f824317d6040c5484319816a02f412283310d56018a134c05712a2020414188810ec609a43d0800d016a091418c8bfc8f43015c4a88545069a0d1c01d803d007e2ecc0a88c2502b223b43fc8bfc84d3015438f845700ae2544040828311022c343b1868f161615242a2834d068e176c5768459017a0034801803d007e054447687f70e92040c0828a911602090c212806304d22bda3a4cc1d0c4630a238fc68f0dbb158415086d18ba2185a2f5c34d0696079c057899100661ee222bc05506960d1c379827b00aa157c37985650d1e2c2c1418881057a126434285d90b9618b42f7857b0e421a4437c84570d460d842f580b5048a0cc403186d10d5517ae586805f09f20d5c04080490ec615141a68347001a400c01e80af0dba054403783cf0b1a083222bc0550de61594040868f16160a0c44082bd09322c343b186850a9215141a6834708ae02f4006803d007e054447685eb0b1a1e841f0805e8daf062c3e046d18d1e4372355c68f1616152429f8bff09021d22351c68f089e1a562e485ee8a5b02cc1fac03d00190cce39286aa80af015c0408763001a0c5629f834d068202d405c817e862723b427e80c102961b5c07840a58dce0ce2046cb4b01d62f7a02bc34d00761efa02ac0810ec60234199834d0682)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c0de8b3c8bef126420b8241031a159c01a80ab07161a9c37786f68bd70d341a5854901fe221401c85450722117c55a8aef006a030c593405780ae12ea27dcb89037a2f4a25dc767069a15141a3815108d300f4223444580720d2c1a388ef018603045778a3b06c209ec0ce806e881f00e41a6854506960d1c0aa827b11de030451d43cd959e00e402a81f50b2616a46648c7f02822f720dec53f07ee06f20a0c0390a9215141ab84410281027e29f8341013d0d9601c868f161e15242a2834b068e09ec22f82ad9476177c577426d89b211f2132ccc9189609945ee41bd880a2b9a0a0c45f15dd027e202823115ce0d9402a4057813e015c57340838e1e1a9202bc0030002015434785490a7e0d042d78a2304621c640de8027110a298c83582ac80731a3c58780550d0a176401c856500ae0a0c442818b057a126431687230e4a1a840a08049010609b43dd8241082e02ac0198995013e2b9c222836481070504024868f161e176402b8283110a0af401c85650d0a126431687230e4a1a840c5805500e2059c3dd8083010a1cea0b3c241082e029a0a0c68f161e176402b8283110a0af401c85650d0a126431687230e4a1a840c58055069a15242a2834b068e055447787270f76090420b814100e2009405380a9009a013c01a8033139e2b3c55a89950142139c2fb414180aa015c39387bb0506221429f83410282059c013840504621cea1b2c5af1445059e0b3809d171203ac5c6416796ba03ac5af41418e4e1eec02a8417068e15141a6815511de1a3c58785d90506221415e80390aca1a1424c862d0e521c3c35687230e4a1c240c5853f06822c8c58f8b2701e6050406485390306059c4a940578a9217ac1c8868f161e0d341a5854901fe221424c82bd0bb200e42b286850c5a1ca438786ad03160d9406480f30bd61c8c39287090e421cc437c8545068e0d5c351846906c22b3c1e68155016223bc3dd80570066013c51d89952142028a1e6c055081e1d9c342834d0a8a14fc1a380490a5a054447784fb0a720f341cc84e1160e12dc25d8c1a88d31d9c34285d9007215941a6834b0a9203fc442868f161e0d9406484430a8a0d1c577836b01861b9447743658bd61a3c58785d9069a0d2c2a480ff110a0af401c85650d0a126431687230e4a1c5402a853f06820e44351847f023a172c2f78361159e103c315836514c60aac2af857d0362288c11b858d08d118ae347855d0c2918462e286148bd71a3c1a580390b0615ec2af811d03c50ab6242836480730d3415683470a8a00e40aa8151007a1d9c223403980720ab62a482ad0a1f0e5455a42ad8506221427983570d1e2c3c15e85d900aa1a141a68567055a2f6c01a80eb0f761b1c5fc44f38a9213ca01cc549007213ce1cb82d1156900e62878a3b0d4614cc55a80550d1e2c3c2b38cb317b61d9c1a685490a8a14fc1a580ff168e221401c803501d626543dd8bf90fa602c405784f320060f540598ca709c2307425f8b068aef11ac23e8afa855b104c2b384950559143e34782610b9617c2286c61906c9142e2ae855a89eb14fc201447180aa15241a581e7072a26543a58ab488af07ec62443cf89fa052c1e786748147028c02f4447817200321b2c74706ca2bea221c18b057a126407887ef0c59104627e82fb0cea051c1e7c73707931c3c35c4365819e2ffa09bc13711ce234408488a4826f04dc497810515150cc62dd8c1c86332dec60e813917b50c4e1b083e68613042461642f18d321b12046c05f0b521b6404642bb8ad20aec112d0650b8505ee02a868f152615a44b84137820e040c4a5411b823622f2099c2d903e1046e5118a17088627aa06bc107185902361a38b7d04220206040877900a61e3a040c04f00a222ca02ac545069a0d1c02a808102aa23b2040c055069a0d2c1a3834101020324058909d0f722204046805f009e2c7c0758b5c814716a436c8b7c811b1a3c5858341068e0d2c04080c9213a22041a6805501621ee406b8b0d014602342ed85dd15da28e41848aaf0de200d458f804d05e22732046c0a306820d1c1a580810192427404688808147015406b854507c60f942c6868f16160d041a3834b0102032484e8881057a12641a680b10f722c3417d84fd03121a142a4853f0bb21a8c33a872f0d221c1c39086290bf2120457b846f08e22de45a180a30a71046660a83c716c5035e08c8133160213748288119010204cc58084d9026e0d3402a80b10f72035c0258b1e81af0464080811b15da035c3478b0b06820d1c1a580810192427444082bd093204cc58084d9161a0bec27e81890d0a152429f80eb028e1acc34887210a661594316862b0bba17e451c8481048e1fea08dc68f16160d041a3834b0102032484e8881057a12641a6805501621ee458682fb09fa062434285490bb6030c08d81470d221ad435487210d2603d43168701006a15942238aaf06ae0e5a06bc341068e0d2c04080c9213a22041a6805501621ee408c81331602136402287630a9214fc006813702f600cc4c885330aee11fc06b8af7019a25420bdc34d00aa02c43dc8549163e013c2738224826f0d041a3834b01924274440834d00aa02c43dc85490a7e2abc01a8b4308fe1fc459e41338232011404080c90ec6152429f834d068204cc28785130a1a2b8c4a88af70306022c0bd847e8267) (ReplayFast.packedGroup 6 0x13ce02e84710aa2153c1a68545068e0d045d2803f008a0e9c1d780ad16ae054c5c885a10ca608445d88bb705ce02340ff82d90d4a19044d744718a7e0e641fe407f8b420ef41ce405d8aa2153c02e807f0076010c5bb84f30b4632a40ff847089e715442a781f508e31b3c0218041182a15141a3834d0076054c29f834105ce139465781190456021c3154119982a32bc16c85450a7e139408c8677195a158462f821d088b278c32089e88233015408d85af14f101fe02e85510a9e0d342a28347068208bc5d2803f008a02b45ab815300fe168c5d881ff023211c432983ab011a11144dc447197220d1c1a08bb705ce0b644cb89b10b6226aa08cc081201616c42d689bc80ff0d1c01f8b570a9e08442d083d300362e7202ec5510a9e0174238803b00fe194c258839f0a9e168c1d083ed16e60f1c64c407f8a8a0d1c1a6803b0082054c2a785a307320f9429f834105ce139408c805f0d2613cc06b85b100fe021c35344f38a9e168c1cc854507ca017c279850c8d27017c56185ab156d04661cc85450a7e1394349811905b2130c5398a850b562a2a353c3990a8a0d1c1a68153081e0f9429f834105ce139435386a90d561ab4320864714d91ab656188d7158a0bcc3d746ab9352191c4db46a98732151429f84e507ca2e146168ccf1ffa07fc4d4810911fd1a9e1cc85450a7e13941a3834d02a60f9434981ef02320b642618a8511922a2417987a28233046461046a5935a190c4e24693970a0f1c66744718a9e01742d1868f176211c401e8693201a2e642af8561175a2e842dd83ed15be26f40a081fb023a2e52349c05d07320d04238803d1722151429f83470d4911c61cc847080bb153c34783470d2600ec01e805d0b4208345d886a7201a2e642af8561023a2eb45d081410b760fb456f46a78d2600ec01e8b910732151429f834706821a9617384e5176e143c16c84c314e51a4e0fa85510a9e0d1c10885a1077a1a4c36781f521761514020834706820b9c1a681530a9e08442d083bd0d311a6e5e182d917cd1a661cc85450a7e13941cf839d01af035c34bc5b10b5e015206bc11b0b56279445d864701ad1a4e287839c8d231e543d580790f0111c62a2854f0b460f9429f8b57174a2ec41e3840317420fb4238462b826e15842fbc677195917ae03a80771219143e1f68ba08a1b2e142a785450b460f9466783c708e113ee49e893b0b5a2422279c6411575139e2a8854f0caa04a432944bb958a2b0c2c889b688e3017c55c84458b5626d42c88aba879b27b455085ad15390f0e09187a8872f062406182b901e90d964ed901b141d0c6614d825f0646037a156c5010a9905560c8815482d30d3c137820a81fb0bec33940a3893a148c2a6409f8046023a02bc2bd093214e43e680f08073028c01c854901fa151422f8aef069a0d2c07f888500ae23bc0618bcf164e0e445e9837d1569015e01c854901fa151422f8aef0d1e2c3c02b85df14760d9402484f307222ad40b4809f139e1eec03083cc80af0d341a5854901fe221401c80fd0a8a117c57780570ece0d1c5a58bdf018603ac4778bfd02a2008c29640a381fa1a3c5878055069a15241a380b10f760ab456780a304220c641cb85a1156a161c2b38ca718fa0f0c5bd40a3959e273c02880a2863315941568acf069a02c43dd818d01fa015c03880550d0a0d1c1a0858d0b521b8410585a10e361bcc2c3870f04561a9451181670fca0f0c10e8c5e855b03f42a283e70b1a01541a680b10f76105c120818d01fa015c038868f161e1a142a48341072211c455a856705a21b84379871b04561c3c51186a50fca1f9c1be80a881fb015c03880550d0a0d342a4854506960d1c18c856501fa00ec020804302a623bc0c480b10f76090420b840f0b1a1b8438d870f0d4a02a40b3804f159e0ab407f8885006a030c55a84e715dd103e2a2834704220f9404642ad80ae03f401d8b5d00722f7c2a28041068e0d340a988ef0d1e2c3c2a4834b016203fc59387bb110a00cc01a804f009a265455a8acf139e139c85082ac81fb1d9c207800d069a0d2c02b80230a9203f4442802506321a3c1a0844504fa0aac2ae857d039612ec0d68bed01d62cd225dc1ad179511161a6834b00ae008c2a480fd110a0c643478a630a1a1a3c2a4853f08fe12142eb855d0c2d103e20780390d1e2c3c1a6854906962f7c07f8885088a2bbc2ef8a3b048a02d418a8a63177a032c4a9440f80060d342a4854506960d1c07f8885088a2bbc06188ef0976055218cc3190ece15241ca836886330c6402b8767081e11145ed800d00460a0c5a38bf901d62212222c0390a92151405e8458881f1a3c58780550a92103a18cc68f161e01542a48319081f159c28743198a8a015c01d8347069a01040a9831911dd0d9601c834d0a9215141a5834704f603fc1b2845f147622145ef80c715dd05065d98bad0c462ed204fc34d0696152407f888500721a3c5878055006a17dc5a58141164d015e1a68549069602bc3dd805701fe2214222840f09f6027c1ca44fb80ae0d3405787bb0d1e2c3c02a8ab50ace027c5d68b47013a2dea04fc6f3013d11c62a483910d1e11c42628582888b2d74593809d171106f61ea803f00d1015e02b88ef00920d3405787bb0d1e2c3c02a8549069603fc44285eb06ae17dc55a81bd0066265422284fa837b)) (q (ReplayFast.packedGroup 6 0x5461a0822b0d520d1c173807f0d9a103c0a883e90d72046c6144151868e0d0417385530aa20d342a485450a7e1a4c10e8c090cee0b6435583a31516130463180bd0866097c24280db02a204da366cc6f19ae03440a685510a9214fc12f83650d5b02d405e847e881f011c2a985510a9e0d2c1a083bb20a2103a355c0550072153c2d0805f0b1e0492354c34706820b9c5db822f175a2e442af855d05b22e645da821d0cee27aa353c46b084518ae0e88b22888b008c35a414d84fa06ba069c047001901fe06980470aa2153c03f8ba5195e11142af85610c56329c656867700aa16ec65485a303ea1a9c35481bf03da0b4c0a646a9995a322c2a4853f0d322fcc242847314211a9e6568c8b0a9214fc10a86970d322fcc24286a6888b1a3c1a0822b18be0874354855d194e0194299844512ae257c2b389608d53317c10e83410456011c65685490a7e0d2c1a083fd0d321214155836480ff14fc1a0807f0aba158411583fd0d52019429986ab0d761f6c27386ac8d8f06ac0e88b3c8d5b1ab42d586c593ca190c50d46bb940a280c359c64107411aa62ae85610d1e1fa403285330d2e1aa42d6898515be15b454e44cb930a261c2b3897482831a3c3a6899281a30874637407f81a615440a080d10c56132c03f86b3037e02e4273825e8d7319dc2dc46b5808e154c00646b38c56157c02385490a7e1a642428365037214cc3558677140a1ab43ed46ab998e047c27a43658d1e0d9203fc4cb0abe330c812807f211a332a27ac68f140227fc2b389ec8997157c023868f0a9214fc10a8699090a13d435585330d2e19dc572805515ae2a842b384ca8d5f263481e8aa88d5b1d343ec46ab808e085434c84f50a7e152424280250132157c2a985511986409405c85330d56049c03f8433199632ec2dd84bd15b11aae82a855104be06e435485ad0c8629d2354c68f0e9a2b9227ac53f0a92121466b8ca1023e300c239847195ae16b456840d181a60504023868f0a9214fc1a58341045613d41fe8699090a0aac35480d106cb0d9423885fd0bf62762238c68f06ca018c2ff8a1081a30d2c1a080470d320aac29f8549090a40945ff89d7140a280c4fd864101a202e423889fd024e2422354c341008e08ac34c853f0a92121434987e7043a1a5c33b8bed0d4f11cc56b4699804605cc04c4693843a31b227ac68f0a7e31bc66b821d07fa047c5008a050bfa06ba0a0c5510a9e1a3c2a48341176e13d45da822f0cee0154349821d0d2e2e64572855f175a05042dd85670bde2ec4550908b0b411a4e2878a048bef159c4c5450d99a232ec3518c8489cf0b4c0f94471808e154c2a8834b0682103a222cca703a22d02207c25f200a0aaa03fc54f00fd0cc632386450071034e06980588613054c56e864315b501662a2853f09ca0d1c1a082e7061232bc60a82d90662329c207844500b1103e1a0822b036a15842fb817a86630d042af855d04560e9c65643098a9e046418485450a7e13940f9834706820b9c16c8c2118220fb42db83310abe15741158c29074f19dc02c43098a9e0c2408c8cce861307cc61685450a7e139434785490a7e0d041fe811f0b6e16ec663855f0aba08ac66b8a01140a27f42fd85fd021227ec4eb890901b6121208dc2d903e5046636d85a281a708541a3834105ce153c08c80d30b42168c1de90c70d3104662a2853f09ca32bc60a82d90d2e18ac0a940d38a8a14fc272834706820b9c08c80d302361a5c1fe815285e7154c1b3415394e629e43208a76823707a416c821d184230242af862b066230441f689bc82330d1c0fa820d01a607c434782d9043a04746108c09184a157c2b0865f0e920cc458440d3842a011c2a98bb7043a31bc012862b001a023618a809880bb0f046054047808e15442a7865505a61a9402e404780ba01c41a0822f01a6153c2a28047007a01145bb84f5044202342d183e51952414c0ff805a811b41f402e40598072285c32289ea808f017429f807100b2153c2d18047080a023206bc27d205902362a28347069a00fc0a98071015a0d04173822f011a0eac11080d70236016c3cb88b713c21abc0268b84811b15141a3834d02a601c40568341005a08bc046822100b604644ff8a030f2e0bcc45b41198b561e7403a890e80b7267c2d5899a808f153c02c85a3068e0d04173805d00e208bc0698c1509ea32bc0238ca90442046416c900b00b6277a02cc05d00e2153c1a3805909ea00fc1d3840e80b311c41a3834105ce0d3402e8071005a08bc2a28059007e054c273811b01ae13ec50189fd0612278206bc11b01ae16ac50944e78442017202cc34706820b9c02e8071045e034c0238059023111c62a785450a7e0d1c27283ab007e103e2d0821081a701740388341073211c411786a7007a139c069840f0d5608842868a05140619044fe440f8d4e00f42a78347042216841de86ab0739034e02e8071069a1a9c01e80ad09ce0d041cc822f08e2153c1a380d302521aa42d1840f0d561ab428686930d5f07a43218a028d5b26f42d6899a8d570fcc02e46a98d4e12c401e854f068e408c10846a780ba11c42a8854f09e6314c32946a5844207ca279c071068208bc1a382e709e60fcc349c22113c113ce1cc85450a7e13941a68071005a08841f984fb140a280c4fe83098c860c2202ec05d09e6010c315c53f07f9) (ReplayFast.packedGroup 6 0x19046694701868e0d0480682e68def1bdc62d46fd80e20d344fd890b00ea02bc3cd414180fe01c42a8854f0a7e0d043808c9f18da08a420283f70dfa050432a46fd80fe086c5018a0519ae190c824440f881e1bf44b0856712ad1c062a4853f08fa01fc0388341045208841b2827d0e6240b4380473b93fe164450147318a7e01fc038840513f628342d58a108e03316c2358c628bef1a3c2fb87008e5f153c1a3820d04160f642d0472787e60fdc64546f198b60a245f745f78d1e1bc481e85f68e33017c2d68a948e031bc4553856912f11b8e38086e318351c0626084bd18291b5e5f1801d189d1abe02a8aff0c862a12356c4b108451a9e32f864c8d372aac55186411551184e33b864e8bff130c1d044718982108a207c68f0d5909b6011869a82a303ec36b8c9e81f71abc38c40d395ca28042d68ade81a311c44fd407f8aa2153c03f86550d1e152429f834101a6158411582e5201a2e640a880d1049e02d407d40d18aba15840a885510a9e1954172900d18b63194136827d0546184c37b80d084db154c023868f0a9214fc30c900508fd05462a8854f0caa0b948068c5b0ca612c426b900f18bd03ee23f861881a715442a7807f0ca612c432a868f0a92151429f81510abe0b94136840f08fa034c1278249062a02d42f8845901f61a9c2ff8c8f17de326c5e9846f0e0117fe2a4853f08fa1514270855f0aa6153c35785ff07d20e8c2d0836b071e1c9c39085bb204e32d2393c68f00aa2be42b38aaa8bff0094023868f013206d42ff87210b561c8e52285fd15a51c863478af30bfa293a380c43f0c462ba207dc5490a8a11641a6834b01f614fc23e8c9f19762f8c5ff8cd1087e11b449f8a4b019621c236bcc8f08de2fba357c46b08e62fd2353cc970d4e32ca355c29f01d11a4e10a81f28c57329c3ed83a0881f02f4069c553004a034a136c5510a9e194c2588bb5174209b45d284d70d4e2ea2136c5510a9e194c258900e82a301fc2a785510caa194c25882e5201a31b462d900f18be135c3538c6282830b9480640d18a66019436b81410b5a1bc203fc07f0a9214fc0a880b901a2157c2b0826d04fa0a7c0dc84850d5614cc20787010c56050432086770d261aba38cccbb08da2ffa380cc9719862fe437fc67708e61822207c53f0a9212146508cc719ae300c239840f0de3262481e8aa484db03440a880b9008e154c133826c8c5718ac0a086770d2732ec5ff846d193d050634780550e9a05042b58ab28c5717fc33b8423197509b6068856102a201fc02385530a9e152429f8341176e08bc5da8405174219dc1dd84d9175211f423583650d2e2b5a068c3410456054405c807f04da1574315806501a209f415186130d561a4c37886d7035e316a36bc6d7035e1bde5f6846d18c51b5e34786d68de3325c5fc8cb308da284450685ab0df11a4e3f38fef043a1a5c5f6844588da0dda068c55d0a66154c0238065068208ac2a7868f0a9214fc30c844508c211fc26c83bb07d2034437886f70df21bf43498a188dfb15a42b589f08df30ddc64b46f792ca258c320895c8de30d2c1a38341043a1b9659a80111dcd034634780d1198e103c356ca1912be1a4e2b689ee8c572e6410e855d175a18ac0d5426d868208ac0a880b900fe011c2a9834b04da0aac80280470aa6153c2a4853f176e2e645da84051742087433b83bb09b22ea423e846b142109b61a0822b02a202e403f85490a7e09b422284850d260d9464f8bff0d5632ec2368a11141a16ac1bb46ab8aa6154426c84328d271a4c3f38697043a2fb4354c47306ed111605c844484db011c2a9854f0a9214fc5cc8bb5080a08741b2826d07751a6e059817301d117fe347805515f215a44c7440f8a9e1bc20bdc0b32009054603f834706820b9c0a8840f0ac21a6c35582d902f607ca1b7c4c108da108a0bdc5610aca1a3c1b781b902f616b4546896f0ada14cc533436f8bfe0dbc35446ab8aca153c3478549068e30a4608867700aa16ec61085a10b460f4c1ec838f1816082c1bd811d20962aca2ffc5650a9e1a3c2a48c9f0cee015454985bb0ace1aac64c436f8d9a1a5c2b2854f0a92151429f836f0cee16b45478641150a138c81f83a30832299c2d0838f19960d5c32f850c86df15942a7868f0a92015454985bb0ace29a41c7902f199617fc1b7469b881e15840a8834706820b9c03f854f19ae1a6c35686e50de316ec66785a107a60f64643801b17091b9634785490a7e2a342fe85fb147e2a0414f84848daf283c4ad856914191a6e34d801116a51b3e2d681f28d5b15942a7868f0a92015454985bb0ace333c355ca690d9e1682354c0630b5a28fa207c1510aca0d1c1a082e70d1e0d2c115840f0d5a1aa413e86e50dae054420786ad068e0d0417386a904fa1b9429f834d054605fc309807f0a920d2c10e86ab17da16b45408929019a03ec42746e585b2302436cc21d035d1b5e4f389e50ad207944aa46ab8aca1a3c2a4805515261aac2dd8567024a29a4367c3d3071d1b3634b8a750b5a29e2356c341068e0b9c63780d1029a1aa62a8868f0a9214fc30c86ad04bd103e0a885650ac505461a3834105ce152429f81510abe15846638c1d1986325c33b82d9081e0a7c2428bf908e62a0a207c68f152615442a4853f00c6097c2ff80b5090a2a0a0a8c1510aba331c60e87e90235))) (q (q (ReplayFast.packedGroup 6 0x32447d487c1073a0e7c259841b06be101c00a8709050e0e223cac1650f2a0a3c14c90a68f830f1c1e08df90f823ea23ffc261033d1fee67580111b6d1fe61f786a88fef0de41ba47f588d611bc77b47f19ed61fbe00f8e968fcb11ac2378f148fb3171c32d47d78baa02d43e6c29f04bd1f1e14f81648f8300f41a8800c8f7f0d445ad45c18b8207dc2cd47258baa1c923dcc6990226085427347b184ee1e523d7c41b073d1eae0fa81a48f4307fc1e3859c8f3f3a943cec0111ab1178e31185e30b1e15ba3cac5d505ca02e412e417b808205ea3c7c3710f030e743bcc3790ec70ef41b3472585ca1c923a6c5d5016a097a3a5c4b1208d1d2600e8ea48e8f12fc211473d87de0dda392c423057712c432e423f847e0aea0b4c30302d1015e0c58056879f06241e74721831241a2208c18908211c4634587d68e1f01143a4439789260e5a18cc0b506311c2e390805481fb1a2407e42378d1a08da0a5c18902951a0e34790ac8c5b1a2c3164149831205220a3c189028d19be34386828c531a2c314418d8d1219ba055c18d0155029e0c680a68b871a342e140f5831603d2078c18b01e103be0c580ee81e7062c07946718d1219c233ac6890ce919b6344866c8ce71a2433946f58e1e1bd2361c70f0d851b7e39286de8a731c4429c47098e1614e2383c7090a711c1638385388dd71c1429c43398dd60ce2374c6e906711cc61a8900282d7061c0b5416d830e05b20b7c18702dd02a60c680a882e3061c0b84167831a059a370c68d0dc111961a8846481430b1c050472f8d2e4152058c19501610d9e1a88366815b065405643b786a60eda0c1c18f030505fe0c7817e86d70d441b5442f86aa10ba1b1c35106c510c61aa843088670d5421943b386a60eca1ddc353077503fe0c980fe876b0d4c1da43b986a60ee2381c587205d18f6347863c8c771a3c31d46398d1e18e231bc68f0c6d06060c78180815f065405746d38a061b4a373c1d706721b9c364c7250d911bb619c85390e061bb2391c1fb03dd1bf625f83a08ddf0ce437786ec8d6b3bdc79d8113816605cc089469980821a62262c6f3005a1a3c262857c8d57018c34b83648c5717242ad4607995a11ac65140c7805a1a3c2a4853f018d018e031868f0e4515ae01386aa8ac71a3c02a8ae50ace2a8227dcbb508e62e32221c72707da2e921a6cad514e2190c56b4309804e03a20a9c15306620c2218ac65f198106ee33b8054829b2cf40078b72828300b482240f9805a1a3c0a68616818f17447fd861680ff088418a4047923201d43cf402d805a05040238553017a01fc0dd800c80ff050403f8071008e154c2a7853f080a031c39386b50e92181a063c07f0a7e01c42028141005a011c2a9854f069603e43a4834d018e15940f2434d8aa2153c11cc2e50ca903e603f82210a7e01c420283410462280c502854f068e03e417389e10472190c2d1899b0e76333a11cc141017a15441a3834101f20b9c12e802d04721594063819d0e5d03e60a085510a9e194c07c86b50ac508e6032802c80c71a3c11c901900c508e62fd8601148d00b6016853f00fe01c4202855f0aa2153c27d82390ca61ad42588727069a18aa11cc02d09f60d0403f8071045e14fc20285610abe08e4207873d1986331c33b8a048473088403f40598d2e0d32016c02d028201fc03880470aa615442a7853f080a01643a480c709b6194a063c53f00fe01c42028341045208843938a05140608e42ae80c7062908e611c8c64862b32b435d8cd6818f14fc03f8071080a1a3c50081410aa21a141a583410bf21d1c37e8315055615ac4fd80c9048603642f887311ffe274440c84250886031c4fc405980fe088429f8071080a050405e8341045215441a380590d6a0b9c12f827d0ad6181e03f860707ee3282303c34706820b9c30382d907ee3042303c221068201c411485f793ca16ac4f5456b940a280c4f08643035e31ba02cc07f028215442a7872700b2194c07c856389620e8462f405980fe088402c402d82820d0403f80710452011c2a9854f0a7e00b420282210e9617da016c565068201fc0388229044200b2299c5bb193113ee2af85328997188c303434d89960d342b6856915390d363478adf0ad62a7a11cc07f0e4e05042a780f9198e1acc653402d8a7e01fc0388405069a00b40a0868f0ac614cc207873d183a13ec0ac823917f11d2e393874989b20eea3a3c9d70dfb1a3c50285fd14011ad60a085510a9e135c32945f78d1e2564500856913fd0c563478a050bf628020a0c07f00e2152429f83410282157c2b0847d045e0c5436382210bee0fdc64f8365037214cc20745f780fe05042b083150442157c363834100e208bc29f84050a920e5427a431580fe050429f8071080a15242b0847d068208bc06885f703761ad418a86970df917de29f807f00e21014068855f0e7a15241ca85f68e7b0fdc64b47238e462b5a37cc07700f21e0a207c68f081d132e34784ca8def072c0d546c7992e330c2358cb2828301fc0a0855d04421bdc23080650df21b1c1fb8c5a8d8f1cf43638c968e7b0fdc03f46f980fe08840388341046214fc202868f13fe28044ac85690df11bde03f8141044201c41a082310a7e1014347834d0c3209f415181830dfa06bc37b47318a7e01fc0388405008e154c2a783bb0e4e281450189fd1ffe) (ReplayFast.packedGroup 6 0x16ec2b887b10c463692438c1cd06a200344a881ef0b5e0f1c459895f0076258440d8e030bc6175443882771c0d25864aa85d510e2178c13b8dd492bf07bc2d78951039a257c72c85e30baa21c413b8e5c92bf0ef41b3837906d610d44a8881b083e1084718839b0b6522ce01e88b292bb19c4298893092b711bc20f49599db200446c645b38b7615bc2fd85b292af39d40088d2c92ab368c0208dd2916707bc2d78951078e01044598da092a30fcc49fc221115207ba49ec0bd086124ee1b584350bd120460fa88108f571eac0f840f786aa03da49bcd7f00223b2a48ecd5d12330044754490f983630641a7490b8c4615d23ffc1f5078216542c98fa91f5a188c2b885e503961ffa47fc6230bc923de37b88f091e71bdc0e688f18db606823e0c5d504e61f02476c4a720ed20e6235883891b3010422348a58abe229246bc831074212fc7a448d18022349a462c8311ad61f961c083728f5f3d2400a8d388d3320c43d783e907061a6469347af87821ebc1af4389871202cc3f248bd9a72004474148bb88d60dd2459c3bd06d610d41a8841f08d611bc6ce852d1c4522960ee81c490e3069412e81f50959210e13b825a905711bc21b47f984fa05923c0cf930513007c75241cd8f02000c41581cd051221c43fc81ef11520fcc71b802500463d9c1428ef68ff308741108e37004a3d9a144c7f91ed208740d781f304fa0a24169874d1df11e06421882b0f020e741f687f08f03210c3c0882b078202f44388f6a90871e04415884303de07fc45288a9873a164c2db48438f0220ac11088a9073a16bc1f681ff108522a63c080bd078e08843c0882b11521cc44388dda915321c471b48a587da0fcc421ce371bb602f43984833908607ca3c0c82b039a3dcc1f688310f023db2415c1cd03f607bc10e82211056000c41988710e920094440ccfb0022385a432ccf70022384a419c833004a009c72688731c4920ce7208f9f00460fb43548f029057219441981fb03de16bc1e081f105a620ac2a785d305020fb415dc2bb074120ae41585d303f607bc10a81f105a607140e5819b04c22172415c1fb03de0874415483390d220ca439c3ed0d5121c61f683a1096209fc2308ff690cb07ec0f785af0782073443288711f4e0fb435480b51e1521c60e6886910db0074762486b9f3e0fb435480b51e0521960fd81ef0b5e0f0410e81f105a607344328f951f4e0fb435487d71e1521960fd81ef0b5e0f1c11081cd10ca21a61f6878090cb39343988df690c739043988de490c3218400a80111d2921866a3801f1a19217e162863890bb02f412e485790ae3db23fcc025004e38e47b987f91df1216e1f7878090b3008400e8eb68f031e041b94857802a353242ac46106e9214e6a280111d252146009884f803a343a425c01d19e1204e26484cf0a9909fe2e98432839b073400f881304fd07360e688131d2a00446a34817802a34820e6c1cd102e20d61f6839c902f204c3face97002235220e6c817078e0ef40e6881306a211ac3fa8ddb004e14b41b58f3b086a073a414ce9d0022353a32cc1ef03e2085416981c904fa18242d886590741204e0e681fb03de07c416985af10260f0441482d308d611bc3eb8f06902707ec0f785af077a204c2358833803a004c68948298cb2108a383c5bb0ae51ad6010828089f33d3c21f8e8088cf04b40c8814f0a9910de21f841e8503007475941cf897e10820e6c1cd0502087442441cd8502073c21b8833078230dc61d821d08c6119c0e68d46886f1ee4140c1cf0c7e1ad46178c331eca0f0441883f107d613e41cf8ef3096611bc20f843708761c1c38690cd0e6e20a42dd85ab0c12180c140862c9053166c2cb81fd0ce11ad60e781fb03de1ad42d7478f88d620d235ac3c11051073e3c787b9039e20cc10e839d07da0a1435a41cf843a11ac23781cf0d6b0e741cf81f307e612c425f82d30d6a38da424c39f108f07cc422c4b110870b4c32b41cf88d6310461f846708c608746a481cd835607340f781fd039d210615e86ec8cb312c432bc6590aaa195a419c21d03de164c41985b68f7307ec818478f90823d9c23583ed0f1d12de25b83f107410a1e2dd8287070e07dc0fe81d289f30e741cf83e907e612c425f8e350f723cda0e9c3c503a50e1e10f86810b690a1e2dd81f103de16642cd830d042e13e417781d3877e1bb43848627050e15bc2b881d3070d20ee0f7846b08de088471f883b1bc60f1c2d7483b90763c02420c8411fee1d22420c46b0e9120fe0098ce0907b0fb41b845af873a16bc2cd483b816a1cc2361c6230add0a1614481ae84ff005468642198d860ce20e7c3c5077e09fc0d781ad0432073c376427f850a09fc376474b9e92390c78381130e961a6241cc7f7106f2004088483590620ddc7c948338736108a418c3c1073920be24f8638905b20ac6a280151ec920ae01088298026355a413c379086a0442412cf391047007c73e482185a609f412f481f86f60dd240ec38106e9206e25f839f084220661de843506d5205e1de881390020daa407c1f5101e20460e581a0901f0ef42c9836706f215ca2f1c3bd06d60d9c21a83790bc5202e31185e6900f004474648038fee0d9a216c27704f236e42164801886a107a3e0c2df04b9106e7d48f590782101e25f839e84f309e40ed81a2871311ac2318467192a)) (q (ReplayFast.packedGroup 6 0x1c122f1cb5300222f9a069c5e30d1e034a2fbc5ab1435143e1ce83a1077a0cc480f85a889f7188c33b860489eb2d040088bd689e730f40098b388837278c3218a1484a717dc4f04237940e28242ee89d2829b32ec33b8cbc811b0d5c010886080c7331c33b8cc280b30164016868f0af60de4129853f07fa0d1c11b8063011a1bcc105805b029a104e1f68372829b310c0fc8b72811b023402c823700c605340a0408d846e018c129814d0a7e0ff43f38609011905361f6814c87eb0fcc287415382820232068c221043a2e62046c7e70d763282031c68f005a01642be857b00c615241a5839103c601fe1ee82070b51018e11b868f005a01642be853f04a60ff426283dd0b420dac2aa8585011a02bc0318ba119421c9c11086ba80c714fc1fe802d0d1e15241f6815307ea06dc0138617090a0344031807f09f50fd61a8841307e9054e29f834706820e24173815309e62eda209c545068e001c03480b905d50236012803b011a1cc211bc25300b208dc1e6cc4500262d0211bc68f005a15f40e586f3085a317a02cc2530a7e0ff402c8c8b194e15245a0839507020f3210fc3bd0b510166129853f07fa152402c8217872a0f3202cc2530a7e0ff41bc865907da016427a86bb0c12331a02cc65907da106c29f825307fa00b439780590fd208845d68025038a085c02a86990d85085e10b821f162e1cbc2c6868f0d0a15241a584130b5a08dc572871d0e261c5429890cd0e2228bc3e980ff137e21bc17c82bd0ddd1b0e66380550cee1c7c66140598a7e094c1fe872f0cb20fb41bc841b00b20e042b185ad0d321acc5a946998d1e2b7c1a8802d0a9214fc2c285a10b461efc2ad83dd0ba61734850847d145a2b442ee85fb19a119661bc841b06a214fc12983fd005a1a3c64b865909ea158c3f385ad15be1a642c287bf0ab6326c2e68623193d1a6665086770e3e327a32cc6970bc6159c02a8a1b0c123284312c64303e518262c281188bc71a5c3478a190b5628822d9cca70b63322c1bd8c78883715241c7853f04a60ff420d45af8a8a0f8c2d044b79942321c1bd8cc680b7103c02d89a2881f1a5c4de85ad137d0e1e2c3803f07b20eda129c38704a61524381838f0835016602c840e88370b441e6c3cd0d2e27bc2d589f2870f1c0c016868f0a920e442bd425386a6161c2d1853f080a010c381838700ca0034016855b03ea0fa420d82530391106e20d84b38fce07ba20dc3730fd607ba032c02500c90e1e2c385a1070e106c63e83d900362dea20dc549071e106a1c3c02d070e07142a4838f0966315c6328c5b081e0dec38c83d900362daa1c3c549071e14fc20283e9004a022c01182d1070e0dcc62d43878a920d2c83b83470682106c1c387e9120e06bc06588148967161c1de85a08837087420743f18b0e0eda1f5c2c50c750e2627f84e483a716ec2cd410b839a074c08582bb83ba229410a88f0850f087447b410b82160f041cf84b11066042c41883ed003e0874752410b839a042c14381ef11520fb447b8f92850f042c10e81fd9aae004475141d383a607f441883ed002a35e20fec10b03a63eec7d383ed1189074e08581d303fa0e741cf83ed097e1eba0fec1fd078212dc1f6839b083631c463a828683fb0f1446b41d387e2042c0e682bb03a622a41f684b3109107de05c87250082155c00641d3857607f40fb81cd042a087c0e9839d07da1a5c2d885af0ff225440e686090c0a11bc1c486230d320faa2d7cc730f29074e0e983ed09671ec43ff41d3896e0e8425881d30a9e15441c2c2e50cb9074e0e281cb078a0f042c98c751f5231c46b38707070a074a15dc10112a207bc0f884b3042a16bc169854f0aa20f0415d83ed07361d2c2b8c46f084512ce4a881ef03e2196410a85af05a611ac23783c10e95118e2dd86c287e3042c1f8821d11e50fc61f888310f1e3e4a1f8c3ed0f010a1e2118463050d0fae3d88e50870f2fe45fb834e83ab128407f410b839a042c0ea838703ea06840e581dd01720fac216891c87d7206c2168f47078b11ac7fb438783de085410e85af114a0ef41b5843510d620ec20f41d5821625440e68351001a07541c381f503fe06840e581dd078a10b46f2803b1c810f1640d842d1b9a00ec717438786a200340ea895103de085410e85af114a0ef41e3836706f2218c41d881b107a3d1a0eac951007a01040ea81f503fe06840e581dd085a36620eac1ef042a08742d788a5078e3662085c1cd10e207540fa81f703fa06940d081cb01720f144ac85bb101e15c442483870b2e0e741cf868b0c4e18940f484ef07e20fac37681870312042c60b442d843a06aa1e2c81b096e16cc1ce839f07da0fac25983c50b7615c41c3868b0c4e189460686ec878b02d413b8eed1d1220ac7b041d590e207340cb863f20c607c40f782d3043a087c10b85af077a0f1c1e2836b06ce0de405c85b3085a16ec38385e30ade166431382ef0ce21ccc39c86c90dde07540088bd8885b380c7d08cb1196610b40a184650cad16ce1de836706f20dac21a881b083e1084237839b0b6602d4776487192a207341a8800d10e207d40ff81a50342072c459895f0076255440d8e030b7615c413b86231c0d25564aa82770b7615c43118dd492bf257c40d8e590b7615c413b86231cb9257e71882770b7615c43118e329167040401e804112aa) (ReplayFast.packedGroup 6 0x107c65e411980b205b431181191932326c645811d039904660b6837f0ace189c066849506f215940c3811883130de41b385b2830f015428880590d0a0ef441a8ca9162a165c2e0859b0d0213bc17c86ec82db14fc1fe856700aa0334288849500ba1a1458d8cad193e40941bf8ae109de16dc386831b0e7e19ba090c0590a1d033602c80cd1952016464c901d091503362b383790aca03342cb83bd02330d9c16840cd86f203341de859506ce16c408ac69903dd036665783c1190d03361cf805d195e159c1bc80590a8a03341f08111086a036465586a30842328a06cc435005a1a3c31185dd195a173430b861508c2036420e8ca281b310940c38656819b0de41b385b080bb0de402c868f0a8a14fc31f811900aa06ec06c86430c821994333865f00ba033408a83e11586137c090839f0d2a32aa090c54500b20f8429f8ac309be0154016868f08520d7c30a8ac10bf60e7c65641158222048408a843506ae1a8c0b68461083a0e7c651416d80aa00b43478af10bf61844210850c824318fc2a2853f09be1a8c08ac39f1955033602a80590d1e151429f8afd151a2b242728121024e0f941f0810111d225340248111063a146c0a4835f0d620a0c57987c510fa03340b6405d8376036432f811906f21a3c1de859500ba27241b38059068e083408e856280bb036408c80550c8218fc2a2853f068e0d0402e810109ca0b9c357405d86f204641de80d906ce015402e8517022a01543598c78822b09ac0dd405d83760de41de80d906ce017410f8495081a19943428705022a419c0c4421f96260f0458a405d80ba30520c4c63f06f204640dd805501b2190433286670312197c10f826b87060f045a0421f8a8a14fc26f8055005a1a3c63c8c81078e17242f7814906be185446f85fb0ea506261de88e106ce05241e583c718f104560dd80d90cca1254342840d0dd61f1438683bd0cbe046402a86410c7e0de42a485450a7e062410f84df0d5e0d9c08a8753128a19e42fd816d15e20324240421f81b206ec1de811900aa19041bc85490a7e087c08a8121128a0c740b6836701921d4c2fd848515e1087e1de81bb01b2197c08c80550c82190c31f83790d1e1abc1b387530bf62a04215835f0bde29f41ac8c8083131ca431f8059005a151429f85f90c520acc15b818909be0d5413541898d5e29540c3c243146503660dd811900aa18fc1bc802d0d1e1a142a2853f1612125410f84df15fe0cc428886e3151e04042cb8599077a1034276836701b206244758115129e061c0c5c5d10c2906260c482f700a61fca0c3c6850a9214fc0c3831d0dd61f140b680c908fd03662a2863f0a7e137c57f84ed0dc6040402a85110d1e2c2434285490ea619e42fe85fb14ba2bd424080c901b2036c43f894f031605b41788538843f1a3c08c8b090ec20de40dd802d043e0f342ad85c90b2e0ef41b387530c46158e65583c119010f362aa81190ec200b42ad863f00b2162a10fc761079906ee08c863f00b200b4654821f0ec2158c57f84bd196a06ec1358cca8ac71a3c08c821f1612015431f80590a8a14fc26f85631996188c2fd8cc915ea17241af85ee8ac7151429f84df06f20164016868f0b9e326430a837b06be044463f421f80b232a408c80550c82190c361411982320de410f85bb0ac5122e1bc805906f6122a2b1c0590a7e405c1fe86b30ac516a633b86028a1f32641c08b48843f159c10f811889170d9c63f421f8d1e1d9458780590b76087c1e6867719950f3631f8059005a09ae2e7861c843f18fc02c868f0a8a14fc65a84df097a2c0a08cc0590b7632a202cc119043e01642458cae80b3016410a85a90232087c02c82150682143c34d82d305b2305405c81ef04d62ddc0fc85a3188a155412f822b03620682135c119079a087c13583dd0b65143e0fa90bb00b113ce5a3801117b5087e02c8215043e1d2c3048ca0843f0fb410f43cd84d60de4016868f0af509ae02c8347068213cc13583cd0b4616841ee820b0de608aa1e6c26b023201641a0822b0de60f343a585850a1d09ae1358b4709e6181c1ee800f16f5181e02c82150b531b6c2d444f384d613cc08c8ca7043e04643ed44f38e4a1bcc27987250de6008400a8b308b5f06c411540d5804a0352135c71904d50d7e2a2853f084a137a135c48b04d5087e02c8215043e0e72135c35f04d6143e02c821503de07d42d483bd023e0e72245c059042a1822135c11909160d7c657811918f216142d7826b0c0d122e08c835f195e16142d083dd16ee003c5a0435f86be122c28782d30d371a4c02c450f82321a6c3a58cad0c4619dc287469b8232016410a874b19561b6c2d483610eb1143e2878545023218fc29f869b09be18142eb90128a1f0464287448b86be15242454725a09e016234dc68f160a0cc454942db868e0d0416d4607804231122d7c1190b5d0d7e1af8725023218fc2a485450a7e1d2c65586a309be11f434d860719150d7e392811900b208543a58c7919561b6c2d48759077a10d41af474b80b208540f781f303ea0cc480e85a88e4b0464392850f995a4094287472580b20854347862315621894559471980b21c7c82746c7805a1a3c23088090d8d04662c38059042a046238ac6230c051c4e21d841e846f1a3c11b4711817a10ca361c1f30d331a5c1d0421f83de07d410f46598a62))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbdc38f822b0d1e00b430b85e300ba0d4c2ad82d100b20d1c10680d100b607ec61a821d055e197c32180d885ef178c02e8353005a156c16886770dae178c168867700ba0d4c1a0811d19a2197c17b8aff20a20ec41d6872f055e099e1158267045d0bde02e83410b7616b42d580630de608ac50183ad14290b4602e8059068e0d0402a803900be16441d283a915ba271c34b820d142e047411586f304c909ae362805481b301741a9802d0ab60d1c02c820d0d1e034402d80d9048617c417c8c4c81a301741d283ad01a108ee2b988110b3508ce21f8420835b146c18e87e283570044681416d9112240408388fc82a701d41ce41418292059c3e586b6823f136c172865680bf09ac02f40d181a226dc4e2858f138503460fa8ff90975031e0e881aa80bb031c0b681a700ba03443f440c780ba031c0688cc702da069c27a853f06820ff411587db0d7503460b681a7068208ac2a280c70a7e034411984e502da1c04016868f0af615241c881a709ea01641fe858b20da17440a98697023e0e9c81240c7818e03460b684f50a7e0ffc11d82d1034e0d04114805901a2050450181ad19310b461fa84f4847714fc1ff805d09ea1f6c11d40c782da4034119804100ba031c168800d01ee155c2ac8cb30d8e1ab432942d182da02e480642338082031c016868f0a9215ec1c88351088d05b629f83fd02d9046602c86f3098a1cc408c416d82da08ca11dc059197e0d045d6822f04420d92119c05d09e505b61cd86f309ea05b417b83ed00262cf20b6c4f50de6016411d84c506ae1bcc1a38059041a0e741d083c7077e12c411982d30662195c0b6840f03dd08ce0f981f104661cbc0fd90b2831723e44c180750f0d031e0c583410456062c06381f506b213d402e82d1005a1a3c29f83fd06ca1fa482187e686cb06b4501435989ea0fb425942d180b232fc64c9017028106b61ce858f13fd062e1a38059018e083427a8549004a1bcc02e8c97072a2eb465f83ef073a0ef41e0836718f9031e02c853f06b2062c0d6805d07fe0b440d086f303662eb465f8727018d0b460d6805d004e062c1ac802d0d1e152429f82d10afa06dc0d98365100a12121b2c53f07fe1a3c30c86ab056d06b61ac802d0d1e06b41b2857d00ba0b4215bc059056d0d961a581e2835b06840c5834104520d6402c853f06960ffc06881e5035a32645d087270e7506b60c584430281062e1ac802d0d1e152429f8025004601741c781a1039601941b2857b06f2062c242847f0b9e185c13e81ac8317062c206837506960d040c582ab0e16016464c86f10b222942206cb4f00222f8a1c7c02d0d1e0d2c16881e30af90d961a58341004a008c230818b055613d429f81a100ca0e3c1b283fd043a1aac63643cd80b2332c0ff8b8286cb0d9464f902502810e3e012904e86b30d041ac802504560e3a0d6c1ad07370d2c1a383410dc90e3e29f83fd00b5062e016868f03150dfe02a8a1b0c82284a1b6ca89020623921afc29f01bd0d6629f8341080608bc02d4315836608aa17cc05903f6332217bcc4507da310a178c059005a085411081250daa2ec2168c05908ae32fa15bcccb03f6313a157c0390bee280a141ccc30b761662135c0550b1e00e2132c055007216ec18a42538546185a10fc1010a8a14fc1a383410c7e130416c84e305ce2a2c36786ae819f249448b80cf0fa90626320892e830f00fc00640d98d9a094a066c03f07aa0eda063c2210e75017629f83fd030e036406680c700ba15942a4839506ce0ef408a80590a662ab454e865f0d2e212408f41878aca15241ca818901b203343b18835193504562dd83ed1539036606680c7031201742b280590a9215141f0838f01b232041e085bb152903662a2805907c215242b2838f030e0a0c08a84b103e20b4c198865701b1061e02c868f068e2a5454c8a9704d617742b489b3030e28a2063c18900ba0164664802d0d1e087c23080c70bae02f430a8ccb0c4610bc21a85750bce072c13081a304c9031e02c80c70e85087e02c83751931062606680590312326410f86a3055e0adc02c802d0d1e11843088742856f01643518cb50d1e200c1b084230bde12f42e38cce855f062410f86a3022210d402c8cb5018e1d0c20f421f80b2062463f801f17b9062602e856500b215242a28189043e1a8c1f0838f04d60a0e2c98595155909ae54a85911531087e06381890b961a3c2f7843503f604746218c4f188e085e235841e8313017429f83fd0aca15240f78215042d061e2758972819b322c0668cad00b232a402e85bb00aa15bc2fd8374819b322c02e85d1005a1a3c42a861480bb0d04066853f07fa034c115822f004a016402e83790aca1a3c2a28187195216cc64585bb02222b7c21a818906da0f9420f8af30e62109c651418781a6085402c868f030e405c2dd8b09109216540f74187830e034a0ddc3e506cd061e10a81f3108a0e820b6c05906960d1c1a08ccf03f63142090c5f90cdd046615781fb03fe2d9a066c0cd096200b4347811900ba195c2e686171fe604840b68c9b07022d2a0b6c16d17a6004459e416d8a7e03341fe856d0ace0e045a08059068e05b40c3839b15c226142ee8595145a13ac4de418787da2ae20b6c3bd1069017602e8ca107022d4a08cc56700aa01741bc8565023212dc66b81110c4617ec21a8cd30d46) (ReplayFast.packedGroup 6 0xf54179437f840a0152101c20300a90da62b0909086cb009c15281c886bf11b420f43598a3e10121a7c55f038d0d361ec820700d50c960e38325057e00b21a5c1dd0596068a1a3c4a9094a0da21a0c36b07720d9c251851f09fe0162051c51d01450cc632f85e8862b12f41d043078cb219c217bc50902a90bc60d282c703410b6e24d848485a307740d042b78c2e187c159c49f0c790abe16680de855b15e40f340a3893a028a0c1c2c1052d036e19380db0a4a060a14bc2ff00a90a0e0ee855f0b01062e60381391791011e0c7819306bd00c60ca87b3031e1e0c03c879b04d6032c02380c906920cfc15581b10062062a135c195031e064c433876b00ea1f7a134c5d7085d099e2a785a284cb126c125c52300b108fe26b83b8846f175412e421f8baa096a0f6c30705d507ae0218589077106a6307885e82d3127c31d41518a5e14d429b8643062225720a6c2cf0d0504961e983f081cf172c13a825881c7038c00180e6823b14042828430823302bc03440f983be0a5c0e3402d805a425206cc02d08cd03460168812814700b41564063805a028a02ec02d02d1016e016888280b300b42a64055805a0d3a01cc46b06e100b602e80390b120d4c016903a8073016c2e580630072178c02c805b0aaa01741a3834100aa0b4c17382510ba20114068865f1996036430986b909620fa41dd40d980b200b410a8125044207240128bb081a301741a0834700aa0b9c022805b0ba20b4c2f1806300b21554016868f19923344132857b0c260de425883bb07d20dcc64d40558bc6018c01c805500b20344664859104ca07bc10e8c690de631340098b4a81a3178c031803901f20cc402c805b00ba0d4c1a0865f05b230842e880d1008a332c08c82670bc6018c01c80590cbe036420c805b0aaa0174016868f0a92151451085db0c461ae45058cbf07d211542bd8361076d046603180390bc6197c02c805b0ba2332c06c8419005a152429f8215024a08845d880250392091c14f848117f611bc8198a3081f3018c01c80550bc601641a3834101f233242c8826513620834379822b18d203ee10e89ea81f31a3c0318a930072036420c85490a8a176c22c8a7e80c7016c2e885e300b619dc03185cb19a1018e02c85e30cee332c06c841900ba0d4c1a0865f043e30a402280b901f20b4c03180fb0232272c15b81e904d6003418a81a082330164665802d0d1e0d1c0fa820d0e8a0a0a07dc0b900b2332c2f1865f0a921514704811880c7178c07c82d505a6036420c8677043e30a405c80591996197c33e867b005a1a3c1a385ad0b7a16fc031857d039603ec12b827d035231b437981b1041a0adc4d040fb80b6176402c8ccb0bc6197c02e8b1b0d0a0d1c13082470bd2179421a8491205610e43769039056608441e689a481f3016c02c85e30cee332c32f834101f2092c54785ad02a208ac4f440f981b2178c33b805d0832087c614804500b2332c32f80f901f61a3c1a081190b5a054411589d5046e177c50f41198d1e2c2451b85df15d503ee016868f0af6176402c8ccb0832016c2aa85e300ba15242a2845506c20ee425886a681f301642f186771996016c0318283151e07d415b824b0349036602d85d701b1018e2dd806281b3036402d85d10299036601c85e300b2016c06c8cb50cbe172c65b40d98bae016a069c36d1291017e08288ce80b7016c02f80d18bc6016405e80b9196a087c610405f80b2016c02e835300be049411087dd1761017e02f805900b6178c58c8685068207cc16982d705aa097c13e80d10456319c069826b055e190c5028409047e06a2068c0590bc61c7c14f8ccb0cee015402c8bfb19962c6434786850a9214fc64c848508e60d3457c8a11081206c411f898e80cb27a44f5864113c5017e02c805b00be0474664802d07d2178c06880d90de61c7c65f8ccb09f61ae413e821504420bc40e480651761036602c81250b7218942f140d180b200b434780390cee332c30b871f04fa319c09281ae80bf016402d85e3068e083402f80390cee332c38f904f024a03444d0405f80ba0d4c016855b00b20d1c10683ad00be034602d83e900b2178c0688c67024a1ae407c82b681a301641f4834b0e3e332c35c822105e22ec4012811903cd017e2f181f10662190c4e3405b80ba0d4c016855b0bc6034419880d90cbe190402a859100ba017c1d2805b00b20d1c0f5811d01f507ae2f18059068e099437980fb841a103c0f6405b8bc60164016868f068e0d04115805b041a04741328c690afa087437b40d98bc60344198805d0682036407d822b055e0e940f589f481f703642f180d10662152429f80fb04d21c7c0a8848515e909a606c85e301a20cc4258802d0d1e09a438b815084d3178c02e835306820dfc547822f02f609a207dc0d90bc6034419884b100ba00b4347834108c218540a8837f151e08bc13480fb053e09b20a8c5e3007219dc2dd80630de60adc0f640fb805a1a3c2308615151e0b6c219815081b3178c01c867701a20cc4258802d0a9214fc10a821d0b5a088434b8a8f05b6036438f8bb5004a327c0e4829f090a2bd421980fa81b300b43478c6d0c2a11841bb8c5a81a3178c02e8353005a1a3c1a0855b05a20bdc30b871f04fa08ac068811d01b20abc1d682f9942a16b457f42af8e5e0aba06cc5e30cbe1b6463440d18682)) (q (ReplayFast.packedGroup 6 0x12640c2818f032204ec44884f1035a04dc2888539057a06543be850f00560ba410080f4829706b40c7813b014a06440ae81630296075e2888136835b063c09d86891259058e0c7813b0322224405285030a960d24249848f092e248c492891f026e143c0b181ad0c76122c3078913122e017c17a80c1056a0c5c39041ad8a1e063c494815d032a1df419f85650af223d401982b901561a8436481d7034e16b4115890482c7063c0ca877d032222442a38049009e0c4c490415d831e06543be815b882e24a20a5c0a5031e064409d889109e2061438687050a721cdc365906704020ba449480a5031e064409d889109e206543be85030432152c1a485470482056c2ec863d0c72017c2b2855d01fa163c2c8892102da052c491815d12260ad4145841500920c4c48f415d831e06543be8349068a057402480ab006609ec0ce88f482bb0d142a3821307ce06741b0857e8297063c0ca877d032222441a280c30bc2052c48980490426065c0ce88f500660ae40ec415b831e064444883f1125904ee0ca8191014a04143b888cb082e09040c781370d0e04ec28985030432061402f865709de33342dd8cc502b6143415e84990dda1c3433587290c59056e0ca81910ee22d4401a8033118e15e4453413b8322063c2b340a586162a140c9830b109a02945438535032223240ca87a3031e249c0c2805706d903c60ad841704821bb419c813b027e020c3f6816702b203c20adc24102b5015e1208499057a0bec02b815b82c605840ae833901061fb4280405785f613f420b824109320af4376853902be056c10081670272015a052c5350616064c4268191119206543d1818f124e08642a58349030a158c05282b9056a25b45138a85026e105c28d83070c7205341b685f914ca13f424b81ac860f064c42681911192063c49381850bb217b453d836d09ee124c183453586161a3454240a5861615a42b18535032621340c888c9032a1e8c0c789270432152c1a48185068a0ce449880a5010614c4364854912da00cc2a2863d06da159427e80fd03b22a140cb84170b2202ac4d680490425152618585690ac614d410c85488ad3063c49381910acf0c7409b456383220c2c464818f124e0bec1b64549832621340c888c9032a1e8c0c789270a96061419c89310a6215245328545029915263f68083092e10522a2c5d906da13f43384535832a1e8c28bc24115090c2e10c8195031e06140c884f30a2e040c1768785061614ac29a852f0926125c24c89411266251c1fa813709d614fc2a486ee8a7f152c0c782b9056a23ec48a85ed029913ae2a58349031e1d0439c866f0bf218e42ec854487eb063c0c88311026d0c2e0c785170206064418588fb026e13cc15c8195031e040c3c2823d00660bb40c2868706220fd419c8139010602ac20b89448617063c28b8103032a1e142798219030a064429f830b065e0ac415e891b128e251420b8137061a17e430789430a2a19bc39f84f50e190c360c78191020604dc0ca8785082e0bb42a5818510be13d44a486570bb2335433887370cfe1c32185c5170206063c275830d0616243448d81b10a9b0cfc11544eb8a2e040c0ca818f0f0a13ac2a4c241128913ae28b81030a7e06540c7878505da13cc10c854b030a1bbc05283390e720ccc0418415126613ac4a3814d0bb213d42a2c671129113ae28b8103031e061429f82ed128a1bbc39c851705da040c10c818f03220d1427a894901fa19c42ee8591122a13ac0b64415806a105407ac0f5027202aa29fc18f0a6f1a344a245178322145c47243f5806608f41fa80f48a2f063c0c8889d061e13cc177851711c60af424c86570322063c10c8ccd026e14dc0c78191113a146c34481950eee06144708241082e1bbc376872b0cd218b228bc19109e6086432b8ccd0a2e331429bc5bb11c114ce2f688dc8a2f08640c881950eee2d4401a803311aa15e4455450f832a063c3be8241125114360c7819112560414466405f831e064402f4503831e06440c987c3020a1f52280c167027203c227dc8e30206251a27ac10309fa2522279c18f0322064c3f081030f9108660c78191026e13b426d88c915120bec493851b063a06543d18687150a16b4120841700ca064c42681950f46063c4938185067e08ac117807102e228f40d8896d00660ae405487cb0dd105c606582b1043205c2276c18f0322191c32180d289b7063c0c8864100bf017c49644c598262d841e38c1e857f0afc15544bb88d610da25bc11109670de441e41ed8a0607b216ec0b905ba097224ac2c9094e03fa248c2210b6d122e16585ed0c79121e228845300b1120e1e983b8890316143ec4467878e0e7a22bc2770b9617d222ac35301761c3c26c85550865111e12e82bf04bd09fe1ea83b484cb16243294183863e06940c181a2823b174c08e85d304fe099421844438892044221cc1250a3e0ee2215c55d20d9043e05c810e885341041b34427832a0644034441d84ee068a207c47d01c5103631785f08813197c2ce43f5866602921f8c2fb0ce10f362a585410ac212121dfc5cb04b50ec61c1837b16750e9e16181c687370b1c15f81c6812f081c0d24095812a000404b41558a0605520c0c4870a7a120a06dc0bd0bae036c12f906f0646060423c839a81b7175c05e832701b606041cdc52108650e3e260842085e7) (ReplayFast.packedGroup 6 0x1940c7819101a5032e0c7819109f502fe032818f032228f448b81051185029601f83b880cb01942ea804b0b0a196a040c5610ab5019605f818f032204bc6158081014a032c09d80650c8e03d209dc541032a063c1108b8f02ce025207ac0650c8a288a065c18f032204bc0658c270cee285c07a822107422e3c10c8c128197063c0c8812f1846063c0c8812f0ba204ec50b894b043a032c1508c06827704ec110841a8277063c0c8812f0cf619f45888185032604ec0328927109a2a2411a821d0cc605c460382a1147904ee32182f8817f063c0c8812f18560cfc04080a50d2604ec323822f0cee01c405f8c2682770b5416b818f032204bc611854b0692064c09d8c270c7205043228661029621ec5828499042a2c440c2833f045e1ae4038851908161f420a0c18f032204bc613804b0a9615041a48345067e064c5838885161e188c15e81410bae243c2bb8c0e82830cfc1158193110a2c440c281a702a640440d88995006608f4373413b8096063c0c8812f0ba204ec583854d054240440a9413b8ba2063c19f86450296032c150822a8197064c43d818f032204bc12f8a59016a032c5f440fb8016156a004c195031e002205fc5f9031e06440978c2b067e064c04080a5017e0b5c32188791292146c0b786bf0dbe08ac0d382a114ae0ac414640bf831e06440978c230096152c2a3833f0326249c464884d15120c7428d84fd0cc605bc35e9067028e0524061804d009e29ec4d68a6b045611642cf85d1027502962e580a50102063c0c8812f185602fc07d8215028103ee0c7854101f601c42f58221080a27f207dc0fb032a063c0c8812f171e02540b58163142d05ae2a0816784320ff20b1c18f032204bc3218677184e15840b38c068283063c0c8812f1856020405280bf01f60b5416b8163031201c40b585290a36239c5808141009a07ba0c4c33f045d058e0c78191025e30ac0b1894a82d7063c0c8812f1622061419f819302d621ec580824102e229640df822a82d7063c0c8812f1856058e19f86770456158461340fb809616341a4818f0326249c4268a8b0a360c745428241082e03ec0b786c10f961bec05485c3006616b42b2896d13c606d40f240fb831e249c19f807100e608bc4f140bf814a02fc0528081031e06440978c2b05aa03ec0b14167843a28520b1c04b0bb2063c0c8812f162216341a2819310f6239c58384fd082219d40608737146a0f2413b81490092013410589c681f702fc2a0864301f6156c1a9875f07fa16ac3ad40fb831e0644097804b0b0e304c1d085ab15fd02fe025818f032204bc5458a850eaa156c2c39009182502960c78191025e30ac19f80a5180e02fc07d8641045608744f440098012001404840fb980e0cfc11580fa817f063c0c8812f1856191432380a5180e0cfc115821d144502960c78191025e30ac0c980a50c8e19145df8885017e23ba0a9cb110a9615041a48185068a0cfc0c9890f096a12f425c8c1306a6161c2ad85610abe309c31d8c0f08fa11ac57b8af910ee090420b8499108102962e5804b031e06440978349068a0cfc0a98587182612f448780a510b9054e0c78191025e152c2a08349068a0cfc09d890f097a304c1a9855b0ac2309c607847d0cee11ac541413b86aa02f4808855b08660a7c1e640ed8b0e00fc1ec83b88103063c0c8812f1856065409d8080814b09dc0b14081831e064409780811855012e02580a5031e064409781950cae30ac076813b8276191432087a682771e9432387ba81db02940c78191025e30ac0258081832a1e8c3da86430f6d012e052818f032204bc09d804b01da304c0408153165902061de83b90b1230ac2138c1f032a06441a28b610422013c0ff8081115e19044584153807e010c5b0809d171d03b61de819503220e64262806f03ea01a401d81ad171d012e0c78191025e029460f813b032a012c0fa81ff16c20624033404b814a063c0c8812f0276307c2a3804b0426304c1f28049165a0e7c0a98b110a2616742cd84ef030a06440c9841702ce1a743e587c50e1205ac0b780ed065a0c3c0a087c28427063c0c8812f014a084c5c781ef0433010c0ca818f042a023c012821d180d084e09d81ad80e607ba025c0a5031e0644097813b068a06b45b08211009622b20d6c427031300ec01f8b8f02a6304a0b1cc05003a2efa0aec4bd073d05461f9839c8277195c052818f032204bc615813b0297052c32286431295052e0c489268277063c0c8812f014a30ac4a4892d0c8e254a07ac215032a063c1f4809500ee2e3a052c14b02ba15442a7813b0322029407a8109032a063c083876d113e105c120868d03261ef410c854b0692228c32d813709de0bbc66683110b76054466284990aba18e4450415d8276064405280f5021206540c781070eda227c20b82410d1a1d3c0c987bd0432152c1a485470296228c27782ef026e195c1888ccd0b1e16ac44a889702a2124c24784970932226444d889311420d8431c860b07c20e942ad4151831e064c0c887bd0a96061437586ed21860ac415e866f111e22842fc885e829704ec0c880a501ea04240ca818f020e1db444f841704821a340c987bd043206142ec88a309de0bbc33887370e1a124c24c8899114217b44468137056a054209dc0a50322063c0eb40f5832a063c09d877d02b60294281814b0a1a))) (q (q (ReplayFast.packedGroup 6 0x4862eb871082130e342214107807e09fa082c03f069903e62ae80f88207162411f4047816a011a07ec5cb20b9017e013805e80af02d402b40f3894a122a077c4a90299034e1a88346819f127c0d440cb817a09a2060c5d7202102fe2eb885c815712c423084328153172c13b905d05a61eaa053c2fd04f5020e05a825a80cb11cc1ba405f8ac20aa40e440578ba20a8c12d404b840e0682019ce4f07da395a015c18f0322019409b803300ca015c0158107031e064c0c881090f7a12640ca876d0d16012c2c681850c8e144445184ef05de19cc39b870d082e227a015c03300ca015c28182bd09321a2c0ca81850322020c28981050ee2232c12084170056017c053402b8322015c0328083020a06543b8802b0a05017e277805e814f032c29c82010151020e0c781950efa056c0328057031e064409b84db0a22224427880330a061264345804b0b1a0614386873701fa017a019c05700ca012c2c6854b069206540c781850322064c053810509e2041c3be87d5125600cc041814d0c7a247c2b2815b1252125c34686e10e36075c386408380ae01940538105020e143c2ec80a700ca015c0838105031e24ac02f82fb09e2012c2c686750e6a1bec39690c3032204dc26d8511032a1df42a5834901060cbc33785f90c7615940ad80d281071764053806500ae041c082818f00be0bec278804b0b1a19d439c8191026e1a1c01981850dde020c18b80be81071a1c0c78185067e1bbc18d85af120900ce02b8065014e04140c781071256064c3ea81950efa13c4025858d032223d401980830bb2120409b805f09b60bec33a873306660e5c49185ed122603045f2408380ca015c05381070326063c08287d5032a1df4019823d12561d44025858d0a960d240c886390c7a15740ad808301560134027816d1242167c2ad805f0c1a182c2e6814b019e038c6004083831e06543be83490a9618f40ad8565047a020c38d80d38b8624a2053c05700ca012c2c681950322029c09d80d301e6140c3b880ef0206105c4654103832a06443b888a7006608f408180a881df06540c88771114e00cc11e82b9031e22441a4854b0c7a15942c68185068a05640af88cb0d1a1b8409e871b0e3a1fb424480ef03b2065c131827b117d040e0ca81910ee2229c11e83490a9618f42b280830e36170c46540f38692152c02b813b0c7a1594032818f0322042444380f3113d03d60d3818f03220cfc03882230462222a079c18f03260644032805702121ef40ca876d006608f415c804b0b1a105c370871b0e3a020c24480ab00320762069c06500ae029c1a4854b027618f42b2804b0b1a053407981950322140c3b888cb01a6231a079c3490a96015c09d863d0aca0194025858d032a063c0c8819302121db43de889f1126034e12084170dc2125c01a871b01061bd4055801b0715029e0c781910a1a0424450405780ca06540c8805711921ddc09780a6819705640b087cf01e5029e07a819100ae2324032818f113a0c3c0ca8777020614a40538137027e034c054869d0196430c09040d3832606443e4819500561dda065c0a70322015c46480d305de1a240c7889d061e064c3e4804b0b1a152c1a481850d3e020c2988339031a0af42ec8639019504fe0c7819100ae22740ca87770a8201c403a840511b5040e0698103014f063c0c8806501a6015c05388c88207064402b88c905de1a2407a818f113a0c3c0c987c900ca012c2c6854b06920614339872d0e6e1ce486186ef057a0ad406588c1026e146c337870d0bf2124c299863881eb064402b88c9032a1ddc07a8064814f190c09b405780ca015c09f810307ea029a081c18f00ca015c0818536827f06540c7806500ae040c3c2812f848204ba053c18f00ca015c08182ed09e606140c880a70a5614bc2498499092e250406589330a7e04dc37784ed09d5029e0c7806500ae040c279804b0b1a064405382b1057a246c065813701a613d427680fd0e6e04fc28a89430c1e0c34097413f832a063c032805702061e140c280f50e19029e0c7806500ae0bb40c2813f014e050427a86ec828301c40c7806500ae040c2a083f9080a24e2053c18500ae0bb409f86ef0e7206540c7806502061e14025858d014e14a4069814b0ce504fe0ca818f00ca015c081878501eb105c09740a78dd21bb43e5813f014d03c62e6908880af01942b4805701ea05040ca87a3032621340c78927009616340c28191026e1a1c542824101e21bbc29787390cea2a2202bc0f5028206543d18193109a063c4938065009616340c28191066e0af415a80cb144e04dc28d80570bda034c53d84fd092619d439b870d082e2a1202bc33500ad03d62ec81950f46145c02bc0d3150a13f434481950f46064c426818f124e0194025858d0a960d240c2819100ae105c065863d0ad21594370871b0e3a1bec04180f512da05345328137092e146c384414185f62a2209ec241082e089209dc0650276012c2ec858d031e064409b818f0322224418e8513032a1dc42a5834900be136c277866d0e5a1cd486186fb0cde17e431d85650dc2232a09dc04b0bb201942c6854b069206540c78191020e04243b681370c8e144418888a305de0634396873521861bec33785f90c761594370889e825f063c0c888e10206251207ac033057202ac09e86ee819701940658a8681a7) (ReplayFast.packedGroup 6 0x143e5aa8017170d12e60c78191116e01cc44b42558a820d142a3833f04a90f762878b3e8673275c3c880751205095617384e5005508362c2865284170f0c5e68011166d03660ca8191068a083410583dd067201a401e80d904aa16141a884b90ab514362a5850c8a0314045c9451187da0fcc5cf43398672144206cc5410a8e139406c43dd87860d14106820b07ba144661c801d1799143e0088bd48a1b157c1ca4509801e2d62283c5410809141600a8b20824706540c7812281b300ac2a58541031e0d1419f80d887630ec45a2837d19250f0e00a801f1649036617380b901b1048e09183c30f2601e43bf43c3832a063c1e145038a8206540c7802507fa024212ac54b0a82063c1a28547067e17542eb84df0056095406c82e68673008419c450180262c8227ec5d104b513ee2e5884289ef141422c44f583aa123a279c1db04de068a069c0d30c7513c62a881b904b513be2b0861a8647072419480548127175c05e8323012513b614b81a484030a84100816a83b315840ec42b38242122424d8523090905a62eb80bd02d205ac07982770566032a0b4c63b02d2129421744eb8942129c21742138ba23fc4241849f0425136e01e803f09c9131616f823688b713147aa845b1fa113162628fdd09863d5a262c4bf097a3d7a25cc54f0b4112d618f82aa8307172c13b81828933161432a44978552009c0e344938b960972248c491092612fc2608fb889273f0c2618fb289233d4c7a684bd1e95123e01380de89170a640e044898bae24f20dfc153037d0a4e137829302c10c9e13b819e836b197c2f24083851e02d401381b5064e020a241c5d10542158430f432d816a15aa15fc0c1057e02fa193c2910592037a049c32704bd023e047832d012505862eb81608107154404142eb8a0e0baa240c027053e070223fc0030b9609dc12d81838306097222fc5c90006028c217445783ba068a221c5c70bea17bc25482cb0c7510c607f80de881b15442a783b9086210cc28281bf893606fa051c11106d6028c21843f187aa0d9a1f2c01b002a007c66d408b811604d21e6c35307990f3e2af83ce823b162408e42278ac2089a0b5c5cf02d504de2c3813686db01141b642f5808a0bd2023c027008d0e5e2c4835306d10dee1a983e4857b001415e435b86a61f7209dc5c50819043609d83f1003e04321a7c0b51e2504361cb801f06f6002c086835b0b120da409d834f082d0d6e00f813b082a0a1c1ad4397827604c41f0406d800e01b21adc01f0276110a1a0c0b51cdd04ee00f835b02760d021b6c58906d90bd62c482f4871702e47ae435b8276007c086835b0b1204c4761435b82760434005802105120d6c21e843b1d2e3b2c5ad841d037202a21adc00b021a0a241b4801f12b63b32144c289003e00841438e96869f11ac1ba835b083d0c960ee834e854f068c0d281db0405089e153822703910af62af832481031714040410d803e04341a08397027711b415e841e821b0dec086813b057b0d6c11f413b821a0d7c1bd410d803e02d41f38bbb09820b642109037086a0af408681f10c9a115c1c581fb03f204ea1bdc01f06f511761f686fc88b713047ed444380420e2a036c0ed07b2081c036809688730b64352435d83ea1692098c4bf080e0d74210409b813607d40984427801603c220dc4c108330b643094417816a39e220ac0b51cd5104605c80b51ddd102e05c8e8e850b087414243f98a0a141c08c43f58b120eea1f8c01f072d08ee2dd823a87cf02d473d43e58b1242420a7c14f02310f8605a8e7087bf00446ae43cf800607740e3824503450f362c4903a864b22940ee81a3064a06821e4c01f017a005468b43a5816a02e47754397816a02e4733438b816a39a21bdc0151a250db626e83b8869b1064085434787e616da1a0c0b91d050ce600a8b2e866f02f476d4335817a3b42197c0bd065d0cce0088d70839f10ec0e7430d80420c32197c0b51df10cb6293817e863b006418d431180320c4218dc01d1b5d0c5e0108816857b10f421d82bc862710ec1af4311802e3a52187c30f0036005c760430f9be6007c6de430d8036007c6d5430b887e0d7a183c2d51e710bee00a801f1a2d0be62dd849085eb13741dd42ef803a3aea176ce9d003e3dba174c3f706ed0b5e0fd81328293052422242d5802634da15ec0b51ced0ae64368f72856b0074761428b80260a2a158c01d1da10abe21f8d70852b00740098d14851b0044734428b803a345a13fc0111a99098e009802104c509a60098263803a3442125c4b1046509062368746847f11b41ba423d8a76150c23f406780ce01ac28482ea846b0f7c02c42259c32004467e4219815e019a109c2cb0c7908260c8819500cd05b61bd816c84030bf406041d98542070a0ebc01f1c3101b6369806c837f092c1dd41b5804e0a5415781c6835b0c840e441a98a7614f422f41a79ca6188c727418d885e10cc27f845e83132c840088b86830b08540e1417187fe147c291812082df082402a416d86fa34020b5c0bd0542096a0b3c29f0105058e15080b904b5058605e825a82bf0b647fa415b85a602fa0a9c4ff0a0a0ee20a6c475085d052e1bb814987d21ab41dd411d89ae040c08e83ba828f11742a1845a828311b440f413f897a108206cc03d01b104f61a083b682770bec1e7413787a610e2097c5870905)) (q (ReplayFast.packedGroup 6 0xd1419f8b65003a2d62018c047009e00c400480b5005200ac169804d00a2008c1048b5520922da2026c047009e00c400480b5005200ac169854b0a82063c0c9820916d241245aa8023009a0382027c0350032003c597404d88fa0d5400640358062002405a80290056063c0c881930342069401a81dd0486037c0008023025a08240268075181e2f4409c8b70809b00c400481a1006a07740c78193016a0694014802b0486037c011818905a601348248b32809b00c400481a1006a07740c78193016a0694014802b0486037c011800104120644096854107fe0b4c289819503220fbc8248b69031602743b94035806200240d281a1016a00a4015818f032600d412180de806b0d2401381e4806300d4000802900560cfc1a2818f032202d409682e70b1200c428383ba806b00a405a8193031e00ac06f8251006a0cfc1a2804504ca0b9a01ac0b506a60032018c195031e0cfc021809f008e08aa014c195031e0cfc023806f0052010c115809e8053011c0378029016a00c42eb84d9067e0d1426b82e704be09f40ca8191205a2e1c00b8b55037a0452018c195032203d45b481bd012100a6023818f032600a423080e3054600c46308c6b08d63162018c193031e00a423080e3054609f4023806f006201340ca8191037a0f0c01a404d8326063c23080e3054601345a6800f1701013623584b916e100d6641846b18e500c65d3821b00f100a60148b3b01b20dda014c029016a09f40c9854b0a82063c207806f067e011c11480df0002013c1184029867e011c114806f016a00d415180510002013c287833f045217442a5802907220e5421583ad006100a619f822900520d9c1d18031844206540c783388053000402785d10a0e0d1409180310052157402983b7009a161c108405386a60ea42ad404f86a6152c0ca8191037a04641e1839107460ea45cd812320be15740184035867e011c114806f06a602d42a58541032a063c0c88193081e013c01f81bd00d200341e183a301ba31545cd8b37072209ac10d8123006a1e6a027c04f0a1e01bc1a28211016a152c2a0818f0326014c039847d01c101ce0008125078610745b64053808e0fa4816837718b1013e0c9854b0a82063c05a840f067e011c114806f06a606540c880c3172e2da402783a3075e003406e8b33013a1dd43c680530f59013e1a980b5008e06540c7804d0756003406e8b3301ae027437c87b2809b06540c78191009e1a440398999009a22d2039c07300ee24d206bc195032222e43cd804d133901be05a80470a82063c0c88547032601bc27084df021e0594000804104fa038423084b10186108c63040c3896240b42118ba680df02d4023818f032601bc62e80c30046037c13e83b10076144a061c18f008e01bc62e80b503262e8c06180d701bd030e05a800900de05c419f8047045231745d1821b0a0610942308c89032a06440c9800104122cfc5ba8405013a1da43b780c30f31140e5d18c89032a063c0c980e10002082459f8b75013a0fdc3cb44b9802e2f42037c18f00de011c25881950a9a411c04a43b1832a063c28a809e80df0024023833f02e208a40c484b1032a06441d8839f077a013c0378b70876312c41d8448d801201ba20ec00f166d101639e8bd487bb0f74592801d165d0f760098011178909561e983668463004428441518abe41b2094c4610fed04562828b9a81eb003c59940d987ee2c82048cc55003e2f2203acc590a8206540c8833f173e1014118822301ea1dbc03a88b680f306bc6304051831e064c294404f832a063c048804f00a2014c3bd80790f1101460ca818f03221dbc03c876c809f063c0c8805100ea013c44440918122013c25c4091832a06443c580530ee500a61a48345067e2c745b8837d0919002628c802901b2150419f83fd001208bc04881dd03b1024619f854107fa0024117854b072a0244091803106ce03c61de8151167e14bc64440918a9603641ca854107fa00240ca819117462c845d58b9f012214441c08207073a1ea4469804f16a902462a583950a820ff45d18b2117562ebc5cf83810229002628c80290ac206540c78345004a02440048041007609540788210805314640148025083a04a407b8254825310741aa8519005200942a58541068a174c02380bd200612141088121211212c4094850d031a0d9c1de839f07b91076014841d0a82063c0c885470a061384020810e8a0700a420e85190baa0d14281803b041a084220ec541031e06442a3825509be02e4020812c836f088435c40298a32011c2988519008e06dc2a58541090a0ffc20e851700522cfc39e8b208053145c0088029170d145e23684731971107659d8b9f193a2f4464680eb08de09aa0dbc5170a9614640238541090a048425881b7083a11cc295441d8a32011c5c58bf107630fbc1d041b78a32011c0db8b8b0e7a2fc20dbc54b0a32011c2a0848507fe0624135873d167e03ac5ea41298bae02f41aa851901b2107413b849309e205842ad81b702520032018c51b076231ca014c029006114be2978ca4838707742af81c28a632ca40088bb88a5f152c2a0838107fe0e54091452b969a00445f045298546037a28dc3b118f60e0459b451983ea41ec0ca818f0a820ff419f822b012a062228bcbd100222cea094c1290ca2095228ac215035d144e5ba801717a9) (ReplayFast.packedGroup 6 0x93e05c810d1a6e093c169800304d213fc6ba4269821a09246dc82df04d2351c18081a289ff13043098d730ac21a4c0e444a383a61de4383449d88a240e2031c4f7089a0484031810688b3107439844338946127406543b9807e05121d9c53b0a7a11621b2c44d06ca01641dc83b3000e10ca268c1210196134407044f788920d92278c3d5008a02ec09641ed893607b2277c5bb1bf113b62728e0503f23e02272c1ff03f63772071c0bb01c50ece28e85230765138641f8dd689b7202c413890a895336b40088ce0860b0fdc1b9415585b212a2095c0b502e60104089812b04ae0c140aa40e3808a136407144c59a4a004c77a44b980223afa1d1c3a31c2912ae0468d25002239b2254c4c10c9d129e00b8019001e3432252c25f05fa096a24fc0111db10d962668364893333e40078d9a891f00446c8448d9d2600646d6431b802e3afa188c31106363762180c1db00a9013e02183d3060204bc1b58465009e1162243c5c70be1121608884f706cd027e05e809e833707ec0cd44838cee047223fc4a5019511f600e8db088f70b2c13d445f84e210ba22ad049104240b2227c46b08e11106012817086bb0d7412d42c7859203fa160c2c1058e05820f1c2c103c5061e1a981868863188c302442f898a087c147805488570ee41ebc3d700b110a60088cde87d70fac74b4425802e377220ec00720720fc4207c0cd02a6128c1fdc3fb00b1103600b8dde880f007c75044058b121efa201c1d108590ffe16c86a687fb00446a543eb802e376a1f2c0111a650f8e4ad838a866f007419b43dd803a3b821d3c2cd074d0f6631185a88793007476a43c3803a3b221ddc0171bc10ec60088d66875f00747b543ad83f641ea17dc1ff05f50eae25f82328747004467c439b803a3afa1c2c3bd080d0dfe00e8ec086cb131c02c43618be217d425283ea86bb05c412f41e38362078a184c2a9061106f601f81bc84270a841094195817606520b4c4f302d105f6163817c82c717440b14053816a014a11ec61f0c2e08f4292849f00b10d262188484868b10f410b433f9aa6004475043399afa16ec6bd404d809a10ba191c013003a3472181c3210ca900b6190802c852f171c14b85ef05960c8c181805505c6171c24c43298a3e0ff2191c5850b4506de1fb81b685470a8c23d832284d705ac150856104d50c8e0b085d70196186430f855d01e50c7e28e84850a861392138c27104ea0152180c3d304aa128c1b542fb878e074a10dc21b034101462c383d300a10bde32385b88233001c08c42c3858639dc786843d1e4d0b0e1618e7308823c2a161c43f087639b215ec0191b510a9e05c8008854b02dc01385d7053e09ac12d406380c60d9a0dec3f1037a40e214bc5c70be908362e3820c85070584135c1710181013e027809082e307241cd8170813f010c04f41ed889a0162034c06903da01aa128c0230e61089e012822700a908d6012822680570f64015418d87de24fa046c01f002a344c14b818d05f6094400f8015011a08d40048d1b0876085c2418d1c831b0a5c00f801504d609440468357046208d41aa8009019604842eb818d0352129427f84a309b60a0c0068d19004e207c68484731a3a0a84277426b84d60a5e08683c884d708d404684f321621f0402a4251803e00542308d13003e00540468235103e346416882bb03ea009483d8cf0848f02f40044235803e00546878287011908c61f282311a22003c6d74231802e0044671422b85f635ac0088eb68453006c66c80111b2d086e137802c842312ac253854302220f8a105c4a90c71082606b9096840700fc04f41bf863e06940d182c100ed06f62c4809106c2134c1dc419589b20f541e880450892016409685250a4e1152096c135025a0c0417b419381da0e1c28f83d904aa0dac251846500b1064612182470ca9063e1b282a50652123a0c5c10707aa0fa421440f5824203d42444189867608ba004c00909f5060e0c18f7703fe376a0c1c1fb03f237ea0b8c2fd064201520b7c1a50346095c2788165835a01da0a2c125025e016c12a413d83fe1e8432281f080eb0f5403a40f1889e03c209cc2c9212503862248058809b038407484a70099048e2908525024104762dd85b48233172422780a2822b126c23e40a3814610ba004c0090305043e004847e8147002405140f5801206fa078c00908bd038e004840c81bb002427640d980120c8a06bc0090579034600482a68187002411a409f8012047204ec00902dd0246004848681030024101407980120dfa03bc009052d01d6004813c805b0024016407380120342031c00900c50176004805c80b7002402d40598012016202ac00900a901be2ea838480a70a8c0a2405184420d740f7404f808604da026c2c301fd011e1a88080806b158482f40318b0a0da2014c3ed0bfd00261ee8035041606440ca81bd0012082401d8189006a082c0c88195037a0024104803b101a150419f8047006208a42018028806300d41058191032a06f4004820900760cfc11782d101e200c2014c029031e317460383f302b208844844047806a082c0c88195037a00240d081cb20ad00d601a800f002e2c9201acb5900222c72018c19503221232015c5870b4d00a62988047006a0d241a2833f005230c400e8ee6805300d401880290056013401d905b0a01013602780350692)))) (q (q (q (ReplayFast.packedGroup 6 0xe0445d8f8108c63e0a0afcd51097635320a9cf8906b638f41828d52826f018c21440c787a604bc09b84e302a60daa02dc85300b60c747bd405b90a6016c063815f018e15b4429412b84063ba2063c853018e07447ba82ed1a9e02e41118e3b043a06bc13e900104be17447c4828504a204aa111c05b1f160fdc10e86b908aa17447c441d183a2100c6a441d18172016c2018d550a8a17442e58d531aa211ac1ec419589b21224090849b008a11340ca83da818f214c063856b1ef1031e0638f730fe23524031800f1bb5018e1ea80632071031e42983d710ae3dfc0e88e390446031c6a641d19efe35341c081d1009e1c1c7c043d78ad6214a1dbc58700860fec1eb83b682bf3cfc0af8f8a8adb016c2018d3302be35522b5c0bd0bae15121edc3fb07690c161c08304829f00f41ed814e8ad307e483d413f887a04fa1e5c3cb03a5056e405815b03e50a1614284031df5159e6ad80111d4d12a600b84a88ac700446af43c18782074a2a6c01d1dc5152e2a586b91f8a42347e4454b9f8e42347e54547811a14566b480111d6913fe6c480111da913c626c804501e9082e105857c899f004c6c544c99cf6007477e44c58a2a096a070c12101c2032a1ffc4c307fd0e2609083890195038626784c901c1129e27f8dac885310a4253854686370c6c6f84317862e1312203c4f10042101a25cc4b91ae5152669b80111d0107f604681fc8a87098c4304509811a355c0078de089331424682422984521262299c533109633d2299c01300223842294c5290022005c66e45299a12003c6d3451d9a46003c6e045199aca0044758450f8a1233bc00b8d1c8a13003c0088dba8a0312a400b84ff801e343a146c28d1a4113c61cd8f7083cb07940d14191832210ba04bc04b012e09cc18044dd8aaa185a26bc1dd0a010d96224836482df13cc0b742538ba2094a265c5610a510e8e04683a2892f1364278442b8b0e10aa217d0b1085d0f462b0850886230f441b5430d861a0c42056c3550c55018603080ac885b1584299440f8ac2125a1fec5850b410fae261841886db34140088e20868335b40088eb8863b100c6a542f587fa3a6213fc27f1d350af615e8d2685ab10cc1ca42bd99ca09446b3420388da147411f4199803a0d02081c46b08da3c3a080c199085903362878fac8117389c71584cb1c5101a600980211ad1016e02d808b00d2162426b82f50149022e034842880b7022c02d40bb871a0fc2045c06902020fac0458f3c80b7040403480bb0b12016c42b40bb8202150c034c0bb011602ec04f80bb00d204042c480211e9a00640668dd081770c7415e820300d202ec01f810307aa0b5218ec10100d20af418e836d07aa216218ec5890042016c7a642bd88b201a415e42f587aa2182080c45905ea04042c4831d081e13740668f3889bb040418e8822881f0bd42c4805b0202209418ec2f50b120c7406682f5081e0c76080851885eb0c7408082f508b2372a17ac459063a040427f408b8172137417a804306a60b9404588d888b313742c4806e863b040418e82bd06da0f4c00c80130f7233b2207c58900b50fae2a580690b1215240808f6d081e01a42a181018202152c1f5854908b21624066835300d2010c2c490071dea05262368148829711ac0a5454986ae15221f5c54b0a9a01a41f585891ed6103e20783cc8a9b01a43f7454b88b2162402d854980d221822a2c21d0db220840f94543894e377222cc0690853129c2148daa87d701a41f540cd807e0f5406680a50a861162034c545007e1624080826307aa033405280690a92021422c45498a8a162402d8262863b008418e4199833240c22a3c01d0026336a2a2c013003a006466d4543810a01a202dc3d5019a029402d836688fb006423e42f3881e0bcc1ea80cd00b60292207c03f05e6103c81c42658ba6135c1324541802e3b1a29fc621086a17ba29dc3bd03a5104e1c084128a7302dc128453785be01520f3cff1059e079a077c2a1038e03bc24245358b8a14d215ec01d057914d63178ff08a67009c05a85088a630094398452f8022350a295c8071a8114a628480050069149e25e85708a4b1754844452385ce0cf419081e703b11486317827a82e302d42ea8027053e05c43eb42f784421a945b783f305ed0c561f683148a3f0fb4222451d86f220da28dc31905cd0b5601082d48a33008418343e58a320f920aec15d103204fa28cc013003a342a1f2c3e51cf9145e1a890888a2b1294173833d04f5144e00e8e868a2312c4288415b84c2056a288c4610241143e21a8296864f13cc03c83268a1b18bc2e285610542185a22fd0b108bd14262e882a106b9141e21d82168a0b10d410b44098812197c1de893a838711ac40e402d838600b4168411986aa0464078904c871306a41c445039a76004474241bf82c206fc05f450184ee172c1b084fa89ff005c73e44279a7e0044744417182e2096a1c1c381070637aa019c03307ee0fcc7e943af875e3aca127c2a10ba2093c001802504be33e4134c2d30d49093e27f8d25054217442b081c704d6072c6b5824f04be096421382611ade09a40cd8d6d03ba351a127c2a10ac2093c0b884fc89ff0a842e88561004e059c0b8874c84d3359c222846d07d20fb41fb8d6919f200940218353084612c41fa83b51aea0ef426081d31a6e07fc05c900319c5) (ReplayFast.packedGroup 6 0x554009824f0735055605a802502e2055415081c9042a1c8c101881b1e3d05c62b081558406206c79140518016001c2c48035029205ca01cc0b9016a11ac01c83e5083e10d40e9820306d6206c1de8f1d03263c7a01cc46b016a001c08d858900a2052420f82c308d6107c21a811108460de401c40518b12001c0288149062d01462fc800700a2110c08840ef8236054c2af83cd01720f942ea810d026e00940d881bd038a08d415081c70392072c0b88261033603bc75d8011049d03be150855f02aa03bc30b41c588ba13fa0dec0b907ca14342a6840703f642ec2af83cd022e071412284ff090e15e41c283668363046c2af83cd01720f9405a846b00261d1c0868d69040634a20b8c5d50362077c29b825882a704dc08d81bd06b600941e885850322082c0b8815307ca074611c846d047e0d7c1208379086a04440e8423988ba3c8a0b8c02507a205c42a980190026401c01d8cee8417009423588bb042e108c1bc84350962044410583e503a71d1c03441bd804a0f4409b811b06b6074c0108019037a08de0fd85d503ce0b4c0f78237042a09840cd81cb20fe0712105c8d90aae01ba0e9c01d00260f1468a41bd9c1614c47e44191804a17542af819106b9064e0fd81d282f714ec1b54173803a105a0aec435052e0b0a01cc03909620fa41fa413f9fca3f840fd83c0823704fc08d885904fd04fe08d827f02ba04fc05c83e507ba21b400e80290669057609f811b009e09fc1ee815d05ae0cda0aec13f023602e4289827e823704fc086815d075e04fc0bd815d004a043405c80b5026e0f940b985610542072410a811b06fd05ce0868173020611c20aec19302ba05ec14a8136832704fc0bd81930172206c1f24193899e3df20bdc13f026e04340bd81bd05020c3405c80b50326082c1c383e9088a12aa105c10d05b2079c1774193821a0c1a0bdc13f02f6064c11c841d20720fc42a78555041610d41c783e3074908e60c9820188fa04da0c9c13f009e05ec0128193083a40e41f8854f0aaa0de41058435047e0e3c10b8410832704dc05c820109820b6430981e70326158415081c9042a046a100c203016a02e400c8dbe82f704dc0f6813f040205ea105c02505423fc40e382cf055908061f88379016a08fc264417b827e02d4101817b1b91079e0fd81f0837b04341bf417b802e0f9a0b9cfb108ba3ee209fc1e7037a0ae41ad81bd026e08040b983e508b60b6409f86131d9904fe16c817b04160b6409f8613044737fc2988fae8417184c7ec417384020d6c0de813700b205cc7668ec30a4e39ba0b9c20b097a05cc2b8821d802236020b9c13f1e0e14c40b9420b9fb23c4c4ad843d1f4a14c400c8df4840306f409b81ed803a3b3a0dec1bd03cf00941e841bd86b606f40f383e5008e0ac401483dc83cf0d6c0de804703ce11741f241e78a060f2422784ce83a33fac40f8fb6837b010401281af801a0d442a141939ec6382c7f6817b83f204ca0b9c0191b85058e105857e82bf007476641558c660e342bd41538b0a175411c414d87a60ff20a2c14306d5036615480d8826f011c3fa40e5867a0392078c47703d9039614880f081b31584013830901ca0e9c06c412f8abe0a92096c5c908960532095c00d00760c32092c48905b6048207dc29f01c709a40604083854a009c14f80e301b60cb404180df08ea03fa07bc35502f503c613883be814f0d4c0219004808f011c2a140a584d605ac1008561054203c423d86d08123157c2924059853e05cc136808309e900be0178372808f21a40234053804a03da023c04705e900be017807a80a31144229809107f6134c1fa4047826e014c02880590ba215841508047079a14347f8863301de000c02dc4c504bd011e023805280a3014c05c8047085202ec1ad805080a704dc1cc805b00b2014c21483f106f209fc11f828c80b304dc21483f106f209fc45d833e80af18bc30b40538aba094c02b80530c6a18bc0534051829e016426a818a808f04dc052804710720142063c007009e0512028cf871d3616241e682f30849011e0528047026e049402880fb016a031c33b81550255031e74d8f3d065e0b642398613002e0ddc2588ddd07d2041a028c63f0b0e031c09680430cee01440aa8e2c825b010c0288e38824b3dfc20d8f3e81f703ec235867702aa39f417484371c5a3d040128731035d03ee7c08f3d036e38e409980250e621392052c047026e049405285d10ac20a8407d800303ce071a07dc2a10ac204b427e8405042502967c88ea10baa162405280fb05e61032052cf851d4202940c9840c814b1624750812f07aa06f4052824b1f1d04be7c48f8d1d42377c0ff812f08be3e3a097c23303a641ec25883bd03d638f2092c047026e18fc092842d0ac20a84096800303920854097811b025504be08d8f3c825b0a842e884a50a46097a092cf431f0a3a8426082d9084210d481a90391bbd011e09b80b908b2011c0a981251f163e1c0e18d54808f02e402285d1085a158415081630da208f425280f3059609ec023836b20720ea409641259052011405c813702be172c0e8812f024a12c41f487e51a9a19dc222864f1a420b4c3e641d1826e057c0d7849d072a0fc20d7c5cb035e0e0445d837509da3e0423981ef0e0e3be410a81cb090106be6a6846b083e14fc2d4415f8e0606bc0af8d0c835f)) (q (ReplayFast.packedGroup 6 0x2fe16980bf0182098413e88ff0c8610c20eac88103aa21a41d141e789e609ac150816b021e0304016821283ab0994112419389e6079a07fc1a3034a081418040e983da03fa06fc0df01d20754164819283ef01b411841ed85920b340d141eb86020682096c3d308920d8a05bc0b70259079e03c826681f7175407d87d702ce0bf418041e184f2002413b83cf03c236e406e848701fa0a8406941e184ee069400483cf0b960a9c13c81e103cb034c2f841e1821e0a842b080fd03920bfc83a41bd820206f20e6c1cd1abd077e6f180171d4907660ec807f19c2005c68741d980fe004425341d3801e378a0e8c1a505c601da0e7c0111a4507360078de8838b065c00e848c837b0a1c02341798046129412f80e904da05e417340578aba015a0d8c043076e131c21541a98b0e13c20d3c101050e04da083c261020d01ae01f83d5015e01aa0cdc5c5033607920cfc01b1be9066e31885f08333003c68c4193859a067a083c4350661020e81c844901060fec27b81068323344c00a8eb2830f0b8c14e90ae81f70b8c14d874c81db03ec07641839fae10fc761417b892a03fc108836a82e7344c0078db0828b05141b3417184de07840d1415f9aee00447614039802e00e20aec0171c31056623284de827b0f1c09e839e82ab09cc16e4153802e0044672414f9bf2202c6ff414b9dca005c70640ad815a338a0a1c08d07623aca092c125063e0e22092c4890352049209fc27300a9049e0398656823739944058e62822f069c2f341059c2e254476440fb8022003c6da40f3897a08ca076cce9002e345a071c3550b9e142a042c01519c901b6071806d030e0e1c0428104810302040d040e3870e0d6407640db807e01d62c480748197096c25a825c8167368c0078d0080d301a40b0405981660162041c44d0621002e005804e80f711cc40e404f826e013c2994069819603cc30c404f810601a402780db00f6118417440db80d2013c08f81170106038c06d85d7017a033479181b71e49036e05e80da80f70a7c0608121024e0cb2027c06901c601a408b8083009e0f9403d80fb004204fc00e814280f7020c0278069022e01ec01085d7017a007408d814390b639c2027c069022e020c13280fb0042013c77781b71de1013e027813f88723c42027c5d700c60294027907a82370334784411780d2045c071c2a101c5045e041811708e60c8a08bc2e90105036e02284d9024a048c1348134814b161c1e9836506d5020e05281ed05ee020a052c0830442211c5b740838042029403480bd0106036c789408380d202f40418f0701b70a9414f80ee810701a403180830ad2370a041c0bd0105029603480db022e3e940528fd8822f01a435a806308f9036e0348117056a17e406480bd01b613642788045024a0acc2c383b50246125c09a8fab05a6079a06dc0db0032004c69c815902360b641108677122224bc0c4907482373ec40318e00822f099415a40f999fe004470d4069804201a2077c55104d2097a034c06904c502b61c18dee80d301a41458533022e02b414a842d01dd02b63818117072e0a842e88013023604fc29a80f9015a3fc41f880030af2097c252907503b104fe21683f7044211142db8d2d0b7634ba08dc01300320eb467641178026007468e846b05d1026e2098e5880f7088427387d680d30074759801d1d8a007470b801d08fa01a4761822107e62dbc1ce84bf20f60ef403d809b07c901a6009847d19f60ee403440f98542174407c8117031208bc1908ff10a420962077c013003a0a2c28f8d0881570fbc39e80ab074103367fb80ab201d02ee2a782f2815b02ec2429039029e050a037c0270a5901a61d68d7c80a3157c056404f83f207ec6e240398022339a01ac0111db900c676280111af1002e005828b04fd002e08d803900d2002c01a8031021a01441c58faf009e3f6425f901d07f9014605c805108de01bc02783e5019a1d1c761882b1fad0336400829680df0434759882b019a256a028c10d016a0e94783804f10360d3a01ac069001600e409b811b0baa00940378561054200d402881c704b2072c130819b078501be09b803902be00e4034810d017202d409b811b004a17e40c080ef033211bc4ad8423086a12c409f83e500de1d1c7ea8fa503f605ea09fc58903d60ef409f814b03263eaa0a5c41d041e060c4e08013067104fe7638fa9083a005c6fc40ef807201a408680b9026e046c2af83cd07ca0ebc009881b1aed01be7ef834d1fa501a601c813700d2046c22f8585004a0f441ad80ef027e01bc00c8021044501be2378423096201bc1f284bf00323f5c6fa87130a623e9209fc5d51e263c6400c8dc30caa14c41728f07039e0f92077c01902a501a601c802507a204dc08d835b00d2052c1f2801902a603bc15a874708de04fc11141538192008400982bc8297046c01c802507a20d6c3e380ef026e00941e8815f004a11bc0fb40ef9e263c6c0e68f1680d30d6c01c8025023604dc22f806907ca08dc7ea8fe307563b22034c11b004a06442ab88d88073054c09b80390236002c018810d017202d40a583e502aa01a40778f0e80d30904034415581720f940058091006202d441c81d082970434063839b0b0a001c0a540ef82ba085a028c561004a0a840e382df09ba0b3c113403981de054c08680b9026e046c01c805107ca) (ReplayFast.packedGroup 6 0xd408988391e31044e2ea80bd01ce002c279800302260984122827300aa04d40e381c10a9e0c0a09ac0c7015202f4073800b00060aec05a81cb09b6255a089c0e7015204cc05e800b0baa00d40d182590372206c0894133817a002c279824903a1044e06380b5079a34a400883e0818f035c0548035022611bc0998839006a02a40a48135017a02a401a841f103605d4063818282eb02a421a811106f20dac1de80bd01ce002c00182bb002e3b1c11d8ec88293001c03a881b1fae10dc7614133806a044c23780d70266052423884371fcd05262388ece826b37f421b8db0826700d441c80a88227000c07380bd001603e40898115843a3b32089c1130151035e00180e7017a002c07c80c90153039c05e800b01ae01dc14c80a881af000c07380bd001603e401a810d016a035c78782c3042e3c1a06bc0d70006039c05e800b01f200d408684b881af00d4237810d083e11c421187470962035c1268249022a3b0475a85890cb9035e05e80e7001600d408681a5034614540fa81f105a6045476085d501ad045600882ae819309dc06440e7834e1e7c0d3811501ce105208ac1a7016a073c073c0e70227080c01a40e7806a04340d380b501723d147518eff1f2611b40eb8149077500d60d380bd006a357405e8918806b02f4001800b01f200d42478ede80ef02f40058277034a172c00180f909e60aec02a807706c2039a01ac035017a08aa062c1f5022500d605e800b00060aec0f080c5022a072c01a4115817a002c00181a1034607d41228113a176070201ac0351b1a242c6c74035817a00d4485849e818b000c05e800b01f20aec27980d3016a07841bc8111086a23b41d98115017a256405a80bd00620e046c78d2b1a2e188c4058473018a21d207cc0af054203e2044cf9b1f3219dc08981ff1bc20024075865f0c96192416982d903d212c47a2803d026a1d9c511800d011208b2089cf9b0cee3e640ec80eb0cbe41ec09988651e8a192c324804105a612c409a811302ea3bfc15f8f9508de060457d41d984ee12b424941d78e8e159a0a4c03f06de05242c48f9c835b0a1c0fe41ab886a10820c3c025009d05ce1998ebc80a7014c027416d826e069c3a44165850e07620a9c15302e503de29e8395090901e603c81ea80d301a475780f71d4a046407580cd1cd602f40458eb104ca1aa41f6856680d309cc149816500aa04640758ea5017a0a740c380691d6211840458ff71d5602442b341658b9e02f405182930aba04fc14e80f10c3d03de755807f094d037619d834304e60372066c0cd0ace175c05a80ab10ca14e425340cd819a3ac41518eaf01223aac32f8677036e192c43280f705b239fa066c0cd04ca159a066c5d7016a03320aec34b0af904e678e83811a51041e428885281cb02d407240fd8882013a075cead00223582048c5d70149022e2eb81bf020e028a01bc8810116013c01b80af0122115c07e40af89e615842e882a109fa0964001816503490246440808b08da00dc02784f30122172c0a680ae819305342e584f303c902be20f843506ea17cc0b680d303ad0246236804f08ae06ac20f8713086a0dd41bc811103ad00de02782770116032409c8881021e06040488cff1c36397c07e80eb08e602bc0ee876b0ffa00dc1ba410f84ee079c1094091812206aa07eccff1cb201ec72f40f9864a09dc10940918626080c1858e1481172204048804f01160a6407c8027085a02d419281ed035607e472d8e5f19fe39641c0846281f3022c14c804f02ba08142b0810f035a03f2045c04f09e6022c07c820504ee037407e4205809e079c2e8856109e60ada07cc08b1102013c0ae8027016a0c940f681ab01f207e61b6846b097633c440e8e1c82bb22040278e2519e638ac235815d034607740e18e268117220402782a1053e3894715846b0116057613b81ab086e383a045c2a1053e09f402781a303ba022c2e58360829b0f3c00440d784b206e41e640b3853203f204dc4fb09ae0a6419340918066013c0fc807f0e06057402781f901ae02440a6807f013602cc18a84131a0d053602780d703f201fc0f3870302ba03b41e2814c8137026c67f41f981ae013c114806d040e0b440468cf91c8a104c72441e789e60f3c15085d109fa00b412f41d783f233e2048c09101af013c06b8e4300fe36740078cfa81af0d5c1d1409183ae023406b8e4706a2024472c81e70e0639520f3c41319fd035e06b8e4b029b013c03f849881af013c0a680d701210536235814d1c92207467c414d809e01fc0f381ab07fa053410683bd09620e7c0ae41e788d614141b5811107a60de40f384b71cad079e31183710e2a16ac2b741d78b0a013c1b4856106f6035c1a883930802075c67c8e4503f20fb43ab41d786a20e4c200816d0eae0fb40eb4033806608140f3804e83ab175c0b4c0bd019905760ae8d9e80670814019804f09e6082c08dc55f03ba058a08bc82f08fe18e2019c205009e05a436e804f074606fc13080bd0bae028c21a820b0356045c02783a3037e02f42eb80a3086a098410581ab03aa046c1988211041e0de4730836704aa0ef472b80330739084602783a3037e02f42eb80a3086a098410581ab03aa046c198820f1cc202940198372841f202c1b6420b83f608160d3886483f7091c02741f986fa0e0472441ed853e13ea0d5c1ab1c3d))) (q (q (ReplayFast.packedGroup 6 0x22c2b1402b8bae18fc0bf900f106a12c41de871106ce11842594029837a023443283f70442004c17485b708c20dcc83d837900523e6442d8111024213dc2b34029831a07fc2dd85671f2e0fc46f3401f837a21440234019834e03ac08c81fc802f13cc05c80bb00a9004e009801701fe026c00c811906190066009801701fe026c0fd8025007604aa00bc013023200240b74013834e175c09c801301fe005c00f8567035201b401c805b053a00aa00bc01301fe069c04e801301fe02440d385088027069c026801300a60272009c08d002e01340d38013027200a400c812480730cf41a182e700e900662eb81670032032416340298a32159c0148f448033175c09c829f004e039c28d80c0802f024c02685d70272005c00c829f004e059c07380c100ba09bc0e882e702f60c6200cc0930a52143c02680190026007c01c807b00c901760c385d702720584060805b05060b8402e82668033005c04480930851005e0498017037e069c2548068802f069c04984e1034e004c00c8dd7002e064a049c1a7012601fc08380a5823a013a049c04d034e024c04ec01f0acd024e046804d012600cc1aa81228127004c2eb809301563eda049c0130bae04e405581b71f71013604681a7002604e40488093013a00cc052804d0a3206dc7cd40a58066024400981391be206dc6f9409d8122069c04e8091034e01b4026882c8127012404680930092161c0d3804301ea063c219812d013b031428440938066004c2eb8139014a0c3c0db831a809b06a4036804c803f0754009c1a70bae007c0a98093013a06a40b58d77012e004c09b409d803e054c1aa80b7009e061c08e8112809b013c026811d01fe175c09c812500b60a3c14c802b813a00aa026c187009e175c09c829f009a016a05bc09302a6007c07f809b00da01fc05f81250a9e0a92049c01f02a603fc2eb8399018e026c04b807f040e05ac09282670549013607f85d70272059c14f804d026602dc07282750182052404982e6818f0d5400f818702a6031c027412582720492029c15500a5053e0a78dfc83a3175c0b5805482ab175c0aa816b85c202ca0aac5d702aa13cc03c40ff84d605ac0878186817f3f5c2eb81391fb6082407f8fd31fb2188c2d480bf0a22184a00fcea5003e00747b3401f9d4a077c03f801f02f103a625080e8839f36246c384db1b0905960d38f66827304e40b281370202041a09cc1d102ca04e20c9c1bd1d2504e60278187039d01ee09c8ed51a2a01ec76940cb84f6032a0b2c1d102ca174c0e881930a2d07460eb858503a2174c1aa855b032702e40c941d7835a074609b8101105a06be0278187035d073e05a8428805f0fdc110802e839302341a041c187ee1f9417c8d6e83331fec00b8198836307fc1e541af86aa044a0c7c4cd0361060e4278d4482ff159c04f851882470094063404d824611e40264179834e3e4a0bac12302fd05be0d3882c81670a64059415d81da080c294411b86a20032054c4ef1bf50226054811a8007000c04440d5800603520a4c0030691032e00180ca81bf000c06f4135800607b2045c0030115026e001809a80b7000c02d4133800605e2077c00301dd02ae00180aa8257000c0d7404d80060132053c003014d036600180d8823b000c2984113800604aa086c00308bd03fe00184ca81f3000c1ae40e78006129206ec003085d035e001818e81a7000c0b7400980060022051c0030145032600184ea818f000c80140c580060d6a05ec003043d02ee00187c08173000c85840b580061cc2006c003001902ce001825e8153076c2af815c80af171402b4077850e159a01bc033006d01d60018446806b000c12b40218042011a003c8391d5d000e05c80bd0006039c00582bb000e109c03a8035015211bc05e80e7001601dc0d181cb000e043405c80b3016a02ec21a811106f2242c29540bb806a01d44ad80a8816b13e420f40b3800e00d408680b901661522054c0bd01ce002c03a800700060aec01a80b501723bb468f81c31dd501de05e80e70016001c00182bb0172109c05e80e7001609dc1308075000e00d408680b900ee3d3c27c880a80ef039c05e800b048a000c03b80c5034101de07380bd001609dc1308075000e02e40e584db0a5501d6003800301ce02f400580f9017214bc20540078006039c05e800b01f20aec05a80a9018e01dc7948007034a068c0fa81cb00ea03fc2518f2c80eb0324003c0bd01ce002c00180f9018e02d403b8417015200d400382771e62206c1198f230982005c79a80751b8d01de05e80e7001613cc03b813f0176085405e80e700161b6c0d240bb80ee031c05e80e7001602d405d824501a214a205dc0bd001613cc0018055039209cc06e855104b101de06380a901ce000c05a8299026601dc0e480bb0a5101de06380b5017a039c0058003057601dc06b8113053200d407c84f30152034c10a81f305b23ccc79783e71e5610dc2dd8623023a180452d4133818e02d403b8035015204cc10a881b03e60b6479241338192098406380b501ce000c06b80350152122c09a881b1e41044e05e80e7001602d406380a900fe14a2064c0c901ce0a6400180bd0016069412c81f50aa242ec0e440c981ce02f400582d304921eaa059c00301ce02f400580f9019101de05e80e7001604cc08980b300ed044e05a80c70152) (ReplayFast.packedGroup 6 0xfac7e1402990c2008c01482d1040e08c2014c8610046004c004802902e500ae27980b9017601e2014c017000600341cc84910392108421f8d111d7e070c00c400d8462000c025820705e20b4401e80090026025c00281470c6e0a640b582e1001a01bc2aa81b307260604849832b095e169c0bb80c2804706b443040219b82062c81c84b1035500660018019001605b200cc01902a500162a98559000a006c14c80f8803b019c175806106d5006e279813f01a100660a1801902be007400d401f8012004c044401d823a01fc08280111afa254467d40198012000c00c803080370a1c00d4019850e006400d801302290066143801b0286007c00e8019008a046c013841f08de234200fc01d003201140c8811b004e256c737401d803a3b2c21a801d003e10ec759401fa072054a00ec435087e10f46bf8fad2072003c6fe401b9d4a0a1c3ce4019917a002449b8143050e006c00e8d591d4a006428c80db03a5007600180c502a600fc1ea903907f2051200dc003006100662608232802b000c0d380150016060a00ac01b034e006400f80150036006400e8d7709e636040128565001235fc31b86230042016469c83ab1a2500860018d810302349c23787470eba236469c401d8036006400e8d890012361c10b843f1a2900760128015003600740108d4300b20104698811b028235ca010c81b026235ca00ec3c500350056001801b034e006400e800b1ac6356400a8003001600842b3401d8036069c00c801d003f159c6ac801f1aae008601080230a3e348a010c11b0082117469a401f9ac6141c00480ea803b006c00c8025003a0aec6bd401d804a007415d8d94803b0f1401282bb1b09006e00181a7003235746bc8d830006364400183ed00160e844398d2b00b20a7c69e84c31b2602e407d821b0179006604681a7003203146ab4019818a356400180c51aba010c1a990070406348a00acd0f068a355a009c0030016043c05740038032007406081610006157c00f40038bae006c00181bd02d2159a001c1a7003a030416986a5003a0584001811904ee05ba001c86504ca00742eb80eb000607f40ca805a8007219400a82650a3200740b082610032004c0108f990052000a010c2650a32004c041808b039900561328519003600740b080c105a60054016802b0cee192c32f80eb04ee0082016c0131abd00ae00e816104c200646b180298a32157436880570c4206d4075401d80560074014816e803b046400d802b008e00a42eb802d02020072016c33b067a0a6c14e80ca803b006c0158047023200a4075801d0052006401685190232175c05180e101e204240398653019e0aac2a782c10af900b600d802b008e00a400c80130c7e00b4071858b00c60712016c02d0c7e175c01482ab05820b1401c85d70146113400d801909a204a42c1402d823200a4075801b0056011c00ec01d019900ae00c8287005200ac0df8273048609842eb80a3086a05c408c80eb0212004c13e801b00aa0a6c14e81270a320cc478286ff1f4500ae0d680298032004c07f802b009e00b406e8029009a0142014c033005100b614c828f00aa09d4016803381fe0a3c00c802b009e061c14c812f0bae157c019402d851e0a6402a8275005303fc14780190abe00b200dc03b0032006c2af80288077006c07f801b003200ac027801300760144086804d818a162a01dc01900360a3c015804f030e0a6409785d70abe00ec019c151016a058c0f180b1009a05d4047803300860ca4159404d8026065408f858a8077006c01581ae8067025404c803b016100b608b80190af610cc1c8402b8032053404440298182058400fc0fd04de00b200dc56b0f3d006600c81a70f3e0064014803301fe175c00d801f014610d40df82610232004c015814f00c6014c0268fe312a23f5a029c01b003e00640df8261023203fc2eb80a3086a00ac0a78063005200cc0098fdf12a23f4a026c01b003e00640df8261023203fc2eb80a3086a00ac0a78063005200cc009880b1fca25447ec402b8026006400d80ff005200cc2eb801f014610d40df82610a820134405802b1fc901360098019003604640268fe2805300a400d402b83fe006400d85d7003e06fc13080a3086a03fc2a084091016005c7f4401f834e006400f874902c9007e00c801b014a080200dc08d003e006c00c83551f5200ac0918032805703fc7d780131f5601c4110804f0906005c7d8401b8032004c015803300363eac0268dea8037007c07f8019005600cc009801b1bf202a46fd8dff0442120c7008265068e37d2026c1ff20f500ae00c8013005601347d48fab1f6237ac04f82fb1f49013600c801b010900ae00f8355018a035400f80ff003201340158faf1e920fac7d2402b803200ac261819e809b004c026802b05b2184c7f28dff08ce3f62015c013005501367d784191e9100ae7ac8f5b0362373a00fc019051205e200cc5d70032007c0278017003203fc00f808d002600ac08c804c8057007c046802b00260136019822107ee152a015c01f014610d401580330a1e066411081b702b6052a015c019003e013c0098355006613cc03182210b1607cc2ad82d301de02cc0dc8080803f006400f8029823a03142eb80a3089a004c16a81ba803f00641aa8123046100660de81fd003e004c01481bd003206fc034802b0a32)) (q (ReplayFast.packedGroup 4 0x47400a801b002e00dc00f833b004a003c009821900d600740ac82e109d208840ab83f700f9004e0fa817d030a07ba007c003002a002c0d1800f03490006001800d002a009c000811d0016071c0e582bb007e004c069803704c2006442d802f039d009e006811d002a03bc01b4025800603da006c0190006008c0018015001614a40768027023600942878561081e017c0068215060207bc0fa80df010e0622012c8390031008e10180ec802b0a7c001801900160a6400d815c801f07d40ce84ad0069003619d80d701d20362002c08d10c2008c006800f0026001400a8025005235bc6b98d25069a149c6ba4029804a00540028013001e004475d8ebf1cda0d342938ec0804b00540028013001e009400c803702061cf200ac003045500160018013001e009c09a80151f7a3efc7e0810b1f860ffc09e8f4d000a37b200ac013026a003c00a8fcd1d7e004c07983ab1f9e1f1c7a84015826a05cc013800f00523aec1a68ec107fe04f47408daf000b0014234400f8006004c0078fb31f6e3ad400a81351f6a00a625d8018802b000c75a8fb31e1211bc21b80091f69003e00c8003003e004c1a98015001e00bc01b8123015a37c445d8dec802b004c6b68015038200da006c861001a07dc2a3400d804621840148003001a3d34009802b1f82) (ReplayFast.packedGroup 3 0x69c00188510001000e0028003001500160cb80018032001409b8001000e21a403b4007800e04dc143800500021402003c003026e0a1c002800100122194003803f07aa40e41fc8145001a003c83e81a0801f001400080a100d5003609d819a8013000c00c800d001e001409b83f106f20a1c000823f07be0022007c003000a04dc14380010092029c0108f02801b00140008137014e0a1c28e800300460012003c00700310026001828700023aa2003c003000a00040238287123a0a1c00080071072358a003c2870002004400340018006002c00480030016000400c8027001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31029 : (runProg 6 (evenMask 217) (s31029,get4 s31029 0) p31029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h85 h88 h89 h99 h104 h114 h119 h120 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31029 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4948 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,Z5563,Z1121,Z1121⟩,⟨(R (R (R Z2026 u99 99) u104 104) u119 119),Z6290,(R (R (R Z2026 u99 99) u104 104) u119 119),(R (R (R Z2026 u99 99) u104 104) u119 119)⟩,⟨Z3018,(R Z7008 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z331,(R (R Z5053 u120 120) u127 127),Z331,Z331⟩,⟨Z1370,(R Z5739 u120 120),Z1370,Z1370⟩,⟨Z2238,Z6560,Z2238,Z2238⟩,⟨(R u55 Z3229 55),(R Z7192 u74 74),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z618,Z5217,Z618,Z618⟩,⟨(R u96 Z1548 96),(R (R Z5865 u120 120) u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),(R Z6742 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3710,(R Z7323 u99 99),Z3710,Z3710⟩⟩,⟨⟨Z774,(R Z5389 u127 127),Z774,Z774⟩,⟨Z1828,Z6094,Z1828,Z1828⟩,⟨(R Z2678 u114 114),(R (R Z6854 u68 68) u99 99),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z4775,Z7547,Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4976,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R Z5585 u127 127),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6332,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3052,(R Z7051 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z360,Z5070,Z360,Z360⟩,⟨(R u89 Z1401 89),(R Z5767 u127 127),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2275 112),(R Z6600 u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3394,(R Z7213 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z654,Z5259,Z654,Z654⟩,⟨(R u96 Z1600 96),(R Z5958 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R Z6765 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3859,Z7374,Z3859,Z3859⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z5429 u126 126),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6136 u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2781 u114 114) u120 120) u126 126),Z6894,(R (R (R Z2781 u114 114) u120 120) u126 126),(R (R (R Z2781 u114 114) u120 120) u126 126)⟩,⟨(R Z4848 u127 127),Z7612,(R Z4848 u127 127),(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4999,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1221 32),(R Z5671 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2156,(R Z6367 u99 99),Z2156,Z2156⟩,⟨Z3108,Z7100,Z3108,Z3108⟩⟩,⟨⟨Z471,Z5122,Z471,Z471⟩,⟨(R u96 Z1444 96),(R Z5803 u120 120),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,Z6664,Z2314,Z2314⟩,⟨Z3464,(R Z7256 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z689,Z5293,Z689,Z689⟩,⟨(R u96 Z1647 96),(R Z6000 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R Z6790 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3886,Z7408,Z3886,Z3886⟩⟩,⟨⟨(R Z983 u81 81),(R Z5495 u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1930,(R Z6175 u74 74),Z1930,Z1930⟩,⟨Z2853,Z6919,Z2853,Z2853⟩,⟨Z4907,Z7752,Z4907,Z4907⟩⟩⟩,⟨⟨⟨Z288,(R Z5020 u127 127),Z288,Z288⟩,⟨Z1307,(R Z5706 u127 127),Z1307,Z1307⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨Z3164,Z7158,Z3164,Z3164⟩⟩,⟨⟨Z560,(R Z5183 u120 120),Z560,Z560⟩,⟨(R u89 Z1504 89),(R (R Z5833 u120 120) u126 126),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2343,(R Z6718 u68 68),Z2343,Z2343⟩,⟨Z3589,(R Z7277 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z739,Z5337,Z739,Z739⟩,⟨Z1749,Z6042,Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R Z6815 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z4716 u120 120) u126 126),Z7476,(R (R Z4716 u120 120) u126 126),(R (R Z4716 u120 120) u126 126)⟩⟩,⟨⟨Z1030,Z5534,Z1030,Z1030⟩,⟨(R Z1971 u104 104),(R Z6226 u74 74),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2965,Z6961,Z2965,Z2965⟩,⟨Z4932,(R Z7785 u99 99),Z4932,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4952,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1141,(R Z5570 u126 126),Z1141,Z1141⟩,⟨(R u48 Z2038 48),Z6300,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7020,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z343,Z5058,Z343,Z343⟩,⟨Z1380,(R Z5745 u126 126),Z1380,Z1380⟩,⟨Z2242,(R Z6570 u99 99),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7196 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z634,Z5227,Z634,Z634⟩,⟨Z1572,(R (R Z5869 u120 120) u126 126),Z1572,Z1572⟩,⟨(R u112 Z2389 112),(R (R Z6748 u68 68) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3760,Z7354,Z3760,Z3760⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5404 u120 120),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1843,(R Z6104 u74 74),Z1843,Z1843⟩,⟨(R u113 Z2724 113),(R Z6861 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4799,Z7555,Z4799,Z4799⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4981,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5608,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2115,Z6344,Z2115,Z2115⟩,⟨Z3075,Z7065,Z3075,Z3075⟩⟩,⟨⟨Z378,Z5078,Z378,Z378⟩,⟨Z1406,(R Z5777 u126 126),Z1406,Z1406⟩,⟨(R u112 Z2285 112),Z6612,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R Z7220 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z664,(R Z5264 u120 120),Z664,Z664⟩,⟨(R u96 Z1606 96),(R Z5966 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R Z6771 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3863,Z7386,Z3863,Z3863⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5455,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1905,Z6144,Z1905,Z1905⟩,⟨(R (R (R Z2786 u114 114) u120 120) u126 126),(R Z6902 u74 74),(R (R (R Z2786 u114 114) u120 120) u126 126),(R (R (R Z2786 u114 114) u120 120) u126 126)⟩,⟨Z4860,(R Z7735 u99 99),Z4860,Z4860⟩⟩⟩,⟨⟨⟨Z247,Z5004,Z247,Z247⟩,⟨(R u89 Z1286 89),(R Z5686 u127 127),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2164,Z6380,Z2164,Z2164⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7131,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z512,Z5143,Z512,Z512⟩,⟨(R u96 Z1451 96),(R Z5811 u120 120),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2327,Z6680,Z2327,Z2327⟩,⟨Z3510,(R (R Z7260 u74 74) u99 99),Z3510,Z3510⟩⟩,⟨⟨Z695,(R Z5305 u126 126),Z695,Z695⟩,⟨(R u96 Z1653 96),(R Z6012 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R (R Z6797 u68 68) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4076,(R Z7444 u99 99),Z4076,Z4076⟩⟩,⟨⟨(R Z988 u81 81),(R Z5503 u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1937,(R Z6182 u74 74),Z1937,Z1937⟩,⟨(R u113 Z2927 113),Z6931,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4916,Z7761,Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5031,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1329 u25 25),(R Z5716 u127 127),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2202,Z6440,Z2202,Z2202⟩,⟨Z3175,(R Z7174 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z564,(R Z5187 u120 120),Z564,Z564⟩,⟨Z1519,Z5840,Z1519,Z1519⟩,⟨Z2348,(R Z6724 u68 68),Z2348,Z2348⟩,⟨Z3617,Z7293,Z3617,Z3617⟩⟩,⟨⟨Z743,Z5353,Z743,Z743⟩,⟨(R (R Z1762 u66 66) u114 114),Z6050,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2646,(R Z6840 u68 68),Z2646,Z2646⟩,⟨Z4737,Z7494,Z4737,Z4737⟩⟩,⟨⟨(R u21 Z1044 21),(R Z5540 u126 126),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,Z6234,Z1977,Z1977⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6966,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨(R Z4936 u127 127),(R Z7796 u99 99),(R Z4936 u127 127),(R Z4936 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4967,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5576 u127 127),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u48 Z2045 48),(R Z6316 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3041,(R Z7039 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z348,Z5062,Z348,Z348⟩,⟨(R u89 Z1389 89),(R (R Z5749 u120 120) u127 127),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2254 48),(R Z6577 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,(R Z7201 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z645,(R Z5234 u127 127),Z645,Z645⟩,⟨(R u32 Z1576 32),Z5895,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),(R (R Z6754 u68 68) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3764,Z7361,Z3764,Z3764⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z5414 u120 120) u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z6112,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨Z2749,(R Z6867 u68 68),Z2749,Z2749⟩,⟨Z4814,Z7566,Z4814,Z4814⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z4986,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z5642 u127 127),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2134,Z6350,Z2134,Z2134⟩,⟨Z3082,Z7076,Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z5100 u126 126),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u32 Z1419 32),(R Z5786 u126 126),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,⟨Z3451,(R Z7226 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z668,Z5269,Z668,Z668⟩,⟨(R u32 Z1629 32),(R Z5976 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2463 48),(R Z6777 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3875,Z7395,Z3875,Z3875⟩⟩,⟨⟨Z967,(R Z5463 u127 127),Z967,Z967⟩,⟨Z1917,Z6152,Z1917,Z1917⟩,⟨(R u55 Z2807 55),(R (R Z6908 u74 74) u99 99),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨(R Z4875 u127 127),(R Z7740 u99 99),(R Z4875 u127 127),(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨Z263,(R Z5010 u126 126),Z263,Z263⟩,⟨(R u89 Z1293 89),(R Z5696 u126 126),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2176,Z6398,Z2176,Z2176⟩,⟨Z3151,(R Z7142 u99 99),Z3151,Z3151⟩⟩,⟨⟨Z531,(R Z5147 u127 127),Z531,Z531⟩,⟨(R u96 Z1458 96),(R Z5824 u120 120),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2334,Z6704,Z2334,Z2334⟩,⟨Z3528,(R Z7265 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z5309 u120 120) u127 127),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6026 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6803 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z4212,Z7451,Z4212,Z4212⟩⟩,⟨⟨Z999,Z5513,Z999,Z999⟩,⟨Z1955,(R (R Z6198 u74 74) u99 99),Z1955,Z1955⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6939,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,⟨Z4924,(R Z7769 u99 99),Z4924,Z4924⟩⟩⟩,⟨⟨⟨Z300,Z5036,Z300,Z300⟩,⟨(R u89 Z1337 89),Z5726,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2208,(R Z6533 u99 99),Z2208,Z2208⟩,⟨Z3181,(R Z7180 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z588,Z5195,Z588,Z588⟩,⟨(R u32 Z1530 32),(R Z5853 u120 120),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),(R (R Z6731 u68 68) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3654,Z7306,Z3654,Z3654⟩⟩,⟨⟨Z749,(R Z5372 u127 127),Z749,Z749⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6066 u99 99),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6845 u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4757,Z7529,Z4757,Z4757⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5548,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u55 Z1991 55),Z6262,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R (R Z2994 u114 114) u126 126),Z6999,(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4971,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u21 Z1159 21),(R Z5581 u120 120),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨(R Z3048 u127 127),(R Z7045 u74 74),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z352,Z5066,Z352,Z352⟩,⟨(R u89 Z1397 89),(R Z5759 u126 126),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2261 48),(R Z6584 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R Z7207 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z650,Z5252,Z650,Z650⟩,⟨(R u32 Z1580 32),Z5934,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R (R Z6758 u68 68) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3830,(R Z7367 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R u2 Z895 2),Z5422,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6888,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z4819,Z7592,Z4819,Z4819⟩⟩⟩,⟨⟨⟨Z161,Z4994,Z161,Z161⟩,⟨(R u32 Z1215 32),(R (R Z5649 u120 120) u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2142,Z6362,Z2142,Z2142⟩,⟨Z3101,Z7088,Z3101,Z3101⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5109,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1430 32),(R Z5792 u120 120),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2307,Z6646,Z2307,Z2307⟩,⟨Z3456,(R Z7251 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z676,Z5287,Z676,Z676⟩,⟨(R u32 Z1642 32),(R Z5992 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R (R Z6784 u68 68) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3879,Z7401,Z3879,Z3879⟩⟩,⟨⟨Z971,(R Z5477 u120 120),Z971,Z971⟩,⟨Z1922,(R Z6170 u74 74),Z1922,Z1922⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z6912 u74 74),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,⟨(R (R Z4900 u120 120) u127 127),Z7747,(R (R Z4900 u120 120) u127 127),(R (R Z4900 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z281,Z5016,Z281,Z281⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z5701 u127 127),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2185 u74 74),(R Z6414 u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3155 u126 126) u127 127),Z7152,(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z548,(R Z5164 u127 127),Z548,Z548⟩,⟨(R u21 Z1486 21),(R Z5828 u120 120),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2339,(R Z6713 u68 68),Z2339,Z2339⟩,⟨Z3564,(R Z7272 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z735,Z5332,Z735,Z735⟩,⟨Z1723,(R Z6034 u74 74),Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R (R Z6809 u68 68) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z4620 u127 127),(R Z7455 u99 99),(R Z4620 u127 127),(R Z4620 u127 127)⟩⟩,⟨⟨Z1015,Z5526,Z1015,Z1015⟩,⟨Z1960,(R Z6205 u74 74),Z1960,Z1960⟩,⟨Z2946,Z6949,Z2946,Z2946⟩,⟨Z4928,(R Z7774 u99 99),Z4928,Z4928⟩⟩⟩,⟨⟨⟨Z320,(R Z5049 u126 126),Z320,Z320⟩,⟨Z1348,(R Z5731 u127 127),Z1348,Z1348⟩,⟨Z2228,Z6540,Z2228,Z2228⟩,⟨Z3224,(R Z7186 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5202,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1534 32),(R Z5861 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z6738 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3672,Z7313,Z3672,Z3672⟩⟩,⟨⟨Z767,Z5376,Z767,Z767⟩,⟨Z1818,Z6076,Z1818,Z1818⟩,⟨Z2674,(R (R Z6849 u68 68) u99 99),Z2674,Z2674⟩,⟨(R Z4767 u127 127),Z7539,(R Z4767 u127 127),(R Z4767 u127 127)⟩⟩,⟨⟨(R u21 Z1101 21),Z5559,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u55 Z1997 55),Z6272,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2999,(R Z7003 u99 99),Z2999,Z2999⟩,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4949,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,(R Z5564 u126 126),Z1138,Z1138⟩,⟨(R (R Z2027 u104 104) u119 119),Z6292,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7016,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z332,(R Z5055 u127 127),Z332,Z332⟩,⟨Z1377,(R Z5742 u127 127),Z1377,Z1377⟩,⟨(R Z2239 u99 99),Z6562,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3234,(R (R Z7193 u74 74) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z621,Z5223,Z621,Z621⟩,⟨(R u96 Z1556 96),(R Z5866 u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z6745 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3733,Z7325,Z3733,Z3733⟩⟩,⟨⟨Z775,Z5391,Z775,Z775⟩,⟨Z1834,Z6096,Z1834,Z1834⟩,⟨(R (R Z2680 u114 114) u120 120),(R Z6856 u68 68),(R (R Z2680 u114 114) u120 120),(R (R Z2680 u114 114) u120 120)⟩,⟨Z4778,Z7549,Z4778,Z4778⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4977 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u55 Z1167 55),(R (R Z5586 u126 126) u127 127),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6338,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3054,(R Z7059 u99 99),Z3054,Z3054⟩⟩,⟨⟨Z366,(R Z5071 u126 126),Z366,Z366⟩,⟨(R u89 Z1402 89),Z5774,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2279 112),Z6604,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3395,(R Z7217 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z656,Z5261,Z656,Z656⟩,⟨(R u96 Z1601 96),(R Z5960 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R Z6766 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3860,Z7375,Z3860,Z3860⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z5430 u127 127),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1899,Z6138,Z1899,Z1899⟩,⟨(R (R (R Z2782 u114 114) u120 120) u126 126),Z6895,(R (R (R Z2782 u114 114) u120 120) u126 126),(R (R (R Z2782 u114 114) u120 120) u126 126)⟩,⟨Z4854,Z7625,Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5000 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1281 89),(R Z5679 u127 127),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2158,(R Z6368 u99 99),Z2158,Z2158⟩,⟨Z3109,(R Z7128 u99 99),Z3109,Z3109⟩⟩,⟨⟨Z472,Z5127,Z472,Z472⟩,⟨(R u96 Z1445 96),(R Z5807 u120 120),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,Z6668,Z2315,Z2315⟩,⟨Z3465,(R (R Z7257 u74 74) u99 99),Z3465,Z3465⟩⟩,⟨⟨Z692,Z5298,Z692,Z692⟩,⟨(R u96 Z1648 96),(R Z6004 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R Z6791 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4056,Z7409,Z4056,Z4056⟩⟩,⟨⟨(R Z984 u81 81),(R Z5499 u120 120),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1931,(R Z6176 u74 74),Z1931,Z1931⟩,⟨Z2866,(R Z6923 u99 99),Z2866,Z2866⟩,⟨Z4910,Z7753,Z4910,Z4910⟩⟩⟩,⟨⟨⟨Z289,(R Z5028 u127 127),Z289,Z289⟩,⟨Z1324,(R (R Z5707 u126 126) u127 127),Z1324,Z1324⟩,⟨Z2192,Z6424,Z2192,Z2192⟩,⟨Z3165,Z7162,Z3165,Z3165⟩⟩,⟨⟨Z561,Z5184,Z561,Z561⟩,⟨(R u89 Z1505 89),(R (R Z5834 u120 120) u127 127),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2344,(R Z6721 u68 68),Z2344,Z2344⟩,⟨Z3614,(R Z7285 u74 74),Z3614,Z3614⟩⟩,⟨⟨Z740,(R Z5338 u126 126),Z740,Z740⟩,⟨(R Z1759 u114 114),Z6044,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2626 u99 99) u119 119),(R Z6816 u68 68),(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩,⟨(R (R Z4720 u120 120) u127 127),Z7481,(R (R Z4720 u120 120) u127 127),(R (R Z4720 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5537,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1972 u104 104),(R Z6228 u74 74),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6962 u99 99),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨(R Z4933 u120 120),(R Z7788 u99 99),(R Z4933 u120 120),(R Z4933 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4956,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5571 u127 127),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u48 Z2039 48),Z6312,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3028,Z7029,Z3028,Z3028⟩⟩,⟨⟨Z344,Z5059,Z344,Z344⟩,⟨(R Z1381 u25 25),(R Z5746 u127 127),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2243 48),(R Z6572 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7197 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5229,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),(R (R Z5870 u120 120) u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,(R (R Z6749 u68 68) u74 74),Z2401,Z2401⟩,⟨Z3761,Z7355,Z3761,Z3761⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5405,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1844,Z6106,Z1844,Z1844⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z6862 u68 68),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z4805,Z7556,Z4805,Z4805⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4982,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R Z5624 u127 127),(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨Z2121,Z6346,Z2121,Z2121⟩,⟨Z3077,Z7066,Z3077,Z3077⟩⟩,⟨⟨Z379,Z5083,Z379,Z379⟩,⟨Z1411,(R Z5778 u127 127),Z1411,Z1411⟩,⟨(R u112 Z2286 112),Z6620,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R Z7222 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z665,Z5265,Z665,Z665⟩,⟨(R Z1624 u127 127),(R Z5968 u68 68),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2457 48),(R Z6772 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3864,Z7387,Z3864,Z3864⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5456,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1906,Z6146,Z1906,Z1906⟩,⟨(R u55 Z2795 55),(R Z6903 u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z4868,(R Z7736 u99 99),Z4868,Z4868⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5006,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u89 Z1287 89),Z5687,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2165,Z6384,Z2165,Z2165⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7135,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z518,(R Z5144 u120 120),Z518,Z518⟩,⟨(R u96 Z1452 96),(R (R Z5813 u120 120) u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2330,Z6684,Z2330,Z2330⟩,⟨Z3514,(R (R Z7262 u74 74) u99 99),Z3514,Z3514⟩⟩,⟨⟨Z697,(R Z5306 u127 127),Z697,Z697⟩,⟨(R u96 Z1654 96),(R Z6020 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R Z6798 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4084,Z7445,Z4084,Z4084⟩⟩,⟨⟨Z989,(R (R Z5504 u120 120) u126 126),Z989,Z989⟩,⟨Z1943,(R Z6184 u74 74),Z1943,Z1943⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6932,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,⟨Z4921,Z7762,Z4921,Z4921⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5033,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1332 u25 25),Z5720,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2203,Z6442,Z2203,Z2203⟩,⟨Z3176,(R Z7175 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z567,(R (R Z5188 u120 120) u126 126),Z567,Z567⟩,⟨(R u32 Z1520 32),(R (R Z5848 u120 120) u126 126),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R Z6725 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3618,(R Z7298 u99 99),Z3618,Z3618⟩⟩,⟨⟨Z746,(R Z5362 u127 127),Z746,Z746⟩,⟨(R (R Z1763 u66 66) u114 114),Z6052,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2647,(R Z6841 u68 68),Z2647,Z2647⟩,⟨Z4745,(R Z7522 u99 99),Z4745,Z4745⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R Z5541 u127 127),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨(R u55 Z1980 55),Z6236,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2976,(R Z6992 u99 99),Z2976,Z2976⟩,⟨Z4937,Z7806,Z4937,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4968,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1147 u88 88),(R Z5577 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u48 Z2047 48),Z6318,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3045,(R Z7040 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z349,Z5063,Z349,Z349⟩,⟨(R u89 Z1390 89),(R Z5751 u127 127),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2255 48),(R Z6578 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,(R Z7202 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z646,Z5236,Z646,Z646⟩,⟨(R u32 Z1577 32),Z5914,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6755 u68 68) u74 74) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3827,(R Z7362 u99 99),Z3827,Z3827⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5416 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),Z6114,(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨Z2750,(R Z6868 u68 68),Z2750,Z2750⟩,⟨Z4816,(R Z7588 u99 99),Z4816,Z4816⟩⟩⟩,⟨⟨⟨Z158,Z4991,Z158,Z158⟩,⟨(R u32 Z1203 32),(R Z5643 u120 120),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2135,Z6351,Z2135,Z2135⟩,⟨Z3086,Z7079,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z443 65),(R Z5101 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1420 32),(R Z5787 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2300,Z6632,Z2300,Z2300⟩,⟨Z3452,(R (R Z7248 u74 74) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z669,Z5272,Z669,Z669⟩,⟨(R u32 Z1633 32),(R Z5978 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2465 48),(R Z6779 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3876,Z7396,Z3876,Z3876⟩⟩,⟨⟨Z968,Z5464,Z968,Z968⟩,⟨Z1918,Z6160,Z1918,Z1918⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z6909 u74 74),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,⟨Z4877,Z7741,Z4877,Z4877⟩⟩⟩,⟨⟨⟨Z267,Z5013,Z267,Z267⟩,⟨(R u89 Z1296 89),(R Z5697 u127 127),(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2179,Z6400,Z2179,Z2179⟩,⟨(R (R Z3152 u126 126) u127 127),(R Z7143 u99 99),(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5149,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1466,Z5825,Z1466,Z1466⟩,⟨Z2335,Z6708,Z2335,Z2335⟩,⟨Z3530,(R Z7266 u74 74),Z3530,Z3530⟩⟩,⟨⟨Z721,(R (R Z5312 u126 126) u127 127),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6804 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z4512 u127 127),Z7452,(R Z4512 u127 127),(R Z4512 u127 127)⟩⟩,⟨⟨Z1009,Z5514,Z1009,Z1009⟩,⟨Z1956,(R (R Z6200 u74 74) u99 99),Z1956,Z1956⟩,⟨(R u113 Z2936 113),Z6940,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4925,(R Z7770 u99 99),Z4925,Z4925⟩⟩⟩,⟨⟨⟨Z308,Z5042,Z308,Z308⟩,⟨(R u89 Z1338 89),Z5727,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2209,(R Z6534 u99 99),Z2209,Z2209⟩,⟨Z3182,(R Z7181 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z590,Z5196,Z590,Z590⟩,⟨(R u32 Z1531 32),(R Z5857 u120 120),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),(R Z6732 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3656,Z7307,Z3656,Z3656⟩⟩,⟨⟨Z761,Z5373,Z761,Z761⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6068 u99 99),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6846 u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4760,(R Z7532 u99 99),Z4760,Z4760⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5550 u127 127),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u55 Z1993 55),Z6264,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2996 u114 114),Z7000,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4972,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u21 Z1160 21),(R (R Z5582 u120 120) u126 126),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2084,Z6324,Z2084,Z2084⟩,⟨Z3049,(R Z7046 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z353,Z5067,Z353,Z353⟩,⟨(R u89 Z1398 89),(R Z5760 u127 127),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2269 112),(R Z6592 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,(R Z7208 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z651,Z5253,Z651,Z651⟩,⟨(R u32 Z1581 32),Z5946,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R (R Z6761 u68 68) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3831,(R Z7368 u99 99),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5423,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1873,Z6130,Z1873,Z1873⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6891,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4820,Z7595,Z4820,Z4820⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4995,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),(R (R Z5652 u126 126) u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,Z6363,Z2144,Z2144⟩,⟨Z3103,Z7089,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z450 65),(R Z5111 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1431 32),(R Z5794 u126 126),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2310,Z6648,Z2310,Z2310⟩,⟨Z3460,(R Z7252 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z678,(R Z5288 u120 120),Z678,Z678⟩,⟨(R u96 Z1643 96),(R (R Z5994 u68 68) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R Z6785 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3880,(R Z7402 u99 99),Z3880,Z3880⟩⟩,⟨⟨Z972,(R Z5480 u127 127),Z972,Z972⟩,⟨Z1923,(R Z6171 u74 74),Z1923,Z1923⟩,⟨(R u55 Z2841 55),(R Z6915 u74 74),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨(R (R Z4903 u126 126) u127 127),Z7748,(R (R Z4903 u126 126) u127 127),(R (R Z4903 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z282,(R Z5017 u120 120),Z282,Z282⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z5702 u120 120),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2186 u74 74),(R Z6416 u99 99),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3156 u126 126),Z7153,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z557,Z5167,Z557,Z557⟩,⟨(R Z1489 u25 25),(R Z5830 u126 126),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2340,(R (R Z6714 u68 68) u74 74),Z2340,Z2340⟩,⟨Z3566,(R Z7273 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z736,Z5334,Z736,Z736⟩,⟨(R u2 Z1727 2),(R Z6035 u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z6810 u68 68),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z4632,(R Z7456 u99 99),Z4632,Z4632⟩⟩,⟨⟨Z1017,Z5529,Z1017,Z1017⟩,⟨Z1968,(R Z6212 u74 74),Z1968,Z1968⟩,⟨Z2958,(R Z6950 u99 99),Z2958,Z2958⟩,⟨Z4929,(R Z7775 u99 99),Z4929,Z4929⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z5050 u127 127),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1359 u74 74),Z5733,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2231,Z6546,Z2231,Z2231⟩,⟨(R u55 Z3225 55),(R Z7187 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R Z614 u74 74),Z5203,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1535 32),(R (R Z5862 u126 126) u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),(R (R Z6739 u68 68) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3675,Z7314,Z3675,Z3675⟩⟩,⟨⟨Z771,Z5379,Z771,Z771⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨(R (R Z2675 u114 114) u120 120),(R (R Z6850 u68 68) u99 99),(R (R Z2675 u114 114) u120 120),(R (R Z2675 u114 114) u120 120)⟩,⟨Z4769,Z7540,Z4769,Z4769⟩⟩,⟨⟨(R u21 Z1102 21),Z5560,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2018,Z6276,Z2018,Z2018⟩,⟨Z3005,(R Z7004 u99 99),Z3005,Z3005⟩,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4950 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,(R Z5565 u127 127),Z1139,Z1139⟩,⟨(R (R (R Z2028 u99 99) u104 104) u119 119),Z6294,(R (R (R Z2028 u99 99) u104 104) u119 119),(R (R (R Z2028 u99 99) u104 104) u119 119)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7017,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z333,(R (R Z5056 u126 126) u127 127),Z333,Z333⟩,⟨Z1378,(R Z5743 u120 120),Z1378,Z1378⟩,⟨(R Z2240 u99 99),Z6564,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3264,(R Z7194 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z622,Z5224,Z622,Z622⟩,⟨(R u96 Z1557 96),(R Z5867 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),(R Z6746 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3758,Z7327,Z3758,Z3758⟩⟩,⟨⟨Z777,(R Z5393 u120 120),Z777,Z777⟩,⟨Z1838,Z6100,Z1838,Z1838⟩,⟨(R u113 Z2712 113),(R Z6857 u68 68),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4779,Z7550,Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4978 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u55 Z1168 55),(R Z5597 u127 127),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2110,Z6340,Z2110,Z2110⟩,⟨Z3060,Z7061,Z3060,Z3060⟩⟩,⟨⟨Z374,(R Z5072 u127 127),Z374,Z374⟩,⟨Z1403,(R Z5775 u120 120),Z1403,Z1403⟩,⟨(R u112 Z2280 112),Z6606,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3397,(R (R Z7218 u74 74) u99 99),Z3397,Z3397⟩⟩,⟨⟨Z658,Z5262,Z658,Z658⟩,⟨(R u96 Z1603 96),(R (R Z5962 u68 68) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R Z6769 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3861,Z7376,Z3861,Z3861⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z5452 u126 126),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1900,Z6140,Z1900,Z1900⟩,⟨(R (R Z2783 u114 114) u120 120),Z6898,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,⟨(R Z4857 u126 126),(R Z7733 u99 99),(R Z4857 u126 126),(R Z4857 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5001 u127 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1283 89),Z5681,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2161,Z6372,Z2161,Z2161⟩,⟨Z3115,Z7129,Z3115,Z3115⟩⟩,⟨⟨(R u2 Z473 2),(R Z5137 u127 127),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1446 96),(R Z5809 u126 126),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,Z6670,Z2318,Z2318⟩,⟨Z3467,(R (R Z7258 u74 74) u99 99),Z3467,Z3467⟩⟩,⟨⟨Z693,(R Z5303 u120 120),Z693,Z693⟩,⟨(R u96 Z1650 96),(R Z6006 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),(R Z6793 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4060,Z7413,Z4060,Z4060⟩⟩,⟨⟨(R Z985 u81 81),(R Z5501 u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1932,(R Z6178 u74 74),Z1932,Z1932⟩,⟨(R u113 Z2921 113),Z6927,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4911,Z7757,Z4911,Z4911⟩⟩⟩,⟨⟨⟨Z293,Z5029,Z293,Z293⟩,⟨Z1327,Z5712,Z1327,Z1327⟩,⟨Z2193,Z6428,Z2193,Z2193⟩,⟨Z3166,Z7172,Z3166,Z3166⟩⟩,⟨⟨Z562,(R Z5185 u126 126),Z562,Z562⟩,⟨(R u89 Z1511 89),(R Z5836 u127 127),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2345,(R (R Z6722 u68 68) u99 99),Z2345,Z2345⟩,⟨Z3615,(R Z7291 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z741,(R Z5339 u127 127),Z741,Z741⟩,⟨(R Z1760 u66 66),Z6046,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2628,(R Z6817 u68 68),Z2628,Z2628⟩,⟨(R Z4724 u126 126),Z7491,(R Z4724 u126 126),(R Z4724 u126 126)⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5538 u120 120),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z1974 u104 104),(R Z6230 u74 74),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6964,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z4934,(R Z7789 u99 99),Z4934,Z4934⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4958,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5573 u120 120),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u48 Z2041 48),(R Z6313 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3029,Z7035,Z3029,Z3029⟩⟩,⟨⟨Z345,Z5060,Z345,Z345⟩,⟨(R Z1382 u25 25),(R Z5747 u120 120),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2248 48),(R Z6574 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7199 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5230,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R (R Z6750 u68 68) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3762,Z7359,Z3762,Z3762⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5406 u126 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1858,Z6108,Z1858,Z1858⟩,⟨Z2734,(R Z6863 u68 68),Z2734,Z2734⟩,⟨Z4807,Z7559,Z4807,Z4807⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4983,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R Z5628 u120 120),(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨Z2131,Z6348,Z2131,Z2131⟩,⟨Z3078,Z7068,Z3078,Z3078⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5093,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1413,(R (R Z5784 u120 120) u126 126),Z1413,Z1413⟩,⟨(R u112 Z2287 112),Z6624,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3437,(R Z7224 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z666,(R Z5266 u126 126),Z666,Z666⟩,⟨(R u32 Z1627 32),(R Z5970 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2458 48),(R Z6773 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3873,Z7390,Z3873,Z3873⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5459,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1911,Z6148,Z1911,Z1911⟩,⟨(R u55 Z2796 55),(R Z6904 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z4870,(R Z7738 u99 99),Z4870,Z4870⟩⟩⟩,⟨⟨⟨Z261,Z5007,Z261,Z261⟩,⟨(R u89 Z1290 89),(R Z5692 u127 127),(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2167,Z6392,Z2167,Z2167⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7138 u99 99),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z519,Z5145,Z519,Z519⟩,⟨(R u96 Z1456 96),(R Z5815 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2332,Z6686,Z2332,Z2332⟩,⟨Z3515,(R (R Z7263 u74 74) u99 99),Z3515,Z3515⟩⟩,⟨⟨Z705,(R Z5307 u120 120),Z705,Z705⟩,⟨(R u96 Z1657 96),(R Z6022 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),(R Z6799 u68 68),(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z4100,Z7446,Z4100,Z4100⟩⟩,⟨⟨Z995,(R (R Z5505 u120 120) u127 127),Z995,Z995⟩,⟨Z1946,(R Z6194 u74 74),Z1946,Z1946⟩,⟨(R u113 Z2930 113),Z6933,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4922,Z7766,Z4922,Z4922⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5034 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1333,(R Z5723 u126 126),Z1333,Z1333⟩,⟨Z2204,Z6444,Z2204,Z2204⟩,⟨Z3179,(R Z7178 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z574,(R (R Z5189 u120 120) u127 127),Z574,Z574⟩,⟨(R u32 Z1522 32),(R (R Z5849 u120 120) u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),(R Z6726 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3619,Z7301,Z3619,Z3619⟩⟩,⟨⟨Z747,Z5368,Z747,Z747⟩,⟨Z1770,Z6062,Z1770,Z1770⟩,⟨Z2648,(R Z6842 u68 68),Z2648,Z2648⟩,⟨Z4751,Z7524,Z4751,Z4751⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5543,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u55 Z1989 55),Z6244,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2988,Z6994,Z2988,Z2988⟩,⟨Z4938,Z7848,Z4938,Z4938⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4969,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1148,(R Z5579 u126 126),Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z6320,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3046 u127 127),(R Z7043 u74 74),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z350,Z5064,Z350,Z350⟩,⟨Z1394,(R Z5757 u120 120),Z1394,Z1394⟩,⟨(R u48 Z2259 48),(R Z6579 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3335,(R Z7205 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z647,Z5242,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5922,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R (R Z6756 u68 68) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3828,(R Z7364 u99 99),Z3828,Z3828⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z5417 u126 126) u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),Z6116,(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨Z2754,(R Z6872 u68 68),Z2754,Z2754⟩,⟨Z4817,Z7590,Z4817,Z4817⟩⟩⟩,⟨⟨⟨Z159,Z4992,Z159,Z159⟩,⟨(R u32 Z1209 32),(R Z5646 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨Z3087,Z7082,Z3087,Z3087⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5106,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1425 32),(R (R Z5788 u126 126) u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2301,Z6636,Z2301,Z2301⟩,⟨Z3454,(R Z7249 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z670,Z5277,Z670,Z670⟩,⟨(R u32 Z1636 32),(R Z5980 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),(R Z6780 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3877,Z7397,Z3877,Z3877⟩⟩,⟨⟨Z969,Z5473,Z969,Z969⟩,⟨Z1919,Z6164,Z1919,Z1919⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R Z6910 u74 74),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,⟨(R Z4896 u126 126),Z7745,(R Z4896 u126 126),(R Z4896 u126 126)⟩⟩⟩,⟨⟨⟨Z276,Z5014,Z276,Z276⟩,⟨(R u89 Z1299 89),(R Z5698 u120 120),(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2183,Z6410,Z2183,Z2183⟩,⟨(R (R Z3153 u126 126) u127 127),Z7145,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5152,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u21 Z1475 21),(R Z5826 u126 126),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2336,Z6710,Z2336,Z2336⟩,⟨Z3531,(R Z7270 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R Z723 u74 74),Z5329,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6805 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z4536,(R Z7453 u99 99),Z4536,Z4536⟩⟩,⟨⟨Z1010,(R Z5519 u126 126),Z1010,Z1010⟩,⟨Z1957,(R Z6202 u74 74),Z1957,Z1957⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6943,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,⟨Z4926,(R Z7771 u99 99),Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z309,Z5044,Z309,Z309⟩,⟨(R u89 Z1340 89),(R Z5728 u120 120),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2219,(R Z6535 u99 99),Z2219,Z2219⟩,⟨Z3184,(R Z7182 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z591,Z5197,Z591,Z591⟩,⟨(R u32 Z1532 32),(R (R Z5858 u120 120) u126 126),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R Z6734 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3658,Z7310,Z3658,Z3658⟩⟩,⟨⟨Z764,Z5374,Z764,Z764⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6070,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6847 u68 68),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4762,(R Z7533 u99 99),Z4762,Z4762⟩⟩,⟨⟨Z1095,(R Z5557 u126 126),Z1095,Z1095⟩,⟨(R u55 Z1994 55),Z6268,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z7001 u99 99),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4973,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R (R Z5583 u120 120) u127 127),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6328,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z3050 u127 127),(R Z7047 u74 74),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z354,Z5068,Z354,Z354⟩,⟨(R u89 Z1399 89),(R Z5764 u120 120),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2273 112),(R Z6594 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3392,(R Z7209 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z652,(R Z5257 u127 127),Z652,Z652⟩,⟨(R u32 Z1582 32),(R Z5954 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),(R (R Z6762 u68 68) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3832,Z7371,Z3832,Z3832⟩⟩,⟨⟨Z920,Z5425,Z920,Z920⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6132,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6892 u99 99),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨(R Z4822 u120 120),Z7596,(R Z4822 u120 120),(R Z4822 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4996,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1218 32),Z5658,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2145,Z6364,Z2145,Z2145⟩,⟨Z3104,Z7093,Z3104,Z3104⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z5114 u127 127),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1432 32),(R Z5795 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,Z6652,Z2312,Z2312⟩,⟨Z3462,(R Z7254 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z679,(R Z5291 u127 127),Z679,Z679⟩,⟨(R u96 Z1644 96),(R (R Z5996 u68 68) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z6786 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3881,Z7404,Z3881,Z3881⟩⟩,⟨⟨Z979,(R Z5484 u120 120),Z979,Z979⟩,⟨Z1924,(R Z6172 u74 74),Z1924,Z1924⟩,⟨(R u55 Z2843 55),(R Z6916 u74 74),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z4904,Z7749,Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z283,Z5018,Z283,Z283⟩,⟨(R u89 (R Z1305 u81 81) 89),(R (R Z5703 u120 120) u126 126),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R Z2187 u74 74),Z6418,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3157 u127 127),Z7155,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z558,Z5173,Z558,Z558⟩,⟨(R u89 Z1498 89),(R Z5831 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2341,(R Z6715 u68 68),Z2341,Z2341⟩,⟨Z3572,(R Z7275 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z737,Z5335,Z737,Z737⟩,⟨(R u2 Z1730 2),(R Z6036 u74 74),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u113 Z2603 113),(R Z6811 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z4684,(R Z7459 u99 99),Z4684,Z4684⟩⟩,⟨⟨Z1019,(R Z5531 u127 127),Z1019,Z1019⟩,⟨Z1969,(R Z6216 u74 74),Z1969,Z1969⟩,⟨Z2959,Z6952,Z2959,Z2959⟩,⟨Z4930,(R Z7781 u99 99),Z4930,Z4930⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z5051 u120 120),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1360,(R Z5734 u120 120),Z1360,Z1360⟩,⟨(R Z2236 u99 99),Z6548,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u55 Z3226 55),(R Z7188 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z616 u68 68),Z5211,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1546 96),(R Z5863 u120 120),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R Z6740 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3677,Z7319,Z3677,Z3677⟩⟩,⟨⟨Z772,(R Z5380 u126 126),Z772,Z772⟩,⟨Z1822,Z6084,Z1822,Z1822⟩,⟨(R (R Z2676 u114 114) u120 120),(R (R Z6851 u68 68) u99 99),(R (R Z2676 u114 114) u120 120),(R (R Z2676 u114 114) u120 120)⟩,⟨Z4773,Z7545,Z4773,Z4773⟩⟩,⟨⟨(R u21 Z1104 21),Z5561,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u119 119),Z6284,(R (R (R Z2024 u99 99) u104 104) u119 119),(R (R (R Z2024 u99 99) u104 104) u119 119)⟩,⟨Z3006,(R Z7006 u99 99),Z3006,Z3006⟩,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4951 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5569,Z1140,Z1140⟩,⟨(R u48 Z2035 48),Z6298,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7019,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z340,Z5057,Z340,Z340⟩,⟨Z1379,Z5744,Z1379,Z1379⟩,⟨(R Z2241 u99 99),Z6568,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7195 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z628,Z5225,Z628,Z628⟩,⟨(R u96 Z1559 96),(R (R Z5868 u126 126) u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z6747 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3759,(R Z7353 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5394,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1840,(R Z6102 u74 74),Z1840,Z1840⟩,⟨(R u113 Z2713 113),(R Z6860 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4793,Z7551,Z4793,Z4793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4979,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,Z5603,Z1191,Z1191⟩,⟨Z2113,Z6342,Z2113,Z2113⟩,⟨Z3061,Z7062,Z3061,Z3061⟩⟩,⟨⟨Z377,Z5077,Z377,Z377⟩,⟨Z1404,Z5776,Z1404,Z1404⟩,⟨(R u112 Z2281 112),Z6608,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3399,(R Z7219 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z660,Z5263,Z660,Z660⟩,⟨(R u96 Z1604 96),(R (R Z5964 u68 68) u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R (R Z6770 u68 68) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3862,Z7380,Z3862,Z3862⟩⟩,⟨⟨Z936,(R Z5453 u127 127),Z936,Z936⟩,⟨Z1901,Z6142,Z1901,Z1901⟩,⟨(R (R Z2785 u114 114) u126 126),(R Z6901 u74 74),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,⟨(R Z4858 u127 127),(R Z7734 u99 99),(R Z4858 u127 127),(R Z4858 u127 127)⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5002,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u89 Z1284 89),Z5684,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2162,Z6376,Z2162,Z2162⟩,⟨Z3121,Z7130,Z3121,Z3121⟩⟩,⟨⟨Z475,Z5138,Z475,Z475⟩,⟨(R u96 Z1450 96),(R Z5810 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2326,Z6672,Z2326,Z2326⟩,⟨Z3509,(R (R Z7259 u74 74) u99 99),Z3509,Z3509⟩⟩,⟨⟨Z694,Z5304,Z694,Z694⟩,⟨(R u96 Z1651 96),(R Z6008 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R Z6796 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4068,(R Z7414 u99 99),Z4068,Z4068⟩⟩,⟨⟨(R Z986 u81 81),(R Z5502 u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1934,(R Z6180 u74 74),Z1934,Z1934⟩,⟨(R u113 Z2924 113),Z6930,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4913,Z7758,Z4913,Z4913⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5030,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1328 u25 25),(R Z5713 u120 120),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2201,Z6432,Z2201,Z2201⟩,⟨Z3167,(R Z7173 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z563,(R Z5186 u127 127),Z563,Z563⟩,⟨(R Z1516 u85 85),(R (R Z5837 u126 126) u127 127),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2346,(R Z6723 u68 68),Z2346,Z2346⟩,⟨Z3616,(R Z7292 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z742,Z5342,Z742,Z742⟩,⟨(R (R Z1761 u66 66) u114 114),Z6048,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2645,(R (R Z6839 u68 68) u99 99),Z2645,Z2645⟩,⟨(R (R Z4732 u126 126) u127 127),(R Z7492 u99 99),(R (R Z4732 u126 126) u127 127),(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5539,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R Z1976 u104 104),(R Z6232 u74 74),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6965,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨(R Z4935 u126 126),(R Z7795 u99 99),(R Z4935 u126 126),(R Z4935 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4966,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5574,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u48 Z2044 48),(R Z6314 u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3035,(R Z7037 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z347,Z5061,Z347,Z347⟩,⟨(R u89 Z1388 89),(R (R Z5748 u120 120) u126 126),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2249 48),(R Z6576 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7200 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z5231 u120 120),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1575 32),(R (R Z5872 u126 126) u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R (R Z6751 u68 68) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3763,Z7360,Z3763,Z3763⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5407 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6110,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2748,(R Z6866 u68 68),Z2748,Z2748⟩,⟨(R Z4812 u127 127),Z7564,(R Z4812 u127 127),(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4985,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R Z5631 u127 127),(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨Z2133,Z6349,Z2133,Z2133⟩,⟨Z3080,Z7069,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z5097,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u32 Z1414 32),(R (R Z5785 u120 120) u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2292,Z6628,Z2292,Z2292⟩,⟨Z3439,(R Z7225 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z667,(R Z5267 u127 127),Z667,Z667⟩,⟨(R u32 Z1628 32),(R Z5974 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R Z6774 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3874,Z7391,Z3874,Z3874⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z5462 u126 126),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1912,Z6150,Z1912,Z1912⟩,⟨(R u55 Z2797 55),(R Z6907 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z4871,(R Z7739 u99 99),Z4871,Z4871⟩⟩⟩,⟨⟨⟨Z262,(R Z5008 u120 120),Z262,Z262⟩,⟨(R u89 Z1292 89),(R Z5694 u120 120),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2170,Z6396,Z2170,Z2170⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7139 u99 99),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z522,(R Z5146 u126 126),Z522,Z522⟩,⟨(R u96 Z1457 96),(R (R Z5816 u126 126) u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2333,Z6688,Z2333,Z2333⟩,⟨Z3527,(R (R Z7264 u74 74) u99 99),Z3527,Z3527⟩⟩,⟨⟨Z706,(R (R Z5308 u120 120) u126 126),Z706,Z706⟩,⟨(R u96 (R Z1658 u88 88) 96),(R Z6024 u68 68),(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u113 Z2511 113),(R Z6800 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z4124,Z7450,Z4124,Z4124⟩⟩,⟨⟨Z997,(R (R Z5508 u126 126) u127 127),Z997,Z997⟩,⟨Z1950,(R Z6196 u74 74),Z1950,Z1950⟩,⟨(R u113 Z2933 113),(R Z6937 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4923,Z7768,Z4923,Z4923⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z5035 u127 127),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1335 89),(R Z5724 u127 127),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2205,Z6448,Z2205,Z2205⟩,⟨Z3180,(R (R Z7179 u74 74) u99 99),Z3180,Z3180⟩⟩,⟨⟨Z586,(R (R Z5192 u126 126) u127 127),Z586,Z586⟩,⟨(R u32 Z1523 32),(R (R Z5852 u126 126) u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),(R Z6729 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3620,Z7305,Z3620,Z3620⟩⟩,⟨⟨Z748,(R Z5369 u120 120),Z748,Z748⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6064,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6843 u68 68),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4754,Z7525,Z4754,Z4754⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z5547 u120 120),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1990,(R Z6260 u99 99),Z1990,Z1990⟩,⟨(R (R Z2993 u114 114) u126 126),Z6995,(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4970,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z5580 u127 127),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u48 Z2050 48),Z6321,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3047 u127 127),(R (R Z7044 u74 74) u99 99),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z351,Z5065,Z351,Z351⟩,⟨Z1395,Z5758,Z1395,Z1395⟩,⟨(R u48 Z2260 48),(R Z6580 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3337,(R (R Z7206 u74 74) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z648,Z5247,Z648,Z648⟩,⟨(R u32 Z1579 32),Z5930,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),(R (R Z6757 u68 68) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3829,(R Z7365 u99 99),Z3829,Z3829⟩⟩,⟨⟨Z883,Z5420,Z883,Z883⟩,⟨(R (R Z1870 u68 68) u104 104),Z6118,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6884 u74 74),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4818,Z7591,Z4818,Z4818⟩⟩⟩,⟨⟨⟨Z160,Z4993,Z160,Z160⟩,⟨(R u32 Z1210 32),(R (R Z5648 u120 120) u126 126),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2138,Z6361,Z2138,Z2138⟩,⟨Z3100,(R Z7086 u99 99),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z447 65),Z5107,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1426 32),Z5791,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2306,Z6644,Z2306,Z2306⟩,⟨Z3455,(R Z7250 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z671,(R Z5284 u127 127),Z671,Z671⟩,⟨(R u32 Z1638 32),(R Z5990 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2467 48),(R Z6783 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3878,Z7398,Z3878,Z3878⟩⟩,⟨⟨Z970,Z5476,Z970,Z970⟩,⟨Z1920,Z6168,Z1920,Z1920⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z6911 u74 74),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,⟨(R Z4897 u127 127),Z7746,(R Z4897 u127 127),(R Z4897 u127 127)⟩⟩⟩,⟨⟨⟨Z277,Z5015,Z277,Z277⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z5700 u126 126),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2184 u74 74),Z6412,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3154 u126 126) u127 127),Z7146,(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩⟩,⟨⟨Z543,Z5160,Z543,Z543⟩,⟨(R u21 Z1481 21),(R Z5827 u127 127),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2338,Z6712,Z2338,Z2338⟩,⟨Z3533,(R Z7271 u74 74),Z3533,Z3533⟩⟩,⟨⟨Z724,Z5330,Z724,Z724⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z6808 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z4560,(R Z7454 u99 99),Z4560,Z4560⟩⟩,⟨⟨Z1014,Z5524,Z1014,Z1014⟩,⟨Z1958,(R Z6204 u74 74),Z1958,Z1958⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6946,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,⟨Z4927,(R Z7773 u99 99),Z4927,Z4927⟩⟩⟩,⟨⟨⟨Z310,(R Z5046 u127 127),Z310,Z310⟩,⟨(R u89 Z1342 89),(R Z5730 u126 126),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2227,(R Z6536 u99 99),Z2227,Z2227⟩,⟨(R u55 Z3222 55),(R Z7185 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5198,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1533 32),(R (R Z5859 u120 120) u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R Z6735 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3660,(R Z7311 u99 99),Z3660,Z3660⟩⟩,⟨⟨Z766,Z5375,Z766,Z766⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6072,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2664,(R (R Z6848 u68 68) u99 99),Z2664,Z2664⟩,⟨Z4763,(R Z7534 u99 99),Z4763,Z4763⟩⟩,⟨⟨(R u21 Z1099 21),(R Z5558 u127 127),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u55 Z1996 55),Z6270,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2998 u114 114) u126 126),(R Z7002 u99 99),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4974,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z5584 u126 126),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6330,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3051 u127 127),(R Z7050 u74 74),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z359,(R Z5069 u120 120),Z359,Z359⟩,⟨(R u89 Z1400 89),Z5765,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2274 112),(R Z6596 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3393,(R Z7212 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z653,Z5258,Z653,Z653⟩,⟨(R u96 Z1599 96),(R Z5956 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R Z6764 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3858,Z7372,Z3858,Z3858⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5427 u120 120),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6134 u99 99),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2770,Z6893,Z2770,Z2770⟩,⟨Z4843,(R Z7598 u99 99),Z4843,Z4843⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4997,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1219 32),(R Z5659 u120 120),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2146,(R Z6365 u99 99),Z2146,Z2146⟩,⟨Z3105,(R Z7098 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u2 Z470 2),Z5116,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1440 96),(R Z5801 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,Z6656,Z2313,Z2313⟩,⟨Z3463,(R Z7255 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z680,Z5292,Z680,Z680⟩,⟨(R u96 Z1646 96),(R Z5998 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R Z6787 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3885,Z7405,Z3885,Z3885⟩⟩,⟨⟨Z980,(R Z5487 u127 127),Z980,Z980⟩,⟨Z1927,(R Z6174 u74 74),Z1927,Z1927⟩,⟨(R u55 Z2844 55),Z6917,(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z4905,Z7751,Z4905,Z4905⟩⟩⟩,⟨⟨⟨Z287,(R Z5019 u126 126),Z287,Z287⟩,⟨(R u89 (R Z1306 u81 81) 89),(R (R Z5704 u120 120) u127 127),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R Z2188 u74 74),Z6420,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3163,Z7156,Z3163,Z3163⟩⟩,⟨⟨Z559,(R Z5179 u120 120),Z559,Z559⟩,⟨(R u89 Z1499 89),(R Z5832 u120 120),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2342,(R Z6717 u68 68),Z2342,Z2342⟩,⟨Z3575,(R Z7276 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z738,(R Z5336 u120 120),Z738,Z738⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6040,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2605 113),(R Z6813 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z4696 u120 120),(R Z7460 u99 99),(R Z4696 u120 120),(R Z4696 u120 120)⟩⟩,⟨⟨Z1024,Z5533,Z1024,Z1024⟩,⟨Z1970,(R Z6224 u74 74),Z1970,Z1970⟩,⟨Z2962,Z6957,Z2962,Z2962⟩,⟨Z4931,(R Z7782 u99 99),Z4931,Z4931⟩⟩⟩,⟨⟨⟨Z329,(R (R Z5052 u120 120) u126 126),Z329,Z329⟩,⟨Z1369,(R Z5737 u127 127),Z1369,Z1369⟩,⟨(R Z2237 u99 99),Z6552,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u55 Z3228 55),(R Z7189 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5213,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1547 96),(R (R Z5864 u120 120) u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R Z6741 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3708,Z7322,Z3708,Z3708⟩⟩,⟨⟨Z773,(R Z5381 u127 127),Z773,Z773⟩,⟨Z1824,Z6092,Z1824,Z1824⟩,⟨(R (R Z2677 u114 114) u120 120),(R (R Z6853 u68 68) u99 99),(R (R Z2677 u114 114) u120 120),(R (R Z2677 u114 114) u120 120)⟩,⟨Z4774,Z7546,Z4774,Z4774⟩⟩,⟨⟨(R u21 Z1105 21),(R Z5562 u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2025 u99 99) u104 104),Z6288,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z3009,(R Z7007 u99 99),Z3009,Z3009⟩,Z4947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31029 ok31029)
