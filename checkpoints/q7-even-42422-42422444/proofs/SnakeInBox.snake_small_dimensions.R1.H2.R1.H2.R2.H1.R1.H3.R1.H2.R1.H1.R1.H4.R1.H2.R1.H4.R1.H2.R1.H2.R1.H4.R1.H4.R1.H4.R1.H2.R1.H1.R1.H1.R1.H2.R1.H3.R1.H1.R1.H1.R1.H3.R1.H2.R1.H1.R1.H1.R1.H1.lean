import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s26336 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 963877534855512118) (lf 286731) (lf 286731)) (node (lf 12819226767) (lf 9371864823832450269238) (lf 12819226767) (lf 12819226767)) (node (lf 5973385289) (lf 141303619682412) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 111063962845254) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96216999387271) (lf 8855220860888101011472) (lf 96216999387271) (lf 96216999387271)) (node (lf 16845856923) (lf 9372062999808240975958) (lf 16845856923) (lf 16845856923)) (node (lf 8523603999) (lf 639588120148426764) (lf 8523603999) (lf 8523603999)) (lf 3424537)) (node (node (lf 10404224882845128286218) (lf 8043600157037493141532) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1630403) (lf 141300801323022) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 7748524301755060109326) (lf 136905372803273) (lf 136905372803273)) (lf 3490145)) (node (node (lf 125906229502117) (lf 7896026211044618059816) (lf 125906229502117) (lf 125906229502117)) (node (lf 999913480378728590) (lf 1157559255659610148) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511223) (lf 1107970178648211482) (lf 69827109511223) (lf 69827109511223)) (lf 900799095143424016))) (node (node (node (lf 40134926082057) (lf 1080976068271767587) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 8043708259921224646714) (lf 11879653521) (lf 11879653521)) (node (lf 1794139) (lf 9529573384) (lf 1794139) (lf 1794139)) (lf 1153061708849987774)) (node (node (lf 44531361882121) (lf 5829873772398985314328) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091067) (lf 88521021014024) (lf 16980091067) (lf 16980091067)) (node (lf 106390194915959185433296928) (lf 7748380185467472363532) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162407)) (node (node (lf 10478164998020239958028) (lf 9150566931048665137180) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 127008023060679) (lf 141297579147286) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639371844329504812) (lf 9224470993237368012814) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3244397)) (node (node (lf 127004935774343) (lf 9150512894450206359592) (lf 127004935774343) (lf 127004935774343)) (node (lf 16174948557) (lf 141298385125414) (lf 16174948557) (lf 16174948557)) (node (lf 140204310192311) (lf 8560181053094384680996) (lf 140204310192311) (lf 140204310192311)) (lf 774704900767768604))) (node (node (node (lf 9887797121270329483274) (lf 1135024762163740707) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93696104730989123407757334) (lf 9371873840927309676616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 11006148616) (lf 138003407855771) (lf 138003407855771)) (lf 3285391)) (node (node (lf 14295474309) (lf 7896026202248525037592) (lf 14295474309) (lf 14295474309)) (node (lf 8523341871) (lf 135250735710216) (lf 8523341871) (lf 8523341871)) (node (lf 2900002) (lf 738668406630432782) (lf 2900002) (lf 2900002)) (lf 3408193)) (node (node (lf 34636696838159) (lf 7896026205547059920926) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485877768) (lf 141303619682326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1153054011328954544) (lf 884758) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3309941)) (node (node (lf 89464347826477860678582280) (lf 7822230230848925761582) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089990970954113218) (lf 17248977012) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775325369) (lf 137450094542886) (lf 136905775325369) (lf 136905775325369)) (lf 954849988058570782))) (node (node (node (lf 1171471) (lf 9371630615761105649680) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 8043744299713359953998) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 884744) (lf 14832853197) (lf 14832853197)) (lf 3293453)) (node (node (lf 31337759301641) (lf 7822131141761518780444) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 141296640294924) (lf 1564861) (lf 1564861)) (node (lf 16577781927) (lf 9224110705267177717774) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 1319071) (lf 8043744273325080887326) (lf 1319071) (lf 1319071)) (node (lf 114912724082829) (lf 1098966830100152346) (lf 114912724082829) (lf 114912724082829)) (node (lf 134706483601589) (lf 13557252122) (lf 134706483601589) (lf 134706483601589)) (lf 3416479)) (node (node (lf 1523886) (lf 9150548926545760272430) (lf 1523886) (lf 1523886)) (node (lf 65426781003799) (lf 141303754604662) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 135253218738246) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 963864884028997667)))) (node (node (node (node (lf 1597575) (lf 1144021519950659638) (lf 1597575) (lf 1597575)) (node (lf 3288702993) (lf 9371900852629469298742) (lf 3288702993) (lf 3288702993)) (node (lf 5973286937) (lf 141304022384748) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606779068) (lf 945864780647383110) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 113811198713999) (lf 7896026197850478526480) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 9372063014101892137072) (lf 4094124077) (lf 4094124077)) (node (lf 14967070879) (lf 6125012663782550487052) (lf 14967070879) (lf 14967070879)) (lf 3244315)) (node (node (lf 120409073885339) (lf 7896044218846057807900) (lf 120409073885339) (lf 120409073885339)) (node (lf 178126521466952) (lf 1157552657113350158) (lf 178126521466952) (lf 178126521466952)) (node (lf 9150666052579048063176) (lf 9224263827654508593166) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195235)) (node (node (lf 1026915284316102788) (lf 7379535391378320605224) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7583965263) (lf 11140382753) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923153974) (lf 909818395200110628) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 963849490866135056))) (node (node (node (lf 1812045835) (lf 1080977167783411747) (lf 1812045835) (lf 1812045835)) (node (lf 64325255864357) (lf 9298122885732774887482) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139091) (lf 1044913185854963720) (lf 138003542139091) (lf 138003542139091)) (lf 1056889)) (node (node (lf 82209907429036952849055752) (lf 8043483061248158040088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 2105352) (lf 12684992669) (lf 12684992669)) (node (lf 2105567) (lf 127552744914956) (lf 2105567) (lf 2105567)) (lf 3309863)) (node (node (lf 103914386186381) (lf 9372080982320913285148) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007486173319) (lf 2105366) (lf 127007486173319) (lf 127007486173319)) (node (lf 7583948847) (lf 111061680554006) (lf 7583948847) (lf 7583948847)) (lf 3211631)) (node (node (lf 1035927981531660455) (lf 9150548923247225389096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1728595) (lf 1125991177113255974) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 111061681143844) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 927827290380066844))) (node (node (node (lf 112710479126669) (lf 1144034160575987747) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287311014) (lf 9371909869724328706120) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029675162) (lf 90167201529864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 116558702772356) (lf 9371846792941266337816) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819325087) (lf 1157503178955145228) (lf 12819325087) (lf 12819325087)) (node (lf 1990887) (lf 6125012664882062114830) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 122606218076303) (lf 9150422816960100646942) (lf 122606218076303) (lf 122606218076303)) (node (lf 118761216090310) (lf 141304022384662) (lf 118761216090310) (lf 118761216090310)) (node (lf 16846348531) (lf 945864778902454294) (lf 16846348531) (lf 16846348531)) (lf 3277175)) (node (node (lf 128104984289447) (lf 8043618181331607306286) (lf 128104984289447) (lf 128104984289447)) (node (lf 7852499029) (lf 141300801781830) (lf 7852499029) (lf 7852499029)) (node (lf 9445854497302812360920) (lf 9076689888258703278118) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1080950779503992862))) (node (node (node (lf 25840603766799) (lf 7379400270195359711248) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 9371909873022863589454) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 945864778902454280) (lf 16980353237) (lf 16980353237)) (lf 3244303)) (node (node (lf 14564139161) (lf 9150296715071022415900) (lf 14564139161) (lf 14564139161)) (node (lf 2105535) (lf 88520215674894) (lf 2105535) (lf 2105535)) (node (lf 66528037642313) (lf 7748380186566983991310) (lf 66528037642313) (lf 66528037642313)) (lf 3162451)) (node (node (lf 303139) (lf 9298140884738121613342) (lf 303139) (lf 303139)) (node (lf 120960239378572) (lf 1125988427864424474) (lf 120960239378572) (lf 120960239378572)) (node (lf 136905641074869) (lf 134150754304026) (lf 136905641074869) (lf 136905641074869)) (lf 3383707)) (node (node (lf 11879686285) (lf 9372080992216517935150) (lf 11879686285) (lf 11879686285)) (node (lf 135804250415315) (lf 141301337915474) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663513306) (lf 1654892) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 927837185984806947)))) (node (node (node (node (lf 1351813) (lf 981886979388424227) (lf 1351813) (lf 1351813)) (node (lf 7583703057) (lf 9371909859828724056118) (lf 7583703057) (lf 7583703057)) (node (lf 16711885015) (lf 639588113840177160) (lf 16711885015) (lf 16711885015)) (node (lf 8523833439) (lf 1107994367904022598) (lf 8523833439) (lf 8523833439))) (node (node (lf 113811198828687) (lf 7896107262643771342864) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 17247862817) (lf 4094074909) (lf 4094074909)) (node (lf 17114587343) (lf 8559982881516640485388) (lf 17114587343) (lf 17114587343)) (lf 3490077)) (node (node (lf 981886983952629915) (lf 9297996768450533867548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630279) (lf 141296774512654) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 1098989369283215374) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342691)) (node (node (lf 1324083581899038754) (lf 9150422822457658785832) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5436448785) (lf 891803996489564198) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538391) (lf 115459727441956) (lf 136905775538391) (lf 136905775538391)) (lf 1143993478645309456))) (node (node (node (lf 24740152582155) (lf 1144027563506122787) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416622757) (lf 9298140900131284402234) (lf 12416622757) (lf 12416622757)) (node (lf 138003542139035) (lf 180232) (lf 138003542139035) (lf 138003542139035)) (lf 2105593)) (node (node (lf 7674638256168252850316) (lf 7600770210677578252312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341815) (lf 115459526115336) (lf 4228341815) (lf 4228341815)) (node (lf 2105565) (lf 137448349712396) (lf 2105565) (lf 2105565)) (lf 3375413)) (node (node (lf 8117414157133615939724) (lf 8043555122140730982430) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 17248632854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 201218144714798) (lf 945847186716147734) (lf 201218144714798) (lf 201218144714798)) (lf 3309935)) (node (node (lf 1384489) (lf 9372062974519473537064) (lf 1384489) (lf 1384489)) (node (lf 185823505580115) (lf 1654945) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440393833) (lf 945846088949710884) (lf 66528440393833) (lf 66528440393833)) (lf 1134992876326117404))) (node (node (node (lf 112711552835717) (lf 1144046255204073507) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655833) (lf 9372062992111659581512) (lf 3825655833) (lf 3825655833)) (node (lf 6241869909) (lf 891803990382395400) (lf 6241869909) (lf 6241869909)) (lf 3514795)) (node (node (lf 30238650343447) (lf 9372062965723380514840) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 747686058225090572) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 90169483231246) (lf 16443580645) (lf 16443580645)) (lf 3227973)) (node (node (lf 999903581619609754) (lf 7896107270340352737310) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 127557846040777) (lf 17248239642) (lf 127557846040777) (lf 127557846040777)) (node (lf 2007157) (lf 134153975529494) (lf 2007157) (lf 2007157)) (lf 3449251)) (node (node (lf 828759099802173604) (lf 9150485876150976970798) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16443416787) (lf 108862456561734) (lf 16443416787) (lf 16443416787)) (node (lf 9445854496202495295672) (lf 9076743931454231822374) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 783718697226534947))) (node (node (node (lf 43432789794827) (lf 7379409277394614468624) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711622809) (lf 9372081009808703979598) (lf 16711622809) (lf 16711622809)) (node (lf 16980353181) (lf 1108000964973576200) (lf 16980353181) (lf 16980353181)) (lf 3457297)) (node (node (lf 32437673631771) (lf 7379454319987958022172) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 1157515273717448718) (lf 2105533) (lf 2105533)) (node (lf 1621361844068098120) (lf 13557153806) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293523)) (node (node (lf 1315075283132653602) (lf 9372026940224896368670) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 114912858300615) (lf 11007172644) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298276040563618513108) (lf 8560181047596826542106) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 113262784528419)) (node (node (lf 103915460010125) (lf 9372026952319524274228) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798002144061571270) (lf 1157560358258262098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052310303523002) (lf 127557442535506) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 1135014320159031342)))) (node (node (node (node (lf 108862792384647) (lf 1144016568389681187) (lf 108862792384647) (lf 108862792384647)) (node (lf 16174686383) (lf 9372080996614564446262) (lf 16174686383) (lf 16174686383)) (node (lf 14564368537) (lf 111060069744648) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118619870) (lf 1108013065238921320) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 927837191354318991) (lf 9371873810140984098832) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107741) (lf 88520215609352) (lf 8389107741) (lf 8389107741)) (node (lf 761945) (lf 738667311950757900) (lf 761945) (lf 761945)) (lf 3195173)) (node (node (lf 33537051025421) (lf 8043681221830785957916) (lf 33537051025421) (lf 33537051025421)) (node (lf 179226167328839) (lf 1157560353694859278) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129722466349) (lf 945833994321805326) (lf 62129722466349) (lf 62129722466349)) (lf 3309929)) (node (node (lf 96218610196615) (lf 9298059825442386935848) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027448521) (lf 1157540564095877158) (lf 14027448521) (lf 14027448521)) (node (lf 140204310421719) (lf 135250937036836) (lf 140204310421719) (lf 140204310421719)) (lf 1116976278524944408))) (node (node (node (lf 24740957921293) (lf 1135023662652096547) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 9371864833728054919240) (lf 16443154597) (lf 16443154597)) (node (lf 122610245001371) (lf 891797393312530440) (lf 122610245001371) (lf 122610245001371)) (lf 3195139)) (node (node (lf 14295474329) (lf 7379454317788934766616) (lf 14295474329) (lf 14295474329)) (node (lf 4228309039) (lf 10805411848) (lf 4228309039) (lf 4228309039)) (node (lf 1777825) (lf 9002902897670079692812) (lf 1777825) (lf 1777825)) (lf 3359035)) (node (node (lf 52228882915351) (lf 9371729702649489375262) (lf 52228882915351) (lf 52228882915351)) (node (lf 7047028807) (lf 141302814277654) (lf 7047028807) (lf 7047028807)) (node (lf 111225898279994892218925104) (lf 13288128534) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3482023)) (node (node (lf 57727112241189) (lf 9371864818334892130348) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056162730178) (lf 15570575464) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955257345633878072) (lf 127554489745446) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819741997224189982))) (node (node (node (lf 918828891648401540) (lf 1144052852273938467) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825541145) (lf 9371927886321861476428) (lf 3825541145) (lf 3825541145)) (node (lf 8389369933) (lf 13288128520) (lf 8389369933) (lf 8389369933)) (lf 3293449)) (node (node (lf 1252047977422454807) (lf 6715326497336932417564) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 516153) (lf 111061480079372) (lf 516153) (lf 516153)) (node (lf 16577798375) (lf 8560027918612425900046) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 270367) (lf 9150512888952648220702) (lf 270367) (lf 270367)) (node (lf 119860593516738) (lf 1044923634571608090) (lf 119860593516738) (lf 119860593516738)) (node (lf 1675407239156768852) (lf 91269800181786) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3219847)) (node (node (lf 12550791341) (lf 9371873826633658515502) (lf 12550791341) (lf 12550791341)) (node (lf 1761367) (lf 1126008769299300422) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 115462009143366) (lf 68727731871803) (lf 68727731871803)) (lf 1080956277062172707))) (node (node (node (lf 9961593097067841052682) (lf 8043492064049366286352) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12685107355) (lf 9298140915524447191126) (lf 12685107355) (lf 12685107355)) (node (lf 8523604055) (lf 7305550241306580729868) (lf 8523604055) (lf 8523604055)) (lf 3277079)) (node (node (lf 50031738724379) (lf 6862972507520915324956) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 10805690382) (lf 1450145) (lf 1450145)) (node (lf 128108608430249) (lf 134149948997646) (lf 128108608430249) (lf 128108608430249)) (lf 3375457)) (node (node (lf 95119098552453) (lf 8855220874082240544808) (lf 95119098552453) (lf 95119098552453)) (node (lf 122609439694991) (lf 945846092506480676) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298262528114529304756) (lf 1044919783193903130) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 756683904920084496)) (node (node (lf 11879702695) (lf 8855337975369133785142) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621101254) (lf 1157559260223012968) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727329366109) (lf 134155988795496) (lf 68727329366109) (lf 68727329366109)) (lf 918834384642424867))))) (node (node (node (node (node (lf 17314365450) (lf 1080963973643681827) (lf 17314365450) (lf 17314365450)) (node (lf 105015105872015) (lf 7896134305132256542774) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901717) (lf 135250735710316) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 1098989373041311814) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 113809185431687) (lf 9371729694952907980816) (lf 113809185431687) (lf 113809185431687)) (node (lf 1126004373065261210) (lf 9372081014206750490710) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070935) (lf 9395421196) (lf 14967070935) (lf 14967070935)) (lf 3473689)) (node (node (lf 10404368998033204142090) (lf 9371765730346996776988) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1663171) (lf 945844441963970574) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 8560181040999756775438) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)) (node (node (lf 125905692565637) (lf 8855256902879259574312) (lf 125905692565637) (lf 125905692565637)) (node (lf 999913480378695822) (lf 1107975679092113444) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440148023) (lf 1125984577426128922) (lf 66528440148023) (lf 66528440148023)) (lf 918813493921341456))) (node (node (node (lf 1188989886728896521) (lf 1144026463994478627) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686377) (lf 9150512904345811009594) (lf 16174686377) (lf 16174686377)) (node (lf 67626341195859) (lf 891790796242665480) (lf 67626341195859) (lf 67626341195859)) (lf 2105473)) (node (node (lf 44533509398537) (lf 6715317487938654404632) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058221) (lf 90170758299656) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 108861046964236) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 10537361549) (lf 9298140883638609985564) (lf 10537361549) (lf 10537361549)) (node (lf 118210990497927) (lf 90170758299670) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441399271468) (lf 747682203089190934) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3309933)) (node (node (lf 100617059360903) (lf 9298086847040151207976) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027432081) (lf 1098969579348983846) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968363734) (lf 891802893421166628) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 783712100156727324))) (node (node (node (lf 9887797121271134789642) (lf 1144031961552699427) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 135802102669479) (lf 7896161336625625464904) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 111061680553992) (lf 138003407790235) (lf 138003407790235)) (lf 3293443)) (node (node (lf 14295670941) (lf 9371765728147973521432) (lf 14295670941) (lf 14295670941)) (node (lf 8523341855) (lf 141303753916424) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9529638926) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 52228882882575) (lf 8043600158137004769310) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107132035271) (lf 135250735710230) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577896691) (lf 16375513110) (lf 16577896691) (lf 16577896691)) (lf 3342709)) (node (node (lf 89464347826477860678565896) (lf 7600878309163263246382) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1744981) (lf 16510099574) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 7748524314949199642662) (lf 136905641238745) (lf 136905641238745)) (lf 963857187447529502))) (node (node (node (lf 17043571204107) (lf 5829873768000938803216) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416639129) (lf 8855401038958056620110) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 16375513096) (lf 16980353243) (lf 16980353243)) (lf 3326221)) (node (node (lf 10330573028833030774806) (lf 7895918118056491204636) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564857) (lf 1157559254048997388) (lf 1564857) (lf 1564857)) (node (lf 15503777959) (lf 91268994875406) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 1319069) (lf 9371909846634584522782) (lf 1319069) (lf 1319069)) (node (lf 121509793849485) (lf 1157559254988521498) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028053) (lf 115459056353306) (lf 139104933028053) (lf 139104933028053)) (lf 3506557)) (node (node (lf 1417261) (lf 9371909855430677545006) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 141304023040122) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105067032763) (lf 137452242026566) (lf 139105067032763) (lf 139105067032763)) (lf 1080958476085461027)))) (node (node (node (node (lf 13020217476) (lf 927843783054671907) (lf 13020217476) (lf 13020217476)) (node (lf 7583703085) (lf 8855401025763917086774) (lf 7583703085) (lf 7583703085)) (node (lf 8120901657) (lf 1157560360539963508) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204125884) (lf 9076743949046417866822) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 96217938911367) (lf 9371765723749927010320) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094124061) (lf 9372081028500401651824) (lf 4094124061) (lf 4094124061)) (node (lf 14967038159) (lf 84671790792716) (lf 14967038159) (lf 14967038159)) (lf 3277083)) (node (node (lf 120409073901723) (lf 8043618171436002656284) (lf 120409073901723) (lf 120409073901723)) (node (lf 21743894600) (lf 78072573599758) (lf 21743894600) (lf 21743894600)) (node (lf 9150666052579048063144) (lf 945866981952339982) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3228003)) (node (node (lf 1026919682362613892) (lf 7600896320263237877800) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436465169) (lf 11141390374) (lf 5436465169) (lf 5436465169)) (node (lf 1684412239320891446) (lf 8560036937906308562980) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1080943082922598416))) (node (node (node (lf 1812062219) (lf 1117005965339246627) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950966136868) (lf 9371909862027747311674) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510733439131) (lf 78072573444104) (lf 121510733439131) (lf 121510733439131)) (lf 1056881)) (node (node (lf 97316511015053) (lf 6715326495137909162008) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 108862456250376) (lf 16980091053) (lf 16980091053)) (node (lf 1826977) (lf 9396125708) (lf 1826977) (lf 1826977)) (lf 3326247)) (node (node (lf 12684861581) (lf 7379454321087469649950) (lf 12684861581) (lf 12684861581)) (node (lf 8486466157489772093634) (lf 108862456250390) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523472943) (lf 11140382742) (lf 8523472943) (lf 8523472943)) (lf 3244399)) (node (node (lf 1035923583082487942) (lf 9371909852132142661672) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 50033618231379) (lf 1157562554328760358) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957162926262) (lf 1107996570014367780) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 954848888546943004))) (node (node (node (lf 112711552868493) (lf 1117024657037197347) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252682408119) (lf 9150666034429723279432) (lf 135252682408119) (lf 135252682408119)) (node (lf 9224371956933029609626) (lf 1107975676205760520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3416479)) (node (node (lf 116560313417880) (lf 9371864807339775852568) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325179) (lf 88520081457164) (lf 17114325179) (lf 17114325179)) (node (lf 1892547) (lf 84671925010446) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 122608365592731) (lf 9297996769550045495326) (lf 122608365592731) (lf 122608365592731)) (node (lf 127557309112518) (lf 738678859909857306) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577880275) (lf 108858899480598) (lf 16577880275) (lf 16577880275)) (lf 3375481)) (node (node (lf 128105521160359) (lf 9297996778346138517550) (lf 128105521160359) (lf 128105521160359)) (node (lf 12544308438262711230546) (lf 945864784204152902) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812360888) (lf 9224263840848648126502) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1116979577059827742))) (node (node (node (lf 43432789811215) (lf 8043483056850111528976) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 9150666037728258162766) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 1107994367903711240) (lf 14832803997) (lf 14832803997)) (lf 3293455)) (node (node (lf 118759605141657) (lf 9297870667660967264284) (lf 118759605141657) (lf 118759605141657)) (node (lf 1548473) (lf 141296773808142) (lf 1548473) (lf 1548473)) (node (lf 66528037642281) (lf 747675610717143054) (lf 66528037642281) (lf 66528037642281)) (lf 3195219)) (node (node (lf 319523) (lf 9371927861033094037534) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1157562553523453978) (lf 1695823) (lf 1695823)) (node (lf 139104664461525) (lf 135250265948186) (lf 139104664461525) (lf 139104664461525)) (lf 3506559)) (node (node (lf 12684992677) (lf 9371765743541136310324) (lf 12684992677) (lf 12684992677)) (node (lf 135804250415303) (lf 1098993768604794962) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 16376217716) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 963865983540641827)))) (node (node (node (node (lf 11208351879) (lf 981891933633462330) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 9150666024534118629430) (lf 11879702701) (lf 11879702701)) (node (lf 14564384921) (lf 693631310173929480) (lf 14564384921) (lf 14564384921)) (node (lf 8523800671) (lf 9076897071433748742214) (lf 8523800671) (lf 8523800671))) (node (node (lf 783713206245908614) (lf 9371864802941729341456) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389107765) (lf 141303619682337) (lf 8389107765) (lf 8389107765)) (node (lf 14966972575) (lf 90169349013516) (lf 14966972575) (lf 14966972575)) (lf 3359007)) (node (node (lf 119859250954395) (lf 9371783744745506291740) (lf 119859250954395) (lf 119859250954395)) (node (lf 47834058006599) (lf 1098966829294845966) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052578913616040) (lf 1107996568537972750) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178857)) (node (node (lf 1324087979945549858) (lf 7600959370658021179432) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7583965257) (lf 1157533967026012198) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 127554355527716) (lf 140204444672215) (lf 140204444672215)) (lf 783709901133471768))) (node (node (node (lf 42332338626571) (lf 981901273039798307) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025317) (lf 9371927876426256826426) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610245066955) (lf 115454224023560) (lf 122610245066955) (lf 122610245066955)) (lf 2105585)) (node (node (lf 936845490254913678) (lf 7895918115857467949080) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341807) (lf 141301337702408) (lf 4228341807) (lf 4228341807)) (node (lf 1810593) (lf 909835985775804428) (lf 1810593) (lf 1810593)) (lf 3391797)) (node (node (lf 1302559) (lf 9371720695450234617886) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 115459526115350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 201219084238894) (lf 91266713174038) (lf 201219084238894) (lf 201219084238894)) (lf 3408241)) (node (node (lf 26940786663461) (lf 9372080988917983051816) (lf 26940786663461) (lf 26940786663461)) (node (lf 185823505596499) (lf 2105546) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440393785) (lf 108862791794726) (lf 66528440393785) (lf 66528440393785)) (lf 1144000075715076124))) (node (node (node (lf 112711552966797) (lf 1144046259834699888) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 9372081006510169096264) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 1044926379994693640) (lf 8389369947) (lf 8389369947)) (lf 3547567)) (node (node (lf 47830836387863) (lf 9372080980121890029592) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 10805673996) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 7305649321597894688782) (lf 15638241445) (lf 15638241445)) (lf 3260741)) (node (node (lf 8191210140627843104910) (lf 8043681222930297585694) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 120410416455883) (lf 891801247240732698) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 137452510461974) (lf 68727597867093) (lf 68727597867093)) (lf 3506553)) (node (node (lf 8560118009301034123428) (lf 7896134300734210031662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16443449557) (lf 141300532609094) (lf 16443449557) (lf 16443449557)) (node (lf 2056315) (lf 9224317884044176670758) (lf 2056315) (lf 2056315)) (lf 837761893560287267))) (node (node (node (lf 43433863536651) (lf 7526983229984559317008) (lf 43433863536651) (lf 43433863536651)) (node (lf 1531963) (lf 9298239993616737894484) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 1126015363751493640) (lf 6376087639) (lf 6376087639)) (lf 3490065)) (node (node (lf 50029859676187) (lf 8043537106642709839900) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 747686058359308302) (lf 1515697) (lf 1515697)) (node (lf 1621357445551554600) (lf 115458251046926) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342675)) (node (node (lf 1315079681179164706) (lf 9372080983420424912926) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 114912858300559) (lf 11006910500) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513076) (lf 891797395863027738) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 684626310546522128)) (node (node (lf 846773498580074636) (lf 9372080995515052818484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999917878962176198) (lf 1126015366369067090) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072701) (lf 14093746258) (lf 2072701) (lf 2072701)) (lf 1144009971319816227)))) (node (node (node (node (lf 22541666230281) (lf 927851479636181027) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 8043681238323460374586) (lf 11879686313) (lf 11879686313)) (node (lf 16711885001) (lf 945832893064773640) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118619838) (lf 1126027463748436072) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 927837191354310790) (lf 9298239956233342550032) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685107381) (lf 141296773742600) (lf 12685107381) (lf 12685107381)) (node (lf 761937) (lf 9076536751577721241612) (lf 761937) (lf 761937)) (lf 3260709)) (node (node (lf 51129237069837) (lf 9371846795140289593372) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 1125988427059118094) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792233005) (lf 9002956941965119864846) (lf 68726792233005) (lf 68726792233005)) (lf 3342697)) (node (node (lf 127005338443943) (lf 9371846801737359360040) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948559) (lf 1044926383820439590) (lf 16174948559) (lf 16174948559)) (node (lf 135805995245751) (lf 137449960325156) (lf 135805995245751) (lf 135805995245751)) (lf 1143997876691820568))) (node (node (node (lf 42333143965709) (lf 1144030862041055267) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 8855365006862502707272) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138003676356763) (lf 1044919782924828680) (lf 138003676356763) (lf 138003676356763)) (lf 3227907)) (node (node (lf 14295441541) (lf 7895963151853741735960) (lf 14295441541) (lf 14295441541)) (node (lf 4228309023) (lf 17247862792) (lf 4228309023) (lf 4228309023)) (node (lf 2105553) (lf 9076689873965052117004) (lf 2105553) (lf 2105553)) (lf 3391803)) (node (node (lf 34636696870927) (lf 8043591150937750011934) (lf 34636696870927) (lf 34636696870927)) (node (lf 4899528713) (lf 10805411862) (lf 4899528713) (lf 4899528713)) (node (lf 140753663492304) (lf 1654806) (lf 140753663492304) (lf 140753663492304)) (lf 3178869)) (node (node (lf 57727112241161) (lf 7896134299634698403884) (lf 57727112241161) (lf 57727112241161)) (node (lf 981902380739748034) (lf 17248878696) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775554793) (lf 11140956198) (lf 136905775554793) (lf 136905775554793)) (lf 837756396002107422))) (node (node (node (lf 918828892453732493) (lf 1144052856904466556) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639529) (lf 9372026965513663807564) (lf 8120639529) (lf 8120639529)) (node (lf 6241755165) (lf 1654792) (lf 6241755165) (lf 6241755165)) (lf 3326217)) (node (node (lf 1252047979033067543) (lf 6862900449926877265948) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516145) (lf 945844441829752844) (lf 516145) (lf 516145)) (node (lf 15638257863) (lf 738668411462385678) (lf 15638257863) (lf 15638257863)) (lf 3211591)) (node (node (lf 270365) (lf 9371873817837565493278) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 1157552657918656538) (lf 1679437) (lf 1679437)) (node (lf 1675405039931916340) (lf 7748380193164053757978) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3244411)) (node (node (lf 12483674284) (lf 9150539919346505515054) (lf 12483674284) (lf 12483674284)) (node (lf 48934106488855) (lf 141302815080552) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827243499579) (lf 127556637229126) (lf 69827243499579) (lf 69827243499579)) (lf 1116985074618007587))) (node (node (node (lf 9961593105863934074890) (lf 8855148803294062952464) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16845873339) (lf 9371927891819419615318) (lf 16845873339) (lf 16845873339)) (node (lf 6376054815) (lf 909805199449767948) (lf 6376054815) (lf 6376054815)) (lf 3293463)) (node (node (lf 32437673615371) (lf 8043591149838238384156) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105521) (lf 17248141326) (lf 2105521) (lf 2105521)) (node (lf 136904835899593) (lf 135249460641806) (lf 136904835899593) (lf 136904835899593)) (lf 3408225)) (node (node (lf 125905692598437) (lf 9150368779262130241576) (lf 125905692598437) (lf 125905692598437)) (node (lf 999913480378728646) (lf 1044925284308811812) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9298276040562678857908) (lf 9076843004048964386842) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 774698303698001936)) (node (node (lf 11879702671) (lf 9150485880549023481910) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553951430) (lf 1157560359734657128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 16375513196) (lf 68727329366077) (lf 68727329366077)) (lf 927841584031383587))))) (node (node (node (node (node (lf 1106053) (lf 1116992771199516707) (lf 1106053) (lf 1106053)) (node (lf 855780697969049742) (lf 8855364996966898057270) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5973385241) (lf 141303753916524) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 1126010970805583942) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 96217938927759) (lf 7379517363785671557136) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548349) (lf 9372026973210245202010) (lf 1548349) (lf 1548349)) (node (lf 14967070927) (lf 891789696731103244) (lf 14967070927) (lf 14967070927)) (lf 3490073)) (node (node (lf 10404369013426501148682) (lf 7379535384781250838556) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1728707) (lf 1157540562485264398) (lf 1728707) (lf 1728707)) (node (lf 132506789159081) (lf 891790798793261070) (lf 132506789159081) (lf 132506789159081)) (lf 3539297)) (node (node (lf 810742502202318980) (lf 9150404808059149271080) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 999912930287337614) (lf 1157560355171254308) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826975031351) (lf 91270471270436) (lf 69826975031351) (lf 69826975031351)) (lf 927820693310300176))) (node (node (node (lf 1188989886728962057) (lf 1144026468625399884) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686353) (lf 8043735281518988918842) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694811) (lf 111060203978760) (lf 67626072694811) (lf 67626072694811)) (lf 1056895)) (node (node (lf 82209907429036952849072140) (lf 6862891440528599253016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 91270269943816) (lf 12685058205) (lf 12685058205)) (node (lf 1827033) (lf 13557137420) (lf 1827033) (lf 1827033)) (lf 3227943)) (node (node (lf 12684861595) (lf 9371927859933582409756) (lf 12684861595) (lf 12684861595)) (node (lf 127008023109831) (lf 91270269943830) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523751503) (lf 10334978070) (lf 8523751503) (lf 8523751503)) (lf 3342701)) (node (node (lf 127005875364007) (lf 9371873823335123632168) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948553) (lf 1107976778603741222) (lf 16174948553) (lf 16174948553)) (node (lf 9372063017957968363702) (lf 9002902910864219226148) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 878304192388087836))) (node (node (node (lf 95117487743109) (lf 1080983764853276707) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802505322663) (lf 8855401035659521736776) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 945846087204503560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 14295670917) (lf 8043618169236979400728) (lf 14295670917) (lf 14295670917)) (node (lf 12819325111) (lf 137449758998536) (lf 12819325111) (lf 12819325111)) (node (lf 1990885) (lf 78072573509646) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 52231030431767) (lf 9371765731446508404766) (lf 52231030431767) (lf 52231030431767)) (node (lf 128107668906183) (lf 141303753916438) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846332147) (lf 16509747222) (lf 16846332147) (lf 16846332147)) (lf 3211639)) (node (node (lf 101716168335525) (lf 7896026214343152943150) (lf 101716168335525) (lf 101716168335525)) (node (lf 7852433491) (lf 17248993398) (lf 7852433491) (lf 7852433491)) (node (lf 136905641238713) (lf 8560181054193896308774) (lf 136905641238713) (lf 136905641238713)) (lf 981871586225446942))) (node (node (node (lf 25839664226315) (lf 6715317483540607893520) (lf 25839664226315) (lf 25839664226315)) (node (lf 16711622839) (lf 9150548944137946316878) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 16509747208) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 84628054252200188107210760) (lf 8043492070646436053020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 1107974028415385612) (lf 1564849) (lf 1564849)) (node (lf 1108013067185733798) (lf 7305658328797149446158) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3457353)) (node (node (lf 1319065) (lf 8855419026968287068190) (lf 1319065) (lf 1319065)) (node (lf 120960239378634) (lf 1107974029354909722) (lf 120960239378634) (lf 120960239378634)) (node (lf 139104933028021) (lf 127553684439066) (lf 139104933028021) (lf 139104933028021)) (lf 3539325)) (node (node (lf 59926403915789) (lf 9150666020136072118318) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426780905495) (lf 1044950573076250706) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578660539) (lf 14094516306) (lf 140204578660539) (lf 140204578660539)) (lf 1135001672419213347)))) (node (node (node (node (lf 1155205) (lf 963872580610506787) (lf 1155205) (lf 1155205)) (node (lf 3288670225) (lf 9150548930943806783542) (lf 3288670225) (lf 3288670225)) (node (lf 14564384981) (lf 1126035157578367094) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 1044943972449714246) (lf 2089087) (lf 2089087))) (node (node (lf 113810124955783) (lf 8043618164838932889616) (lf 113810124955783) (lf 113810124955783)) (node (lf 8389107771) (lf 9372081032898448162936) (lf 8389107771) (lf 8389107771)) (node (lf 17114587351) (lf 7305604284502109274124) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 102265185861787) (lf 8855274910680699322396) (lf 102265185861787) (lf 102265185861787)) (node (lf 21743960136) (lf 88520216379406) (lf 21743960136) (lf 21743960136)) (node (lf 8855486620552901755048) (lf 1044946173754671118) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260771)) (node (node (lf 1026919682631049348) (lf 8043618178033072422952) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436448841) (lf 11141128230) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537855774774) (lf 108862657576996) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1116971880478433296))) (node (node (node (lf 1155085) (lf 1135020364117164067) (lf 1155085) (lf 1155085)) (node (lf 1387172460931514421) (lf 8855419042361449857082) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 138003542139083) (lf 1098956382188716040) (lf 138003542139083) (lf 138003542139083)) (lf 2105599)) (node (node (lf 114908697059469) (lf 6862900447727854010392) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091037) (lf 141300532297736) (lf 16980091037) (lf 16980091037)) (node (lf 1810649) (lf 134149814779916) (lf 1810649) (lf 1810649)) (lf 3424553)) (node (node (lf 14832345229) (lf 8043537107742221467678) (lf 14832345229) (lf 14832345229)) (node (lf 7896134315035445444742) (lf 141300532297750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 201219084517454) (lf 891803990382395414) (lf 201219084517454) (lf 201219084517454)) (lf 3260783)) (node (node (lf 1035927981128999046) (lf 9298239969427482083368) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1522266157846528083) (lf 13288874054) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372058511608756486326) (lf 1126010968523882532) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 981891931620196380))) (node (node (node (lf 95118293049477) (lf 1135039055815114787) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311014) (lf 9298239987019668127816) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224362949183415074970) (lf 1125990074983677960) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3449251)) (node (node (lf 116560313385092) (lf 9371909843336049639448) (lf 116560313385092) (lf 116560313385092)) (node (lf 12819292335) (lf 725164211797442572) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 7748326143371455447054) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 855771900802187406) (lf 9371783745845017919518) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127557845983430) (lf 747686059164614682) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846315731) (lf 1098987168514752534) (lf 16846315731) (lf 16846315731)) (lf 3408249)) (node (node (lf 128104984289445) (lf 9371783754641110941742) (lf 128104984289445) (lf 128104984289445)) (node (lf 14564368595) (lf 1157540566243360838) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812229816) (lf 8560235097389424853030) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1134993975837745182))) (node (node (node (lf 43433863553039) (lf 6198817656675055681552) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 9372026966613175435342) (lf 12416524441) (lf 12416524441)) (node (lf 16980353229) (lf 127556905664520) (lf 16980353229) (lf 16980353229)) (lf 3408145)) (node (node (lf 1269787) (lf 9371657643955939688476) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 725164211931660302) (lf 1548465) (lf 1548465)) (node (lf 62129453998121) (lf 9002758783581515202574) (lf 62129453998121) (lf 62129453998121)) (lf 3227987)) (node (node (lf 1351717) (lf 9150666011339979096094) (lf 1351717) (lf 1351717)) (node (lf 5302181903) (lf 747687708901818404) (lf 5302181903) (lf 5302181903)) (node (lf 139104664461493) (lf 137449289236506) (lf 139104664461493) (lf 139104664461493)) (lf 3539327)) (node (node (lf 11611185293) (lf 8043618184630142189620) (lf 11611185293) (lf 11611185293)) (node (lf 122609976631495) (lf 1157559258746617938) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663316666) (lf 16510435446) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 1080959575597105187)))) (node (node (node (node (lf 13355835527) (lf 1080966172666970147) (lf 13355835527) (lf 13355835527)) (node (lf 11879702697) (lf 9372026953419035902006) (lf 11879702697) (lf 11879702697)) (node (lf 14564368585) (lf 747674506507681800) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 127556905697384) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 927828394321764486) (lf 7896134284241535614992) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4094009373) (lf 88520081375240) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 909817294077853708) (lf 17114587295) (lf 17114587295)) (lf 3490079)) (node (node (lf 119859250970779) (lf 7527172387765978988572) (lf 119859250970779) (lf 119859250970779)) (node (lf 179225630408775) (lf 1157559254183215118) (lf 179225630408775) (lf 179225630408775)) (node (lf 68727060930637) (lf 1126010967047487502) (lf 68727060930637) (lf 68727060930637)) (lf 3211625)) (node (node (lf 1324087980348203042) (lf 7896107275837910876200) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7583965201) (lf 141300801519654) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672183) (lf 11006738468) (lf 140204444672183) (lf 140204444672183)) (lf 918817891967852568))) (node (node (node (lf 42333143932939) (lf 1080980466318344227) (lf 42333143932939) (lf 42333143932939)) (node (lf 16443187381) (lf 9150666026733141884986) (lf 16443187381) (lf 16443187381)) (node (lf 122610245066907) (lf 135247849242632) (lf 122610245066907) (lf 122610245066907)) (lf 3162371)) (node (node (lf 936845490254913676) (lf 8043492068447412797464) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228341791) (lf 127554154201096) (lf 4228341791) (lf 4228341791)) (node (lf 1777873) (lf 7748524300655548481548) (lf 1777873) (lf 1777873)) (lf 3424565)) (node (node (lf 17044242358287) (lf 8043564129339985739806) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 141301337702422) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 1107976775717404694) (lf 1974385) (lf 1974385)) (lf 3441009)) (node (node (lf 31338833174565) (lf 9371765739143089799212) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953392339) (lf 14094180434) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950812216) (lf 13557350438) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 756691601501478942))) (node (node (node (lf 774704907479523460) (lf 1135043453861691427) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825639449) (lf 9371900864724097204300) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 91266713174024) (lf 8389369941) (lf 8389369941)) (lf 3178761)) (node (node (lf 47832447000599) (lf 6346391615862070296604) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 17248124940) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 909817294212071438) (lf 16443547813) (lf 16443547813)) (lf 3293509)) (node (node (lf 999903581619609742) (lf 9371864810638310735902) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 113263389532354) (lf 111061480194074) (lf 113263389532354) (lf 113263389532354)) (node (lf 68727597867061) (lf 90170288537626) (lf 68727597867061) (lf 68727597867061)) (lf 3539321)) (node (node (lf 1044936280432255142) (lf 8855364992568851546158) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 16443482325) (lf 1107994370789785670) (lf 16443482325) (lf 16443482325)) (node (lf 69827377979483) (lf 9224416963235979001894) (lf 69827377979483) (lf 69827377979483)) (lf 918826688060915747))) (node (node (node (lf 43433863667727) (lf 7600770206279531741200) (lf 43433863667727) (lf 43433863667727)) (node (lf 1414164371881811994) (lf 9372026969911710318676) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8523604059) (lf 6124958620587021942796) (lf 8523604059) (lf 8523604059)) (lf 3211543)) (node (node (lf 32437539397643) (lf 9371702679952213475356) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515681) (lf 1157516373229092878) (lf 1515681) (lf 1515681)) (node (lf 1621361843598065704) (lf 127552879132686) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391829)) (node (node (lf 1315079681447600162) (lf 7379481348182792060968) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 122609439695047) (lf 17248321572) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040563618382004) (lf 9002902905366661087258) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 702640709056036880)) (node (node (lf 1433647) (lf 8043618185729653817398) (lf 1433647) (lf 1433647)) (node (lf 1108007568621101266) (lf 1157562557281550418) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727732084845) (lf 135254024044626) (lf 68727732084845) (lf 68727732084845)) (lf 963869282075574307)))) (node (node (node (node (lf 40133852274697) (lf 1080973869248479267) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 8855337977568157040698) (lf 11879686289) (lf 11879686289)) (node (lf 14564270233) (lf 1098955282677071880) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 1044950569519480914) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1187857) (lf 9372026932528314974224) (lf 1187857) (lf 1187857)) (node (lf 12685107373) (lf 10804707336) (lf 12685107373) (lf 12685107373)) (node (lf 1056857) (lf 9224110704167666089996) (lf 1056857) (lf 1056857)) (lf 3309861)) (node (node (lf 10478164998020239958042) (lf 9371864809538799108124) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 127007486189767) (lf 1157562552718147598) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868428) (lf 1098956382189486094) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3178861)) (node (node (lf 100616656707719) (lf 9371864816135868874792) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027448465) (lf 1157552658723962918) (lf 14027448465) (lf 14027448465)) (node (lf 140204310323415) (lf 909835987386417188) (lf 140204310323415) (lf 140204310323415)) (lf 711654505380560924))) (node (node (node (lf 42334217707533) (lf 1080981565829988387) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 9150512912042392404040) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 84669643309064) (lf 138003407855819) (lf 138003407855819)) (lf 3252619)) (node (node (lf 14295670937) (lf 9371702677753190219800) (lf 14295670937) (lf 14295670937)) (node (lf 8523341879) (lf 134151224066056) (lf 8523341879) (lf 8523341879)) (node (lf 1712289) (lf 9003056020057410568204) (lf 1712289) (lf 1712289)) (lf 3350935)) (node (node (lf 52228882915343) (lf 7379517371482252951582) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 17247862806) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663492272) (lf 14093533206) (lf 140753663492272) (lf 140753663492272)) (lf 3228021)) (node (node (lf 57727112224777) (lf 9372026947921477763116) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089988771796639938) (lf 1319020) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905775456473) (lf 134151559610406) (lf 136905775456473) (lf 136905775456473)) (lf 918821190502735902))) (node (node (node (lf 918828892453707908) (lf 5829855753602429288464) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639513) (lf 9372062994310682837068) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 14093533192) (lf 8389369885) (lf 8389369885)) (lf 3178765)) (node (node (lf 1252047979033116695) (lf 7379409283991684235292) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 499761) (lf 1157540562351046668) (lf 499761) (lf 499761)) (node (lf 15638257831) (lf 9002749776382260445198) (lf 15638257831) (lf 15638257831)) (lf 3227975)) (node (node (lf 270361) (lf 8043735266125826129950) (lf 270361) (lf 270361)) (node (lf 7315628109) (lf 88521021685786) (lf 7315628109) (lf 7315628109)) (node (lf 1675407238955171892) (lf 8560036932408750424090) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3277179)) (node (node (lf 1425580) (lf 9298113871936450363438) (lf 1425580) (lf 1425580)) (node (lf 65426781003847) (lf 13557309548) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936701104218) (lf 13288439878) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 918828887084204067))) (node (node (node (lf 9961593105864873598986) (lf 6420223621556246741008) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819325083) (lf 9150666042126304673878) (lf 12819325083) (lf 12819325083)) (node (lf 8523604047) (lf 7748272099076415275020) (lf 8523604047) (lf 8523604047)) (lf 3326231)) (node (node (lf 50029859659787) (lf 6863008536317934354460) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105505) (lf 891801246435426318) (lf 2105505) (lf 2105505)) (node (lf 136904835899561) (lf 137448483930126) (lf 136904835899561) (lf 136904835899561)) (lf 3440993)) (node (node (lf 99517145063557) (lf 9371729708147047514152) (lf 99517145063557) (lf 99517145063557)) (node (lf 8191291231262545068174) (lf 1157552658589745188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 9224416956638909235226) (lf 2023543) (lf 2023543)) (lf 783705503086960656)) (node (node (lf 12819226791) (lf 9371846809433940754486) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 1126027460996972648) (lf 8120901719) (lf 8120901719)) (node (lf 68727329235005) (lf 135256305746036) (lf 68727329235005) (lf 68727329235005)) (lf 954863182198259747))))) (node (node (node (node (node (lf 1597573) (lf 1144014369366392867) (lf 1597573) (lf 1597573)) (node (lf 7583703087) (lf 9150512902146787754038) (lf 7583703087) (lf 7583703087)) (node (lf 8120901705) (lf 137449758998636) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975676) (lf 8560235114981610897478) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 113810124972175) (lf 7600878292670588829712) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124085) (lf 9298276037806919712880) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 1107962482066112524) (lf 17114587355) (lf 17114587355)) (lf 3195163)) (node (node (lf 102815008792731) (lf 7822257242551085383708) (lf 102815008792731) (lf 102815008792731)) (node (lf 5704884297) (lf 1044923633766301710) (lf 5704884297) (lf 5704884297)) (node (lf 136904835670185) (lf 9002902898769591320590) (lf 136904835670185) (lf 136904835670185)) (lf 3162467)) (node (node (lf 1026919682631073957) (lf 9371765736944066543656) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436465229) (lf 1157562554194542628) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537923154006) (lf 7305658340891777351716) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 954842291477176336))) (node (node (node (lf 1006739467) (lf 963883575726948387) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 8043744288718243676218) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 945833992576417800) (lf 121510733439179) (lf 121510733439179)) (lf 1056893)) (node (node (lf 82209907429036952849072136) (lf 7895909108658213191704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 1318920) (lf 16980091061) (lf 16980091061)) (node (lf 1827025) (lf 115458116829196) (lf 1827025) (lf 1827025)) (lf 3260711)) (node (node (lf 14832345243) (lf 9372026939125384740892) (lf 14832345243) (lf 14832345243)) (node (lf 118211393151111) (lf 1318934) (lf 118211393151111) (lf 118211393151111)) (node (lf 8523751471) (lf 11006148630) (lf 8523751471) (lf 8523751471)) (lf 3162479)) (node (node (lf 819750800968704134) (lf 8855401018067335692328) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174948497) (lf 1157560355305472038) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957968232630) (lf 1044946175231066148) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 918820090991108124))) (node (node (node (lf 95118293082253) (lf 1135026961187029027) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954168998) (lf 9150548940839411433544) (lf 104465954168998) (lf 104465954168998)) (node (lf 8191345281055680184474) (lf 1044925280483049480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326211)) (node (node (lf 98966516727940) (lf 7896107267041817853976) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819325103) (lf 725157614727577612) (lf 12819325103) (lf 12819325103)) (node (lf 1876163) (lf 1098956382188781582) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 86441664369572614550765582) (lf 8043618172535514284062) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1044953874766045382) (lf 137449758998550) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16443662547) (lf 16778215446) (lf 16443662547) (lf 16443662547)) (lf 3252619)) (node (node (lf 128104447402149) (lf 9150404811357684154414) (lf 128104447402149) (lf 128104447402149)) (node (lf 7852466261) (lf 17249026170) (lf 7852466261) (lf 7852466261)) (node (lf 136904835801273) (lf 891803992932794406) (lf 136904835801273) (lf 136904835801273)) (lf 981891931754414110))) (node (node (node (lf 43431850270731) (lf 6862891436130552741904) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416622761) (lf 9298122896727891165262) (lf 12416622761) (lf 12416622761)) (node (lf 14832804045) (lf 16778215432) (lf 14832804045) (lf 14832804045)) (lf 3211535)) (node (node (lf 10330573028833030774792) (lf 8855148809891132719132) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564833) (lf 1157560353560641548) (lf 1564833) (lf 1564833)) (node (lf 1908841) (lf 909818393723715598) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 1319057) (lf 9150566932148176764958) (lf 1319057) (lf 1319057)) (node (lf 990906280989769868) (lf 1157560354500165658) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905641205941) (lf 10335649818) (lf 136905641205941) (lf 136905641205941)) (lf 3359103)) (node (node (lf 11879686309) (lf 9372062977818008420398) (lf 11879686309) (lf 11879686309)) (node (lf 119311441748167) (lf 115459526328402) (lf 119311441748167) (lf 119311441748167)) (node (lf 138005018534075) (lf 15570911336) (lf 138005018534075) (lf 138005018534075)) (lf 1144008871808172067)))) (node (node (node (node (lf 11074117765) (lf 963877535123947578) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 9298122883533751631926) (lf 7583703081) (lf 7583703081)) (node (lf 14564384969) (lf 1157562559697469558) (lf 14564384969) (lf 14564384969)) (node (lf 8523833463) (lf 9003056051943247773766) (lf 8523833463) (lf 8523833463))) (node (node (lf 113811198697607) (lf 7527172381168909221904) (lf 113811198697607) (lf 113811198697607)) (node (lf 4094074925) (lf 10805583894) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 7748326142271943819276) (lf 14967038111) (lf 14967038111)) (lf 3440925)) (node (node (lf 119857371906203) (lf 9150422815860589019164) (lf 119857371906203) (lf 119857371906203)) (node (lf 21743960140) (lf 78073983500302) (lf 21743960140) (lf 21743960140)) (node (lf 9150634525732254580904) (lf 111060204748814) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309923)) (node (node (lf 1368103) (lf 8855274917277769089064) (lf 1368103) (lf 1368103)) (node (lf 7583965261) (lf 17248337958) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672243) (lf 13557334052) (lf 140204444672243) (lf 140204444672243)) (lf 1134986279256350736))) (node (node (node (lf 15944059559947) (lf 1135020368882270286) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716799950966136868) (lf 9150566947541339553850) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510733373595) (lf 90162369576968) (lf 121510733373595) (lf 121510733373595)) (lf 2105597)) (node (node (lf 792721505079378060) (lf 7379409281792660979736) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564735) (lf 13557309448) (lf 1564735) (lf 1564735)) (node (lf 1810641) (lf 135249326424076) (lf 1810641) (lf 1810641)) (lf 3457321)) (node (node (lf 14832607389) (lf 6862963501421172195358) (lf 14832607389) (lf 14832607389)) (node (lf 8486430125394151096454) (lf 13557309462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 201219084517422) (lf 111061814788118) (lf 201219084517422) (lf 201219084517422)) (lf 3285391)) (node (node (lf 1035927981531652230) (lf 9372026945722454507560) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 185823237144659) (lf 17248600134) (lf 185823237144659) (lf 185823237144659)) (node (lf 2039929) (lf 8560235096289913225252) (lf 2039929) (lf 2039929)) (lf 1080949679992365084))) (node (node (node (lf 112710479093893) (lf 1135039060579942512) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655861) (lf 9372026963314640552008) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 11140382728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3482023)) (node (node (lf 116560313417860) (lf 9372026936926361485336) (lf 116560313417860) (lf 116560313417860)) (node (lf 12819292319) (lf 1157509776025010188) (lf 12819292319) (lf 12819292319)) (node (lf 133056343867586) (lf 6125057700878335901710) (lf 133056343867586) (lf 133056343867586)) (lf 3195205)) (node (node (lf 999887088878043278) (lf 7600959365160463040542) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1044953874766045382) (lf 10805788698) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1126035163149394130) (lf 13556875286) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3424633)) (node (node (lf 128105521160357) (lf 8855337970971087274030) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832804051) (lf 1157552660871446598) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302006923448) (lf 945847188461338662) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1144001175226703902))) (node (node (node (lf 25840603750411) (lf 6715326490739862650896) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622825) (lf 9372062995410194464846) (lf 16711622825) (lf 16711622825)) (node (lf 14832738461) (lf 1044950569250865160) (lf 14832738461) (lf 14832738461)) (lf 3440913)) (node (node (lf 17044376608779) (lf 6862945485923151052828) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548449) (lf 738678859104550926) (lf 1548449) (lf 1548449)) (node (lf 66527500509225) (lf 108861181181966) (lf 66527500509225) (lf 66527500509225)) (lf 3277139)) (node (node (lf 29140078370853) (lf 9298239963929923944478) (lf 29140078370853) (lf 29140078370853)) (node (lf 12322848423588720590862) (lf 11006148641) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 134705544077493) (lf 909835986715328538) (lf 134705544077493) (lf 134705544077493)) (lf 107212987195422)) (node (node (lf 12684992653) (lf 9371864822732938641460) (lf 12684992653) (lf 12684992653)) (node (lf 135804116164807) (lf 1108000967859552338) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135045111048782010) (lf 16778870906) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 1135002771930857507)))) (node (node (node (node (lf 13356032135) (lf 1135009369000722467) (lf 13356032135) (lf 13356032135)) (node (lf 11879702673) (lf 9372062982216054931510) (lf 11879702673) (lf 11879702673)) (node (lf 16711885013) (lf 9395339272) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889919) (lf 1099005865984163944) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 927837190414786694) (lf 9150512881256066826256) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8389107757) (lf 141296639508488) (lf 8389107757) (lf 8389107757)) (node (lf 778329) (lf 8560027917512914272268) (lf 778329) (lf 778329)) (lf 3178789)) (node (node (lf 1286173) (lf 7896107269240841109532) (lf 1286173) (lf 1286173)) (node (lf 179226167279687) (lf 1107974028549603342) (lf 179226167279687) (lf 179226167279687)) (node (lf 68727060930605) (lf 8560235084195285319694) (lf 68727060930605) (lf 68727060930605)) (lf 3228009)) (node (node (lf 100617059377319) (lf 8855337967672552390696) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448525) (lf 945847192018108454) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 134151425392676) (lf 136905775308983) (lf 136905775308983)) (lf 1080947480969109528))) (node (node (node (lf 42334217674763) (lf 1117009263874179107) (lf 42334217674763) (lf 42334217674763)) (node (lf 12685058213) (lf 8855355999663247949896) (lf 12685058213) (lf 12685058213)) (node (lf 138003676356811) (lf 10334978056) (lf 138003676356811) (lf 138003676356811)) (lf 3187075)) (node (node (lf 12147990681) (lf 6420223625954293252120) (lf 12147990681) (lf 12147990681)) (node (lf 8523341883) (lf 141302814277640) (lf 8523341883) (lf 8523341883)) (node (lf 2105561) (lf 8560181039900245147660) (lf 2105561) (lf 2105561)) (lf 3359031)) (node (node (lf 34636696870935) (lf 8855220868584682405918) (lf 34636696870935) (lf 34636696870935)) (node (lf 5436416071) (lf 127554154201110) (lf 5436416071) (lf 5436416071)) (node (lf 7584194665) (lf 1125991174495322134) (lf 7584194665) (lf 7584194665)) (lf 3457393)) (node (node (lf 22542605918217) (lf 8043618180232095678508) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 17248698450) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 115459861659686) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 783713199668355102))) (node (node (node (lf 918820095555379332) (lf 1144050653250650147) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639541) (lf 9371909871923351961676) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 1125991174495322120) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 47832447049751) (lf 6641539521041959993372) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 891801246301208588) (lf 17114325151) (lf 17114325151)) (node (lf 134155989721252) (lf 7748371179367729233934) (lf 134155989721252) (lf 134155989721252)) (lf 3342661)) (node (node (lf 1318945) (lf 7896134291938117009438) (lf 1318945) (lf 1318945)) (node (lf 119860459299010) (lf 945844442769276954) (lf 119860459299010) (lf 119860459299010)) (node (lf 66528305913909) (lf 7748371185964799000602) (lf 66528305913909) (lf 66528305913909)) (lf 3187075)) (node (node (lf 1044936280432255140) (lf 9150512897748741242926) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1098999269854716114) (lf 1157560357452955718) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979451) (lf 13557612614) (lf 69827377979451) (lf 69827377979451)) (lf 963862685005709347))) (node (node (node (lf 9961448981879765196810) (lf 7895918111459421437968) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11585104751533025091610) (lf 9372081013107238862932) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087583) (lf 78074720927756) (lf 6376087583) (lf 6376087583)) (lf 3227927)) (node (node (lf 50029725442059) (lf 8043555121041219354652) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105529) (lf 9529729038) (lf 2105529) (lf 2105529)) (node (lf 136904835915945) (lf 9530343438) (lf 136904835915945) (lf 136904835915945)) (lf 3318163)) (node (node (lf 99517413531813) (lf 7600842277067709333544) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813078204559) (lf 891802896977936420) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150688575524852891828) (lf 9224263834251578359834) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 711647908310794256)) (node (node (lf 3154436111) (lf 7896107283534492270646) (lf 3154436111) (lf 3154436111)) (node (lf 1108004270019068102) (lf 141302814310504) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732084797) (lf 15570141288) (lf 68727732084797) (lf 68727732084797)) (lf 963877534721294388)))) (node (node (node (node (lf 40134926016521) (lf 1144024264971190307) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 7896134307331279798330) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 738668406630367240) (lf 16711884953) (lf 16711884953)) (lf 1153061709118423230)) (node (node (lf 9346855575561) (lf 9372080975723843518480) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107357) (lf 17247158280) (lf 12685107357) (lf 12685107357)) (node (lf 729121) (lf 91268860657676) (lf 729121) (lf 729121)) (lf 3326245)) (node (node (lf 85837127663781805736280076) (lf 8855419025868775440412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113812943986823) (lf 88521021014038) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441600868396) (lf 9076897040647423164430) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3195245)) (node (node (lf 127005875314855) (lf 8855364989270316662824) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027432137) (lf 91270270517286) (lf 14027432137) (lf 14027432137)) (node (lf 140204310323383) (lf 7748524313849688014884) (lf 140204310323383) (lf 140204310323383)) (lf 878288799225069596))) (node (node (node (lf 42334217805837) (lf 1117010363385823267) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 9298086864632337252424) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 747687700647411720) (lf 120410684874907) (lf 120410684874907)) (lf 3260675)) (node (node (lf 12147990661) (lf 7379517368183718068248) (lf 12147990661) (lf 12147990661)) (node (lf 4228243487) (lf 141303619682312) (lf 4228243487) (lf 4228243487)) (node (lf 9445732885817342951584) (lf 1098955282677858316) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375425)) (node (node (lf 52231030431771) (lf 7600878300367170224158) (lf 52231030431771) (lf 52231030431771)) (node (lf 7047028745) (lf 134151224066070) (lf 7047028745) (lf 7047028745)) (node (lf 140753663295664) (lf 15570108438) (lf 140753663295664) (lf 140753663295664)) (lf 3277173)) (node (node (lf 89462576903014139050622984) (lf 9372080991117006307372) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1089990970819895490) (lf 2105452) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775456441) (lf 135251071254566) (lf 136905775456441) (lf 136905775456441)) (lf 927828389891694622))) (node (node (node (lf 7527046286980976582788) (lf 7895891089861657165840) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639157) (lf 9372081008709192351820) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 15570108424) (lf 14832853205) (lf 14832853205)) (lf 3244301)) (node (node (lf 1253401) (lf 7526983236581629083676) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 1044923633632083980) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781959) (lf 9076536752677232869390) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 270353) (lf 8855392005370522796062) (lf 270353) (lf 270353)) (node (lf 7315496973) (lf 141297579819034) (lf 7315496973) (lf 7315496973)) (node (lf 139104664576213) (lf 108861986488346) (lf 139104664576213) (lf 139104664576213)) (lf 3391869)) (node (node (lf 1523884) (lf 8855401021365870575662) (lf 1523884) (lf 1523884)) (node (lf 47834326425623) (lf 17248632940) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 134153707094086) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 927836086473162787))) (node (node (node (lf 87420906365063) (lf 7379454313390888255504) (lf 87420906365063) (lf 87420906365063)) (node (lf 16845889723) (lf 9372026971011221946454) (lf 16845889723) (lf 16845889723)) (node (lf 6375989279) (lf 8559928838321111941132) (lf 6375989279) (lf 6375989279)) (lf 3408153)) (node (node (lf 50031738740763) (lf 7896026204447548293148) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 111061480095758) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 128108474212521) (lf 909835985910022158) (lf 128108474212521) (lf 128108474212521)) (lf 3473761)) (node (node (lf 125905424130181) (lf 7379517376979811090472) (lf 125905424130181) (lf 125905424130181)) (node (lf 936862535504150670) (lf 141298250907684) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69827109511255) (lf 1098962979259252762) (lf 69827109511255) (lf 69827109511255)) (lf 819734300642795536)) (node (node (lf 11745419407) (lf 7896125297933001785398) (lf 11745419407) (lf 11745419407)) (node (lf 5973401625) (lf 1157562558757945448) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 945866985710436422) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963870381587218467))))))
set_option maxRecDepth 524288 in
private def p26336 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c450b8a1113fa13a4203862f1432188c786811f0a2a222c0258a009dab15444a2862d0c6628543188a17142227f427484070c5e286425d84b117ee145c28a89b514020da4016804b00a6222c481811f04ba095c4618a09817a27aa4a2c62f0c5a28643188a171412154c3198a15142227f427484bb096e12c417b830714020da40168ed51e32300428b89b50096014c44589031e2a251276ac4b1097618b43178a190c66285450889fd060e28041b4802d0c62285c27482fb05ee2fdc28b89b50096014c4458903128a096c12b89871daa27aa78cc6330c6218bc268857109921422508c62d0c6628543178a191422280428a8bbe94233c643168809097612dc25882fd05f60bdc17882e91422261c7758369001a002c00a80b31d6e222c00d88c2942328445df4f17801a002a508c62d0c62285c3198a150c5e286440484bb096e12c417b85171e2e26d4784888b06d20d441a4802d00a2014c27389031422047c2aa89eb1d523bba508c62d0c62285c40483fd14220c8c005411f8c5e18b450c829908ba18cc50a83950422057c3188a170c460bf408f49458c5e18b450c829908ba18cc50a83950422057c3188a170c460bf42a98403023f16e43a6874f0c961934346866f0dfa047c05284a101da04f40308ee7128939a6054866f0c9a1a0407341458c5e18b450c862309520bf4174845d0532128408f82df028a03b47344f198c5a18cc50a862f143212ec2588abb0a2e14544da8a0106d200b402580531116240c0af821108ba0a64788866d0c961a340904f178c5a18c450b84b705ee3c5612e8e9d11853c46016804b1116057c7884f139c6a1b62788c39501513c3e10883950a713c3614c845d0b7218143a68f0b8ec21d7a784c4bb05fa0bec7844e4b9c96142a784c04b01691bd62a9840308aa16e41e5c3cb0dea1d32783c5471c7d3c1634e8f038dee1b52780c2390ae53bfe22e81209dfb0c2c77dc4c10d9a3be63ab87069def391c0f94ef585e20ba432082829cf3153473c4ef3897612dc1a846558eae1952778c6a3032939e6317862d0bd2110432046ab8d5639e418b4eef843605dc0e842b987fa18a412982b90b060b7c2db8ecd0d853bb618083329dd70e7c1a44ecb9d960482774c4a907053b9e17484a902a53b9625086150ece1be2771c6b3045d3b86269818a9dbf076402a45418c66150276ec35306f93b6e36082de9db314dc2984ed78332081276ac17703ad3a6e2d38e9b0b4a13342a5800b06460fca769c301063e002a768ce9b0b45169e2d384c90b55194e32987049d9f065c1234ecd8c9a1d3a765c4a10d1a1d8437d4ec982c611bc02981308deb1d8437a47018ca21c042504ec7863e00623b3c7690ecd1a1e34386758eb219d2762c1d5002e0d3a761c41b0b9d3a8e00b8ea28d131d1c3444ec1802e0d2275fc17703e53af628385d09d770b140f04eb988ce0f5a75bc1651d3a12dc17f4eb5824208bc34787510d693ace2a484ce9d6305dc757c2a304753ab626e84ce9d5711b43054ea9802e002a753c231038a062a752c0c71d423932751c4e3035d389633e8e2509813a8620c8e9c9d3f059420e80ea9d3b0594075414d82c20b240a64e9b8996138426f8e998032002a352c6a51d2f1d1c3344e9586060d62749c35b00ad1ae63b486b886570c041954e9185be1cdc39c86c49d1f1bb4746c7470eb53a2e0f680549d13135426746e78ed21b9a38ec7570e393a1e11c818c9d0b1a8c0c84e838e1213024c8c6a70cf31cbc33c498f89760bf417d804b01612626319863113222624274898e9ca3152c72846e18dee1b8231dc63b0005192635583b30c921bca740ce3d0d1139ce31986311ce539fe00186438c8a190a73ec6490d5539ee35583191cf319243714e77826a041403e86870ccf1d643334e7587be2d12596c3e11659284e319863109da13bc5094e7389da13bc53e4e7187ba39be18c83b31cc31b6c3ac86ea8c8305ac317862d1cc217a42a285490a9a2f045e28bb7078a19042604e6580521c3618786ef8d9a18dc31ac6350005190638686410dde39941d74e6d83da0632735c23f165139a60a889449cc310847278e691cc11a7e324869e9cd313140b58bb71cd2134426a8bbb16ea06e4318862f09821c1c38686370c821a5c37781730762089c1e185749cd32edc0b58e689cc3398425884a91c9e111c181842102d6133c2a28bb71cd32f04733c3c51cb939961f08b289cc738d43744e619c9e10840b58bb71cc2396e72d83b29cc3063c2648bb707b218c431682f705d2091c59485a707c22f12718c0031c6205d2502c52b0a4e2812729c16b1ca51bc637b86f09cbf00f45704e5b9cb6130272ec4c10762396e3868e598e5e1bba72bc0110319395631986310c5a285c5098525140d1a8e26086a30eb21c22729c1f703293946318862d05ee0ba412385a49c9f10f45d94e4d8022033a725c4c30c6618c425d84b709b60d242894e49896e0bf417b80eb018d391e008800a9c8b1c342604e438eae1a5a720c081001519763ab865c9c7f18c431783d10ae138f63a3863a9c7716144f34e398b0629ba71bc015001538d63ab86cc9c6718c431683ef0b4538c634b87570c6938be26083191c5b1c24715c7590db518f631e8e298e161302713c3f30b45389632487109c471d1c3854e218eb21a8a70fc16b0329) (q (ReplayFast.packedGroup 6 0x1374284422f850607820b7c4bb05fa0bec17b880903a1050e319862d14b618bc52f81430a2e1ad4273805f104618c452e862305ee0bc411d89ef0aaa095c5c0816f036208bc1d486f511160c3a117c6310c5a29743178a5f00be0bdc178823b13de155454982570526267401686b509ce188c25b84b109522fb41178a5707fa16e43a6864b0d1a1d7c1eb8a5508aa0eac090860114b224742e98123089108be1ec86310c5a29743178a5f00be0bdc178823b13de15545f6816f03622a4c5c08257052618cc52d81430a2e1ad427388230c4612dc25883d714aa05c420184550d2e1a742dc86370c8a1d343a786e90daa192c32683b306161d7c37e83930c02108c250416f8c5a18c431986b50a260cd418586cd0c6e1c1c41184c08287050c05f862d045d050e0b78013028505be55d805f16fe18b417d82f702dd050e35a84e70c6618b452d84bb05f60bf405988930422188c1ca85390e6e193c37f86c50e6a19343a78b11152218c452e862f14be12a417b82f105d22cf475b815511962554205825d028605042dc84a10bfa0b7a4cec0bf00be18cc3168a5b0c5e297c17882fb03e626e428b817d112620940058ae116fe0bdc55d809f1622004c0b7c1d1174206dc4ce410783fe06aa05fc05f0c5a18bc52f863314b60bec17880bf001a07cc4dc8517157502fe00682f705f6017c31680bf133a0744002862f14be18cc52d84bb09620bf417881f3016a26e4449851715c200e404f891d162204c40ff81db020e024a05fc05f0c5a18bc52f863314b612ec17e82fb05e200340f980b51372224c28b8b7f15c205bc01c89ef017e24724f5c247023d1ad6318862d14ba18cc52d86b5133a13ac5dd498780362ada35ac05f0d670bec17b81d6845f2094005405f8c5a18c452e862f14be18cc52d805f001e08bc4ce84eb0d6626e40c4851709a62fda359c1ed00bd1a3e2648572845f017c007862d0c6229743178a5f045e15542a989ef14aa05dc061805c845f017c007802d02da18c43168a5d0c5e297c11788930d1e247402e845d053205dc4f7825702b63ad2347c05f001e18b43178a5f0c66296c02389b90a2e3004336c4d51d0d08be316862f14be18cc52d822f02ee26e428b8239180108be319862d14b60e54108815f00be00b40b6863114ba18bc52f862313de0a4c12b8987119608bc35986b50c96193433686c10d1e029416f89eb1dfe24724f5c0610c6218bc31682fd024602e4773857512aa04ec5b149878c6218b452e840b04ae18bc52f82930c66296c1ca821102be017c016816d0c4612a417e82e9045e1acc325866d0cfe1b0405280e305be01840a0815512a9017e02f86310c5a29743198a5b09d228e42738ef2920712ec25b82fb05ee3b12115c4d50472395a0bec4bb05fa0bec05a405f8c6218b452e862f14be18cc52d822b13de05f4481817700be26e448e85171802030c2a98a5492072eec31688230c6229743178a5f0c66144c19a89870aa6240c26049b58c5e18b45df8b8f0bea2f1c2f582810c81261e5e0817d8c5a08ac11c89ee80bf18b411589ef0c5e297c3198a5b09760bf417d817702fa26e405a805f1125251626986330c6213740e3850a92071c1c31b86cd061108ae316862f14be18c452e8257052615541138bbb09a605b4411862304561acc325874d0b72101c51c80110982062c27c87070c6e1b343188bbb09a618cc28483350615230e38384c091173c140b84809802602ca399c40b1e19017e08b81e30a2e00e402f8ae08a27144c26185108af72ab419c8ab68aeb15ec262857484170bec0a2c2f703a9047e31986310c5e18b43118a19142a285c50889fd0726101c274811f1186057412e8809136a082c28b85390e6a193434080e7028a00b4316811f118628444fe84bb05fa0bec00e80b5111505163168633142a28444fe83930c62285c274862f143220244da85170c46082c29c87370c9e1bfc36287350c9a1a04399864b0d1a3b54600855513d6047c461825d02ba251420380c301c6051448148098c5a047c46189450c6628543188a17142227f4274862f1432202425d82fd05f60bdc1788ee30aaa27ac5048a010a2a2fdc78a81f3018a030c788800b00ae0084059898700263bba78ac6330c6206040bb85129e2318b43198a150c5e286428a8aba941318b43188a17023e230c12e815d142227f42038633142a0e4c5048f09005a014c025890311160844788866d0cde19c4325864d0c9e1a3434086c50dfe05140724f09897612c41b44ee38c5a047c4618ed50c6628543178a19097612c460085151402282478a8368941318b408f88c3142227f400e8f091115047e4a2862d0c6628543188a17142227f427484070c5e286431182fb05e23c6c50480bd017227ac481829304ae16e408f874d03e6192c0b68ee2941325143168631142e18bc5048a189e373b544a2862d0c6628543188a170c5e28644da8517180228262aa8a089dab25143168633142a18c450b8a1113fa13a41c9862f1432188c2a88ed509a2142426485731e3626d41058517052e14e4399864b0ebe181422e80c312053c6e76a84d10c6218bc3198a110a1213242b984dd0a260bdc7774f15805a18b43198a150c62285c50889fd09d2101c1c9862304ba16e43a7864d023e05743378903008e222c10880a8823f00b43168633142a) (ReplayFast.packedGroup 6 0x2afa05bc62d0c6218cc5448253119e09742058623016e0054009837d09ce0e3c2db85b90afa154409e88c8871f18b431886331512094c467825d08160574016862f151612a417e82f705d21d343a9864b0ca21a34342838f01c6249c091815112e203444f5438794ea030c4f8437d897612dc17d82f703aa0d3c0b7413d8c6618b425b84a905ee0ba41fc824d14fe035408f40b78c5a18c43198a8904a6233c205815d005a188c25d84b109520bf4174815512e204f405b8b3101a629fc465837d14da0d9402f838717be2c0476580bf00d6249c023889c816f18b431984a905d20bf40aa89710c622a2412988cf04ba102c0ae862f1516188c05b83cb14fe034c57580e30cfe1a04325864d117a1b0c493812300a6012459089bd113a04ec10482de879718b431984a905d20bf40aa89710c622a2412988cf04ba102c31184b711960fcc1fc83a90afa11fc2a883d10b6a0f2c53a447f895218b43198253119e0ba417e815512e2232c25d847f1dd23a52465c6330c5a12ec17e82fb064e0c8c53680b3149e227400e806b153502de316863309520ba417e815512e2094c4678853016e23240698a7f06aa18b43198853064e11fc1ab48c98c5a18c43198a8904a6233c12e840b02ba00b43178a8b1682038c2a985550cfe29d44f8864b01861a341c7892688ff18b431984a905d20bf40aa89710c5e2a2c3188a89096e0fcc1da843f14ea154c5b18b15026a2d0209ec62d0c6612a417482fd02aa25c43178a8b0c622a2425d84b708ee11fc23d8a8514da29fc19383f306fa0ed421f835314ea02dc2a98b63027a2c523b4c853001502f6317862d0c662a2c3188a890aa6155453a80bd13e11ade3b486b6917b12ec258868d071e00b41b4489387be29fa430c7030d092026009800a871f0a6409043878c6618b41c7838714d91cce328815d0d0a039a1fec6330c5a1ccc27483fc8e6718cc3168733149d1d7e2758986816312ec17e82fb010602c2338c6810ea21bf2327c64f0ce11a4e3b486928e8b18cc317862d12e614544b846b58eb21d1231fc16916e917f631f80028173017c35a88090af612dc25d83490ebe2024318862f05f60bdc05c81d7047213542ba857307a2150c412457b8af60cfc2fe4825895212dc1f8862d0ebe29245e98be907ba3012404c4b709760d2431986310c5e1344289850904ae1324780475f8c6618bc3168a530a2a293a35ac3010d691a3e02b809d004502fe319862f0c5a02fc3478a8a8e6f0bec17881f3017e108a383c00d03e51b56007800a8d6b02dc02f8bbf06be3c5c56a4645816a227205cc4bb096e0d4431986310c5a02e45fb8a89149e0ff627789ae833b13540c541439c8e075a05cc4bb096e0d44318862d17ee2aec19f873314a102de02f862d097612dc17d82f702861b5435a8351016e02e400b81d502de14545fb8abb174206ec19f899a8173050c05b86b50daa017c17d82f701720ff411c81d68173002435a8143016e02e436a805f0c6218bc25d84b709520bf417d82f705d215d41e883fd03ae07540d0819d09aa004c2678ee9023e0fcc0aa854306aa1c1c5f043fd897612dc1a8862d02de0ff428a864517ee1cce275899a817312ec25b83510e661cda05bc6310c5e02e405b85748e6f12ec25b83510c6618c431688cf11a2191446447338c6218b425d84b705fa0bec17b8015002e02cc0ea8e9d10c205bc45e88d1119213ac00f8ab68d6b050c36a805f0c6218b425d84b709520bf417b82e909a20eac35a83490646150c00a8017049a055474e811f178a1c1c468858311991c1e319862d0e66258c53f80d10e0d1cce31986310c5a160c06a8a890e0f145459e46d58c5e18b425d84b709520bf417d82f705d21b5400a80170166055474e889f12e6234c37a83ab1d8e0c8c5388a8300d6034c57546f58c5e18b43188a8d0c662a2c25d84b706a2294c274801d156d1b56317862d0c622a343198a8b097612dc1a483ab0c8a294a362c6310c5e18b4546858315051ad6318862f0ae6030c2b8468f8a3226fa0a1c143000a0bdc34782391d491a3e002805f0d1e015c211468f8c5e18b43198a8b09760bf417d80b30102020c4f4852914e1108e317862d0c662a2c25d82fd05f60bc405a81f3113e26fc01e851915c1050e00282fb05ee0bc417481431d6e03220a1c0050286392205fc6330c5a02fa129c2fb05ee0bc41748eb682870f44002855100be18c431684b709520bec17b82e9047215bc05e85610286005c00983f31da2092c08f825304ae075a129c4b709760d2431986310c5a188c289816f0a2a0ff412986451336246c21188c88c8b13a42bd85fd86762f3a1fec6330c6212dc25d83490a2618b452888d1136200842bd41438c6618c425d84b705f60bdc0e881431c960d420a1c2f705f6074431986310c5a144c0b7851507fa294446889b109da050a1fec2f705f607440b786330c62144c316862307fa266c48d88c904b6108e275873287fb0bdc17d81d10c5a188c20384e916fa2e7455b81b711ea22f412e8f0c82df18cc31885130c5a2a2446789af149e13bc0a1c021156d02fe28a851b1379017e31986310c5a209402f86b5017e26740a184d10016392c25d84b705f60bdc0b7805707563b040e843ab89a218cc318862f1e321424061868e84af18cc31884bb096e0bec17b81d10692))) (q (ReplayFast.packedGroup 6 0x11561fc80c48287227c3af89b2823b092c29c40b98c5e18b442d8455017218bc31682fd09760bec17b80050cda047400b801503a202cc44f849b09a2050a08ec62f0c5a12ec25b811d09a20d1c201c57b14a5047631684030c6212dc2548e3f023a0fcc2d380a30b45100e2a38543023b12a425b840307e218bc31682f705d20472201c62f0c5a0bf425482e9080504761258a1904a6047229cc0c51431100e00a84030a7102e605c80be89f3150c26884d9099d02e605c80470c5a18bc025889f072a0844029800d005a18c4546885b04a6234c06380c904ba102c2b7856108fe006c00e86f51366294c27c84ce8a7305544b9449b8c5e18b43188a8d008e0bf425b82fb05ee005c0e980eb13661d7c46944559e2e02fa201c62f0c5a18c454684b709520bdc17483f504962a0c08f858301ae2d12058c0b100bd0316317862d0d8a031454143878e061a42199c301097612dc199832d02df136c1a841438c6618c426d850a823b1b1454188d3018b03545a240bf9e1202e2024c049124a244c07f88ec809301244a680f3146502f629b8b5a816f0c041bb8358814313ac12d8e910a71012607c80f112d5011e02384b1009212ec1b440498c5a18cc25d82fb05fa011c05a889d009212dc17b80b9157e02844d7801b1d3a233a024c62d0c660124493862f151618c454485530aaa0e1a050c62d0c6612ec17d82fd008e02d444e80b70c5e2a2c3188a89014227c42aa804701722b8c02f835f180102de02f80470c6618b44de80bf1cbd0126023862f0c5a18cc5458631151212ec17e82fb05ee0bc417480b51d6e2274467804900be00ec54b801b135e02e4571855513e20284058c0bf15c1028617d82f11d7d012625d8047009212c41b340498c6618b405080b714ea0bec17482f105ee115475b80b1150a10fc42986310092131426480bd02de100c2848142817b18cc31680a101da02dc53a80490c622a2417d82e905e20bdc75b88cf04ba102c0588a85087e110c3178a8b053211740ad8623023a1a34325874d1de6139c2dc85b70aa215f42a740b78c5a18c43198a8905f60ba417882f71d6e233c12e840b09760bf402380b5113a18bc545815b0c4612dc2a9849b0c9619fc3a680e70b7200742738351149d0126316863305f60ba417882f708aa3adc46784bb05fa011c05a889d014202c4542843f10a612dc25480c50016100c024801b135e240c05b84f907e602f453f80d312e10126316863309760bec17e8047016a227425b8a97009200ec775899c880718b431982fb05d20bc417b8eb7119e12ec17e8047016a227425b84a9149e05bc00e80b715660fcc4498aac818b0f0c316863305f60ba417882f71d6e233c25d82fd008e02d444e80a101622a1421f80c5149e007454b8ab300760eae1d8837d8dd204f631b86cd061d0316318862f097612dc258835107ae031426885728163108405840bd89520ba417e81550c6618c431684b704a6005400988cf07e6168c09e40b18142045c02386330c5a214c25482fd05f60bc41748e95021e0554048808d1dee0772051c2f705d2091c270824a8143011c319862d09520bf4174815112e2028c54280f308ee2b3c05888cf0c5a18c43198a8904ba102c3178a8b053211740ad80470c4612ec17e82fb023a1a34325867f0df6039c25080a10c8902c6316863305d212a417e815112e203cc02384bb096202f41d58b6281472d44316863310a6028c058800a814718b431982e90952115417e815112e204e409b837d14ea18b431886331512100c3178a8b053211740ad80470c4612ec17e82fb05ee0bc417480b51d6e126c44e88cf0c96097433f86c10df6039c16f80a309410df6316863305d212a417e815112e2011c25d84b7096202ec46780d314fe0ed41d583d6816318b431982e90952115417e815112e204d4023885305f60bdc178837d0ca2017c1aa80b1113a00ec56480131d6e2a5c0e8864d119d0df622a837d08aa04d457d437d8c6618b442982fb05ee0bc4174801500263adc467837d01a6034409e84d314fe047c26c859b099d19460238f088c9b006c4d7449b8c5a18cc25d82fb05fa011c05a849b11391156316863309760bec17e8047016a227422a864b09371a343178a8b05321174258849b00760da44ce449b82b6048222ac62d0c66056c3188a890cfe094c467840b04ba038a1d5c36901710e4639c86ae871f00340f6818885bb1d4434042978d860b7a023c00d008e18b4319876885270bec1748ed6816f0014319862d0c6212a417e82fb05ee0ba400a801702aa07540e8897109b6134c465850914fe3b4c0698a6d00d62baa024c0050c6618b425482fd05d23b4c00a8a6d153605540358970808f18b431886331512094c467825d081600b43178a8b05ee0bc402482dd05320a4c14b892713e226f40918ec9008e017c44e839108fe007400d8a4f135e240c777817709fe005c12b40498c5a18c43198a8904a6233c12e840b005a18bc545862305fa02dc24d845d08aa11644938a7500be048c0618053009227c44de889d0aaa08241c78ee712e20eac2dc84e708fe007400d8a4f120626ba23fc15d1cd10f2e34087510cdd0eae0ae874f0ea61934328866f0d861a1405282df0282038a1c7c62f0c5a18cc54586311512030c4f88555119e12dc00a80131dd60df452783ab003a) (q (ReplayFast.packedGroup 6 0x18f6317862d14ce29a42ea8a608bb318bc316863d0bb228ac2ea8a288e9b1d1c39547359c421b3a338c3350362144a31ec62f0c5a19c451346238bc218f43ad40a18142188c051472982d606c4742466d86d63a52051c6310c5a12dc25480a28c47136431146438c6618c439a4623868e082c26484c317762efc29b866d136a3c1c5e041958d822eea050cafb0c6612dc25482f705d209245d780a107e21b143a6811f14162f143ff860f0a4a149c0ca8baa814302840fa82e905ee09245e286c5023e183c5d5816b1de10e2636e860f0e8e1cac29942c1805205f626080030c861c3a050c2e905ee092426584c9097612dc25482fb05e207740f0828307f21b1439483c106f6042c084809902fa07b402581d1014212ec254837b023e39542bf8be08143047c31986310c5e188c5078a03138a2834505894111fe27fc4c083890582081c0ac82990a2a02823afc74d0ed22f5a3a6c75f0e99220653789d70a4e29aa340c6330c5a1a044e940a381460fcc2d3485b9406160453248538c6618c453e858114151da65968bcc8ebf0f741f28b348d1b18cc34646c58d8a2e3a3a7c3fd0c6618c433685d7131228d42778a1c8cdb18cc318862f0cd91d3673a8bf08d1b269c7398a4487fb18c4316804707fa1a342768a508e73178474783b28e6f13ac27689d08e6b27944bc84ef139d1ca626584c9087e0f02388c6310c5a011c54084eb13551bd60a8809a8dcb0c6400186db0eb218e2366c3dd1cb51b0631986310d82284c4fc84eb13f51b167358bc48d8318cc3188983130a13a44bf46af8d46064a355cbe1179218b425b84a916620fe41f289e28d23267c4d084e913251a36318862d07fa26c2342c60f0a651586318862d0ac11a06534852714c515862b086810b0215fc4e246818c5a18c42b0811f0b06278a33fc7590e51065673d81948ce713a44d4467194f2175c53d466f8e221302336ca87135a13bc5264347897612dc1a345d98bb6176405846698a4a220403589368ca312ec25484e306f519362958529008d192e0b58e848c8b130471683148c6f04d4301c07d000638f433445b382b60964073455f8abe15ac267456f890e18822b0c9c71c7627821a6c3a7044a02ca1a5c34b096a0d322abc2ad0c11154e1cb8edc8a730e7c23084be88b718bc13585650b99108e14c860286cf128c25383668807103c2458399097d0e4e0088ee08243057c01d845b024104060018e81020104762a3830507a20efa05cc25d0816128433880e2816318b431784bb05f60bf408e80b5113e057c3188a8d096e0bdc07588d304ba102c05887510d0202e4529801d01cd02e6316862f05fa0bdc25b80eb11a602c43a8868109760bec08e80b5113e18c4546840b04ba057c05c89b30036039a05cc62d0c5e12ec17d82fd023a02d444f82f7096e03ac46986f50692136c05c80150c622a34311840b04ba139c05887510e9e16dc2be885b1c8e005417d82f705d207440ff824b035d02c6316862f09760bec17e811d016a227c37a84e7008e0e54108815f0172018431184b7096219bc39a80a71e1e007400d8a5313660da41a48a5f0162005439b81790a710476317862d10b6003400580b90c5e18b4319863105fa12ec25b84a905f60bdc00a8013069203ac52988d30af6144c0e884d30a1213641fc811c84a715242f540b18c5a18bc52f89bf007a02c20a1c6ab032503160ff81e0817318bc31682fd09760bec05c80b3113d02ee26f8422817302e42b083c30aa60314578862f0c5a216400680bb01822a6c56488d31252007400d803911160c3205cc0b9018a2c542a9862f0c5a18c454682f705e229dc2ab823b13e5031617e84b705ee03ac2a980b9096e12c417b82f1018a0f5c11d8392818b18bc31688d30c5a18bc25d82fb05fa100c12981430166227c25482f705d205544b9806900d627a4538831b1506126c06980c5153e286400d824d032e26ca1c9c62d0c5e27cc25d82fb05fa02cc44f80b90c622a3453b8557157e027c5718341801a03320a1c62f0c5a0bf425b82f70c6e154c317862d0c622a3402382fd09760bec17b80b303ae050a129c645008e18bc3168631151a294c2748ab70c62100c26d82530c5e18b442d8331008e294c1c98a8d080e0c4427483410dca1ce434180b905fa12dc25482f705d205544b981590ade0fbc55f80eb1586234c2d980e68c8b18bc3168a5305fa12ec25b82fb05ee02cc44f801d0c6f03ac469449b8a96126a2b7c0b9157e18bc31684b709622acc1eb83c514ed096e12d81c28aa718bc31680110aa5108e2a58e32880715bc316862f097612dc1a4842314a615ec4a28402884712ec317862d09620da42118a5e8adf094c317862d10b63c5a201c4bb09520bec17484028a7318bc31685388ac318bc316855384a614e642d800a88070e0c102853884a718bc316825314a60bf425d84b709520bec17b82e90166227c201801701d605544698973003a2a6c034820513d1100e20184bb05f6094c319863109520ba428983831dae14e6317862d14e2011c29489e8880718b4317840304a714e4317862d04a629c222ac7030ce5094e002862f0c5a011c31884b709520bec174852913d2081412981a3002e234c50c8e9b08a914e625d84a9063e0e0a052c211072a029224dc6310c5a13642d1411d8c5e18b417b82e90239) (ReplayFast.packedGroup 6 0x19443268b0117c207fc30786aa90db07cc39bc05100151b060ff8013035d190618184ce8a231444320469185020782346c64117c519ae10281dc8c47183c3114195831e02840ca8e5109dd094e317862d04a5190e2fa8bf88417011c5dd8537177d06560c7820b068e06522d5c09f00f515ee2a485e889df0284318862d096e12a417b82e9048e13ba2b0c2810bd91446317862d05021a042f644ef87e616aa276c6f70cd50c9605086330c6212ec25b82fb05ee07440d2c3490a2105161f283188143028417b84e3034a0bec27640a1814206940cd81a109ba132c17d82f703ba028e468800a8143028c0508061099612ec25482fb05d20e0c10281e1028a194439b89031de90516050806105d212a425d83830146132c17e814509de240c2b0815501420ba417b84d90492018417d82050c6618c431682fd097623d405983fd064a160450244ef85d2028403082fb040a078477a888289db136c0ea414585f605140d243fd92b601a444c432592b201a444b431d8c6218b418e8e39023d0c762bf8585140d069618e84dd17760c7427184a909760284030838309c206945eb836d064a0c820d2c31d064a138c25484e1096e0ff427681a50d8216141fc857a89db0bf405080610996028c18e84e3095212ec1c183210ca2240c77383550c660774321898f00da01d443d887109da21b2192c4e309ba0d1a18ec0a100c20bec174820506390c863198691064213bc2758a3a864318cc3188a6b09da28f218ec0a30142018426586330c6218b417e81dd0642225426d84df174e2fec0fb8643063a1a345f083551206263c77386690649225619080a100c212ec254889511922e9c26c83830e6e1a345ce48c9912a0c840f080a30142018426584bb09523bd41c189030ca21a345ed856189b22f82190c0a3112a234c26d89130ac223241908e790c862e72489c57d05ee0ba412648c989b61584190864311922ffa481c43f06b123d64e186310c5a27642c089d691a722542be82f705d209342be84b709520fe42b04895912a2e3a441c2f105d20a0c4418b94919f12ec258889d83da0da244ac1f70141220e05184c910a718bc3168825887a17a23aec43d05051d2618c858b0dbe1c46397874882eb05a40ba46b38e5e1d72346c6330c6225dc4eb84eb13a90c9602389e709d625f2051c0a309c60bec26d82f703aa028403080a309c60ba417d820503c222f405184df05d2138c17b82490d1a028403082fb040a0c941ec84db11a618c4316864d03ee2e745d38bab0c1e011c53784eb13491a3605080610146138c17482fb040a077426d84cb05ee0c74194868d03a605e4005468d8142018405184e305d20bec102832507b2137c26d868d02d607dc3218bfb0ac208f4778468d85ee0ba45ce8ba707fa161412486c08d03110c32043258146137c25b84a907ea0c9405080610146138c17482fb040a18cc316864d0d650c96051832505f6138c26d8144864b028403080a309c60ba417d820509be12dc254832507ea1a02192c0a100c2138c17482fb040a137c26d82f7063a0c942bd8b9d17f607dc1248560814712dc25480a309c20fc40508061099218bc31682fd096222742f585e90502111c773875f0d191bd6441806b12711a3626584a909760284030838306aa138426e868d034a066c0ec88250dea1c441b6852510a62f5a37ac36d179d1a36050806103ba1bd44c7868d12ae01a444a489d814613843af88ce8e9f1d3c1fe85251139233e05188cf03c2066c25b84a909c20fc426e88f490b7216c53448cf814613843af84b70952028c27083f109ba233c0cd88f5868e15ec5dd48258c6218b45348a65140620942c08c04919f0bc41748283096e12a405184e107e212ec05080610706132c0ee86810ca20d541ac898f02161bd4346c06d00ea21da051c0a30d19190e31886428d2318cc31886908d1b028403082e905f6081425482f7049212dc1f888cf0d1a07dc469c5611789233e03082e905f6081425484bb070612dc1f88baf06da1a02465c4430bd122763a786310c5e22742eb898b09d6288a346c68d174d2096319862f14c6299c28b89ba8e6f0db45c946f58c6618b44e986b393be14944f146438c861cdc4bd84e912e91a365c983dd173115ee318857b119d19ce30785f5016119461b68bc88af718c43468e730ce5028657d80a1002607fc465862d099218bc2f582810bd20bf425482e90af610f432886f48af7028427082f705d2092c05084e1178a02840ff8013034e138c270862d099218bc46585eb050217a40ee84a90962111c25b83f109ba18cc31882fd09760bec2b086b303da0d3c05a809706a615ec46988250a4e214c2bf8a4a91a718cc02f8527146d1ace05084dd0d65232e17480a109c20bdc12580a1119607fc0ee84cb0026002c26e82fb05ee069c468c17903ad232e05084e109ba2c745848b190c1e232c02348cf8d1a291c27589948d2f05d4199c4c11df21a5a050c0a109be136c57d80150416233c199819585d20bdc124819486670c7419948cf89be0ba417b824909b60c840cac6c50329233658488cb8a6e2c42464c60f07fa2eea050c0a10c5a132431785eb117b0a043208b8e913f10841d9489d934613b451f4893863214c43a686dc91170ce418b470b8bea13042ef8e8d0e151da604b8045808a07ca3adce7b1c3d)))) (q (q (ReplayFast.packedGroup 6 0x392300c6270c01181631386048d2b1c0c34a40038d7a000a33ec6bd0cf9198e35e86628cb71af432d467b8dee19ea330c6f70cc1196637b86588d771d8435d46c58e5e1cfa345c72f0d151b0e3a387208cbf1d1c32f46bf8eb21c5232bc7590cad1ab63ab873a8d571d5c38944c18e1e1302250c70509411a3637f84a08ca71bf425046478df6128231cc6f909410b7e36382de8007191c00141938c72000a053c15f014d06460b5819282b305ac0c8414782b2051a2a9c4850aa515be316856e8ca318c476145578c5e155a052c15f014918f620a8eea8c6f099c7774621801e3a2a30fc62f1d5518761338eb08c37004475340b582ce02d2057c167015d02ce0b380b28263058c098435586060d520aac16102a905460b081508a7f18cc29f453d8c6614f229dc6330a750ef618283bc87770c141dd43b9860a0ee2198c30106610cb6180832c865f0c0419743bf860a0efa1e0c30507810d5e18183568c1718bc30545d18c62174230cc62d0c41173e31885ce8b9b18c42e645cb8c62172a2e4c6310b91053e0b0814e82a705840a946098c5a187a303c62d0c391766316861a89ff18b430c44f18c5e1822277c62f0c0d0d360b3834c89370aa47644385866a13c20e0c1c106ff0b7c36183218ea21ab218ec2df0942194c36442fd8246044a149c6bf05bd095e16f86cb0d91094e2608e230e5506961c284a706fd028e5d78257052618b40d2854b0c5e17a421e80a301420c1426784bb09520dec72882e909360bf4129828102a20d1c269863f07b20c82149cbaf0c620694050862d04ae152c2d280a3060a12ec25884a905e20ba414984cf09a60c74277838312060d54141836903c2077c0d1873689df0c1417d82f103fe004c0ee8f1703e50d6601586368527069418e80a3128a18fc25d84a906f6095c24d83d9060a0a4c190c6511c5d0a4e0098292863b095c0d280a10a96028c182831c85270bec17881ff00161da40ee41a584ae069473c862d0c5e15342f4843d11310696051832106b2095c18284a909761aac1c1835505f6251417882e912060a0c0ef81f300a207840d282930015069605180a10c6618c425d84b703490d6617b82e9049612a425d86ab070612dc1fc865110b50c960fa81e0863b133c269832484af0284318862d096e12a412b85d9175e028c18e89450c7e12ec25484ef060613fc1c18359084218f41b68b050d9a2c6231ec4ef060612a425d84ff07060d642108bc51ce22eda27fc4ef0606095c051831d096e12a41f880a1096207fc00980c5035618f42f384cf09a213fc5e283d7176e0f745548bc1078a0cec521463d928a18bc316863d0bd113be438831d975e0c7412b82e905ee092425b84a907e218cc3af86c5023e282c27784210d022e9c5cc85251ce113be317862d117a17b218ec2570ba6028c05086330c6218bc3168b9502d61a3414085eb098a1424285833503621d7c362814284af2ebc18e84ef0146251405086330c6218b425b84a907e6168c26282570a151ce60f981dc8c7b131412b44ef89de0c763558321063a18f45e34709801a0da231ec4a909760e0c25b83f10ebe1ce446888c8863b12a425d8383096e0fc417b82e90ca218f418e8c0e8c7b12c42548445096e0fc431e46ab91060c865e382e905ee0924362811f0c1e2f120cac1e303bd028e5d780a3032a18b42a5862f0642393c2f4434783fe004c04d4321977612a425d80a3032a152c0508e510d560e0c18286310c5a169417882e91766240c141834703c2065c3a788d306411aae05083050d551b6e2fa85371099028e0ca80a10c6218b425b84a9014617662a48e26814712dc25483f3032a18b431880a10b46133425484bb01460e0c36d8359084217645fa8b49163a0f7c44a45d991a2176236dc651178e1766317862d176e2ca41ef8e6f06321b6c3ac8709098221042ea88428147065405086310c5a12dc25482fb05ee17640ff8013035607741f985a3099a028a2ecc4ef032b18bc31688cd032a17642a688248bb317645e34195832a225c468c36d15f5225e466830311a20d6421084a9096e0fc444b8bf10ebe39ba469c36d1639234625484bb070606564418195171d1aae35584ce919b065444cc4bb096e12a41bd8b95110619445f083f9112f0bdc174831d84960c72438c4bb09520dec25b83f11106194417b82e90496216e5f0831d863a18c4316885a8bb312ec25482f105d2174c2ec88d110e2225c14181e103fe0e0c25484b707f20d1c316889911a60db458c88cd0c1e0ce4524489997f62ce430783e51131234e25482e905fa054c469860f16322d9c5a281350672253a469c6310c5a011c53784e914811aae05081ff00261aac0d548d1895212dc1fc8195097612a41bd8b951106194446882f705d2092c18e8be091a318b4534860f17c1233658c83e515d519463288b00919318bc3168a67143e175c5344897860a12ec254890311060e0a355c2fb05ee07fc0ee817b03ad17663af88710d5612dc25483f109761ce42ec81e1084207fc1c18897113318b40238a6906da233239cc303096e12a41f884bb04e6220c1c1835908421ce444bc60f17e22c6444ac36d1cdd1ce63168a6906da1ce4582488381420bdc174824b0d8121c60ca8ba70c1e082a355c4b709520fc42e98195096211145ca863d8ebe12ec254837b0c7a) (q (ReplayFast.packedGroup 6 0x11c29b86310c5e0e1426a8b7d02d2230c7218e3502ea0c3c11383c30ae9047e5f88603181613545c28169023d180e2fa85230e463c0c1e2830e870b011c05885370c85047e46189930e3a2fec29184d10bea302a05dc62d0c5e131405d85e9178d02ee08f8421177e013c25884a90176112434080a30c06135431f83848c07028c31984b709622edc5e083850c7e134c1eb8bbb078a14dc41a43858142230c26086ab0de20e145c78bb71782005c37a4385814213445c78bc5176e2eec00b83b30a6e0f6402383310afe0e1205dc0bb178d047e08f8bc687fb0cd477e411f8c62028431684c50b4a168c1ec8421009e18bc25b84a90bd602ec13983f309520ba40a8823d05ee091c59483fd16a2047c57d43fd86ee0d1a08fc1350056041434380dc817b05ac3518e5281771314317862d1195017e1f08e5a809f047c1b588530c6618c425482e9014602ec1bb8155119e013c05e8b49181e2dac015813500be0ff43e4896d0b0215fc71280dc87fb3024293853700fa2ffc27684d3138d017e42980a30176047c1bb88cf017a2d240278b6b026a302425482e902aa18b402380b10e8a145c02f893306a60ff205ec11f01460ddc02788530176233c25482e902aa18b405e8c05167a2d7c307802b026a1f3c0be40bd823e028c1bb804f10a602ec46784a905d2055431686030c1e011c05885150a2e17d405e805f16822d8c1a9813507fa24ca301c11f01460ddc02788530176233c25482e902aa0dac319862f168a2d9c01581350df6302c2fa80b10f9a25bc293860291eb13b403e46fb90a6028c05d811f06ee233c5a2804f16ce04d425482e902aa18cc31784d10df62fec29b896e809f013c43646fb814602ec26884d510a6047c1bb88cf06d6028405e8b8517f605a44618e291c861d3476c81f503ee07745d381e3002e1bec0b840bd8176134426a8853023e0ddc467860f008e14dc28a8b7d00be05a402784c1123602f2467cb11163a2c643078047016214dc2fa8b0909a22c52440c02b1ced21b621f83568e130da4334c123021d013e25d84b1098a047c1a983690782131c25482e902aa043c027800b064e028a1fec4c7098a0bec17888cf03e60f0402883270015047e42984c7120621b405180bb06aa1c240ec88cf110212a417481510c660bec17b82f103e6012c02880990016005c126811f07fa16043078a05163a19a447a43fd89520ba40a88633170a2c645d381690cd207dc4df411f85ee0ba412683fd023d1c2605184c7097612c40ee89c10e12002a436c0a303be07841aa88cf1382131c17d82f103be21b41aa49e5802e0cc24f1c54d099d276e05089da93c307dc32549df86023aa24edc301099d226e01e889a93b30f641d945878c1e161a4ebc8970a4527560068ea893a706e40ac49d18dba0c5238dc1591cfa1c6a4e7c1690c99227e44f8e9490a7153442949c78e6213040b489c6937f26fc58c49c7970a1a145c343b79dda0edc74a49c58dc20c524e1c24b0359270617d82e9002a005c10249bf96ce0d645a249bd8c1e2b9a4ddc4c50bd526e61e286cc934f07dc0ac491b805639fa2aac6310c5e155237ac6f11e060f1437a891b06191bd61e283ac8c9b3bec18643fd87fa2bd458c823f15d50ff631683fd0dea27621fec62d0c9a0ff2323cf0b0c8d22064d386330c6218b444049b59cfa387a4d9c7111c8926c60b58e28935f3a7406649ad86a61112381c0270e0526ae01386b48aab276c4ee8555138126a65f8860f17e91cce39982de934f193431986310c5a279429289e6934b0c2c4d1cf130629268609882a50199267e235829f0261267610c853e93371054206832a932714dc44b8520931f153422083be93170cd42864989802206224c3c2170169261624583fa93070f7418c498196722cdc17f497d8c023c2c76d497b847e06424bcc3d912ef0f0c1de497587b20f0c1dc49738882220a4b8c23d1c3d25ae182800a8ca309bc328496382a2026a4adc2a304260bfa469c5f10bd6118c469495995ba2b6c17f4955878a15724a7c21f0a7d1a9e38886a692531374494494d867630824a0c5fb08a60c7249cc33b18751d5e1f08756926f0f7418b4929838e06aa493c1cf04660672492c421076124761d7891b866a0f6419849138be217a4150860a91a70a9c30548d184ca1732466c30b1e0a05c2464c3cf077d22f611f8cc2913317bc30582e10c31225e38e88c2912b390c3a848838a9a0f02055c0ab00a921c611a85768ddf1bbc185485b8dc20c62382c0170e0921061d0853e904b0e6c29f47698dc20c5a3b0c53709e51d7e2e685128eb3151426884ce8eaf08fc06e4751836e05c23a7c23f1c3d1d1e72c83b28d2b1a5416f46bb8d763b6a39fc1b70c951cee19f8c388d9b1b34260472f9cc20eba395c26104951c8611981c503391c561d180b28e27107c066470f846e0632382c3011e2d1c0e04f80408dff0cec18b46fd837a05c237dc1b103551be6155860a8d6b027c31d865f0081162e35a858a8def048c02e46cd8de20eba365c5451d111b260b486968cd314ac33440b982ba02e22d9c4050b6503ae13680ea8847189c21146c784c23b3a35ec6311d7916e631485b88b6f18a42db46158c4a18522dac6290b6917fe31385fe82e305a40b8417382d205ca054c15f0151039e0ae80e681c7057407140e582ba) (ReplayFast.packedGroup 6 0x124c24489b28ed30b2409981548e330b240aa458383ea076a099c16902d63614062816902d6361409981b103fe004c4df82f3039609bc1308d93188206bc27184e11b1a366419e81691b26365429e85370ec2200c42587190b061da24dfc2c902d200ec0b58d85026607fc4dec1dd0d6b086c14e80a2826705a40b58d8503fe004c0d581a709c6138411e80c51b1a366409981690c66349c1f286b506d626ce74a8d8e8e2f1c5c3b049a9838e137428747af8f5e00e43f1497d838a186c26181aa92df14dc307885092db3aec0d3494583ce07723eec0130f4d1f560b381610f4d00ee01d894502ce058c3108ad28077059c25e84b3005a00ec4a28369177a0d7c3c181650f2a00440b180c702ee1f5400d8aa68f4f07fc049403b805a00ec3d0c4b3097a0da201dc16702c61e9c3ee877b00761e823d3c1670f4e00fc01c87828f4f059c0b187a7007a1dd24adc00d00a922560db8159112a1a824a2c16916e124c61cd870784321502376c6e10e311af6271832e8d6b037418c86738cfa1b8a336c40d0c7f122c0584633859212240858150808b0874022463182d63bea317c0b5042e0772316c4110b9d0ed620683b507e9127e24c849d093e175c15b897c8c0709bc35e45e7855613c22cdc41f0826169a2b0c00d018d14e620f85d08a23134c72b44bf89a6061a25dc43d06ad12de0ee82c703bd12c625784ad09460014009801707f20fcc2a584a90806119423583be8953118423383be8807017402b821d01650ff6256812d079e0bfe06780c904d23a7217dc1cb048606b2023c04712b50ba6023853882a7011c20140b1808e12fa051c04705fd0286015817c808f02c4050804717660c0c2678549178a02c4050804717660c0c2678545178202840238bb3060602c4267851101462e3c0a980c506ee179c74a415385f62d445d980b10a222e3c57d802b02a62eec4a2863f02f9054e57d82e905f612a40a98bbf16a218cc31885370b6225b409a8b2885f702c45d9862f0c5a110c2b042f7884219b2178c35b04170dac1aa40b181622efa05fc27303c102c617880bf178e1bb45d98047014218cc3188b8f0416150c5e085f513621b0c74680b10a122eec29b813d8a3e14740f1813c81630cd4554816b1d0638840588bbb037624c2058c0b117820ea402380a10c6618c431784b70962142c0d883d702b20f142938a72841702fc5c7816b178e011c05086330c622f14307860307fa082a178c6ed178e2edc2a3854b178219cc5e240bf9766028c1818017001602fc17880a3002e02840ee81ab05f605e438340bf8146005c5d983030016003405f80a3002e2ecc181800b008e028431986310c5a12ec25b84b106d20d5417b85a70662065c285835085ef1bb417b8011002e011c05086330c620bec2cd831b035a14240eb40bf8146005c05f8bb30dda0c0c005854f176612ec25882fb05e20ba4008800d03e60da40ef886d050502fe051801717660c0c0058bbf03fe25bc0068bc7017e26f431f8bc70c1e2c645c281e5004e2b0c1af86b492df028c00b8bb312670c0c72349318c6618bc29b884d106924be3408968923703cc48848d5804e39fa467c9cb139a17544e448cb861a3c140b948a78b62214a1fec3fd0a11225e24082c31dc91c5e3a6871690a714dc42546c78d8e0c3a41ace830d7e1d823a3c8e301a2229a3a2c441021d1bee46a893101f224ba37ac28103bd1bb6051804713b51b1e0b48efa8d5f05ac35746a383760562343c6f107611a0651880f1124519c600680588ca7199c03d417f82fe002a30ec33302e5011e0238bb28aab3b34329425384a61a1208fc3c5061902ee00b81ac809f26cc2c340478aaa047c0f180bb177e18cc317804f0a6e011c4268e290d863a3428e813d86b6077c1ab82730842177a023c0bb177e013c29b80470c1e047c0f180a10bea146c09e8c0b09aa2e140b48e291186028c3a68e350616077419a81f513820cbc1b58ed8827b14dc02385d5098a0284318862d0b460f643a3861c809f02ec08f81e3177e131c5dd84d109a6013c2fa8b8103ca2b8c05181dd13823c5a027c0bb0162183c2588bbb09a212dc02783d709a6047c5df86330c5e19c46058b85078a05a453988c30a3204f2338cbbb09a22f0426280a10c5a18c42d183d909a618fc4dc438583ea077208fc0bb177e047c301838501762efc08f80b10bea13445e0411f823e1552321c00d0246033a2aac04f176d047e08f84c50146190c05d80a10c5a18c42d18bbf009e18cc31786710842175474a852306361b0c2aa884d1c51155631785550fca38a2338c4c5014218b431885a307b20ecc3768e590d861874291464381761314050862d0c62047c2d183d9177e013c1ad835708420d54051831b07661bb472c86c31d1a18742ef851f04e615540ef461d8bea2f0426a863f1c89155626280a10c5a18c42d28633096e12c417485370a4e2eec268851307ae2f04363861d078a155208fc0bb177e013c08f835b06ae174c08f86031352183c05086330c5e12dc25884210c86302c2fa867109a60f5c5c283c502d229cc260852701461bd44e089dc8ce318cc3178bfb0a6e147c42688968c87134426a8bfb170a05a44618e430dfa2b0a301c0470a2a02c208fc6330c62047c30780b10bea0e1426884d3170205a44618e431c6a05c4338830a870b))) (q (q (ReplayFast.packedGroup 6 0x271c3e7407982d205ac6c28d99028219cc6208d270026334404d8ea31b1a13d40cf83190dbe19e436e8e97026600040d085d900f2036400d87b48bb305a411281dd03c205ac6c28d99028219cc693801319a2026c7518d8d09ea067c18c86dd0e9a00ec09a8d550d2209f46cd85d90146183c342821d00d21e42339c16902d6361404d8ea31b1a13d40cf83190dba3a34099803b034e07840ee89bd04e609f4165827f1aaa366c30787cf0bc2363c21080f306ae126c3d9414182d236640b58d8501363a8c6c684f5033e050227ac16907ca349a0cfc16902d6361404d8ea31b1a04cc1b5834713fd05060b4816b1b0a026c7518d8d06321b7c72c81411b22067c1d7414182d205ac6c2809b1d4636346cc831909ea13746c98c41067a132436c8e350ce6050400983bd077e120c1fc84b5081e0e0c40d4673878605a46c9833d061913d636f8e590db21aac0b4816b1b0a026c7518d8d035e06a400281b104da072c1338c411b260cf427a85b11b2e03341e183d1075e36420cfc1691b32026c0b58d8507860504002819f035209b413380cc833f05a40b58d851b320f0c0a08017000a067c138826b0199067e0b4816b1b0a13746c984c9098636640cf85b110e2365a0cfc82b130a20fa0a0c09b02d205ac6c281a7035e06c40e5826f04ce130c26484e31b2615dc6208d8d1b2e0cf418c85b10dda13d204dc169007605ac6c2814103fe273401d816902d636140a081ff0026026c12284e1048627ca04dc1691b1a00ec0b58d85028204cc0ff80130f4e366404d819f035626f416280c4833f067c0ee822512da0874051409b826605a40b58d85028207fc009809b06d608f4130825f04ca06ac69384c3099213740a283e51b261b643a485b11c6a365c2bb83c30b430ce4186414182d20504693441d89ba1d621bfc1691b32366c2ec89c084eb10f4441422583c20a740ee414184ea05a420e8d8d19a204cc0b58d85007605043e183e51b3209141218225014607e40ee821d03d227a43bb428f83f2087c0ee422582d23634668836d02661efc0b48cd1051e3554112827304f60a8414e8d9b0f9a0dfc2ea87cf0aa71244304437f870a2202112c13302d21eec0ef81ef05523654649879d01f21f142a9835f0f79083e13c8224828305a420e8d8d041e05040b48cd1026a3554147c27902660896092810c841f05a44ff414182d2334409a8d5504ea10746c6823d0282083c1ef83e51b2236642a58a030781083e18c867301b505060b48cd1028209d420e8d8d047a05ac6c2803b01a6209c18c86df0e22083c0fa80690f120e74112883d0a4e210c2c682d11b32090c051821d03b9083e0b4841d1b1a0c6436e8e9704ea33445b98b6f02d6361401d80010fd601ec0fc81fd032e028c3eb825f1126083c0df87f5051e0a1c3f081d9101909d60b4841d1b1a334411e816b1b0a00ec00083d9140e0c6436e86df1d2e1d3433c85a103ea07e40fe819700fa01ec449853304220b0c3ae8d5513ce036c13a82790502028c6cd824313e109d60b48d55026605ac6c2803b04ea028c1218d990c1e0a166cd89f913dd09d60b48b7316de0a14175824b0b2e06fc3e987db04ea097435d41bf82d205ac00d825906fe06fa4f3c1691a4d1d76000816919a210746c683d9140e0c6436e8e970b4207d44f345a182d210746c683d9140e0c6436f87110b4228242458e59034a0e0c0f0839703ba0b141ab829d08420ecc6c8843f0eb928260b48cd102661efc3f4883100d21e14293834d105116861ec823d02d218342d0858d1b31281e0b4841d1b1a27fe1b68cd093e726f40d543a7874e0896112853e8cef06942458383096a0e5c25d83f0883b05a4668823d02d6361401d841d07b226cc4f98d551b1e27340fa89fd06d6349c000813501ba01f474b867693fb27f474a49f387b205a44f9842113fe0ecc502cd91140710fc6c74a018c1e16324ffc6eb0cfe05a44f989f91b3626cc0b58d85007627340fa8d8f085e27f41b583710d0a02c41f58d9893fb005c1aa86bd13f7103c17449f982d2110c6c749f382d204cc4f989ef1b3527ce0b4813313e6363c1ab846f021d27ce4d981691b1e0f6411e816902d6361401d8e9506e227341b580b103ea0fac6cc860f0d0a1634388872c93e3183c6cc49b382d2120c24589b293b704d43e2441d82d210740b58d85002e138c776837513b527be140811493d709ec0ef49db82d2363a20ec16902d6361400b84e31dda0cc41cc838113b610840b4816b1b0a005c2718eed06d60cc41cc8cd1026600ec4e681f503fa1074058842f085a118c6aa8d9b0c12349c09a88810f9a175c3e7441d82d205ac6c2801709c63bb41b5833107320cd46688001068a10746c9853b188227ac398872709da1aac03d8d950a6e1d843cbc01b0f2d27ae0b489ee93b705a40b58d85002e138c776836b06620e6419a8cd1007600044ed835706b627340fa830b0d9e199c33f807b13d602c41a28d9313df3b646ca49eb82d20d8c4f4cc93013e31024f3c07d026a349a4e6c4e3002e27324eec1dd058a098435a49db82d205ac6c2801709c63bb41988399070127360d5826103c20b144dec9bd03c1272e2478154938f183c6cd49bf892605523b4c48902a904ce4df876902d204cc0b58d8503c207f40aa49c18c1e20c24dfc169137d1da60b48769137f) (ReplayFast.packedGroup 6 0x1e543cdc4a306d116060b5827b072e36d41a9856f00f200ec0ee858106d21aec26284d50c3e17a22c0c16b1b7e12b4233846d0bd213142a685450d0a36dc6de85cd04920f1441b87fd0b0220ea3cac16b1ab20e5c6da835300f207b424d836908ce11b42f4854d0a8a36dc6de83c50f5620cc07981510f8115be0b58db50f0e13d42b78e948f0f0b5416581e08ef720c442885290fe51dc641887cf00d61e423b7c2cd1d75161e29b85868ec317b43aec5f10a8a182a3a4c5e7082213c22bdc60d108a05ac42685d50af63702396c3551d2a0cbc7768727890627ea036c06d00d61eda392c4b704091aee00781ed071e19c435d818c8e2b0a6c05146478c8e180235ec00503be07740c4818d0cf20a6c35e46ed883e3a7236fc33f189d1aee14d86ba8dbb0a0408946d983be077435ec2c70d770854051468580f2004433cc18d04ce0622020c0010082148433187248cef0cfc185467183da003c1c78267031919a644183bf081a0fe20bfc07903d605fc1c4870e8ccf1dec3c785170f15199604f836d18b1194600b86bc8aff195c0114199813e008a0bfc079033215fc26181ad098e05fa2ecc33b1bb516163f287b100721e3a2bfc07903d6134c17582ed03be0a6c0ea8533802206120ccc07909a60bac176800503d608940ef829b030a06640ea4515838e13740c48511800a06b227ec0171dd913b60f581de88230a840ef4389802201e21bfc1eb03b9067e3ef88290a2e20b20a2c71500b905060b58dc10c1e36fa06cc0d90a3214543f240d981b21f8a099c16b1b8225bc6dc41298a6e214206cc51b1099026e288807982d201e4620407d8b4a16b420885d080f305a40b58d85013601e427080d9035e06b40d885d903fa07e40fa86c119a200ec03e8129013a027c649819f06b6050418586cf0d7e19fc099805503be0a7c0a2419f82d205ac6c2809b00f213843608cd101b206bc0fa85d9035a06c403e8129013e324c04e819f0e4e04cc338419f82d205ac6c2809b00f213843608cd101b206bc0fa85d9035a06c403e8129013e324c04e81fd03f200ec355814100b207bc0a2c0a31b2a0bec3b08d92828305a40b58d85013601e427086c119a203640d781f50bb206b40d8807d0252027c0068c92826705a40b58d85013601e427080d9035e17640fe81f903ea00ec0f780a31b2a0bec76c8d928253000403d80230caa199203ec33502d205ac6c2809b00f2138406c81af03f21b04668803b06760cfc6c68d9306021af419883ef07d6122c6c8807d072e0e0405980b106c6119c27c8c931b2e027c1e2878680fb05a403c833b1b1a0cd40b58d8509c203641988d27067e364c17d83eb1d3a0fbc6c8809b035e07e401d81fd01460f642ec81f50d823344099800102820c1c1d786eb0cce01ec03e809d026a3554094809f192504a60f7812900b505063de87f901a21e5206cc1691b1e05a40b58d85002e363406c819f02820c6436c8e3518820514210835706b60a1619d830a828b026c0b4816b1b0a01e427080d90352077410d81e104e6005c6c6819f02820c6436e8e8d1a4e00243608cd1026639bc6c8854b099e05142d2860d0bc2366c348843d13b635520a2c26f09fa075a0a0c0d9013605a40b58d8500f213840d480171b1a349c01d83d907be36442a585ad0b5209bc0f082cb137903660b4816b1b0a005c6c68d2700f2138404d81fd01b20f641ef8d910a9616b41e084870c1210f46c740d982d205ac6c285d903ea310400b8d8d1a4e026c03c84e10d823344099800106321b7474b807b00fa027c09a8c931aaa19a40b484211cde281203cc13302d205ac6c28d9900f207d40ff8cd10bb2050406c80171a4e36340a281350dba35543a686850509036603c816902d636140ff8cd103fa07e46cc809b00760dfc06c84f509da0e2430784dd1b3606b40e58c41014609ec0ef81ef192602bc04f877f0b0a1e2227ac4910c310e2606c81691b32026c27684f5071216042bf87fe89eb01e41bf893102d2364c06c8d99013605ac6c285330ffe13d46c684e3066219440d6453382d236642c28679107913b606c80790bb205040b4809b100e210c06b8d268713201441f858510ad03661bf807902d205ac6c281fd03f2366404d803b091618641c4830109c60c6c0d684ed1b3603642998d93126219e42c3c80310a2160442545338396028c13d882503be142415589ba89db05a40b58d8501360dfc1c484e3035a0c6c03c81fd091618641ec85d903fe33440fa8d990002183c342881f0e621cb4276871100f6161c29981cb188200743cd867388263a72299c1691b2624c4274885087130f6403c85d902d205ac6c281ff03ea36646c6867706320e246cd437f80f217640b4816b1b0a07f40fa8d9901361fec3b8837f0ce6363427a88930632209c36e874d0a66160441580d909ba364c33cc5371b29036620880d88ce701e42ec809b0ff605a40b58d8503fa366427186bd035a3bb44d9861910621604415850704de18b22ecc16902d636140ff8cd100760dac1b68d8f1b1a005c2718eed136627f20a0c13301361ee43b7816902d6361403c81ff19a207d46cc80010f7e01f427687310a661a142c085851b361f2c3e184110cee005c27180d9835a09bc31687590b9901e604d816902d6361403c81a902823664099803b03c226f42ec82cb04fe)) (q (ReplayFast.packedGroup 6 0x1e40f5806b053e05ec0bb8401035e0024267846d0b9e150c2e8446d80f207b40f584ad083e105c09880ca8803132427085cf0b9612b420b84f10af10a7e020807900d6069c0d48005098613840c582390b9501ae02080790076134c0e384dd053e142c0a0836f00d6077404dc1e7013501ae0fc81d900d50dbe0ef81e103d6079c0fe80a2853f00ec03c8041051e134c03581eb013607840fe80a3028226741d289a8828313740e384d304d60994288818a813707ac26e81c709a6076449481a9000a0b140c5825f014501ae0e384d303ba077c28a84bf03fa097c38a404180f200ec0b58db500820d6c1aa809b00d6134c6dd835f193e03660f6836e813705ac03c8db500820d6c1ab8dbb06be327c0f6800f03be036402e84630bc6155a035c39b093501060b58db500820d54035809b073614ea04dc16b00d636e402088210a6e36ea035c16b1b6a01041aa8357090a0c0c03c803b09a601ac1bb837109b6133c04d829f068a02c4216845f08c637046dd840109fe0504411409b82d6338c0208079189e0d3404d429f82d636d4020835500d60ddc67184db06e201e4269850d039a313c059809b8f06027c64f81ed001e0162035c16b1b6a01041aa836b1b66269419d8c4e808305ac03c8db506060104035809b09221e1c30482331b720dac3068dbb0a6e14b43988f030dbe0c2a119c4d302671364759409b826605ac6da806b0f0e1834020807900763a5404d839f1b7608cc2f281df03c2078c0f581e703ea028c14f8db90a6e1484297838b8cfe1c7a119c16b1b6a01ac74a8487033f1e1c304409b80d605ac6da8e95090e11843c3809b00f104ce0b58db500d61e1c020830300f20e840998e9508c2121c04dc89d03be026c3044133833e1244304853b09a63aca035c04102d636d40358353072e08cc099816b072e067c6e08079071611b4269849b926225142a0446d82d636ec6da830300f200ec267840108ce22741b4836f83ba077c25b86ba833f136429d413382d636d41a98397046637041818dbb0716067c23381330802133c26c836f1b7110060b585430a9636f46db85f5078a20e20cfc16b1b6a0d4c1cb8233033d0e2e236874886df05ac6da8353072e08cc1b7846d1b7604a429b857a86df0e5c0cfc079113a067c0ef423380f200ec2a485e90be211b4150827f113a07741b4860b09aa1aea035c04102d636d418180791d2a118403581df03c622746dd83a3073e0e8411985490bd617cc37c852309f21b2c3918db909be3c0c6d9831386720c2a119c16b1b6a01e40ef8dbb03da327c0f381eb03c23a542308303007637042f38133046614dc6dc84f909b20a7c2848dbd099e028c2c885f504020cac416878f0cca338a14fc1cf049316fc2894233902a21442eb884c826701e40b5813280d705ac6da8e9508c201e401d806b113a0774163809b06d21aec2698707033f05ac6e08079113a0774163803b1b760da43a486bb026713542698dbd0db636e204dc16b1b6a01e4230889d03ba0b1c210803b087a0da46db86bb09aa36f41e283aa80d705ac6da8e9508c20e8c1b083a1193e36ec2ba81d900d609ec14085e30262067c04d866680d705ac6da83a10aea0b1c0ec8dbb06c2327c1d18e9508c21d240cf866700d60a0c084809b8b0a1ebc28b85250fcd01ae0b5829b053e026c3d785371b7101060b58db500f215bc0998041058e09fc164827d03ba356424d806b06a611842ba83a1113901ae0a087cf109203cc3d94041826615bc0b58db500f2077c0f082d300823a54119839710321f3c424889d01fe11bc0888d58808305ac0998db503c20804671807903be36ec0f68c9f05a6078c2b7835308c222741d183a100821dc40b58db506a6077c0a084431ab2126c292880b0f5203c43df404180821f240358828846705ac6da81df00f23a541cb889d08da17b46e08233102e175440842338bae176c423413382d601e46da813303be36ec0f5803b03ce028c0f0856f040a018411985350a6e36e4124846f08da118474a85ed0122050408880491ab1092603c81cf09a605ac0ef856f113a0e7c28685130992136c2e28db30df2313c2f5833b0282207a119c16b00f236d40ef8dbb03da327c0f081f503c636fc5c48b8d00021484020871f0e4619fc3308f030de214bc298804306160c3c309814106d60e2c20084571d2a18e4210843d0dce36dc1b78313076504ce2b7816b1b7e36d403c8133046612d41d183610742327c6dd857503b2092426a84d31b7a36e42e488a68aeb1dec295c5750fda14ac41445758a4e14943f4424982d600ec0ee8685049205fc05181fb19c6313c04f878b0f2214943c2423382d636d474a846100f200ec44e81dd0f2a05ac6da80791d2a118444e81dd1b7e13542698dbd1b760da46dc800f0b6208cc38388528467172c135826f030904ce2b7816b1b7e36d403c83970b0237043d384ad06c611bc233846d193e36ec09984d509a636f46dc85c90bea16c442a413382d636ec6e08dbf00f200ec3d581dd044a079c05181331b7a17d40a08858826701e411985750b8a14ec09947ab82d636ec01d81d90d0a09240bf80a30282267410b87e70f6600e433347a782d601e41cb889d03ba16042b78dbf0f4e134c6dd893102651e9e03c8397113a077401d87958d760da22c0c3970ade01e4140858103da) (ReplayFast.packedGroup 6 0x2de45588351172e06dc4f043519762148c0afc30313a903ee291804f1762108421e843f02be00ac58d8303097212ac25e82e70c120edc57984e301f62c5c2a583ef099e27942d184fb06a103ee0b081630002183c31180fb01ea23b21dbc2e705de0be40c7822f840a08ba0afcbb1087e013c0b3816302be0edc1a98580876f0bd40b381630c420be40e88aa116960d541ad8b4d036e2bb40b382f905ce059410281dd03ee078c45b887d003a173a0afcbb1087e2d7421e8b690a460c0c25e80010842005c271858706a614cc1db815f03be133c26882730e162d82299c01706061cda291c04f0a6612e45d8816702c612f41a48621005a15bc5818b7917ce2ac4015833b16ae14b4221805700aa2fcc1ad81e30616173c46686d1172e06c40de86c317ca148429184dd0a6a17d428684d117d515be027853309722ec40b38163097a0d24310802d087a15bc0158aef161a2a6458d833b0a5a015c02a835b03c60c2c2e788cd0da22bcc0d881bd0d862c1c290852309ba14d42fa850d09a22c4a2b7c43f087a12e40b38163097a0d240168b4b16ba2da42e48aa10a5a015c02a835b03c60c2c2e788cd0da22d340d881bd0d862d64290852309ba14d42fa850d09a22d82299cbb115fa2f2c015843f16a5013e5d8816702c6188418181610a66016c0fa81ff03c6179c21e858706b60d4c04a8015009e2e44555889516ed013e25c84bd06920bd417c81d10a7e078c000866115722b1454e856f157a18342748ab50a2613e42d78ac107ca013a330c33b0c1b000477e45e782ce058c01685e70a5a015a2f3c16702c618845bc853303fe2e5c02d81e302c20d6c1a98095002a2ac45e585d98676173e0db88cc8b970bd417782f905ce256421f8acc8b93171421f8bcb06762ac22e2cb5306762a8202dc16702c2058c02a805b000a0d4c04a45bf844e031a2c3c16702c616022c2c4bd09660d922c0c00d00ad15ee54e81b7164515d60b3816303b20154569456f8002155e2fa89d68a67059c0b0816301260264002835300ad14be0878b1e8a5b0034569452b81c60b7414b451180362a5227fc3c3019513b60b081651256034445c403582ce05944bf88bf00362212019c16702c600cc01a886889d30cfc19c8aaa897f098c0d6449b84ce097c0d6449583d61c3a1fdc87701a2217a1e5c36d06720c52072c25d081603941e580a687ef0fec25283f680d301a415f81468923098410a819703a9122e12e85b488db12540aa4415884a0ec214fc3031e2d069620a840d0661068e2d685a507d617420d0ce63061905fe1bb835482bf138c00b86511dda103c1a8412989c23aca011c655004501e61ef83ae80eb12141c1406d82460432035c1ad059a097c0234041808201e401d806b00da0a7c0fc81ff02fe077c1b781ed0a7a02bc0af8017034604a41a5807504e20684236809f034901d603c8041053e07e40ff817f00da077c0f6815f002e01ac29e80af034601d4094c34b0251068e020829f02be068c00b81f903fe01ac29e81f50002308462f8c6118b230c429b836d1126200c29880d711ea1cc2236cca90a6e32aa0d0c1a119e906963bc878d0f0213ac2ec407580f2010414f81ff00da077c0f681f5000201d429b8cf7195631846ee809f06da0cf40d2807a80eb010414f81f903fe01e403681df03da05fc05781f500d600046548cf518be376c04f807506da01ec19a81a59d2e27420afc0791266057a0c1c1ed03bd057e6f48041053e07e401d81fd00f201b427680a3034a005c0af846d0602060c005446d80f2010414f81f9007607f403684ed0803186c05142af86a20cc20bfc041053e07f40fc8079007607140cb817f01450696020829f03fe0e240d2806b03f214f41578828871333c415cc36d1bad0abe29b8de6853f01b40f04207878603320dfc46309e101b60208079007601b40fc81fd03b2057c051817f0536065c299415b801e056a0afc079008207141c4815b84620612036c06b008201e403682f3038a07740f6815f000a004c00b80af02b632a467a81bf04d2098c0c584c3035106fe62f804100f207141a5807482b70bcc057807900821c840e2806b0a7a056c0d4826504c6090c103829f0a6e0d2c0df8caa82b701e40ad8040853f1e2c3cb87d8840f318463288a718c506fe0948075034314dc67b415f80f201044be806c82b7130c30d41298f161f6400f881c80eb027c3b9878100421de2036c1dd00d6010403c803b03d6079c0f680a3055e0b1413f82c904fa0b2c751829f00ea069c0d4801309c202bc29e812900da057c1c184a3094a122c27881311d3a0d3c0ad415f80da01040d484e1034e004c75184af094e12d41cc84f102623a741fc815b82b6057c0d0862b042206fc20080690f721ed43e6879d0f8613ac14c82b8837f057c3f787d10f461e4c14c81be83431fb403487c880eb01e4020817900ea132c0d0800a825333d467b858719f501d603c8041007607ac0f380a3058a3a8c16582c903da01ac36080af040e12d42528541070604a4036c0750f7e01b43bb407588da1df403a878488db01a403687e8825333d467b852b0251081e01d807903d6079c05181ed02f205dc13e8e9d040d10063c687cb100a1e6403480d11985081e066899f018d056e3c5877d0efe1dd43c0878f0f1a1e24103815b053213a415c429f8082))))) (q (q (q (ReplayFast.packedGroup 6 0x149427385b70eaa095c104c209042223dc4a7891e8a4b029c6038163097a0be429645118be6058c0e080a7097a0be428885ed180e1494296c54117fa149e29b891e8a4b029c0b1816710d62b1400e801b1232141c47945118be612e425582f505ce144430385cd0a8a17ba288c5f302c2058c47281c1014e163c2ca890101a217bc5a340a789560b9c2e98609014d140e0b08163129203cc487431b82c2058c288429382c2058c0b288a501e622b2120c0f108ba25a20e0c16102c6059445a80f11151038625e82f90a061502053c4b305de174c278816102c60124299852d121628c422e8299128e12041618165118a059c44686250956055c25e82f90a7e28b42938211072a14944678a2103820dec1c0806104821a3431c831d0c9e1a4c05380e1028d09061ff8409144e0c6c50d41c189660bbc2e984f10a6614b425e82f90a7e28b42928167111a0844293860f02c2251c0b1890b1462117414c848105860594462862502ae0b9c2b785510b0e08140c781c1131a065c4fa80d104a20a4c35b82408383084400d825904ae07043b285370c09161e0b3888d097a0be429f8a2d0422058c4858299102605944628161128e00ec0ab80610a4607fc2ba85870a6e19bc73e8e1f173613e45d2456f89660bbc2e984f10a6614b45108167111a12f417c853f145a08440b0894702c6242c518829909020b0c0b288c50c4a00ec25581570ade0e0c03081ff0aea161c2fa866f136a2e8a2c3cbd1173e1d6c0698b3a8aeb03441288695028d15be1bb856f0bea2c3409a8b3a8adf2c4c09a8b3e8a6705840b185db0bae24ba296c16102c61754288c91b129513a60d280b085ef1b3c3698e2b1cb20c5417b83b089530b5410284e10c310fc610981f2855f036c15743b789060fca081c68902050e662328130843b087405a435188320f5a0b7c02b0005036e19883991dd901ce1ab83971d2901c619f81bd0dfa13cc35f869880cf0c0c4814063840207ec051405b894a129c776816f0659013e1cb854d09521534441866d077d00ce170827f0f0e1d82010ce290e9a3b62000cbb10842013c00083530042016c1b5803280b70dac0b381631cde0f7c02d80571595016e18884b9097a0d2454e833b00e500ce73783df062212e425e8349153a0cec0194021975a00041a9817f0b0e15d2000c00102ce058404a80130a460d541ad804f02c6019c06d80210c42016c0f184e906161b3c715831707be2c942bd856e8043036c03384b9009e0ea400085230956059c0b0809507e60be403182f50026075425e834f0a660d440108aa500e22c921a8caa1163e01c619e83df00e10086000806302ce058404a80130a46036c03384b9009e0ea425583f305f20bd40ea8005013207d425e834f02c60b9c2108443021a182412381d90042169c2e885430b5a130c0c483510af6192a1a8c3df00e20cf455340db8002148c5d6407182ce058c0b28891118e245c4ca802f0a21019e0318bb880030d541ad806300022c1c0138adf00e2019c18740bf83ea02fa038c6d31cb2013c21083b100cf0f0c0b1816500cb003406440018aea0d541ad816702c618840008aef00ca019c46681bd1531019e19f8a9880cb059c0b181e312b500061aa835b0002019477e833f157101960328063097a0be42a080011c521d340b381610a6e3b64038806710f501ce019852c80c701cc027842100c62c9c1f083b30de2000426040638752036c58b84b909560bd40b3816105ce05941fa824b16860d4403183b700ce0fec06a885c80c7059c0b0816500c6035c1fd43b782c2059445880d512ad0d460b3816106a2221c031893e86a3059c0b0806700e221ba06dc3a9097212ac17a816702c212f417381650a4602541f8834917aa2b0400985c9067609345a189f712a203444634021876e172417382f5049a0ea425c84ab07e2036c1d986eb1c5638840108ba515ca2d0c1a88e1e8043059c0b283170b962a7400f802110bd172e0b3874f15a22a941a8801f11110ede17382f5049a0ea425c84ab07e2059c0b18ad717aa2cac5c883e1047e0eda06dc3a9097212ac1f880db17aa2cac5c883e10c92056206dc2e705ea09340b385c907661bac71586751c4205645688b25154a0d4418b8889003a036a2e4c3dd07be2d0a2dfc53f0a2501ce18184f909b201cc26784d3009e0ea42c0c4b909660f5c17a816305de05942c040738842013c25984ab075215242248073075212e4259816702c60f5c17782f502ca18842c0c23b019515be4668b2280e701cc291857480e7058403983470ae90d460b3816102c605942b74073975a2e2c2a483510ae901960b3816100de01cc03288748aeb2b4c0138af886a30ea425c84ab02ce05840b18165013202540fa8005021a0fcc139857506a20f7c1d986eb1c42387c2b7c747005e0fea1a8c001168e2cfc3858b3a809f2ec402783510f420d521a8cbb106a2148c027800106d615bc56b8a95067619122b7cbb106a600a45d883510a4612e425e83490b9200ca1a8cbb10ade00a401383508adf013c5d88ac70056172a019c16702c600cc447802f122914ce0148ad115ae2b7c25c82f502c2058c25e82f9152a07541a781bb067a23c4077892a8a47059c0b0801506ee02521dbc889005e23fa1a8cb03087e2bb207dc16302ca16fa027c04f02ce058c31080fb1606) (q (ReplayFast.packedGroup 6 0x1a40248625015211dc14980a702ae0c6c2f68453180e14dc5fe80b90a060974205831d0e0217ec3a985b88173059c0b18867158a007400d89050a0e23ba034c163014a03cc25e82f900d214fc4864069814a03cc0b180e511f202a40b3886708ee0a4c25582ef09660b9c30c860901c215f42a485030816038c22989110c16154405c848b0b3a167c3a5890911fa1a4c06b806881cb02a4052847701e60a4c255816305de12cc17c82e70c3218242be854901c2140c20580e308a6244430585510172122c2ce84a90b3e1d2c484806111fa1a4c06b814681c70294149840b04ba059c0b180f310ce0e54315847702ae0bbc25987010ea616d42a8860b0bdd038625582e70c32059c0b180f310ce0e54108862b08ee0a4c17a815705de12cc17c82b3048223f448480d104a22cec1ff8537130216ec3058b3f12820c6a05cc1630f4a0bbc259845308a22444483855f0c1502a60b38163014a03cc43387a50526058416d82c3027604dc15f82bb009223e447e852d05662434281839501ca006c0cb88ee814b039c25e82f901e2059407388c5015228bc205825d01ea204c0b1890b02ce22340b0894705ea055c17784b305f208441ca80b90d0213c4305854501c202941488295023227b44db847f0ada006c4c681770c6e3ab40eb40e1902605944628167111a05844a38163058604ec09b82bf0576012407289c913ea128400d849113190296070839504220c7416f811b08aa2184052813501c5038610880e081730844205825d053202e4070c13f027214aa05cc29908ba0e54108840b04ba0c7409b80b8815303d40738165118a058c4858167111a05844a380a709720bd40ab82ef09660704054825904a209544c689f513da03841598a2d00920e5424081210c16173430186810afa286c22e8409112d04860b288c502c6242c0b0894702ae15442b48565144a1a0422b84050c8d03d607384bd05f218ac078c53f145902a6073820d038203c40b288c502c6242c0b3888d02c2251c05384b905ea055c17784b305f20b7c76d829708aa21840908f0b0642286c0cd898d003616cc51280f50c16174434084e70a02117421181c3145a05b41ca8517015226dc01681f28337039c10681c101e2059c44680a701c2066c1ca8a2c841b05844a3816305860aec02482b313e907060b180e7121605844a382ef09660a4414c89ed070e1a020cdc165118a058c4858167111a05844a384b902ae0b7c76d88611e16048450d860301ea289422b84050b0e0c72090c861081213fa07ac5510ac61a0422e860081e3059c446820d042226340708a2c81cf029c0b3816102ae058c0e0819b01e20a2c43c80e7092e127424c840507fe1024205895d12c2254c4b380f504820124090825b04ae0834108892d0a0a259212dc4b902c2096412a892d127615a4301412189720bd40b0876d0eca18542be85cd0aa2158c090424189560b9c2c9861881eb05840b182b1056e250c159804881cf05840cd80f102ce21e414581c102ae058c07a892d0036083412c8241009214b44b2862b072a0a2415889430566259c275847f04b2083400d816102c60bbc17c802d00721bec07381f30d0605b41c8825a851309641444241838209640b3816101e221e414581570c4a0adc14440f582c2066c078816710f20704053815702c60bbc25982b501ea0b64128825d04aa250c4b3893b01c225941ca82b300920b742be859712c211e430a876b0e0209041c3c5650c150b760b0816301e20acc024816710f20e5414584b902ae116c468824112d217b42a88c0d0c021d8c3098700856712ac17385950c3103d60cd80f102c21f1c0b180f505660ac415b8935128601240cbc19703a712ac17382dc832f065c25582f505de12cc17c82e709e2182c25081d30c32167c36542dd8c3215bc30440f5833603c40b3816110f212f417c80f5042214fc4b241218c0225a207ac19b01e205840e0816710f2055c15a828b052e0b7416f84ff070e03d401d81210ddd141625e82f90a0a150227fc01d01cd0ad60b0862b0c52259407089668413058c0b284fe8337058c17784b302ca0824491860b033615942b180ca8513006c1068732833712cc17781630412248c278860b0a8a058447282b50f5a070425e82f9124214442a0891f0a4e14cc144828711ee23ec2b684cf033623cc2758bb883370bd417c817703a6066c0f0453382c6059c43582110816097431485510956055c17382570eaa14ca293c1630412248c25982ef0a4b1d74278451182c612cc17784f10c1615143d685f1094312ac17384f90c3108260b0816311ca0ad40b3886b038212f414685111242097420585250942139c10485f30bda102c12e86270956055c17382570eaa149a250c5f304ba102c29285ed0c4e058c0b3886b0956055c25e82f905ce150448f821104ae0b7c3aa88610942149e29385b689431d942f985ed014e12842ff85b1180615be2a485ee8943058c17c84bd0a82247c3aa816710d60e54205825d0c4e058447281570ade12842c3c13901c515be20584ab05ce17e4299c48b0a4f15f430c452582c6058405384ab097a0be41738c070a4a181c024853309ce1504293453382c2058c47284810c4e059c43581570a5a247c108839504ae0c743aa85f90b7114b625e82f90a7d1496313816302ce21ac0ab84bd0afa) (ReplayFast.packedGroup 6 0x2c2c66281690d8e230c2608e431c6a1ab40e98173061a156c2ae83e507b60f8c0da83370b6e11642aa42fb99da0a6467540a999b6333c0b58aef19ba013c67085f5015108a61ff815304520bde66a8d11044e0ace14c8d0e8453054c11382290566346414c8d1a8453335c66982fb199d054e114815305ed0176096805c84131b8c18b415384120f0c26384c507fe0ef41df834113aa0ec424184d719e2104c058815307f11016006812b03de01521ffccf3078a33e20e4c2e505e607244e143fd86ca100a1dac05d074601521cdc2c501450a261b0828885ef08a426389d505ed06b617082ed05d6092c0eb81ac85ef010417b42499d2a01cc31f415388260d841aa80eb02a60e6c1248e9c829f12240a7415585a605521d8c00d079e04b406743ad82ca058c0634395842e02ca1c8c8250a250e3616a860887170cec614435d802e131c78b425184a20ec216ece3501e90b5e26284c30b521694209848d07e508a611482d719e10b6666e83c519ad0b5e10483c319a20b7416c84c7098a00341de80cf00160fb41f3812d064e0b5c05842d9878613141de81690786082426086e1098a0efc213843305b202c41b0835d06a90b661f482d886bb0f641b5831919dd0b76668816905ba0d741becc2d04ab05a4337869f04a90d761e28cf285bb08241e184c519da0f14674800d077a0d0406783bf07b2104c096843301620d841aa836b06e238bc6724229845233c212ac1b70ea20ad4325422984aa33441be84c50d8e0d6c1ab8355084e10cc1b8822916260b72114cce306fa26c474686c706b60d541b883570866109c21084bb09ae139c67b86c702d21304781830d071a391436284c505320d74114838b0bea17742ac86250c1e184420385b715ee15521c5cb1b05b90e1e19d8c2c86fb05a417bc4c11e060c344a68cee85bb02c41f382dc84ab33c417b837d19e605ac12a438587ae1064063437d85ee05ac66b832189823c0c72e831b88420d5c1ad830e85f705ac66083df0d990bde6678ce7056633a216fc45f08ce0d5a16ec3cd07790b6e1be83ac85b30fe4209834085af0d841aa42c386320afe1b5889e856f06dc3a88159056b078c1c242b382d20952027c43d0976013c74a41d38dc23c0c0e9429982d2391433786c70d8a1a7c2ae851b02e90a5e6848d050bea15743a0873d0e863c0c3618e8d0d3e0c3c09e851902e90a560ef8293896e0a0a148c33b036e232a146c2f706190a2e0f789ea85130d8c058425d842e015212dc99b07ad09660638ea1019d095e379841484ab3974363825188420d6c1ab420d87be0ebc37586e91c5638d40e9c30f05e20c620aec15d0ae9068e26f81a28387005433441c1801a0ff20cdc1691cfd065e0fe896c832b08743174157939a3a8a0a3c1f91289041e00981068287003437b413f89060ed209dc4d905f504e62698514826f134c4d440eb82ca03aa090c4e309f9046e16b846c8233138c4f240ff84e214e207cc35b06a903de1e2893707ba1cba07ac33f061903ce25a836881e30aac073c46909e103961b681f70eb5038e22784a3089903861f28316817314dc59d40a991861ab42ae40a789c2133a052c5ef0bda152427a40698a960fbc1e04049832a155a01dc16102c604440248b5502c2058c088804916ba00ec17784b31d2a07840ef836b06ae07d40f1835b00d2182c5b080a5014e15242ab8b68814f05840b18111009200ec25582ef09660b9c5b2861904a61d845b440a582c2058c088804916ba17bc5b4803b0aad01a65ae835b03be078c0f081f506d60c0c25584bd00d22d340ff838309c6029426784d116b214dc76c838b0a41029601d85450a862da41298b6480d312f417c835b03c2077c25982e7031e0814291889d03c62d2c55085c50b9d01260b08163014a01a407f80f90a5a239c3cf8165114212ac17380b901c2012430c859d09f2167c47188d901aa2cec29b8b36809303842a880b90152058c052806901fe059c0b080f910c614b44738395042218ac0b288a1014e00ec0ab82ef096601243b082b709e2301c475853708a60a343008bfd0ec61d9426e84db0e02095c5d48bd907fe102412c82510285038605c84c90152058c052806901fe059c0b080f910c614b44738395042218ac0b288a1014e12e417a82ef0966182c07088eb0bde0124229828d180e0adc29b80e317fa102c26c85cd11d102e60548163014a01a407f816702c203e4431852d11ce0e54108862b0f3e059445080a709720bd417784b30172182c4758453051a038402485ed056e301c29b8bfd01c60ffc204840b11c6237447485cd09f6164426740e382c205940b188a10972055c31c831d0ece094412e861511b223a42be88d081c312cc177860b03a502e60548163014a01a407f816702c203e4431852d11ce0e54108862b02ca228405381570aa202e44758453051a18043b18701080a0ffc20588e111c623a42b4824111ae012412a849e8173058c052806901fe058407c879f05de12cc2788545017215b426740b9814a01a407f80f902c605843cf81650abe032a054c0a500d203fc0b1816101f21e7c0b284ab05de12cc173847308ea238c02486190c1216642ce84cf0bde182c2b5856d019501a6052816102c601a446d80f7007605f2034c06909660bbc292816702c6029407988670a5a24341ca821102c2))) (q (ReplayFast.packedGroup 6 0x80c4de42518de61b5c1284451802a1142250c0171c8d127e24f84a085831b84105416b82d60b02250ce2b1c420c54250815886830ce419b86310dc20d0227dc16b02f913d62d7850e8407091410181ae80df19f473e806e8447143c111853e80d7137403540a78a86029a275c6c1020e1dbc39542b59cfa0ad2273c4251c0903f607e8e7e8963009c65244a984f2077a250c1b1131503f61f0867b0de203f224fc5350a61100624a8400889f0f14227449d83620e3a15ac1b905691266246860881fb03f43ab4105805604d408285fc85a30b442d1406f8eae1d3c0378002892f39143888a00825f068409782df01950b7616e88c288fb332c23e8d6a892307b4115448b8b760634244c57701e303c42b94481868614fa0edc0a300c6062613e81da80d724a40e3818b00d6062223fc2cb0c31036606c81ed057909ae2bc857104d618b2050c16b01410ee616f83b888fb07dc3a74423884613542698e0e88f3078c37a4477867e1bba23acddf09a2376a239c169014111b6221835688bb05a40be445b805231ea22cc35f004e1c3222bc5371a05115615585ea88a7051421b842d043104163458104828b3a540a2835688a30ddc291872c889f2474186444d87c21b32225cf030de20946128830e86a73a541a9835481fb03f41d944239b4213446d242d18b520b442a9435386a61944393812086630d141f58330882707944d5440b84ca1742204c27f03c1053e2628912829b053c0a6811b0be10a3e147853c880f0ce405443ff997e00a46bf43e38056323a1edc49302a10f261e28078878f0d7c732428d86720f14146429989aa131422186f505020d5c0f58298843f087c2a043b58e1a000c1ad86f3124a0d5a189c35f06250ec61e285a0875700a473f439183aa06121c5c1f706b10e1e29b81bb0e3613ca1aec4431d290d3677d831286330cec18c420b86b6082c18a4341862a0bc4189433783721a7435482b582e20ad44e942bf87be1b8437882bf05210c8e2fa89548487090c0d743218dc61bcc161431d8faa130c0ff86c1020e27740624153878a054a18cc9a305090bee6c981bb1b090bde0ff81dc85b30cfc0de88cc81670f1405942a386760c5214cc61f0bdd0a461ef831883830b4c0a841539d2a0d54210835b075502ce1868f1301530f7c18b406583d2077a024c04906ba01240a982d9015213141e18065077a33540b483e707da135c11384c7001a070478b82a3052202c4191823b05e6099c135851301660e8402c81e30d2d097609180c880cb13141de83e707da0efc21381d30432058c0324219851202c41b883548153089c0548cd519ce344414c8c2b036e05cc34c8e210322086411f8cc484330b6426280a919aa344c1f783bd09ae0034061821903d209740ee4219844e04f40f1863702ea1a7419b8f030b5e0c3c0598e9281530b6411380a905f6089c0b484d71186390c71a834d02ea05cc18685af03c606c419a851303ba086418e42d9844e0c8416c82f702d2230c7218173036e0e1a190c321044e344466a816919ce0a6461581b70c390c861a0838705ee09541904387984e0f14616434d9c861ab40b9855b036e30b21a0c32109ae089c1a082e305e6099c135831d0dae1a7c0ba81e30cd50d06006829104750c866678cd705b205ac19043378d361b142ad8d1081670d3405983430a250cce257846708050c76187830d06b60cd41c88354854712cc15142f799da0f14674414586ea0a2209ec14500a901260a9813d00910a9611d82a50191074e1348672827b135c09e84c503a60f0c1de83bf0906089c26384c3001a3c5c258829105ee33540b4823b05e6072c134826b04be0324091844b066605d40f181df0bca16941fc84b5081e16fa17bc00d052213141de83bf0906130c21f843d04760b8c134826b04be182414180c90b4a077c1fc8053096a0e0c1aa42bd82c6059c02a42b386720e2a0e9c1d31a22074c11382b319a90a8e25e816307f90a4615282a3076a0af20e9c13d044e0a4417b8d0715fa074a17bc29102d20c7417b8c2c863b0a440b48227053230ac17bc33b0c990af617682a5054602cc02a4291827a089c66e8aef19b6013c67085f50aba08a6356820d8082230a09ec3ff027906d61aa8485089104f609e82f6836712bc1c1413d827a346c6838cc700f21ba471a8387061904f6113813d19a60a64682413d844e04f414c8d19041a33120d0c2a30536077a09eccd71982307c03c833b034101260a98229027a012467f80491a220af40248cd5036605ac11388c31c8605d40f181dd096e0a2c11d82f3040906ce1e483c702d613141e183bf08420ef41ec82271186391433784c11c861acc73e86e102ea05cc18b81e3036606d419b8290860f0e8c1b242918632077c0ee827303ea387c1488d14857b339c024c4c507860ef41ec83bf084210f402483c3044e13141df843f087a05a44618e43052f05d40f181df096e0a6c14142918bc2177c2fa862508fa0af42fb8b0b063901266678cdd19a6338466d816b0bea391426086b30dc2177c18b8273060e012209ec153045204f46698d0719fe2bf411381d3809e0a5a09ec153027a33541138d1119ce0a4414c8c2a827b08a40a98227015205a417d81d3162634740278d210d8e230c7228e430e3a1acc0ba85190a3604f20e9c153044e135c2738299161e) (q (ReplayFast.packedGroup 6 0x15ca01cc16702c2058c01e88df007221ca01ec16702c2058c01f803d10c500be0178ad881a30d7c5ee403b805205f200fc13502061442000c03b0002007c5d8400180760824223800108422ed42b480d5006a12e40b1816501ae0ed41ec83df07c20f0c5d68bc30192137c27c8005055d00ee17382ef0506041401d4035805e2b2c01a816102c600bc56580d1000200a429740d181a22ba406981f503ba078c0178acb0a6a2a72077c36906a9034e0688ae90a223a5c597802f159612f4259836906aa0dac2d58a9c805f00340b38163005d03460b381610fba13ec59240b98d3e130201ac35f167500be02b80510579007e21f8208803b009c1af8532801300242918bb080370c6419b4009954e059c0b087dd05ea0bbc25e82f905ce2eb400f8035164a00240ea8981067a06ec2a080b9132d00260b381610fba00d45928a8f0012007400f8bad154e018417a82ef097a12cc17c8165005e08cc27c857b03a22cfc305833b167621fc45c892b12fe26642fd80ef0a7e006c4cb847b0422057201acbad154e0cec01a4009860600241bd4035803e2eb4553816702c21f7417a82e7029e00d412380d08037059c0b28891118e006c4ca4035803e12e425582f502c2058c17383d907e61d1412382f505f207540b38163006a13b429c862101a606ec5dc40d3969a2b4401480d2829f007c01780d101df0bd400e84ab09720fcc182823309f20be40b381610fba074426c850707b2007c5d684bd096614fc18b85130dc609040a78001000500be0b381610fba0bd41738246803f12e425e8348803b2a9c5d6816702c21f7425c84ab07f200743548b27003e15b45c5401f964e059c0b087dd05ea0b9c1268bc302ce05941f2888911822e2c00d8190803b059c0b087dd154e1b840e1856f062e2c9c17a816702c2058c17c816507f61d1c00e801f116622ec0e883190c42000401780ef04122b322b7cb2707ca2f0a0e1c6e102ce05843ee82f505ce09340e1816702ca2224460801d062d070e370816702c21f7417a82e7049a12ac0b1856f0e8a15f42bc831506d602540e18001063115be2e4856f166515f658f83e516c915e60b0816302ca15e445188ab01de0c622bcc16702c2058c00e831910ca03bc437444786060c142b4844686f712ac0b38161097a0dec04a4447895612cc1818305088d15d671081928a7315d429c8b9a8aeb06dc0dd8b7a869f38ac1ac40d781ae0eca01ac4b905ea12f417c834f03aa00d2104c16102c6043a03dc07b0d4a056206bc0030de5035625c84b307ae058c0b280c900221602069c003041103460b0816501a222fc45780d7118d034606889f701a624f2068c0d501a225422b9caff155e14d456c456f87be0f945f7456d847e2f0a2b5c711075915a6255816102c612cc087810d05021112020c04111a9159e02089b8876b01041da406f808201ba24bc041092d03f602080fc875701041d54477808211da16ec04105b90f1e02083c6889b010422645658082399a02fc04100bd11660208458869b01041a6416f808205ba2abc0410aad05f6020817c8ac7010472e4021808200822afc0411069094e02082528ab301044c945558082188a0c9c041032514f602086348a23010431d44c1808219ba1d6c0411c890e2e02084c086b3010474140038082000a194c04106b10c7e02086e48203010408040e5847e0f940724319808239fa028c58500a20416020800102f903ee020810480a301040b08163021e12f4259889d03c60d6c29e805106320c7c5518a99154200ac07d8e30863f0d6c0b08163021e0c6474a803b05de12f417c82e70aaa14fc14182f905ea0c0c005801703a20c9c194831f06d60d6c1738275048e0e2c28885490b52156426b85670759156618184f90b010e2e17a82e7048e12e45c5838b0eb21d7a1c5c0410ab20cfc5838b3707162d622aac4ab097a0e0a18cce9506d6059c0b085230fba2a9c2aa83188ab3173c01a8b23047e2e0a18cc319172115562aa831916ed15562e7833b175914f625e84b3113a0bbc17c81f28a7306f40dd8b6c8a6b01044d5451185de0b9c29a8511050514d625584bd06520e0a299c0410ddd14c6020870c8a5b09bc295c21b03a9093e20b87128443088405a417b82ee05ec2bc422d849e08b2273cd6f09ce37fa238c4710c15149e12382030495149630485a2851309f40f0405d857a02c4144805c8737097c1cd45058cb23c0c0128505061913a606380cd08d604c2207c4db099d012e025821c87b713a41c1424985be0922071c3db01c50fde44e8354865f0fdc1fa840f065d0f6e224846106a9024e04983db012d069e00981a68a4311bc098408380ae0e7404184028a3713241ab83bf0782119c124c40d0491146638985768a2f117c1e8844884a30f14128419d8472067228ac37706b9112e1e2844a882701cc15dc46f06d105a60b4841282bb0aec0ae41c989ba07220e1c54d038514461818eb2892b004424a4507860a278a198c4db066108661818e36828b086421c8144847709a411d4219828a10bc10c450581be081a281c30300151406009800b09ff132c0834243860238da083c6c1020e031410182c50e55080e270801303fe1f54121820281b3003c06c43a5874a253a18ec01306390bc6178830a80d7134c035441d8606107227ece9d095a04c2101c10703fe) (ReplayFast.packedGroup 6 0x6a15bc4c10d3e39f415b434f869e0a8a2d9c3df0a45162e2c583588b630cd408f42b7856e30da243c4870815127e1ac867f093d13d60d884f482e70cfc0b981bd044e14122d6c23f1a4909de1ee86fe817302e413b45a3836e1aba2b8c35f007113be1af855881eb03d439a86a280d7005c008806a89c3152c2704387867e0e1a1dfc2f10715007619c801c85830e5c27740018a960efc00082c084530f14114440b8b46102c2d6408981120d521f4c2ed04090a862a583e908660efa073c2a101cd0de61b983788a5f37bc2fa8de8854f132429782a70ae116ae23084670775169600a832c872b0e8c1ca44f19a3214dc68b42a7854e13c22a0c4df0a96150416845798c1e15e22d0c00f0a05167e0f187028b3b209442083548b3311bc1fd45979aa2353c2fa8d528b2b386c70a85f51c2d11fe489847f1131164e69c8cef026a357a2c7c00d04850fc61f881e08b1b025405a898705ca258a2c4c4db0eb110b61aa842d06ad161e2a68429119116161f7847e8b0305fc23080b687830e2c1b689c4870b1a44107838482cf138c1de816707811386270806907de059c1de4161887e05822bec42f1d2915ee09582928a7310cc29c4579847e1d3c353858c861700d418544f3837613ca03dc027013e01ea177cd4d078a3522126c21b05dd011e0fd8201008e09340ef4573805631d20b3c01702cd11361e2844c8adf027426040dd826a0372190c3dd06410c2634e86a9056d082e3708f0304160c22155c2ab07e1012e0ee804b0131066619f81988ad7368c2698e0c897f16c42b5858886f30de401f447184da12fa156c2ad08e10ad61b581f50041027634f82b480ef027403b456d83f204f22b4ce95068e18cc06245098376269a111c2230a11074e0e980ce8a73109c01f451983c20a2c031416788be06940b340bb838e02ea259c33902c625e418b4173837a05ca231c4630c15007e015801e89030f4c28c40c18882030223dc1eb08f5034617980d084130cfc1044167802e059a0a7c011029d0a1e29c828680ab003402a42fb8a9a0bea158c54b09650a1e2308480829f051c0a7427783ca1d4210bc2170e4908b614382b1045a1ac435c827683ab07542b48dc907be37422b4c3e107ca370a2b0c23f1bf9123616a82c70bd511fe246847e886f10dc74a4529909e20bc29487f0885b12142168371007d156e26f83ef065510d621a803e83a7074c1de43b989be152c1f7827505a2150421383b88a830dd41b8803f082e0fa2227cf030de2113a160c54b0781081e19c834d05820e2a0e1c2391c99070619e81c281bf0bac0f7831480ab048c02a40258caa390c71a802501be081a04ac0950382025a060c30501820a04348800b022a022c29fc2d3139514e625284ad1359076e0de81da81c30d3c070436780a210dc1b343f3894e12d41f9452d83ee008224cc239045606742968576859716a42d282cb093114ce09185608a5f130c26485768a470e2c1b6885a8a3710842b143db898a0ce41ed888a8a0f0dcc1aa44fb892602440aa448f891e1c621a9c35306a913be233803e81130e7404444ed88d60f5a26cc0ff05ad0b3e16282cf021912f619c81c289430c0425044b9867224da06ec23f01b912ce00284ab89be0fbc1e083bd1dda036c242845f034a00fa0aec29b02b912062428397007d11ee0f387870079106e20d85cc88a7136c28784810a15103e180840e817f0b140c6818b04c202fa1f4c54b077e0ef421383e9007d111e2498066850b0d7c142408981120e52215c011092a062c0c6821b00790676008819c842b131c0ef81dd031a19e410a824c883f186c24a8248824b049412c441186be0d32200c401067224e2200c73b1ae10a9615280cc87f7043c38c811287f30d0c19543db87b225dc18640c1931e110414080c102250c560ef81dd04fa09e41c242f18dc23c0c1788314876b110c36e439b86720cfc6344353800a0d4a1b7c4c5087e0dbc1e0438583f200f21bdc42b119108a6114855a8193268406441d383a603221b7c4c5087e00041df43538246020a17dc43d077d074613681d085f312141c042bd857a13ba17ac305000e0e1406742ef84de00f2174c3f10d210a7614e82e784fe00f215ec2ab08210a4613886ec80970e8c0254267883e09c42e6424d85360b1c01e4207800a05cc1868227040d03460f380d1030902961ae844305020292124c147007a09f40694241873a088203dc36d03ee01ea108c2fb036e06f46dc4209867231620edc1b9067231420eacd2d1a6a0f7469841c3869e0c5202dc48500b5059e271812101b6121401f40dd9c3e264406e416585d6099c274416386720c22000c00104910586000851a82bb00041cd415780020f6a0a2c0010289053e000840080d7000403541058002076a081c00106a503560008452809f000402740d380020dba031c00100c5026e000809a81a3000436c40bf80021ad2058c0010d79028e000872c80bb00040ab40478002011a028c00105d100fe00080b0807b00040514039861e00d671a820c805b0fbc4b94009869e0a42000c0090002014425c84ab097a12cc0168368805f0ce4299402d801a0172004c58500030004016846d06ae0d54004842106d62be401a8b4f01f602fc194402d800205840b1802d0e8a15a2016cb55000200bc004802d006a2bfc09a803901a2)))) (q (q (ReplayFast.packedGroup 6 0x35aa0abcdc11ada01de271800500ee028a09fc01f07160c0418c80051e2e12c2038c43f10da040c039837500e103d627180dd80ba028c0fa836b04a501c61fd846f02ae019601f83e70775007e0388065003e33446718cc301930e040288cfa803f01c4032801f1b0a349c034c05107e2366200fc07100ca007c06e806901420324692406987e207dc08880c91ad6137c1f7854b00d20ef421383c3186e150407a855b133635941a18538822300ac2c2805118c903ee2348d5881bb11a46ac80c98a0621b41ad843f1d2a0c9c19683ba80a3137c1f7854b00d20ee41de843306aa0cac4cd8050804b06f419f80248183106c285407180e2019203bc05d06d6092a038c0170a0501966c789df1b6a33c40fb8db50e7e316a00fc01f05f60f4413a401f803e363c0388db4803f007c060854d02ce0fb41f384e10b0e0194064813f07a211fa032c01709c600b62388e9c803f013c4ef80dd00ca137c1f78069005a10841fe8d6101f6007c015813504e6045c2888e9703c20b340fa807700ad019602789df01ba044403240dd99ce01c466a4065809e35844ef83fd0a9a03741ec8883077a108421480fb04e60a2c0f08065040a12341e8860a87fb34a40388d2e81bb36d418f8dab1a5207dc06e43f1847e02f21dac54707a20cda1cfc1ed02a618821cbc18b0a560632186c03506190e4e1188392870308fc2d18c208653089439c42cd8b560d941cf83970655092e0fa83288393004426985470472249c1e88481135d02ee00b80bb09b6071c0d582cd09a60724125826508a50d162a18344854f130c153416584da0592068c2ed01a1016e241805a8107001404142158a9612aa05dc4dd0175001e0038214863f05b418f43639bd6150c6f6434589a6122a19bc4d509310abe09080db07021294157432d87861b1a190c4a707f90c7e00d825518b50b561e18686856f0a2c17385188557009c659426783ee0db424f4111824611044b98745091e0bf207ec2810d220bf4036843b02a901c600d80711ac2063c14086910dea0c7c109820505a601b2060c0c112e503ce204803c8123118c2f54071803611a412a8c2480670c042c440318056116a00dc04f0062006c0198d9f05e23112019c01b006200cc6d882a51b5e3114024c33f01e500ce00d8031031e01c401980488047008c29e4071803600c4052804981fa355a018c0310092110c236835d01220292024c04f0092006c6b14031809e006c0248031031e00cc6b14031814a00c4024801b1916358c0388027199500c6024801b1916358c692843d1d2a357c66583b900821aa423e401b803600c4236835d0886099c048c2810d221bd404880530221099e0c7803388da0d8c22182810d2200cc0328204837311b41da80530de903ce0dd855e806300c41a282b68037029400d8031868a355200dc0a500360d1401880f3191a099c60940f3854a05fc648835b066e304a018c031068a0aaa018c34500360b546af801b016e10840bf801506ee00c419081b902e21a7437883b307b20cb41cf80f286430d146b24031803605fc1ad834503ca35e40dc8c3d0cee0cfc23b86cf006215fa16ac2a51abd0aae1338c36803702941a28c8b0036029622182810d221bd415580a505aa17b200dc01b068a0c0c6658341004e359400182511ad213e41908d6a8087009c0be401b80360d74221804306ea0a0434881550229010e6778ca3004e11b41ad835d0886144432f83f107f6045c23c804287e3124c4f7401b868a357c64583451996009c1a283030006094400d8d690b1235921e3c2f1185d0d9e19e84f2868b0ea407e431f83c2077c109820505c20fc20ccc1bb033103f607e804906133104178c33b077d0b0e1c586f10dc20f7416142db86760bc207ec0fd009236340bf82a506b6364c10c800d192631040148476854b136c22840fd8092334407e80491b2201242d98d2681fb01246688049005636446c680fd031e3104108857481fb0c0c2c485b71b2d012602780fd0092099c62e40fd809203f41a082da81fb0c0c1338c3107be159c15280fd07150b6e1338c5e854b319427c8c6284d70db4296426786760bc4184421798fa0d7c68c4097878a0f1a038c43d0a9a12ec74a835b06d614c44ba831e809313c404b858f009211cc2b7825518510126278809701aa136c1a283030eb212d403885b9009204cc111800d04ce105c2e382a482a7085c0ee40f38b020da40bf409789e216ec05b842102fe0d6c22884db09be1324261858106ee005421b807102a603cc01f836707460cb404b83d903ea0b6c1e185c504d616fc0768029197a30741c383fe8b8b0aac2f181de8b7713c403885bb08e617140148c1118fe06dc19f855f1901171600d8319061230a22dfc01b06320c2462f45bb8606136c3ac85b9184231dc1d583088b7300ac00182510b0a318a04ac3a3012915d601585748b6f000c12845b5867e157a278c25518b111a6015817c80e311a4027807109e110de1ba843680e3136c2da817f00e116d61ad8df118ba0cde33b8f03066d13c60278dd888d3013c6ec845108e633ca13ac2fb04ea153421e806907da11a2038c5b51a2e16dc63e8c27066e16e40fa81dd09e2078c03845b98d461a84721800d02e516de014801a8b6b16d40158c6f0b0b06dc2bac575134d11a623f84690bde16142f445b58056) (q (ReplayFast.packedGroup 6 0xfea04ac56d03b9016e1af8702806f016c0128cf119fa005c14f84e3002e037467d801f18ee33d410684c11842390c71a80030dfa00dc33b405b812a057c04f805b0192138c00b80a306d601740fa80dd003e055c65740c9802e138c06e801f18c9016e02d80958e0a12c422e405b82be005c271805d014607d41b5805b00ee32a404a8caa80b7005c2718c6100b6317a04fc0251bde005c271805d0146319c0fa836b02ae0a7c658402d8082306200fc4e3002e028c1ba805d03f207f400f8331027600b401f812f0079025619f81bd019501de271801700ba0b34051405b80ba0ad4051404d86b619da019c44308da104c0894025806600946ec804f1bad00966eb8d8d19de02946af802b007610746ed802398b208240de80230a7a027c651800d004a140a01dc02b0b6e377a019c03b19e200ec0028de5009a00cc01d801700b6152409d80771ac21a4437a828103fa07e41c2803d0236115202dc04d006600ec03b8d6105021a4400b84e300b6048406d84fb05f227ba03bc02b00ee000c1ec86d7023216c46f5404d8076005c180804d019211a46b086910dea0a040d2809500150136180804d09ae04a203bc02b00061bcc1d783c51bd5013601d8469009a358202dc0050a7e045402d832f07ea12d417c404d81921a4437a81f90502005c180800b09c606b429f81f3009a043201dc01709c6001403b8cf30342107401d8cf88343308467a8cd109c6005c051836b00ba07d40de833f19ee032e38b8ed880ef005c28180a5000a088406580770449032e02e81f903fa138c00b80a3086e04ec198803d085a00b40d089eb0552032a03bc41d00ee35a46b5844d1a4901de01580770b6e350a112cd6300ee34f2110c0a5002e140c1108d6500ee34fa110c4e3002e028c1b5805d03ea088403b80211acd08860108d4083af009c0158c8c835f010c64a41a7804e0f8a0d2c6f50d2200cc17480c90a7e083a0b4c35f02d103161638d9c806b00d433b4045802607fc0d381dd044a13fc40480450d22031413f80928197069406541ab87ba0f7c64341a7834e004c0ff84ff1e2e075c0d781ab0ede07fc0098093048208841608346817702ec6cf41a78a0200340d342f5819e117c17a415182a20d1a0ebc1ff00261374062822503ad0306060850c827f134409f40ef8afa03ba184cdf11be60c4c65342fb869a37c2172c339067631b212bc16f04ad0b062538150834b069416042cd83ea0dac0ab41a783fe069c19442c78612363a158c38b1e060a1210dc3610a0d069e062827d03fe0774179821b0a4e069a13ac43f0001080e21f806710da01cc1c184a3088e1c220ebc28305c60b940eb8196817702ec1018cd706da0e2c37082a31889080e05d820304ea0024694420381760f1c10182b10011080e1018008857f112c1c542bb878a15c2158c30306d60db41aa8e9506b610841a6856519b213e466e42af86ae3a54039879b070509de670825319bd080e1b5836d1d2a337c21083dd07661bac7158277183d02ee6c88d8f06220c0c1e383df0586366410180bb09f2159c6cb406b87ca01aa109c6f50d22084c10282e105d10a8625684a508890a4e17082ed040a08920abc02702ad06ce24281b3089109d61b68cd4814b06e4052424b825a1122111c33b042b0d64715831712f20c320f2c0190a05064e19d83c082cf015403f806c82af027c3298192827f170c111411187ba148a03ec5d100fa12941c640f9857e0e2a07ac539079a0a8205dc0bb01ea369c62181bb0b6a36a207acd8d040e364a05ec359071612f47158f0306d603e425940bb9b12361c6c58c3f067a0efa04ac04d0a7e0432038c0cd09da031a01dc44f071500160028015042a00ea032c33500c901ae11f84968077001400a83011c8e00ea032c4c11cfa08fc4bd84f50b1500ee01d806b00ca363c6f48ca50172316a032c005002a0ddc0bf80b70866019c028c0950b1900ee002806b00a236146da803b02fe0d6c032406b8b1e0012034c00f1cd9014627184ea80770a94002c06b00a2001403880bb199500160388069000a33ec67188bd01ea33f405e8cf509a6036401d8c76817b183c25f838b19f20eac2488c7680e301ac23480bb00a235ac23480bb00e2044469185ad0179044623480bb00e20fc46ac40bb80d6001421f886d06de019c03980d906ea0aec1fd407188d201ac02880f5000a017408180bb00e207d41b5811102060dac02e81f5002e138c06e8d7b00423602088cd7d0042360a07dc1dd03be0b1c1f4829281eb013c0354071802e01c4035ccf11a7601ac00280f509a607dc1f88ded07de152c1de8de9078615c4325849d194901ae07a800500d636d207ac0f51bce37a40fb838718b503d60348db48193005c27182ae80d3128400240659b72327c6dd81e50ab1007e1b883430ca1001600f8005056201946688cc319e2013c67e8cfb019203d4671406580d2349c00f813f00ca03ec03480a11a4903ee09f8069003e03ec2718d2a81f703ec15880051a5603746a240fb809e351a034c01f000a04fc07d80691b0a01c403b8d5481f7007c09f82b101f60444032c86d06b6058421f8005014601cc1ba83fb0d8e11bc1e1806482230fc40888d6a81f703ec21f886d06b61b1c1e183bb07ce0fb40398599007d01c60b0807081f7013c158815701f6138c00280dd00ee) (ReplayFast.packedGroup 6 0x131c06a40ff85d60a0c0c184e901fe098c16b411183d60e4206ac011031e3a62016c18f00060354048806901a200b2080c2e304de09b413080cd00e2129420686090b4d03ce008818b036210ac078c27d039d035600182390462035426184c509a606041ac8e2100fb07740ef81f512e201f2072c3d702620bfa06ac0d104720364016c1d303ee0e2c0c9802c80fb01f416540d1831e030e00881e4812308e40ce822b09aa00442a18345012102ce6a383231a8102866a18c6319f208646ef833b0151025e67a82dd1841025600882ed05d608dc0f8839081230e5c19b826f01e101ee27e825880930c246ec40038006013c02440598ac2350a024c003000a375c001854d0067088c62d401587a2070a001c003006600542698df31be2130c1ac8e210092376422881af19e5012610686ab0a6e0d9c62e40158066000c00880491bb2036400a8ca71be633cc1af820d0a06317432e859f0161012600180d9194e00cc6f9835f06060bec09980f31bea33cc0728d3c80673794001c00300b2005401984c509aa134c14c814d00f6308467a804919ed01ee00a818f0022019c0f684b701aa0e7c0ee84b503ea081429d80d1018601ec0be802b1ace0e1c6b2407b98c2317c61b8c63186214dc1e2813512bd00ce06c8059006601ea033c06702f901ee0be806718ee00a466540598006004402c8243005e03f467884d306b2388405081a6805f0044121802e80b3000c008824301b200be1c58cf1003b12c418c4003803a000c01784d300a237746ed804918b100be008850301b203cc05881e300a20242001c01d031e000c26a8299005e33bc6ee8ddf1abe0f1401584591946060c2c98273073e045c080402f8532134c26a8011031e00bc0f6815300f601646fd8cf71bee0d6c1e281631e260f2a03dc07b04d603e469f402f812a00bc0884095995232b419c80b3190500be017807b99ea0a3467c402f86be019c0178d65012a37e2001c011003a036424a80030a8a067411c848103f1000e008801d01b2140c05881e300f6000c048cca31bba13bc6ed4003837a024467b8df700ce000a048c09118ee09ac654409186be02442ac8cf4812309ac15d8df880f7004400e85030162079c24a80d90606055c119829d08f606f40f081f500f615140ce82390d9617c40d884f7084205642bb82d50d5101ee04884c900f6328c6ee8ddf012e357a03dc07b022337ec67b80951acd01ee03d8c77022232ba03dc267057633e200ec011003a072c269807b051607b40ee81f500c608c4394818483970364079807b9bae379c6f484111949007600e84d309aa375c6f38deb067202cc69d401d803a06740d880d91bae33c4652807b18b500760e580d91bae33c46f38de9003a32920e5c49502ae069401e81cb04230e241ac8e2b1bae260c6f64051871603e416d8c30802b10dc180817f002a14541bb86d500a108260dd833f0a0907e607584e900670a0401940f79c320b9407b8e1683ef31ec68782bb1a2107ce2b58423057632da0e9ce031c020aec6594091812217c20e7c3250c9507367098cbb1c220aec70541cb84fe00442a482330c2e17c446985eb055a0bd20dec44308da0d7403983830926128c38441af8a1231720d3cccb1aca142461b40f3892a055c0d2806301e506960f381cd1311052e0a581a48043069c0104047808e07720d6c363047e34ea016c02d1849069621c827d022906860f081e704fa00f209fc4b5027d05a6002825a82bf003412e4157839e0e4a022c045003d020e0418cd0825f083471a830f06b6146c1ab4083825e020c6c8412989460c82041c01f1b0a04a4041801b02ae02846b0415781fa055a041c1f71b3605a4041801f060213e40af89e082d3349c6cc83e10af1020e041801b1b1d057e1088c4082af007c10940839b1e0b1c09781571b1a365c1c58f03078a0a7c187835b06aa0d5c1a9808306ea092a0abc38b0082324a09dc31b0ac904be0028129858e3632032c3e500ca0382090c4a706d100960128d0081eb03e461a40c98192350c1d88d3e81af351425c8d3e8193101c1e48df88007000c37183ca81470d7c2ab40678056035a00fc0a30192007c07a812106220d3c1b5806705710486188820318b503d61b6834f01e9046e0888dec81eb317429183df1861037e1118c24800303d400040d7804e322a064c0c9003e332c0c98c36819311a405140a785e23082051ccf1003e25341df801e812b05bc128407786da0a8a012c2f1184d008e1828f16804333340148c7c803f008c6c68705012a008c012801f035e335200fc0a700ee138c00b80a306d601740fa8cdb04ee008400f8cd880ef01dc64c84e3002e028c1b5805d03ea00841298c97003e326a053cc4909c6005c051836b00ba07d40108253188e007c6254095804600946708c9d189a01dc6d64037801a0252011c0370046375a04ac25d0476190a011c023006e00ee677820308e6357a011c0371bae00dc6ec8037060633bc62c80231abe00ec651800d1e2e048c06f8353012a03241ad81e303b207a413e82d9007a376c0e584dd035205741318532807705a46ee4023806e33bc01283031bc600ac212825701ae0f1401d802308ea029c6f083e11a7104662a383d103a5037622284af08c2100a06dc57b0279032e15583188193078417e806d0872055204fc10f088e))) (q (q (ReplayFast.packedGroup 6 0xc0248ddf1bc6377405880d903c6028c6514049831e0024008805100060c14005838b00b60e2c78180d90091016e16d80b101b2318c6338c6103c6028c60b4059898a088c1ac838b18be38ac78183da80a307241da404998b637a41428ca4808f0014101402f8012063c008801d800a0c1474c401587a208ac0ce811d002a151c0bd82a9037d002600481ed003a000c0c7802f01b2002600880470486002462e8de505e23762023c01d00120086010817c803b004400e81ed0922030c0918143015600b472680c708323ae200ec01100120074121804709a6130432d8c5d194e33cc0cc8df0808f004400e82430602002c00480b103c613043318df318ba329c02d8cf2805b06041188046803b0074269800907163c0c024401d803a00246f2401d892a0024008818f0a06006409880b30462062c00e826d019a0f0c18685710736387200ecc1b05e232d2004c0090022090c001818f003a07b4061802d005f134c07b402d81b200760048003031e00740168011048603ec14981e7030201a4171822e805b00b40178008805b0024008801d09a6135426284c30486000c0c784c1071600b417182f3046208140f0805100b2017c610820919e9017e020806f195d01666a08d430576320a028c0510596098c06680c700e211ac0b483eb05a10146138824f00e100b61c58f03098239f405f84d50006045c0fa8e1f047a00b402c83c5027500b626984d5098a130c0d1847b00f90076004801104860074078801d092a002400882430006063c07d80c900ce33e463b82bb19ed007600480110486014401681570462062c13680cd07860072028c009060200440058243031e02c40f3802d05c608c4102818b03c209b406680c708d604241ab8073113900b624a811703ea00b4394819c805b00241808011001602c40f38495007a045c16981d9022a10840fa802d0006153c2078050805b002400884950006063c26f8091005a0b8c33c823103160984126826d019a031c038846b02d20fac2a985a6803b0e2c00e8096805b063c0018011012200b41d686c500be0e5c1138deb078a14bc2ae405f8022000c24a802d0012063c04883591c42069401e827d00be062c0d8815903ea045a02fc227034a0d647108deb045216bc22981b102ee160c0ac402d802212540c780030012024426f83010016190408b80b103ea079c0ec847b007a052c3b782d3021a04540938421005a014632585651bf206ec631402d802200b422985a702ee0fac0758070805b137c2c885bd007e0dc41fc4009805a000c0c780790012134c07f80a08013036403c80d1092a0044016800300a201a411c800909ce03bc02f81cc80d301ec2744009892a01e4001806901a2018c0f082830592004406a819501320dac00440d5895e12d407240d1802208c40b2818a80a301e40168003052a0144064c011033a0594008823901a20964290835680f301a4008807903da015405584c71c820772055c1ed0022048c05584950ce2041203cc02d000601e4050c4d509a601440e98359071638ac78186f10191014602880ef039a0f8411f84971bc501e600880690006063c05080b300f20d6471081d30aa208ac0ce823903620e5c0c8826f035a122203cc0690022028424a81310462062c13680cd07860e2c37880791a7502ce24a815701a9028624a801100d200b4001818f060604c41188157031613940d8826d099e0334063854f07860f4c23583791d2a108408481e103ea02ca034c003031e01a426980f3014203fe0f680f7812a0a52079c0a1018707b402a8143072a0772050c0690022134c0b680a101860e2c0f9820918b1030e06180a100d200b400884d309aa0e2c07b820918b5030e0618cef0086328a077c2ef1a9615c464240d798b2376c104838a818701a4269802d06b203e471580d6817f07ac25440a1805a084415784210006089c11c80a080d3063c05f80ef00d2030c078c03102f903461cc8e4d05be145c253848507ed02fe24a80030022063c077818b031a06c405f80f1049a03fa05fc0bf01de01a406881d2817f03bc05f801103160634001818f01e609bc07fc489099a3a6205fc02d0006153c07f8157031e139432080be81ff03cc077c23901de03646ef8ca305763772077c011005a063c00c8503017f046c678403180623582059c1590d0e1aa2050c20d0d5a028407c85651bbd02860598d42805b000c008818f005a024405080bf09a603bc080820101fe07ec088806282030044269837f03ba07840f68283058a136427440ef805a00440c78003014202fc263800b09a61314261809102020b8c099808f011604940368115021a119409a8609088a03bc25a83f3081504d62528483090d04ce01680a1031e000c05f80110202134c04881e1024b0b8c26284c3024a099413180cd00e212942068524824b131426184d90596170403841018022049409840bf80220244034818b031a125408084e902ca018c23d81e1017e166c74e4101892a00440c58101026102860168231046e018c050818103b902860168227031e000c00880910266028406c8134801300241a78c30826b074c10686ad07161bc409a83c91bd504d66a883c50b2e1572050c06106b20e2c71586f1014201441e28de3082a357a099c231046e04c603181178342077206ac063034a0a2401e402d805a) (ReplayFast.packedGroup 6 0x134c26284c307e6102c012838b0de215940be83b3004e002202bc045083e00ba02ac0450606004c723402f808a051c1818029012200bc026c01310120bdc0ff8179032e15a40498373016900be1d4804500520244024807d005d0126250804480230044024805f1b6500460268011012d010e6da80550086372c0028dd3009a004202acdd3000a372c1788c5680a3034c022404b853200a2024c16d0021010e07c8d36807f0ddc05b817f08420d6c18583ad066a396402d4011807e090c0088db5007e30fc0bf82a506b600d46c5403f810600fc0f68ce303c6010c64f853506be36ea021c043182900fe0418db5045602a201cc24904f2034a016c02d005200e401480d900c21284017403981b200dc002817d0056075c20083c0806f051c01481c70b3a026426e81c70a16026c0a080d2805f0abc0d9835501c61184090402d80fa00a6014831d09a61314016802f006e02541118469187500be2698029005a013c14784d5057a00141a5831d005e00e4234809f18463414684833f08ae17d452640399aea10046b98d770bea14dc526402f800a340c2348d70805b00b426a84d31bf200b415f84d31be100b6103802d005213542508dde805b00a401682bf09423822016c2bf0052376408182b500b900a60018029007200fc0168dc3000613546de83c505ba3142016c03f0072000c26a8dbd06720e2c781820b078a019c017802d0626328201fc039000613546de84d31b9a357401f802f1ba900fe2128564807300a400184d3098a00e46e2822318a500e601480031b6600de26280bc805300a42618451005e00da014c00309861144014403783da03ea017c00309aa36f426984c3009e00bc2288ce3189e00dc2348d5a806f0f1416e80690b6d00be00184d309aa36f40278db3040e0afc6e6402d805a07b414a401f8282142a00ecd3918b2378411f85a2801700740058123001a007c0af8533005e03f4348828b0502018c17e806d046a10c404283d700ae12d41b2402f803e14cc113815f003a00bc2c7803908ce00dc0a14039803a028400e801f005e163c2998227006f078c0f684c10d3e05d4062402f803e057c00e800b0246003419981290091007e00e800b0246003400f80fd025203741fd401f8b1e012c00f803703d20a44053800b01da00bc2e9869105020adc17e806d04d203a421084310116190c1db80ab1e2e0f0c2a88545099616a401c81d5063e158c05d4039901e1fdc1168800805f00dc0f781e9003a002c091800d005e0f0c32182ff04d20a8401e827d05f900be2c7804b003e00dc0f481d103c600740058123001a00bc21082a105fe117c22284a706ca015c02884c10d3e03144e7817103b6158c6e68c6f00b2381a017c58f0096007c01b81e903a207bc0f18291003a048c00682fd021e09f40ec8149007a09a4074864301ce00bc01c8057015a01fc043803f043e3c5c1ea852909821a7c06289cf02e2076c2ca403986b600e2017c58f001a015402b802f0c7a00fc1d0851280ab163c056807f06923c5c26584c70a1d0146148800b05420d241d38512806f0074091800d006d012e00e8123001a07b401bc143006e0d94017c4ad08ce0bfa00fc123001a0114280814703da04f200ec123003a007c17e810f1d2a0b244df401f803a10e400f810b02aa078200fc06d04fa083c00e829f005e07740f181ed03d2020c00f803d0032051407480b0805f01b400e81d900aa0e540a1401d83720a7c0058123001a0d4c00e8287005e01b402580811dbd00be045863303c1002e091800d12d6002c21f8051003b043c0468e9480170034091896b00160f3c1e6801d005e015c1ad83c3007102c629982270d9102860a1803706c90076006801d001a007c00583cd079e048c094803f03da00de02a83a30285002e006800b006e028409181188017048c0f686210016050c1bd83068157190c1a88532809311141fd40378c86057c13483051e2e012401b8eaf0536059a054c2bf1b79028601b81230c860b8414d80a0814f048c167824704c6097c2994029805205f2050c1130ed2043204bc2c71b0d009601280a1003e135404f84d307163c0c1e2811f0566025a012c01f09a6309c68b8035042e342c2d080170049029625a85cd026d028e0e2849b030d02560538cf0802b025400a409f813e33b4001837d0105027e04f8d070143128400f409f813e346c1c586e1185a0cec0548cc6813f331c616833b01c2347c2a582228133077c09c815d030d025e61182dd1a050256002804f19fe013c2a680de81230364022407186d201c203ec61b00e901ee18e841e80f307b40ad4075828e01d200dc003003501d6069827b05cd01ce00182c680e30d5c03a835480df06d41ab406980563572033cdcf01f234ca026c16d008a36d40b6804500ce36cc0028db709820e2c34f8f03189e0134671819b004e04bc0158c9f07860f146ac800d02be36f405281450c8605cc13482911d3e12b46dc82a7027d0136152817f009a36e2033c2f1189d017e07c8d2a80b727642d24029805233240138c88805300a42b94059836e0cec3a885d90d320d6c32b868e80a3048c21f809e8093048c0068118805f01fc0568435021d00b606c84d30129002e26280d8801306ac65c40038012004401780050006134c016805901ad000e0c78009060a004402880050016)) (q (ReplayFast.packedGroup 5 0x104610400180020014007803f18b9001600080070006002c60b830318ba0c441a08c5f000a13e463182bb18c1000e00380031881002e000820d1c86001c18f800b001a004400980cf07860b7c363835b00dd004e003831f044e0a5a008c001001604ac096829500a601ba004c011001e001c00180090106004c0bf82a506b600d46c94013800e000c0048d8e8023001c0018009058d003e007800918b1003e00380031b19001662d8005001e03d4635400f800231c2002c00718b20004161801b18e601ac6194001800e000c00282c7000e003c00d80050002001c0048c65186201ac6334001800e003c00484c1000209d42a58005042a30dc0b5816f182e086c4a6400f801e13040038011013a379a008c007000a004426484c50a9637b40328d3a802300cc002400f800a01cc0034005800a375c0038003000a3634008800f000e001410d800100390046002803a801f001c0028ddd18b202e4651400984aa001e0be8011008a00440048147002a0064003831d002e014401881ed001e036a003c0150022002400981ed001e0e3c00388091ac200ac6784013802200540048031002613fc7234019802a0044004807505c6071400b838f0062004c17b81ff01260874253839d02a1005e00881c5002a002418e8079006100560088147002a13740e3801703d6006401e81fd035209140ce801909a6071c26e80c1074a02944a7401989a6007c0a083a5026d005e008801509a600840a740158022002400c82f7002a005c1c48dd718b607046f3402183fa062200ac01100320bdc00480210986036400a40218022006417b80090042028c2638f170029008600883150033004403d801103da078c0048019004e30641c586e100ee128406540199a1a31ec2778d0e802b12c467840119b6a002600a8021000a00240088c9f1b7636cc1588c4e802b008401180050012004400c8021004a0d5c2108355009e002400880230086141c047800103c209cc00a402580120044010802503c6013c0068043000a0d6c02981191b7a155c6e382f118a900960058023009e077401284050529009604083950111008600480111b6d00562aa8dbe8023004402281470b3a005401b801f007100560248045002202440a3802100520054083816100490056027859d015e005415e809f041a1c7404a8d0518f2115c68485f50a3e226c28e4029808a0184023802c80430114008841f002202440108025808a051c181804c80230114250804500520dbc2698dd9040e0bc463740098012004200fc1c509ba007a004c02f0016011401780570096015402482af084210e4217819f00e212d41d4804509aa) (ReplayFast.packedGroup 0 0x48c5b00060e2c0058c170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26336 : (runProg 6 (evenMask 217) (s26336,get4 s26336 0) p26336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h37 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26336 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4492,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1188 85),Z5679,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2253 48),(R Z6680 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R (R Z7771 u37 37) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z332,Z4822,Z332,Z332⟩,⟨(R u85 Z1512 85),Z5861,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2411 48),(R Z6896 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3434⟩,⟨⟨(R Z639 u9 9),Z5133,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6140 u37 37),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,Z7138,Z2671,Z2671⟩,Z3762⟩,⟨⟨Z927,Z5357,Z927,Z927⟩,⟨(R Z2027 u119 119),Z6392,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3006,(R Z7481 u118 118),Z3006,Z3006⟩,Z4009⟩⟩,⟨⟨⟨Z161,Z4605,Z161,Z161⟩,⟨(R u96 Z1244 96),Z5727,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2295,(R (R (R Z6737 u25 25) u68 68) u89 89),Z2295,Z2295⟩,(R Z3262 u119 119)⟩,⟨⟨Z366,Z4904,Z366,Z366⟩,⟨(R u96 Z1549 96),(R Z5970 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2471 48),Z6964,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3498⟩,⟨⟨(R Z697 u10 10),Z5184,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1799,(R Z6236 u75 75),Z1799,Z1799⟩,⟨(R (R Z2757 u50 50) u53 53),Z7171,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3813⟩,⟨⟨Z972,Z5394,Z972,Z972⟩,⟨(R u112 Z2070 112),(R Z6432 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3044,Z7533,Z3044,Z3044⟩,Z4129⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4685,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1385,Z5767,Z1385,Z1385⟩,⟨Z2340,(R (R (R Z6795 u25 25) u68 68) u89 89),Z2340,Z2340⟩,Z3324⟩,⟨⟨(R u74 Z503 74),Z4996,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1581 32),(R Z6022 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z7054 u75 75),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3615⟩,⟨⟨Z741,Z5252,Z741,Z741⟩,⟨Z1843,(R Z6284 u75 75),Z1843,Z1843⟩,⟨(R Z2892 u118 118),(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3848⟩,⟨⟨Z1014,Z5514,Z1014,Z1014⟩,⟨(R Z2135 u73 73),(R (R Z6524 u25 25) u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3088,(R (R Z7587 u25 25) u89 89),Z3088,Z3088⟩,Z4225⟩⟩,⟨⟨⟨Z300,Z4750,Z300,Z300⟩,⟨(R u96 Z1444 96),Z5823,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2376 112),(R (R (R (R Z6834 u25 25) u68 68) u89 89) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3378⟩,⟨⟨Z573,Z5066,Z573,Z573⟩,⟨(R u96 Z1643 96),(R Z6084 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2616 113),Z7094,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5298,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1954,Z6338,Z1954,Z1954⟩,⟨Z2982,(R (R (R Z7436 u25 25) u37 37) u89 89),Z2982,Z2982⟩,Z3875⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5574,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2205,(R Z6624 u37 37),Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7703 u25 25) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1215 32),Z5692,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2260 48),(R Z6688 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3208 u118 118),(R Z7777 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z336,Z4843,Z336,Z336⟩,⟨(R u32 Z1521 32),Z5870,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2431 112),Z6933,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3445⟩,⟨⟨Z654,Z5142,Z654,Z654⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6148,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2675,Z7144,Z2675,Z2675⟩,Z3767⟩,⟨⟨(R Z932 u81 81),Z5363,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u48 Z2038 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7493 u37 37),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4025⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4633,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1322,Z5741,Z1322,Z1322⟩,⟨Z2327,(R Z6742 u68 68),Z2327,Z2327⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z379,Z4916,Z379,Z379⟩,⟨(R u96 Z1559 96),(R (R (R Z5988 u25 25) u68 68) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2475 112),(R (R Z6986 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3505⟩,⟨⟨Z705,Z5192,Z705,Z705⟩,⟨Z1810,(R (R (R Z6252 u25 25) u75 75) u89 89),Z1810,Z1810⟩,⟨(R u55 Z2797 55),(R (R Z7312 u37 37) u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3820⟩,⟨⟨(R Z984 u81 81),Z5405,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨Z3049,(R (R Z7541 u37 37) u118 118),Z3049,Z3049⟩,Z4157⟩⟩,⟨⟨⟨Z288,Z4705,Z288,Z288⟩,⟨(R Z1408 u89 89),Z5778,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2344,(R (R Z6801 u68 68) u118 118),Z2344,Z2344⟩,Z3328⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5020,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1601 96),Z6032,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2512 113),Z7069,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨Z765,Z5265,Z765,Z765⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6292 u75 75),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u113 Z2930 113),(R Z7363 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3855⟩,⟨⟨Z1022,Z5537,Z1022,Z1022⟩,⟨(R u34 Z2153 34),(R Z6572 u37 37),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3099,Z7603,Z3099,Z3099⟩,Z4237⟩⟩,⟨⟨⟨Z308,Z4758,Z308,Z308⟩,⟨(R u96 Z1451 96),Z5827,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2386 112),(R Z6849 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3385⟩,⟨⟨(R u74 Z607 74),Z5070,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1647 96),(R Z6106 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2645,Z7100,Z2645,Z2645⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5305,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6346,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2988,(R (R Z7441 u25 25) u89 89),Z2988,Z2988⟩,Z3881⟩,⟨⟨(R u85 Z1124 85),Z5586,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2218,(R Z6636 u118 118),Z2218,Z2218⟩,⟨(R Z3152 u117 117),(R (R (R (R Z7707 u25 25) u37 37) u89 89) u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4389⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4533,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1221 32),Z5697,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2274 112),(R Z6713 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u55 Z3225 55),(R Z7789 u118 118),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z346,Z4862,Z346,Z346⟩,⟨(R u32 Z1531 32),(R Z5934 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2435 112),Z6940,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3456⟩,⟨⟨(R Z668 u69 69),Z5146,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1765,(R Z6152 u118 118),Z1765,Z1765⟩,⟨Z2679,(R Z7149 u37 37),Z2679,Z2679⟩,Z3774⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5370,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u48 Z2045 48),Z6414,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3028,(R (R Z7515 u25 25) u89 89),Z3028,Z3028⟩,Z4045⟩⟩,⟨⟨⟨Z250,Z4645,Z250,Z250⟩,⟨(R u74 Z1347 74),Z5745,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2331,(R (R (R (R Z6768 u25 25) u68 68) u75 75) u89 89),Z2331,Z2331⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z403,Z4929,Z403,Z403⟩,⟨(R u32 Z1573 32),(R Z6002 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2479 112),(R (R Z6991 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3563⟩,⟨⟨Z721,Z5217,Z721,Z721⟩,⟨Z1815,(R (R Z6264 u37 37) u75 75),Z1815,Z1815⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7325 u75 75),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3824⟩,⟨⟨Z989,Z5416,Z989,Z989⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6502 u25 25) u37 37) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3054,(R Z7547 u118 118),Z3054,Z3054⟩,Z4181⟩⟩,⟨⟨⟨Z292,Z4717,Z292,Z292⟩,⟨(R u32 Z1419 32),Z5787,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2349 48),(R Z6809 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3337⟩,⟨⟨Z518,Z5055,Z518,Z518⟩,⟨(R u96 Z1605 96),Z6050,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2550 113),(R (R Z7084 u25 25) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩,⟨⟨(R Z773 u75 75),Z5271,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6308 u25 25) u89 89),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2946,(R (R Z7374 u37 37) u75 75),Z2946,Z2946⟩,Z3861⟩,⟨⟨(R Z1036 u68 68),Z5548,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u74 Z2172 74),(R Z6582 u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3104,Z7616,Z3104,Z3104⟩,Z4257⟩⟩,⟨⟨⟨Z315,Z4774,Z315,Z315⟩,⟨(R u96 Z1458 96),Z5837,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2390 112),(R Z6867 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3395⟩,⟨⟨Z621,Z5078,Z621,Z621⟩,⟨(R u96 Z1651 96),Z6116,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7120 u25 25) u37 37) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3704⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5309,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z2004,(R (R Z6358 u25 25) u89 89),Z2004,Z2004⟩,⟨Z2993,Z7455,Z2993,Z2993⟩,Z3942⟩,⟨⟨Z1138,Z5649,Z1138,Z1138⟩,⟨Z2236,Z6648,Z2236,Z2236⟩,⟨(R Z3157 u117 117),(R (R Z7712 u25 25) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4549,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u96 Z1236 96),Z5707,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2281 112),(R (R Z6723 u37 37) u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3258 u119 119),(R Z7806 u37 37),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z350 u69 69),Z4882,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1535 32),(R Z5958 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2461 48),(R Z6954 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3489⟩,⟨⟨Z679,Z5152,Z679,Z679⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6164,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2750,(R Z7153 u118 118),Z2750,Z2750⟩,Z3799⟩,⟨⟨Z968,Z5380,Z968,Z968⟩,⟨(R u112 Z2061 112),Z6424,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3037,(R (R Z7520 u25 25) u89 89),Z3037,Z3037⟩,Z4109⟩⟩,⟨⟨⟨Z261,Z4665,Z261,Z261⟩,⟨(R u74 Z1353 74),Z5760,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2336,(R Z6784 u68 68),Z2336,Z2336⟩,Z3319⟩,⟨⟨(R u74 Z498 74),Z4942,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1577 32),(R (R Z6010 u68 68) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2483 112),Z7006,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3589⟩,⟨⟨Z737,Z5234,Z737,Z737⟩,⟨(R u34 Z1821 34),(R Z6272 u75 75),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2866,(R (R (R Z7344 u25 25) u75 75) u89 89),Z2866,Z2866⟩,Z3830⟩,⟨⟨Z993,Z5480,Z993,Z993⟩,⟨Z2130,(R (R Z6510 u25 25) u89 89),Z2130,Z2130⟩,⟨Z3078,(R (R Z7582 u25 25) u89 89),Z3078,Z3078⟩,Z4205⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4729,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1430 32),Z5810,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6830 u25 25) u68 68) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3357⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5061,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6070 u37 37),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2603 113),Z7089,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5289,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6326,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7412 u25 25) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3868⟩,⟨⟨(R u85 Z1070 85),Z5565,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2189,Z6598,Z2189,Z2189⟩,⟨Z3115,(R (R Z7698 u25 25) u89 89),Z3115,Z3115⟩,Z4297⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4779,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u85 Z1500 85),Z5855,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2407 48),Z6892,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3427⟩,⟨⟨Z628,Z5104,Z628,Z628⟩,⟨(R u96 Z1655 96),(R (R Z6126 u25 25) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2664,(R (R Z7125 u25 25) u89 89),Z2664,Z2664⟩,Z3758⟩,⟨⟨Z921,Z5336,Z921,Z921⟩,⟨Z2018,Z6374,Z2018,Z2018⟩,⟨Z2997,(R Z7474 u118 118),Z2997,Z2997⟩,Z3985⟩,⟨⟨(R u85 Z1175 85),Z5668,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2240 u75 75),Z6664,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3175,(R (R Z7720 u25 25) u89 89),Z3175,Z3175⟩,Z4477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4497,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1191,Z5681,Z1191,Z1191⟩,⟨(R u48 Z2254 48),(R Z6682 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z7773 u37 37),Z3182,Z3182⟩⟩,⟨⟨Z333,Z4825,Z333,Z333⟩,⟨(R Z1515 u89 89),Z5862,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2428 112),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3436⟩,⟨⟨(R Z640 u9 9),Z5137,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6142,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2672,Z7139,Z2672,Z2672⟩,Z3763⟩,⟨⟨Z928,Z5359,Z928,Z928⟩,⟨(R Z2028 u119 119),Z6394,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3009,(R Z7482 u118 118),Z3009,Z3009⟩,Z4013⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4617,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z5729,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2307,(R Z6739 u68 68),Z2307,Z2307⟩,Z3264⟩,⟨⟨Z372,Z4909,Z372,Z372⟩,⟨(R u96 Z1556 96),(R Z5974 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2472 112),(R (R Z6983 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3500⟩,⟨⟨(R u74 Z702 74),Z5185,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1800,(R Z6238 u75 75),Z1800,Z1800⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7294 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3816⟩,⟨⟨Z979,Z5395,Z979,Z979⟩,⟨(R u112 Z2071 112),Z6438,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3046,(R Z7534 u118 118),Z3046,Z3046⟩,Z4133⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4689,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1395,Z5768,Z1395,Z1395⟩,⟨Z2341,(R (R Z6798 u37 37) u68 68),Z2341,Z2341⟩,Z3325⟩,⟨⟨(R u74 Z504 74),Z5001,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1582 32),(R Z6024 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2506 113),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩,⟨⟨Z742,Z5253,Z742,Z742⟩,⟨Z1850,(R Z6286 u75 75),Z1850,Z1850⟩,⟨(R u113 Z2921 113),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3849⟩,⟨⟨Z1015,Z5524,Z1015,Z1015⟩,⟨Z2136,(R (R Z6526 u25 25) u89 89),Z2136,Z2136⟩,⟨Z3092,Z7598,Z3092,Z3092⟩,Z4229⟩⟩,⟨⟨⟨Z302,Z4751,Z302,Z302⟩,⟨(R u96 Z1445 96),Z5824,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z6836 u25 25) u68 68) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3380⟩,⟨⟨(R Z588 u10 10),Z5067,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1644 96),Z6092,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2617 113),(R (R Z7096 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5302,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1959,Z6340,Z1959,Z1959⟩,⟨Z2984,(R (R Z7437 u25 25) u89 89),Z2984,Z2984⟩,Z3878⟩,⟨⟨Z1095,Z5576,Z1095,Z1095⟩,⟨Z2207,(R Z6628 u37 37),Z2207,Z2207⟩,⟨Z3141,(R (R Z7704 u25 25) u89 89),Z3141,Z3141⟩,Z4353⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4521,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1216 32),Z5694,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2261 48),Z6704,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3210 u118 118),Z7780,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z343,Z4848,Z343,Z343⟩,⟨(R u32 Z1522 32),Z5871,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2432 112),(R (R Z6935 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3446⟩,⟨⟨Z660,Z5143,Z660,Z660⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z6149 u118 118),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2676,(R Z7145 u37 37),Z2676,Z2676⟩,Z3769⟩,⟨⟨(R Z933 u81 81),Z5365,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u48 Z2039 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7495,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4033⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4637,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1329 u25 25),Z5742,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2328,(R (R Z6743 u68 68) u118 118),Z2328,Z2328⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z382,Z4925,Z382,Z382⟩,⟨(R u96 Z1560 96),(R Z5994 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3506⟩,⟨⟨(R u74 Z714 74),Z5198,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1812,(R Z6258 u75 75),Z1812,Z1812⟩,⟨(R u55 Z2807 55),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3821⟩,⟨⟨(R Z985 u81 81),Z5407,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2084,Z6448,Z2084,Z2084⟩,⟨Z3050,(R Z7544 u37 37),Z3050,Z3050⟩,Z4161⟩⟩,⟨⟨⟨Z289,Z4709,Z289,Z289⟩,⟨(R (R Z1409 u75 75) u89 89),Z5783,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2345,(R Z6804 u68 68),Z2345,Z2345⟩,Z3331⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5028,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1602 96),(R Z6038 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2513 113),(R (R Z7071 u25 25) u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨Z766,Z5266,Z766,Z766⟩,⟨(R (R Z1867 u68 68) u98 98),Z6294,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2933 113),(R (R Z7365 u75 75) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3858⟩,⟨⟨Z1024,Z5540,Z1024,Z1024⟩,⟨(R Z2159 u10 10),Z6574,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3100,Z7604,Z3100,Z3100⟩,Z4241⟩⟩,⟨⟨⟨Z309,Z4763,Z309,Z309⟩,⟨(R u96 Z1452 96),Z5832,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2387 112),(R Z6854 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3388⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5071,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1648 96),(R Z6108 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2646,(R Z7102 u118 118),Z2646,Z2646⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5306,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1977,Z6348,Z1977,Z1977⟩,⟨Z2989,(R (R Z7442 u25 25) u89 89),Z2989,Z2989⟩,Z3885⟩,⟨⟨(R u85 Z1126 85),Z5597,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2223,Z6642,Z2223,Z2223⟩,⟨(R Z3153 u117 117),(R (R (R Z7709 u25 25) u37 37) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1229 96),Z5702,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2275 112),(R Z6716 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u55 Z3228 55),Z7794,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z347 u69 69),Z4875,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1532 32),Z5942,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2436 112),(R (R Z6948 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5147,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1770,Z6158,Z1770,Z1770⟩,⟨Z2680,(R Z7150 u37 37),Z2680,Z2680⟩,Z3793⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5374,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u48 Z2047 48),Z6416,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R (R Z7516 u25 25) u89 89),Z3031,Z3031⟩,Z4065⟩⟩,⟨⟨⟨Z251,Z4653,Z251,Z251⟩,⟨Z1348,Z5746,Z1348,Z1348⟩,⟨Z2332,(R (R Z6772 u68 68) u75 75),Z2332,Z2332⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z404 u68 68),Z4931,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1574 32),(R Z6004 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2480 112),(R Z7001 u37 37),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3564⟩,⟨⟨Z724,Z5221,Z724,Z724⟩,⟨Z1817,(R Z6266 u75 75),Z1817,Z1817⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z7327 u75 75) u118 118),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3827⟩,⟨⟨Z990,Z5417,Z990,Z990⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6504 u25 25) u37 37) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3056,(R (R Z7579 u25 25) u89 89),Z3056,Z3056⟩,Z4185⟩⟩,⟨⟨⟨Z293,Z4720,Z293,Z293⟩,⟨(R u32 Z1420 32),Z5788,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2351 48),(R Z6812 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3339⟩,⟨⟨Z519,Z5056,Z519,Z519⟩,⟨(R u96 Z1606 96),(R (R Z6058 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2552 113),Z7086,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3637⟩,⟨⟨Z774,Z5272,Z774,Z774⟩,⟨Z1899,Z6314,Z1899,Z1899⟩,⟨Z2958,(R (R Z7376 u37 37) u75 75),Z2958,Z2958⟩,Z3863⟩,⟨⟨Z1037,Z5560,Z1037,Z1037⟩,⟨(R u74 Z2178 74),(R Z6584 u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3105,Z7617,Z3105,Z3105⟩,Z4269⟩⟩,⟨⟨⟨Z316,Z4775,Z316,Z316⟩,⟨Z1466,Z5848,Z1466,Z1466⟩,⟨(R u48 Z2402 48),(R Z6868 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3397⟩,⟨⟨Z622,Z5083,Z622,Z622⟩,⟨(R u96 Z1652 96),Z6118,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7121 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3706⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5312,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z2007,(R (R Z6359 u25 25) u89 89),Z2007,Z2007⟩,⟨Z2994,(R Z7456 u118 118),Z2994,Z2994⟩,Z3973⟩,⟨⟨(R Z1147 u118 118),Z5652,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2237 u75 75),Z6650,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3158,(R (R (R Z7713 u25 25) u89 89) u118 118),Z3158,Z3158⟩,Z4417⟩⟩⟩,⟨⟨⟨⟨Z158,Z4557,Z158,Z158⟩,⟨(R u96 Z1238 96),Z5712,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2285 112),(R Z6724 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3259 u119 119),(R Z7807 u37 37),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4899,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1546 96),(R Z5960 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2462 48),Z6957,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3493⟩,⟨⟨Z680,Z5156,Z680,Z680⟩,⟨Z1796,Z6166,Z1796,Z1796⟩,⟨Z2754,Z7155,Z2754,Z2754⟩,Z3800⟩,⟨⟨Z969,Z5381,Z969,Z969⟩,⟨(R u112 Z2064 112),Z6426,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3041,(R (R Z7521 u25 25) u89 89),Z3041,Z3041⟩,Z4117⟩⟩,⟨⟨⟨Z262,Z4669,Z262,Z262⟩,⟨(R Z1355 u89 89),Z5764,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2337,(R Z6787 u68 68),Z2337,Z2337⟩,Z3321⟩,⟨⟨(R u74 Z500 74),Z4946,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1578 32),(R (R Z6012 u68 68) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2484 112),Z7007,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3591⟩,⟨⟨Z738,Z5242,Z738,Z738⟩,⟨(R u34 Z1822 34),(R (R Z6274 u75 75) u118 118),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R (R (R Z7345 u25 25) u37 37) u75 75) u89 89),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3842⟩,⟨⟨Z999,Z5482,Z999,Z999⟩,⟨(R Z2131 u73 73),(R (R Z6512 u25 25) u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3080,(R (R (R Z7583 u25 25) u89 89) u118 118),Z3080,Z3080⟩,Z4209⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4732,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1431 32),Z5813,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2363 48),(R (R (R (R Z6831 u25 25) u37 37) u68 68) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3359⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5062,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),Z6074,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2604 113),(R Z7090 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5291,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,⟨(R (R Z2970 u50 50) u57 57),Z7416,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3869⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5569,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2198,(R Z6608 u37 37),Z2198,Z2198⟩,⟨Z3121,(R (R Z7699 u25 25) u89 89),Z3121,Z3121⟩,Z4301⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4780,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u85 Z1501 85),Z5856,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2408 48),(R Z6893 u37 37),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3428⟩,⟨⟨Z632,Z5122,Z632,Z632⟩,⟨(R u96 Z1656 96),(R (R Z6128 u25 25) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2668,(R (R Z7126 u25 25) u89 89),Z2668,Z2668⟩,Z3759⟩,⟨⟨Z922,Z5337,Z922,Z922⟩,⟨(R Z2024 u119 119),Z6378,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2998,Z7477,Z2998,Z2998⟩,Z3989⟩,⟨⟨(R u85 Z1177 85),Z5669,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2241 u75 75),Z6668,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3176,(R (R (R Z7724 u25 25) u89 89) u118 118),Z3176,Z3176⟩,Z4481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1199 u119 119),Z5683,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2255 48),(R Z6684 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R Z7775 u37 37),Z3184,Z3184⟩⟩,⟨⟨Z334,Z4839,Z334,Z334⟩,⟨Z1519,Z5865,Z1519,Z1519⟩,⟨(R u112 Z2429 112),(R Z6923 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3437⟩,⟨⟨(R Z644 u9 9),Z5138,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2673,(R Z7140 u118 118),Z2673,Z2673⟩,Z3764⟩,⟨⟨(R Z930 u81 81),Z5360,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z2029 u119 119),Z6396,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3018,(R (R Z7490 u25 25) u89 89),Z3018,Z3018⟩,Z4017⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4620,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z5733,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2314,(R (R Z6740 u37 37) u68 68),Z2314,Z2314⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z377,Z4910,Z377,Z377⟩,⟨(R u96 Z1557 96),(R Z5978 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6984 u25 25) u37 37) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3501⟩,⟨⟨(R u74 Z703 74),Z5186,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1808,(R Z6242 u75 75),Z1808,Z1808⟩,⟨(R u55 Z2795 55),(R (R (R Z7296 u25 25) u75 75) u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3817⟩,⟨⟨Z980,Z5396,Z980,Z980⟩,⟨(R u112 Z2073 112),Z6442,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3047,Z7536,Z3047,Z3047⟩,Z4148⟩⟩,⟨⟨⟨Z285,Z4693,Z285,Z285⟩,⟨Z1404,Z5775,Z1404,Z1404⟩,⟨Z2342,(R Z6799 u68 68),Z2342,Z2342⟩,Z3326⟩,⟨⟨(R u74 Z505 74),Z5007,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1599 96),(R Z6026 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2508 113),(R (R Z7063 u75 75) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨Z743,Z5257,Z743,Z743⟩,⟨Z1852,(R Z6288 u75 75),Z1852,Z1852⟩,⟨(R u113 Z2924 113),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3852⟩,⟨⟨Z1017,Z5526,Z1017,Z1017⟩,⟨(R u34 Z2144 34),(R (R Z6528 u25 25) u89 89),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3093,Z7599,Z3093,Z3093⟩,Z4233⟩⟩,⟨⟨⟨Z303,Z4756,Z303,Z303⟩,⟨(R u96 Z1446 96),Z5825,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6837 u25 25) u68 68) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3382⟩,⟨⟨Z590,Z5068,Z590,Z590⟩,⟨(R u96 Z1645 96),Z6094,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2626 u119 119),Z7098,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3656⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5303,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6342,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2985,(R (R Z7438 u25 25) u89 89),Z2985,Z2985⟩,Z3879⟩,⟨⟨Z1114,Z5581,Z1114,Z1114⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,⟨Z3147,(R (R (R Z7705 u25 25) u37 37) u89 89),Z3147,Z3147⟩,Z4361⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4529,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1218 32),Z5695,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2269 112),Z6710,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,(R Z7782 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z344,Z4854,Z344,Z344⟩,⟨(R u32 Z1523 32),Z5872,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2433 112),Z6937,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3452⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5144,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z6150 u118 118),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2677,(R Z7146 u37 37),Z2677,Z2677⟩,Z3771⟩,⟨⟨(R Z934 u81 81),Z5368,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u48 Z2041 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7513 u25 25) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4037⟩⟩,⟨⟨⟨Z247,Z4641,Z247,Z247⟩,⟨(R (R Z1330 u10 10) u25 25),Z5743,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2329,(R Z6745 u68 68),Z2329,Z2329⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z383,Z4926,Z383,Z383⟩,⟨(R u96 Z1561 96),(R Z5996 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2477 112),(R (R Z6989 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3510⟩,⟨⟨(R u74 Z715 74),Z5203,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1813,(R Z6260 u75 75),Z1813,Z1813⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7323 u75 75),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3822⟩,⟨⟨(R Z986 u81 81),Z5413,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6498 u25 25) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3051,(R Z7545 u37 37),Z3051,Z3051⟩,Z4172⟩⟩,⟨⟨⟨Z290,Z4713,Z290,Z290⟩,⟨(R Z1411 u75 75),Z5784,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2346,(R Z6805 u68 68),Z2346,Z2346⟩,Z3333⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5046,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1603 96),Z6042,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2518 113),Z7075,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩,⟨⟨(R Z771 u75 75),Z5267,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1868 u68 68) u98 98),Z6298,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u113 Z2936 113),(R Z7367 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3859⟩,⟨⟨Z1028,Z5541,Z1028,Z1028⟩,⟨(R u74 Z2166 74),Z6576,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3101,Z7612,Z3101,Z3101⟩,Z4245⟩⟩,⟨⟨⟨Z310,Z4768,Z310,Z310⟩,⟨(R u96 Z1456 96),Z5834,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2388 112),(R (R Z6857 u37 37) u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3393⟩,⟨⟨Z618,Z5072,Z618,Z618⟩,⟨(R u96 Z1649 96),Z6110,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,Z7104,Z2647,Z2647⟩,Z3701⟩,⟨⟨Z883,Z5307,Z883,Z883⟩,⟨(R u55 Z1996 55),Z6350,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2990,(R (R Z7443 u25 25) u89 89),Z2990,Z2990⟩,Z3886⟩,⟨⟨(R u85 Z1127 85),Z5603,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2226,Z6644,Z2226,Z2226⟩,⟨(R Z3155 u117 117),(R (R (R Z7710 u25 25) u37 37) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4537,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1232 96),Z5704,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2279 112),(R Z6718 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R (R Z7803 u37 37) u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z348 u69 69),Z4877,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1533 32),(R Z5954 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),(R Z6951 u37 37),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3465⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5148,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6160,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2748,(R Z7151 u37 37),Z2748,Z2748⟩,Z3794⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5376,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u48 Z2050 48),(R Z6420 u37 37),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3032,(R (R (R Z7517 u25 25) u89 89) u118 118),Z3032,Z3032⟩,Z4085⟩⟩,⟨⟨⟨Z256,Z4657,Z256,Z256⟩,⟨(R u74 Z1349 74),Z5747,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2334,(R (R Z6777 u68 68) u75 75),Z2334,Z2334⟩,Z3317⟩,⟨⟨(R Z405 u68 68),Z4932,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1575 32),(R Z6006 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2481 112),Z7002,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3566⟩,⟨⟨Z735,Z5230,Z735,Z735⟩,⟨Z1818,(R Z6268 u75 75),Z1818,Z1818⟩,⟨Z2840,(R Z7330 u75 75),Z2840,Z2840⟩,Z3828⟩,⟨⟨Z991,Z5453,Z991,Z991⟩,⟨Z2110,(R (R Z6506 u25 25) u89 89),Z2110,Z2110⟩,⟨Z3075,(R (R (R Z7580 u25 25) u37 37) u89 89),Z3075,Z3075⟩,Z4189⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4721,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1425 32),Z5801,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2360 48),(R (R Z6813 u68 68) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3351⟩,⟨⟨Z522,Z5058,Z522,Z522⟩,⟨(R u96 Z1607 96),(R (R Z6060 u25 25) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2557 113),(R Z7087 u37 37),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩,⟨⟨(R Z775 u75 75),Z5284,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6318 u37 37),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2959,(R (R Z7400 u25 25) u89 89),Z2959,Z2959⟩,Z3864⟩,⟨⟨(R Z1040 u68 68),Z5562,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u74 Z2181 74),Z6594,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3108,Z7622,Z3108,Z3108⟩,Z4277⟩⟩,⟨⟨⟨Z320,Z4776,Z320,Z320⟩,⟨(R (R Z1487 u21 21) u25 25),Z5849,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2404 48),Z6888,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3424⟩,⟨⟨Z626,Z5087,Z626,Z626⟩,⟨(R u96 Z1653 96),Z6120,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7122 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3708⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5330,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z2014,(R (R Z6360 u25 25) u89 89),Z2014,Z2014⟩,⟨Z2995,Z7458,Z2995,Z2995⟩,Z3977⟩,⟨⟨Z1148,Z5658,Z1148,Z1148⟩,⟨(R Z2238 u75 75),Z6652,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3163,(R (R Z7716 u25 25) u89 89),Z3163,Z3163⟩,Z4445⟩⟩⟩,⟨⟨⟨⟨Z159,Z4573,Z159,Z159⟩,⟨(R u96 Z1241 96),Z5713,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2286 112),(R Z6728 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,(R Z7818 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R u96 Z1547 96),(R (R Z5966 u68 68) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2466 48),Z6958,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3495⟩,⟨⟨(R Z694 u10 10),Z5164,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1797,Z6168,Z1797,Z1797⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7164 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3810⟩,⟨⟨Z970,Z5389,Z970,Z970⟩,⟨(R u112 Z2065 112),Z6428,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3042,(R Z7531 u37 37),Z3042,Z3042⟩,Z4121⟩⟩,⟨⟨⟨Z263,Z4677,Z263,Z263⟩,⟨Z1360,Z5765,Z1360,Z1360⟩,⟨Z2338,(R (R Z6788 u68 68) u118 118),Z2338,Z2338⟩,Z3322⟩,⟨⟨(R u74 Z501 74),Z4951,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1579 32),(R Z6018 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2485 112),Z7024,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3613⟩,⟨⟨Z739,Z5248,Z739,Z739⟩,⟨Z1828,(R (R Z6276 u75 75) u118 118),Z1828,Z1828⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R (R Z7346 u25 25) u75 75) u89 89),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3845⟩,⟨⟨Z1005,Z5505,Z1005,Z1005⟩,⟨(R Z2133 u73 73),(R (R (R Z6514 u25 25) u89 89) u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3086,(R (R Z7585 u25 25) u89 89),Z3086,Z3086⟩,Z4217⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4734,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1432 32),Z5815,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6832 u25 25) u68 68) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3372⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5063,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1633 32),Z6076,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2605 113),Z7092,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5293,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1941 34),(R Z6330 u118 118),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7417,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3870⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5570,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2203,(R (R Z6610 u37 37) u118 118),Z2203,Z2203⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7700 u25 25) u89 89) u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4333⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4785,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u85 Z1506 85),Z5857,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2409 48),Z6894,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3430⟩,⟨⟨Z633,Z5127,Z633,Z633⟩,⟨(R u96 Z1657 96),Z6134,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2669,(R (R Z7127 u25 25) u89 89),Z2669,Z2669⟩,Z3760⟩,⟨⟨Z923,Z5339,Z923,Z923⟩,⟨Z2025,Z6380,Z2025,Z2025⟩,⟨Z2999,Z7478,Z2999,Z2999⟩,Z3993⟩,⟨⟨(R u85 Z1185 85),Z5671,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2248 48),Z6670,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3177,(R (R Z7730 u25 25) u89 89),Z3177,Z3177⟩,Z4485⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1210 32),Z5684,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2259 48),(R Z6686 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3206 u118 118),Z7776,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z335,Z4841,Z335,Z335⟩,⟨(R u32 Z1520 32),Z5869,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2430 112),(R Z6930 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3443⟩,⟨⟨Z647,Z5141,Z647,Z647⟩,⟨(R u34 Z1723 34),Z6146,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2674,Z7142,Z2674,Z2674⟩,Z3765⟩,⟨⟨(R Z931 u81 81),Z5362,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u48 Z2032 48),Z6400,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7492,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4021⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4625,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5738,Z1307,Z1307⟩,⟨Z2326,(R Z6741 u68 68),Z2326,Z2326⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z378,Z4915,Z378,Z378⟩,⟨(R u96 Z1558 96),(R (R (R Z5986 u25 25) u68 68) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2474 112),(R (R Z6985 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3503⟩,⟨⟨(R u74 Z704 74),Z5189,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1809,(R (R (R Z6250 u25 25) u75 75) u89 89),Z1809,Z1809⟩,⟨(R u55 Z2796 55),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3818⟩,⟨⟨(R Z983 u81 81),Z5404,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u112 Z2076 112),Z6444,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3048,(R Z7540 u37 37),Z3048,Z3048⟩,Z4153⟩⟩,⟨⟨⟨Z287,Z4701,Z287,Z287⟩,⟨(R (R Z1407 u75 75) u89 89),Z5776,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2343,(R Z6800 u68 68),Z2343,Z2343⟩,Z3327⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5015,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1600 96),Z6030,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2509 113),(R Z7065 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩,⟨⟨Z749,Z5263,Z749,Z749⟩,⟨(R Z1865 u98 98),(R Z6290 u75 75),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2927 113),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3854⟩,⟨⟨Z1019,Z5529,Z1019,Z1019⟩,⟨(R u34 Z2150 34),(R (R Z6532 u25 25) u89 89),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3098,(R Z7600 u118 118),Z3098,Z3098⟩,Z4236⟩⟩,⟨⟨⟨Z304,Z4757,Z304,Z304⟩,⟨(R u96 Z1450 96),Z5826,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6838 u25 25) u68 68) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3384⟩,⟨⟨(R Z591 u10 10),Z5069,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1646 96),Z6096,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2628,(R Z7099 u37 37),Z2628,Z2628⟩,Z3680⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5304,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1974 u118 118),Z6344,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2987,(R (R (R Z7439 u25 25) u89 89) u118 118),Z2987,Z2987⟩,Z3880⟩,⟨⟨(R u85 Z1122 85),Z5585,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2217,(R Z6634 u118 118),Z2217,Z2217⟩,⟨Z3150,(R (R (R Z7706 u25 25) u37 37) u89 89),Z3150,Z3150⟩,Z4365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4532,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1219 32),Z5696,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2273 112),Z6712,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u55 Z3222 55),Z7784,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z345,Z4859,Z345,Z345⟩,⟨(R u32 Z1530 32),(R Z5891 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2434 112),Z6939,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3454⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5145,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z6151 u118 118),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2678,(R (R Z7147 u37 37) u118 118),Z2678,Z2678⟩,Z3773⟩,⟨⟨Z936,Z5369,Z936,Z936⟩,⟨(R u48 Z2044 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3026,(R (R (R Z7514 u25 25) u37 37) u89 89),Z3026,Z3026⟩,Z4041⟩⟩,⟨⟨⟨Z249,Z4644,Z249,Z249⟩,⟨(R Z1333 u10 10),Z5744,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2330,(R (R Z6765 u68 68) u75 75),Z2330,Z2330⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z400 u68 68),Z4927,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1572,(R (R Z5998 u37 37) u68 68),Z1572,Z1572⟩,⟨(R u112 Z2478 112),(R (R Z6990 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3512⟩,⟨⟨(R u74 Z716 74),Z5211,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1814,(R (R Z6262 u37 37) u75 75),Z1814,Z1814⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R (R Z7324 u37 37) u75 75),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3823⟩,⟨⟨(R Z988 u81 81),Z5414,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6500 u25 25) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z7546,Z3052,Z3052⟩,Z4173⟩⟩,⟨⟨⟨Z291,Z4716,Z291,Z291⟩,⟨(R u32 Z1414 32),Z5785,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2347,(R (R (R Z6807 u25 25) u68 68) u89 89),Z2347,Z2347⟩,Z3335⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5053,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1604 96),Z6044,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7082,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3633⟩,⟨⟨(R Z772 u75 75),Z5269,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1869 u68 68),(R (R Z6306 u25 25) u89 89),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2942 u89 89),(R (R (R Z7372 u37 37) u75 75) u118 118),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3860⟩,⟨⟨Z1030,Z5547,Z1030,Z1030⟩,⟨(R u74 Z2169 74),Z6580,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3103,(R Z7613 u118 118),Z3103,Z3103⟩,Z4249⟩⟩,⟨⟨⟨Z314,Z4772,Z314,Z314⟩,⟨(R u96 Z1457 96),Z5836,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2389 112),(R Z6863 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3394⟩,⟨⟨Z620,Z5077,Z620,Z620⟩,⟨(R u96 Z1650 96),Z6114,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2648,(R (R Z7119 u25 25) u89 89),Z2648,Z2648⟩,Z3703⟩,⟨⟨Z894,Z5308,Z894,Z894⟩,⟨(R Z1999 u37 37),(R (R Z6357 u25 25) u89 89),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2992,(R Z7453 u37 37),Z2992,Z2992⟩,Z3906⟩,⟨⟨(R u85 Z1129 85),Z5624,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2229,Z6646,Z2229,Z2229⟩,⟨(R Z3156 u117 117),(R (R (R Z7711 u25 25) u37 37) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4545,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1235 96),Z5706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z6720 u25 25) u68 68) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3250,(R Z7805 u37 37),Z3250,Z3250⟩⟩,⟨⟨(R Z349 u69 69),Z4880,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1534 32),(R Z5956 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2457 48),Z6953,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3488⟩,⟨⟨Z671,Z5151,Z671,Z671⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6162,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2749,Z7152,Z2749,Z2749⟩,Z3795⟩,⟨⟨Z967,Z5378,Z967,Z967⟩,⟨(R u112 Z2058 112),Z6422,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,(R (R Z7519 u25 25) u89 89),Z3035,Z3035⟩,Z4105⟩⟩,⟨⟨⟨Z257,Z4661,Z257,Z257⟩,⟨(R u74 Z1350 74),Z5757,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2335,(R (R (R Z6782 u25 25) u68 68) u89 89),Z2335,Z2335⟩,Z3318⟩,⟨⟨(R u74 Z497 74),Z4938,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1576 32),(R Z6008 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2482 112),Z7003,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3572⟩,⟨⟨Z736,Z5231,Z736,Z736⟩,⟨(R u34 Z1819 34),(R Z6270 u75 75),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u55 Z2841 55),(R Z7331 u75 75),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3829⟩,⟨⟨Z992,Z5459,Z992,Z992⟩,⟨Z2121,(R (R Z6508 u25 25) u89 89),Z2121,Z2121⟩,⟨Z3077,(R (R Z7581 u25 25) u89 89),Z3077,Z3077⟩,Z4197⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4725,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1426 32),Z5806,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2361 48),(R Z6817 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3352⟩,⟨⟨Z531,Z5060,Z531,Z531⟩,⟨(R u96 Z1608 96),Z6066,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2574 u98 98) u118 118),Z7088,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3641⟩,⟨⟨Z777,Z5286,Z777,Z777⟩,⟨(R (R Z1922 u69 69) u117 117),Z6322,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2962,Z7404,Z2962,Z2962⟩,Z3866⟩,⟨⟨(R Z1041 u68 68),Z5563,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2183 u98 98),Z6596,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3109,(R (R (R Z7697 u25 25) u37 37) u89 89),Z3109,Z3109⟩,Z4289⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4778,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1489 u25 25),Z5852,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2405 48),(R (R Z6890 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3425⟩,⟨⟨Z627,Z5097,Z627,Z627⟩,⟨(R u96 Z1654 96),(R (R Z6125 u25 25) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2663,(R (R (R Z7123 u25 25) u89 89) u118 118),Z2663,Z2663⟩,Z3756⟩,⟨⟨Z920,Z5332,Z920,Z920⟩,⟨Z2016,Z6366,Z2016,Z2016⟩,⟨Z2996,Z7460,Z2996,Z2996⟩,Z3981⟩,⟨⟨(R u55 Z1167 55),Z5666,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2239 u75 75),(R Z6656 u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3165,(R (R (R Z7718 u25 25) u89 89) u118 118),Z3165,Z3165⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨Z160,Z4585,Z160,Z160⟩,⟨(R u96 Z1242 96),Z5726,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2287 112),(R Z6734 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3261 u119 119)⟩,⟨⟨Z354,Z4903,Z354,Z354⟩,⟨(R u96 Z1548 96),(R (R Z5968 u68 68) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2467 48),(R (R Z6960 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3496⟩,⟨⟨Z695,Z5183,Z695,Z695⟩,⟨Z1798,(R Z6234 u75 75),Z1798,Z1798⟩,⟨(R (R Z2756 u50 50) u53 53),Z7170,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3811⟩,⟨⟨Z971,Z5393,Z971,Z971⟩,⟨(R u112 Z2067 112),(R Z6430 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3043,Z7532,Z3043,Z3043⟩,Z4124⟩⟩,⟨⟨⟨Z267,Z4681,Z267,Z267⟩,⟨Z1380,Z5766,Z1380,Z1380⟩,⟨Z2339,(R Z6793 u68 68),Z2339,Z2339⟩,Z3323⟩,⟨⟨(R u74 Z502 74),Z4992,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1580 32),(R Z6020 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2487 112),(R Z7028 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3614⟩,⟨⟨Z740,Z5250,Z740,Z740⟩,⟨(R u34 Z1834 34),(R Z6282 u75 75),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R (R Z7347 u25 25) u75 75) u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3847⟩,⟨⟨Z1010,Z5508,Z1010,Z1010⟩,⟨(R Z2134 u73 73),(R (R (R Z6516 u25 25) u89 89) u118 118),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3087,(R (R Z7586 u25 25) u89 89),Z3087,Z3087⟩,Z4221⟩⟩,⟨⟨⟨Z299,Z4745,Z299,Z299⟩,⟨(R u96 Z1440 96),Z5816,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z6833 u25 25) u68 68) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3375⟩,⟨⟨Z565,Z5064,Z565,Z565⟩,⟨(R u32 Z1642 32),Z6078,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2615 113),Z7093,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3647⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5294,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 Z1943 34),(R Z6332 u118 118),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2978,(R (R Z7435 u25 25) u89 89),Z2978,Z2978⟩,Z3874⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5573,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2204,(R (R Z6612 u37 37) u118 118),Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7702 u25 25) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4337⟩⟩,⟨⟨⟨Z331,Z4789,Z331,Z331⟩,⟨(R u85 Z1507 85),Z5859,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2410 48),Z6895,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3433⟩,⟨⟨Z634,Z5132,Z634,Z634⟩,⟨(R u96 Z1658 96),(R Z6138 u37 37),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2670,(R Z7137 u37 37),Z2670,Z2670⟩,Z3761⟩,⟨⟨Z925,Z5353,Z925,Z925⟩,⟨(R Z2026 u119 119),(R Z6384 u118 118),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3005,(R Z7480 u118 118),Z3005,Z3005⟩,Z4001⟩,⟨⟨(R u85 Z1186 85),Z5674,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2249 48),Z6672,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R Z7769 u37 37),Z3180,Z3180⟩,Z4489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26336 ok26336)
