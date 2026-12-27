import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19128 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9150512897748741242926) (lf 548875) (lf 548875)) (node (lf 7583703081) (lf 84672461881366) (lf 7583703081) (lf 7583703081)) (lf 14967070935) (lf 3547567)) (node (node (lf 43432789811215) (lf 1157559254183215118) (lf 43432789811215) (lf 43432789811215)) (node (lf 565315) (lf 115459861659686) (lf 565315) (lf 565315)) (lf 16980517093) (lf 3449251)) (node (node (lf 14698127515) (lf 16778215457) (lf 14698127515) (lf 14698127515)) (lf 1071971074416623758) (lf 66528440393817) (lf 1117002666804314179)) (node (node (lf 22542605918217) (lf 9076473701182937939980) (lf 22542605918217) (lf 22542605918217)) (lf 135804116164759) (lf 3326211) (lf 9371864807339775852568))) (node (node (node (lf 1188989886728962057) (lf 1144034160575987766) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 65424767508519) (lf 8560181045397803286550) (lf 65424767508519) (lf 65424767508519)) (lf 2105567) (lf 3457357)) (node (node (lf 82209907429036952849072140) (lf 738678859909857306) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 118211393167559) (lf 1108016358136594500) (lf 118211393167559) (lf 118211393167559)) (lf 13503584177088541573198) (lf 79169333936144)) (node (node (lf 17044242358287) (lf 78074452492296) (lf 17044242358287) (lf 17044242358287)) (lf 14027432081) (lf 17114833147) (lf 1080981571400237142)) (node (node (lf 128105521160329) (lf 945832893065232396) (lf 128105521160329) (lf 128105521160329)) (lf 14564384969) (lf 3408145) (lf 9371864809538799108124))) (node (node (node (lf 106507) (lf 9372081008709192351820) (lf 106507) (lf 106507)) (node (lf 1564827) (lf 115459056353306) (lf 1564827) (lf 1564827)) (lf 1925315) (lf 3473761)) (node (node (lf 30238650343447) (lf 1157559255659610148) (lf 30238650343447) (lf 30238650343447)) (node (lf 128107668906183) (lf 135255500439656) (lf 128107668906183) (lf 128107668906183)) (lf 16175194345) (lf 900827138327379996)) (node (node (lf 8191210140627843072142) (lf 7305658325498614562824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 51132995625029) (lf 69827243729007) (lf 7379472327789397770256)) (node (node (lf 1417261) (lf 82472901722126) (lf 1417261) (lf 1417261)) (lf 138003542139091) (lf 3473693) (lf 9150368779262130241576))) (node (node (node (lf 112711552835723) (lf 88519813398536) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114325167) (lf 1098968476817063972) (lf 17114325167) (lf 17114325167)) (lf 136904835899593) (lf 3457393)) (node (node (lf 84628054252200188107210760) (lf 13288128545) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14832738445) (lf 1135043461982748884) (lf 900827139535339566)) (node (node (lf 15369314469) (lf 137448081276936) (lf 15369314469) (lf 15369314469)) (lf 48934106587207) (lf 1056893) (lf 7379400274593406222360)) (node (node (lf 97318524477583) (lf 11006148628) (lf 97318524477583) (lf 97318524477583)) (lf 6241755165) (lf 3326247) (lf 1144008871808253996)))) (node (node (node (node (lf 1597579) (lf 9371900848231422787630) (lf 1597579) (lf 1597579)) (node (lf 11879702673) (lf 8560027923010472411158) (lf 11879702673) (lf 11879702673)) (lf 14967038159) (lf 3293509)) (node (node (lf 113809185431691) (lf 1318932) (lf 113809185431691) (lf 113809185431691)) (node (lf 1728707) (lf 135251071254566) (lf 1728707) (lf 1728707)) (lf 1135039063198040236) (lf 3277179)) (node (node (lf 14698111115) (lf 1157552661676752978) (lf 14698111115) (lf 14698111115)) (lf 5436465229) (lf 136905775456441) (lf 963882483530252364)) (node (node (lf 89464347826477860678565896) (lf 90169349013516) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9076798002144061571222) (lf 3482023) (lf 7379409283991684235292))) (node (node (node (lf 110511187370117) (lf 8855365006862502707272) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825655849) (lf 134150485868566) (lf 3825655849) (lf 3825655849)) (lf 2105565) (lf 3162451)) (node (node (lf 97316511015053) (lf 10335821850) (lf 97316511015053) (lf 97316511015053)) (node (lf 117661570228418) (lf 130855172161606) (lf 117661570228418) (lf 117661570228418)) (lf 132507191861423) (lf 1116971880478695440)) (node (node (lf 86440483642843358226989070) (lf 82472499068936) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1728595) (lf 16846250203) (lf 1135039060579942512)) (node (node (lf 8560118005452542083208) (lf 1107962482066489356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16711885013) (lf 3277077) (lf 7822176178857304195102))) (node (node (node (lf 9597722763) (lf 9372062995410194464846) (lf 9597722763) (lf 9597722763)) (node (lf 16778772634) (lf 135250265948186) (lf 16778772634) (lf 16778772634)) (lf 15638241445) (lf 3195235)) (node (node (lf 1252047979033067543) (lf 141298384797734) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 128107668906121) (lf 137454926381166) (lf 128107668906121) (lf 128107668906121)) (lf 16175145137) (lf 1144021518205829148)) (node (node (lf 270361) (lf 9002758780282980319240) (lf 270361) (lf 270361)) (lf 64327135043605) (lf 115457138711701987074490430) (lf 1143993478645465104)) (node (node (lf 97318390243469) (lf 9530015758) (lf 97318390243469) (lf 97318390243469)) (lf 1126021967399051474) (lf 3490079) (lf 1144006672784998440))) (node (node (node (lf 112711552868493) (lf 1157552656710696968) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564857) (lf 127554355527716) (lf 1564857) (lf 1564857)) (lf 1080992018976014504) (lf 3277173)) (node (node (lf 119309428007049) (lf 14094180434) (lf 119309428007049) (lf 119309428007049)) (lf 61028197523471) (lf 66528440148023) (lf 1080971124630487086)) (node (node (lf 1368103) (lf 9076437672385918910476) (lf 1368103) (lf 1368103)) (lf 47834326425623) (lf 2105597) (lf 756688303906160664)) (node (node (lf 131403384938639) (lf 1107975676205760532) (lf 131403384938639) (lf 131403384938639)) (lf 14832853149) (lf 3244331) (lf 9372026947921477763116)))) (node (node (node (node (lf 11074117765) (lf 9372026949020989390894) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 7748380190965030502422) (lf 16174686381) (lf 16174686381)) (lf 14966972575) (lf 3227975)) (node (node (lf 113811198828687) (lf 141303619682324) (lf 113811198828687) (lf 113811198828687)) (node (lf 1459212463588810818) (lf 14093533252) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1135039062795190444) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 1157562558757945448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5436416017) (lf 9445854497302812229816) (lf 954876383787122766)) (node (node (lf 128104447402149) (lf 7748380185467472363532) (lf 128104447402149) (lf 128104447402149)) (lf 5973401685) (lf 3178761) (lf 7379472334386467536924))) (node (node (node (lf 110512261243017) (lf 9372026963314640552008) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 90170288537626) (lf 8120639529) (lf 8120639529)) (lf 1777825) (lf 3293523)) (node (node (lf 7674638256168252850316) (lf 1157560354500165658) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 57729259987013) (lf 9002956972751445442630) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788374702) (lf 900803493190197272)) (node (node (lf 87421577519247) (lf 8559982879317617229832) (lf 87421577519247) (lf 87421577519247)) (lf 1522266157712302146) (lf 14020102025499227619420) (lf 6420151563962208682000)) (node (node (lf 7181033517) (lf 115458116829196) (lf 7181033517) (lf 7181033517)) (lf 16711884953) (lf 3277079) (lf 8855220868584682405918))) (node (node (node (lf 42333143932939) (lf 9372063014101892137072) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564735) (lf 747687702660694052) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 3342691)) (node (node (lf 117658348617879) (lf 1157552658723962918) (lf 117658348617879) (lf 117658348617879)) (node (lf 1044953874296258696) (lf 9003056058540317540434) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 68727597867093) (lf 954870333990141982)) (node (node (lf 1319065) (lf 1071931485487398920) (lf 1319065) (lf 1319065)) (lf 134705007206611) (lf 140204578693311) (lf 8043681215233716191248)) (node (node (lf 96768634421388) (lf 130851414065166) (lf 96768634421388) (lf 96768634421388)) (lf 1126021967331868826) (lf 3227941) (lf 8855364989270316662824))) (node (node (node (lf 7526974222789667537028) (lf 17248124940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515697) (lf 137449960325156) (lf 1515697) (lf 1515697)) (lf 8255299691) (lf 3211639)) (node (node (lf 7969822190145161576584) (lf 15570313320) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 114912858267791) (lf 1684415537855774774) (lf 117660831105078)) (node (node (lf 161631833489447) (lf 1098955282677137420) (lf 161631833489447) (lf 161631833489447)) (lf 135804250415315) (lf 3187075) (lf 7600842268271616311320)) (node (node (lf 1071953480082833550) (lf 135247849619476) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16980353229) (lf 3522863) (lf 1144009971319881774)))) (node (node (node (node (lf 40133852274697) (lf 963883575726948406) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515685) (lf 1044917583901917206) (lf 1515685) (lf 1515685)) (lf 106390194915959185433296928) (lf 3408201)) (node (node (lf 927837191354318991) (lf 10805755926) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12027664488512367419458) (lf 16509747268) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 69826572574799) (lf 3359103)) (node (node (lf 120957017759898) (lf 76974940848136) (lf 120957017759898) (lf 120957017759898)) (lf 16174948559) (lf 69827377979499) (lf 963886881576763476)) (node (node (lf 97318121808009) (lf 9076545758776975998988) (lf 97318121808009) (lf 97318121808009)) (lf 8120901717) (lf 3211535) (lf 1144000075715231772))) (node (node (node (lf 900812294652502148) (lf 9298113888429124780108) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 2039993) (lf 945840589646626842) (lf 2039993) (lf 2039993)) (lf 876611) (lf 3391835)) (node (node (lf 1243039678521868309) (lf 1157533966891794468) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 99135754527527676485877828) (lf 135254024044626) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13577380161132323209264) (lf 963877532842246168)) (node (node (lf 7010483411371519295630) (lf 8560027915313891016712) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 119860996235458) (lf 16980599005) (lf 7822122127965194256400)) (node (node (lf 163834346455084) (lf 135249326424076) (lf 163834346455084) (lf 163834346455084)) (lf 67626341195859) (lf 3244315) (lf 9371873817837565493278))) (node (node (node (lf 42334217805837) (lf 1157502079175065608) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564847) (lf 11006410788) (lf 1564847) (lf 1564847)) (lf 1621361844068098120) (lf 3342697)) (node (node (lf 1253401) (lf 1318980) (lf 1253401) (lf 1253401)) (lf 51132458639373) (lf 16712114405) (lf 954870334661230632)) (node (node (lf 19596116005) (lf 127552476479496) (lf 19596116005) (lf 19596116005)) (lf 134154915848402) (lf 9445881521099197104318) (lf 9371873810140984098832)) (node (node (lf 7449600047) (lf 8781695092272004923406) (lf 7449600047) (lf 7449600047)) (lf 6241820749) (lf 3162407) (lf 9372062974519473537064))) (node (node (node (lf 1171471) (lf 725164211931660302) (lf 1171471) (lf 1171471)) (node (lf 2105521) (lf 9076843009546522525732) (lf 2105521) (lf 2105521)) (lf 2056427) (lf 3342711)) (node (node (lf 50029859676187) (lf 16375881844) (lf 50029859676187) (lf 50029859676187)) (lf 131405532684431) (lf 16645021910) (lf 954873085252239432)) (node (node (lf 1425575) (lf 82472767504396) (lf 1425575) (lf 1425575)) (lf 122609976631495) (lf 3252619) (lf 7527172385566955733016)) (node (node (lf 3288719401) (lf 15972810772) (lf 3288719401) (lf 3288719401)) (lf 6376054863) (lf 3408193) (lf 9371846805035894243374))))) (node (node (node (node (node (lf 17314627594) (lf 9298086850338686091310) (lf 17314627594) (lf 17314627594)) (node (lf 7583703057) (lf 738672806824542230) (lf 7583703057) (lf 7583703057)) (lf 14967070927) (lf 3178821)) (node (node (lf 43433863553039) (lf 1157560353694859278) (lf 43433863553039) (lf 43433863553039)) (node (lf 581699) (lf 127554489745446) (lf 581699) (lf 581699)) (lf 16174915757) (lf 3187075)) (node (node (lf 10671579275) (lf 16778535034) (lf 10671579275) (lf 10671579275)) (lf 1071978771065200782) (lf 113643749955258445145505848) (lf 1135017070347386952)) (node (node (lf 57727112241189) (lf 693631312992616460) (lf 57727112241189) (lf 57727112241189)) (lf 135804116066455) (lf 3350935) (lf 9372026936926361485336))) (node (node (node (lf 84122371432581) (lf 1144046255204073526) (lf 84122371432581) (lf 84122371432581)) (node (lf 65425170161703) (lf 115458787917846) (lf 65425170161703) (lf 65425170161703)) (lf 1826977) (lf 3408207)) (node (node (lf 82209907429036952849072136) (lf 88521021358106) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 963883583378350274) (lf 1126030756914511940) (lf 963883583378350274) (lf 963883583378350274)) (lf 13503584176538449985582) (lf 900827137522073616)) (node (node (lf 34636696870935) (lf 747672307484491784) (lf 34636696870935) (lf 34636696870935)) (lf 16174948553) (lf 16980599003) (lf 1135024766928781398)) (node (node (lf 6789194545579406164104) (lf 1044912086343778316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16711885015) (lf 3457297) (lf 9298113862040845713436))) (node (node (node (lf 1812062219) (lf 9150548944137946316878) (lf 1812062219) (lf 1812062219)) (node (lf 2056383) (lf 127553684439066) (lf 2056383) (lf 2056383)) (lf 15705342146) (lf 3514795)) (node (node (lf 47830836387863) (lf 1107975679092113444) (lf 47830836387863) (lf 47830836387863)) (node (lf 119310502125705) (lf 137454523727976) (lf 119310502125705) (lf 119310502125705)) (lf 16175194321) (lf 918841536836894748)) (node (node (lf 1318945) (lf 91268592222216) (lf 1318945) (lf 1318945)) (lf 64327135158341) (lf 69827243728991) (lf 8855220860888101011472)) (node (node (lf 4094009381) (lf 84671925010446) (lf 4094009381) (lf 4094009381)) (lf 121510733439131) (lf 3490077) (lf 9297942731852075089960))) (node (node (node (lf 95117487743109) (lf 10805641224) (lf 95117487743109) (lf 95117487743109)) (node (lf 17114325151) (lf 108862657576996) (lf 17114325151) (lf 17114325151)) (lf 136904835670185) (lf 3482023)) (node (node (lf 84628054252200188107194376) (lf 13288874054) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 120960239378572) (lf 2023543) (lf 927848737299611694)) (node (node (lf 11611185285) (lf 9002956938666584981512) (lf 11611185285) (lf 11611185285)) (lf 48934106587159) (lf 1056889) (lf 7895909108658213191704)) (node (node (lf 131403519221927) (lf 945846087204503572) (lf 131403519221927) (lf 131403519221927)) (lf 8389369885) (lf 3424553) (lf 7527172396562072010796)))) (node (node (node (node (lf 13020250244) (lf 9150548926545760272430) (lf 13020250244) (lf 13020250244)) (node (lf 16174686383) (lf 8781388851895389683734) (lf 16174686383) (lf 16174686383)) (lf 17114587351) (lf 3342661)) (node (node (lf 113810124972175) (lf 1056788) (lf 113810124972175) (lf 113810124972175)) (node (lf 46734412161093) (lf 137450094542886) (lf 46734412161093) (lf 46734412161093)) (lf 1080992568731861164) (lf 3342715)) (node (node (lf 981871590655615114) (lf 1157555961688080488) (lf 981871590655615114) (lf 981871590655615114)) (lf 7583965263) (lf 136905775325369) (lf 1117004865827602499)) (node (node (lf 97318121824421) (lf 8781388846397831544844) (lf 97318121824421) (lf 97318121824421)) (lf 9076770979996205891734) (lf 3514795) (lf 7526983236581629083676))) (node (node (node (lf 110512261111941) (lf 9150512912042392404040) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825655833) (lf 135249997512726) (lf 3825655833) (lf 3825655833)) (lf 1810593) (lf 3195219)) (node (node (lf 114908697059469) (lf 17248239642) (lf 114908697059469) (lf 114908697059469)) (node (lf 1646665) (lf 134153707094086) (lf 1646665) (lf 1646665)) (lf 140203773485263) (lf 1135014318145765392)) (node (node (lf 86441664369572614550798358) (lf 7748308125674411048968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 50033618231379) (lf 1144052860663447770) (lf 1144046259834699888)) (node (node (lf 8560118009301034123400) (lf 1125976880844406796) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14564368537) (lf 3293461) (lf 7895963155152276619294))) (node (node (node (lf 10403029131) (lf 9372026969911710318676) (lf 10403029131) (lf 10403029131)) (node (lf 4094009373) (lf 137449289236506) (lf 4094009373) (lf 4094009373)) (lf 2007269) (lf 3228003)) (node (node (lf 1252047979033116695) (lf 11141390374) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1044953874766045382) (lf 135256305746036) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 132506789224625) (lf 878297595452440606)) (node (node (lf 270353) (lf 891787497708224520) (lf 270353) (lf 270353)) (lf 102762974726248130400632852) (lf 140204578889967) (lf 7527172381168909221904)) (node (node (lf 11879686309) (lf 108861181181966) (lf 11879686309) (lf 11879686309)) (lf 999920078253867162) (lf 3522847) (lf 7600959370658021179432))) (node (node (node (lf 112711552835717) (lf 1157559253780561928) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564849) (lf 130852890460196) (lf 1564849) (lf 1564849)) (lf 1117020815994978472) (lf 3309941)) (node (node (lf 828750302635278472) (lf 17248698450) (lf 828750302635278472) (lf 828750302635278472)) (lf 12322848423588720590862) (lf 69826975031351) (lf 1116988373153112110)) (node (node (lf 30239724216359) (lf 76970377510924) (lf 30239724216359) (lf 30239724216359)) (lf 65426781003799) (lf 2105593) (lf 7379454317788934766616)) (node (node (lf 131404458745999) (lf 1125990074983677972) (lf 131404458745999) (lf 131404458745999)) (lf 14832804045) (lf 3309867) (lf 927837185984872494)))) (node (node (node (node (lf 90169349832837) (lf 9372062977818008420398) (lf 90169349832837) (lf 90169349832837)) (node (lf 11879653521) (lf 891795194289618966) (lf 11879653521) (lf 11879653521)) (lf 17114587295) (lf 3260743)) (node (node (lf 783713206245908618) (lf 738678859641421846) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1459212463857246274) (lf 15570108484) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1957999) (lf 3441021)) (node (node (lf 85837127663781805736280076) (lf 1157560360539963508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7583965201) (lf 9445854497302006923448) (lf 981897981551394894)) (node (node (lf 97318121824393) (lf 8560036924712169029644) (lf 97318121824393) (lf 97318121824393)) (lf 5973401673) (lf 3211529) (lf 7822194192156302082076))) (node (node (node (lf 756688309946753156) (lf 9298276015816687157320) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8120639513) (lf 91269800181786) (lf 8120639513) (lf 8120639513)) (lf 2105553) (lf 3342675)) (node (node (lf 7674638256168252850312) (lf 747687708901818404) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 40136939708425) (lf 127557442535506) (lf 40136939708425) (lf 40136939708425)) (lf 1080995317913600174) (lf 900827138058944536)) (node (node (lf 122606218076311) (lf 738665110243147784) (lf 122606218076311) (lf 122606218076311)) (lf 1522266157846519874) (lf 114852675792889672658288700) (lf 7379382255796850196496)) (node (node (lf 7181017099) (lf 127552744914956) (lf 7181017099) (lf 7181017099)) (lf 1794139) (lf 3293463) (lf 9371729702649489375262))) (node (node (node (lf 24740957921293) (lf 9372081028500401651824) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309039) (lf 91270471270436) (lf 4228309039) (lf 4228309039)) (lf 66528037642281) (lf 3178857)) (node (node (lf 14362542231) (lf 1157559255793827878) (lf 14362542231) (lf 14362542231)) (node (lf 1044953874766045320) (lf 9076897078030818508882) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1675407239156768852) (lf 963877533244899358)) (node (node (lf 1319057) (lf 1107960283043233800) (lf 1319057) (lf 1319057)) (lf 1098999269854716114) (lf 140204310388927) (lf 9150485859658302554128)) (node (node (lf 1433647) (lf 134149948997646) (lf 1433647) (lf 1433647)) (lf 1810525) (lf 3260709) (lf 9150512894450206359592))) (node (node (node (lf 7527046280383705464964) (lf 1157552656979132428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515681) (lf 8781596025174830497828) (lf 1515681) (lf 1515681)) (lf 909419) (lf 3252619)) (node (node (lf 972878685320454280) (lf 17248878696) (lf 972878685320454280) (lf 972878685320454280)) (lf 131405666967695) (lf 140204444672215) (lf 131954482479158)) (node (node (lf 161631833538599) (lf 1107962482066096140) (lf 161631833538599) (lf 161631833538599)) (lf 119311441748119) (lf 3195139) (lf 9371729699350954491928)) (node (node (lf 1071961176731410574) (lf 13288128532) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14832738461) (lf 3359031) (lf 7600959373956556062766)))) (node (node (node (node (lf 40134926016521) (lf 1117005965339246646) (lf 40134926016521) (lf 40134926016521)) (node (lf 2007225) (lf 1107967979624628246) (lf 2007225) (lf 2007225)) (lf 1827037) (lf 3424585)) (node (node (lf 927837191354310794) (lf 1044923634303172630) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1468216364308684866) (lf 16778215492) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 69826572574767) (lf 3383707)) (node (node (lf 990879889489084556) (lf 7748263089678137262088) (lf 990879889489084556) (lf 990879889489084556)) (lf 14027448465) (lf 69827377979483) (lf 1080980471888609364)) (node (node (lf 128104984289445) (lf 9224119711366920847372) (lf 128104984289445) (lf 128104984289445)) (lf 5973286937) (lf 3244303) (lf 7527172387765978988572))) (node (node (node (lf 900812294652559497) (lf 9371900864724097204300) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416524441) (lf 108861986488346) (lf 12416524441) (lf 12416524441)) (lf 23757406274) (lf 3318163)) (node (node (lf 151738241974293) (lf 11007172644) (lf 151738241974293) (lf 151738241974293)) (node (lf 99135164195684672269221896) (lf 137453047332946) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13577380161132323012656) (lf 981891931351760920)) (node (node (lf 8191075032088930599054) (lf 8781388844198808289288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 119861130453186) (lf 16980549853) (lf 6346391609265000529936)) (node (node (lf 1342130966160048138) (lf 137448349712396) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 52232909905947) (lf 3375389) (lf 9372026940224896368670))) (node (node (node (lf 9887797112474236461066) (lf 725162012505718792) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1564831) (lf 945846087204765732) (lf 1564831) (lf 1564831)) (lf 1621361844068098088) (lf 3244399)) (node (node (lf 13745439023113) (lf 1056836) (lf 13745439023113) (lf 13745439023113)) (lf 1495245659191222340) (lf 16712114389) (lf 963877533915988008)) (node (node (lf 19596148773) (lf 130851011411976) (lf 19596148773) (lf 19596148773)) (lf 134155184283858) (lf 9445881518900173848766) (lf 9372026932528314974224)) (node (node (lf 7449468943) (lf 10066509844) (lf 7449468943) (lf 7449468943)) (lf 8389369941) (lf 3211559) (lf 7600842279266732589100))) (node (node (node (lf 17043571204107) (lf 1157516373229092878) (lf 17043571204107) (lf 17043571204107)) (node (lf 2105505) (lf 9076897052742051069988) (lf 2105505) (lf 2105505)) (lf 16846282987) (lf 3375481)) (node (node (lf 50029725442059) (lf 17248977012) (lf 50029725442059) (lf 50029725442059)) (lf 131406606491791) (lf 17047675094) (lf 963880284506996808)) (node (node (lf 1384489) (lf 7748308127873434304524) (lf 1384489) (lf 1384489)) (lf 122609976631447) (lf 3260675) (lf 8855337958876459368472)) (node (node (lf 3288702993) (lf 16375513108) (lf 3288702993) (lf 3288702993)) (lf 6376054815) (lf 3440961) (lf 9371864819434403758126))))) (node (node (node (node (node (lf 1138821) (lf 9371873826633658515502) (lf 1138821) (lf 1138821)) (node (lf 11879702701) (lf 90170020102166) (lf 11879702701) (lf 11879702701)) (lf 17114587355) (lf 3195205)) (node (node (lf 43433863667727) (lf 88520752545812) (lf 43433863667727) (lf 43433863667727)) (node (lf 680003) (lf 130853024677926) (lf 680003) (lf 680003)) (lf 15369609389) (lf 3219847)) (node (node (lf 120407194820747) (lf 16778272890) (lf 120407194820747) (lf 120407194820747)) (lf 1071978770998018190) (lf 113643749955257345633878072) (lf 1144024264971190339)) (node (node (lf 57727112241161) (lf 84671790792716) (lf 57727112241161) (lf 57727112241161)) (lf 9076798002144061571270) (lf 3416479) (lf 6346391615862070296604))) (node (node (node (lf 110510650499205) (lf 1144050653250650166) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633159703) (lf 127553416003606) (lf 65424633159703) (lf 65424633159703)) (lf 1810649) (lf 3457359)) (node (node (lf 82209907429036952849055752) (lf 10335035418) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 113263121064130) (lf 115462009143366) (lf 113263121064130) (lf 113263121064130)) (lf 140203907735787) (lf 954870333050617872)) (node (node (lf 34636696870927) (lf 9126969352) (lf 34636696870927) (lf 34636696870927)) (lf 14027399313) (lf 17114816747) (lf 1144031966183538774)) (node (node (lf 8560118009301034123428) (lf 1071933684510654476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14564384921) (lf 3490065) (lf 9372026939125384740892))) (node (node (node (lf 122891) (lf 9371909873022863589454) (lf 122891) (lf 122891)) (node (lf 16845889691) (lf 130852219371546) (lf 16845889691) (lf 16845889691)) (lf 1908965) (lf 3539297)) (node (node (lf 47832447000599) (lf 1157560355171254308) (lf 47832447000599) (lf 47832447000599)) (node (lf 128106595147913) (lf 134156391448686) (lf 128106595147913) (lf 128106595147913)) (lf 16175194289) (lf 963877533110681628)) (node (node (lf 270367) (lf 8560036922513145774088) (lf 270367) (lf 270367)) (lf 46734814781461) (lf 115457138711704186634747966) (lf 9371729694952907980816)) (node (node (lf 3020201997) (lf 90169483231246) (lf 3020201997) (lf 3020201997)) (lf 138003676356819) (lf 3359007) (lf 9371729708147047514152))) (node (node (node (lf 112709673787525) (lf 9127862280) (lf 112709673787525) (lf 112709673787525)) (node (lf 499761) (lf 8560181053094384680996) (lf 499761) (lf 499761)) (lf 1117024664621449416) (lf 3506545)) (node (node (lf 101715094462601) (lf 13288611910) (lf 101715094462601) (lf 101715094462601)) (lf 1695823) (lf 69827109511255) (lf 954870335063883822)) (node (node (lf 15369347237) (lf 8781695088973470040072) (lf 15369347237) (lf 15369347237)) (lf 52232641470535) (lf 1056881) (lf 6198817661073102192664)) (node (node (lf 131403519221903) (lf 1071946878649925652) (lf 131403519221903) (lf 131403519221903)) (lf 14832853205) (lf 3162411) (lf 8855364991469339918380)))) (node (node (node (node (lf 9463472261) (lf 9371909855430677545006) (lf 9463472261) (lf 9463472261)) (node (lf 11879686313) (lf 9076536757075279380502) (lf 11879686313) (lf 11879686313)) (lf 14967038111) (lf 3162439)) (node (node (lf 113811198713999) (lf 2105364) (lf 113811198713999) (lf 113811198713999)) (node (lf 11953868503918762827842) (lf 8781695105466144456742) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1135039063197843628) (lf 3375485)) (node (node (lf 15944730714125) (lf 1157559260223012968) (lf 15944730714125) (lf 15944730714125)) (lf 5436448841) (lf 136905641238745) (lf 1144026463994478659)) (node (node (lf 101716168335525) (lf 747674508521160716) (lf 101716168335525) (lf 101716168335525)) (lf 9076798002144061472918) (lf 3547567) (lf 7895918118056491204636))) (node (node (node (lf 92919001391241) (lf 9371873840927309676616) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639543) (lf 137449020801046) (lf 8120639543) (lf 8120639543)) (lf 1777873) (lf 3227987)) (node (node (lf 114908697059465) (lf 945844442769276954) (lf 114908697059465) (lf 114908697059465)) (node (lf 44535120453701) (lf 135253218738246) (lf 44535120453701) (lf 44535120453701)) (lf 140203773255855) (lf 711652308504789016)) (node (node (lf 86441664369572614550798350) (lf 7305604282303086018568) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12470404365078758056002) (lf 2072701) (lf 1144050653250650179)) (node (node (lf 8560118009301034107016) (lf 108861046964236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 16711885001) (lf 3326229) (lf 7527046288075924013086))) (node (node (node (lf 10403045515) (lf 9372026971011221946454) (lf 10403045515) (lf 10403045515)) (node (lf 8389107757) (lf 8560235090792355086362) (lf 8389107757) (lf 8389107757)) (lf 1876133) (lf 3260771)) (node (node (lf 118208171548823) (lf 17248337958) (lf 118208171548823) (lf 118208171548823)) (node (lf 972891882211819656) (lf 137455329034356) (lf 972891882211819656) (lf 972891882211819656)) (lf 9445818464106941382832) (lf 900827138461597726)) (node (node (lf 1319071) (lf 9127362568) (lf 1319071) (lf 1319071)) (lf 102762974726248130400518164) (lf 140204578889951) (lf 7822320286348798918672)) (node (node (lf 11879686285) (lf 115458251046926) (lf 11879686285) (lf 11879686285)) (lf 1126021967399051418) (lf 3178789) (lf 9371846801737359360040))) (node (node (node (lf 112711552966797) (lf 141296639574028) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564833) (lf 134151425392676) (lf 1564833) (lf 1564833)) (lf 1117024664621220008) (lf 3342709)) (node (node (lf 972865490711134344) (lf 15570108449) (lf 972865490711134344) (lf 972865490711134344)) (lf 12322920488879407095822) (lf 1684415537923154006) (lf 1135014320159031342)) (node (node (lf 1324087980348211239) (lf 9395404812) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 65426780905495) (lf 2105585) (lf 7895963151853741735960)) (node (node (lf 855780697969049742) (lf 11140382740) (lf 855780697969049742) (lf 855780697969049742)) (lf 16980353237) (lf 3326251) (lf 963865983540707374)))) (node (node (node (node (lf 1122313) (lf 963880277192015926) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 10066886678) (lf 16174686377) (lf 16174686377)) (lf 778321) (lf 3293511)) (node (node (lf 927828394321764490) (lf 747686058896179222) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1630279) (lf 15972810820) (lf 1630279) (lf 1630279)) (lf 69826572574827) (lf 3473789)) (node (node (lf 121506572230797) (lf 5534653800828964536328) (lf 121506572230797) (lf 121506572230797)) (lf 14027448525) (lf 9445854496202495295672) (lf 1117005965339246659)) (node (node (lf 101716168335497) (lf 8781397853597086302220) (lf 101716168335497) (lf 101716168335497)) (lf 8120901719) (lf 3326217) (lf 900805692213346332))) (node (node (node (lf 900803498022609028) (lf 9372062992111659581512) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1515689) (lf 891797393312874522) (lf 1515689) (lf 1515689)) (lf 1712289) (lf 3391829)) (node (node (lf 7674638256168252833928) (lf 1157516374705487908) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 57729259986953) (lf 130855977467986) (lf 57729259986953) (lf 57729259986953)) (lf 1144045712696787118) (lf 918817891968114712)) (node (node (lf 105014032031887) (lf 7305649318299359805448) (lf 105014032031887) (lf 105014032031887)) (lf 120410953392339) (lf 14020102025498824769596) (lf 5829873768000938803216)) (node (node (lf 7181033483) (lf 130851279847436) (lf 7181033483) (lf 7181033483)) (lf 67626206978131) (lf 3326231) (lf 900806791724974110))) (node (node (node (lf 42333143965709) (lf 1319041) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309023) (lf 8781397866791225835556) (lf 4228309023) (lf 4228309023)) (lf 62129453998121) (lf 3211625)) (node (node (lf 117658348617879) (lf 141300532297796) (lf 117658348617879) (lf 117658348617879)) (lf 1679437) (lf 204517216788564) (lf 1135014319085289502)) (node (node (lf 1351717) (lf 108860778528776) (lf 1351717) (lf 1351717)) (lf 120960776315090) (lf 9445881521099734106334) (lf 9298059812248247402512)) (node (node (lf 3154436111) (lf 135249460641806) (lf 3154436111) (lf 3154436111)) (lf 6241869901) (lf 3309861) (lf 9150666016837537234984))) (node (node (node (lf 7527046286980976582794) (lf 1157559254048997388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2105529) (lf 9002956954059747770404) (lf 2105529) (lf 2105529)) (lf 1007723) (lf 3277175)) (node (node (lf 1269787) (lf 15973228654) (lf 1269787) (lf 1269787)) (lf 131406606491847) (lf 139654621749462) (lf 139651063988278)) (node (node (lf 11678318759) (lf 6051207673089068548108) (lf 11678318759) (lf 11678318759)) (lf 135804250415303) (lf 3219847) (lf 900803493190090776)) (node (node (lf 1071961176664227982) (lf 14093533204) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6376087639) (lf 3506487) (lf 8855337970971087274030)))) (node (node (node (node (lf 40134926082057) (lf 1144027563506122806) (lf 40134926082057) (lf 40134926082057)) (node (lf 2007205) (lf 108861718052886) (lf 2007205) (lf 2007205)) (lf 1827033) (lf 3391821)) (node (node (lf 1187857) (lf 1157552657650221078) (lf 1187857) (lf 1187857)) (node (lf 1468220762355195970) (lf 1071984262045827140) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 62129856700463) (lf 3539327)) (node (node (lf 120957017759884) (lf 9002641686692668473352) (lf 120957017759884) (lf 120957017759884)) (lf 14027432137) (lf 1702428837122228314) (lf 1144030862041055299)) (node (node (lf 128104447385737) (lf 891789696731480076) (lf 128104447385737) (lf 128104447385737)) (lf 8120901657) (lf 3293455) (lf 7822338307344378200092))) (node (node (node (lf 1138699) (lf 9372026965513663807564) (lf 1138699) (lf 1138699)) (node (lf 16711622825) (lf 7748524308352129875994) (lf 16711622825) (lf 16711622825)) (lf 1925349) (lf 3375457)) (node (node (lf 151738242007061) (lf 17248321572) (lf 151738242007061) (lf 151738242007061)) (node (lf 128107132035271) (lf 130857453863016) (lf 128107132035271) (lf 128107132035271)) (lf 111225898279995991730552880) (lf 1143997876692082712)) (node (node (lf 8191210140627843104918) (lf 9076536749378697986056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1744981) (lf 1153060609606975708) (lf 7379409277394614468624)) (node (node (lf 163834346438666) (lf 9076870017950147264524) (lf 163834346438666) (lf 163834346438666)) (lf 67626072694811) (lf 3391773) (lf 7379481348182792060968))) (node (node (node (lf 95117487743115) (lf 725164211529007112) (lf 95117487743115) (lf 95117487743115)) (node (lf 2089151) (lf 1044925280483311652) (lf 2089151) (lf 2089151)) (lf 1621357445551554600) (lf 3285391)) (node (node (lf 48929945346069) (lf 2105412) (lf 48929945346069) (lf 48929945346069)) (lf 1495245659191222284) (lf 16980549845) (lf 1080971124227833896)) (node (node (lf 11611218085) (lf 134149546344456) (lf 11611218085) (lf 11611218085)) (lf 134155184308437) (lf 2105473) (lf 5829873772398985314328)) (node (node (lf 61026049777679) (lf 10334978068) (lf 61026049777679) (lf 61026049777679)) (lf 6241820701) (lf 3260711) (lf 8855220876281263800364))) (node (node (node (lf 25839664226315) (lf 10805690382) (lf 25839664226315) (lf 25839664226315)) (node (lf 1153025970560958624) (lf 11140628518) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 16175161549) (lf 3408249)) (node (node (lf 1270064574820999178) (lf 16510099574) (lf 1270064574820999178) (lf 1270064574820999178)) (lf 1071978771065200838) (lf 2039929) (lf 981894683016511560)) (node (node (lf 26940786663461) (lf 8781325796003048243212) (lf 26940786663461) (lf 26940786663461)) (lf 135804116164807) (lf 3293443) (lf 9298059816646293913624)) (node (node (lf 7583703085) (lf 16509747220) (lf 7583703085) (lf 7583703085)) (lf 6375989279) (lf 3506497) (lf 7822347324439237607470))))) (node (node (node (node (node (lf 1597573) (lf 8855392014166615818286) (lf 1597573) (lf 1597573)) (node (lf 11879702697) (lf 7748371183765775745046) (lf 11879702697) (lf 11879702697)) (lf 14967070879) (lf 3260741)) (node (node (lf 9961593105864873598986) (lf 270356) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1630403) (lf 134151559610406) (lf 1630403) (lf 1630403)) (lf 1135039063198040268) (lf 3244411)) (node (node (lf 14698143899) (lf 17249026170) (lf 14698143899) (lf 14698143899)) (lf 1712209) (lf 136905775554793) (lf 1144024269602144328)) (node (node (lf 57727112224777) (lf 6125057699778824273932) (lf 57727112224777) (lf 57727112224777)) (lf 8191327264458147414166) (lf 3449251) (lf 711654506655629340))) (node (node (node (lf 92919001325701) (lf 1144052852273938486) (lf 92919001325701) (lf 92919001325701)) (node (lf 11437260579666835849238) (lf 130851950936086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1810641) (lf 3490127)) (node (node (lf 79724190736521) (lf 10805788698) (lf 79724190736521) (lf 79724190736521)) (node (lf 117661167575234) (lf 127556637229126) (lf 117661167575234) (lf 117661167575234)) (lf 140203907735759) (lf 963877532305375248)) (node (node (lf 52228882882575) (lf 7305586267904576503816) (lf 52228882882575) (lf 52228882882575)) (lf 16174948497) (lf 17114816731) (lf 1144034160575987779)) (node (node (lf 8560081976655523119240) (lf 1098955282677530636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14564368585) (lf 3178773) (lf 756691602441043998))) (node (node (node (lf 221195) (lf 9150666037728258162766) (lf 221195) (lf 221195)) (node (lf 2056347) (lf 134150754304026) (lf 2056347) (lf 2056347)) (lf 16443580645) (lf 3162467)) (node (node (lf 47832447049751) (lf 91270270189606) (lf 47832447049751) (lf 47832447049751)) (node (lf 128107132035209) (lf 135255903092846) (lf 128107132035209) (lf 128107132035209)) (lf 16175145169) (lf 1144000075715338268)) (node (node (lf 270365) (lf 8781397851398063046664) (lf 270365) (lf 270365)) (lf 64327135158293) (lf 115457138711704186634616894) (lf 900799095143579664)) (node (node (lf 11068316686594672459788) (lf 91268994875406) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 138003407855771) (lf 3408159) (lf 963862685005824040))) (node (node (node (lf 95118293082253) (lf 17248092168) (lf 95118293082253) (lf 95118293082253)) (node (lf 96718788214909369626001440) (lf 115459727441956) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1117024664621449384) (lf 3178869)) (node (node (lf 119307280507017) (lf 17248600134) (lf 119307280507017) (lf 119307280507017)) (lf 44535523106831) (lf 69827109511223) (lf 963877534318641198)) (node (node (lf 1026915284316102788) (lf 78074720927756) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 65426781003847) (lf 2105599) (lf 7379409281792660979736)) (node (node (lf 131404458746023) (lf 1098968476816801812) (lf 131404458746023) (lf 131404458746023)) (lf 14832853197) (lf 3195179) (lf 9371873825534146887724)))) (node (node (node (node (lf 11074084997) (lf 9150666020136072118318) (lf 11074084997) (lf 11074084997)) (node (lf 11879686289) (lf 91269531746326) (lf 11879686289) (lf 11879686289)) (lf 17114587343) (lf 3211591)) (node (node (lf 96217938911371) (lf 141302814277652) (lf 96217938911371) (lf 96217938911371)) (node (lf 1459208065542299714) (lf 13288128580) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1135035764260307116) (lf 3391869)) (node (node (lf 33537051025421) (lf 1157560359734657128) (lf 33537051025421) (lf 33537051025421)) (lf 5436448785) (lf 9445854497302812360920) (lf 1144026468625399884)) (node (node (lf 92919941079177) (lf 91268860657676) (lf 92919941079177) (lf 92919941079177)) (lf 9076798001593970114710) (lf 3383707) (lf 7379454319987958022172))) (node (node (node (lf 110511187435657) (lf 9150539933640156676168) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541145) (lf 9002956946363166375958) (lf 3825541145) (lf 3825541145)) (lf 2105561) (lf 3277139)) (node (node (lf 97316510998665) (lf 1157559254988521498) (lf 97316510998665) (lf 97316510998665)) (node (lf 48933166964805) (lf 137452242026566) (lf 48933166964805) (lf 48933166964805)) (lf 1144046262788374734) (lf 878288798956634136)) (node (node (lf 86441664369572614550765582) (lf 84671522357256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1522263958689046594) (lf 68727732084797) (lf 1144052856904466556)) (node (node (lf 3154485259) (lf 7748524300655548481548) (lf 3154485259) (lf 3154485259)) (lf 14564270233) (lf 3227927) (lf 7600842271570151194654))) (node (node (node (lf 1155085) (lf 9372026973210245202010) (lf 1155085) (lf 1155085)) (node (lf 8389107741) (lf 9003056027753991962650) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 3309923)) (node (node (lf 10604445847) (lf 1044926383820439590) (lf 10604445847) (lf 10604445847)) (node (lf 1044949476249747592) (lf 137455463252086) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007157) (lf 918841536971112478)) (node (node (lf 1319069) (lf 1044909887320522760) (lf 1319069) (lf 1319069)) (lf 134704738771155) (lf 140204578824415) (lf 7896107262643771342864)) (node (node (lf 11611185293) (lf 127552879132686) (lf 11611185293) (lf 11611185293)) (lf 1126020867820241050) (lf 3195173) (lf 9371864816135868874792))) (node (node (node (lf 6346382602072256233604) (lf 10805673996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2105535) (lf 135250937036836) (lf 2105535) (lf 2105535)) (lf 1925227) (lf 3162487)) (node (node (lf 972878685320454294) (lf 15570575464) (lf 972878685320454294) (lf 972878685320454294)) (lf 131405666967751) (lf 1684412239320891446) (lf 116561319460918)) (node (node (lf 161631296618535) (lf 945832893064839180) (lf 161631296618535) (lf 161631296618535)) (lf 119311441748167) (lf 3162371) (lf 7379472332187444281368)) (node (node (lf 1071961176731410598) (lf 557076) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14832803997) (lf 3457325) (lf 1116988373153005614)))) (node (node (node (node (lf 22541666230281) (lf 1144024264971190326) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 945838390623371286) (lf 16174686353) (lf 16174686353)) (lf 729169) (lf 3342663)) (node (node (lf 927837190414786698) (lf 88520752922646) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 47834058006599) (lf 16375513156) (lf 47834058006599) (lf 47834058006599)) (lf 62129856929839) (lf 3506557)) (node (node (lf 87971467575436) (lf 6124949611188743929864) (lf 87971467575436) (lf 87971467575436)) (lf 14027448521) (lf 2056315) (lf 1135020368882270286)) (node (node (lf 128104447402121) (lf 9002758782482003574796) (lf 128104447402121) (lf 128104447402121)) (lf 5973385289) (lf 3293453) (lf 963856087936057372))) (node (node (node (lf 900812294115631236) (lf 9371873843126332932172) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1515673) (lf 10335322138) (lf 1515673) (lf 1515673)) (lf 9445732885817342951584) (lf 3424597)) (node (node (lf 46731190542357) (lf 90170758561828) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259970569) (lf 134154512400466) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 927825091357073432)) (node (node (lf 122606218076303) (lf 90169080578056) (lf 122606218076303) (lf 122606218076303)) (lf 117661972979906) (lf 16980599029) (lf 7379400270195359711248)) (node (node (lf 163830319906826) (lf 134149814779916) (lf 163830319906826) (lf 163830319906826)) (lf 51133398278171) (lf 3408153) (lf 7896107270340352737310))) (node (node (node (lf 42334217707533) (lf 141302814277665) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341855) (lf 891802890871013412) (lf 8523341855) (lf 8523341855)) (lf 66527500509225) (lf 3309929)) (node (node (lf 14362591383) (lf 557089) (lf 14362591383) (lf 14362591383)) (lf 44535388872717) (lf 204517485224020) (lf 900827139132686376)) (node (node (lf 160531650773029) (lf 115457848393736) (lf 160531650773029) (lf 160531650773029)) (lf 1098999269854716114) (lf 9445881521099733975230) (lf 9371864802941729341456)) (node (node (lf 7449468967) (lf 137448483930126) (lf 7449468967) (lf 7449468967)) (lf 8389369947) (lf 3326245) (lf 9372026945722454507560))) (node (node (node (lf 7527046286980976582788) (lf 1157507577135939598) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450145) (lf 8781695104366632828964) (lf 1450145) (lf 1450145)) (lf 1958123) (lf 3309943)) (node (node (lf 17044376608779) (lf 17248927854) (lf 17044376608779) (lf 17044376608779)) (lf 122609439662223) (lf 17047683319) (lf 927851487487967304)) (node (node (lf 1376423) (lf 675616914483101708) (lf 1376423) (lf 1376423)) (lf 119311441649815) (lf 3227907) (lf 1143997876691976216)) (node (node (lf 1450033) (lf 15570108436) (lf 1450033) (lf 1450033)) (lf 6376087583) (lf 3350935) (lf 9150485876150976970798)))) (node (node (node (node (lf 1188989886728896521) (lf 1144030862041055286) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16376070308) (lf 7748524306153106620438) (lf 16376070308) (lf 16376070308)) (lf 1827025) (lf 3440973)) (node (node (lf 9346855575561) (lf 1157559254720086038) (lf 9346855575561) (lf 9346855575561)) (node (lf 1468220762757849154) (lf 1108013059601662020) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 69826438094895) (lf 878285499884830736)) (node (node (lf 1302559) (lf 9076428662987640897544) (lf 1302559) (lf 1302559)) (lf 16174948557) (lf 1702429936633856090) (lf 1144030866671910996)) (node (node (lf 128104984289417) (lf 9395798028) (lf 128104984289417) (lf 128104984289417)) (lf 14564384981) (lf 3375377) (lf 9298077833243826683932))) (node (node (node (lf 1812045835) (lf 9372062994310682837068) (lf 1812045835) (lf 1812045835)) (node (lf 16711622809) (lf 8560181047596826542106) (lf 16711622809) (lf 16711622809)) (lf 1876163) (lf 3408225)) (node (node (lf 1237015) (lf 1044925284308811812) (lf 1237015) (lf 1237015)) (node (lf 114912455614601) (lf 134155988795496) (lf 114912455614601) (lf 114912455614601)) (lf 13577380161131920359472) (lf 878288799225069596)) (node (node (lf 8191210140627843104910) (lf 747672309497905160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 64327403610195) (lf 2089087) (lf 7526983229984559317008)) (node (node (lf 163834346455050) (lf 9529622542) (lf 163834346455050) (lf 163834346455050)) (lf 12765696389844770185242) (lf 3440925) (lf 8855220874082240544808))) (node (node (node (lf 112709673787531) (lf 738678858701897736) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819226783) (lf 1071946878650187812) (lf 12819226783) (lf 12819226783)) (lf 1621361843598065704) (lf 3441009)) (node (node (lf 84628054252200188107210772) (lf 141302814277700) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 14027432077) (lf 16443547861) (lf 1135014319756378152)) (node (node (lf 95119098552453) (lf 135249057988616) (lf 95119098552453) (lf 95119098552453)) (lf 1761367) (lf 1056895) (lf 702645108377616408)) (node (node (lf 91277957943850287122137102) (lf 90164517175316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8389369933) (lf 3309863) (lf 9371729710346070769708))) (node (node (node (lf 25840603766799) (lf 17248141326) (lf 25840603766799) (lf 25840603766799)) (node (lf 1597507) (lf 108862791794726) (lf 1597507) (lf 1597507)) (lf 16175161517) (lf 3424633)) (node (node (lf 10671595675) (lf 17248993398) (lf 10671595675) (lf 10671595675)) (lf 999913480378695822) (lf 66528440393833) (lf 1080973874818842696)) (node (node (lf 31338833174565) (lf 9002686724887965515788) (lf 31338833174565) (lf 31338833174565)) (lf 118211661586583) (lf 3318163) (lf 9371846792941266337816)) (node (node (lf 3288670225) (lf 16778215444) (lf 3288670225) (lf 3288670225)) (lf 8523603999) (lf 3522881) (lf 8043708253324154880046))))))
set_option maxRecDepth 524288 in
private def p19128 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d7423c867f0f42019c3ab814b04060c4c25f86650b161694050807903e60c0c3fd8083106d19fe2b3856910821574137814707c6093c29a86970b16170c08980f50491105e2b4856d091a15ac2b3883f108220f42ae82310402114c33f80670f420f8c12787770a6a105c34a84bf0cc31624330467f8ad6159c41f856d107a114c10082310aba10bc13d82750eae0c4c25f865f0b0e19fc282839d0f0303cc3c048218ad209d42b6848d039e1246267821e891b124421e848c903f09e40e8481d8ad6159c27b48178ad615a422584e08fc3111423247c9801a002a3ccc37f01a5071e582860c8057159c2b588250ad2209c21784290056071c222844b121a13441ae881e8eef093c1f185050a6a19f4348868e8deb1754304c63b0c11071e0e385670dea110a015c1c70ace1bd40fe85670ada208c2b5882508a2205c22987c9089e071c37a82750056113410f402b8ada15a413c82750912121c0ae81ad0056002c0308b3c87af1a0434941fd8896110a0e3c5670ad620942b6882304f209d41378477038e07f41eb844f08a61f240d681a502f22bf40f943d783fa071c21e856b0ad211e444884e10ada10bc21488f308ce11941aa804f099e159c37a826f0492012c1eb802b00150f5e07a85670ad620942b488270aba10cc217827b04ea03cc1668777029208cc1ce85050cfa19fc2c285870b7a1a3c32f83d702021e643a4c3e3049e044a1ebc5670ada208c2b488270dea1574410833b07ae0a8429a881d04ca0c2c25f41fd887a15ac2b481c7112213842b6843304f207440fe41c78ace15ac4128569104e071c26784d115ae207a2f7c43d0ada15ac2b4843308ce05740fecb490921071e0fe821d038d07f610e8748838f013c2b3856b104a15b44118569104e15742178429112205540e787e103fa09340e385ef06ba162440f869509a20f6c29a489184ea087a43ac28f0c0710ec301886b8d06191a3a4c567085209ec08e879910ea224408688af0ace1bd4214827b112204743cc8749001621ac2b3842f04f609d456b800f103e03cc05b877690d721d42b3827916be23023a4c8750ace10cc13d827911a60134058886b02ee1d240c7805303a21f825afc1d1038a1f82469c8d30ace09e4137804d110207b40ea87f090d722042b3843304f609e443580b3013e1d225aec56d0ad211dc243462f866615ee001862f0cba15ea5adc13102152d66219842f001a0b4a5abc5d90b231a0c2c84b238ad2159c29583c702d917862f08b2305392d561bf82a896a701340054b518ace103c21b410384b6040c09f4b4f8ac60e541fa841885530a1c1544b4d863a0b3234cc26f084204fa31ec14f023118d620c86350699151e20c85470d3218f25a5c33707952d261f582e2968f05e40d14b45850e002a5a1c04b00dd046e2c3867e80db053c1f9806d023518d631f86910c691a6634d86988b7319cc2dc4b4188f2123a59fc47909152cf6106815d03a103c60a880f1085e09f259dc44508852ce6106827c81d705440754b3788f2110a078c15101e104e60a6825b02712cd62a584fa966711ec22142a3850e0a8a2a4c55f0a912cc631686730d0d2c7e2ed816e8c93192421d4b198bba16c632e85b08af30ef458c416d82d215b42b485670852108413c826f02da11ec29584af09620b940e981ed05f20f2c56a82890886239c226844511ba23cc2bc82b1163d185631d8614965f011c5938af8965b01140ea81be965722c42ec482f8ad610bc21484cf06ba0d2441745838b0617b2594c1b7164f15f42f54b258b061782591c5830c2d2c5e1428b168b331a142cc4b21850615b42b5846508ce0aac0bd8b1f853605bc58ec6150c76177a58dc57b00052c661428367162f0a7c199860f8c1e1a14315416d8ad2159c23c816d0a552c5614985718c0615c42b7c56f00052c4e14283430c99175e2c185d6962311cc5704331850a0cc2572c47315c92c3e582862895ff000c57f815a8b4f1a0c2d340fd807e043407e46318c7618c2326c43b06621934586c65d0c5d05b60b6842908420f2a2edc43b0bb61a143244b0b83ba05ca0b6c47902d92c260c1817095af10bc214835c9227043405e45758aea176c0b848c58c9a10ea458c6830b9915de339857690932b8c0de47d5814e1f0e02480968c97114c47945e989d6204a2f2c4e9109105b6144844302da23da2bcc8bd030623ca0b6c16904de09e40f7856b0ace112c226844509ee05b423981d70bca17a42bc864b0f861f544628183121d1f562b58b090dd610ea3e1c8c1030624322f2c47315ae22aa0b6c8dd04ea09e40b481a50faa15b42b4828102da22c4489890f08e6075c56b87bf0f86179422884d10ae2180c148416d8faa159c58488af08e6075c56b87c50bce139c2ba85db02d92c2627f88f28fab15b42b585670fb21f5424d87c0960f15dc0014b058d06180a27ac56b0ace0df427a4af395e6176a2bfc43b0c9e15f62bf857d00052c0e0ac8b0180062bfe2e686830add2bf6006844115f701240054af9808e06fa57bc29f15eb183c579c5750ae715cc0014af18c922bbe342860e95c310ec57081be95db19cc2f44aeb8af22ba6325843a95cf0dfc19d4ae595ae2b8e21d8ae18bd22b7e339864a95bb05cc2f38adb8d0a176a56cc04703ae11cc0df4ad7808e075c0df4ad58506239a196c2850659) (ReplayFast.packedGroup 6 0x9ec13c827504de006405f8029016a03c43ad8783005e019c02a885901b621b2017c43300ba197a014c05d086610a401482e300cd00a602e82d50052087404140298ace15b400a802f003202fc2b485670ada214c12783e30ad621442ae842f0852108413d827504de13441cc803101ea04f43dd80f9109e0f341e58517065214cc34985870c6e0d2c05b80288063159c2b5856d10a215a44298019017e093c1f1842f04f609d40148399028e08cc05b80e3082e0442014c0ef0f05009e19a8354803315a42b3856d10a6093c1f1855d04ea00642c2868f004e124429a40278ace15b400c85850052009c425402f95ae212a014c5670ada1a3c2b48853049e0f8c2b588510aba134429a4027885e10a410e835c8033159c2b6814700ba15ac428855d086610bc214827b04f216dc33e80270f060e7411980e101be005405b80b510961d6c00c883105a60d74267844f0a09009e217827b04ea03bc33e805d0ace15ac2b688510aba10cc13d8279005e21341ca80270eb602d408c802d0fae08c402f8502804f159c2b5856d10a200bc426812b005208c401387d68053159c2b6802f109a17e40a385690ace15b4429824f0aba19f42b58851072a04ac133863f085e09ec13a80f30062003c014821f099e1412018c5670ada1cac00585670ad615b442883950ad2214c1f1814700ba157401887bb07f6049420c40318ada159c210827b0056094c408808f0205009e13d8275085e03cc00a85670ad615b442883950c7e16842b4885307c6051c395855d0062009c418831108322d3c05183fb109e01e43dd8699020a002a017c5670ada17e42b48853049e051c2b588510aba03343dd802b045a095413385670ada171c0a3805d0ad62144219842f04f609e413a80f3005e04ac3ad802d016204642368079111e21cc0868128825701742b6856703fe07ec3eb8b3d0fd100be2b68567005e00c43ad81ff0fad0496187867f00cd0466016802f0b45017e2b3856d0ad62144274802a805300a401385a280bb159c2b6805f0f7606243c1805d018200aa02ec5670ada10a413d805d0e560494005804b02321e94267805f0f76013c095412580ba159c2b6872b0b1e002c2b3856d00be1eec214827b0092012c4408119115e04843d28125113d163e2b3856d0ad2214c2b58851085e10a4268835d109505b6025800a80bb159c2b5856d10a206243c180111122133c119839d0aba09e4006827502da06b422785050cf6163c2f9805f0f7601740b4802b01820954113405f80be159c2b6872b0016004413a821f043a133c2b3856b0ada21440c4878304660e742b4855d085e10a4210827b04f209d4137800d02da06b422784470a0a13842f7867d06aa16142de85c30f3204f22e1c5670ada06243c18149009e15a442980f501fe1d243d2416d801a06242b6856b0bf62d64223846680bf09ec024877680bb15b42b3872b0b86002c2b685690ace09ec13c826f0092012c0b681ed0d3220443dd807f0eb6017c02e848c8b8715b40c4856b04f209d4008800d034617ec5ac8467088e087a0b6c26f0092012c43d816d0491162e17c83f788ee12ba1abc477096106263e687a1017e013c2b685670e5609ec00580490096062434c87a50f760d5c095c02b0ad2159c2b68853049e0f8c0a3855d0852108412a87fb022616ec2e1858f0b16171434b812b0a660fdc28b83cd109d1fee12a85670ad615b4428822d0ad2214c12783e30aba10a421080f9109e0f3428b816d0a66089c34687cf8d3617ca092c5690ace15b4429824f07c609ec34c87bb017e15ac428855d08521084457888101f2049442783cd0a2e05b4299868d0b1e00ac2f9822d044d0d5e2b3856d04f61a642b488530ad621442178429099e1344425835701ae159c2b6827b0d321eec19a884f01f222aa3e6c42f04f609d400680f2831310a413d81888f4309ec13a842f01dd19fe219865f88520b8a2d1c56d0ace168c228867e8b4715b42b3865f106116262c485a28f031a6c2e243d787ae18da338c6850ce11dde02586988eaf0174005467f88ae1f5a32fc4530f9917ee2b6856b08da159c42887830fae20c422b801d10d117be2b6856b086610bc16684648bc70a4c297c6f502b112fe2b6856b032e119a0eccaf108750626025811882cb11242b6856b0322119a052c60305250236323843a80cf15b42b48279091a019c046821d03a1023603385690ada123413c80a503a2159c2b5883f0ad22104268883b00ce15b4246883d0aba09e4137815502ba05943e7848716ba08c4100845308f217bc42b890b122214bc33f80150312178c2c385fb0cbe099c25f81d906160c4c3fd88370eae02340f9467f80ce15b42b4848d02ca121c2f7856b0ace20fc41e815d0f9e114c219842f04f609e413a80b510d21d5c00b8780814b019c2b4856d091a159c2b5883f107a020c0ae81650f9e114c233890c810715a42b6881f0919019e02785690ada12340e78083002a1ddc2b3883d0aba10cc210827904de2084225848716ba11e433f87a100ce1d5c0a582030626029457e85a503e60c0c2c587fb106e199424e84ba904315a42b6848d039e22423bbc2750921105e2de86910b6d020e41085690ada12340e7856704f209d404181ad082e1f3a041c5690ada12340278567107a1574219842104f209bc2278445090e)) (q (ReplayFast.packedGroup 6 0x1264409431188660d5c21082fd085e0b2c22983110fbf23cc47382b111b9126e226848688a70d5c47b439988a60e643ef4453869615b42b387e509361f9a228c4510696114a188c56d0ace0c441a587f509321fe240dc04103750d5e2b6856706ad12b6256855a9033109420e83ab074a2d2a408c3e5079920361e3833888b713fc22d480b855611a23fdc367053d1fde15582a68fe7227444d827c8fdf033c3f6c3a501e51fa611281708fbb0d7c3edc33d066d1f661e3833a8ce7070433947d7851205b23e9c28916a51f46102827c8f9b0d0c26b47cb8b9617723e0c2b312611efe1b3829c8f7b0c6415247bb832205d23dcc23503551ece0088afa8f6311240ce82c508d11e9619787a185561e661af82a68f070d7c14f43c586be13c203bc37f16aa0a9c18b82a706760b041e2407580ee001403a477786720cdc1b783c48eb7003401c475985de0af41524749851e1bd637a8156837b06f42e8474585620a3a3a1c18502e106860d08510878b0f041e284368e570894584469b91621a2234cc571051d1a5e30a829e8d27185414e46918216053c08a84368d1f0d1c197468b8a22119a344c18102ad1a1e0ea8685844a05ca341c1d502e5186e30d85e88d03076414e423d88d2119411e867f8746144233ec1d5037519ee158829c8ceb029c01b467382f6059a334c2b71259199e27f84d48c6f18dc21d4665853a183e307832e8cc7036c32fc0c90b622c6a32ec1310125196e122827c83c7078c0c5c18b02e91956159829c8ca70d0c1a389de8ca329841a289e68c9f061c0ab464782f6055a0decaed0379191631885d48c8707a40ba464189fe192431fc67109dd18ee1a1832e867f179419f84188c730a140014625850e189231bc631065d189e2b98aef05391896008816c8c4314fc276461d850a15fa2c7c4bb0cc217a20ffc14703fd127e142858e882f127c20b45878926161a300c23516710a4e14082928a0b158c2824113828e044a2a2c55f0a890a36140828c85230a04148428f85020a3a14cc28305310a76141829c8143052c05044b98aca12e2298c5610a6112ee2b284ba8be318042f845f78c86189a2e4c6430b91000e2fb80028b6b17dc2da45ad8bee16b22cac5f70b2916ce31d85b28b5718ec2d545978c76165a30dc6630c49184633186208bff1a0430d45fd8d2218e22fdc6910c3917e632e86688b5319742d445f38d0a19522c9c6850b2517be34186668bdb1a0c329443b8c9e10ea20cc645083117a632084188b0318fc20c42678bfa099a001c5810005037e2b580de865f0a141974333850a0cca096c145025904a60a281288147052c051429f85060a7a097c145025d04ae2b4812a8223054408840e18296038205ac153016902ce0a980b28163054c0584117829e045a0a0c14d028104f60a6813c899b15b4266433785120cda153c287054d0a9614382a486730a2419c433b85120cea079c15101e503b60a880ec81df054407745158ad614522adc5670ab5144e2b585128a2315ac288450f8ad6143a09dc14d027504fe0a6813e8ab3159c2ac45578ace155a2aac5670aa914f62b4853c8bcf10ec2cf86468bcb099c30085fe8bc304c404a44e785f20aa225ec049014e01ca182c04d09790c0621d8adf0cb507d6182841f060107c60f8826b03e913960ee82e905a112fe25f85ee894711c4251426589ca0d2c13244e589ca15ac2b384e68b0f161c43f45cd850607622dbc4710a82147a2cec5b7121d140e006816c85372bd414d44eb8c76167203fc7b900fe1d62168c04305a113962b5856709ca179401544e589ca13ac40d427b84f610cc13c80b3001a02c222ac4ff09dd114e2b6850308aa115c229882888ab15b42b5884708aa20aa2e5c65d0ce9171632e86888b1b1d1404087b289cf139c42244518ad61142281c56d0ad6140a2c3c5c511ed11462c3858d0f8211443de45c785060a7c57785e68b8b0ba447345c385060a6a29ac535012516f60ad843b10d617322dbc5410056134446882251139169647583bd1155168e2d08610862315b42b383108b4319cc32d459f8d0617340ab459b95b6181228fc51f15d61a1a29ac7cd04f610cc13c85348b0f15b42b5858689cf2064273884289a315ac2b380190b46134422a88348b1f147c59883328b1b114c22a87f68b0f203c3df84570fe9161609880d68aef17b428f85f70d1515761418af68a6b008c05a45338bb605c2281c7d10fa611443e544d18ad6159c2d187d88947150425142658ad6159c13284d109ce13943f644d18ace15ac132802b09d2203225ec13101351246328843a882f12643a180810f610e663ee84990fb50e560de828115c50d5603084868697127c24e801886231fcc416849b10510b460908087000615dc2cd42cf88160e12132c7ef0bd2202a118c25b019d08b6167842d05a107fe09685c50d36167c2dd80a104ca044a0c4c565097904ae26e83ed0a7904760a7811c824b0e842048317086d046623b84b482230e9407741058bc205c2081c56d0ad6111423340f183821232071c6650c861692070c2030626028206fc44b0ada1192066c4470885023e1408874810715b42b5846680cf0a1c02fc47903f90176214843305c6020a018c28715cd00be2c685ca8053112c24440198ada159c214827b00ba006408e87a4803301742b3856d0866) (ReplayFast.packedGroup 6 0x1d8e12d8407020e04f23afcadb15de0a7427481708e830e8c2894389873e0cd41c446f588f60332348c3b1047e03ca33ac67500aa01643a046758f22015c39b465b842e02d213ac18508be09d40b8464b876203ba300c3b10a29179e21f84668bc313042d28261095d169626084b28b3b0f9c1f583388b1b111423b82e10b171304245458788f22cea00cc0190fa101de00c80768aef0064348456d80321dda2b5c0190cb5049600c81248ad300643004437803210da13ec01904f9159e2b882908a8f182433545358c6219aa28dc52f0521146617285c289eb063c0bb44ed850215fa268c3ff04ae151a25fc78d01821d8a25ec78701861d7a24dc3c702151266053803488a706140b7410586da0894082445196021a22219c04d0bc110be00684bc86030c04251442986860a42047c7e7011d108637a8290851b176c585426f850615fa0dccb050525059619e8290811f1504276405d8bde023200cc1b900320a0446e401988ea0594479808f055600640e9856d0ad22ba42488aed0bae09bc24681c10a36237402e81bb117a0adc022815710ce21fc0bd8279801a19d2137c47515d22bb40b288f3011e00640e98433085206fc17187df11ba00f414382b70f92219a0f9c18302dd059604782ab0ada15ac3f04103964e206a047c10311e600640e9856d0ad615a4219842f04f209bc222846708ca05ec04784bf059a07bc0ce847703e62d7424482e505aa07040b28749116a2c8445c4165897e235459088c8811f108416a828d02ca11142b6856b08ce05ec2b4808f08de12240e088dd0e9222f2047c42105aa023c46e44218ad615b42228467051a05940bd8569091a121c0e0846f11ba0a042f388bc82072074081435786060a921aac18302ae2cac0b74275964a19620f9c56d0ace0fda081c1030373241c23c81b911d60a240328443089622420dcc4790ad2159c2148421065214ac12383ca82bf11dc2214103837210bc219844f059600640af82870a2e09e4137800b020611dc0f9804d0491040e2178433089e0b2c143801902be002c01e84750a2e074c2b685670852108413c826f04ea012402581f3079a12bc150835508960cec2d281030bd606fa081c8fb11ba040c47543558ada15a41aa8488851b00642b6856704f209bc0f7858b03d9057e5ac815e84eb15b42b4843308520b8c24d805c837306e446e88ff09fe20bc44641b991f606e4143844f003209e413a826f0896110c23b81f303de08740bb805d15fa06b20dcc1b915aa11d400c81d3011a1244582858311ba23ec14681c10a3616f445e428d8ada15a4246881705aa0cf414641b991fe2b5400c81d30ada15ac2b4856709fe20cc41a8519011a124458285830372070424681a511b90d2e307829e862313fc276427b88e6206a132c577037d069616a828e82db0d7c31d416383ba05ba084c0430af9040e31886090686037c3d0829081bf0d0c196402b8c060a4200cc109050e0d5c219842f0852108413c827508a6037c00c847902f2058c0d281a302060b4c221844b06a600ac181831108a212642c388de8057037c08485670ad2006423c852b085210840b183cb020e01740258287012600ac0b641a58ace15a400c84790a5610a421081630796037c02e8109050e140a0b1c179003211e459188cc8033006448340df80320424143844d0ff101fe0eb816e80cb1134221401986ae23dc40e87c3003100ae219827900c9006628b810906ae10cc13c826f0492006401587d300fe0196032805d001e02d2032c56d0ad2019203fc51704de09240848357003200ac02684f50126025c098810706760ce41508109085e10a40bc835d0896087406f81a509a21672015c4f50a2e09bc124843308420c0c5aa814102f200ac0b1807f10f6220c112887682c70a1c2198279016209ec0b6407f8ace01fc2c6880480ff159c1a5807e82bf15b42b48433085e10a4171805d02be1232041c0250169006628b842104de092400c8109050e0d5c2b58567086610bc0bc84f702c60e24132830306221f9415280830ffa040c32587c484cb04c40268b530a6a033a0b1c51704de09242b5856709ee04240bc828706ae15b42b48433085209941538083009a002c171805d02c61232041c28704f209d4025800b16b2004400684450346020a132c42108660c0c13288fe80cb018c032848c8ffb15b42b4843308520b8c59e848c8ff3110c23c89068fcb1f942b5843308420c0c18888008feb075c0b947e78b9623123e1c54111fd161e4848343121912662b685671012201c24c87fc834b05e42b6856b04f209d40d28b47058a11920afc15f001e040c169457582ae0e662ba85ce82130d5c08488f68623076c0eb887a821315ac2b68311088a119c0bd8465055610cc1ab842105fa09e447387e7021207441cc834b03b621fc3ea87c310ce027400f85c30b2a185a1ccc3110fce09e408481d111ce1114219835708420bf41cc84bf11990e662b5856d08ce09e413a81691642068c3ea858682130c443f388bd0ad615b4222846508660d5c21082fd0ad210bc244844108f2241c1cc81c510e212fc16688cd0faa00340eb858702110e662b6856707311f9e2b5856d088a119c2328433085e0674166451b8382073c40d8870821315a44018567100a09bc28d87ff0492042400547e5869615b42b58567101e))) (q (q (ReplayFast.packedGroup 6 0xa04015483588e61242419c8290aed20c616182a6900f0dbc4038336905f061c32b423b847605da416c25902f120ae20d841d06b920a6213842d06b9209e2a5852a890310f425784810a55209619b88250675050612f8140904b0f941ae42c186de0b041534821839a09f2407c2b1139d115e4588b050bde0564148845709a9118623084f88fef0acc148477d85561df415347f386ce18da1bbc2c106ee0a9a3f3c4fd09a91f0e0c187c28ef70a043bd47c3844a05c43e584548f43036401047958522071c14e4779850210ec304877d0ef11e3e17288168f130ac43ad477f85021dfc58f478187ca10da3bfc4910afe175c0d781568efb0d7c31b477b887618243bcc7f705210d6e16282a686b30d6c21283588eeb166c148476f86d2159a3b3c1830562146a3b0c2b30302146a29ac53509a91a66319880e8c6f0a1431b408f88e2023a2c7c2810d31052e0a5858e89a30514268426588ea09922bbc04b0aed178e14085e28143080c05044998506000a0d4c00d0931069e0d48271034d06b623d81ac8b4b11dc2d2438988020e222f0c4770bc11d36226874c8e8f09743a34319881e0c6220ac263082904fe141813e8c0308fc300465b864e196a325c23f0c951d6e1a1860f8f7e0d9c3074755856e0a4225dc31b0161119e143844287a3130423340a18626028407184ba879f0f4420d83ce8ea70d1c0fd475186da0a723a7c20503d91d3600881cf02cd1d1e29384050ab11cf61c182a68e6f16042fd82dc8e6711dc0fe459195d22bb42c846b18bde19ba340c477167512ee10184ba8b1f080c189858e8cfb1504278465383a6024a328c19d02cd1936223850708c917d6223850708cd0a6657a82988ba30fa431e45c985560d7c40145c18ca619422dfc2d306460c7424645bb838a055a2c8c0450cf9162620083868acf0a0c15886808a4708dc1d580f2816702c43ad80b28a0b010c00144df808e000a26ec2a7062e0aa2254c5f30b9d126e0028b5a882b104c2ab439d8686199a187c473087509561a28330849f0df4154424b838a244c0ad82338b52174a0ffc00d15f5029614080a483f70a1432641138856108c08983290796091c1e441ad8a9612ba06fc3430fbe037a096c153029a0252089c1130253011443e411382a6053401e83b3012a03dc03d811305f2013c218843511d2238c3eb800d11b20b34431811b8566009a089c153007a053404a8423086a0bf413680f7029e000447488f50936156448185b70f4223f207bc047114d01ee020886e804f10c40a9814d029e10ac0a8800510de0044006807b0e6e1ccc39e80f7016e1d341ae84db09ba137c26787530eaa08cc1ce824f07c604a4013810b0ea203e408988a310ba22842df88210236061c282412982a6053439e81510e66053c39b827304ee09b4068874f0186224c42d8897104205ec0c3846b0fe503de0a6815101ee033c44240f780f6054c0a6873d02a21ccc060874681c30a042b3407b911223644378011117621bc006886302a205340948767029e1d8443781ad01ee01ec00280e1021612a41ee877504aa07fc12581fb022616ec2e087810b1204b420a80a083ff05440a681290ece21bc008877504aa053c3b081ad01ee01ec136876f02b601ac2e787790b260c3c01081ff02f6061c0c083ff0efe05dc3f385c9119d038609480e109530a4430585ad017503860a98005029a05440948767029e1d8443781ad01ee01ec43c8093012a09b419e83dd068a22b419c877504aa0384089824f0efa148c12440e182a205343b3826d0b7617043c08589025a03841ff877b0efe12a429387c2835b004400680070bea1ddc1398277043e1644449885b0d6205ec0d68b4702b2111c0e985d108862bb423781be8d6305443b5818102ee22522c8c1510eea1ac42b7859111621e240bd878f10be05dc4598185044a22fc2e488c28f1f15bc4588153029e1a640ad82d5038201d23c4c02102b2217a2fac1510d62218445b856f0b2200840bd818102ee231a094c86f001a05340a8812910c2036c06788968b9309cc10f822b888e141c235412990de00440068129002e218a094c281104a09cc0a6814f04ee208441187890f1e068c0b48795018208ac12a82270ade17d42e4807b008e04a2412c14d02a2217c06d80cf1125208e4588158904302dc28d4027886210ac013481f8a4a156240ec3490cad206e140857c8caf0adc27f82910cae117a199c3bd0665205e16282a4894f232c1128898871f0ba415885c28313080c189818886330a1c253831905f90e2e1c7841d0715204e143831705fd04fe1408a8e827304e412d813f06f6101c19d480f877a0cc2404c17902ee0964103823504f9201e1d3839f054d20160e5827c8393072413e4803865e1f7e58782908caf182432b47bd8fbe1ef426648018fbe133419380368fff0da419747fd8b5a182a3fcc31b01691f9e20285270aad12b613084ac8fcb181414847e1873e0e323efc323099907a60f481788fa30e0c0694191832205da3e2c4f709f60e8c28a47c3881e15622cac5950c151e861be84fa895b103c256423b8476033a3c8c0db00411e3615882908203040431e478786920a420c7c15302a2003c0c74777829a0544067418f831e00ca34dc2d50525176602280028a7b06040b7869b0bb1041614181048917122424583f10a79) (ReplayFast.packedGroup 6 0x129e2f58129116e15f2096c423086a01ac17e812d038223d423988b71196164443e447f850e2cca20bc28704e50e56136824880d7009c0358287049e23d2181cadb0d0d09de143824f88ee0192035c287004e09b4127806b009a019423c824880d701ac43e424f80d609dc136849303de054c0a6809310f901ae0358423086a124c03c8303049e01e40ed812903822e34594427388f20192035c287004e1ddc035847f00c901ae13684230926156c0ed843500f20c0c13b81ef029a054403587710f5e1fac060889880d7054c0a6841711fa129c3f84027971609dc0e88153029e09cc01380710012012c59b8b8e804f001c013806b022609cc00381c111b2110c237839480d709dc0e8858700d5009e13b81d1001a23640278431086a0b4c01388ef056e218a139c44b04e6087a5c7c42308560f340354b8d850a23a25c5c06111b122de14188e290ef0a0445b4061886a10ac03082e28e930b542c7448583aa05ba030c1cf00c101ae2188423029a10d4136857704910186030806b05aa121424181c1117621dc45d8b4510c610c421a82cd11c60acc3a4817b030e2e2a43bc15302a221da5c5c46911dd151e2a386668a4b13dc2928b8984ba09225a5c449169506360c68176970f0aac2354b8585621e525c1c5a711f52e061d280ee880b101419d4b7f87520cda1d2c3a507560cda5bec4f709f62dee1d1884496f3084c05a46518892194209dc0d3027517f6069813c8b030c541f8c2e307e212221dfc5810bfa0efa247c441087e122424783f3063e0b8a190c32105c52dde10781d096cb1b340054327864e2d925bac28900152dce1a8833896e301042b94b57830a0ad408241e7850a15f20f0c477098a122a0c5c1e1031505e60f3817891ef1d0c0c28b5711ed2dbe1a48594903b061440e4b6d963616a447d4b6b946e2a441de8a9a96d311342444b678702035a457c237019d1a7604988af012d18f61f7863c8be317c434e4b65842e02c25b1c18110452d861d6850e9677112400787b1033a11fc0b34827888a2cea317c47b104d14be1918486851f14bc14745658892110a2afc2850c5d052e2b2814a85370a0c14d44d18abe134258ac44716292be623a8af887a311141e84afb850e2bea5afc41d07952d76237806496b714dc2954b598e862d3e2cd87548bb70d0c2ed4575830615d25a5c19d058a11aa5a4c34513d9230e15988c2968f074c17285a490070aac4014b418a6e2d0259dc4c108c916f623981c50b792ce6172834a90172bbc56d85c3101605ba598c3430cc92cae4298a8282930aac0a3c4fd08d502e60a3814901712c9e1cf84f8964711bc31b485185562142590c367065d227e140889e962b141c2704b0f833a1d32585c475155d2c0629b848695fb29c42388a6a95ef11cc23a8ac895eb102c2aa42658a820992578c4c108d1202e0bd880a8feb11cc3fa412f88e204ba496c53712592bae5798b0a95cf0d0c32b4ae388e62a1256fc0db01912b5e23a8a8a95ab01044b34a6180862732527c475157527fe0ed81be91ab0d0c46a49e788ea27fa3d2c3430f49277e1a48ab6927318243aa455988161562097c8c50b9619f2017c12f005e1a723c8c2ab0f21165615b81850eaa16543c8493185f2205a3fac649044a2b6c3fa492d8a56244612e855a8e8308e43a041a58556069231cc3450eaa18e4305490d82b2175c48648dd83062372487c38309f10c3e140830e921b0d1446a490b908a13e2484c2b70b1d05961558164909b0b7c426423381b608ca483c473156923fe1a4875491f7036c05d48f7856e1e4246ecaf302c50bde17b82f1086d176e14088dc8903176c34142f5887a152c240852b05ea0bbc29c843691e7112c543430188e20c02475c03f12cd239e020898491bf029c03848dd80062352418c28116290dd61ba883091ab18cc30587a48efb182431887a480570d14140877d0055234e1a3833091a3113452c48cf8c2217a2466c5ff0c3d2326226844b14d900ae1a2802a918f0d0c31b48c1889a2302461c28315ea2142460c44514d122fe2228a42917b11142258abe917314643ea48b786922c5245ac34908ad22ce02081c515fd22be208813c8f070b943c148ad888a112c52748ab830616ea451c6330ffd22861a187fe913f00fc001489d808209ba3f3c5ef0fcd226e1a387fe8f1b0d0c3c64897850601142be44e58506139244ac5ed08bd224e0ed82d0912306041ccc39902b1223e021857e911b01142bf485d85ca2172084c283021122160c181589107074c342488185061412037c0a700dd065e0cb817690ff176430545ad8b5a036405d487b856224e243cc18702b121de01a8033055605ec3a44233817608cc0ac4875888a2a9a439c2b30f0d21c62eb815890db0acc0e3c343038d21ae1598345038d21a61d280ec90b3076442c486786860d144fd47fd869202ec3fe829290c303ac019485b8b26216a42fc3450043061c06d82b70eaa1654010485d83a61f5242dc2b5030e1e4242cc369053d15c62b8875490af097c09e4853868a0ac40e3c291038e21461b4829c81d703ac07783af006d213e037807307e618f2426c2e1086d212e20188108f4b1e94148484786fe0a9a422c2390a29210615b8840908711d44eb4841830e146a41fc14f02a601ba41ec39f06b91f7e3ff82b30fbd20ee23a808c906f)) (q (ReplayFast.packedGroup 6 0x1544038405980b212f406380c50eb90d361ed834d07ae14c2266c41d099916be5038a11143e285c2d7892a8a9b0f9c20183ca87630ec432580d7080e01ea096c28305d204b2251c6930ed910c61c0874709f50e36200838d084a0f32154c2870552110a1f1c21b00e10f860068afa87a3182431887a4853f0a7c25142cd8a5e0f4418e83ad059900a629b802887bf025442b809687bb0a5c21843d987b20f7c1ed83dd0f3d0f7e1ec879d07c620e21ecc3d907be0f843d1401b850e10d400d8437129d006e00d801d0d3d13362a6854f0a2609c42664527850e149c21ac751086a0adc1598a648ea324cc52e818514a117362e687508aef0c341ec8576847f0ec411f85128a4f1e5c29389468f2f06040c189648f270e841d188268f17199c0c188710cd91e1615887868f071a4406947818a0e10f4326846b042a068a3bbc47916b51dc614288588edb0a0c21d455989f213dc12e85588ed309c433f843d0ad208542354765862e0c9404a475789b213e23a7c2b1028316c433d4091882202440a040e786e6039c0694749823a126a39fc0d30d2213e239dc455019616d62da86788e730c143c185848e6b01c40a885a38336059a14fc5a3053d189e14182b10c4d19a602388e68957047c1af80d6881f0df403042a9855213ec207825d0956207a328c38309f21a443e8463588060c5403d43a987522c9a2bdc57b065d17c611b8b808b8301144ff427b83ae09ea2ddc5bb05621f022ddc669147d130e01c8033064a0b2a0c4c4c305de12cc0c484ae89530adc0c381590952117a2d8c35f0fb60a422d7c2b303020a3a2a4c37f00c1017602e84d4878b0f14515837f15590f161be838114390186030833a853312d4154853f078904f6131813c83bf15242f881de81630824058418984c2155a071c2830531028e0c480e3014515de1cb828b0c6904f6209813c8937126c5a94313876208fc28840c38626030c3b680c70ed1030e06080c30f8d0c4e3d58765018a1e9a051c313014515b612c80708ad713041fb4569887a08f20ecc28303b21efa297c44515e1149e546818714a9137609880ce897f0c742974437830624fc1588940886b24d443d89328863284c51082b7124d10ae0c086ca8207071408144238b82296c53a834913c5080e243821103a1028e10180a2881b100c154437796ce0e04083833a80ef2d54018837f00ee0ddc201835709ba0f0c03d43fb8082263a1b1c407081a0cea0dfc5af0b622bb44628001037d0a360b98b1901950656238828c8327064c0ca807086af0cdc425833a85ef0a242c342f5850e003402b819d0eae0b66162803685af2c7414f427d800e110a136c1850cad009e013884c8393009c17b418f804e0bd20a9c0271041054601381c8829f009c402414d804e202200cc027003101de01380768287009c2b64125804e15aa08dc0270249044e0138b5081ef009c2b4407b804e10da038c02704f9018601382a90806137419b88070f01016625f879680af003c32840279112016443188d9004e015c16a80f701b61ff202bc071048e01c42158435004e0b8c0258057029a053c0a988d900c22d0c08980590ee2013c14082d50846240c4318475023624242c78ae111c623bc15581d301260d5a038c42b086a009c1718b8f11f210d4215802708f2236403082e30ee207f202cc43502a610ac01382e3001a054446c8071006a0aac01e88d90e92009a02bc0270862108c0a68435085615dc1714027804e236202ac52709f5014e0bd85ba804f1ddc39c80550502063c28b80f70862050c215805705ae0b6442a88a71112009c029855b00060d7447c8633101a0d24474832f04aa0fec1b183be80ab013c03d405380a6015202bc18f004e156c136405382a605340a780570f16014c39f405782a605340a7805900ae1cd239cc18f004e156c0138777086210ac1ae803f02a6053c44488f904da04341a4874f0e71156e2258b40872b0a04001418f831e236202ac153029a053c3d6878500aa1cea0c7c153029a1ddc02083950f36063c43e804d0126074c0df85eb0082206a0c7c79b0eee1e4c0e981d5004e10c421a88cb02ea05ec0de88bb031e1eec43188ef05a60adc2ad41bd808207140de85ba8f3711d4481479380820a04570477782a6053c013807510dd0d5e34083568e9711142354071801a1d2c03847718012001c41f474f80ae1e4a3a5c061107d1cc60c081588d970a0c33acaf302dd01c60a9814f001a01c2329c6130b96115208dc431086a0a54166811a8ab7054c0a786750f361d2c02987e28a530a0c31344a783022c0a252c529019909d627b84a508c909b647c888910ee2362035c1d5163d009e035802702ba05da0ddc1bb102a030c3da41bb818a03043db412d83b60c0207bc7771131035627f827480d7035401e806b038203dc23788b7109103de01380d50012019206ac0d502a60534329806b116e009c0a6814f025a17ac07b857c825b07040db81cf00f503de089810b01ed04a61448b3281ab04b403588b7004e09b43a788e3119621f40948395037603540e78b7110dd03560ea8153029a05445778adb02de05ec06a855b06be1cc443141bb914e232c0ea814d11320484365844d166504a643e88cb03aa04a40e084a7037611d41238902894f01ac2534731853a007400d87308ab7054c0a8800f0065) (ReplayFast.packedGroup 6 0x20f42ce83ed0be20d3408b844b089e0554333821f0cda09c42eb87bd01e2056a1a6c44b02aa087c1388235097600ea19ac33d07160d7c18b854908960c6419a8183069a0e1c130897f123a2d3c3f4438786321f0c4bb826d12290cd619e83170a920c6419a89a91302247c0108972866b0c5c2a4833d08960c6419a8319029a0e1c4c6438b80c20c5a1c3c82f122d0d364d48841123d0cd6130897f123a00844b8406b830601aa187c643061e26f218bc14d062d015619a84fb00aa2e2218bc31706310c7e284821e863311144d94317931e0c5c0c181590b9e26b456d816f03a617cc577843d056219ec2e1845f08ba0d7c17284fd0ebe12dc24e84f9096626f218bc183133a0a0c17f8983008e2c0a17fc183048e26ac23a887109210bce22589b685bf0d7c33d42cf887e10f40328988859b0f4418742cb8556045a145c7d10c02243a13ac183044a0e62130c44b134d097e1af858482330ba42e3811884b30d9c1a3811281cf039c41242578ac2158c2694253846a15b2016c02d019d09461d08386847f0cf434d419388ee11142c54175832605d2114c04503aa19d2113c0410afd068e2a58b351666068c27b4217833e01c2108c18500fd08360ac86450d1d07e623a8a9a83ef060c50140fb82b217542d58631068e234c05e80fb03cd077e12d8092839b0a1c399410187d204020ddc0c9163205ca0d1c4d916f5040e0208102829710f413a402f84ae00ba0a2c479125904f61408570823311cc2e0411785f20a92089c2850af504360238a4281f301044b640f781b627ba063c25f019d0316204840b095d030e2a587c480d3025417d80688167075c4ec408b811602ca04dc18514ed01b619e801a80d30bcc03d405f8816244202cc3150c6a044c3bb401984b2006200dc05f0136112c29b84e1047211e40048007050e0a241238069018a030c1af80c704d608440e681cb040a0834107848702ea00dc16a806d03461a443bb80d3027a1a7402c80e30a2618bc0fa801b042e16bc07c814a81c7109421682e2818f08e4038825d0eee13ec289842516bd031625f82ca818714dc22584e10472026c1238289050e001c23c80c304b6053c07b815300e22ddc1088037090e1a4418c84130bfa0e8c16740c380d214dc22584e10472026c123800708f2133c28b815d167a06ec08b848707b20844038856d04a209743bb83b301861a4411f864b100200dc27180bf0926046419382e500f2038c0638145005e1cbc38380c50e1d00be1ff802f0a89038e38f86ef0da21b9436c83ff02d607e40ef40c7818e1afc36086c90d860e5c18684d0818f0a2414380c7021a267c1a289af0cd21572063c0c714722c5c51a40c7868a293451e82b10cd2038a061c44b0a6e138426780cf018e030c38c86c5016e1ae20ddc23902ba2cf4144800700da068c3bb826104ba05d40a78b77006e1a4406780c7037601620d1c3e70796107c171415d8486054a034c5370896138411c809b00d208441218070828b1b4436a86cf0d9a03161cb828b0699030e36987090e461c6437d8725028a0ffc2b0857680d314dc22584e10472026c23c848700d205740a7874d08d20c7417183e704ba1dda034c53708f2112c24384e10a1a2c54123809b047207dc0d1822708d20b1c034815305c6106c1f3892c80d3112c29b84e108f2121c14482870472026c28681a3044e11a416380c3000e09ac0e882e100d2009c0628032844f026c29b84790896121c270850d05120a1c003823908c6083459e82e105be01a401380c3006a03161d880c4834711e4243822708d203dc106882d0345089e1438b4c83ef14dc23c844b090e0a1c1138b77167a07dc166422782a6073401385e1080603120fbc015092614dc23c844b089e0024267851703a22cf413581f7040a11a425885a5062e153c409811300f21a741e982ff017e14c434686950f9e198425c86f30dba1ba4114816b04a6089a17fc72901461aaa131c25d01ed0986130801882971bec37c86f70dc21a8c37f83f907220f6c24e814a842f05d438187290e2e1bb436f849d0a4d026e04d855b00be0a2418c826308f2112c29b848905fe138418f82870186001c11c80710992085410b82cb006e1e0a18cc77707ce101c08383ca85ff026c17f87630eed0bfe04d82470279026e225853709c2156c23c8489063e017c14382890186035c04d40c38746030c3bb82cf89e60b3a061c3e7080201ea04dc44b0a6e138411c855b08f2122402f809b018e030a04dc289050e0c7c17f809b0806153417e84c50249026e004809b012a08242b642ff80121ddc18c825d013602541048070818f0a24143838b0746162427987768187017c143855b08f2112c29b8489063e031c17f80c285970eb416540c380be0a2414380070012156c23c844b0a6e122418f82d509c208741238243029a192c1f184c9098a08541058217109e00cc24782e3045a0f9c02c801b0b5e030c0dd80f987ba03e438941bb8dce1bc40b586da81f30a1c1ee832b0e21030e37d86f906561bf200dc287000e00cc11680c3003606ec359401b850e09fc00d85bb15ca149a02cc287000e00cc1168a0f018601641eb86b30d5e1aec00d80f90b750f5e143822d0376007421a84371289031e2ad8479089614dc244831f09c208e406384c904860f8a063c41d099a13ec28940c58eee)))) (q (q (q (ReplayFast.packedGroup 6 0xdf454c837f050a09fc54d802502be2a5457a85410d79009611b80ee802f0a0409f811106fa2a6413f8017004a112c1a8815f00362a5457a8a9b0a820ce44f7871d07d202dc3634025802e0f4c0008281027e04441be8a9904fe0a0c0128a93088a0bdc54d846702be15a454a8af508fa15043868705061a0e6c16d88cd057100961408a97027e04441be8285089e143c02d80250502000409f8117139204441be8a9909fe1c041cd801707a60dfc50a88d711b60d7c2ce83870e161cec1868127119e0b6a02dc01700020a0409f811106fa0dfc50a8479078214e4032852b14fa27bc12e82a501b612b40ba894c802f0004140813f02220df454c837f142a0de4142835f00f6005c54b805b1526019c15281c9070e272439d8121048e28da032c281027e04441be8a9906fe285413f835f0f86019452c4067850204fc088837d0002016c5498379004a11dc0c4402585022a6c54b813f02220df454c8285152a2bd42a0802480b71114263823c804b113c27f850f0e59005e142813f050204441bc807b060e00041be8a9906fe285413f82830896005c1c489ef01b603740af8a95028a2a6c57a85410e4e1c1415d86190bf6009438683d505b5009618a82a4802f0a04088844b027e0df454c837f142a0de413f801b15360ce40af83cd13de2bd454a80db0a822534281811c80030a0409f811106fa2a641bf8a1506f20a141af82a1070e000400b807b057e00944a68adf13dd005e1af8285027e0a04088837906fe28541be8a9905420e1c000805b08960d4429d84e10e820b1400b405b850204442258375019213f4012807b06a214ec27040258b6619dc278853f05020c8c1fb8a950cfa019c54d401781ee2532000c13f050204441bf8a1506fa2a641c382a105560de4142835f152e005c4a68817057e2a4c5b0807b09fe1cec22a83d30e2a0dd408f86770cde03642cb85ed08be11640bd822f0616080404c80010d5200cc0408005012a2722000c281133e0274012800100f2021405886ea80030ff414088d711b60444000828313920bac3e986230bee28dc2fd812305b6099c087805a81330a04088800d0fae00cc51b80a70242272200bc281152e04fc088837f142a0df454c838705420de446b88db050a0d7c00a801700f60b4c04c83d305ee009c4f788690196036c35b86b50d5a0dd418482db07fa1404467401785022a5c1558a99057a0c945498b6109fe11541ba86a90cde005c44a40998502267c00a813f02220dfc50a837d15320e1c150828506be0b4c22282f7016a032c04c4387850206fe112809f829a29f204cc281022204fc150837f142a10e41af86a1013e272404c81d313de06fc56f40b5816a2de432d82710d15032e1408a9b1532047c20a80cb0ad616cc54a86770cf9047638e80b7023a1b1a1bac0c90b6a13ba142c281050a04fc1b78a9081072d4c0268305012a082404143338b062cb218bc285165d06be58f808d035e167a188c3bd08ea0ccc24f862d0a7e2bb425a81d315f10c3e1a2883085ff089434287cb09e10bce33885f309fe0c4422c853f096e12ba167c34901490a362d1807084c3075c56e827a842f1f9c046418786260e8c069416d801e059a09ec12103aa0a32088c285152103ee11a821681e319c42e740c1912e1db2050c3430a6a18ea045cb7b09ed01f6112836d0ca619ea00fc2cf0632007c130844b029a265c0c382810922112c0a6899703060a040ac8b030b9e2b6c0da81f2803f0c640a6801f131a060c03e89a1050a0bfc4c180fb12d501f618b840f01e1007e18b8319089e112c078828b027a007c207897a803f0c5c18c80f1027a112c0b68183003e0bcc0ac840f06ea05b41878183017e113c0aa85cf0baa2b6c2d58b09108a13e44b78359043e0d243c380bb04e208dc11a82ab01820444152803b01161ea200fc1870cb2060c14082b708ba21e424885cf1162164c56d801f03e6125c2b7807d01410bce09e844b089e246c1be83370752242a0b6c14d081e264209ec16d06860534179813d0f4a0c3e30581878bae221209ec343029a0a0448b82b7030e1d5409e84210c1206cc21d42f38c5222c458288850eaa245a0b6c44b06ea0d0c227884508ae13e4314816c81e3112c18c82f3030603c40a6899681e30c64179818302f603c41878316869b000c155860b08510c3e187834d06860f4427f866b09a90c3e14289a9133225cc45a83d10c520c3c3d2887f12d10bce0788319062e0bcc1c389a9121a25ca1c3c387029a26344b583470f150e1e1e8831b8baa0562177c03d03cd03c607889b084eb22c443c40f1863203c40c1814d131d044615f82a5063600ec11b811081e30c641c580f113720ce41af844b04ea0f04177899f050226dc4dd84750c810bbe18b8549029a263c112897884eb0c6418b838b13720de41b7835f0a92112c03d814d04ea0e1c27f8391131a0a040ac84a90b9e22c448b85f30ce2023415f845b06220a9424a82ef13290e4618c84ff062e1524112897702b212a43bf85cf122a2b6c2f982bf03e6116c152849705de25f21c3c97f044a265a13ac14d062e0e2c18c89b906be1524225838712fe09d44cb438788aa208c337433588ea26ea078c9b9062e0cd41c5854906be0c6417980f112ee1f0c1a6c14d131903c619e80f1054a0aac2a3829081e3152419e844b0542) (ReplayFast.packedGroup 6 0x113c01c820d014205ec45f814680cb08840328a37146602ec0668a4280cb00e40328a36819b00e444287670baa1df451d40bb9492007451b8447007227741a280bb14760d9c59087950fe60d2c31582ab08e60b943388123148902ee1ad846706be2c8a042c0010a65007600e8a37010a291c4978039068602ec51d886d05661994500835f0e7d02ee01c89dd068624bc3288a0111f616a42d386070c521e92042c01d146e0874519892f1462060401c821b13ba0d143b088410a3628ec52182ab0f02049a00ec92f146600745244065868a277200eca3700ca28c401c80cd148e0d0c1368a430892035451d8085003a11bc233401d8002033452380390686192421d8adb0b5618240b88291003a02ec4ee4085946e112401c846708de231c2748084819b0884032c065019a291a06ac2b30eb503360c080390686195c45f800100720d0c3b08731147622c4233846f0119019602d806514760a1c239826680cb00e41b381fc80b700045b1808c8073037452480d5019a00e427a8a328073290402d80cd01aa0194521800f043a0cdc19d83e5067a04dc51d8a3701ce0d74040811102f600e2032c0cd1482035410e805b066e0cec1f28449033a20ac414835d00ca0b2423540d59482016c02a80cd149204fc521821d148e05d409b8a3b125e0ad410b80d4827f04fc5238a41019a11244ee8137147624bc144844308de28dc0a2c0010c0621ca09fc21d0199037602d8055148102c619d833708622d9c59a80b0819b2904066805b00ab0cdc02a833a819b05345188a491466016c5208337067a033452380dd0f16290a06eca31149228cc066826101ce04fc5248261019a039c227805b14820cec19b8145007220ac0068811130a22fc09480dc828b02044124039851200e440c882481cf016c520822501ce2802066ca4100b60cdc19e8137147628dc0668767148503361308145019a04fe0bd8398819b111c520805b066e0a24066846f027e08ba133c733148904fe520805b146e04fc19b40dd81ba29120a2ca4100b60cdc1a7833b07ca089450084db01ae096c1b183e300f6067c163814484c324bc0c0821702e2177c304805b026e28ec5208337067a1fdc51b421780b629041128a01066e148c0694201917e11aa09ec33d106d016e0a6805b148604dc51d8a3306be28dc33d860d11622c144428a31043a291c3c289dc80b728dc519813d0402291c52089dd0692112409b8a3b0512110c237805b0a4a13f402ec00100b9016e224835f00b61e5415582b308d60674497413d827a29245198201042d09361448680842f2904523844f049a0ce419e8001051222fc221846f042e1492126ca4105121a043a3823d863e13da09eca311466290410084e3089e04dc51d835f0512016c09e8339067a1e5415588bf088611ac237817b0efd04f65208289076604f43408a44827b000452085b7027908061008221843a28c2100ca41040229242838447051214942214201946e138c2238a410512110c237813714760d7c1008a01044a08f419c833d04421e5211ec2f70719080609b8a3b06be2904100833d0f2a0aac2238289088611bc3bf817b045f136c235420194820dec09b8a3b06be111c144844308de0ce410084a304430aac00088c50efe172c0bd814709dd080600083b3088e2904144844308de04dc51d88a51152088411184a514960f34251851f07a60234462877f055a0abc2a18419116217140be85e502b6093428e41fd8caa2d8c3064137946e0534520813700c106260008aea826f29040c4813700020df45248a3306fe2804112835f14860a2410e8a4716ba19020edc7550b36114a0dfc0ed05490626518814d148215245008137148628cc0c48a4700c20d7c1be87c3149106265208137148628cc0c182890efe11bc0fe4137946e04dc0bac14d14650516265846c827f0cf4065413d85ee292a09bc001026e28c4520844908ce2cec497846f00ee280421d89dd027a018209dc82b102104de5208077140205a409b8a4906fa0d6c09d892e826f01dc0b48137000201dc50082250512291c066846f027e2914240877f1386060417c8817125d04fe00080770fea280209ec5b30c2a0d7c56f8655044a28ec1be8a4882772774520813b0b520cdc19e88fa827728cc2e98730826f28cc50089dd044a0d243c588910732290c45f892f02f60d6c162835f08d613f426a86b109dd049e22384668247209c2b584fd0c410486598835f09f504765768b2c822305c41588774806b0eac1d38034821f04dc04a40f780022c7a076c36f039103760e2826081b30b5c0b840cb855620da064c13b01a102de239809d800215fa042c00106860172000c001013a0a0404240b5874a03b2058c3631021027614081108133076c0eb89c6810b0a0c0308a8e81030e9c1d0833680cf256406d89f680cb01ec1d18b7e80b708e433f402583ae0bfa00bc2250279000609f8285050209fc141835f02220dfc1bc837d142a2a640008017004a2a5c02d8a9b00ce01ec1e9806515261114233815f0ad22a5457a847d0a821c3438286bd061a0b6c189861f0e5a17fc28082b880cb0d7c09f828102220dfc50a837d1532005c0128a9709fe0e1c1ba405b8502044417b8a9309fe06fc1ba4025827e0a04088837d06f20dfc01281cd00360e240a24025850204442258017027e)) (q (ReplayFast.packedGroup 6 0xa4e17b8aa484470bdc4fa41b78c1218c41498291065e0cc41fa83d50726068e18683be82bb011430e4127855e0c943058126822708fc5544017802e04261238018802f005c0db840881eb0acc00185290c160d7c3ed87f681170d8c3f440298d02256a00bc1b7002e010c0148289075a0a940458109144a2af41e581a31581022e12180f5005204e400b808b136622bc0ae8113043d022e084808a83871a0454a4017836e070c00b802883eb010c181825c802f010c1d68549081e01845128ac106be005a0e1c1b700860eb455341b785ee00a20acc50709ed052e1d88aa8805300a44e681590052052a0d6c1830635052e0a58ab314c20eb20a5ca61029505fe16c84730665052e24c82210222182c57683d3156a2a440ea8229036e049e0bd812680530564014814b081105f602383ac8297011c24c860b0b0e272406a8325035e274c0bd89d1017a10a2014c02902b10426021825d0b320ba40ee84e5058e157404384ab1449022e1d08abc8053010c1d681090bbe00a41ed82290d0605fc0be8abd04860abc0e081c3022623c44768abf02962b042a5808a8297220431986170086052c3fd8b2104460eec1db82e7067d044e23c83dc8053101c0848881008605a423c844507a60754114817b04860abc0e0802907a2110c0898a95098214bc2c68b35023606b2089c60b0c660a5408981f503e22b14371863b052e10a21e8c61707a22a6454a8367017a0a721e8c60b0c66044c56283d1158d00a623c802909920f8a203c8810c16042402183d304520a940bd89b5133e049c1574159880e05644e6440782b2101c1d08ab2880f08fc552415982b2101c204c047075a273a203c23f1395100e14387c883e711fc55e415982b2100c0218217161a08bc58281e70bbe0f6c0ea81f315262af40e687a5157d100e1d08aa682b308fc021822f160a079c2ea8a8f035e2aa420182ab0a5e05ec0ac440388520a440368aaa87b7079c1ed423f850e161a101c01b047e11e4225855b0a6e080a1ffc04311d50ff62e5812285730b9415c43e585d21a5c1ed411d823a07f208fc11f01ad0f7e19e801b08450f761f184c500510f6e23983d98bd62cb206cc22506da036215dc47305750f5e15581c10c8e09e2081c1d702050f4e2f58ad887a30d0c59043cb86da005a03fc04703ce177c03f410388e6040a1d8c1d708e603da1c0c38106610eb60c1832487570a0c16c43a980860b1a1d1c04303110e860c1822887370d24125439988e6011c04e416383020d8c0b14397838a098211cc2390a210e462608488871702ac1ef438985ca0aac09143878c7e069215ec07b057a03721c0cb0d042d0aa61c1873d08c20aa21bacb0501190d8e08885de86b3060c07b43518006182a185c3830eae0aa20d7c1d70615000600081ae844f0004113406b800201aa1a6c00108a10c9e000883a84530004114432580022c0a18fc00109010c4e00086408617000458843078002147a0cac0010329040e00081028603000457042ff80022b9217ac0010b790bae0008b7085b700045b642d9800220d2097c001025d0b5e00087f485a300042c842c78002237215dc001111d0ae60008892855f000457f42a5800222ca150c00109bd0a160008504850700042ec428180020c02047c001011d09fe00085b684db000432f42678002198a130c001109109760008572845f00042b7422180022c1a10bc00116350836000849084030004462408d800202320fec00115d106fe000843a834b000432440038002000a0d0c00105a1035612180d48117022c59a40b1870202c20bac1d703b505c60bd814682970d9c2af4149844a15d209fc001094d04de29781a1104d049e0e081138a5e06940c94111800215f2073c24904d2087a06ec1bf054d035623c801b04360f8c26d84c90052179c0a98b3c81a70aac13c40cd8302021205ec2ab0a5d02ee15a81d880cb05dc069817b0f41015e5c186288033053400c40518002223201cc3670ca90076283831e803328cc00e8065146e00e44ee834500a2003c194821d148e0d6405d8a3b00321bbc005803d093213b4305846f0f0a15945214019807202ec51d821d148e0d1410c80191486214c3c28b851402182c1af85ad01a500662248057033a006405e835f09f213f402e846f0aca1b940b586d8817b037459840bb800200e410e8a47050e0f445ae843a80a300e451b8a3100a228ec05e8a47068627743b38a4301760d7c18f84f8817700e41a18767148602ec59840bd807227741a284cf0ece290c456850709f213dc1af825d07c6067c401846a80a328dc05e8051148d02f601c834307a217543358159110a13540bd8a4309fa0b1410040bb855602ea028ca3700020a1c01c89dd068a03345218183110a178c2ea85ab017a2c0c01e8051001600344c240cd8a0e111c1628467029611e42ac4089801e067440b82f50f620b64044832680cb292400e8a370072019452380cd01aa290c07387891475039e51b800100720a1c007800b007a291c1a68039050e003c005803d06861e6408940d58072291c1a18a490892067410c80d514760d9c3ca80dd8292028206ac35b0cfe2d2a066c065148e292451880cd007228dc5188a4314660d0c3c540cd946e01945238a49019a28ec4ee80390eb60aac1b380ba819b28dc523801d06b60b141af89dd0177) (ReplayFast.packedGroup 6 0x5f454e41f592ee1cac4d141dd80a606660148a5882932b0c0a48a2c811f0b5c0be8a5e80a7005c1f08287033224c41ad8817058a0d7c02f82e5088a110c237814d00a6294c17a8a8480a7113c4c38995133602340fe8541011e22c42d084a109fa12dc0294199829a005c1f0898f14a629f41fd81c503322a2c23a82608333005c1f083fb1506263c23c839708e62a1417c811709ce092c155803106be05fc4794171841a2c9411287e902e20e1a0c8c1f71431060e11e809c82ff0bcc302417d85f211dc1128201041a172c5928883053105b623a8ace828706640b64099854a005a03bc041137101ae1cc801880630aac15f8291067a050a00bc031002e0a1c0be817f001606442078077124227044df80db016a093c4ea89d713a201ac0f8854101321dca0bfc031002e103c4ea817f1382087416c417f8062273c0be8843002e0834592814d138e08943a18921013a003c01e8b74806300c4143824f002d00c60c18031081e05fc56341a181aa2b1a018c017050e093c0184195867a0382018c18300622bdc08e4031830600c4123801903ea05fc51340318062005a0c4c7550506182a0c1c017050e093c0a682ba82fb105c00b4163808a0442066c35f00c102ce16b8a6a80d72bd4202855480ab0b540be401780aa005c4e2819500d605345298a710a920bb4502406b94b205341658a530a9228141238019008629bc343881b0bbd005e02a828700d6005c3408549029a271c4e089cf0312060c11288430109005e035814d002d01ae02a8287029a06843408163019a02cc23a806b081e2b020d0c055050e1a040a6805502c615240d08ac315060bb451241a185b60e845454163848e00a400c8043029a29f4044c22f005211fc47982f7150622d44f640558a9201540448a6b138a28140a68a5302c606562078a6e82c7091c0ca8a70811302240b18189881e27520b1c1630112103c563416382fe053404480cd881e2a22059c40f159d02260a68055048e02244e889c1138e275c1128471025e02cc02d835f06b62482044c3ab144e2a1411282e71591015600c808914d627140668a6f06fa0152066ca05029a294c11283a2811300640a680cd011227444e489d5002e0df44eb82c708e20dd2044c18900320a540448a2b078a0152044c043050a182c04482c706fa2b1c544816303ba0ea44af81a10f1e2b02044c2850c1600a45428a8906fa0ae40444189881e2a62066c14d031227444e489c1002e271c4eb822508e203342768921007a100c1ff4189829a062215dc3ab1509062615d818900860bc623a809c8313010c5648a2d03122a2a15dc02905762a12176c22505cf11d418f428185ca0a020cac22503290b6e23a8050802f271c00b89c48277089418940d1867604ec19b403186fe1f6409c837f0062034419b83c1043a0e941ae42d986fe0cdc41283a7108d0b46168867304510b2e1be8b34816708940d2808515b6060c0598684858f0d5c0444189844a062215ec939037d0a8e4f5812f13c9078e0f1807082cb007c1254089866e0594151400b850e003c044800a84a7100420640b186ee02c20aac20704a500a60aa8028854b07cc030811386de044a149c34905b5014e232846d00a60c620f9c3c316e505f619e80a482970e0c2c2410d814e10ca07ac1d714d500a607a817d00522a4a07ac14b03e6091c1448029002e0504152810d01e9052e0be80170052091c00c8aa713ee0bfc1508a93157a052c30582cb0f0d06b61e380bd1019050615881ad0c2a18240a040f581ea09ea0f9c1f3005205f455940838eca020a145c183000206cc0da835484f726cc0ff895884970a1c0af41f3854a05f40f94245848e08f6023801883e700a400b8a93136607cc123810d058e27da111c0410759080e19e834700362a5a0f9c02912b20604123810d0649052e45e814a82fb091c0be801883870c2c14541b1955a257c1f089b8829707cc5534127848a07ba089c379057903761128266817b126c1f7874880bf24c440b82c500bd01b603680dc810704c4041406d830200040da81b30a7900a6123802900da044c00c8017008e0a24088812703fe253405e876c824f011c08885eb0512267c0e2827b038500a600c804700da0a2400c813f0222049c1e98028824f01b400c8289002e07fc0888681024e0f4c56289b5073627e2093c0030c16080a06ec0bd0139034e0bd80d280db00640368a91008e04441e98ab50006049a02fc2f101ba0df40a183c107da11e402f852a8227092c00b801900da06c4089814b022e0aac14386f50eb20a843058291067a050c4ef82228297113c4aa8aa50302052c43a8128836301b400b811312620a4a089c11301ab0bfc00c40bd869a06c4215406d817a0064023824b03ce0f4c4f78019008e12643198445152a2ccc0368a990a96035411e406d964209640368a96849708fc54740bd8032011c09f8019008e092c24c832503ce182c0bd83d305b224944ad8345017a0a4216cc04703ce0f4c192817b0932182c00b82a505b20d141638291017a26d216cc4990c1601e4445888712da09e4155829b0a52163c14883f906120bb41b083410c35092e125823f12a9092e11f80170032092c02389f3135a0b1e1a2839503ce20c430585d505aa0a44157c3d7085d092e11f89f3068a092a14bc2ab0c560d2c33882e50245))) (q (q (ReplayFast.packedGroup 6 0x1044c4401d803a1562067c36d004902ce0988585019e086c3f6408785d2011414d405594c6021c0598a6900aa11d45388a6714b20ac41ef8b850c1e0d7c59a8a6e816729a452c82b108ea29c412380ca807f00fc10b408794c6021c53480b314ce296415881d914de159c1af84fb166a14fc5388307065620da059ca6914b20ac405a8566810f294c0598a6314d603545348a59010e27142b3876f01b70d7c2c28a04819b0d1441b408783ae0ba402283e506660f641af83690c2e13ac1c78087023e280a059ca5314ce298c5348a6b023a271452c8289019a24dc0ff80b3131103360eb81db04220cf42ef83370c2a0b7a065c23d013102d63ee8836813308bc2948b050b6102562738117068a1722047c4c107e2064a045ca4f01390186113896c80bf080c4f7405388ea2b32018c34513c1008602483e707d2237a009c549081e004a00bca05011e283a009c01700620a1c01080130f66087454c895f145627f456580770525004e01080130062022c54c895f14de28ac4fe818100a62b2c1a4823280a7026411e813e8043005c0098061058200c400582c5029a24c402f8a89004202640d040218472039c12080fb0e95004e0098031002e0a1c01087b300a6022c04a895f158228ac5658b6f13f9025650d8a9f135227c44a98041035e06141758aa10b261e4408b405381ba008201ec1f9013900860098031007a014c045809512be2b045158acb004227f204aca79141a27a449e8b6f14f5022e018814d151100861a48020807b00c454c4013843a00c4515803101160534544809500262dd401e8a6f0222175456088ab13710256018808b029a2a2454c81a7016a005c02489fd12be29bc5608181056e008406d8b630ed60cf4117808105a61d9419c81070479022e10e8053802e00540188295029a2a2453781b104462b02018c08b002e0a1c0188053058211240308443022611bc10e8239012a0f0c19c833d0482032c3b4846b046a01c204fc2ab02e1025622482870886019e237818280a703b404a808b002e0a1c01887b300ce091c07e80cd041a02340d28b25160a19c40298929144a276c47f8a2880a7005c11280f5013e0d7c27382d7157a014c4ad409f88aa26cc4ac809f13ed03f610e803080cf03b40458031012a087400b82870f6600640338929144a276c40e8a2880cf011c00b8225022208842ef85b901ea019c1af84e706760ecc17f89f901fa26d2033c1110cee09b422a806681eb2afc3a1895c81db00c406ec00f082e2dd401e809d019b09dc57b40958116005c14380310f6602540a6821d131e010450789ed12860a4c5434095806213d4007841716ea00f41788a8a8117005c14380310f660254045800b00c20d7c4cf8a15129a27bc02080dc816701040d7409f8082099a045c09f012a005c14380310f66267c50a8a93129a01040c2808a813f025400b8031001e105c3e9821d013e2a5c50a8a9303f20d7c09d409f843a034204ac031002e0a1c3d98095029a26340fc8226812b005c04a8a7c81370fec04e4095831a090c0c58070811f016c494405391ee27e2018c287011e1a0404d806106be014c0188095126e281411282a301b603d40dd409595ee01841af805b0129026e17b808f8062005c143809b05f2045c273808105a60de4047809f0e66039a04fc323013d023e01880170136045c04082d3084e0c8c27382f9048e11ec04784af0966079429081d10b7d027e120855707ed026e0188053013e2bdc059809b126d02ce029809f15ee016c0188053013e033404ac929044a025204fc03100a600a41238019013e08f405980ed066e0cf4097822505fe2d6453b412f941205d450540ed80a600c40148247047a02cc00c835f140a089417f826713c902ce0d7893a813f035452f409b841a026c5928a090422282a04dc22505ae026c0424053850e014c340814d00a60bdc56b801700c2044c160809f016602641e1823906720cf410f8235088a2e1c41b40b3802e018408980e716e60ecc545827f150902564b0812f12b5014e0298089829a294a02ac47314d5014e018801700a6027c0a68ad7011202540268055022e0aac04082d30eca041c09e833880ab2b5c106808d0bae02cc0a4805501d905260e2864f150503b613a899280ab2b5c0df860900aa03b419b405595ae06fc304805507860ce4076c33d0eaa2a0a059c08d128a252445a8922812b2b5c0c14089813e05340188017050e060c02687d303e6004c044873303e60152044c01706760cdc129834f00f6072405587630129015600b804d06de0de4076807b0156025c04a825b03de041c07f82050672015403a405380a6091c11e80890305023e00b804906de0de4076838b00f50226239814d01122a12029c01700a611cc53e81e91529014e12381828063005c02980311262023c0598a04811f0d6c00b805f06be0b1449883e115ee0524081808f144d05264bc801f02e1023e2228170804b1504012403180a6023c0a4801702ca11bc239847514d229c453582f9022e139c12582ab00620d7c0bf88c882cb005c1f0822702ca25d416b898a8293005c1f0817d005211d44dd81c5029105f610685d702fa25e44558a2482fb08345928017044a0b5c584817d1579023e029801707c207740fc8191011e280a0c8c1f9002e08342eb8b2503ea040c0de88ab0322) (ReplayFast.packedGroup 6 0x18dc022823d06be0da44e98585145104060808905120204aa058c01102d22bdc226874d039e07240f0817b043201c40d582290162210a095c4ed118e2c4c41b80a5008e0d941b083d50345040623a81b9064e231c58988370b4e17bc1b28361076a0c34073c0b904ae1cda05ec00f007607e454789ef152e0d1c3a9820d0c6e2dac141835f06d227242c28a148163012405381eb0161019605e806501f2279c276406581ce014c0328aaa81cf00ec05e886701a226ec55781b1113a182c57b87870f0a0aac09e81d51585034623a82cf064e07ec31b88370b4e17bc1dc83b5061a0e4c05c82570bd2184404e804105b902f60fc81db04de2a3a01dc00f017a0a1c01d801101a2011411e8b5313990346068800f032103460078a90817b003c527803b00222a445528ab713ea0d240a2883712ae0aac1588ab30892067413c81ba8163024c09a884e8117279c04e4057868e015c44d403b801e06b4045402d93b628ac51182591451003e01d82470026003c585802c810301044d64067889a019a016c013005a06fc07389ac80eb2a3c4f98955143a16545534065834209ba007c06515ee01d4040803b023a02c400787d3101e01aa058c0d500d5020601681f480eb00b403a800f05121a0457b81f5016a07a203ac03b089208641208164807f27ec4db81dd007d019e038814f02850196144824e807708f41448b5d013900b614480670a060a24033821d00761d340e780bd04e60a240ff813901a201941bd8373005a009c03a403b80ce0874009821901622e0401d80d106e21d340ce812b041100ee10c80130486080c038810102c202bc104808100750826008820302c2130a033c06703fb0a2413941018022112410c873480cf0044080844904321cd408082890aca090403340bd8ba202f2032c06500260e34068415195322a540678a9a80cb0ce4415806482570344009826902a20e340fe837102550546134833910560e7c1048064825b01240088151025a01c2104c1fd025714542ac4101802208740b4874d039e1ee410a821302020ce419b84010fae0822080c12b042212345a182e1107a040419d4209879a1744104421181a218f441e82098b3a01d2101c07102a2050a0fec5530f8907de0268093026221820fac1db04dd00f60ed803c810704c4143811705f2020a0dcc327069206e20f4c89d123107762d4891283b701044cf41d99562258c5178ad316ae2b420eac19d0a5d07260e784770982122a0e1c9cb03fe25520dec27b139d06ee16889cc8363010424c41ad808226c20d0c041136d05f62398abc82cb053c146415d83a61ce2032c01300c9056602488de827711e45804109808a2b52010c00d004102264e281a114ce022453180fd039a0224531817d14da296409d810881130684533808900620a540a6815d00aa0594090c54b02b102260d08a670242022209fc60b0f1904860be8031052a05345368a59008a075402a844f118204845378367027e2cc459281b0824300c42a58121098215ac17281ac824300c42a58a6d14d20ac4090415d829605720d8c2ab0a5e05ec24241ad9016097204fc36d013e17320d0c013018e05340cbc01305121a0402a4191949e13b20c6c13b1599062e1a289f2830b11cc4ad417f848e2bda0bec14b00a105d62bc836705ca0c420b8c60b0c2e1d3a0b2c03114de0a0c09fc6170cf204fa0a5c47514e105261a887f6827f0d9c3fd83890f7d04f64b082b3153504ee02185da825f1f6440683c70262021c1bd8373106504b6054884e823f0a8400c411988e62a5202fc33d0036219c02f4113804629ca086c47501d903f60118a6a81f7029c006803281eb0ef4023826481db01041cb40d585620acc4ac40bd8c7a0ce2011c493006203540448493004609140d740b3850a1a62011ca6700462bf402889c48047008c05e40258552070a011c0c7029a2bf45388023004a278452981af008226241f0893714b20d1407d80b306be1dea059c8c701ea29b2012ca5314de0dac0124023818e008c0a58a04804729bc50280c7029a29c452981d7004602cc0764023850e0a0401140fb94b20af453440ed94b20b3453640d58026298a063c03114c5008e5a983050866082401180c703dd032e134827107c500c60188a6a816b0acc035c1a515de02d414e4031806228140358247017b006417f808880d729c414a814d14a60154067801d14dd019619c87e1067500c60188065138a02f45388247027201aa05ec0b1025a29ba032c06500620a240ff89890082053407640b7851202f419c4087851206b2035c0d706be0462032ca59126e0acc03280871389019652c806514a6035449b847313c205140598a6c80cb296449b82b3006203ec065403194d6299c032803114b201ac50280b7052a0154529823d05ae03f4537406b88e628143b7819714d101965338031052a2964239814d14a601540eb806501fa0c5c00c406580d627845378367068a0d2c05b82e505d201044e2810d131100c6535803100ca29645338937047a230c50240658062296449b823d056614a412e835f0b260194076403194b2299c49b82b3010e27140898a0500621f7a089ca5914ce097c49b82b3053a184c5868031065d041e1a18836819b0acc06640fd848e007207dc1310b0a08ec3f740f58a0e1562076c1af14a5039e020811081bb)) (q (ReplayFast.packedGroup 6 0x1304024872101461a9a02ec00513c1016e0028a62807f00140148a68806311d4561401f961600a4531401d89da29f200bc01b150d004623b808e8003004400b8001003e00c402881bf007e00741778402803b0074490403f821213b2018c01f0002004c04e80451399007e00880170002007c018801d050e07fc0148961050e07fc0278925037e18c42d583450172095443280a5106e04f431b40318002007c008801707c2004c00e8956803f000400b801f0ef20d14030401f8002004c0d684ed002d00760c0877e802f0004008801700fe0a1c2818182802f089c4cf40118022001407e4011802200140448001050e045c15580670e66041c5364011800a000400981130002004c0028089050e045c1558a5b037e18244f187870e6629d2000c01d002200040148aaf002e2a9402d811d021a25544e589ad031608342eb80a5106e0b541574017802e0a2402d811d0385005e04084ec802300145318001803a00c40088017011a22c40df86150052047402d888504de08f4000817b003e26fc49280a7017a09e44ed82ab0a3210ca00fc04f037e18c41a28b21106e0404155812b003e09e406a822b12bd007e4e7822b13a9005e03081bf0c6200a404e8345008200fc0008b21106e04040bd89b9055608ac0d04011803a00c400b808d116200a455d810d13620834150801916c6255c0d2811d110a27345598085014e09bc000817b02d609e407d8011059208dc172843301dd005e1068289028202d4035877f023a0aac0bd801f009e01940de82a1003201741158503002d017610682a10032013c0de8503088a01744ae401f8efe05ec03582ab023a02d40a082890052007c03e8103137606f44b3826f045608f403b80cf04fe01d44bc407d80fa04345618681159101f60de86811369007e144808d116201f400f896d037a26dc02ec349028e017203ec1c502b5005e223800502d2257c490807d013e005a032c0651249022e0028169034e08b436b404b8006185c260864d0bea0aac0bd85c3168e1b2a018c005003a012c002803102d2065a025ca6713c206fc3188089068a027431b87ff01b608f200ec01d151e03044e4401d8096019c00e8a8e8093130423b80b2803b00a40b48a91003a2a6c54c836703ea012454a8151142a075c07a829f00320b942198305015209040f7404983ea012400e8029012e029c0458a990162285204bc01d153200a454d8a91129a060405d8a9308ee02ac0ba8a15012e0062059c793018a0e1204bc181034a03dc577815c80430f3c010802d0791007601480050166025c54a81d706b200745494097805202dc04b807e816f03b44cf40b39522285403f80b7016602f600081a502f62bbc4288278816f00a454d810d133d025e024809681670c0442e87708163089404240ab86da1fa408280d90bba0aac17283fc812f029c0454085834a02145778adb02f605cc13c81d3055622e2045c0ab0116039404b40ab83d6077a04bc24900e2079432e408b84621374124407f80b6253203ec28903fe032c09880d706e603cc26e4075876602da034c04903e604c406b837b06e601ec055806880df01ec0568068809700140cc804b05120014037807503fe076c0d78aa3021a269203ac005009601bc4a6818100020014037807f00fa01d203fc05b129501f60eb842b129901d602d895080df00c452b404b85121a04033804b0139019e0028a5880970a2c549403f800a0374020828b136500ee577825f0ca900b602580a705f6043a008cadb15de170c069816e801f01240374005843a0014033803a800b00b410c8011007611340598075047a003c002809d030a11cc08c817d0c7227e2016c03b08f2113413e844d007608640078075047a001423c824300e2053c0b3817b042a2da4296805f0032079c03f803f0cd61f3454a400f800a003c48380750305001601d844d000a004410c80b30e9a05ec10c81cf0076113412581690f7209ac2628b3f05aa091c0968019054208a430589c913961d144e7400580761134125800f011602c400280070d0201f403a823d012e017c016407d8076113412580070d0200140078075012e07645488ab9154a2acc03e8a22812f11341258243043211e42268071029e13145b48b3f0a72038c190858105c603cc20f83850192079404b40b18076113405882190167090c0b240b1816200ec23c8075047a017c00c81e7048619ac10c8071029e13145b4852d09ae00fa03ac247007500b603a8003114600b2058c03b0116003c5488ab912ae2adc559881d13e9022e226815f000e090c10c81650185019e10c824300cd01960ff89be807b0aac307403b843a00ec032803d0022022c4338afb01622b344e980b30c4a0062058c065007a004457d80b113ce04744df40b1811600f401d8867009e02c40df820103f6231c05288370b5617e41ea83f5061a0e4c073408b807a019401d81f9152e003c4f78011050e1d4c0df8b6b16a6058c4e4403d807a03e4045403d817a068401e805309d902f601d803d10ce019406889bb0082176a032c03b00ca004405e8867027227cc4fd89e7037e182441b878d05560acc4fb8925089206741688279137d04e601d8065017a219c09c8b0b155623844728aaf009e231c58981b9106e04f61fa8393076a0c3439b4139817a00ec0328867009e02c4080812b813a) (q (ReplayFast.packedGroup 6 0x27b2000c0030002000c0038019029a00244e3804300390026007827104d6001c0048153014e0034427400f814e0024007856d03be01c2007c237046a03ea003c003000e05340028051138d001e0078271000e0024053865d029a00340fb819f05120a1c0088005141e29f44f68b2b14fd003e0038009014e024c09a87d5082219742208289050e003412380ff00e20564007831505fa009c24184b101d210540d4850b04a213e2003c44105120534004800d0482001c13881ed03de091c0168021002e00540ac810b004e120c098809101d212bc13180fa802b09040a6827103da07bc0168009022a005200bc241029a09c40f681ef005a029c004800d00e62d0c1f9801581fe01bc074815501f5001e120807108820534004800d040e082c0578205006600dc0398b4301d60ebc18e83f300f604cc00381f1018a035a008c0051501001e18e807b026610cc08d80d6800b0004001c003000a053456b4003829a00140038003141e27b400a844d15c6092c024821d00222a1c02b8a80802b001452989ed000e283c001801515020094435885f002d00560028ae314a6001c50789ed0006004c123824d002a08f4541885b04b900460028ae302522b5a002c005002200a44f3401180ba00160028011004629ac008800508ea29c40018011003600140b4819714ce017c52c859510d600fc11f8a62803700140038a048023004400181810052293c57b801f161600e40fc40118052004c585802f15ed001e01a80070006006423a8047029a00f4008801b0092004c01d8a8b0062293c0c08039812a00e201dc035029a001c00c8047007a004400d80490026073401d80410bb62a1a020c0050052176c536403b950200140148a668037000c159804100960cf41a2803b0036293a008c14d13ce00444f6404b80060acc02087dd0a51012653f8005002901060a48002807b0534012ca7d000a009201dc0e1068a277a01ac035029a2b8a01ac00501fa00a457b40318296001456b402583f2066453e401f80da000a00ac01f14fd0046014805c800f000c00a8007029a009401e8089029601340188b45006a19740318010806b01345a2820503a2018c21982f9024d00c6003803d0112052c01a8003018e00c402d803b14cd00f601a8003030200940e086890b9e2b6c0b785d5036a0442008c04d0022083c32e4035829a00d201dca5900be0acc01d87e4807308a44214031810e01a4097402582fe001c0128247029500961238003029a2b5c0c08039050e004c0128733149e05b4029803d00622b9c0fc403d88de111423340398006053456b8181161600e4527803d03260b540fc82b3051d00f60018b0b00620ad40c0801503f2022c399805310e204fa01cc14d15ae00be1268031028207e200bca83047e29fa003c247000e00f457b817903c5001e0028ad7007a001c0e58124800f001456b803d002e1134003816703360492003c005002e001c0244017800a012c4e38ad703fa2a040208003005e2a0c53e8a89002e11cc3aa8a850c0a2bbc01c8a7f0c4a020a017c0050096271c0988ad70082113405f8003002a11bc20b827304fa08b42718ad70a2e000c5418a7d08e60adc5428b650a9600bc383404b800a2b5c0fe8a8100062a0c53e8017031101262c38ad6808300245ae403d846a00140bb8035848e2b5a008c3050ff21972001c03d000a000c0148041088a113c044807908de24dc239823f14d6016c3408129098229645338011006a29b40908a6f06ce012201ac007099e0d0c025803506a60fac030404b8e36028c3524011888a02b40538b7700210106020803d000600fc0028029011211bc531893708e6004c5358a6704960be408b84e71192234415582c306be037c21483b30c0a063c1798a6e808300f40018005005205a414a80548007000c23a803d12c207e40098b0b00820cd4006804f0932012c0b88030809f011411e87d31085012e1268af6808300140a58af70512088c3408030800711d401e800515ee25840a58a4f1536013c19a8041038a000c58581b10446044430b860b006217540ab817b0a5e0aac3df8429159e012c0294003850e000c39988d51599013e23a8a9b15ee013c585828707c2140c39989d7031a0062027c04f08ea2a6c4f38005029611d44808905068a016402381b3036e17540ad4059868a000c18783810c66182c1ea832f05220fd41b082ad0e6d00f60a68ae315ae250c0328a81007a152c53e801700b2019c0e6877714fe0ecc196862b15de048433d8a8280cf2b5c02c806715ae152c2278b7c80cf2a0453e80170a962a0c11f856b167229fa00bc33d0686005a02ccad706be2cd201eca81151200f41af836714fe073411f82a7150e29f454182ab06860a4430385f9073900f65448a8108de00f422581cd003614dc53e8a7f067a183c15582b1150613041c8852f104e04ec0e0817b033a14341f5805914a6048c0788156807b2a24540803d1506019c543403d80d62a1c5448a81047e29fc53e8343007a209c0c3813680d72a1c5448a81141e01ac11f8a7f14fa22840e38343052d01ae5408a8715122a0c033c4ff014229f2032ca7d15ae019411e8067002629fc144868115060ac40ca833680cf0d7c1448681002629fc3138a8280cb0a243408a8314fa1f641af880d067a004c5c28a7e80c314e42434049889e) (ReplayFast.packedGroup 3 0x5029a000c540801314fe0024529800714fa2a0c158821d150e003c0008098801329f400180151501000e53e800d0006027453f80010021001e53e8007043a2a1a003c007002e2a02003c329001629fc54080070011005e0098a7f001e2c3c0044007961e001c53e400b801629f40038a7f13da000c0158a7c802b004c53f8003041a004414480150a06047a00ac003041a263c44f8019048e043454540118022001c5404011800602d44a14007800e250a007c003128605144f6400d80062d243bc400187f6011400089c68013000c04d4001800207fa003c003019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19128 : (runProg 6 (evenMask 217) (s19128,get4 s19128 0) p19128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h91 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u90 := (R (R (R u89 (R (R Z1304 u73 73) u81 81) 89) u91 91) u121 121)
  have u93 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u91 91) u121 121)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u90 Z1546 90) 93) 96)
  have good : Claims4 f s19128 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1219 32),(R (R Z7299 u37 37) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2428 112),Z3620⟩,⟨⟨Z309,Z6160,Z309,Z309⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7605 u37 37) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u118 Z2771 118),Z3861⟩,⟨⟨(R u93 Z654 93),(R (R Z6625 u37 37) u101 101),(R u93 Z654 93),(R u93 Z654 93)⟩,(R Z2026 u101 101),Z3055,Z4579⟩,⟨⟨Z992,Z6930,Z992,Z992⟩,Z2231,Z3327,Z5028⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z5701 u91 91),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1369,Z7364,Z1369,Z1369⟩,(R u112 Z2475 112),Z3675⟩,⟨⟨Z377,Z6294,Z377,Z377⟩,⟨Z1796,(R Z7764 u98 98),Z1796,Z1796⟩,(R Z2808 u51 51),(R Z4003 u91 91)⟩,⟨⟨Z735,(R (R Z6740 u37 37) u101 101),Z735,Z735⟩,(R u112 Z2071 112),(R u93 Z3135 93),Z4680⟩,⟨⟨Z1035,(R Z6994 u98 98),Z1035,Z1035⟩,(R u112 Z2273 112),Z3393,Z5164⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5816,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u93 (R u89 Z1504 89) 93),(R (R Z7461 u37 37) u101 101),(R u93 (R u89 Z1504 89) 93),(R u93 (R u89 Z1504 89) 93)⟩,(R u113 Z2516 113),Z3761⟩,⟨⟨Z518,Z6392,Z518,Z518⟩,⟨Z1852,(R (R Z7806 u37 37) u101 101),Z1852,Z1852⟩,(R u118 Z2867 118),Z4152⟩,⟨⟨Z775,Z6809,Z775,Z775⟩,Z2141,Z3222,Z4803⟩,⟨⟨Z1095,(R (R Z7060 u37 37) u101 101),Z1095,Z1095⟩,Z2327,Z3455,Z5337⟩⟩,⟨⟨⟨Z283,(R Z5990 u98 98),Z283,Z283⟩,⟨(R u96 Z1607 96),(R Z7528 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2668,Z3829⟩,⟨⟨Z590,(R (R Z6569 u37 37) u101 101),Z590,Z590⟩,(R u118 Z1970 118),(R Z2993 u121 121),Z4384⟩,⟨⟨(R u90 Z924 90),(R (R Z6862 u37 37) u101 101),(R u90 Z924 90),(R u90 Z924 90)⟩,Z2191,(R u48 (R u32 Z3280 32) 48),Z4911⟩,⟨⟨Z1180,(R (R (R Z7207 u37 37) u74 74) u101 101),Z1180,Z1180⟩,(R u48 Z2363 48),Z3506,(R Z5453 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5571,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1235 96),Z7314,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2432 112),Z3639⟩,⟨⟨Z330,(R (R (R Z6202 u37 37) u74 74) u101 101),Z330,Z330⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7610 u37 37) u101 101),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u118 Z2782 118),Z3870⟩,⟨⟨(R u93 Z664 93),Z6632,(R u93 Z664 93),(R u93 Z664 93)⟩,(R u48 Z2032 48),Z3087,Z4600⟩,⟨⟨Z1015,(R (R Z6951 u37 37) u101 101),Z1015,Z1015⟩,Z2238,Z3335,Z5063⟩⟩,⟨⟨⟨Z182,Z5764,Z182,Z182⟩,⟨(R u32 Z1418 32),(R (R Z7374 u37 37) u101 101),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2479 112),Z3697⟩,⟨⟨Z382,(R (R Z6319 u37 37) u101 101),Z382,Z382⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7772 u37 37) u101 101),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2823,Z4039⟩,⟨⟨Z745,(R (R Z6771 u37 37) u101 101),Z745,Z745⟩,Z2083,(R u93 Z3151 93),Z4716⟩,⟨⟨Z1039,(R Z6999 u98 98),Z1039,Z1039⟩,(R u112 Z2280 112),Z3417,Z5201⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5836,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u93 (R Z1516 u85 85) 93) u94 94),(R (R Z7466 u37 37) u101 101),(R (R u93 (R Z1516 u85 85) 93) u94 94),(R (R u93 (R Z1516 u85 85) 93) u94 94)⟩,(R u113 Z2552 113),Z3767⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6412 u98 98),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1864,(R (R Z7814 u37 37) u101 101),Z1864,Z1864⟩,(R u118 Z2879 118),Z4188⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6815,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2156,Z3236,(R Z4848 u91 91)⟩,⟨⟨Z1133,(R (R (R Z7129 u37 37) u98 98) u101 101),Z1133,Z1133⟩,(R Z2342 u101 101),Z3465,(R Z5362 u91 91)⟩⟩,⟨⟨⟨Z289,Z6008,Z289,Z289⟩,⟨(R u96 Z1644 96),(R (R Z7540 u37 37) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2677 u115 115),Z3847⟩,⟨⟨Z611,(R (R Z6602 u37 37) u101 101),Z611,Z611⟩,Z1996,Z3009,Z4408⟩,⟨⟨Z936,Z6899,Z936,Z936⟩,Z2204,(R u112 (R u96 Z3306 96) 112),(R Z4940 u91 91)⟩,⟨⟨Z1193,(R Z7213 u74 74),Z1193,Z1193⟩,(R u112 Z2378 112),Z3521,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5583,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1242 96),Z7325,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2436 112),Z3645⟩,⟨⟨Z346,(R Z6224 u74 74),Z346,Z346⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z7741 u37 37) u98 98) u101 101),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u118 Z2786 118),Z3875⟩,⟨⟨Z694,Z6672,Z694,Z694⟩,(R u48 Z2048 48),Z3101,Z4624⟩,⟨⟨Z1019,Z6964,Z1019,Z1019⟩,(R u48 Z2243 48),Z3351,Z5092⟩⟩,⟨⟨⟨Z187,Z5785,Z187,Z187⟩,⟨(R u32 Z1431 32),(R (R Z7403 u37 37) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2483 112),Z3704⟩,⟨⟨Z403,Z6344,Z403,Z403⟩,⟨Z1821,Z7779,Z1821,Z1821⟩,(R Z2835 u115 115),Z4083⟩,⟨⟨Z761,Z6787,Z761,Z761⟩,(R (R Z2108 u9 9) u57 57),(R Z3179 u54 54),Z4737⟩,⟨⟨(R u21 Z1046 21),(R (R Z7009 u37 37) u101 101),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u112 Z2287 112),Z3427,Z5231⟩⟩,⟨⟨⟨Z256,Z5870,Z256,Z256⟩,⟨Z1572,(R Z7491 u98 98),Z1572,Z1572⟩,Z2645,Z3774⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6428,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1868 u98 98),Z7820,(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2958,Z4228⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6844 u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2168,Z3253,Z4863⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R (R Z7148 u37 37) u101 101),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,(R Z2347 u101 101),Z3491,Z5393⟩⟩,⟨⟨⟨Z295,(R (R Z6072 u37 37) u101 101),Z295,Z295⟩,⟨(R u96 Z1652 96),(R (R Z7545 u37 37) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u49 Z2692 49),Z3852⟩,⟨⟨Z616,(R (R Z6607 u37 37) u101 101),Z616,Z616⟩,Z2010,(R (R Z3025 u51 51) u57 57),(R Z4492 u91 91)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6914 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2218,Z3318,Z4971⟩,⟨⟨(R Z1197 u85 85),(R (R Z7255 u74 74) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u112 Z2388 112),Z3543,(R Z5531 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z5681 u91 91),Z159,Z159⟩,⟨(R u90 (R u89 Z1335 89) 90),(R Z7356 u98 98),(R u90 (R u89 Z1335 89) 90),(R u90 (R u89 Z1335 89) 90)⟩,(R u48 Z2471 48),Z3653⟩,⟨⟨(R Z351 u67 67),(R (R Z6262 u37 37) u101 101),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1787 u3 3),(R (R (R Z7746 u37 37) u98 98) u101 101),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2795,Z3880⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z6723 u37 37) u101 101),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R u112 Z2064 112),Z3107,Z4652⟩,⟨⟨Z1027,Z6969,Z1027,Z1027⟩,(R u48 Z2254 48),Z3384,(R Z5137 u91 91)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5800,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 (R u90 Z1452 90) 96),(R Z7446 u98 98),(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,(R u49 Z2500 49),Z3735⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6368,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1839,(R (R Z7801 u37 37) u101 101),Z1839,Z1839⟩,(R Z2862 u54 54),Z4100⟩,⟨⟨Z771,Z6800,Z771,Z771⟩,(R (R Z2134 u73 73) u121 121),(R u118 Z3192 118),Z4761⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u29 29),(R (R Z7014 u37 37) u101 101),(R (R u21 (R Z1064 u17 17) 21) u29 29),(R (R u21 (R Z1064 u17 17) 21) u29 29)⟩,Z2307,Z3445,Z5291⟩⟩,⟨⟨⟨Z267,Z5956,Z267,Z267⟩,⟨(R u96 (R u93 Z1600 93) 96),(R (R (R Z7523 u37 37) u98 98) u101 101),(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,(R (R Z2649 u50 50) u51 51),Z3800⟩,⟨⟨Z565,(R (R (R Z6538 u37 37) u98 98) u101 101),Z565,Z565⟩,Z1942,(R u90 Z2987 90),Z4288⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),(R (R Z6857 u37 37) u101 101),(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50)⟩,(R (R Z2186 u74 74) u98 98),Z3261,Z4882⟩,⟨⟨(R u21 Z1163 21),Z7159,(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u48 Z2359 48),Z3498,Z5416⟩⟩,⟨⟨⟨Z300,Z6110,Z300,Z300⟩,⟨(R u96 Z1656 96),Z7555,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 (R u113 Z2712 113) 118),Z3857⟩,⟨⟨Z622,(R (R Z6618 u37 37) u101 101),Z622,Z622⟩,Z2022,(R (R (R Z3049 u91 91) u115 115) u121 121),Z4564⟩,⟨⟨(R (R (R (R Z988 u67 67) u81 81) u91 91) u115 115),(R (R Z6924 u37 37) u101 101),(R (R (R (R Z988 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z988 u67 67) u81 81) u91 91) u115 115)⟩,Z2226,Z3322,Z5012⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2406 48),Z3615,Z5550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5564,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1221 32),(R Z7310 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2429 112),Z3632⟩,⟨⟨Z310,Z6164,Z310,Z310⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7606 u37 37) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u118 Z2776 118),Z3866⟩,⟨⟨(R u93 Z658 93),(R (R Z6626 u37 37) u101 101),(R u93 Z658 93),(R u93 Z658 93)⟩,(R Z2027 u101 101),Z3077,Z4584⟩,⟨⟨Z993,(R Z6936 u98 98),Z993,Z993⟩,Z2235,Z3328,Z5053⟩⟩,⟨⟨⟨Z178,(R Z5704 u91 91),Z178,Z178⟩,⟨Z1378,(R (R Z7370 u37 37) u101 101),Z1378,Z1378⟩,(R u112 Z2476 112),Z3682⟩,⟨⟨Z378,(R Z6310 u98 98),Z378,Z378⟩,⟨(R Z1812 u115 115),(R Z7765 u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R Z2813 u51 51),Z4012⟩,⟨⟨Z736,(R Z6751 u74 74),Z736,Z736⟩,(R u112 Z2073 112),(R u93 Z3141 93),Z4688⟩,⟨⟨Z1036,(R Z6995 u98 98),Z1036,Z1036⟩,(R u112 Z2274 112),Z3395,Z5176⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5825,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u93 (R u89 Z1505 89) 93),(R (R Z7462 u37 37) u101 101),(R u93 (R u89 Z1505 89) 93),(R u93 (R u89 Z1505 89) 93)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z3763⟩,⟨⟨Z519,Z6394,Z519,Z519⟩,⟨Z1853,(R (R Z7807 u37 37) u101 101),Z1853,Z1853⟩,(R u118 Z2869 118),Z4156⟩,⟨⟨Z777,(R (R Z6810 u37 37) u101 101),Z777,Z777⟩,Z2144,Z3223,Z4822⟩,⟨⟨(R u21 Z1100 21),(R (R Z7074 u37 37) u101 101),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2328,Z3456,Z5338⟩⟩,⟨⟨⟨Z285,(R (R Z5998 u37 37) u101 101),Z285,Z285⟩,⟨(R u96 Z1608 96),(R (R Z7531 u37 37) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2674,Z3830⟩,⟨⟨Z591,(R (R Z6570 u37 37) u101 101),Z591,Z591⟩,(R (R Z1972 u98 98) u101 101),Z2999,Z4392⟩,⟨⟨(R u90 Z926 90),Z6866,(R u90 Z926 90),(R u90 Z926 90)⟩,Z2193,(R u48 (R u32 Z3283 32) 48),Z4915⟩,⟨⟨Z1181,(R Z7208 u74 74),Z1181,Z1181⟩,(R u48 Z2364 48),Z3510,Z5464⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5574,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1236 96),Z7316,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2433 112),Z3641⟩,⟨⟨Z335,(R (R (R Z6203 u37 37) u74 74) u101 101),Z335,Z335⟩,⟨Z1723,(R (R Z7611 u37 37) u101 101),Z1723,Z1723⟩,(R u118 Z2783 118),Z3872⟩,⟨⟨(R Z666 u73 73),Z6660,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u48 Z2038 48),Z3088,Z4611⟩,⟨⟨Z1016,Z6955,Z1016,Z1016⟩,Z2239,Z3337,Z5064⟩⟩,⟨⟨⟨Z183,Z5765,Z183,Z183⟩,⟨(R u32 Z1419 32),(R (R Z7375 u37 37) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2480 112),Z3699⟩,⟨⟨Z383,(R (R Z6320 u37 37) u101 101),Z383,Z383⟩,⟨Z1818,(R (R Z7773 u37 37) u101 101),Z1818,Z1818⟩,Z2827,Z4044⟩,⟨⟨Z747,Z6772,Z747,Z747⟩,Z2084,(R Z3152 u121 121),Z4720⟩,⟨⟨Z1040,(R Z7000 u98 98),Z1040,Z1040⟩,(R u112 Z2281 112),Z3418,Z5202⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5849,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1533 32),(R (R Z7467 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u118 (R u113 Z2553 113) 118),Z3769⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6418 u37 37) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1865 u98 98),(R (R Z7815 u37 37) u101 101),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2885,Z4200⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6839 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2159,Z3248,Z4859⟩,⟨⟨(R u118 Z1134 118),(R (R Z7137 u37 37) u101 101),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2343 u101 101),Z3467,Z5374⟩⟩,⟨⟨⟨Z292,Z6020,Z292,Z292⟩,⟨(R u96 Z1645 96),(R (R Z7542 u37 37) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2678 u115 115),Z3848⟩,⟨⟨(R Z612 u74 74),(R (R Z6604 u37 37) u101 101),(R Z612 u74 74),(R Z612 u74 74)⟩,(R Z1999 u37 37),Z3018,Z4411⟩,⟨⟨Z941,(R (R Z6907 u74 74) u98 98),Z941,Z941⟩,Z2205,(R u112 (R u96 Z3309 96) 112),Z4942⟩,⟨⟨Z1194,(R Z7214 u74 74),Z1194,Z1194⟩,(R u112 Z2385 112),Z3524,(R Z5524 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5585,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u96 Z1244 96),(R Z7353 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2437 112),Z3647⟩,⟨⟨(R Z347 u67 67),Z6238,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R Z7742 u37 37) u98 98) u101 101),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z2787,Z3876⟩,⟨⟨Z695,Z6704,Z695,Z695⟩,(R u48 Z2050 48),Z3103,Z4632⟩,⟨⟨Z1021,Z6965,Z1021,Z1021⟩,(R u48 Z2247 48),Z3352,Z5095⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5786,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1432 32),(R (R Z7415 u37 37) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2484 112),Z3706⟩,⟨⟨Z404,Z6350,Z404,Z404⟩,⟨Z1822,(R (R Z7797 u37 37) u101 101),Z1822,Z1822⟩,(R Z2836 u115 115),Z4084⟩,⟨⟨Z763,(R Z6796 u98 98),Z763,Z763⟩,(R (R Z2109 u9 9) u57 57),Z3181,Z4741⟩,⟨⟨(R u21 Z1052 21),(R (R Z7010 u37 37) u101 101),(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z2295,Z3428,Z5234⟩⟩,⟨⟨⟨Z261,Z5871,Z261,Z261⟩,⟨(R u32 Z1577 32),(R (R Z7493 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2646,Z3793⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u91 91),Z6440,(R (R (R Z562 u67 67) u73 73) u91 91),(R (R (R Z562 u67 67) u73 73) u91 91)⟩,⟨(R Z1870 u98 98),Z7830,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R (R Z2967 u50 50) u57 57),Z4232⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6846 u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R Z2183 u98 98),Z3255,Z4865⟩,⟨⟨Z1148,(R (R Z7149 u37 37) u101 101),Z1148,Z1148⟩,Z2348,Z3493,Z5394⟩⟩,⟨⟨⟨Z296,Z6080,Z296,Z296⟩,⟨(R u96 Z1653 96),Z7548,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3854⟩,⟨⟨(R Z617 u74 74),(R (R Z6608 u37 37) u101 101),(R Z617 u74 74),(R Z617 u74 74)⟩,Z2013,Z3031,(R Z4500 u91 91)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6915 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2219,Z3319,Z4978⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 Z2389 112),Z3572,Z5543⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z5684 u91 91),Z160,Z160⟩,⟨(R u90 (R u89 Z1337 89) 90),(R Z7360 u98 98),(R u90 (R u89 Z1337 89) 90),(R u90 (R u89 Z1337 89) 90)⟩,(R u112 Z2472 112),Z3654⟩,⟨⟨(R Z352 u67 67),Z6270,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7747 u37 37) u98 98) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2796,Z3881⟩,⟨⟨(R Z721 u94 94),Z6724,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u112 Z2065 112),Z3108,Z4660⟩,⟨⟨Z1028,Z6970,Z1028,Z1028⟩,(R u48 Z2260 48),Z3385,Z5148⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5801,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z7453 u37 37) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3756⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u26 26),(R (R Z6370 u37 37) u101 101),(R (R (R Z483 u2 2) u9 9) u26 26),(R (R (R Z483 u2 2) u9 9) u26 26)⟩,⟨Z1840,(R (R Z7802 u37 37) u101 101),Z1840,Z1840⟩,(R Z2864 u54 54),Z4104⟩,⟨⟨Z772,Z6802,Z772,Z772⟩,(R (R Z2135 u73 73) u121 121),(R u118 Z3201 118),Z4769⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R Z7015 u37 37) u101 101),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2308,Z3451,Z5309⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5966,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z7524 u98 98),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R (R Z2650 u50 50) u51 51),Z3821⟩,⟨⟨Z567,(R (R (R Z6539 u37 37) u98 98) u101 101),Z567,Z567⟩,(R (R Z1945 u37 37) u54 54),(R u90 Z2988 90),Z4292⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),(R (R Z6859 u37 37) u101 101),(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50)⟩,(R (R Z2187 u74 74) u98 98),Z3262,Z4900⟩,⟨⟨(R u21 Z1164 21),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2360 48),Z3500,Z5423⟩⟩,⟨⟨⟨Z302,Z6120,Z302,Z302⟩,⟨(R u96 Z1657 96),Z7564,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2718 113),Z3858⟩,⟨⟨Z627,(R (R Z6620 u37 37) u101 101),Z627,Z627⟩,Z2023,(R (R (R Z3051 u91 91) u115 115) u121 121),Z4568⟩,⟨⟨Z989,Z6925,Z989,Z989⟩,Z2228,Z3323,Z5017⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2408 48),Z3616,Z5558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5565,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1229 96),(R (R Z7312 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2430 112),Z3633⟩,⟨⟨Z320,(R Z6170 u74 74),Z320,Z320⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7608 u37 37) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u118 Z2779 118),Z3868⟩,⟨⟨Z659,(R (R Z6627 u37 37) u101 101),Z659,Z659⟩,(R Z2029 u101 101),Z3078,Z4587⟩,⟨⟨Z999,(R (R Z6938 u37 37) u101 101),Z999,Z999⟩,Z2236,Z3331,Z5058⟩⟩,⟨⟨⟨Z180,(R Z5706 u91 91),Z180,Z180⟩,⟨Z1380,(R (R Z7371 u37 37) u101 101),Z1380,Z1380⟩,(R u112 Z2477 112),Z3684⟩,⟨⟨Z379,(R (R Z6317 u37 37) u101 101),Z379,Z379⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7769 u37 37) u101 101),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2815,Z4024⟩,⟨⟨Z738,(R (R (R Z6756 u37 37) u74 74) u101 101),Z738,Z738⟩,(R u112 Z2074 112),(R u93 Z3146 93),Z4692⟩,⟨⟨Z1037,(R Z6997 u98 98),Z1037,Z1037⟩,(R u112 Z2275 112),Z3397,Z5189⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5827,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u93 Z1508 93),(R (R Z7464 u37 37) u101 101),(R u93 Z1508 93),(R u93 Z1508 93)⟩,(R u118 (R u113 Z2549 113) 118),Z3764⟩,⟨⟨Z522,Z6396,Z522,Z522⟩,⟨Z1854,(R (R Z7812 u37 37) u101 101),Z1854,Z1854⟩,(R u118 Z2870 118),Z4168⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6812,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2145,Z3233,Z4825⟩,⟨⟨(R u21 Z1101 21),(R (R Z7087 u37 37) u101 101),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2333,Z3460,Z5339⟩⟩,⟨⟨⟨Z286,(R (R Z5999 u37 37) u101 101),Z286,Z286⟩,⟨(R u32 Z1633 32),Z7533,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2675 u115 115),Z3831⟩,⟨⟨Z599,(R (R Z6571 u37 37) u101 101),Z599,Z599⟩,Z1977,Z3005,Z4396⟩,⟨⟨(R u90 Z927 90),Z6870,(R u90 Z927 90),(R u90 Z927 90)⟩,Z2200,(R u48 (R u32 Z3284 32) 48),Z4921⟩,⟨⟨Z1184,(R Z7211 u74 74),Z1184,Z1184⟩,(R u112 Z2375 112),Z3517,Z5484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5576,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1238 96),Z7318,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2434 112),Z3642⟩,⟨⟨Z336,(R (R (R Z6204 u37 37) u74 74) u101 101),Z336,Z336⟩,⟨(R Z1734 u2 2),Z7619,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u118 Z2784 118),Z3873⟩,⟨⟨Z676,Z6664,Z676,Z676⟩,(R u48 Z2041 48),Z3092,Z4619⟩,⟨⟨Z1017,(R Z6961 u98 98),Z1017,Z1017⟩,Z2240,Z3339,Z5067⟩⟩,⟨⟨⟨Z184,Z5767,Z184,Z184⟩,⟨(R u32 Z1420 32),(R (R Z7376 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2481 112),Z3701⟩,⟨⟨Z386,Z6322,Z386,Z386⟩,⟨Z1819,(R (R Z7774 u37 37) u101 101),Z1819,Z1819⟩,Z2833,Z4055⟩,⟨⟨Z748,Z6784,Z748,Z748⟩,(R Z2105 u9 9),Z3158,Z4727⟩,⟨⟨Z1041,(R (R Z7001 u37 37) u101 101),Z1041,Z1041⟩,(R u112 Z2285 112),Z3420,Z5213⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1534 32),Z7468,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u118 (R u113 Z2555 113) 118),Z3771⟩,⟨⟨Z545,(R (R Z6420 u37 37) u101 101),Z545,Z545⟩,⟨(R Z1866 u98 98),(R (R Z7816 u37 37) u101 101),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2891,Z4216⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6840 u37 37) u98 98) u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2162,Z3249,Z4861⟩,⟨⟨(R u118 Z1137 118),(R (R Z7145 u37 37) u101 101),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R Z2345 u101 101),Z3488,Z5381⟩⟩,⟨⟨⟨Z293,(R Z6036 u74 74),Z293,Z293⟩,⟨(R u96 Z1646 96),(R (R Z7543 u37 37) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2679 u115 115),Z3849⟩,⟨⟨(R Z613 u74 74),(R (R Z6605 u37 37) u101 101),(R Z613 u74 74),(R Z613 u74 74)⟩,(R Z2001 u37 37),(R (R Z3020 u51 51) u57 57),Z4416⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R Z6909 u37 37) u74 74) u101 101),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2209,(R u112 (R u96 Z3310 96) 112),Z4946⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z7219 u37 37) u74 74) u101 101),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2386 112),Z3525,(R Z5526 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5666 u91 91),Z141,Z141⟩,⟨(R u96 Z1245 96),(R (R (R Z7354 u37 37) u98 98) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2458 48),Z3649⟩,⟨⟨(R Z348 u67 67),Z6242,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1765,(R (R (R Z7744 u37 37) u98 98) u101 101),Z1765,Z1765⟩,Z2789,Z3877⟩,⟨⟨Z706,Z6715,Z706,Z706⟩,(R u112 Z2058 112),Z3104,Z4639⟩,⟨⟨Z1023,Z6967,Z1023,Z1023⟩,(R u48 Z2248 48),Z3359,(R Z5128 u91 91)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5787,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 (R u90 Z1450 90) 96),(R Z7444 u98 98),(R u96 (R u90 Z1450 90) 96),(R u96 (R u90 Z1450 90) 96)⟩,(R u112 Z2485 112),Z3708⟩,⟨⟨Z405,Z6352,Z405,Z405⟩,⟨Z1828,(R (R Z7799 u37 37) u101 101),Z1828,Z1828⟩,(R Z2839 u115 115),Z4087⟩,⟨⟨Z764,Z6797,Z764,Z764⟩,Z2110,(R Z3184 u54 54),Z4751⟩,⟨⟨(R u21 Z1058 21),(R (R Z7012 u37 37) u101 101),(R u21 Z1058 21),(R u21 Z1058 21)⟩,Z2301,Z3430,(R Z5248 u91 91)⟩⟩,⟨⟨⟨Z262,(R (R Z5923 u37 37) u101 101),Z262,Z262⟩,⟨(R u32 Z1578 32),Z7497,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2647,Z3794⟩,⟨⟨(R (R Z563 u67 67) u91 91),(R Z6536 u98 98),(R (R Z563 u67 67) u91 91),(R (R Z563 u67 67) u91 91)⟩,Z1924,(R (R (R Z2970 u26 26) u50 50) u57 57),Z4248⟩,⟨⟨Z883,(R (R Z6848 u37 37) u101 101),Z883,Z883⟩,(R (R Z2184 u74 74) u98 98),Z3258,Z4866⟩,⟨⟨(R u21 Z1160 21),(R (R Z7150 u37 37) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2350 48),Z3495,Z5412⟩⟩,⟨⟨⟨Z297,Z6092,Z297,Z297⟩,⟨(R u96 Z1654 96),Z7549,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3855⟩,⟨⟨Z618,(R (R Z6614 u37 37) u101 101),Z618,Z618⟩,Z2020,(R (R Z3046 u115 115) u121 121),(R Z4512 u91 91)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6918,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2223,Z3320,(R Z4992 u91 91)⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z7265 u37 37) u74 74) u101 101),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2402 48),Z3578,Z5547⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5686 u91 91),Z161,Z161⟩,⟨(R u90 (R u89 Z1342 89) 90),(R (R Z7362 u37 37) u101 101),(R u90 (R u89 Z1342 89) 90),(R u90 (R u89 Z1342 89) 90)⟩,(R u112 Z2473 112),Z3672⟩,⟨⟨Z353,Z6272,Z353,Z353⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7755 u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2797,Z3886⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z6728,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,(R u112 Z2067 112),(R (R Z3130 u29 29) u57 57),Z4671⟩,⟨⟨Z1031,(R Z6992 u98 98),Z1031,Z1031⟩,(R u48 Z2261 48),Z3388,Z5158⟩⟩,⟨⟨⟨Z194,Z5813,Z194,Z194⟩,⟨(R u96 Z1457 96),Z7454,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2507 113),Z3758⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u26 26),(R (R Z6372 u37 37) u101 101),(R (R (R Z484 u2 2) u9 9) u26 26),(R (R (R Z484 u2 2) u9 9) u26 26)⟩,⟨Z1850,(R (R Z7804 u37 37) u101 101),Z1850,Z1850⟩,Z2865,Z4119⟩,⟨⟨Z773,Z6804,Z773,Z773⟩,Z2136,(R Z3207 u94 94),Z4774⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u29 29),Z7032,(R (R u21 (R Z1067 u17 17) 21) u29 29),(R (R u21 (R Z1067 u17 17) 21) u29 29)⟩,Z2314,Z3452,Z5330⟩⟩,⟨⟨⟨Z276,Z5970,Z276,Z276⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z7525 u98 98),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R (R Z2651 u50 50) u51 51),Z3823⟩,⟨⟨Z569,(R (R (R Z6540 u37 37) u98 98) u101 101),Z569,Z569⟩,(R (R Z1948 u37 37) u54 54),(R u90 Z2991 90),Z4300⟩,⟨⟨(R u90 Z920 90),(R (R Z6860 u37 37) u101 101),(R u90 Z920 90),(R u90 Z920 90)⟩,(R (R Z2188 u74 74) u98 98),Z3264,Z4904⟩,⟨⟨Z1167,(R (R (R Z7194 u37 37) u74 74) u101 101),Z1167,Z1167⟩,(R u48 Z2361 48),Z3503,Z5427⟩⟩,⟨⟨⟨Z303,(R (R Z6138 u37 37) u101 101),Z303,Z303⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R (R Z7589 u37 37) u98 98) u101 101),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,(R u118 Z2763 118),Z3859⟩,⟨⟨(R (R Z643 u9 9) u29 29),(R (R Z6622 u37 37) u101 101),(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,(R Z2024 u101 101),Z3052,Z4572⟩,⟨⟨Z990,Z6928,Z990,Z990⟩,Z2229,Z3325,Z5019⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2410 48),Z3618,Z5559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1232 96),Z7313,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2431 112),Z3637⟩,⟨⟨(R Z326 u3 3),(R (R (R Z6201 u37 37) u74 74) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7609 u37 37) u101 101),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u118 Z2781 118),Z3869⟩,⟨⟨(R u93 Z660 93),(R (R Z6628 u37 37) u101 101),(R u93 Z660 93),(R u93 Z660 93)⟩,Z2030,Z3080,Z4588⟩,⟨⟨Z1005,Z6946,Z1005,Z1005⟩,Z2237,Z3333,(R Z5061 u91 91)⟩⟩,⟨⟨⟨Z181,(R Z5707 u91 91),Z181,Z181⟩,⟨(R Z1381 u25 25),(R (R Z7373 u37 37) u101 101),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 Z2478 112),Z3686⟩,⟨⟨Z380,(R (R Z6318 u37 37) u101 101),Z380,Z380⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7770 u37 37) u101 101),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2821,Z4028⟩,⟨⟨Z742,Z6770,Z742,Z742⟩,(R u112 Z2076 112),(R u93 Z3147 93),Z4707⟩,⟨⟨Z1038,(R Z6998 u98 98),Z1038,Z1038⟩,(R u112 Z2279 112),Z3412,(R Z5196 u91 91)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5832,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u93 (R u89 Z1511 89) 93),(R (R Z7465 u37 37) u101 101),(R u93 (R u89 Z1511 89) 93),(R u93 (R u89 Z1511 89) 93)⟩,(R u113 Z2550 113),Z3765⟩,⟨⟨Z531,(R Z6410 u98 98),Z531,Z531⟩,⟨Z1863,(R (R Z7813 u37 37) u101 101),Z1863,Z1863⟩,(R u118 Z2878 118),Z4187⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6814,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2146,Z3234,(R Z4839 u91 91)⟩,⟨⟨(R Z1121 u54 54),(R (R Z7099 u37 37) u101 101),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2340,Z3462,(R Z5357 u91 91)⟩⟩,⟨⟨⟨Z287,(R (R Z6000 u37 37) u101 101),Z287,Z287⟩,⟨(R u32 Z1642 32),(R (R Z7539 u37 37) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2676 u115 115),Z3842⟩,⟨⟨Z600,(R (R Z6572 u37 37) u101 101),Z600,Z600⟩,Z1984,Z3006,Z4400⟩,⟨⟨(R Z932 u81 81),(R (R Z6893 u37 37) u101 101),(R Z932 u81 81),(R Z932 u81 81)⟩,Z2203,(R u112 (R u96 Z3300 96) 112),Z4927⟩,⟨⟨Z1192,(R Z7212 u74 74),Z1192,Z1192⟩,(R u112 Z2376 112),Z3519,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1241 96),(R (R Z7324 u37 37) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2435 112),Z3644⟩,⟨⟨Z340,(R Z6212 u74 74),Z340,Z340⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R Z7733 u37 37) u98 98) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u118 Z2785 118),Z3874⟩,⟨⟨Z679,Z6668,Z679,Z679⟩,(R u48 Z2045 48),Z3099,Z4620⟩,⟨⟨Z1018,(R (R Z6963 u37 37) u101 101),Z1018,Z1018⟩,Z2241,Z3341,Z5078⟩⟩,⟨⟨⟨Z185,Z5771,Z185,Z185⟩,⟨(R u32 Z1430 32),Z7380,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2482 112),Z3703⟩,⟨⟨Z391,Z6340,Z391,Z391⟩,⟨Z1820,(R (R Z7775 u37 37) u101 101),Z1820,Z1820⟩,(R Z2834 u115 115),Z4056⟩,⟨⟨Z749,(R (R Z6785 u37 37) u101 101),Z749,Z749⟩,(R (R Z2107 u9 9) u57 57),Z3165,Z4732⟩,⟨⟨(R u21 Z1045 21),Z7002,(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u112 Z2286 112),Z3425,Z5227⟩⟩,⟨⟨⟨Z247,Z5865,Z247,Z247⟩,⟨(R u32 Z1535 32),Z7476,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2628,Z3773⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u91 91),Z6426,(R (R (R Z559 u67 67) u73 73) u91 91),(R (R (R Z559 u67 67) u73 73) u91 91)⟩,⟨(R Z1867 u98 98),(R (R Z7817 u37 37) u101 101),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2946,Z4220⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6842 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2165,Z3251,Z4862⟩,⟨⟨(R u118 Z1140 118),(R (R Z7146 u37 37) u101 101),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z2346 u101 101),Z3489,Z5389⟩⟩,⟨⟨⟨Z294,(R (R Z6070 u37 37) u101 101),Z294,Z294⟩,⟨(R u96 Z1647 96),(R (R Z7544 u37 37) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2681,Z3850⟩,⟨⟨(R Z614 u74 74),(R (R Z6606 u37 37) u101 101),(R Z614 u74 74),(R Z614 u74 74)⟩,Z2009,(R (R Z3023 u51 51) u57 57),(R Z4488 u91 91)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6910 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2217,Z3317,Z4956⟩,⟨⟨(R Z1196 u85 85),(R (R (R (R Z7249 u37 37) u74 74) u98 98) u101 101),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u112 Z2387 112),Z3531,(R Z5529 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z5671 u91 91),Z158,Z158⟩,⟨(R u96 Z1247 96),(R Z7355 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2465 48),Z3651⟩,⟨⟨(R Z349 u67 67),(R Z6254 u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1770,(R (R (R Z7745 u37 37) u98 98) u101 101),Z1770,Z1770⟩,Z2791,Z3878⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z6718,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,(R u112 Z2061 112),Z3105,Z4644⟩,⟨⟨Z1025,Z6968,Z1025,Z1025⟩,(R u48 Z2253 48),Z3378,(R Z5132 u91 91)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5795,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 (R u90 Z1451 90) 96),(R (R (R Z7445 u37 37) u98 98) u101 101),(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,(R u112 Z2487 112),Z3710⟩,⟨⟨Z472,(R Z6362 u98 98),Z472,Z472⟩,⟨Z1834,(R (R Z7800 u37 37) u101 101),Z1834,Z1834⟩,Z2840,Z4091⟩,⟨⟨Z765,(R (R Z6798 u37 37) u101 101),Z765,Z765⟩,(R (R Z2133 u73 73) u121 121),(R u118 Z3189 118),Z4758⟩,⟨⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R Z7013 u37 37) u101 101),(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,Z2302,Z3433,Z5271⟩⟩,⟨⟨⟨Z263,Z5930,Z263,Z263⟩,⟨(R u32 Z1582 32),(R Z7522 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2648,Z3799⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u91 91),(R (R (R Z6537 u37 37) u98 98) u101 101),(R (R (R Z564 u67 67) u73 73) u91 91),(R (R (R Z564 u67 67) u73 73) u91 91)⟩,Z1937,(R (R (R Z2971 u26 26) u50 50) u57 57),Z4276⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6856 u37 37) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R Z2185 u74 74),Z3260,Z4875⟩,⟨⟨(R u21 Z1161 21),(R (R Z7151 u37 37) u101 101),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2351 48),Z3496,Z5414⟩⟩,⟨⟨⟨Z299,Z6108,Z299,Z299⟩,⟨(R u96 Z1655 96),Z7553,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 (R u113 Z2708 113) 118),Z3856⟩,⟨⟨Z620,(R (R Z6616 u37 37) u101 101),Z620,Z620⟩,Z2021,(R (R (R Z3047 u91 91) u115 115) u121 121),Z4560⟩,⟨⟨(R (R (R (R Z986 u67 67) u81 81) u91 91) u115 115),(R Z6922 u98 98),(R (R (R (R Z986 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z986 u67 67) u81 81) u91 91) u115 115)⟩,Z2224,Z3321,(R Z5001 u91 91)⟩,⟨⟨Z1201,(R (R (R Z7266 u37 37) u74 74) u101 101),Z1201,Z1201⟩,(R u48 Z2405 48),Z3613,Z5548⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z5692 u91 91),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z7363,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,(R u112 Z2474 112),Z3674⟩,⟨⟨Z354,Z6284,Z354,Z354⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7757 u98 98),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2807,Z3976⟩,⟨⟨Z724,Z6729,Z724,Z724⟩,(R u112 Z2070 112),(R (R Z3131 u29 29) u57 57),Z4672⟩,⟨⟨Z1034,(R (R (R Z6993 u37 37) u98 98) u101 101),Z1034,Z1034⟩,(R u112 Z2269 112),Z3392,Z5163⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5815,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1458 96),Z7455,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2509 113),Z3759⟩,⟨⟨Z512,Z6378,Z512,Z512⟩,⟨Z1851,(R (R Z7805 u37 37) u101 101),Z1851,Z1851⟩,(R Z2866 u54 54),Z4124⟩,⟨⟨Z774,(R Z6808 u98 98),Z774,Z774⟩,Z2139,Z3211,Z4775⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u29 29),(R (R (R Z7045 u37 37) u74 74) u101 101),(R (R u21 (R Z1068 u17 17) 21) u29 29),(R (R u21 (R Z1068 u17 17) 21) u29 29)⟩,(R Z2319 u37 37),Z3454,Z5336⟩⟩,⟨⟨⟨Z277,Z5974,Z277,Z277⟩,⟨(R u96 Z1606 96),(R Z7527 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2652 u50 50) u51 51),Z3828⟩,⟨⟨Z588,(R Z6548 u98 98),Z588,Z588⟩,(R u118 Z1966 118),(R u90 Z2992 90),Z4308⟩,⟨⟨Z921,(R (R Z6861 u37 37) u101 101),Z921,Z921⟩,Z2189,(R u48 (R u32 Z3274 32) 48),(R Z4909 u91 91)⟩,⟨⟨Z1173,(R (R Z7205 u74 74) u98 98),Z1173,Z1173⟩,(R u48 Z2362 48),Z3505,Z5430⟩⟩,⟨⟨⟨Z308,(R (R Z6140 u37 37) u101 101),Z308,Z308⟩,⟨Z1659,(R (R Z7597 u37 37) u101 101),Z1659,Z1659⟩,(R u118 Z2764 118),Z3860⟩,⟨⟨(R u93 Z647 93),(R (R Z6624 u37 37) u101 101),(R u93 Z647 93),(R u93 Z647 93)⟩,(R Z2025 u101 101),Z3054,Z4576⟩,⟨⟨Z991,Z6929,Z991,Z991⟩,Z2230,Z3326,Z5020⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2411 48),Z3619,Z5561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19128 ok19128)
