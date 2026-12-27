import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24836 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7822122127965194256400) (lf 548875) (lf 548875)) (node (lf 11879653521) (lf 5682236760618164142088) (lf 11879653521) (lf 11879653521)) (node (lf 2072797) (lf 137447141064724) (lf 2072797) (lf 2072797)) (lf 3490125)) (node (node (lf 9346855575561) (lf 9371909843336049639448) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 9002956938666584981512) (lf 137451705696443) (lf 137451705696443)) (node (lf 68727597867093) (lf 9076743922658138800150) (lf 68727597867093) (lf 68727597867093)) (lf 102265520676922)) (node (node (lf 10537361555) (lf 1044923633363648520) (lf 10537361555) (lf 10537361555)) (node (lf 1459208065542299714) (lf 1071933684510408716) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16980599029) (lf 8781541981979301953572) (lf 16980599029) (lf 16980599029)) (lf 810737553727979550)) (node (node (lf 89464347826477860678565896) (lf 1107967980363235350) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14430150867) (lf 882783596853903374) (lf 14430150867) (lf 14430150867)) (node (lf 3244315) (lf 9224317901636362715206) (lf 3244315) (lf 3244315)) (lf 98966985867316))) (node (node (node (lf 40134926082057) (lf 7822230214356251344912) (lf 40134926082057) (lf 40134926082057)) (node (lf 103366442524836) (lf 1098953083653881864) (lf 103366442524836) (lf 103366442524836)) (node (lf 23757406274) (lf 1099005860212703252) (lf 23757406274) (lf 23757406274)) (lf 3514795)) (node (node (lf 115459056910483) (lf 954848888547278876) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091067) (lf 639588115450806284) (lf 16980091067) (lf 16980091067)) (node (lf 1135041812513849524) (lf 882790193923670042) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954852740864573456)) (node (node (lf 8117414157133615939724) (lf 891801246301208588) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 8560235083095773691916) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153061709118554302) (lf 9224471005331995918372) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 783718698635870248)) (node (node (lf 7181017099) (lf 945846087204503585) (lf 7181017099) (lf 7181017099)) (node (lf 120960574963908) (lf 9002902898769591320590) (lf 120960574963908) (lf 120960574963908)) (node (lf 3227941) (lf 9076897078030818508882) (lf 3227941) (lf 3227941)) (lf 900822190994817082))) (node (node (node (lf 1812045835) (lf 6346391613663047041048) (lf 1812045835) (lf 1812045835)) (node (lf 135252279746710) (lf 9076491713382424199176) (lf 135252279746710) (lf 135252279746710)) (node (lf 8255299691) (lf 9076491721079005593622) (lf 8255299691) (lf 8255299691)) (lf 3539313)) (node (node (lf 118207768879251) (lf 9150404802561591132190) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341871) (lf 1098955282677137420) (lf 8523341871) (lf 8523341871)) (node (lf 1144050661371822262) (lf 8781541976481743814682) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 900809545872900120)) (node (node (lf 270365) (lf 1071945231530573838) (lf 270365) (lf 270365)) (node (lf 51132458639373) (lf 891790796242714638) (lf 51132458639373) (lf 51132458639373)) (node (lf 3260675) (lf 1071972167417741350) (lf 3260675) (lf 3260675)) (lf 837764099630121004)) (node (node (lf 12684992653) (lf 945863682545041476) (lf 12684992653) (lf 12684992653)) (node (lf 118211594469526) (lf 882787994900283412) (lf 118211594469526) (lf 118211594469526)) (lf 3260715) (lf 1135017068199903304))) (node (node (node (lf 95118293082253) (lf 7822230218754297856024) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622839) (lf 1098953083654029320) (lf 16711622839) (lf 16711622839)) (node (lf 139654084812974) (lf 1098960780235423766) (lf 139654084812974) (lf 139654084812974)) (lf 3391869)) (node (node (lf 84628054252200188107194376) (lf 954862082686812212) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 8781343810401557757964) (lf 1564861) (lf 1564861)) (node (lf 2056315) (lf 891802890870767652) (lf 2056315) (lf 2056315)) (lf 810737553593761820)) (node (node (lf 774711505958748292) (lf 135250735710228) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436448841) (lf 7231817309306648477710) (lf 5436448841) (lf 5436448841)) (node (lf 3293455) (lf 9076689904751377694788) (lf 3293455) (lf 3293455)) (lf 95668450983982)) (node (node (lf 1450033) (lf 1126034058066739316) (lf 1450033) (lf 1450033)) (node (lf 2056413) (lf 90162503909396) (lf 2056413) (lf 2056413)) (lf 3547567) (lf 1144046257687216240)))) (node (node (node (node (lf 1335443) (lf 6420178585559972954128) (lf 1335443) (lf 1335443)) (node (lf 168229171806260) (lf 7305550239107557474312) (lf 168229171806260) (lf 168229171806260)) (node (lf 16980353181) (lf 1098986069003108372) (lf 16980353181) (lf 16980353181)) (lf 3277139)) (node (node (lf 82209907429036952849072136) (lf 7822131141761518780444) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705688218) (lf 9003056017858387312648) (lf 137451705688218) (lf 137451705688218)) (node (lf 1675405039931916340) (lf 9076870023447705403414) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 734173610343907344)) (node (node (lf 837756402579759250) (lf 1125988426656464904) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14228717765) (lf 7305793435686459179020) (lf 14228717765) (lf 14228717765)) (node (lf 16980549853) (lf 8560235096289913225252) (lf 16980549853) (lf 16980549853)) (lf 89620801486878)) (node (node (lf 128104447385737) (lf 882794047985975322) (lf 128104447385737) (lf 128104447385737)) (node (lf 1089988771796639890) (lf 1071934784022036494) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 3391773) (lf 9003083073541012045894) (lf 3391773) (lf 3391773)) (lf 1116991674574110772))) (node (node (node (lf 110510650499205) (lf 7896107262643771342864) (lf 110510650499205) (lf 110510650499205)) (node (lf 134153036538020) (lf 675614713446580232) (lf 134153036538020) (lf 134153036538020)) (node (lf 66528037642313) (lf 1108016358136594452) (lf 66528037642313) (lf 66528037642313)) (lf 3260771)) (node (node (lf 46732801187861) (lf 7379454321087469649950) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 8559928838321111941132) (lf 12684992669) (lf 12684992669)) (node (lf 69827109511223) (lf 1071941381091803162) (lf 69827109511223) (lf 69827109511223)) (lf 1134996725959720976)) (node (node (lf 52228882915343) (lf 1044923633632083980) (lf 52228882915343) (lf 52228882915343)) (node (lf 99135164195684672269221896) (lf 9224317869750525509644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1056889) (lf 1044942872669356070) (lf 1056889) (lf 1056889)) (lf 900812295390167080)) (node (node (lf 7181131787) (lf 1098968479837356068) (lf 7181131787) (lf 7181131787)) (node (lf 1761367) (lf 9076743918260092289038) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 9224480049914646020200) (lf 3162407) (lf 3162407)) (lf 954865381221621818))) (node (node (node (lf 221195) (lf 711652309108768792) (lf 221195) (lf 221195)) (node (lf 3825655861) (lf 7305649318299359805448) (lf 3825655861) (lf 3825655861)) (node (lf 2064624) (lf 7305649325995941199894) (lf 2064624) (lf 2064624)) (lf 3252619)) (node (node (lf 100615985488019) (lf 9371909846634584522782) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325087) (lf 675616912469835788) (lf 12819325087) (lf 12819325087)) (node (lf 2039929) (lf 8781596019677272358938) (lf 2039929) (lf 2039929)) (lf 963859940656201752)) (node (node (lf 1319069) (lf 90162369667092) (lf 1319069) (lf 1319069)) (node (lf 12249052440094493409292) (lf 1107963581577723918) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 3326211) (lf 1071984262045827110) (lf 3326211) (lf 3326211)) (lf 954857689941966892)) (node (node (lf 3288719375) (lf 945864784204152902) (lf 3288719375) (lf 3288719375)) (node (lf 5973401673) (lf 1098960780235292692) (lf 5973401673) (lf 5973401673)) (lf 3195187) (lf 136350381572172))) (node (node (node (lf 94568470126724) (lf 9150404799263056248856) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416524441) (lf 7748515291257270468616) (lf 12416524441) (lf 12416524441)) (node (lf 13577380161131920359472) (lf 7748515298953851863062) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506557)) (node (node (lf 828750302635278472) (lf 10805583892) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548473) (lf 738667307253137420) (lf 1548473) (lf 1548473)) (node (lf 140204713140467) (lf 1098968476816818212) (lf 140204713140467) (lf 140204713140467)) (lf 900809546141335580)) (node (node (lf 1324087980348211239) (lf 738678859641421846) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436416017) (lf 9002704740385986658318) (lf 5436416017) (lf 5436416017)) (node (lf 3457297) (lf 9224317900536851087428) (lf 3457297) (lf 3457297)) (lf 963865988708352046)) (node (node (lf 3288703017) (lf 5534653800828964536328) (lf 3288703017) (lf 3288703017)) (node (lf 1728667) (lf 1044925280483049492) (lf 1728667) (lf 1728667)) (lf 3293509) (lf 5756068777307456864272)))) (node (node (node (node (lf 13221568645) (lf 711647911062257680) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 9002650693891923230728) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 1098987168514752532) (lf 778333) (lf 778333)) (lf 3424599)) (node (node (lf 114908697043081) (lf 7379481341585722294300) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 9224443968341068857352) (lf 4094074909) (lf 4094074909)) (node (lf 134706483601589) (lf 7231862351899992031258) (lf 134706483601589) (lf 134706483601589)) (lf 783715955024183312)) (node (node (lf 85837127663781805736280084) (lf 725162012774154252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14228693124) (lf 9076680866765797359628) (lf 14228693124) (lf 14228693124)) (node (lf 115457138711704186634747966) (lf 9224317882944665042980) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 963859941058854942)) (node (node (lf 1044936279962452104) (lf 1071945232335880218) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 46734814781461) (lf 7748515294555805351950) (lf 46734814781461) (lf 46734814781461)) (node (lf 3359007) (lf 9224471024023693590598) (lf 3359007) (lf 3359007)) (lf 900819991971561526))) (node (node (node (lf 110511187435657) (lf 6346382606463792283672) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228309031) (lf 9224047651573859532808) (lf 4228309031) (lf 4228309031)) (node (lf 1621357445551554600) (lf 1126035154961088532) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3211631)) (node (node (lf 30238650343447) (lf 6641611579735509680158) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 9224011624975863758860) (lf 4228341815) (lf 4228341815)) (node (lf 1684415537855774774) (lf 7305793443383040573466) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 734173610880778264)) (node (node (lf 87421577519247) (lf 88520215658510) (lf 87421577519247) (lf 87421577519247)) (node (lf 110514274869385) (lf 9224443970540092112908) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105593) (lf 1126007667169984550) (lf 2105593) (lf 2105593)) (lf 1080956280485314600)) (node (node (lf 1342130966965354506) (lf 108862456250406) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 65426780905495) (lf 9224416950041839468558) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309863) (lf 9224480056511715786868) (lf 3309863) (lf 3309863)) (lf 1116994973108994106))) (node (node (node (lf 42333143932939) (lf 6715371531134182948888) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825639465) (lf 9002749773083725561864) (lf 3825639465) (lf 3825639465)) (node (lf 2064556) (lf 9002749780780306956310) (lf 2064556) (lf 2064556)) (lf 3449251)) (node (node (lf 963870386017198226) (lf 7896026211044618059816) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819226783) (lf 9002686724887965515788) (lf 12819226783) (lf 12819226783)) (node (lf 113643749955257345633878072) (lf 9076843004048964386842) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1144003925751349272)) (node (node (lf 1351717) (lf 17247289364) (lf 1351717) (lf 1351717)) (node (lf 16040730823) (lf 7231799294908138962958) (lf 16040730823) (lf 16040730823)) (node (lf 3514795) (lf 1108016358136594470) (lf 3514795) (lf 3514795)) (lf 1144008874291871788)) (node (node (lf 7449468943) (lf 1126008769299300422) (lf 7449468943) (lf 7449468943)) (node (lf 8120901717) (lf 84664945688596) (lf 8120901717) (lf 8120901717)) (lf 3326259) (lf 1080980469741125716))) (node (node (node (lf 25840603750411) (lf 7822320290746845429784) (lf 25840603750411) (lf 25840603750411)) (node (lf 516155) (lf 9224254817156718952456) (lf 516155) (lf 516155)) (node (lf 9445818464106941382832) (lf 9224254824853300346902) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3408255)) (node (node (lf 32437673631771) (lf 725162012505718792) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 8781388846397831544844) (lf 1515681) (lf 1515681)) (node (lf 16980598971) (lf 7748515306650433257508) (lf 16980598971) (lf 16980598971)) (lf 963856087936163868)) (node (node (lf 1384489) (lf 891801246972297238) (lf 1384489) (lf 1384489)) (node (lf 1712273) (lf 7231862345302922264590) (lf 1712273) (lf 1712273)) (node (lf 3293461) (lf 9076870048736472842308) (lf 3293461) (lf 3293461)) (lf 1116988376039227438)) (node (node (lf 7583703057) (lf 7231754255613330292744) (lf 7583703057) (lf 7583703057)) (node (lf 1810525) (lf 1125990074983677972) (lf 1810525) (lf 1810525)) (lf 3227975) (lf 6862873421732043227152)))) (node (node (node (node (lf 1122313) (lf 7379454313390888255504) (lf 1122313) (lf 1122313)) (node (lf 3557072917) (lf 74769340989448) (lf 3557072917) (lf 3557072917)) (node (lf 1810593) (lf 1098993765584617492) (lf 1810593) (lf 1810593)) (lf 3408225)) (node (node (lf 7674638256168252833928) (lf 7822230220953321111580) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 639588114242846732) (lf 8389107741) (lf 8389107741)) (node (lf 139104664330421) (lf 8781388854094412939290) (lf 139104664330421) (lf 139104664330421)) (lf 837759150552727568)) (node (node (lf 121508719730843) (lf 88520081588236) (lf 121508719730843) (lf 121508719730843)) (node (lf 179226167271490) (lf 8781541968785162420236) (lf 179226167271490) (lf 179226167271490)) (node (lf 140204578889967) (lf 9003083054849314373668) (lf 140204578889967) (lf 140204578889967)) (lf 1134996726899245086)) (node (node (lf 3154485259) (lf 90170758316068) (lf 3154485259) (lf 3154485259)) (node (lf 121510330785989) (lf 9224254820455253835790) (lf 121510330785989) (lf 121510330785989)) (node (lf 3490079) (lf 9224416987425234813010) (lf 3490079) (lf 3490079)) (lf 1080963977066709046))) (node (node (node (lf 900812294115631236) (lf 702645109854011416) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 65424633159703) (lf 7305604282303086018568) (lf 65424633159703) (lf 65424633159703)) (node (lf 136355549880520) (lf 7305604289999667413014) (lf 136355549880520) (lf 136355549880520)) (lf 3342703)) (node (node (lf 1252030385236410391) (lf 6862999530218191224862) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 76968364245004) (lf 4228309039) (lf 4228309039)) (node (lf 136905775308983) (lf 9002893898167406329882) (lf 136905775308983) (lf 136905775308983)) (lf 783709902542848024)) (node (node (lf 855771900802187406) (lf 88520215805966) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128106595131529) (lf 693632409685622798) (lf 128106595131529) (lf 128106595131529)) (node (lf 3195139) (lf 1098987168514752550) (lf 3195139) (lf 3195139)) (lf 783720904101576748)) (node (node (lf 4094009381) (lf 137449758998566) (lf 4094009381) (lf 4094009381)) (node (lf 118211661586583) (lf 9224470993237368012814) (lf 118211661586583) (lf 118211661586583)) (lf 3522857) (lf 109962102145096))) (node (node (node (lf 42334217707533) (lf 6715398552731947221016) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639513) (lf 891787497707978760) (lf 8120639513) (lf 8120639513)) (node (lf 1648379043718709294) (lf 891795194289373206) (lf 1648379043718709294) (lf 1648379043718709294)) (lf 3244411)) (node (node (lf 13745439023113) (lf 9371765740242601426990) (lf 13745439023113) (lf 13745439023113)) (node (lf 466977) (lf 7231817308207136849932) (lf 466977) (lf 466977)) (node (lf 1153058410315284712) (lf 9076897047244492931098) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 774708756574732316)) (node (node (lf 160532187643941) (lf 127554154201108) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630351) (lf 9076473702282449567758) (lf 1630351) (lf 1630351)) (node (lf 3178765) (lf 1126035154961088550) (lf 3178765) (lf 3178765)) (lf 837765199141748782)) (node (node (lf 130853696299150) (lf 1126015366369067090) (lf 130853696299150) (lf 130853696299150)) (node (lf 8120901657) (lf 1071941381091704852) (lf 8120901657) (lf 8120901657)) (lf 3440961) (lf 1080981569252753494))) (node (node (node (lf 11745239183) (lf 9371846792941266337816) (lf 11745239183) (lf 11745239183)) (node (lf 8254873627) (lf 9076689871766028861448) (lf 8254873627) (lf 8254873627)) (node (lf 16846348531) (lf 9224263832052555104278) (lf 16846348531) (lf 16846348531)) (lf 3539327)) (node (node (lf 87421711769747) (lf 88519813152776) (lf 87421711769747) (lf 87421711769747)) (node (lf 581699) (lf 882782497342275596) (lf 581699) (lf 581699)) (node (lf 14020102025499227619388) (lf 9076680879959936892964) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 756694358199435294)) (node (node (lf 57727112241189) (lf 1071945232067444758) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 8781388847497343172622) (lf 1728595) (lf 1728595)) (node (lf 3408153) (lf 9224480030123436720196) (lf 3408153) (lf 3408153)) (lf 819754099167117364)) (node (node (lf 16174686383) (lf 8781280757807751200776) (lf 16174686383) (lf 16174686383)) (node (lf 8389369933) (lf 127550328455188) (lf 8389369933) (lf 8389369933)) (lf 3424585) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 17314627594) (lf 7895909104260166680592) (lf 17314627594) (lf 17314627594)) (node (lf 16174686377) (lf 6051171642093026263048) (lf 16174686377) (lf 16174686377)) (node (lf 1810589) (lf 891820483057057812) (lf 1810589) (lf 1810589)) (lf 3162451)) (node (node (lf 44531361898505) (lf 6346391615862070296604) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004373065261210) (lf 9076743914961557405704) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68727597867061) (lf 9224317875248083648534) (lf 68727597867061) (lf 68727597867061)) (lf 734170311808974864)) (node (node (lf 12550643867) (lf 1071945231127920648) (lf 12550643867) (lf 12550643867)) (node (lf 1459212463588810818) (lf 1098955282677284876) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139105067245789) (lf 9002902910864219226148) (lf 139105067245789) (lf 139105067245789)) (lf 819744752982736926)) (node (node (lf 97318121808009) (lf 1125988427595989014) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295916691) (lf 891790796242862094) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 9003056051943247773766) (lf 3277083) (lf 3277083)) (lf 954862087988478004))) (node (node (node (lf 1188989886728962057) (lf 7379517363785671557136) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1098981675520925860) (lf 1107960283042840584) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1990819) (lf 1108013059601661972) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 29139004497941) (lf 6420223629252828135454) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 7231763265011608305676) (lf 12685058221) (lf 12685058221)) (node (lf 1135043461982617780) (lf 891797393312628762) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 963859940119330832)) (node (node (lf 990895282853224588) (lf 945844441829752844) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 40136939708425) (lf 8781596011980690964492) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153061708850118846) (lf 9224480012531250675748) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 810740302842593320)) (node (node (lf 3959808011) (lf 945846092506480676) (lf 3959808011) (lf 3959808011)) (node (lf 134155184283858) (lf 9224263827654508593166) (lf 134155184283858) (lf 134155184283858)) (node (lf 3260709) (lf 9224471030620763357266) (lf 3260709) (lf 3260709)) (lf 102265520750650))) (node (node (node (lf 106507) (lf 6420178589958019465240) (lf 106507) (lf 106507)) (node (lf 1107989974287310998) (lf 9224065665972369047560) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 909419) (lf 9224065673668950442006) (lf 909419) (lf 909419)) (lf 3178869)) (node (node (lf 100615985504407) (lf 9371765731446508404766) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341855) (lf 1107962482066096140) (lf 8523341855) (lf 8523341855)) (node (lf 1117028513516011702) (lf 9076689881661633511450) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 900803493190197272)) (node (node (lf 270361) (lf 1125988427059118094) (lf 270361) (lf 270361)) (node (lf 1495245659191222340) (lf 945833992576466958) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 3285391) (lf 1098993765584617510) (lf 3285391) (lf 3285391)) (lf 900814494413422636)) (node (node (lf 846773498580074636) (lf 1098986072023400516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 135254360342678) (lf 891795194289242132) (lf 135254360342678) (lf 135254360342678)) (lf 3309867) (lf 1144024267454660680))) (node (node (node (lf 85771571798148) (lf 7379517368183718068248) (lf 85771571798148) (lf 85771571798148)) (node (lf 12416622761) (lf 1107960283042988040) (lf 12416622761) (lf 12416622761)) (node (lf 1974385) (lf 1107967979624382486) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 101715094462601) (lf 8855401025763917086774) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564857) (lf 9002704739286475030540) (lf 1564857) (lf 1564857)) (node (lf 13946306041455445884986) (lf 945846087204519972) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 810733699330375708)) (node (node (lf 810740302977712260) (lf 137449758998548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7583965261) (lf 7305604285601620901902) (lf 7583965261) (lf 7583965261)) (node (lf 3375377) (lf 9224263857341322543172) (lf 3375377) (lf 3375377)) (lf 95662612439086)) (node (node (lf 3288719401) (lf 1126035157578367094) (lf 3288719401) (lf 3288719401)) (node (lf 1810587) (lf 882795691481792532) (lf 1810587) (lf 1810587)) (lf 3178821) (lf 1135043456478969976)))) (node (node (node (node (lf 10872832132) (lf 6641539514444890226704) (lf 10872832132) (lf 10872832132)) (node (lf 20535754804) (lf 7748272096877392019464) (lf 20535754804) (lf 20535754804)) (node (lf 8523604055) (lf 1107993268392067092) (lf 8523604055) (lf 8523604055)) (lf 3293523)) (node (node (lf 82209907429036952849055752) (lf 7895918118056491204636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548349) (lf 9076842994153359736840) (lf 1548349) (lf 1548349)) (node (lf 1675407238955171892) (lf 9224443976037650251798) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 756694357259911184)) (node (node (lf 15944730714125) (lf 725157614727577612) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561655931012) (lf 7748515293456293724172) (lf 116561655931012) (lf 116561655931012)) (node (lf 9445872513900345000124) (lf 8781596025174830497828) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 86866519416862)) (node (node (lf 828759099802157192) (lf 891801247240732698) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1744981) (lf 1098956382188912654) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 9076870049835984470086) (lf 3440925) (lf 3440925)) (lf 1135006073083625524))) (node (node (node (lf 92919001325701) (lf 963849490866470928) (lf 92919001325701) (lf 92919001325701)) (node (lf 1098981675520925860) (lf 7231799291609604079624) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 66528037642281) (lf 1126030756914511892) (lf 66528037642281) (lf 66528037642281)) (lf 3309923)) (node (node (lf 1243039680132481045) (lf 7895963155152276619294) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091053) (lf 8781289767206029213708) (lf 16980091053) (lf 16980091053)) (node (lf 66528440148023) (lf 1098962979258679322) (lf 66528440148023) (lf 66528440148023)) (lf 1144003925214478352)) (node (node (lf 86441664369572614550798358) (lf 1098966829160628236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485861384) (lf 9076842996352382992396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056881) (lf 1071964470836232230) (lf 1056881) (lf 1056881)) (lf 92369916100648)) (node (node (lf 1342104577880981514) (lf 1107975676205760545) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 65426781003847) (lf 8781695092272004923406) (lf 65426781003847) (lf 65426781003847)) (node (lf 3211559) (lf 9076897093423981297774) (lf 3211559) (lf 3211559)) (lf 963872585778118714))) (node (node (node (lf 1155085) (lf 7822131139562495524888) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 7748371176069194350600) (lf 3825655849) (lf 3825655849)) (node (lf 16913399980) (lf 7748371183765775745046) (lf 16913399980) (lf 16913399980)) (lf 3375481)) (node (node (lf 118209782210711) (lf 7379508369780556333096) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 7231799293808627335180) (lf 12819292335) (lf 12819292335)) (node (lf 66528440393833) (lf 9002956948562189631514) (lf 66528440393833) (lf 66528440393833)) (lf 1080953530968047640)) (node (node (lf 1319065) (lf 90170758299668) (lf 1319065) (lf 1319065)) (node (lf 1712327) (lf 1125977980355641358) (lf 1712327) (lf 1712327)) (node (lf 3350935) (lf 1099005860212703270) (lf 3350935) (lf 3350935)) (lf 963864889196724268)) (node (node (lf 4228243495) (lf 1071965573770756166) (lf 4228243495) (lf 4228243495)) (node (lf 8120901719) (lf 1107967979624251412) (lf 8120901719) (lf 8120901719)) (lf 3227955) (lf 138549404860492))) (node (node (node (lf 1171471) (lf 9371765728147973521432) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 8560172030501967134728) (lf 16711622825) (lf 16711622825)) (node (lf 16175194345) (lf 8781532967083465801750) (lf 16175194345) (lf 16175194345)) (lf 3539325)) (node (node (lf 101165808427144) (lf 725156514947497992) (lf 101165808427144) (lf 101165808427144)) (node (lf 1548465) (lf 7231862344203410636812) (lf 1548465) (lf 1548465)) (node (lf 17114833147) (lf 1107975676205776932) (lf 17114833147) (lf 17114833147)) (lf 89620667269148)) (node (node (lf 161631296618535) (lf 88520752676886) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965201) (lf 9076491716680959082510) (lf 7583965201) (lf 7583965201)) (node (lf 3490065) (lf 9076843027138708570180) (lf 3490065) (lf 3490065)) (lf 963865983540813870)) (node (node (lf 3288702993) (lf 5682227753418909384712) (lf 3288702993) (lf 3288702993)) (node (lf 16846053531) (lf 1071946878649925652) (lf 16846053531) (lf 16846053531)) (lf 3342661) (lf 5829855753602429288464)))) (node (node (node (node (lf 11074117765) (lf 7822131135164449013776) (lf 11074117765) (lf 11074117765)) (node (lf 3825639461) (lf 9076437670186895654920) (lf 3825639461) (lf 3825639461)) (node (lf 761937) (lf 1107994367903711252) (lf 761937) (lf 761937)) (lf 3539287)) (node (node (lf 7674566190327676371080) (lf 7822203199355556839452) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 9076897037348888281096) (lf 8389107765) (lf 8389107765)) (node (lf 139104933028053) (lf 7305649328194964455450) (lf 139104933028053) (lf 139104933028053)) (lf 783705504496336912)) (node (node (lf 85837127663781805736280076) (lf 725164211797442572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 9224254819355742208012) (lf 1630279) (lf 1630279)) (node (lf 115457138711704186634616894) (lf 8781695104366632828964) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 963857187447791646)) (node (node (lf 1044936280432255112) (lf 1098966830100152346) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 64327135158293) (lf 8781532962685419290638) (lf 64327135158293) (lf 64327135158293)) (node (lf 3408159) (lf 9224480031222948347974) (lf 3408159) (lf 3408159)) (lf 100066497495094))) (node (node (node (lf 110512261243017) (lf 6641530511643681980440) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691307031) (lf 6051225685288554807304) (lf 3691307031) (lf 3691307031)) (node (lf 136905372803273) (lf 6051225692985136201750) (lf 136905372803273) (lf 136905372803273)) (lf 3244399)) (node (node (lf 47830836387863) (lf 6715398556030482104350) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 675616911396077580) (lf 4228341807) (lf 4228341807)) (node (lf 140204444672243) (lf 7748515301152875118618) (lf 140204444672243) (lf 140204444672243)) (lf 756694357796782104)) (node (node (lf 105014032031895) (lf 725162012908371982) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107132035271) (lf 9224470992137856385036) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105585) (lf 945864778902454310) (lf 2105585) (lf 2105585)) (lf 1116985077504344104)) (node (node (lf 1342130966965370890) (lf 115459526115366) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 103366625961301253300994070) (lf 9003083042754686468110) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326247) (lf 1135009371618508858))) (node (node (node (lf 42334217674763) (lf 7379454317788934766616) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825639449) (lf 9076536749378697986056) (lf 3825639449) (lf 3825639449)) (node (lf 1957999) (lf 9076536757075279380502) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 963870386419859607) (lf 7822320299542938452008) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325167) (lf 9224047653772882788364) (lf 17114325167) (lf 17114325167)) (node (lf 136905775554793) (lf 9224416956638909235226) (lf 136905775554793) (lf 136905775554793)) (lf 734173611149213724)) (node (node (lf 29140078370853) (lf 107762944606228) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027382927) (lf 7305586271203111387150) (lf 14027382927) (lf 14027382927)) (node (lf 3547567) (lf 1126030756914511910) (lf 3547567) (lf 3547567)) (lf 810743601377476654)) (node (node (lf 61026049777679) (lf 1044950573076250706) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973385241) (lf 882790193923571732) (lf 5973385241) (lf 5973385241)) (lf 3350935) (lf 1117009266760155220))) (node (node (node (lf 1215997189231337482) (lf 7896107267041817853976) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 483355) (lf 8560181037701221892104) (lf 483355) (lf 483355)) (node (lf 16577896691) (lf 7748524306153106620438) (lf 16577896691) (lf 16577896691)) (lf 3441023)) (node (node (lf 1270031589472165898) (lf 725164211529007112) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 1450145) (lf 9002749775282748817420) (lf 1450145) (lf 1450145)) (node (lf 17114816699) (lf 8560172045895129923620) (lf 17114816699) (lf 17114816699)) (lf 1116982328255512604)) (node (node (lf 26940786663461) (lf 945844442500841494) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948553) (lf 7305649321597894688782) (lf 16174948553) (lf 16174948553)) (node (lf 3326229) (lf 9224444001326417690692) (lf 3326229) (lf 3326229)) (lf 1116988373153112110)) (node (node (lf 11879702701) (lf 7305541231908302716936) (lf 11879702701) (lf 11879702701)) (node (lf 6241820749) (lf 107756703236116) (lf 6241820749) (lf 6241820749)) (lf 3260743) (lf 7379382255796850196496)))) (node (node (node (node (lf 22541666230281) (lf 7895981161854204739600) (lf 22541666230281) (lf 22541666230281)) (node (lf 7852171301) (lf 882780298318872584) (lf 7852171301) (lf 7852171301)) (node (lf 1712289) (lf 1108000964973576212) (lf 1712289) (lf 1712289)) (lf 3440993)) (node (node (lf 10403111059) (lf 7379517370382741323804) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 5534662810227242549260) (lf 12685107381) (lf 12685107381)) (node (lf 1135043461982863572) (lf 9002749782979330211866) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 900809545336029200)) (node (node (lf 846764701413228684) (lf 882782497342234636) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14430052551) (lf 9002902897670079692812) (lf 14430052551) (lf 14430052551)) (node (lf 140204578824383) (lf 9076870031144286797860) (lf 140204578824383) (lf 140204578824383)) (lf 1144003926154002462)) (node (node (lf 7181033517) (lf 882795691481792545) (lf 7181033517) (lf 7181033517)) (node (lf 134704470319301) (lf 7748524301755060109326) (lf 134704470319301) (lf 134704470319301)) (node (lf 3522847) (lf 9003083080138081812562) (lf 3522847) (lf 3522847)) (lf 1116992774085738550))) (node (node (node (lf 900812294652502148) (lf 7895909108658213191704) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465954168982) (lf 7748326140072920563720) (lf 104465954168982) (lf 104465954168982)) (node (lf 136355549880488) (lf 8559982887014198624278) (lf 136355549880488) (lf 136355549880488)) (lf 3457393)) (node (node (lf 1252047979033067543) (lf 7379508364282998194206) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 882782497342128140) (lf 4228309023) (lf 4228309023)) (node (lf 135805995245751) (lf 9076680874462378754074) (lf 135805995245751) (lf 135805995245751)) (lf 810737553325326360)) (node (node (lf 855771900802154638) (lf 882794047180668942) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1044949476249747652) (lf 738668406630416398) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3219847) (lf 1107994367903711270) (lf 3219847) (lf 3219847)) (lf 783720897659125804)) (node (node (lf 3020201997) (lf 891820489163980868) (lf 3020201997) (lf 3020201997)) (node (lf 135804116164759) (lf 693636807732150292) (lf 135804116164759) (lf 135804116164759)) (lf 3162411) (lf 963880282359513160))) (node (node (node (lf 42334217805837) (lf 7895990173451506008088) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639157) (lf 945830694041731080) (lf 12416639157) (lf 12416639157)) (node (lf 1648386740300103726) (lf 945838390623125526) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3277179)) (node (node (lf 31337759301653) (lf 7822257255745224917044) (lf 31337759301653) (lf 31337759301653)) (node (lf 1056825) (lf 7305604284502109274124) (lf 1056825) (lf 1056825)) (node (lf 1153058410315284664) (lf 9224470999834437779482) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 774704902311346204)) (node (node (lf 160532187676709) (lf 134148203487252) (lf 160532187676709) (lf 160532187676709)) (node (lf 1958031) (lf 9224047654872394416142) (lf 1958031) (lf 1958031)) (node (lf 3244301) (lf 7748524331441874059332) (lf 3244301) (lf 3244301)) (lf 837765192699297838)) (node (node (lf 1071961176731410574) (lf 1071984265468428392) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1810643) (lf 1098962979258581012) (lf 1810643) (lf 1810643)) (lf 3473729) (lf 1117010366271782998))) (node (node (node (lf 11745353871) (lf 954846689524023320) (lf 11745353871) (lf 11745353871)) (node (lf 138001394393243) (lf 9224263824355973709832) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577880275) (lf 8560235088593331830806) (lf 16577880275) (lf 16577880275)) (lf 95668450910254)) (node (node (lf 102815008792731) (lf 74775448043528) (lf 102815008792731) (lf 102815008792731)) (node (lf 680003) (lf 891789696731234316) (lf 680003) (lf 680003)) (node (lf 114852675792889672658288700) (lf 9224254832549881741348) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 774708756708950046)) (node (node (lf 57727112241161) (lf 1098966829831716886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1522263958689046594) (lf 9002749776382260445198) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3424537) (lf 8781596043866528170054) (lf 3424537) (lf 3424537)) (lf 837768497676632116)) (node (node (lf 11879686313) (lf 9002641686692668473352) (lf 11879686313) (lf 11879686313)) (node (lf 6241755165) (lf 130849265991700) (lf 6241755165) (lf 6241755165)) (lf 3391821) (lf 5829873768000938803216))))) (node (node (node (node (node (lf 1204357) (lf 6198817656675055681552) (lf 1204357) (lf 1204357)) (node (lf 16174686353) (lf 639585916427550728) (lf 16174686353) (lf 16174686353)) (node (lf 16980353237) (lf 945863679390810132) (lf 16980353237) (lf 16980353237)) (lf 3195219)) (node (node (lf 82209907356971112272592904) (lf 7379409283991684235292) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1126004373065261210) (lf 9224317867551502254088) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 66528305913909) (lf 9076843001849941131286) (lf 66528305913909) (lf 66528305913909)) (lf 734172510832263184)) (node (node (lf 12550660251) (lf 1098966828892192776) (lf 12550660251) (lf 12550660251)) (node (lf 1459212463857246274) (lf 1107962482066243596) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16980599005) (lf 9076689887159191650340) (lf 16980599005) (lf 16980599005)) (lf 837759151492251678)) (node (node (lf 101716168319113) (lf 738675003700289562) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309215443) (lf 945833992576614414) (lf 16309215443) (lf 16309215443)) (node (lf 3293467) (lf 9076843028238220197958) (lf 3293467) (lf 3293467)) (lf 963869287243235380))) (node (node (node (lf 84122371432581) (lf 900799095412162576) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036562613) (lf 1125974681820758024) (lf 134153036562613) (lf 134153036562613)) (node (lf 1982626) (lf 1126027458379579412) (lf 1982626) (lf 1982626)) (lf 3195235)) (node (node (lf 46731190542357) (lf 6641584558137745408030) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 7305550241306580729868) (lf 12685058205) (lf 12685058205)) (node (lf 2023543) (lf 945840589646381082) (lf 2023543) (lf 2023543)) (lf 1080953530431176720)) (node (node (lf 1302559) (lf 1157540562351046668) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 9002956940865608237068) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056895) (lf 891820483057057830) (lf 1056895) (lf 1056895)) (lf 819747502097350696)) (node (node (lf 7181131823) (lf 1044925284308811812) (lf 7181131823) (lf 7181131823)) (node (lf 134154714497220) (lf 8781596013080202592270) (lf 134154714497220) (lf 134154714497220)) (node (lf 3309861) (lf 9224480037820018114642) (lf 3309861) (lf 3309861)) (lf 102259682205754))) (node (node (node (lf 1812062219) (lf 6862900447727854010392) (lf 1812062219) (lf 1812062219)) (node (lf 135252682399894) (lf 738665108229881864) (lf 135252682399894) (lf 135252682399894)) (node (lf 1007723) (lf 738672804811276310) (lf 1007723) (lf 1007723)) (lf 3309941)) (node (node (lf 118208171548823) (lf 963857187447865374) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 1125976880844013580) (lf 12819325111) (lf 12819325111)) (node (lf 1144050661371592886) (lf 9224263834251578359834) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 89620398833688)) (node (node (lf 270353) (lf 88520752545812) (lf 270353) (lf 270353)) (node (lf 12249052440094493409292) (lf 1071934784021889038) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 3293443) (lf 1108000964973576230) (lf 3293443) (lf 3293443)) (lf 94568939356204)) (node (node (lf 1433647) (lf 1107993271278157892) (lf 1433647) (lf 1433647)) (node (lf 135254360244374) (lf 945838390622994452) (lf 135254360244374) (lf 135254360244374)) (lf 3326251) (lf 116559171977292))) (node (node (node (lf 94567664820356) (lf 7896026202248525037592) (lf 94567664820356) (lf 94567664820356)) (node (lf 12416622745) (lf 1125974681820905480) (lf 12416622745) (lf 12416622745)) (node (lf 13577380161132323012656) (lf 1125982378402299926) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3441021)) (node (node (lf 87971199107208) (lf 9150548930943806783542) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564849) (lf 9076491715581447454732) (lf 1564849) (lf 1564849)) (node (lf 1702428837122228282) (lf 1044925280483065892) (lf 1702428837122228282) (lf 1702428837122228282)) (lf 819744752848519196)) (node (node (lf 810742502000967812) (lf 725164212468531222) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436448785) (lf 7748326143371455447054) (lf 5436448785) (lf 5436448785)) (node (lf 3408145) (lf 8781596042767016542276) (lf 3408145) (lf 3408145)) (lf 954858789453594670)) (node (node (lf 3288719377) (lf 5239505895649074839560) (lf 3288719377) (lf 3288719377)) (node (lf 16846135451) (lf 891802890870751252) (lf 16846135451) (lf 16846135451)) (lf 3195205) (lf 1144050655733727352)))) (node (node (node (node (lf 9463472261) (lf 6862900443329807499280) (lf 9463472261) (lf 9463472261)) (node (lf 20535787572) (lf 8559928836122088685576) (lf 20535787572) (lf 20535787572)) (node (lf 6376054815) (lf 1126007667169984532) (lf 6376054815) (lf 6376054815)) (lf 3342675)) (node (node (lf 79724190736521) (lf 6641584557038233780252) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124085) (lf 9224416946743304585224) (lf 4094124085) (lf 4094124085)) (node (lf 139104933028083) (lf 9076897045045469675542) (lf 139104933028083) (lf 139104933028083)) (lf 774708755769425936)) (node (node (lf 85835946946058649289785356) (lf 88520081440780) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13423386756) (lf 8781532961585907662860) (lf 13423386756) (lf 13423386756)) (node (lf 2089087) (lf 9002956954059747770404) (lf 2089087) (lf 2089087)) (lf 954852741804097566)) (node (node (lf 1044936280432255140) (lf 945844442769276954) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 48933972369477) (lf 1125977980355788814) (lf 48933972369477) (lf 48933972369477)) (node (lf 3473693) (lf 9224444002425929318470) (lf 3473693) (lf 3473693)) (lf 1144013272338382900))) (node (node (node (lf 110511187370117) (lf 5829873772398985314328) (lf 110511187370117) (lf 110511187370117)) (node (lf 1499191) (lf 7305586267904576503816) (lf 1499191) (lf 1499191)) (node (lf 62129453998121) (lf 1108019656671526932) (lf 62129453998121) (lf 62129453998121)) (lf 3342691)) (node (node (lf 1243039680132513813) (lf 6420241643651337650206) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091037) (lf 9002650696090946486284) (lf 16980091037) (lf 16980091037)) (node (lf 69826975031351) (lf 1107970178647638042) (lf 69826975031351) (lf 69826975031351)) (lf 734172511369134104)) (node (node (lf 86441664369572614550798350) (lf 1107974028415385612) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912455614661) (lf 9224416948942327840780) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105599) (lf 1098986069003108390) (lf 2105599) (lf 2105599)) (lf 954855490918711336)) (node (node (lf 1342130966965370924) (lf 1125990074983677985) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 47834326425623) (lf 9003056021156922195982) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227943) (lf 9224471046013926146158) (lf 3227943) (lf 3227943)) (lf 963872580610580538))) (node (node (node (lf 15944059559947) (lf 8855148807692109463576) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825655833) (lf 8560027915313891016712) (lf 3825655833) (lf 3825655833)) (node (lf 1966252) (lf 8560027923010472411158) (lf 1966252) (lf 1966252)) (lf 3408249)) (node (node (lf 819742003801809042) (lf 7822230227550390878248) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292319) (lf 7305586270103599759372) (lf 12819292319) (lf 12819292319)) (node (lf 113643749955258445950812216) (lf 9076743924857162055706) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116982327987077144)) (node (node (lf 1319057) (lf 141298250317844) (lf 1319057) (lf 1319057)) (node (lf 1958097) (lf 5682272792713718054926) (lf 1958097) (lf 1958097)) (node (lf 3449251) (lf 1108013059601661990) (lf 3449251) (lf 3449251)) (lf 1116987276527599660)) (node (node (lf 3154436111) (lf 1098987171535028294) (lf 3154436111) (lf 3154436111)) (node (lf 5973401625) (lf 1125982378402168852) (lf 5973401625) (lf 5973401625)) (lf 3277107) (lf 139648916504652))) (node (node (node (lf 17043571204107) (lf 7379535382582227583000) (lf 17043571204107) (lf 17043571204107)) (node (lf 16711622809) (lf 8781532959386884407304) (lf 16711622809) (lf 16711622809)) (node (lf 132507192074449) (lf 9002893895968383074326) (lf 132507192074449) (lf 132507192074449)) (lf 3359103)) (node (node (lf 1269787) (lf 630578723279699976) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 7305649320498383061004) (lf 1548449) (lf 1548449)) (node (lf 140204713140411) (lf 1125990074983694372) (lf 140204713140411) (lf 140204713140411)) (lf 85767007789084)) (node (node (lf 161631833489447) (lf 882794047717539862) (lf 161631833489447) (lf 161631833489447)) (node (lf 1712329) (lf 9224065669270903930894) (lf 1712329) (lf 1712329)) (node (lf 3178773) (lf 9224416979728653418564) (lf 3178773) (lf 3178773)) (lf 1080959579020197934)) (node (node (lf 3288670225) (lf 6051162634893771505672) (lf 3288670225) (lf 3288670225)) (node (lf 2056347) (lf 1098968476816801812) (lf 2056347) (lf 2056347)) (lf 3162439) (lf 6346364587667236257808)))) (node (node (node (node (lf 13221601413) (lf 7895918111459421437968) (lf 13221601413) (lf 13221601413)) (node (lf 4094074917) (lf 9224011622776840503304) (lf 4094074917) (lf 4094074917)) (node (lf 106390194915959185433296928) (lf 1126008766681628692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3318163)) (node (node (lf 7674638256168252850316) (lf 6862999529118679597084) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 9224470989938833129480) (lf 4094009373) (lf 4094009373)) (node (lf 139104933028021) (lf 7748371185964799000602) (lf 139104933028021) (lf 139104933028021)) (lf 810737552788455440)) (node (node (lf 85837127663781805736230924) (lf 738678858970333196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179225227747394) (lf 7748524300655548481548) (lf 179225227747394) (lf 179225227747394)) (node (lf 115457138711704186097745982) (lf 9076843009546522525732) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1080953531370700830)) (node (node (lf 8560118009301034107016) (lf 1107974029354909722) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 64327135043605) (lf 9002893891570336563214) (lf 64327135043605) (lf 64327135043605)) (node (lf 3440927) (lf 8781695129655400267858) (lf 3440927) (lf 3440927)) (lf 954863187500105782))) (node (node (node (lf 756688309946753156) (lf 6862891440528599253016) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7986405415) (lf 693629111956094984) (lf 7986405415) (lf 7986405415)) (node (lf 136905372803241) (lf 693636808537489430) (lf 136905372803241) (lf 136905372803241)) (lf 3285391)) (node (node (lf 47832447000599) (lf 6862972508620426952734) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 693631310173995020) (lf 4228341791) (lf 4228341791)) (node (lf 140204444672215) (lf 8560172040397571784730) (lf 140204444672215) (lf 140204444672215)) (lf 774708756306296856)) (node (node (lf 720663361889681550) (lf 725164211931660302) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128106595147913) (lf 9224479999337111142412) (lf 128106595147913) (lf 128106595147913)) (node (lf 3162371) (lf 1044943972181000230) (lf 3162371) (lf 3162371)) (lf 1134999476013858856)) (node (node (lf 1417261) (lf 127554154201126) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 9076870019049658892302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424553) (lf 1144016570873266234))) (node (node (node (lf 24740957921293) (lf 7895963151853741735960) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639541) (lf 9224110701968642834440) (lf 8120639541) (lf 8120639541)) (node (lf 69826572574827) (lf 9224110709665224228886) (lf 69826572574827) (lf 69826572574827)) (lf 3187075)) (node (node (lf 963870386419851410) (lf 7822230230848925761582) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325151) (lf 6051225687487578062860) (lf 17114325151) (lf 17114325151)) (node (lf 136905775554745) (lf 9076870025646728658970) (lf 136905775554745) (lf 136905775554745)) (lf 711654507528044572)) (node (node (lf 1315079681447624741) (lf 108862456250388) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 16040730767) (lf 7748308128972945932302) (lf 16040730767) (lf 16040730767)) (node (lf 3178761) (lf 1108019656671526950) (lf 3178761) (lf 3178761)) (lf 819750800632234030)) (node (node (lf 104465417232526) (lf 1098993768604794962) (lf 104465417232526) (lf 104465417232526)) (node (lf 8120901705) (lf 891797393312530452) (lf 8120901705) (lf 8120901705)) (lf 3375425) (lf 1135023665269669972))) (node (node (node (lf 1215997190170861578) (lf 8855337958876459368472) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1007675) (lf 8781541966586139164680) (lf 1007675) (lf 1007675)) (node (lf 16846332147) (lf 8781541974282720559126) (lf 16846332147) (lf 16846332147)) (lf 3473791)) (node (node (lf 1270046982634954762) (lf 738678858701897736) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 9445588753034933305504) (lf 9076536751577721241612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1144052860663513274) (lf 8781532974780047196196) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 1134996726765027356)) (node (node (lf 31338833174565) (lf 1044923634303172630) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399313) (lf 7748371179367729233934) (lf 14027399313) (lf 14027399313)) (node (lf 3211543) (lf 9076897070334237114436) (lf 3211543) (lf 3211543)) (lf 1135002774548742190)) (node (node (lf 11879702697) (lf 7748263089678137262088) (lf 11879702697) (lf 11879702697)) (node (lf 8389369941) (lf 108856349081620) (lf 8389369941) (lf 8389369941)) (lf 3293511) (lf 684626313297985552)))) (node (node (node (node (lf 40133852274697) (lf 6715398548333900709904) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852171285) (lf 891787497707831304) (lf 7852171285) (lf 7852171285)) (node (lf 140752254009504) (lf 1126015363751493652) (lf 140752254009504) (lf 140752254009504)) (lf 3473761)) (node (node (lf 14161207443) (lf 7822257242551085383708) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 5682236762817187397644) (lf 12685107373) (lf 12685107373)) (node (lf 1135043461982863540) (lf 9076536759274302636058) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 89619861962768)) (node (node (lf 990879889489084556) (lf 882794047046451212) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14362935495) (lf 9076689873965052117004) (lf 14362935495) (lf 14362935495)) (node (lf 1153061709118619886) (lf 9224443983734231646244) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 774711505823563816)) (node (node (lf 3959791627) (lf 882795697723179044) (lf 3959791627) (lf 3959791627)) (node (lf 134705007206597) (lf 8560181040999756775438) (lf 134705007206597) (lf 134705007206597)) (node (lf 3178789) (lf 9076870056433054236754) (lf 3178789) (lf 3178789)) (lf 1135007172595253302))) (node (node (node (lf 900812294652559497) (lf 8855139800492854706200) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135252682408119) (lf 8559982879317617229832) (lf 135252682408119) (lf 135252682408119)) (node (lf 131957033337000) (lf 8781343815899115896854) (lf 131957033337000) (lf 131957033337000)) (lf 3482023)) (node (node (lf 1252047979033116695) (lf 7822230222052832739358) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 891789696731086860) (lf 8523341879) (lf 8523341879)) (node (lf 140204310192311) (lf 9224254827052323602458) (lf 140204310192311) (lf 140204310192311)) (lf 819744752580083736)) (node (node (lf 1318945) (lf 1157532865903755278) (lf 1318945) (lf 1318945)) (node (lf 936859236700815496) (lf 78067875872782) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3227907) (lf 1126008766681628710) (lf 3227907) (lf 3227907)) (lf 810742501865848876)) (node (node (lf 11879686285) (lf 945863679390810145) (lf 11879686285) (lf 11879686285)) (node (lf 135804116066455) (lf 738672804676943892) (lf 135804116066455) (lf 135804116066455)) (lf 3195179) (lf 1080973872671359048))) (node (node (node (lf 9887797121270329483274) (lf 6862999526919656341528) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416639145) (lf 1044909887320277000) (lf 12416639145) (lf 12416639145)) (node (lf 16175194287) (lf 1044917583901671446) (lf 16175194287) (lf 16175194287)) (lf 3309947)) (node (node (lf 84628054252200188107210772) (lf 7896044232040197341236) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 401441) (lf 7748326142271943819276) (lf 401441) (lf 401441)) (node (lf 1153058410315186360) (lf 9224480007033692536858) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 783715955829489692)) (node (node (lf 99517145063557) (lf 134151224066068) (lf 99517145063557) (lf 99517145063557)) (node (lf 130855843971214) (lf 6051225688587089690638) (lf 130855843971214) (lf 130855843971214)) (node (lf 3211535) (lf 8560181070686570725444) (lf 3211535) (lf 3211535)) (lf 900815593925050414)) (node (node (lf 1071961176731410574) (lf 1108013062487457896) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846135507) (lf 1107970178647539732) (lf 16846135507) (lf 16846135507)) (lf 3506497) (lf 1144031964036055126))) (node (node (node (lf 95668115996815) (lf 963853888912982040) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001528610971) (lf 8560235080896750436360) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846315731) (lf 8781596017478249103382) (lf 16846315731) (lf 16846315731)) (lf 98966985793588)) (node (node (lf 10671595675) (lf 882794046778015752) (lf 10671595675) (lf 10671595675)) (node (lf 1613893) (lf 945832893064986636) (lf 1613893) (lf 1613893)) (node (lf 14020102025499227422780) (lf 7748524313849688014884) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 783715955963707422)) (node (node (lf 57727112224777) (lf 1107967979624341526) (lf 57727112224777) (lf 57727112224777)) (node (lf 185823102918722) (lf 9076536752677232869390) (lf 185823102918722) (lf 185823102918722)) (node (lf 3490073) (lf 9002956972751445442630) (lf 3490073) (lf 3490073)) (lf 837768491234181172)) (node (node (lf 11879686289) (lf 9076428662987640897544) (lf 11879686289) (lf 11879686289)) (node (lf 8389369885) (lf 134148203528212) (lf 8389369885) (lf 8389369885)) (lf 3440973) (lf 6641530507245635469328))))) (node (node (node (node (node (lf 1335429) (lf 6346391609265000529936) (lf 1335429) (lf 1335429)) (node (lf 3959873589) (lf 7231763262812585050120) (lf 3959873589) (lf 3959873589)) (node (lf 14832803997) (lf 1071964470836232212) (lf 14832803997) (lf 14832803997)) (lf 3227987)) (node (node (lf 82209907429036952849072140) (lf 711654508132024348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451571470490) (lf 8781695088973470040072) (lf 137451571470490) (lf 137451571470490)) (node (lf 68727329169461) (lf 9224416954439885979670) (lf 68727329169461) (lf 68727329169461)) (lf 702640711203520528)) (node (node (lf 12550627475) (lf 1107974028146950152) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853765) (lf 1125976880844161036) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980598973) (lf 9224263839749136498724) (lf 16980598973) (lf 16980598973)) (lf 900809546275553310)) (node (node (lf 128105521160357) (lf 88521021112346) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 1044913185855160334) (lf 14430134419) (lf 14430134419)) (node (lf 3375389) (lf 9224416980828165046342) (lf 3375389) (lf 3375389)) (lf 1080962877555081268))) (node (node (node (lf 92918464454789) (lf 7822320286348798918672) (lf 92918464454789) (lf 92918464454789)) (node (lf 134152768102564) (lf 6051207670890045292552) (lf 134152768102564) (lf 134152768102564)) (node (lf 1908841) (lf 1099009158747635732) (lf 1908841) (lf 1908841)) (lf 3228003)) (node (node (lf 46732801155093) (lf 6715371534432717832222) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 7748272099076415275020) (lf 16980091061) (lf 16980091061)) (node (lf 69827109511255) (lf 1044919782924927002) (lf 69827109511255) (lf 69827109511255)) (lf 1116982327450206224)) (node (node (lf 17044242358287) (lf 1044912086343491596) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259970569) (lf 9076743917160580661260) (lf 57729259970569) (lf 57729259970569)) (node (lf 1056893) (lf 945863679390810150) (lf 1056893) (lf 1056893)) (lf 837761900606865448)) (node (node (lf 7181033483) (lf 1098968476816801825) (lf 7181033483) (lf 7181033483)) (node (lf 134155184283844) (lf 9002956941965119864846) (lf 134155184283844) (lf 134155184283844)) (node (lf 3326245) (lf 9076870068527682142312) (lf 3326245) (lf 3326245)) (lf 954865386523361338))) (node (node (node (lf 122891) (lf 7379409281792660979736) (lf 122891) (lf 122891)) (node (lf 1515577) (lf 7231862342004387381256) (lf 1515577) (lf 1515577)) (node (lf 16980517037) (lf 7231862349700968775702) (lf 16980517037) (lf 16980517037)) (lf 3211639)) (node (node (lf 118209782161559) (lf 8855401012569777553438) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325103) (lf 6051207673089068548108) (lf 12819325103) (lf 12819325103)) (node (lf 1144050111280234678) (lf 8560235090792355086362) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 954852741401444376)) (node (node (lf 1319071) (lf 88521021014036) (lf 1319071) (lf 1319071)) (node (lf 1495245659191222284) (lf 1098956382188765198) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 3318163) (lf 1126015363751493670) (lf 3318163) (lf 3318163)) (lf 94563100811308)) (node (node (lf 3288719399) (lf 1126007669787672644) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 1071939182068416532) (lf 5973401685) (lf 5973401685)) (lf 3162419) (lf 131952334995532))) (node (node (node (lf 94568470151309) (lf 8855256894083166552088) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622837) (lf 7305793433487435923464) (lf 16711622837) (lf 16711622837)) (node (lf 111225898279995991730552880) (lf 7305793441184017317910) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3473789)) (node (node (lf 101165808427158) (lf 9371909859828724056118) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564833) (lf 9224065668171392303116) (lf 1564833) (lf 1564833)) (node (lf 1702429936633856058) (lf 1071946878649942052) (lf 1702429936633856058) (lf 1702429936633856058)) (lf 837759151358033948)) (node (node (lf 30239724216359) (lf 738672804677034006) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965257) (lf 8781343811501069385742) (lf 7583965257) (lf 7583965257)) (node (lf 3440913) (lf 9076743947946906239044) (lf 3440913) (lf 3440913)) (lf 954858784151855150)) (node (node (lf 7583703087) (lf 630578715964833800) (lf 7583703087) (lf 7583703087)) (node (lf 2056403) (lf 945846087204503572) (lf 2056403) (lf 2056403)) (lf 3260741) (lf 1144052854756982908)))) (node (node (node (node (lf 11074084997) (lf 7379409277394614468624) (lf 11074084997) (lf 11074084997)) (node (lf 20535787574) (lf 8781289765007005958152) (lf 20535787574) (lf 20535787574)) (node (lf 8523603999) (lf 945864778902454292) (lf 8523603999) (lf 8523603999)) (lf 3391829)) (node (node (lf 97316510998665) (lf 7379454319987958022172) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074925) (lf 9076870015751124008968) (lf 4094074925) (lf 4094074925)) (node (lf 139104664576213) (lf 738675003834531866) (lf 139104664576213) (lf 139104664576213)) (lf 774698305241579536)) (node (node (lf 85837127537679366701088780) (lf 76974471151628) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 116561655931012) (lf 9002893890470824935436) (lf 116561655931012) (lf 116561655931012)) (node (lf 69827243729007) (lf 9076743930354720194596) (lf 69827243729007) (lf 69827243729007)) (lf 954849988058832926)) (node (node (lf 1044931881915941000) (lf 1157540563290570778) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 64327135158341) (lf 7305793436785970806798) (lf 64327135158341) (lf 64327135158341)) (node (lf 3490077) (lf 9076897071433748742214) (lf 3490077) (lf 3490077)) (lf 837769597188259894))) (node (node (node (lf 92919001391241) (lf 6198808653873847435288) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655847) (lf 8559964864919107715080) (lf 3825655847) (lf 3825655847)) (node (lf 66527500509225) (lf 1126034055449444372) (lf 66527500509225) (lf 66527500509225)) (lf 3309929)) (node (node (lf 1237015) (lf 774706002426953758) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9076437672385918910476) (lf 1564735) (lf 1564735)) (node (lf 1684412239320891446) (lf 1125984577425555482) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 702645109250031640)) (node (node (lf 86441664369572614550765582) (lf 1125988426924900364) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128106595147973) (lf 9076870017950147264524) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105597) (lf 1107993268392067110) (lf 2105597) (lf 2105597)) (lf 963862690173468712)) (node (node (lf 1342130966160048138) (lf 107762944606246) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 65426781003799) (lf 9076842997451894620174) (lf 65426781003799) (lf 65426781003799)) (node (lf 3260711) (lf 9224480053213180903534) (lf 3260711) (lf 3260711)) (lf 1080966176089964602))) (node (node (node (lf 42332338626571) (lf 6641584554839210524696) (lf 42332338626571) (lf 42332338626571)) (node (lf 8120639543) (lf 8781388844198808289288) (lf 8120639543) (lf 8120639543)) (node (lf 16913399980) (lf 8781388851895389683734) (lf 16913399980) (lf 16913399980)) (lf 3424633)) (node (node (lf 963857191877664914) (lf 7379517376979811090472) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325175) (lf 7748308127873434304524) (lf 17114325175) (lf 17114325175)) (node (lf 113643749955258445145505848) (lf 9224317877447106904090) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1134996726496591896)) (node (node (lf 1351843) (lf 10804838420) (lf 1351843) (lf 1351843)) (node (lf 1712271) (lf 675618011981463566) (lf 1712271) (lf 1712271)) (node (lf 3482023) (lf 1099009158747635750) (lf 3482023) (lf 3482023)) (lf 1135001675037114412)) (node (node (lf 7449468967) (lf 1107994370789785670) (lf 7449468967) (lf 7449468967)) (node (lf 5973385289) (lf 738675003700232212) (lf 5973385289) (lf 5973385289)) (lf 3309875) (lf 963886879429279828))) (node (node (node (lf 25840603766799) (lf 900803493458673688) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 9076680864566774104072) (lf 1531963) (lf 1531963)) (node (lf 16175145169) (lf 9076680872263355498518) (lf 16175145169) (lf 16175145169)) (lf 3383707)) (node (node (lf 17044376608779) (lf 88519813005320) (lf 17044376608779) (lf 17044376608779)) (node (lf 1515697) (lf 7748371178268217606156) (lf 1515697) (lf 1515697)) (node (lf 16980599027) (lf 7305793448880598712356) (lf 16980599027) (lf 16980599027)) (lf 954852741669879836)) (node (node (lf 161631833538599) (lf 882787998994300950) (lf 161631833538599) (lf 161631833538599)) (node (lf 1974481) (lf 738668406764765198) (lf 1974481) (lf 1974481)) (node (lf 3277077) (lf 9003083072441500418116) (lf 3277077) (lf 3277077)) (lf 1080959575597277230)) (node (node (lf 7583703081) (lf 630578717172793352) (lf 7583703081) (lf 7583703081)) (node (lf 137453719142554) (lf 1107975676205760532) (lf 137453719142554) (lf 137453719142554)) (lf 3211591) (lf 6420151563962208682000)))) (node (node (node (node (lf 13221798021) (lf 9297870661063897497616) (lf 13221798021) (lf 13221798021)) (node (lf 4094074901) (lf 738665108095533064) (lf 4094074901) (lf 4094074901)) (node (lf 1810641) (lf 1071972167417741332) (lf 1810641) (lf 1810641)) (lf 3375457)) (node (node (lf 7674638256168252850312) (lf 7379508363183486566428) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 9224479997138087886856) (lf 8389107757) (lf 8389107757)) (node (lf 136905641074869) (lf 8560027925209495666714) (lf 136905641074869) (lf 136905641074869)) (lf 819744752043212816)) (node (node (lf 103914386186381) (lf 1157515273583230988) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762355195970) (lf 8560181039900245147660) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 115457138711701987074490430) (lf 9224416962136467374116) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1116982328389730334)) (node (node (lf 3959808045) (lf 1125988427864424474) (lf 3959808045) (lf 3959808045)) (node (lf 102762089264516544363790356) (lf 9076680867865308987406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3473695) (lf 9003056058540317540434) (lf 3473695) (lf 3473695)) (lf 963870386754863158))) (node (node (node (lf 900803498022609028) (lf 7379400274593406222360) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7986405399) (lf 7231817306008113594376) (lf 7986405399) (lf 7986405399)) (node (lf 132506789159081) (lf 7231817313704694988822) (lf 132506789159081) (lf 132506789159081)) (lf 3309935)) (node (node (lf 47832447049751) (lf 7895990176750040891422) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 738667307118788620) (lf 8523341883) (lf 8523341883)) (node (lf 140204444672183) (lf 8781532969282489057306) (lf 140204444672183) (lf 140204444672183)) (lf 783715955561054232)) (node (node (lf 855771900802187414) (lf 738678859104550926) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 114912455598217) (lf 675618010907705358) (lf 114912455598217) (lf 114912455598217)) (node (lf 3187075) (lf 1071965570347876390) (lf 3187075) (lf 3187075)) (lf 1144006675268616232)) (node (node (lf 3288703013) (lf 135250735710246) (lf 3288703013) (lf 3288703013)) (node (lf 135804116164807) (lf 9224443971639603740686) (lf 135804116164807) (lf 135804116164807)) (lf 3457321) (lf 1144016568389754938))) (node (node (node (lf 42333143965709) (lf 774702703892070424) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825541145) (lf 882780298319020040) (lf 3825541145) (lf 3825541145)) (node (lf 69826572574767) (lf 882787994900414486) (lf 69826572574767) (lf 69826572574767)) (lf 3219847)) (node (node (lf 1253401) (lf 7896026214343152943150) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 693631310979350540) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136905641238713) (lf 9224443978236673507354) (lf 136905641238713) (lf 136905641238713)) (lf 756694358065217564)) (node (node (lf 160531650773029) (lf 115459526115348) (lf 160531650773029) (lf 160531650773029)) (node (lf 1958087) (lf 8781325797102559870990) (lf 1958087) (lf 1958087)) (node (lf 3211529) (lf 1126034055449444390) (lf 3211529) (lf 3211529)) (lf 819750794189783086)) (node (node (lf 130854635831471) (lf 1108000967859552338) (lf 130854635831471) (lf 130854635831471)) (node (lf 5973286937) (lf 945840589646282772) (lf 5973286937) (lf 5973286937)) (lf 3408193) (lf 1144030864524427348))) (node (node (node (lf 10671497359) (lf 9298059816646293913624) (lf 10671497359) (lf 10671497359)) (node (lf 8254873627) (lf 9002902895471056437256) (lf 8254873627) (lf 8254873627)) (node (lf 16443662547) (lf 9076689879462610255894) (lf 16443662547) (lf 16443662547)) (lf 3506559)) (node (node (lf 1270046982769172490) (lf 74769341095944) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 565315) (lf 9224110704167666089996) (lf 565315) (lf 565315)) (node (lf 2072701) (lf 9002893903664964468772) (lf 2072701) (lf 2072701)) (lf 1144003926019784732)) (node (node (lf 22542605918217) (lf 1157552657650221078) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948497) (lf 8560027918612425900046) (lf 16174948497) (lf 16174948497)) (node (lf 3277079) (lf 9224471022924181962820) (lf 3277079) (lf 3277079)) (lf 1144009973803499566)) (node (node (lf 11879702673) (lf 8559919828922833928200) (lf 11879702673) (lf 11879702673)) (node (lf 6241820701) (lf 115454224154644) (lf 6241820701) (lf 6241820701)) (lf 3342663) (lf 7822104113566684741648)))) (node (node (node (node (lf 40134926016521) (lf 7379508356586416799760) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 1044909887320129544) (lf 64324987297813) (lf 64324987297813)) (node (lf 876611) (lf 1071984262045827092) (lf 876611) (lf 876611)) (lf 3490145)) (node (node (lf 14161240211) (lf 900805692481929244) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 6051171644292049518604) (lf 12685107357) (lf 12685107357)) (node (lf 1117027414004367540) (lf 9224110711864247484442) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 79169938022416)) (node (node (lf 990895282853224602) (lf 1157532865769537548) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1646665) (lf 9224263826554996965388) (lf 1646665) (lf 1646665)) (node (lf 1153061709118619838) (lf 9076897052742051069988) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 783718705078321192)) (node (node (lf 7181131821) (lf 891802896977936420) (lf 7181131821) (lf 7181131821)) (node (lf 1098999269653364932) (lf 8781541969884674048014) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195173) (lf 9224444009022999085138) (lf 3195173) (lf 3195173)) (lf 1144014371850010678))) (node (node (node (lf 1006739467) (lf 6198817661073102192664) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974287310998) (lf 9002704737087451774984) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 136355079848104) (lf 9002704744784033169430) (lf 136355079848104) (lf 136355079848104)) (lf 3506545)) (node (node (lf 100615582834835) (lf 8855256897381701435422) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243487) (lf 945832893064839180) (lf 4228243487) (lf 4228243487)) (node (lf 1144050661371822294) (lf 7748524308352129875994) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 837759151089598488)) (node (node (lf 270367) (lf 945844441963970574) (lf 270367) (lf 270367)) (node (lf 1044949476249747592) (lf 882783596853755918) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3252619) (lf 1044950569250865190) (lf 3252619) (lf 3252619)) (lf 819749701120606252)) (node (node (lf 11611185293) (lf 945863684692525124) (lf 11611185293) (lf 11611185293)) (node (lf 135254360342726) (lf 82465922400276) (lf 135254360342726) (lf 135254360342726)) (lf 3244331) (lf 1117002669690388552))) (node (node (node (lf 9887797121271134789642) (lf 7379508360984463310872) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12416639129) (lf 1071931485487153160) (lf 12416639129) (lf 12416639129)) (node (lf 17114718383) (lf 1071939182068547606) (lf 17114718383) (lf 17114718383)) (lf 3342715)) (node (node (lf 84628054252200188107210760) (lf 7822320306140008218676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 8559982881516640485388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1153058410180968632) (lf 882795691481808932) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 783712101566103580)) (node (node (lf 6641602578041397330052) (lf 134149076582420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 693632410490978318) (lf 1712209) (lf 1712209)) (node (lf 3244303) (lf 8781541999571487998020) (lf 3244303) (lf 3244303)) (lf 900815587818102830)) (node (node (lf 130854635823246) (lf 1108016361022341230) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832787611) (lf 1125984577425457172) (lf 14832787611) (lf 14832787611)) (lf 3522881) (lf 1117024659922944112))) (node (node (node (lf 1187857) (lf 8855401009271242670104) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 8781596009781667708936) (lf 104466222637210) (lf 104466222637210)) (node (lf 2007157) (lf 9002956946363166375958) (lf 2007157) (lf 2007157)) (lf 100066497421366)) (node (node (lf 102814874558611) (lf 945844441561317384) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 1044912086343532556) (lf 46734412161093) (lf 46734412161093)) (node (lf 14020102025498824769596) (lf 8560181053094384680996) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 783713201077731358)) (node (node (lf 89464347826477860678582280) (lf 1107974029086474262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 185823237136450) (lf 9224110705267177717774) (lf 185823237136450) (lf 185823237136450)) (node (lf 3522841) (lf 9076743949046417866822) (lf 3522841) (lf 3522841)) (lf 900818892459933748)) (node (node (lf 16174686381) (lf 9224002615577585745928) (lf 16174686381) (lf 16174686381)) (node (lf 1810645) (lf 135247849373716) (lf 1810645) (lf 1810645)) (lf 3457357) (lf 7379400270195359711248))))))
set_option maxRecDepth 524288 in
private def p24836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196600b830e87eb0a4c1fa4533828a3a92296c52b1ced02660a68098812705340494097829a025a04ac14d012904760a4811c8237052408d41218292048209dc147027504de0a3813688e314cc23840eb829603aa072c14b01c9039e0a580e689bf14c426f45238a5a148a26ec53109b9136e29884da89b314c426c4161829e05820afc14f02bd05960a78164826b051c09a4139828e04e2290c52d0a41147e296851e8a3b14b428e450b8a5e142a2ecc4031cbd16d60bf82df0bb219442da45e1841e17340d845d58baa0b7a2efc2df0bc2177a313c20f0366173672485cc8c1710846f2862b0c4e1854324860b0cb23afc1bf41df811a01f20ecc1d905ca077a760c4411d8116ce17c85b29dab37142cf4ed3845a083a768c011067d3b3e220850f0a7d12ee06684bb019d372e0068e7a862b372c18a45618c2a158229ec0450a793b3604e80d48cb718d432d4dbf9b7e38d2765c2f9062918ce17c831908b217c631985f09c5b0be47164e2985f238a40b746338c9218ca2cec6550b3a055a764cdb70bc914fe273853f0cb13b1e1d68ec29d8b026c09880d48b8b171427385d30cbd3b0e17c8dcc9d83143c22d46318cae18c2716ce2d02dd18b631684209d7f12b42734dc783620bec6df455f8842371c18a453d824e01d4001853d0abd3af60a080a504ae038275dc01d03d60154747448f891e109275cc2a902453ade29581ef085a11a275ac1fd01293ace6dc81ac9d63003408e44678a56119a757c1e708c93ab624c84050a15048e0a4812289fb0a6427e4e8180223a02755c36d08390d2617f8361069115a620a8569025d0ca61e782ff06513aa60a2805707f604521fac52707ea121c27f45b38b6605b2753c63f0ad718842b54ea583e20dac0434ea387fa19bc74d84fe9d430044198830c9d3f050c12c83d901ba3a2c2684e9d87fa0a6427f81111d3719a42c7c6210b1d166e23984248aa7154c2cd4e3f9c7e11a274cc33100713a5e13c81b09d2b0cc401b4579828203842bc81109d270e041d04e9184aa05041ec80a301b916de31e85b69d0f050c743457b8ca215ea747c14301c2022c746c57b0ca2159a745c6530afb18842be4e8983ce11a273ac0c701d119be14c81148c2f120c73a45698b22185a2a7c54f0ad1164633785909d0f03842bc81149d0b12c42e486478cae191a741ce030415058e0a781629d030ce41864e7f9ce20562311cdc70841162631184208af3162433185788c77153c31d4e7d801a002a2dcc5530b7139ee04d800a9cf3376c2f64e7783e20dac2344e75852613fa739c64d0cc3198c3304e718b4a17a630a85e89cdf11dc212457f8aa615fa2f1c4210bc619543114e6d84ea3812304c37f0a83000c30486350a8138ae2d485558caa15522d9c5b31c560c5a735c2330a7539a604f800a9ccf087c0ad4e658a5a1072731c43509bd03fe07f800a823f052408f4e61882a39842894e43882a390c730c66d0c2d397e15281490202047a72ec149053e0b1417a4e5b85de396617181d49caf11d42124e5586da393c20e491f923a247c17a4e4f87fe0c424a6c94d12960bd22ebc5d705bd36f62108dbd035d245e0a7818a8c9f08cc5ff461f88f212fa2a6c54d0c9d183e727810c872f10541cb86190cc6183a2a8c5510c3e1052300c6210c0119b6337866c8aeb195c2ba45818c92160248ac917122a0bd2729c4790849394615182229c9f163c16f85510bb925464a7895105e920fe0a3814b107d3936162827e9c97160c724c6350b8103a60a580e89c8f19242af45178a4a102c28b4e458a32131a721c5250a2d390633185889c7f0b7c31d863d0bb538f63038e3b8c92196271cc5ab02d5189631284208aef18d42bb4e299c520c522fac6150be938de0248e311b9d38d602381cd036538ce6f685a88a97152c2e24e318a8a170a717c54b0b6538b62d983191c57152c2fb4e1f85f6387a2aec6570ab914ee29d816e9bf708d46fd8df29c5317d430a85b09c4f004418645438b9a150c712c5410005388e09280d49c430bec1d58e1f86320dfc2f7c5ef0cae181270ec3050a6f178c29b85358a6a000a70dc5e30caa171a70cc2fb071e18a22d3c54b0b4d385e2218dc29b670bec6d94e158a6614bc2244e13802a0c421bec2fb06f916ee0ad8ded0b7538462218db29c1f376c3014dd1800637440ad456d8caa15b2706c041021603d2705c6150c1518a6210837d0c52382631a86089c0f073c0d745ab884216ac32b86249c0b0bec1bf820f1c07182c30a85ce9c03074c0b74dff846a37962108de5041d37f600a800a8a7716ac29d85c9041d02b608580ac841308246fdc16f1bf336dc2e44df7841617246fac53b0b5605b26f9c235041d37c631484209bdf171c6f6c6550b3937ae6f48de5084137a610d820c8ab319542ac4de7843a10841068de58c52378e31a85cc8a7b192429e4de1836a377e6df81b09bbb14f40014ddb8caa178a6ecc273041d375e0b78dc99b9216aa2a3c4210c5615162a38545000537560ac8dd3800637462ce86550a69373e02481b29b9b0c646e5c5ef1b9314ec29cc5390005371e3128dc58cae17ba6e1c4211b7a06ca2dfc6490b7d14fe29f8dc18c4e10826d9cdb31b7f10846dec5bf0c92189a6ddc16f1b7316f46dbc6570b5536d602481cf088606ca6d9c049039e06ca1bdc2fb06f5) (q (ReplayFast.packedGroup 6 0xcb47f8c40505113fbe28084f49fdb0eb41bd4feb85aa04e27f4c1f700f202527f3c01706223d7c1ff8e54830b003c0c281609fcb003c0c281629fc70dcc2384fe182c20a8c0b14fdf89be13027eec32106053f6e14f8103023d3f6616680cb02753f5e0fd829d050d3f561ca83029fa725140858964929f261c085894e9fa3383c1824fcf808e000a707ce0f06f93f361d68e1e9e330a04084462f82ee05ac78c85a88b3f167c7824431864210c476585f50c5d3e2e2228f8a9f9700146e285571b6e0c5c011816d0752035c11680d09f9308cc7b34fc78552047a7e2c4b91e613f0e04e83bb08f60e227e0c0a3079a03727dfc0c301cd3c6e13680ea9dbb081404c48cd801a048a427c84f119a02944464eab88d6113270ace151e35397670a8edc9cab3854755441d9c2a395217ace151cb90a2670a841c850f385417a4229850e0b84144422784520ba411345378a6e0c0a7dec03f0a893eee77581ac8c8b122c1be8e0b0c893ee60ad8eb59d6a0df27dbc5d1041939fe73f83029f6b05c40b14fb385ee151a730c40f058639827d8c2c30a293ebe10e8f949f5b108c08284f49f57044c2998fa98a9e16327d3c17b02d53e9600b81609f4709e40d9446788ce3a9c04448a7914e234405988509f430c7c7654f9f8a9606c27cecdd31e093e6e1de823c9f0301147c04f999bda05627cbc38f06053e566f88f939bc6082a7c8c5e9060539c673883029f1f011c0394f8d85f2151a785cf0b00e93e2e13a8de48c97192c33685128b2f07942cb4f898c3216222cbc12d0112153c2cb4f8782f205aa7c2cf69041938ce0bc81571c6605aa79fc1711e7d3e0e77383188abf0c842af4f81824e01d27bfc4431ec917162e281b29efb3dbc0e14f7b8882151a7bcc1d302d53dde02285449eeb178c1814f738e621cdc22b871e9ee3073c0b54f6f829e10927b6c52d1d4e14ca45fc1cf02dd219e43380b3117d017601f805c88ab115421045e184ea010c2f04f6b888a10827b4ce0306f937d66fa859e9ecf37240b64dbd839e36f27b2c043035d3c561908f149ec739e47654f159d963c542f64f6184c213727afc01706193d7616881389eb700cc13480ea927b24ec49e841c9eb30c7c21e4dbb9b7636d27abc2cb1eab097c11e44af899212ba7a9c3ab06313bf61398efc92ef0c7c18e497592ee25d417a45d78cc2175a7a8c23502d90b26164827e9e9f0ea41c583889dd706d47754f4d846e083a079ce250b0603ca492c92512460bd24c7c98f131a0bd2794c1b51e5205827a5c23502d13d2611a820a9e8f06bc0da816102e205aa7a2c3bf019d3d0e1c78bfc9e83058c0b08211036a082c2e681ae9e7f08440b14f3d846a05b4788c1711e22058a79dcb6106462802783c3af1e0d3ce61d583169e6f0dec18f83a906393cd61d483189e030ce47804dd9846e376270dce1b04193cce6e981569e63098426d4301860239c673881568b4316842df81b09e5f06c4796c5cd04190916198831c8483091417182409e5709cc6f94f2982e238e2793c2371bc93c960bd816c9e470cbc1864f2187360c4278fc0a301c13c760bc89f69e370f7420e4f199bda3c1278bc39b071200141884f159bb60c02789c53706013c46108820a9e1f0c7c1844f0d87260dea785c5610b853bce11b8ef29e130e2c1be4f07847202f2782c17702ad3c0e0e88dbc9e0300441874eff847205ba77ec2350c4d3bee2cc82de9df307340b74ef7865e0c7277ac43d087209ac26d4ef38436082a778c25f019d3bbe0bb8e389dc30c7c770830e9ddb07340d74eeb82e20582774c4cb091119be33784209dcf17bc1bd4ee58aee3892771c5450b9e082a770c38b06f53b7613d8edc9dbf08741054edd84fa0bd276dc409055a048a76cc4891daf18642e34ebf86460c5a75ec38f07262f8a75dccf707222fb275bc17d02ad3ad670585a49d6308647524eaf87260874741ce8306f501760408ddd0ab60172756c21b1d4b082c6f7cdef02b53a8e10c8dd09d3f09cc74ec20d03623a661088e89836a0592731c017062119be705837a8cc7005c0b246578a72371418b4655829e395a328c2fb0a8d192631d84148c87081c0ad460f8282183a31ec3691d7518d60a08ea28c57050474e43d387a63af2310c52b1d5d18762948e9e86530d84194461b80223a621a4c3f3069113f629384fc8c2f14a430b46158a563a222e9c1410cdd14c62988e62860b0bdc18244d18a521342267c529099d044e0a0811282230504088410d82820432087c141021d04560a081148a27149428945158a4a1452288c5250a2102160a2808486070bdc181430185ee0c02266c529099913e629384f8862f0be418b408b828a022a043c145010d11a6295846881c3050c07040dd8286037206fc14301bd13ee29384fa89ff149c27f44658a5611922ccc6210b31000e2e980028ba3174c2e845738ba615ca2c2c6150b0915c630a85708bff18f42ff46118ca218422fcc6510bf117ee33185fa8b0718d42c1456f8c6a15ba2adc6490ab5155e32b85568c33195432144218c56108220ac61d0829177630d84148bb7186420a42df8bba0b7a2a4c5db05bd000e2a4800286ff0bec1bf412b827e04aa096c13f025902260a2808886330be418c412f827e04ba1b3c3671d6d39de0a48eb08a5f14bc7564e5f829a3ad2724c01500c5) (ReplayFast.packedGroup 6 0xcf4011838d13120fa44df438d871a0fa44e4832311fd0e364c5832311e50d9649f83e9009224d2180cdef0419090e191802284570864106416989a612720aec14d028e01f2087c111025616442c340518836106449e8391127d008e0a681490832052c002891f02ba004c00680230ffe1fcc02880a50146209c40f83a7092e233c0a68147101e052c3f981490ffe0bc417682f305ce033c41480b312d223c44b6885302e205f421f897480a30bc40ae82ed05ce0bcc009894d001a23bc011805102ee2542086c40f058604b2028c14d05e20bcc0c58818804705740068013123e0bc417682f305ce008c4778953129a014400d8243021e104c1fb8e7f1ce20a440f5822b02d201b407780871f520432115c8ef00360bc417981470455043e0ae8013001a008c028810f048723bc00d82f102920bcc803410f82ba003401188ef00a2006c178801305e6247c0a3810f0457062c454410f92a60bb417882f305ce25340a6814902d203bc087858d0bfe08ac442830084570d941a3416985ee05340a485351bda22140ab4051923e008c0a38149029620dc423805101de08ac1fb81688457254c17b853682d30574011891f12a601440a58147108e052441b80f110da004c115824309e205a443b86690b1e174a121c14b029220dc0a3884700a203b4078886d05da0b9c142422b85e20bb420c814b08fe0e3c115895710be0f9c243850b10ed0146011894707d201420b4c4e109e221dc041c29909f50146011814b029220dc48f815d08320e8443883f7021e39044ab8953071a00140a38947021209bc42388e9001a23bc09e83ed12c61114028806f00da020c2e2840f0bb501460a38149000a008c4a383ed0212052c423814d05ce24c403e835b09e61484448402382ba004c48f8005028e052420d84190296014441b884702d201b40778023127a2624447896d07d20d644df89bb07820eb443940238296051c0288847029220dc48f815d02d203bc0068419004623cc121887107d20e82121c39107d223fa011c14b028e01444238149106e247c0ae816901de01b400982f105da090c18185e50bd6155c2b98023015607b4148886f07f60d940898fa9010d13ce0a58147108e0b9c2c3858d0b22153c0968533081e21d443c845d09e614820b4c013001a15540a58149106e1b0c0b480a90a6d05a617882ed029605a22aac14b0d8623f44ce85350aaa008c0bb89ae911f052c0a4883705e2051c17680cf119e21c4121c0a902d3088442f405182d20574006805082d305740a68149002600340b482430146029418185eb0b4e056c442c1b500cd090e0ae8013001a05a4178814905da088410c889682d30bc40a482f311ea006c80388f500360bc417980a311960bc4176822082bb247c178814d028e052417682f305ce24744698169101e221401e88a9121a028c42988bb02ba24520b4c14d029205a412187fe87733e442e74169921a234c48f891d05e20bb417982e7077200f448c82431136223c11688eb02d2003c2d488df122924a62a1820e91bf376c6f68303014e056201ec14d029605c400d803d11d5234e0a4814b048620da448c2c310f1214e05280a31cfd090e121890c877305340a38e2a848705340a58891007a23ac48c891f123a0bc420c82e711be208c1dc885302f624a44698243087e134c80448d3877222440a6814b007a23ac48c891f11be208c48e800505e2051c17380cf119e21c41c889231f8608f2467c4191d250ee6448814d029600f44758919123e237c4118005028e106405280d91222033c1d488cf0036234c2d983a107722482467c2f1029a106417388270742218e1dd823c904705340a588cf10c6006c41148df800a051c0a588dea0130e9c495839510e1224648c8005028e052c486889111bf08b40668233122122460b8814d028e052c44887f3108e237c715c1c500de01f448548df923e247417882ed05e60b9c46f88eb001e24540b485b10b5217a46f683030152056246fc0231c5605a2448c171123e247400282f1028e0bb420c82f305ce052c05280a31cfe2454007815d11d6237c06c83a11222033c1d483b90b662482447c019123e2474178814d02920bcc0a587ff106e006c4478891038a226c116818b123205740b4890d112e16c40538f909137052c0a48837028e221400280cd113602c448848918292051c442814d11221ffa48fc2f1029a0524179814b002e004400a88eb123e1ffc41b801b200f062c447489180fa4024448491f80220054475900702e2247a803c011002a243400b82f105da0bcc80380a30442232e0c588caa01301bc4855007802a005c804491f802a005c48f90072013243417382f305e20bb448a814b0442086442f5007921a0bc40a682ed0146006c110881e923f243417882ed0296247a028c2f102920bb417982e70296014400b8015122a062c48688eb123205dc447891f90a6028c11088ca80a30014178814702920bb420c82f305ce052c48f89af11fa004c4ce818b12a605dc447885301b202944b688d31d26033a027c14d0292013c02887fe9fd30dc47f4500585ee1512801c013037e0592800c13101363ffe0848ffd8806048a7fdc03500760dd472f4ff9807600d41ba82889d1b09641ec80df1d1a02227fbc36507e617727fac259099914be153852e9fe7005c7af83110892))) (q (ReplayFast.packedGroup 6 0x2f5e17c8dde9777422c5eb809d1775422e076809f17ad38761ca8e1ca113026c6524c7f98fe026c6655087808606ec6e84bd7978a026c5eb508582f221e2841c03f16b942060dd8e66a0ff010c7c64ac187220e3c560507d84e606ec180507b81362f4283cc0490a8919062bf866a82ff05fc2dcc5b90c813f761c78fdca0ef01042a24df99bf2082a83ac5850b9d41ce2e7820ca0e3087480e43b9872a0ee2837c19d000539ae0e68e6aa0db0be40238544a0d70f9c65743b9843a0ee2834c21902b137d610c823302ee37d40ac5067808a151a832c2192039418e0238546a0c3391c03a505f84e63eda7bbc2f91eed41761398cbc9c07380c1bf505b85f220a22f7c3210bdd01fe03f8072a0b309cc0d85057977a026c5e74bdb845a38125e4cbc901362f6a82ac5f70631414e64b809b189917be1d685ef2069414606b80aaa09f2f1c826c09b17b1412e1908a4c989f313c04d8c98a0933b540ab504786460e3c7b14e0f871e383a822c2fd11093a1611b8e848bdf17bc1bf50438ba2197a820c60d06f940fe0248b60a07b0c8c7ea503b87220c0a73cc323071e39e281cc3231d95188e31183ad063140de1c78391182139e61818e79206b0eb418b5033904e18b279bcf37060540c61a58288a05f001419a803aa05b0c9c0be8e7ea0570a6c111502985ee3dd276aced51d95409e701837a8bb317640345025904e408e221862ca0430a7c08f501f82763c6280ec2730419406e13983b98772083280cc0b50155405e20b83a6a02b17ac18148dd91ba22e4059885ca027150c106501180c60aa4032500ba0160e22807c1f7012d403610d8219168d402e1ff83a6a0130a740334f9382b23e4c2d15007838206f41434ff7877237a2707ce0f06053b5e705837c89173b5c24545b5856216d27fac443088a2eda7e3c2791b693f0619183029f530c7c7d4831c9dfb0eac3374eed9dfa3bb45d34efd871e3bf27dcc321060639e479c4fb186423d8e7b1830292ef0bdc21085e91f5225da2d4c17905ee16a47d8819b034e3cca7d8c62d0a8e169c0cc81568b5305e47c38e390b6216a42a28ded0342055a7d4c3a90cdd25de4bb83029f430cd418e4f9b809209cc7c8c5431bd13c4e10d8f0a9e1b0eb47c14f0b84ee3e1277ec39516853bb61c78391168d3a7e0248e9e8cdf0bec3374ee785ee3c4a296c52b0a5919260a286489033011c40c4e61827e398276ec0491df9171622285c48a930ac42a4489b8092226a75ec1451fed3aee17b8ddc8c7b0f5c31e4635853218d2469c1f111a5240e17c80028c57094c7e043fd8a4e18aa0c8c3d91205020e1fe8082831f0644177818e9d370f647fa4e9384be3efa722c4791c8913f61fe84fc8a6309ac298486d859a21b2738c26d09bd38fe1bb8edc9c7b09b40734e2b9e720eac7734e1f864e0c0a6f7c371012936f6235843a93570db4186497585ca0bbc11d494d87e60d1a469c36b010e3a9c46944cf87aa10a4267493d8802142a49bc1f303a9152614682490a91247e0fa891585960752483c2ef05d60882481c259099d23f61de831c91e711f421248eb85e20bb4112464983e20dac71f452d86d6192429648e99212241c28789028b6f15242db818091cf02b42b6853491c7110c6de48779b8216fc43b44e988d6109446f84e90891237e235846091a707c423248cf9d36044a465c149029a019a464c18902c1231e1d58f829177103c7d845dd8bba18441da48a98bbe1904232489f8a9e152244dc1cf1df9224600a841d0619223e1d58f0c910b3af475d488188063f1a43fc54106f921e60dd815690ef011c776487584ca03aa439c1d108861162438c21b135521be07e811a90db032c09b485f84ce125c26f485383fa0262414c04500050e761ce8288904f0124001482586da0c7240fc2ab03e6070a40ccf0b0365203e1b784708fff11dc7b747f388861082314c39106f90d961be8e3d09c9014617d8628807b0014031402386ca0de420c805100460e2c01e837d0c0a37141d085db9f420c3201ec36500a2008c20c837907160014003803d07463e0c2cd85328047008c1888023029a05247248537000a010c0a68149004639240288147029601f40e285db019e03341d4822d1c5a24622edc043029a05240118e4900a20d947e68910807b051c0a585db019d008e1b280510fe6010c178814d02920bb417982e71c3e0ea41d6802300c6245448e8221121a0e4401e40238626051c20d814b000a033c488896d001a0cf4478832300451fce2f2853706b605340a382f305ce1b0e0eb807c8bcb05340a4801300c5176e1d48e1e80a301442f28536807b0df43018ddb1bda05340a58219060a176c181886110420564029831f007917961ac858c80a30d940a681491c92019c03181b5002601441ac89bb133e25541c885da80a305340a48e4906ca0de4031801300ce06d4023893100a224dc2edc2191f71174e178814705ce052c0668f9b019d16360218920809f003401b4023809e008a2c3c043122115ce0a3814b11c6231c058887e8aaf051c0a588e7119202c44404555875e381229bc043008e242a299c3ab075a25fa27dc3ad04663812279c31f02e210fa027c14d0292013c412804d113d0e3618f803686cb011c1b2804900860e3417882ed05e60b9c49283e912250e360a68149083639240318359001a) (q (ReplayFast.packedGroup 6 0x9cc6df4ebb9f520bdc00290d520f539fe6f18f111f912a061d7837b04664402060d0eb1f420624060902e8bcf15142d885cf1e7d0cd60048a81066a394c1ab85fc866b0cd40048e530bce0d641ab82f7218a367e22284431f9e2eda6cbc47321e128ee10c820b0ba243122fec4450886367a19ac335015e28ec5408009084a11e42fe910908820d5c60b4cdb88021122665c12701ed30fe1c78de91877174479b4b5580920bdc75d8e250c1216046f190b2968f07440d94a81866a02bc0508fb30046235251dc335015e02842f384450012109423c896311ab0d2c1f182888bcf0024212847306b20bdc31680511f9e3bb22e3c38f184d0ee61198275214d0cd646a8b5511fa0c7c2f383b905ee0024212847908e628ec13b8b4706b20d5c61d8219041a173c2e385e91bda0c0c834839502f205dc6cb8335150130ee8648b42968f42546a183951fed28ee18f8d47183a368c10c83951cfe05e40bb8d99066a2a1246acb5511fa0c7c04d85e7077200245dd90890432166c66583951cfe05e40bb8c3b066a28ea303c4f708a1179e1dc82f70012109423c84730bce446c47e8c3f11aa181c1ac8357168e3dec6134c3f863e0d6480a8ba78432417a46ac38f1e25179e004842508e611e41dc88d5013623f418f85e7187e2e9c8274c3f863e336c1c7821b1cfe05e40bb8cd3066a290a2f3c5e717a123560a882fd187e3c2c1ac904f04320e4486283a5044e0d5c2d385d120d2082c0ec816711a93c2e17b8bcd1c3708648628ccf8b4e17440ad906f041930fe6328bbf174f08647db460784320e4478543b987720bdc0048b55013623f418f8607084a11e42398c3f199e0d6470d827705ee111488f804920262e9a70dcb431c1f111488f4ccf983a368c10e8395203530fe5dd8ccf187e08741ca830304ea386a303cb5511fa0c7c1dc82f70012109423c847306b20d5c87c912304ee383c89083910c523c2c303860d042216044148e0d16f6400c556512185ee309c8908b46a247179c80a48e38886238a80ac2f7185e2d2c1c78829202943e61ac90f90bce413a890c441223d43e604d82f717be43e45b6505fa0be43127dbc2751f6e43125aac3b905ee446c88a8c83088a447c1ac8b54a23717f488a835922361114004842508e6444c827511f84ea36fa88dc2f716b643e45e6504f97920e3c02883570882413a7bac41907dd0ee688a80092236447c47e831f084a11cc7ba8d47212a0ee46a14f7586ae3dd489085e787220c0c2f38e090c514486600844117f53dd617b8f751c322ff288fc5fd223543268648f7b808a3dea88ec443088a30aa88dd11500121094239911d211241ec657911b19554476004842508e6445404d908920f63184632911ba18a087488cc5d1222f09d410651158012394a889c39100a144460e88b8c9f4701247d1510f8ba23d2286dd0db1901443611982371a8943c626990f1093a10141d05089a112316a885cc5f013632a2884cc1d013e2f7a60bcc17013e2f62883cc1b013a2f2a05ec045024e02f47124b39966e026c59c510581362f7a321c1cf1b8218942c485bf1b6e37b40d6864302dd42c6022812721623892881c49b054e0882880c6050c1a36dc2e88f3f82da3cfc7a4457797ba026c5e540bd8aee02f287fcc9d0136314a5becfcf16f93a7e2e18e9ea1fb418c59e50fb98aa026c64f504d88e643c25e3cbc706ae413287ccfcf21892f1e1ab8bc6a1ef0d5c61450f5825e154e2a98678a1e72d5c04d8b66a1e3134c24f50ef846643142e88ede9e8f073c7a350ed89a612fa875c189066a43a481750dd999e026c6414e999d320832281c49f093a140c1d045ab88a616ac86e50e99c7a10fa74fc5cf1d3d439e00282f71e5141e610790790b9d43962a18f4c8473189411c8db7117d438e13a8caea1af08d43128f951b6e435a86ccfb502d93ca62d590d891c701240e78f2911c5438600290df85ee435286ed0a31a16338c11988bea1b7026c66650d984663e5486bcf3f02d943566e0862d0b7e174474f43b984ee0ee2869c2751e99434662082331959433627b90cca19f08dc7c550cd8422128284fc2771d9d375e2df8eba9b7709cc11981cf1b7531ce1198dd6987330e404d809d197d30e661c809f18e53de613990129a0708746814ee98b8e18647744cc982f23de222fc2d308be148263ed09f18a130f661e809b013a332261ecc3d013e31f2809c21d05ee404a865c1d116dd432660b809d178d431e1ab8d40a18b0e4479b50c384663b8a860c35717d524a61198928a17f0bdc2a14f799b923de285ec353051142ee2d58ef8a173183431450b7811a018a818c3e1206142d613a820ea16703dc05b820ea163160c07b50af84e636d279bc60d0bd63cda856c391215717a47058f369f530e4417b8fa91ee942a60e6853aa14f073c29d50a587260df2799c1791e65428e851809f013a30ca851cc950136312a850ccf1013a311a84fc09b19354276623809b1921426e04f809b18d142662ff8414a12f2f0404e8c04a12b2efc04e8bf6a0f741ec5df4c3f98fe027461f5093813632e2848ccb3013a30da2fec0ed01410cae19585f90bf9423e13990590b9a37a2846c1a904193dd61c88f74a11701247c64cc7872219ba63dc38f0cdd30ee63d809f013a30ea63dccc7013631ea82cc04920b1377e0c88e8b01bd) (ReplayFast.packedGroup 6 0x3732518c0d709620024518839114770e3c72b8c10946301242ecc2f710fd035e5a185d91476035c6c840e398fe0dec302860d1b6e17446458f4881af12c45a185d914762f545e683911f6212c45a185d914762f546c690fb179a0e4400480051ec60c7c1918a310136334c52181890076058c7f080d701c6084411280ab0b3615c47bd8cdc946300146438a31031243a401d4d8d9686176451d8bcd072208646cd91132082169c6c64d9b89622d0c2ec8a3b17aa30fc5e64d9198ca026c6574bd5998a026c63c4a3b94762f541c88f0c9b1b06840ad4bd58bb228ec00482f717aa0e3c617859b186208dc1d686231b9a06a47024bd59e1a28ee2ec84b117aa341c60a839100120bdc6c68d3d046628ea6c6c66f1b1a0ebc10e8d930b3636425eac4b10bb230545ea8d3c9b1b16243378f950ada406269fc5bf1bc63a72660c1cf0b95322e108820721b131fe1d590271be5172e63f8211041a17242e58db70b7e3eec0b54c7f82c605940b881b51d6605aa63acc930136312261dcb5301362d8a613cc590136328a305cc750136330205cc13f028602e22ecc5d90c152f56119839104323da4105460b888a0bdc5a18bd504ea309c61d860b0aed30ee004859a97ab2f5422282f70c45309e5a18e1917912f562588b43088a09d45ea8b4b1d76304a5eac4b1088a00242cd8e1918212d2e5ea809b17852d0e6138b4305ee2d2c61d8049187f240c85c4b4b84e601240028bf11802435488e8e250a8a378c2e1820d042205940da81ab039a0d6c5a54c2784e62d0c17b8c3f18020e446134c3f84e601240048e251f36378c1068f2b043230c42cd8c2e98772d0c2588c15072230ec683800505ee43542e2835b1e162e8a61dc273184f08647c24c178cc213fa5e3c473174f378c32d820d219a13922aac2370aa902f611b83af01792df60248e969687012459cc4451f65176622291128b8b11142218d8c8b57111463c44b186f201c219ac501089106fe0df85d92005061e22184451915036e0e8850f0b890306235843c8177410c2734071830e01c419a910d01760bdc06082191d62082c2e785d10a8a068431640c186ae01c40c380af014203b417b80c11a16110c2d540c180e203040c38335221a0d5c17b80051e52036c2218047096128ee06d88598352069c29d45c78a0230ea0c3c0c1017601c419a82f7030e110c1ab85fd187a3c9c2e34187830e40cc86d45c7809209cc51d4187846a3e2c8198faf18fe3c9c86e40c1817601c419a82f7018208642e3910d030e082a2e3c0710176030410c82f7211209cc10681878ba2408c86340e982e23d62060c0710b8e338c03883351a8a02bc120910d0176001459c8d3f0182296c06c8357218e0d642218b8503b2011c0e88f4110b2061c0744b3985ee3e2c6a386551a8608741ca8ee91dbd171e03885c719c601c40028b39218d28ee8098d9a8b8f01c4844457585ee41da258c359174908e610881711bed036e17b80051cfe389205dc0db06ae12c411c80ba896301c417b8c1708860d643168fcf168508e60248273217e3d3206dc071066a306a05dc071066a441c5dd82f704e642545e38dfe80e308e41c88ba70b8e0cd417b8b7d015e08cc05080ed00e228ec613407184660ebc1bd86050c1a15d46db86470ba2000c78380bb1dfe05b42588f491e9a04fc15a80db00e2078c292810d042e3bea613cb7d046643bc8628d1f0ba23c9c10782751a452df617b8e1b16fa309c86285d11e55309e1ab8f3f189d2df617b90c506b22df25a2c22104ce126a321c25d047908e617b8ba71b6a2d143218eaf04663e2c1ab8239184d190e5d38b45046636d417b8c3f0886073c3218f9502a638e261fc33521ed2d166da8ba7066a0bdc7798235187e0d5c812835916893dee2e78f48987f0bdc7c58bcd1e4e2f2410d8c3f1d5a067c7ca4ef3974e0cd417b8577178e40ca11cc443047136d65d383350b8e2fbc6da83af04660bdc7c58bf11e4e41143378443218136d682b8bef04e63cac2e585bf1b6a4302757c3af071e409c7794c3b89420ffc1d04c2b807600dc100818c974f171c19a8ba718560e4417b8e1b19d608dc1d78eaf06f633a43068f270ba2434c6764c2b974e171c19a82f717c22ffc6158bfd1e4e433c6004c2b871e30ec7794c27984e30ac793c0091cad2e9e1ab8f270b8e3dec5d38ce7215a09cc22185c31b9e0d648654f7ba2163cfe2218fa89e4f171c1ab833505ee002483d8be117f62ffc221804904e6427c6e08deb06b210942df8bfd036611d48884bcda20a2f32789c1b508993c2e17b882921712d1687b8b451b7f09cc7854d9f8a02128259cc44321bd226e221889a8b8f0cd417b8b3906b236fc1ab85c7218a17442218fcf1b3e2ed432a82371dbe2eca2e3cdbf06ae2ce419a84450886171c5fd4a8189de11422e3c005185230ac54086550b8d36fe59c8359066a0bdc6df8f13218a0d5c7934e01846a3802793c5d108863f3c8798f2b17693c4e6df8bc716713c466e48e00978f0d6419a8443178e09cc1ab90f7168a3c2e11a90a89b7f2ce46df8357088a110c8858d53009209cc32a90131a9d36fe59c844306ae2fea59ccb3921ce36fa776c043156136fe7d48dbe9d770bdc7934dbf85ee0d6487e4b399f523aec6df90e1046a0bdc1ac90bb167136fe7d483351d760d6417b85771692)))) (q (q (ReplayFast.packedGroup 6 0x46c358810083030aa40e1411b827e050c0a287eb0022046c0c0829f0dfd06060a1813f028a1fac0148847030223320afc145027e050c01287eb05d607f40fb88411086065c422815f002200a4466811b108e0606203884905fe212a0afc0b9027e050c01286b101fd04660fd81c280630b7416c842d06ce16e40c0402585ea3b6c012402b840a113a012c0310056009417a80b9027e100c09182a90df6040205fc1fd038500c6015802504be02e401882a501ce08840a78e7a806300ac017802505ea097c05c813f00620a7c08c88b9032e3fa4458403180560bd412f8123080e039c05f803082330a7c09f81190e0a040208cc29f05c206d40af819704ea04640a98949135a08744d3823d08ea127425b84f4823304fc7f488a280570bd412f80b9028a04fc185880903f20464154829f055a0a94403880d10161c1c07388130022003c01583a1100a0fac0a982751359204e09f81450d1239ea383c13f028a1a2438381018202002a383c13f028a202c40b8813090e0044007802b023620140a98949134e0e444d08477094107e6165813d024607e4143840903e6113a185c2f5028a04fc7fe82a9053e201c0cb880c85eb02e412f800d028a04fc17a86891cf6039a17ac0b904be1c1c1858117027a023c17a8287059604fc006825f01ce02fc6e5811d032e1bf2185c13f0df60c2a383c0b904be051409f80610d120c2e6e580e6817302e40a18145027e3b5c006808d0fd60c2c12f80bf01cd0c2e0a2813f0d12002a018c1b5027e0094017803102be0c2c08d8707115a0bfc384800a915b1c3400547078e0e002a37fc845032e3fa4421411b923606ec4cd40b99dd226140128e5f04be04fc08d808f05ea02e407380bf023a065c37d800a823b1c1400540b9930a046c0478ee9004a397c09f811d05c20a9405c81d5115902e64c2811b1dd20094047811d05c2097c17a813f017207540ce88b4823b097c09e813f050e0b2c07386fd1dc902e672f8ee9130a00bc012815f0236023c09f822d05c2075445186fd0dfe22c40058153017e02e44b3411b8236047417584170129261676b8145027e2614759880c930b397c0068ee9027e051440381971012247c402825f1dfe0a94405815f13093bfe09e81f9023e10242274e5f9dd2097c0a2813f0552397c344811b001a3bee77280e69dd3050c0a2813f0fd63ba472fc2a900c2397c20b81209dd3051409f81430fd621047598845032e3ba4421498582a609cc4c24e5f80c2397a779c143027e3bcc0cb88429de7051409f81430fd63ba60fb89149ce702347394e77859a03f420181371cee3aea73ac03504ba39d2739c2cd02710dde73984d0840b0ddc1024ee5817e002a76bc40302393aee064800a9ceb0aa414381fb1ce903ee07d8eb3853e393273ac1fd006902e677280b88c43050c0a08145027e20b401287fa8863097c73a405382f20c8478a84311d963d8c2fb83f31c5e05ac18a805306c60d1c300863f039e1882758c0430a713abe1398f2d20b13a7617d85449c8f073402382fb010237747238f8e999701146654e99802e058a74bcca9024e317a74ac6311d8139fe7308d271a5a0e4c5f94e619cc23d0c5fb4e61872a0e446a14e1b851a09442ea4205840a02520fcc2cb03f20a1a702c0eb0199367e2268449055610142854d9b87fe0a22644c29b044131fe0a7822698fb07340e88d4098ef08442e34c4f85ee231e11988c710b231fa61fc2f90a89182617d86088a5b051429646498a56192218ac2f9062930ee2928e608bc311142f04c27a136424231ac5270c692df62228b7c97ab11147d14bcd80223a525e4c4771e2d2d560e6804718e52d0e2218f02918f151c49481a518e508e60b2823902c1182e14e827e8c0b11e47b7457784e62d52264c189001e058a0b4c47302d112c6280845081af035c2bb8391118e15dc5e6860501ae0e4476b82f70fe62f542648619187e0d6c0df8043008e2aba06bc5770722035c76b85b10c0a2f3425882f7222a180c3f9860b06b630ec6138a31846a3be230cccd501363222301cc770136330a264c5770722035c3028bcd00120bdc7298b43146243fc1d58fb906f6414c3018e0b1bb6186472b8c7d043a12243f983030992313c18f8b4b88d610e2518c577072228c25a1c577072218145e684b118ea28c610c90410b4e17440ad820d033e444a2bbc605179a41ec2588605179a2d2c518905701ae001417b91150aee08d41d58dcd10b2435a51dc5f51d9528c63028bcd20f618145e680d70012394c2bb8d9f1cae2f220dfc005037d18160248605187e28c22a1c0490a863caa302ca3b16861812471c5f30bee378c7178f3c81c70eac071460581ae002472b80d71476366c70288e30012394c6168c23071e0c841be86051b8a3b2a471c00905ee394c5ff827300920024729800511c630a4235835b1692073407485bd0b923a640d540e99b8a36dc76580e902d538160048e5317dd36d627b8c129b3728ec6cd8b4387562d0a6cfc38f0436443c8204d9b81ae09cc6cf8f271b35367e1c78f691bd1366e0048e5318593646306838f06f9304e0da8450947712c45fa84b117aa304c06b80091e56173c51d8ed69b1b11d46cf4c8785ee409263fc2330c4a151c6f28db7034605ba5ead11501ad171e23a85c6979b035c057837907da02825a1c2f70092) (q (ReplayFast.packedGroup 6 0x13440dce491221205e1c9881385f621fa406c2730355202e43480b311c9202623c84c2900724d449f857712751ff6027897f046a25aa299c04f0a6618844b947ef809e25941d889948e0f0be437fcdc902d517a60a68149001a018a2e9ce311c6912f64c589550216248209ec4bd027a26d225ec17702f6269225dc8031036016c415433b867638d21c6c3e907da16ca121c41b0626090a19ec14d0292018a19cce0d0b023772121c33d04850c3e0a681491c910c1617a898a81df106c1ae404f809e0274178814705ce052c06788630199034e17a827e81730be432b404f871a03bc4ea82f105da10641d1822512ae087418280d3009e026c0a3814b09763dba027c0ef071a27544ab821d05da0bc41128419074602e44d98147029612f4187809b019e03341d4822d0672013a187c38d083203bc1d182ed05e2089418744bd934623fc178814905e6052c0bb818b109d0e361c680ef05e20bb420c84bd000a026c06b83a3044a174c1c9821d0dfe0c444c445d388320e8c002831112a5140e7298f74897b051c0a58706871b1fbc077838d028e052c06780ef13260e340a3814b075203341398bda871b106400280d707460c444e1430f93aa17a44ab40ef81720c4c077809b061e03bc04d85b3028e052c077809b019a08b423980b905f21fbc4d9838d11fe394c0a789a302ee008c7b340ef9eea034c0a5814701de445406640ef81a63dd423a814705da0b9c0a59115019e09fc25e8fee81a702e418982f1028e0b9c0a583bf047a034a05cc0b901de026c7938f7481df051c0a580cd0ba6255405c850305e2051c176814b045a0c3c23980cf075212e43fe8f750caa08844cf821901de0e2c24f430f828e052c7a2415992a608644ce40ef828e052c06680cf045a0ea474140b98a060bec17882ed08320e8c11280b912aa25743f7894701de05641878953071e3cdc414835912610c3e0a7801700150566178814d05e6052c00280d712a62f3474c830f032503be4ae82ed05e208940a6814702920bcc0a5894b04361bfc1c78953179a23bc4048005061e25640ca817d114a22340ac80ef1d3a1692187c32f061d20260a5814d179a23bc4ae821b028e0334067822d1f8a3e4c0b8817d12b20cbc21f47ef828e052c3f747fd86fe051c0a4860d0ba2083c13781088173140c0a3814b01721fbe04d8707819e0ea4064c0230c1102e628180b91316264c1c982fb06b2032443f40b98a061c1c10e89cd043a08644d480b905f60df42a0c0230a8102e617682f1044a10641d182f30722270c32c80b91d311c1e17682f1044a10641d1814d02920bcc0a586ff07220e4c4e189cd179a241438388330ffa006c00e884f112e0cbc73181948e0f05340a4810b1c9224aa37fc1470292226445e80f11f09140e28189c88bd30874182c98d02920bb4173814b04fe09cc42e88db014a2252027c9bf05e205340a482ed0832052c4ea839f12ae089476f821d072a173c44c882110c217a4182830300ae0c7c00e8923009e23fa2d9cf75028e052417682e71e3115c672b8f748a070bc40a382e70296174c002809b00e226344ab89bf0b66275c11e80d3063626cc11a814b029a2f3447f830f0716140c0b8816d0b5e378c79545039046140c10585c90b9e36dc2b8816d004202aa2d9c14b029a174c03889bf179a23fc4ab800513660bc40a382f311fa0ef419780b901a6274c1168f250b5e378c1058503842208640b189a2871b0bc40a382ed02960334067822d09720ea41de89b313920ce41c6800f0442140a1c6c14d029600d401b8171063e16ca19cc14d0296004401a803706720e32310c3ad0762275a2dcc86910ca129c435444f88f610921c6c2f1029a0bcc0a5817103260e342d9440781663b0a19dcdb91df10cc605a80b710850c2e17b887685eb051c0a482ed05ce027c1f58f1885bb24e449a8dbb126500f60a6814900790b660c5843c83f3073471941f785ee38720afc20702dd02f649c896b130e26cc05e89b6827b05f40bd8998826f244448982732161046e03e811786b6075a080c1cd02d503e67188b7c81930124023893481730cc41978192813309a4073408f86760cfc008831080ef080404c4031859a034409a402b8986147a014c26501cd009e18683a0804b009c12f8fbf027e050401280270c421b4c12f8efa804f00940a18141027e20b4166802b027600940158141028604fc41680270d5a3aea013c141028605143f48019001a009c0148205105e20dc41e842d00ee20c401881bb087a249a03bc1fd1bdd00ae0a08143004a05143f4813f00ee20b2012c02b017200940a18145011e1a0c73b408f80ee0092015c0c90172023c0a1814502020bac14f82ad122a00ac07c4101804a023c43740fb81fe040400540f98fde1fb40cb87f08193009404782a910dd02e67498024811f0094166808f04be030c11d408f801a00941668143028a023c04686830016032407c8136811f0094166813d0172023c07d8287022e39ca07dc025017203ec030800d028639cc07c80ff0016396c080c6b5032e1ada07fc6bf001502e60068025059a050c09e81451cea00d43f6891f0fde065c07d87f0804b050c012813f028a1fac08080611082023405c800d0d6203fc77988448203050c09f80250236003c35881010171046e05c8025027e050c0af81811082) (ReplayFast.packedGroup 6 0x1320fbc24303ed0a0e0a4814b107205340a5885700aa1fd2121c14d028e0524121888700aa2042121c14d028e052402d80590ff508e642487eb00ae20b20fbc14d028e0524457888300ae201a0eec0430376168443c41598292052c418805710ad03ce18289c880db0c8c18a4067824e03ca02fc98704f226e202ec1cf132100f617882ed08320b9c140805f044a0e9c01e806703ba05240a5805d00da264c4ae810b113a20d4053889480db01740368159128d01b60a4806d12c6042c1ca889c83bb05244e1898912a6087402e810b1129019e01e8066826f013c09b890a807b00f41c640f98376423a036c2f70aea3daa01ec05f05da0b9c14082f1000a00f4036809f070e08940ee804d028e052c02e81f711ba25744a38963043603e4744894a83ef01340a3814b00ba237410e82191326278449589a91c1a11142c28e9e83bb0bb4178806d044a0b9c1408387013e01340a3814b1386254c02e821d11b901b617682e705020bc420c839f044a07744e189c7137e254c13a839300d9077606b89d513b2255c13a8159872a01b610e88da80bf017c2d98419074205340a382f305ce046c011806d036a056406b807113b2272413a844517ad05664e389bf04ea11146e3406d8046013403689c7137e09d422282fb0aaa38945e389c480db0bdc06b893f13b23f3c13a84450cbe08e202fc06d071a017c033c023029a052402e8159122626244cb806705ee11146f04159829a05240ee891d138e019c2f28445036a056475741dd809a05340a482f703ba24bc2f480631212090c4e890b106b2250a0eec04d029a052407c81b500ce07742e790b5046624620eec023200903e617b802301f1017e17682e705020134011805d00be262417b8929130d017e02e802300be271c22281dd03ee08e630384e483ef197432f85850a9603d40d8805b0f4a15120eec1b516fa170c4a981af8b0a383202fc2f7035e06d402f8b7d03a715d42e141af85ee017422884f700be111427285750cb901b60048e6e80bf017401189970672258a02ec27304ea265a026c04f009a25ec02e805f12da0bdc06b897307ce11dc17a898312ca09e42228383174e37c202fc04f009a25ec02e80051e4225cc188838b06fa013c026897b00ba0014790897305f6150202ec05f009e01b4488804d12f60bc417682e700ba0e6c17a83e7128a398c4b2828312d2088408582190dc502b61be8ecb07163c3a02ec04f009a25ec036891100ba05340a482ed05ce0e344b2857104fe09cc34c80570dcd017e027814d028e0bcc173805f023624ca02fc04f00da008c026897b00be25c4056859b084a11dc2998ec281a70c8418a40ad80d6013c48882ed05e60b9c0a78969038625ac0ea81bb039a1ce202fc06b00ba013c036891112da05340a482f305ce0d5c4bc805f084a25ac0ee81d30dba015c348405f809e25e417b804d12f6051c0a4847308ee11d44bf8f75130604241378ece80bb013c0368587009e01b4488805d12da0bdc0568e250a6a2514704855900be042c4b282f50c5225ca056c04f00ba25b40568969009e01344bd86550ffe16cc06b8972815b013c03681bb12210176027806d1222034c0dd804f00da24440a4805d12ca2514085805f0ab61bb46ee405d809e01344bd82f500ba166c004838c80bb013c056893300da24440a6814b12e60bec001805d11e22f344b8853320a9034e027804d12f625a40a780170b36034c0da804f12d61ff411c40d3809e01344bd8969029e166c4bf8017015a24cc0368911029a052c06988f1179a25c417c89030a6a17dc306855900be06bc4b985331dc23ce20d7c04f00da24441f48fd281a7013c0368911029a020434f805c815b013c056835b12f102b60a6814705e60b9c22986c280db013c0a4814d1c92012c19e80ad12e20d5c027804b02920534724833d015a25c41ac8933008e25b44bc844303a2232c0da8dd7035d0136026847f11d5013623f804f028e052420c82f305ce013418780d3126607dc0368911074e1fdc02b888900de075444947f7809e10644a283a70fed01b6026804f01a624cc187896d08fe05340a381490832019c4a283a70bca06d43fb8969043e399c45e85a500da40120fbc30f009e013423f8419128a0e9c40040d381a60bd40fb48018292052c47088a1014621ea0fbc801009a013c4b6830f1fa225ca069c04f009a25b40698801128a259402081f69003013c23f804d061e034c4a28419074e1fdc0a4805710010c3e027804d12da0e544a240d3809e01340a6814912220d644b88063015b013c488896d001a090c478404d809e05340a4881b009e01344b980ad00822082056c82b009e208c4a280ad12660c3c069838b11ce2592371c04f029222541f3827713050c3e02782f906b225c2056c04f128a0874035881701a60e2c027894502920c3c488882b12ca02b4085856f0dc63892415c04f009a0fa44b94817809e24cc0a68149007e206a069c817009e01344b9894502960874069882f014a20ac42e482f82922254415c04f05ea09cc4b240d385da0b9c0694823809e08744a24817809e01344b98945029a05247248911102e042c410c3e912c9205e02789450292200610e88988cb30c7c32c47f7829a05240a588211002028c3fb404d809e25141c9841908fe0de41d1821d029222640a68821102e))) (q (q (ReplayFast.packedGroup 6 0x15c3a242f398fe142415183ff0846053c5a242f1829e11240ff81c285db053c48342e794ba08d454542dd904a019a01ec0cf007a0352144c131019d0a1e0048424850b08d4104428388120ab408f423f847e294410e8a16847f086c10c8a2084732a2410d8a4c83ef1ee42124195869a0f84033402380463fc20c9c0231b35057601188d482b3008c85e414d804640c20a5c023200d0526011839c828f008c448413d80463fe209bc0231fe5045e0118fd6820f008c7f340f38046385206cc0231cb903260118e54817b008c20e408180463992033c0230511017e0118286809f008c1ab8289080a013a02ec02306120cbc196835705121004027c44908a207fc7f1404d82623b14067803d84be03aa011c03d02920534724805d05ea008c49180bd124201341d680c8804702f402e804f029a051c0a482ed05e60bd41f683c100be019c0da81c30046020406c88c51116015c40a40d9809a0eb405a80d8810305340a38149029608e2011c03d1ebe0c7c0a6814b004603cc04087f881e701341d680b701b317844ec40818292052c41d805710f9008e17c8023009a02cc32b406780be008c02681f70102101c0334081809a07dc04080b3029a052425d40bd8626017a040c14d02960a0c08b80bc80cf0a0c02c815880bf008c02f806701b2000c04040d980ba03b417d80f28103183402f806700ba03b4079837d00be019c026805d01da03cc17d89550102430c4d8408180be019c01e838b0432398c4cf406780ba051c0a4808102120014004803d1e46017417a814b007a05345e683a9009e0bc420c82e7084a0c4411d83a30922019a040c05d020e0e32033c03d05e20bcc0c980671d3204f202fc05d01da017c079803d02920534724858d0c11017e01e8149029a39241ac853702962f3402e82f5009a18241c6805f127e248c4ab808101b20fb408389d904ea1fc2077c5cf1e99017e30488fe80bb04dc02f805d007a05340a48e4901de278c4ca89cf125a0be40208ddd0b02258413c8e0c81df00f40a4814d1c920574077805d009e017c1e2804d028e05240a584bd0d5e1b5405986f081df03bc02f803d02920534724815d124201046ee85bf032a04dc02e804f00be0f1401e841917920fba0cac05f026e05744e880ef05da10642858451036a2df20aec04d01de0ec40248ec281df017402f898b0fde0be401e8149029a39240778dcc826f00f40a4814d1c9203bc02e805f009a0f9c09b89d71d8e273a09bc05d07ce013401e8149029a392407781370c423b0a09bc05f07ce00f40a4814d1c9203bc02689c9075e18244e4411b8422198a077c0490235017e02e803d009e017c003813701de3bda09bc14b007a05345e682f100be005c179819505ce001c027805d047e04f403380ef87860e142124067850a0c1202fc05f009e01741f383c306ae0d6417382f1047e052c01e814d179a106c1798ef708e203bc09b814f122e076c033815c826f013c050800a80bf0d5c01e82e700ba147c1ac8149029a392402782f1047e052c5e6804d05e6076c16e805f039a08cc3ab881d11b204dc04088e8850b0a14026413d827a240447a817911f10c1602681470296229a033c2f305e2062c0268067060a0a1614280b7016a20fa182c167027a23e2142c04d028e052c42a80b11155057617884dd05ce148c026815d0aae235c47288d108ae10ac4ed415d85e213741738523028e057445988c31182115c25389de82bb0bc426e804d029602cc40585b910a210ac4ee40ef809a051c0a5815d10ce15ca033c04d028e052c077806682bb01340a3814b0ae602dc05a884c81df01340a3814b0661017e17382ed050a0134178814905e6052c48c895111f2253c02f80d91069017601e804f05e205340a482e70476392402e847b01de10940ae830506ae12f2182c02305f2000c2fb80070bb600f20aec04d028e05240a586e50d5a02c436940ef80ba013c17882e704760bcc18280ef03ae0572182c47b05ce0edc26383e70a41017602782f105ce08ec20d82f31eea0c140eb805d062605741ae4305809e39141ab83c080bb013402e8359139626c46dd898a80bb0bcc17381d705da008c026803d02920534724830505ba140c0a781c303ee049c4c3805d0cf631ca16ec04f05b90c1617682e705e20bcc09b82fb12490b7616e89408487003c464411b8086244a033c8b70162216a01ec04d007a019c1f68989023624ec1f389bf05f614f40e689ae8237019c01e804d06b20f9c4dd8fcd137d045e02d87ec817b05340a4814b050620c402c87e880cf0bdc02682ed05e602f40258117007e046c09381f70386090c033810b009a15dc4ab4243829e23cc01e411b807a0f9c01e83ed022e02f401f82f705e20bb417982e7131e000c306811b128e0e441bd411b85ee00fc02685390aba0ea41d6898b06ae0c744c8831f03a22d0c773805900e5045e05e803d07da013417882ed05e60b9c08b893506b2010c1f3898b1d8e263a08bc03d029a051c17982e707ce045c08d893e822f15dc02640bd807a02f41f68913009a0bc417682f305ce012408b890b06b20f9c4908ec71249045e1f6891305ee0bc417682f305ce20a430683e7124a18a448640bd807a0cf41f38007022e01ac01e83ed05ee01340278e53189e02f208bc2f3007a0f9c1f682e70486045c0ae42439006) (ReplayFast.packedGroup 6 0x33c7ab80d4838305dc383402f829e063c003802f04d206340fd8064828302a405386ac822b001c1b880628227108c0a7822704ca440a03bc7310e6610a4394406983f6245a018c031027100ce1ff840100660bcc211814f094201dc03481d3065d01a619e814f05e6100c21184a1006601a45f6807701520f7c1ee8229022a1b9a03bcc13067a053c179840308461284019806917da1bbc05186c70faa085c67483f10e9213fc334858f00ee2bcc08583e3193501de377804b038201dc089872d01da09cc18787a680d30bcc0a780330566108c25081e31c260cbc03487a702820f8408a4141867a053c01982b305e6100c21184a103c6384c19787d505260fc4377804b01da044c2c7866900d21e9c13a84fc80d3001c15981e3080601a41798305029e00cc21184a11c260cbc19e87d509061f4c37781410526149c02583f1053a1124298872d04a20c3c07683e502260a042c782af058e0b7c0e38764860b0cf4019814f043a2f82159c33d00660f7c1ee8229022a1ecc24387a683c70bcc0038403068e108c250833d0066053c727832f0faa1bbc3e283050a4e0a4c241814100ae0bc422487d30d420b84174829d0a6238fc26f87a70e5a0064213846b04a20cc43b282b303c616da1a3c33d0066053c10e8ab6867b100417983ff0f06108c2508033000e053c19e83471c9e0f74197434785e61e0c21184a1045200cc003814f1c9e0f7c197433d85e6001c1ff878308461284019814f0ef6393c19783dd07be045613a8114865f22146788d0d072a2f9a08ac14f04e6327a019c403006504462e1858501e900ce1ff833d08020bcc019878b0222108c0a784a103a61e0c08a81fb065e070c17082e9031a11243c08531086e11ac3c4877f03ae120417f87531a5a073c6b7432f85e61e0c21184a10f16012c22480770a620cba08ac2f300661e0c211833d080212843c5811108961cf408a853103760cbe35d8789014a120431a411585e600cc0888f5b0efe09a4075802f0d2a0da400c878308460cf420084a10f160a641f8844b0e7a14c40dd81b70f12022c2408c170ac903860a7829d038500ce2008033089101de134800700d2018c0fd802f122d00ce19e84010222053c101807701c209a40198917031a1f040178427086a1f8c1ea821904aa1aa4148821b09a219347208ea90f95038619e840100ee0444101829107e2053c367825301460cbc48b818d0032109c21a87e307b215e40708e870afa06ec329874f022a1342197c33d00ee100436780a304a60bcc088842304ba09ac3ce87e3093a0f641978bfd046608d47488e8b09990cbe24283ff0fa901de0888203067a053c03b8427031a0b8c174826b04d20cbc1a38483090e0e0a1a3c14f0c6a0ff402581bb01da09cc0e1827f0e810cbe05180a907fe1b1a03bc111040610041798423029e01dc0c6826b093a086410d8c2080ef0444101833d086a10dc19787bf06ee0e1433286670af617fc3e4841707e20d841a3804b00ae1a9c03b8019005e1b341298f1e870b0fd41c1c3ff0fa50dde20b83cf03261f4a197c29107e2185c197866907aa0f642c786c104d2245c3dc802f0d360864754433d8222336c20083ff0dea080c17986e107e2108c0a784a10dde14c41fa86f30cca09541e8857b065e109c0c6818f04d2006435680a701c10cbe12a861709060dda088c4010221072e10d8c2e82230ffc17981cb02220e0a187ce4d04fe1e5416381670ec9074e00383108223074c0e582f30846128419783f104361e2c33e86e10e46149c14c848102e605d40bb8789061e1de47e28f31096e1e143c683c71f36050417983f1022215e42c786bb05be3a4c1618700861f05d40b981410532149c11882df0b1e3e6c08841d383960bcc10f867d1826399c2d185a71bc618b48468dd083970cbc17981d303961c8c36b80a90e59072e179817302ea0c3c0e5878b01521f520e5c14107e2149c14c84ff0cd6177c0e58219046209c4104433183e6075a187c2f304321b820e9c2f3000e108c250832f029e256c4af830f02e605d40bb8a2103a61b8437a86ef02a608541fa86d90cd6177c15781cb04e21b74373893703e60a7485b81c283a70bcc21184a102ee28840bc8c211e0230240ba817312be256c1f8814f03a61e2c3ea8153042a1d3c19881110b16163c2bd82df07a60abc11881cb04e21b3c3ce87750f66097c0f9829d0296070a198c0ed04e61ecc14e827f1c9a0b1c3ce81670ee9074e4af895b07fa18d414c804904e606ec27f866b0bbe072c0e981aa861f053c39a86d7061e18d40768273009606ec393871d053a09fc17281c2865f0bcc1978331043e1e2c37083ff08fe0bcc3c18481014a1e2435d8e3d1e3609b473884db1e023f0c73f4331865e0cc41ff82f30846128465582190f060bcc21184a1000e0c441ef8e7e86630cbc179842301da086413986e10ef6042c11483ff09421e0c5818e1307ba39fa197c2f3067a0cc42288115836a0bcc139821b022a1dec025832e867b0cf41ff8384870f086c3bd438588fe0bcc003831117a22fcc1ef821b1cc21e0a1c1c21b0f05045617983f104361e2c3708299022a163c33484fd04ea0c0219ec2f30663108c5fe83ff09410cbe14e82f0861f1cd41fe86d685e70c3c1798450861f053c2848226806700cc48b43058e92016c3e242f580aa)) (q (ReplayFast.packedGroup 6 0x12940198007029e1384064806706be0dbc1b8830d07ce0a9c1b3864f084e11340fd81c300d2012c00c86570b6e19c433a85fb0a9e18ec30a894d0eca079435046158f8e18543b046578fc21f0c3e687d70a561782327c61f05e2098432b44d5861e13543d380f10ddd135626a8c3b078e193c3dd44d587ee0fcc3754367860a04fc39387370e5e1c7c394872d0e621cac15a83c907e613520f7c61f05e20d9c0f7865d80fa19661b883f4891b0dc4033436786ce0dbc235848c83df187c17881ef02e2098401980c9087a195e26f84bd0c4110ce003830d0f9a1f0c3eb832785fe0c9a0f7c36f091a10cc18e835c83d31d4c38f865703de07a43b684470e71195e3ac8e1b0e3d0c3e18282c3061d0bc630f8261084613d426382c505e21142329c14f2055193e1e783c90f9d0f161aa806685e30a740a582f0864f053c19383c502fa05dc69443c5829e29ac1dbc3c5076d19360f784688c8b04fc0a288048be30b1411e43c3875e100a19ec3c30be20cf231ac06f175518862588d8d05461882311c12507520e3405b86bc88e307fc23844d9881e43d42884495895a125426c462188ea140424d82670caa08820c8c19107b23a2c06e40bb81763d32245c2730436122c6f446178882155c0e88e950b79181e5be82790221163e2c78db51d6a399a2afc2f70abd004e009814f037e002a262c3bd1012148426245f99ee236e429a431986323b022f8c17702fa2fe22a8c21d1a1912ee5e184bb179510161f9840489b312b426c44bb87562f12202c36109750e7e0a28550854f124c202839e84470a9c11140a5814602943c1448d87ea12322f4c2030319179613084dc864f17941db8327064633fa2f2ca4719e605ec66f43c3943e0f0c50b45e187e60f3c20a85ff0691176e66f8ce5064233822dccb7102ee281a241c5330906297a299c17702f22a1a246c48d1ca612342128473127a0ba426f451797ce086c60c44d9857a145a24ac53307691236212848d09b1088e1338495044516de16185128b670c847ea45a386421ca22d0c2fb0c4505261a781488b2f0e64033458f8726087c322433980820ce22c6c063110201922c5c1711d3101e61b880788b0f11cc26984c28afb3cd476243198be20c622bcc04105f20ce22bac125075203522b9c441084102d612680b501b915c616381168ab7134c239904d080a12722acc2e105d607522abc047168d15561c586588aa7001405e454187b6019a03cc079201d14f610d81bb1d4914de0fa8e59031514d60e78f7e84b7096c11e82e1044514ce30886728a630eec261450985d60bbc11144899f121222281c3e3096f0d3c033446785f601047124465881612da209c40b08c91046061813a86cf146423042bf80de0afc20884130b2d05fe1b3801f085a05fa0edc2e105d6076a1d3c3a708ce2efa27fc449103e113226bc3111da20c22135c36907ae007412980a31d1d017e135805e89ab149422b83631c8510de10184371fc5134612a84d0897b124c26f44bb85fe0d0a096c2b5025912de253851287a3124c26d41e580de079404442f387a20bca194cebd0bf20ca2248c29f201109b613684da88cb12b4289441b86c6119220cc4b509b5102605980de87cb31f45c240bd817a0c321cec04121050a4e7428f4c84c300cc135826104da0f9435e80c9073a099c13083e50ef209b41498007029e09ac20c43e588120a4c019826b04ce09b4033835f06e20db41b78035087a0ebc20d86950f0e0f94216877e87cb07b452e81d702ce1d4a1d7c3af07ca1a0a233c2370c9d03ee004800701f50d461a886bc83af0bbc1718e5b03ae01ac2298466806b001c01a837500751216236843c890735240be8ce6883b1e647b68696883300ec11f44098812099c135872304da0a4c003814f07ea0dc420c441b829e08fa20cc035047d1026135826d0d6610241fa438398a6086c6464293806609ac13682930d660e0c033840986e20db41f8c68b07bf0074394438384d609b414986b30066019c1af837107060db41eb872887070a4c135868b04ce1c8c13686b3029e091c17482ef06de1cc40f8844d0386112402584931d1e029c39642938706135426b826704c209b412382e905de0fc41fa835f06e20db41b78293075e0f7c1d7814f0d2e1e443cc81ed07ae10b4526815304321cfc747804b0385101e10c8a4c8807053c5178a2702f228a21fec17d18b90fc601987790d76019c1b8836d06de0ebc3bf83f10f0d0fd6019806687e310b4173429386e20d7c13682930d890f9600f86c0867b2f840bd8be8852709b413586b304ce1aec13086bd08fe0ba417182930012001c280828106790a4e34181ed028a053c12382e905de1b3c293829307f2304c35a81c3009613fc333866b0a9e177c04382b900d6396c35b43df829e0f7c11a83d314a50f7e0a78a4507bb086450c43d3843208d451143c582f2295c1908a58878705e450c43b79492412c52343af8036008434d43a7846608d45e5439d8e4a00843c8438d871a1e5c0588710871b02cc05a8702870b029c05186ee870700cc003826b04da04f21bbcc5918c60eac62d43518d66059c35b434784322fca19ec20701fd09c6138840f04e609d4187c12b0aa6144a182c40d081e1f72179c48504aa133216fc2c51ea90ace1398ccc842f0dbc03341e380660d4403341d38012) (ReplayFast.packedGroup 6 0x129c3b84083805202d405480f30482043408180a7025a1404120810d0206072425681df025a11fc130803309c21e740738fdb0c461af437280830c8218aa0efc4ad021a040c130814f19121de20e4c241021a040c130842300121e7c11a823703921e34329849707120b741bb41c9829e04be16f8c44814f00a405480f3048204340818423029e13d411180a70f3e1ed4103878c814f00a405480f304820434081842305ba053c27a8223016a0024256812d09260e2471e82410f2a1de431186bd014e12ea096c26109b503ce054842300120354067825f0be213d4280802901520024067826d01aa053c12d812d05ba03cc09783ab038f071c10c821b1821071e6818be4825f053c28b8551029e086428b412d8f1a129c3c440f381e6108c0048007201600f419b830c821b129c255879e82071f94256879a81bb00cc8104029816a02a4004802901ba04b4097826f0012108c1c4830509c20904081879f0f2e16dc33b8599038e04340e483ad05ba42a469d41c9a15235120e3c4e1020600242118389024e071c6a28ba91b760d6c6ce41c7809209bc1078e9d0b9d04b6004842300520e240548007045a0354153812d0466071c2bb83111a5d071e0548009045a03540e3412d8012108c1c482a7025a071e1f690d0825b0bec0a781c681bb00242118029071202d4054814f01ba08b406a82a707da0bec868812d038f314c7cd8621191904b605b82730f55044e3108c2c81bb108c0048029071202a41f680dd05f60acc34040dd87da02d405484e101ba32b40898b55039a0c3c62081d30eed044e21183ed015200240148389199a32b405a830509c22dac1ac8cc3022604b42cc86770b6e1e7c12081d30eee0d6c0e78cd482271ed427d830e81bb09cc83c4029816a0c14211800909c2037408984f5038e03543cf87970b6e19dc33c866d0b321e3c138862300521de414682c30a4a04fc139810d00d6039c12382691cb6177c0e481e8838f108c08984f501ba0e2c05a80a90012138412080af03a6033c12f823d07a20abc0e381df04e61ed43ac81cf039a13620efc4f7029e33ac24585011aa9071e182813f029e0c3c09587dd0eee1ed43f285950b2214a41e5854d0c220ed41be860d0ba2082c14682550baa13340e3821b19d5044e0548009022604be15b80d4822709bc06e80b5060a04fc05484e104821e7c3cb8525058616dc33b86790b32040c31180290ef2044c08690a900d6053c6758cad0426085413e85df03c207240ea8754822703740548241016a1e5c31180290ef2053c0898ceb04322ffa089c0a90092090433f892882070c14120879f0b6e19dc2cc82c318c60c3c09780ed00d60734089875481bb02d409f80a90012053c11682bb01aa0a6c3ee80b718c608bc15e810301da077c3a88297070603743c64297829e314c0db898109c211fc28087e7052e175c27c41df98c6053c14e860b05c60b9416381c30eee059c0e6873716b2077c48b410384de1f741c58305188204ac1f585930b2a3204330854d058211fc081849305e21f92081c4e10fce040c04186f68583053c1c18f84857b108c0a784f50f6a081c160878c85370e2c1828423029e13842db86730a9a0af46318c53061e0a6c117827109ea1eac27b848b191a124c3d882f18796133215ec14f016202dc11986c919d600a416f878485370c142db86770b320aec0a78c6318a60c3c09780ed00d6073406e811305be1d4a089c2c70ab209fa06ec14f053609fc1718220816b02a40a784e10e221c6c08982410e060af425684130ce615ec06e82f10d620e341e6824d016a037c6318c5302ee086437c870104c63222178c0a90e36044c06e871109c2090438182bd082619e4256852500521c0417882410e0609240a7897d18c6314c10a85df038e06dc0b986fd0df61be4134857085e31c441208703095a053c1198ceb05bf08641d340dd8152044c06e870d08460b7c27a42dd80660b7216fc009000e04741208703029e081c38082c18932089a089c0dd0e1a1c6c2928711081602a42118009000e138405781d301aa033c37e822d04be0b042f884f5023a0f4438b84a70796119433986790a9a18441da814f06fa18342e8820b04aa0a3426688710436177c0e38cea81bb037408942b79de217c2153cd4504663202089c71b0e2202a4211800909ea1c6408982610be2035438184ad054e11fc24386530e010a9e1c58423029e0a9c64484a082271c641c587110846002424d87170902129c08982a705be0352153cd550482323411987028227002406786b104820e3464640dd8012108c1c583890e220f1c38d80a9000e1384278811d056e0a9c38b84a708ca19cc2a6857b05e61c0408980cf0d6209041c68e9b04b232041c980dc82270e2c08942a7829e088c3808009000e13c408e82a7040e1c0a153c00901520904067850104d902a6004800709c2129417880a90e221c6c2058525054e1c341e384f1023a0adc28986770066019c384835f06e20fcc1cf8688854f0bc430f84930066001c064828b80ce07be1869016815300cc05481e580ce043e1a6834f03b102a6182814f0c3e0bc411182610846131c2528033000e13840f282e105160ab4150823b015e0324033835f07ce009c26a87b50f1a1bdc3eb82b501e20fdc054810e83cb0bc427881ef0c3e0bc4182813f04c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c01b823b0d7606441d786b3006a245c17182e904c204e416486cd00d61afc29480870a9e152201ac2eb03ea0b2407d401d814a001c01b80cb029e00d4130803b003a1af434186ad0d76092414880a300aa06441d786b30426062c0c781f50d96109c35b82b90c91028e00380a5006a00ec01b80a2803b001c0528035007600dc065801d0147028c7d6850103d30984003803709be04142238069087904160038037029e1d0c39e8271047d028e014803300ce098405284b505aa096c27584dd090a11b4034844a807700a4130814f044608847d682e107d612d412d81e3077d0076019806706be09840038037047600743bf87790dc21a54100824d00aa008647681f6803b0984076801d036a037a00ec28f04a6001c01b814f020a0a5c0c88021003a1a2c342818b0146078401d4191829e27b410c89e6820b0a3c12987910dd21a6c05181eb0077243c55c82310c1d00d607680a5000e00dc0658423029e138401d803503d209040c7820305d2098c2138f7d042a04143df86c10f221ba434d877f00aa028c0c88ab8820b032c05284e101da00ec01a81e9000e00dc1208263029e063c213842304060ba47be8215020a1b3435386f303de1e240f5826a820b032c0528007006e1384076803b006a07a4120824704c6053c0c784270846080c1748f7d042a0a5c14a82990d76081c08286be8533053c00e86850d2a028c0c88ab903762f820c8c233046a064214bc6bd0d2e1b943bc80a30c790a5614a83d50a5208ec12c86830d5a0da40fb4295829e29140dd89ee84b308cc11a8dde842b001c01b814f0e7e1d343a182b70e7a1ad41388a171432086c119861c83d3001c01b823b0e661c9439486b30d161b5c2948259003a0da40fb81e90e3907de14a81eb00aa022c10a89ee83d3111c39a872b07f20a6427e8057119d00d60528007006e108c0b883af087e00d40f481ef085e1ba434d805703ed07be35386f300ae1f220f4c0a5000e00dc0b8843f075e00d401d8463019607a434b86e500ae1e4a0f4c0a5000e00dc0b8843f075e297406580290752108c173823302ce130428c83c305aa07a426284430c6629ca01dc0a5004500d60a780348047001c01b814f0872063c2118449066a11342838f7d0a1200ec19e805303de008a0f3c1e703e21a42052c0330191014e02980a50dc1096e25a8522819700a443680cb00663f64033835307d60f020f7c00703dd00a6019802900cd095e0a784068483053c48b818f040610e2100c0190042007439186950402245a11dc14502861a0a052c053014a1aea117c1d703bf0ebc34583df0d65075e21f814f047e1e24391877f0ef610bc1398a3c82e7086468c403b887e001c01d814f0d661c8c39480770d16007411c41418846140424e405382820e14363403593de3c744f6402986de108c0a7803504c200a41ba844900a610f4100818b012211342838f7c80a700d413080528207120c0f48ce702f6344a014c1df006a09842118029098e0cd426d40df85360a5c3a24029806a09840148007059a08ec061844d06da00dc034843d00a70cd426f403583be00a401a846106aa0b44117403583be00a401a84e100a501ee0bb81bb0bf1014e21184bf01be0224029882506da040c03d81d8820710e4003830d0112108c25f81031a9a34bc69d83210f861ef4086c4570eb9040e04481cf0eee1da43b8876d0eaa1d74205824f0462192c2674053904a001c0a78d1b1b1635441b6830d087235c46d3832100a605e482440df859a3d52044c08902061f6a01ac371000e037c01a4089821a1f742548796806b0db401a81df04ae0224053c0a70fbe10b43df40a7885610bc3de408983be00d412b83af0876108c25f8a8b01121b2436884a70d9902260a78a4d14ba05cc4128a730846077c25f8a8b05ce0d7c01482410fbe1f6c353879b07620b3411e808903ae073405342419516077c12086ab094e1a8a120ca5d15160b9c1af802904b61f643cb82cd048208f405781d71d1a07343b4425b904a29cc0ef835f005204341d883ab059a3a3453e806b07d604e212bc43b084612fc39b87330d161cbc35980770e52129c00e8a8a832309640c841e9829e293c2998a5e81bf053c1b6843904b5022612b81ed01123a342b387db0af607a406f42bd86de113215bc6d90e7a028c35a429785360a5c36c429b856e015414d42b78d0a016437542b38e621c9439387230a561522153c00706221a7434d83270d410a6e34e829785ea016c34642718d1a007435a426d800e053c134825b806e063a12ac03901d502a6054818c845f24dc22642158462227a097c12f169d084e130814f086a17a20f4c3cb07921efa014c02907ea077e2758196839300cc00389ab0741065e1b7844882fb0c8c394412f839e2d5a095c007029e30aa073c4030256039a096c623071a1ac2095c17707f903ce37e80b30d6d039e0a78403188a05ec62640b5829e02d40bd817d16dd02d60a78b7702ee2e1a054c1fb0899020e1c586208053108c004814f015200a404187dd016a09043cb8235046e12a43ed826101ce1e1411184f504de194c24b838918b6380c10640e784821e5c11b814f046a04ba05ac0b501061f7416183050152108c00484e1015e074c06a80cf0ed2097c2f884f50f5609cc0cb812b0e96166422386770fb2115c28a40a78eee) (q (ReplayFast.packedGroup 6 0x51c58a8c0f021603e40838cfd037603c41268d8081f3065417c82fb05ee356c1df84731afa107c58a810701f233f20cac2f705f2098c2a0834f171e0bdc13182f904d6319c13182f705f20eec6b082f904c60bdc2a083e919620f9c6b1834d032a357a135c2f704c60be42a083e91962049c13982f705f2107c1a6881903a2357a131c5410702096e1b6830884a70cdc713425188fa093600e842484930bec71b42479c7216240cc859c847709d482e423984ea39aa118c047207d08be023804916b907ee10c908682930c4472781490745017e0fd805e82c3003c0b04221808a2a8210ac3591545084e1d48ec48407111411a827506750806518906d0b6107de1d5905483eb0bdc66741ef803a394a0f6c22d1c4507ae16381db04fd07a602390c283c7011c0e686fe83c3010c2a341d785ee408a0d4c1931c25065613c8616832301240218ada82ff158422a4173800218b40acc1a903420c020a1ccb706ae32c209fc179027d0506637809b197504fe6e99068824342bc2e69070822b011c70b4029822200a45c04111839a074469540b589a602d426182cf0a41043600e8e56804f0e04013410582a2120a07dc40b092903c60248606809b026c02640e585f237c206ec3cd081102d623990ec814f0b3420840978886155a049c09b051102462218f46810f026c067407d86ea024a03cc04904e604446e7407784e6370a030c13f02861ac201ac21d02e5007600e8033042e1132014c1cf1725008e0a7803516f100760118029003a02441fa401d805201e4011802900c2007432e406180c207f408a809680d3053c0c7806904c210e2035c1cd141900ee0538076805306540144035839e2dba014c029017e111c01a8033019210e42808fc504c21064003802300ce018c0a5834f003a00cc0ec82d704fa408201ac033029e00d40fd818d019209b201ac0bf088e008c02580290066108c003814f006a021c05a82e30a02137c72880c90072029c03e82c7059607641698fdf00d6056401d841d077e0e0415382071eda1eba03ec007007203ec17184df003a01f406e80f109da0b3c0e8811f0eaa081c3a940b5810e00d405f8447036a0cc400e807d0066001c064803901f613ac07280b503a21a4400f875c81cb001c186807d029e03940538261097a041438a86a50f8e1ef43f087d1081e0edc29283cf06260ca2082c42d021a1f0a072c0e514ba29ac221830a810f02fc2238033010e0f1449b84eb08c1021e2298035017e111c011804b003a00a40198423000e138415782e30a36118428082cb0192137c260803903c6029c03383bf06be0e04153843303da021c33a854f0c76022c326801f0f79021e45d85110e2e12a43814035817e111c011804b003a053c322868b0e6207c404381f30a0200d439584530836234c31d806b126e396c48a82c71ca20aca043c73106d607c400e86f909c21c7c03780870ac619b42758f7311761cda081cb87039e2eaa01ac0bf088e1cc4345801d0df2008c0258033037a140401a871f06620764171806b09be3db40648076806b1cc43458033000e01bc7b680c9007200d403b40f1814e0392011c023088e02fe019819700cd008e0198067029e0cd4211844905563df428481fb03c20b9400e84ff017e01f40da803306be0fb43058121020603c4082811f00461a2434886a50d2a04fc15a81d10a560502011c03300460ad403786dd0ea61db4148825101921924216875c8047007401480330e020324011820708621c0a0a0c251051a22a208fc7050d3201bc3ac4105829e1124155803302420b9430580bf020a047c54f82730dce1a6402b87a2823f053c28481fb0066047c05a80c90879047e5088273070d04160a78b5f140205dc5ae40f18df21a2c38f872b0e621c8c39386d700de0a3407883fb00ae3eaa081c033000e032401c40fb829e040a06ec07d000e053c01c843d09be03747b980a701ca07443a9875d0d22007c11c40e5816a283206ec43d000e00e40a780dd014e120c68940dd887a01f437c868b0e3e01dc31a401d8cb2007205fc14f055602fa00ec029014a007406280990197001c01c80e4810b02147b685650f7a1f443e385fb069100ee34a8f6d0f0d007600e803b054a00cc07e811e80770fb401d40a3887209b201dc01d0506007405280290066108c07e803b00ce028c24e80dd09ea0b547f5835504b5028e0198007051500ee0038037005200cc211814f0942047c81082eb05d213d40c58419045d00760038063003900d60a7826105b2137a010c1b50961007601982171e2602940108035003a07fc011c03300ce065c011833503d1008605280cb0e7e001c01b84b100421c7401d8104804312c40a782270e8609c40038037029e0adc39e8105067a286450b814109a60f4a00ec021003a029400380370052108c0a780351efa038417082e90a0e062c27a80a30832075c1d783f0814700a40a08621096a096c0c9848509b9008600e80a5000e00dc11d80cb0846053c27086bd0d821a0c35680210d6a00d435d82490522028c7be80e105d2141c35f818b0d9e0ac4359852709fa07b42eb40a383c207ec0f981ff0d660d440bf86ca806b053c15182ed03850086360868306d21ab400380370476015401a803b0d660ebc12580208077053c13182ed031500d634186ad00aa07ac0da86c106d2) (ReplayFast.packedGroup 6 0xcc0648007029e062c2468036816700cc06483a90046001c1fa837106de0d2c0798037077602cc12e891705ca190a059c007006e08b421e81df1ec200ec52e8a7300d638b2053c7ab0166047203ac0f9019d008e0818feb084604d406280a7098e3d740928023006603ec0338047003a0dbc1a68075195232bc06780db195901d60008047003a08a40e687590eda01d43bb817f01e1040e081803303c9040e0008023003a00cc00380fb008e040c067827501f2019c1b7836d06960c343ae828904760c8466980e90a71040e00e82290066123408f40fb80460074114803316da2d7c13a8759039e0a2c5b340f984ea07345b640cf803a438a011c273003a08a4019800701e60de4033836f06da043c1a6830d0f461ebc3d0875900520bfc3d383810f560f240118feb019e115c3da402384e600741148033001203cc033836d0f421e8c1a68007061a043c3ac802905fe1e9c1c087ab07920dbc3d783710d320d2c08e811f081a03e401184271eda0d04296402380460074114885f02061dec1908219168103e63d087af0f6210e42148102819f09cc00e82291fd604d405387b5015e033a079c01d00660fba078c01d04e609d466b40cf81f61e3a04ac273003a09d4621407d81e61da2039c975122901760a7833d143e28742d18a1a80b30db40c940578062033a02ac443003f00042a3401b846a37e40b74001844e0bdc17c82fb0002356c00f805503e606d400d8b150222107c7b285bd0c62015c02c81070385015e11382f905f6000402b844908c6044420f835b08b235ea02cc0570892007c22e81da80af000411382f905f6015c280850500aa007c00d82f71ab6207c1d18e6280af0154223822705ee0be417d80011ab6007c00d881f029e398c2478d9e80ab089c00082f905f6006c58a805700aa3b6c2284057803e006c7f4401f844e000417c82fb00362c5417b8d5b02221d8c00f8e8100ae1cec02c86931c7e113202bc22705ee0be417d80011ab6007c74081110ec6006c58a805d0d26015c36f82a91ff901761b88852803f04443b1822700020be417d801b162a0bdc6ad801f0892113476d86df00ae1a4c0fe837110a60254027c0110291007e11382f705f20bec0008d5b020e089c00082f905f6006c58a8cfd0376000411382fb05f20dbc088876300362c5439d847103fe0d6c102869300ae060436f401b844e0bdc17c82fb0002051c6ad400186b201cc00080f11dee03e400d8357031e3d7c21b813680370d5c0ec801b000203c477b80f906960bec11381110d261c8403e801f0ebe013c02e40f9800203c4122407d94b629f40bc8a4a8037000430d82fb06ae089c08880171cc63e941388e991e460764238885f10ea1c84349876f0ee61ae4215801b14f901ce0008147000203c418e824500f90006078822705ee0bec0008b9106ae349c039822705ee0bec6b480f9047231a207cc2f705f635a4088841f013609d440c81ed0a7501ce0ec8262800303e402e80f907da03c417d82f706ae089c6b2812705ee0bec6598b91138226f46b281110002107c1268129052209bc0d985bd0b861574318858500e611641b581eb0ece1dac1e3876305ee0fcc14784150bfe38341a2429185ee0bec5c88cb3049a04a405789c10222000417c841f05221ea43d687a503660f1c2de83b30aba184475e807285230bdc17d82731965093617b82fb1722044420f82731031049e17b82fb19662e444e089bd0222107c09a8c69024e3e0438587130e1e15841f983c70c6e116422d836308160932131c11105ee08ec131428f85ee0bec1f98396844f09ac113428b869a019a113c3e707d2089c17b82f91ac604446588bd50b82196c13c841f0a8213941b784f70891089e1f480f107ce0be45e4822905120a2c7318227038e1df2145c3e701e22f246cf836f0a810a0e1cd80c9061109fe13b820c8223044413f83e70506016e224805b08990a0e13f8295051509fe14b827e80b70aac49e405580aa1a7c343805b0d1d0446088828e84ff0bec17c82991a650446145829102220c1c02e41118516044422982fb051e0d6418e828304fd0a660e78110851f044417d82f906de1504147429185160c3414882978222114c17d826b06b209fa148c28b06220dcc145811105f60be40338399051f073c699428b8222114c17b802902220bdc17c8359039e3492088c28b05ee0be41478d5f06b204445c9428f85ee0d5c17c835b171e0734692428b85160a3c146835b05f60be45cd81cd1a650a3e1458291052e0bec17c8d7b07360f9c6cf8373051d0a5e17c82fb1af6096c2a0429581e22f22148c30905f20bec6bd83e707320e6c10b8d9e851f0be417d85411af50a361a6854085170bec1ab826b06b231f45d2403d813a00f2144c27304ea3312141c34b0636165c184427f839e0f92138c32d1ebd09b68008cb0832b053c0c740f181e20534078815d04d6065417b82fb1ad203c41ab8d6504da143c252851d196609e411487b684db0bec0ca82f701e20d5c6b28d67077a0d646348b9103a20574659827917aa392c665426b86961502131c2290eb5093684c8342839311bc77a4195821603c202ac19500aa015c3a341958dda016436d410b80ba03e61a5819281e30bdc17d82f9032a356c1df80f1197e0f8c033825b074607242cd40f1832a0be417d82f71ab6))) (q (q (ReplayFast.packedGroup 6 0x43e0008fbc820700042a140ff800231ca07ec001218503ee000902281f3000449440f580024352079c0011c2103c6000887681d7000466440e78002383a071c00120cd03860008fae81bf000479940dd8002374206dc001210d03560008f9a819f000441340cb800e13a2063c0011051031600087f2818700047e440bf80023f3a059c0071cd102c60038e7a8153000429c40a780023772052c0011c49028e000862c813300046f8409580021622045c0011b8102260008420810f000431240038002000a042c0011bcd02060038dfc8017001c00540798002379203ac0011bfd01be1c5838f0c42326a035c3d904b100ce323803280d306d4755406380021512030c0011bd500ce257803280bf13dc271405d8002418a02cc001118d014e00b88e3002e038c2aa8f388097000411a85e68077001c21240398002178c81e403780023e52019cdc51b6e0c5c279816c80630004244402f80023c42015c0011f15009e70f8ec91f4d00960038e7c8047001c2cd401d83a2000408a400988e21122003c03300ce0af40528025000e0024013814f017e088c1308031003a00cc22382ab0a160c34249805300ce0dc401b8069087a077c26e88fd00b90026004803300ce0dbc0174009814a009400380330056009c0338371006e0dbc130803100460024091806500d210f426e84b9019a04cc0a5402b814a0094018802301fa021a012c031004600740198009000e0094062806706de0dc401580630212065c22682a1013100ae019806706de00ac017c2a9089900ae01981230066009c012806706de11340158031018a0dc41af800704c2053c02581bd01d6006401c818d084e00bc34d86a10d3a0f3c03c402f803a0514017845f007607c42348ea7011500ee3e887e10f7a1c543e38525081e1782017c08500c21c54037876c804b00cc0338059000e00ec1b88039061a0dbc1af80310032009c057802301da007401984230012053c0cb844d00560ab476d82230712142c02f804b005e365c1578133084e074c06a82cf004a01843ec87e10f7a1c543b686a507921494205806f057e15a2030c1e708d218fc2b5860101161a6c35083490d390166003803b06e200e41b7814f00c6065c22682ab023100ee78d802680570dbc013801d032e124c6cf4027814a00c4011801d0066108c0038027024a04cc098806706de0dc41868059018a030c18e802b0986022401d8269006202940198023004e019c1b78439024a04c41b88059000e0c34062831d0846030c2618133003a00ac044803b029e02a201dc439000e053c01d80391a2a35346b58d85151605dc0be4059887200740038037032a00ec0ef8a5d151a2834035844504ea2062013c0a50062007401984230012001c04082e900b2019c1b7837100ea018412f826501aa009c24f850b032d02060528031004600cc004800701020424033836f06e210e404a803901d601860038039007610e418680090046007404380cd03be0ea41168a8d14d639b413a8a7d0f421e8c1c08060812b0294019814f0482063409582eb005e048a040c0a5006200740198009029e0204033836f06e210e404a80cd0146063417282eb0501028e0038254813303841728280812b10e400e8007018e0b1401b8281032a0a7c14e84910076077c06f89f6810300c400e80330846002406a82c50be20a0425f82a1032e020203ec0011c7100c601980c9006101e620282ff065501d6130836f06e2028a018c0330062019a039c047167100c6018800700460074004814f06e201cc03182bd032e0aac0e182e5203d01ce0398371000e0c34018836f0196077c01c843d06be01d4025901100ca06d403e8197003a00cc03c850a80fb053c5038a6b14ae07e4523407983be001c01c843d00fa01e4073407d88fe077c00e87290d661cc4395868b07ae07c417f808b0e5a159c29784930a9a1c8c01d84d10e6501e6000801d029e0cf403c807d046605e47c58a5480fb00040a78a05148a011c75140798002283452e825703d101d60198eb9057901ce04c8031000e008c00e80330012053c033836f06e200dc0ca806908720194130818b05ca0bac09d82811ffd016600e82e305d20a02011c023006300cc25b4023803a08a40048007004602cc09a805901fe0474018878f016201cc0ec8759025e07440e68e9680e700cc145403180660a2c02c801d045202cc0398759006600c406487a1000e0c343d183ef070200a4030c2ff0f4d016601883a901660074019809504e601d406782331c5a036c14440318166008c00e822908460024003803100c203c4079837907120164186807d01fe1eac08e87a3014e1e841e6840d06c203746388c3718ae2d444b78445039a01e46df80f881bb0004011801d0452001c00480ff016603745a68c43186a011c22285d281bb000400e80dd16a631e47078c5881bb00040248361003a0c8c2a28ddd0b9e160407a83fb01ba37cc210844518c9037620683cd076a177430982db0afe037207cc3fb0bb901f60048023006202cc04a80f900e601f403ac01d04e601d2053c009000e029c07f40f9871a04b436440f18066036a059c0230012015c01980b301b70d2c03340b38046001c01980b3027a03241d483f506e20dbc07981df087a0eec2f2803b14ba29cc03582e71c5902ce01180090166033409c82e505c6) (ReplayFast.packedGroup 6 0x93c0354077809201da049c219039500b605883bd11fa024c016804c84630c4418f838b1c5503461dd8fc301a20e2c828422f809207e613981a7843205fa0d0c179000206840d38e3281bf010c06f41db981e01c4602413b827606f60bb8001034e068431741a982e63ecc03180dd033e41ca0b9c1f502e5050e0a18dbc83370ea475f413b803e04ec0cd81c0833307bc509417583de29e20b5c047029f053c518414d82e204da0a1c4970c4101a603480dc819716fc8574083845a15d2010c251004100be23e8286804300bc0108083019503ae0818d0e8107008401781030105032e1f68c94810707bc687406f888604f2010c1db07ce0084017806f07da2d92037c02f00420fb4023803b00c611e42d88a31199900be1f6806f019600bc04180eb03523242075c0cb005e2f3c065802f01d6324c03780d7004a28cc087c32303f903ae1ac808380de051c01780cb192208bc0a68c9300de035c012806d146500be037814703b6032c04180eb04622d8405481cd026e00bc0bc8cb7196a11ac07440eb819601bc04180d701d6009479d8a01147605dc0fc806d0b6206640b540eb81ae011c05f806d1b2200940868a3e810703ac0a1810f008e02fc0548d911b6e28c4041410f96c60d5c5b340eb888600bc5b08e19021a2da2017c443039e011c078824d017e04dc05480eb005e06e415d863902ea157443986491f1d01be1f680cb021e01bc6488ad5008606f412bc903048101be065810f15aa010c0de890300de41020dec3ed037a043c0658359192506f61f681bc84ab035c84e41bd821e032c649822f06ae07a464c410f83b60fb408741ab959608cc1d68e2c821f032c0878a9d008e018c2d88ef903de08d4572410f87da032c087408383de020c66c410f8376010c087810d037a2da2087c0430376043c0e685b10b8605bc0d5820701b9093602381cd20c2029a113c043153907f61c88f62819707f406580210206033c113424786463d8a0fec04900423a7408185c3215e07f2122c5050745090630685f7015908e610e8bee844f07bc67c810d1b22347a0fec22706ae07f2114cb7306ae2de2113c1ef1a09088e0208045153d08162fa8f5284030c8c51d41fd83de346a0f3c1ef1505008601083e703cd07ee0148edd172d079e0f780d5020604346d040e38886038a010c021028e079a0f9c1ef1815079e139804906f203540818e9d0b9e08340f782110432171c61641e5819e42e20edc3e1096d020e041904082ab07bc6ba4021804207f40f981db01970124067860d062a0c7c7848308804300840aa80cb07ce0792065c1bb02aa07bc1f381110b86032c29a81e683db08d408f415583e600840ed815503c309cc2bc415583b605540208e9d0b8606ec29a85a5210a240c0fb80a903f608020aac0411d3a06ec48181f70b4a3a040f6908103c205dc10c815484030cf4611816d183d07ee1bc804e83e707cc0fd81fd84a203540818b2500462c9a0fdc1f303f6040c0fe41fb819e41041c58621158107e61918ed51e0907ce02080630b9e170c2d281f283c307bc0f041ed81aa04340f78c2c83cb06ec02080630b4a170c842853506b636520f0c10d15250086024802103c2079455481391531079602480630b4a42140f680d500462eb20f0c0210092076c0fd81e503de08045954021804207bc0f081f8804300840f781cd0092076c0e082231d0236fc4fe402180420814111c04903f508166df81fd83de2c420fdc1cd0376043c2e1880c8203240c0fb402183de008408081f984a2040c5d4410187ce008402480630b9e41946df8c1a804301240ed8e9d120616942e185cf0bd6078408081f902f242147ee8021155907e655481f384e621e40dd820f02ce06aa0f6c103175d04060f781e100923a742e185b1020207340bc8dbf165609cc0dd81aa83c307840f7804901963a742e18103215e2ed20f0c0491d3a032c0f641db83b607841ac80491d3a0d5c08681e903da03545d941ed81aa04340f780c51b7e36aa010c0491d3a1694010815683c70e442ec41a9869e06a20f0c1e303c20d6c1a7803b09de0026004845083c7078408680d51b0607945d041e183de07840ed810d007613bc0a38451089206d423581e304363ab40ad82350b4e36446b041e39b1e226c6c441e183de07b408681e306b607820f1c1e3019711ac27f80ca83e3073c221807c81bf06ec06f41ed83da03b40c841ed83d2076a05ec011017907ae0248273028907a674e80c483cf040c6ce412f8886073c09741e582f204da0f1cd8b1b7e2e7a0f0cb191b16362411a853c83b7076c22181df8092007a0edc25103b60d5c1ac8ba503de36fc6ce41db9af6076c0f78dbf1afd076e1ad8b9a83b3086488b4133846a04ca07fc1cf01fd074e0c6903883a330fc06241bd843603720cbc2750239065603185ce832711dc01d418f845a00da0b6cdb71b8a05b41168f351c8906366e280868303086413a817f80c641ca0bec391179d053e03185b08297000c2f54145839e04a2000c001048d04fe00081fa827b00040f0413b80023e7209cc001027d04de00081e2826b00046ea4133800242ea097c0011ddd01de0008076800f001c227412d80020ce2095c0010ae504a60008e16824f00048724123800214fa08fc0011dc504760008dc2823300047c8411580023ac2088c00120ed)) (q (ReplayFast.packedGroup 6 0x324c6838277088236cc6704027804e0206040802f012e04a40f8801d16ea04ac59d41299a222dfc67d82b117e1025e6838cef16e609d404b4081805e042c683801d16e5009e0408359056a03b40178d0719c204a413a81cf004e00940a28aec804f33f46778c4f18922f941c88d0704ea2924013853b19fe3e141b2822d0422071c27b8169042d04ae1c890ab025502062a98080825333841dc8c74810300bc0be835919c209d40e7812900860204576417d86b2341a01ec09f004a0eec098803c8247088c1ce8ad481771404738403580b60dbc1ae402f8176048c01780bb006a063c05d812302fa035c0c6c02119c505f601a80bb03a2063484e4123817600d415a817d013e0af4091847b050d048e04e809f033609d40ef8255024632720cdcc551a46327c11b804904e60a3a0bec0bb006a05f40c7ccf501ae342a0bec03501760ad40be81df01ae344412a83b919c505f601a817d031b07ac66f417d806a02ec67882b50b424272091c3b103ad02ee0be8251017605f415a801f00920fa464c40cb8646021c6e283171e9e40a205dc17d019606340f480bb004a063a05dc3e7049209d405d812308f60a12091c3e7049202ec2218285003e00ac0628123009208b42fa850d1466066c26342858886077c64e40bb8886143c05d84e71866033c32f424994aa327c1918049062907a61f4817c8197032c012817d07d207a2065c18d019605f20bdc1cf1bf5038e64780e316dd032e1f383e90886032c13a80550092323c5198bcf039e14ec0bd80391bf608b464b8c9b193a11dc26985308197110c67680cb193d063601a817d00aa01241f48c9082fb06340be802515e2010c673802112060ad4051418d82fa0634012828515dd06360c6817d006a0924221805500860a6c1d68025198e2ada14dc0250585092662383ad004a2bac0218ec283a3337c1dc802119f506360c6817d004a01bc577418f831e074211fc04700862a7a0c6c18d02fa00940f4c055031f0124165418d831a05f40128055008e010c54f8ab707220fb457b8275058a2ba20c6c03502fa009411f417d82fa063464c804919ce008415a801e831b05f4527803519ea40e46e283ed056a021a0bec18d006a05f464a8049014e16fc8578ce282fb063c0be8c87146505f6221817d07520eac0f48049191e327401081cf193e2f3c13a817b007214ec64b8c9b045a161a0bec323062e02e42f980491c1205f41bd418f9922012474e85c3215e337a0c6c035031e063211fc443027a2baa0c6c23f031a338c6258021077234420c6c3ed031a295452283b9144d06362218323031a0acc5de418d8646063481a423f888633c42d08c46842f0efc762418f806a063c1f681f1042e0c8c81c83150bda011c6ed8b7520762cea10bca55003a280a104c323056507c667d801d16e1063e01a81f1065e0fb422182090492110c7c182c1075208fc0c78ec484130cbc6788cdf19ee2f8c67d8f83039e087413a83a9053608220f8c34f07da04c422181f119e2292c6888ce30abe0c8c13a81cf1a1238a46fd822d1a1e033403388750ab507c61f682170582285c52281f107220b160e7853b1f06084e11682128583110c0e9421799be33ec0e78023042d09265258d0d00722f9a10bc217063233e210bccf1075633e20f8c27507da2952096c2c1011104860428b3a81cb09dc0964035806a04846738021056a0394704907f15e200547098f2107160df46854121824200d41418ce3028e0aec5744121806a008409080230506348c7108d108243073c22180350046051c13a853b023a08d40218af4806b048401a8ce6832b09d40424121824233a45f0825d03e233b41f68c8f0092065483841f184ea08342e485cf1b8a382c03180ad0092338c1f48c8e828b010c0a24121839e0084221812100b6051c23182c915ed048616281cf088609d410b8121007611ec0a381f1049204a4165c04315a9085e010805b07c6085a162c1cf0042110c690827507720b14165807719350b2e04d81290086020457942c988b218c408a403597d600d401082b51a3a0b1e88c80a2850b0afc062412182422fbc44d8bce8243073c090821d050a3272162cbbd010a3142161c13d158d07c60f88c9485832a7c15fc043187d0af68458c988577010c12b428387b60a0a15cc44519d90ade1298540856b11142218d1c84cb0c9476541f1809209920bdc08b03e216fc0bd8fc714650ace1c89028856302fc862411b839e08d408d42af839a065a156c1cd0b950a9e0dd81b085473b6410640cb8196022a150c39118010a7e10c8c1c835f06bc74f429b845a3b1214cc13d0527110c22283571ae509c67cf80a280fb05ec03e42698436352a12ec269043209c208dcf4102e23d2c2d685af0b7e378c12e811b0415075e2878292812f025c2a581d6852f1114031825e832f11140cb4295888a007a148c23300550a3e0ca820e81f7380471780fa8517136c21d4281813a002a13cc5d120e1049e139812680bb111402e401d84ea0072138c21d19d109a65f0821b17f9099613c811c84c309d40a240fd846a00aa048c0630b62170c04840c38186098407e426383da3d44130c2110b1503c60788eeb026d097e2e785c304ea06c4106811b836a046a0e4c3330391095612a90a284bb110c703415182a2008212cc4431981093e1c9858e80d7) (ReplayFast.packedGroup 6 0xd640878a9915562abc10e81cf00350316031801f0b62173c062814b165d043e1ac810d155903360f78357008603340318003003e16c42e780c50296431461440cd86ae09ac031801f0b62173c062814b1b39030603e80790182033458c8443039e01dc1f68ada819b0f9c58a80cd008e043a060c07d00f2010c06080cd80061834086903706f90306021806304a207bc2e78c0f1afe08d476f8251021a35f203ec079018201f40668359036103361ab826b019a2ca479f8b30819b11147d480e704d60d64553407d85fa2c7c222827501ce2a9408e8b19039e0ee403b807d0b9614ec5668adb162e37ec002822d1d8a04c41f48b1d0752033458a8c7b10ea365c58d411d81ce043e1ad8aa4818301e40604073877601ca060c043018209ac1ab810f000604f486285fc821f0d5c88e813c8183010c060811500c636dc2e78007003e11140a58d928183010c1478043000642e414a8c1480f303041288078818301e4060810f07d227ac081800713f9043e0608079008641fc222800700c62a5c2d885cf0295030603c820303a60fa42228ae7020602e60038b3480f302e403c80d7018227d402180b5029d030603c80d7021e02e603c80d701722ca455f8445023902e606b82fd00860a1483f407980f202e406089f50086000c0a7c0630b9e16c405181ef1506052e11a8df3034a05ba060c0b900f2052c221814f03fa0c7c19081c513f227dc0f780c1021a27f40b889fb046a08746fb414f93ce010c0f781011445052e05c8079047e0e4483f8efd022707bc4fe40b980f202e4087c10f0886080c59181ef164e05ac1ad8aa6821f41fc189818e817301e4089832303fa043c0f78ac3075608d442c80b8821f0c8c0fe8043016a02e42f583ab1f2e0c0c1c5810e822701e419182b3029e194402483ed1569043e0f7811280f301e417e810f088a2ca40218284821f01e4087811d82962a144fa827501ce010c505811d039e0d6c53f414b807241fc5948b2504ea008c5938df3042e1722087d07f157d01e603c8209088a043c0a5821d088a07f41918a43152a040c0118a9682972f7c5128ac50082040c1918c310296008c617420980f208a4627820920fe27fc4f5821313d108a6627907f156a2b1455982138092020c052407980f21114114839103fa410419180b513fd01e60e9823f0722313c83f89ff13d209d4073807913ca084c337423fa0fe279a10bcdc52071043e2228217021e27fc5218273008605fa10bcbdf158a085c2334239809205fa114c445158a2894101c04300d9071605a90b883632a640738ac4832f11ec7b7418f93ea074c58a418d804635e2053c0a5014e09d469f414f80861942096cfb5026d048e0128a7281f731ac63780fb16a104860238043153504260238043154503a65d78c850afa3342068cd6714622e4205ac04312050246021809080e711cc05a40718136042202fc26b00e1017604e80d0804f009c5b78021004e017c02e819316e9017e0138b7f16f6111413a812080bb009c5b78021004e017c5b880d700ba2dcc5bf844500e608fc01281d3140501ce013844500ba3e345b9405f804e2dbc010802716fe111402e8b73028e04b202ec027062608a2013c05d00be3384013835719cd017e010805d00be0d5c073818e80bf039c683405d80be0434039805d19d901ce0108073008e053c1578d2280e7008c02fc07301d2017c0c640e981d2048c7108cea824707bc03940e9804201ce02f80e90246065c66f807319d9065e091802f008e039c67d8d210006053c2f58d231fba345c064803a8247017c12080e999c6039c68840c9815211ac18a831f01d22d2c0e284b311bd022e23580c119b6032202fc3e700be09ac6838ce10406001c682405f87ce017c0a38283000e0fa40918c3f0b9e022c0a78ce917c241c4647408b81163272099c46b00b5022e6918d1f047209fa02fc26b03a2001c135805f19c2341404580211a0d022e135820319c1017e12882a70326017c2228ced1a46348411a8a310b5e378c76f8bf080bf011c099808b1c7616fc2358ced04ea065c0d881c5036a237c225850d00bd0a9e153844519da33ec6918d17039a08d41908e28854f09ac04485f50266176c7654133808e073409981971a450a6e14a8da4851f0a546c04287803e025e221809684a70cfc1b78d9e8493110c2228cd6801311241b78008848b08640fa42278092089a047c25300220c340048249048a023a056c5f51c1602b2142c4451ad201b45424241817e090213cc445152109de22282768297052c7cb41c7838e1882094c445025108a601382288107160c6f1808284ef04a40dd85ba8303011c0c041f1888a0b1a0edc1db01ae300a07bc1f104fd020e704827706fe083c04180f68493094c2808008844702fc6c842179bc64072102c26b18290426098810883e3378c222809883d7110c2228dac83d309e430641df840a05020ebd09318d9074601780271a01071e1c58fc08337009c67a418f804e34720bec275088a038a094c275025105a6222813c828b010c00140e38086038a095d0751c19021e04c8e09010e3714056412980860a9a071c1bb04e1025e2228d72810300ac60e402788a60204013802107da038a040c359005e009c0108ce0804f00bc013826b19c2341c22081cf00ee0fa4649402781020d640178cfd004e)))) (q (q (ReplayFast.packedGroup 6 0x3c45c7805918ce01740da80712002014c13e821102c63f9408b407184f601e202ec00f030a05840b2818301b24004152807080a72c24021805918ce03c47978eaf171e09bc136404b805a006c02e8053014e012c1f38059001e02e40248090817302940318de30b62052c0f78b2b158602ec593404b814e00b400d84c90422110c0078059016a012c060800a816b09cc11c40a780a60174016801b016a0f9c00780a6816b006c02583e7048606d426482111d5e003c005809101ae08cc5918df9117d024600580d715ba02c4567404b8096006a029c05d005a006c05c82510086003c04880b500a6034c6ca40c181ae30f205ac043014a378c00780630b623cf405480b504e605fc108816302e204dc0b6835b16922ea45d780bb864207f205ad07f008602946f1800f00c616c479e835b016a0834105826f034a08b4383817101760304061832103fa0fb45ee40c3838a308a060c3ed199902ee0b0800f08f2146427a84c101763fea05ac211025a010c0528de300c616c479e80b50bee01641088c8b02c6083c0b8822d01a602a40b680e88173010c0528de30036003c03185b11e7a02442648211041a09cc00d800f00b200b402581ef0c32002a02ec01b001e017402c8acd00160a0406b8b1480bb00b4128801b00ba00b2042c0d7187101e6154807080bb010c03185b1014a378c007805900ba09cc00f814b03de180c005405d808602946f18df3001e002c0f780d71afd012e26481890286012a016c01b001e00b403c805d1626111405980f515b1017603c802d0036003c060808501860294031805d1bc616c46458df30171030e02480b315cd01765628059014a047c0f68ad30ade08b402e8b34810b006c0078445010a0134024855f01662b7a042c01b001e09d412c804d009202140598ae08183003c58f80b303220a5203cc02d003601e4021800f018202940318de30b623cf40038d788183010c007804c80f3006c007804300f2013405280631bc616c479e80c101a6001c6d440c18036003c021804d0122065c6d780858ffe012a03cc01b001e01640b4828118f100b600d800f005a01e4589844504ea09641568b0d01070d6c5514079805a006c0078079010a111404180a780a6157c590408580a62ca2041c01b099208440f840798036003c0298b14805b00b4021801b001e01e44818063009a18342d885cf1ad2303479e8d79004642946bb407980860a546b1402d8036003c048801b001e00b4029c0d70015013622280a6805b006c016805300960132029c043052a360460e8d991b4602d42f585b2809b17f483f8d7a805b00b402180230535012e007818909923f8411282671b7900b6021800f0095006e02683e7009a01e400d802d010627d402989f306b2021402389e480a7014c08940838086020c042c01706ae07bc1ac810f088603c408d8a128107010c04180c300a60fb4042827302fe08440608e99029a0662061c3ed1472040c0ba408583de2902041c043022a36dc13181e6805b27c4534802d008604540318db70b9e3cf4041402d93e2010c002808514ce0d5c0f78a6d14de110c0e780ff02d6226c5158a07146e27c40218131005a29bc11a862704de400417082e9047a3812042c043120607dc041c1ef14dd013600d8079009a020c00b80c313ce27fc22282751e4202144fd40c38086030c08a8db704c6001c54b40c380860a5a041c0790036013404180cd00860d5c14a80171522110c07883591429020e0268017010627cc4ff89f504ea014c12c89fd13f2008c0a74083809a010c06180831206018c30685b104c603245128a85152e4294068c02315290326222825e8107010c00b8a1d14f628b4222827504be16140588e0d147101364f88a71008609d402680630b9e37cc0038a6e809b27c40218a7104ea03e45158a1b088a0324533804d016206bc51b404d94d229c40738a0713e2010c13a80f914561114002835714da073c31381b3046a17045378083077a013451b40c9808609d407c8a2b01ce281c481806301ca17dc2e78a371da615f203cc0790036042c1ab826b06b2042401480630b6205bc11a813d03de2e5c0688e471621031602180c5162501e603c80c9003605541f3801703630c4472783a2831f011c113415582aa0fb45e9810303e505561f68155043a063c0cac04900862b620c7c17f03da09cc0f78cba82ab32e40818154829f005c08e40c9820e032208ec133061a094c18840c980f2006c064804316262aec58784450329032603c801b050e000c2fb80c9003e11146b182651ad9032601d835b029e039c08e80c91ac5053e5cc8b3f172a09d410e817e80f3195400d8079020e04f614c8b1301ce085208ec0e702d635e2062cacb07722c32060c017029101e6086807880fb301c6af81e1196d01e600d8079020e2c4c13a80e71546008c5888dfb039e0d6c58640798326010c00d8295003e018c2d885cf029601e40118d7904ae369203cc0231b25006e03e801b00f203040f7811d13fa05ac062411d86ae0d6409e8443021f2a3c0b58a0e818327cc021801f088605d453a816b06b6282203ec079003601f406080cd93fe039c062c35913c9030602180c1052a2892060c26b06ae010c0608391052a2a44221805081832a141308a7e80fb29ec0b489f2803701f4060835703de0334062804706ae) (q (ReplayFast.packedGroup 6 0xc240108451063e05dc0da8fcb0b3d01f614081488097012c540803a80d3110c6544067821a06c2025c04b03fe1124277803a80970f9c00780650096051c033806906ae043403e8ca5017634ca03ec065001601f46508cab208e328a03ec0491cfe204a034c3e7028e0194007844317122fec6548d2b1e163502033c00f07ce0d6c1ac8443028e2fec6958d411a6e0e4403f404b80ce041c00780650886012c1ab8ca91a5635040419041018e0d645c4404b8caa019408381ef074a003c73f84e100d2012c820807f0ba2328c03e907117e901a60ca8d2500d2349a025cca517ee350c0258f7880cf070c14e82ab05d20b84005801903160f8425b800f00ca0104045835700120f8408681ef0392019a045c027036a002c06e80630b4a055c75b808b015207bc29184f508ea0a2c237835c8153002c00c84430209022e007808b021a09a2032c3ed00ca029c1ad802706ae0fa4005844500d6351c5c68d3d008e01b412b8d3080d7002c0bb8445027601aa053c3ed0042002c03282b5027605742e2408d80da002a03fc24700150196032801300160d6c1f683570036041c22280531a6201b469e4069820234ba032c0130036041c01083e7088634ac6a0808316020514820404f888a34c2019c4451a8d008622184451aa5003e00d80208017002c00d8021001e00cc027819303d5013e0058033001e11141ad800703262ee40b58db0801f00cc22284430016006c027800f00ca033468e4065888a110c0328069176e447410f80db16620034059808d0b1901a6023826b0b8a30fc2d88ef9045a09347618125075202dc766818680cb01a422285a906b62ec40e680470152157410d80db01ba2cb40da800d00fe0192007c4450016006c0078a55018601a610d8068809f11fc01984450016006c027800f14aa289409980b1043e2a340d08134809f111415b801b19f60fa406a8cbc80671114005801b014e00cc0628cfb009e009a062c033088a110c06985fd1ae60314085804704ae1712069c44500660d5c1ad80d3028e3a047138053063e03645d880df1561036603185b1088a07347c383150149034e22283571ad2358c710818d1aee093c60640c59ae6013c5db403385fa1114221801b00660ad40168025166204fc88e4033888a006c06680c50066035c06940338036111406680c50066034e14f8068806700cc10c806880670d5c2228c1500d2072c0128023158a30c40218235075600cc05440cd86b6009a062c445018a035c6cc81a102723072062c445004a031459681a102722b12062c0df027e3092053c4450016006c0078a55150a029c061c0b1026e0d6c50a40a7888a006c52a835714f601a410d8a950046029c54b406982b201a201fc19f02b500461ab814e801f110c13c400b888a002c0078011007e0fb41288ca4807f0a346a34011801e11140058011007e299405e8d30807f003c01f83ed146901761f68ca2807f002c007801107da02f46504011888a004406b8025088a0174583804306ae34f401f81010183008c6ac403f888a00fc047c35b17190176086835b007e0fb45af403f85fa0de405f8e7f20810046532810d06b629841118a04801f003c008800b088a0794600810d007e0de4730904106b6416c59e403f86ae2fd2008c00b001e0d5c222803f021a008c5328d311a7a3564008805c807f002c007803f1a5a0d5c69284451a6207bc6978bf303d2223a01fc00b06ae00fc0478d38807f002c1ad800f028e02f44f7803f1409023e1ab844514b234f40088e8103de0c4469a8d3b0716132c13982a3043a2fd2007c00b088a003c0478d4706b602ee5c2810d1a862fdc7bb85cf20e1023e1f384450326355c05a821d1801003e1ab84451a7a0944699400b8176110c2228d53018235040478d2b01ae020c012800b1602003c5fd8ce7037641042d3908102b631dc6a7408f888603042228d531d423a04047408387160e3c04140c1888611141f38d528177110c52f40b98a3e237a058c17902ee2a3201fc03f04ad02ae00d8cef02a2358a053c23503ee216400140a5803633fc0a88d868123068414a4055828e2b24021809106ae015462f409198b20f9c0a38ac90086095c62d40838c42353a03ecd390c4234f2020c04116be00fc56b40418082088203cc04700922db200dc013003501ae09b8ba280630874018403987b612da018c395012a03840189029007215b4190806b01550176118830c80a7011c776404b8092010c56e402d812e035c2fe401b820e006c016805303de012c1ab805900f201f42218b0d180e32dc02e8d7080fb07bc007805900f20d5c078807106b207ea03cc357001e02c41ac80fa80a7006c016804b0526003c0788053016208ec10a80b1052601c474f858506b2383459f407186b22d82029c357018a016414a8c708097006c016800f00be002a016c01b001e012c0388443005a2c3402c8c6b016201f2016c02d0096014c0f78b1102d6020a029c07100b2014c016804b0036003c02180a500c6378c2d8814b03de302c03c81e1197501e60768141001501c600d800f01ea014c016804b003601c483f8b0d039e2b6400783e7016206ac58540718096006c038800f01e2020a038d07f00a700b402580530886357c0f78d6102d60d6c5c7405d84e604ac7954053809600b400d800f00a603d46584053801e) (ReplayFast.packedGroup 6 0x15c0a38d30810b051c698802500ea2992012c0030049015e1358d4700ae09ac1508d4680bf006c2dc400380be000c040c35900b9001603781f08007017c001800501ae0262001c0031f9a0012038c3ed19410016002805f80b2000a026ca93050629ba002c005009a09ac02f8067819a074202fc0670026027c044404d800a027c0268bd1043207c4835404d809200840028273009209ac0d38bf4800b001402680030466003c040400580060134119808f00060014026800f00e1013600180af01420fb40028ce317ee086402f4005800602bc050801b000a0fb46a3804d008606fc57e407185223442025cf990095017e0f88d468007023404e80710aa6025c00d80030136309a001c0710006005c5dd4003812e006c2a98071011a0274042825500be33f401d80031a1a11cc0754085843202d402f8219010a05cc010409ba12e42840a8821901ee35a204bc08d013a01c484a809b194a025c1178ce2812f023404e80710136019c65240718aa6023404d80d7012e028c02d80708147023406b80a3012e0d5c04d800f0476006c0cd80650ba2083410c80f3180d028e06b80a319be023404d80671941028e04680d717e6026c1178ca0812f025c06b808d0136028c05380d7012e028c0548553009207e45f940a9812e02a4059c02701630d6c01740a9812e028c06b808d0136019c053c5531941028e2a9801b01ae023404d801717a632440a88219003e08ec10681d70b9e008c0ef409781ae025c00d80998aa6349204bc0d7012e023404e80990aa6076a04cc2730092035c2a981a719dd025e046809b0aa632c204ac18b0a6e0b9405c408d8aa60232047c219006d02360468bc118ae006c6238219001e07c4638408d802e0234047809f04a2310a047c0d71906003c047408d802e035c04682550036023e61a809f18b5023606b8bbb011708640f84067800a019a044c07d0015021e00b8ca081070b8c17781d5017101fe02483e9194501f60218ad680df08645fa403180ca02fc1ad802c801b0174006835b1a9d003600b806f1a5a32ac018807d1a8609ac69c807514c20034059407d80de0de473f803480df051c018c06f1605000e001803080f3000c13840778006038a03ac00303a501b600180ca8003000c000406b800601da034c00303b9019e00180f4806f000c01b406180060182020c003013100ce00181ac802b000c03a400987ce0f6c1418015084e00cc004850b05d60aac407844c8067000c1f4814706b6010200ac015050600e4019401580060fa415b828304d6114c099811d194e0054044811115fe04cc580401f8006018404a801f1bda067473340658006028a02ec02d00b7011c0054057800625da02ac193002100fe0018fb2805b00b401f4051872200d2016c003005a2e140858087170500fe01f8b80809f010c00540418082007a025c003012901160018088807f00b45c28b3d0722000c0168051170900d600180508067042c01a40119716000c00d802700222ee480682c6805b0fa4001826b1706022401680270026010461f402d800609445c6803b08ee2e2c10d80a30ba209fc1f48b5e8043000c7c640178092002a008c01b02a2009a005c01f0007015c001804b0022002c0228107007e01b41f6804e8023015c0258003008a00b40058019088a005c010805b1a7a31941398c3f0b9e3d346ac8023000e355c00880331cf2013a00bc0570096000c022802d00aa01140f7801700ca018c651805d1a75005e00b83e700cd01960228c3f0b9e02346508dd91a5d01560058c5900aa01b462b405d84e603ba025c003008a00b41ab80210c0a012c034844318be049c6a8404b86ae029a001c04500060d5c01083ed008a000c1ab8069008a000c1ab844319ce09cc0d38bfa80070114016800318b2338403185cf007e328c13980d51e9a34e40118d3a807f01142228d3d01da0172001c003007e016c022802d088a012c632405b808a1114657403f808a0fb46478c3f0b4a0434655821b007e0462001c00b008a00b402d8c45088a09cc63281190006015463085eb038e315a02dc04500b609cc15c804500c6173c08c8f4d088a03046ab405b84e60114086825d02fd015e02b8047009201141f6806906b62d7a02bc04500421114023808e809701141f48fcd0065011602d805702a2012c2228c15008a015a02dc00b00ae05dc0a8835706b204dc7fa404b8096015e02c801b005a11140078c54809700b400581510096061c1ab813b0b55012e6fa800a808b04ec005402d805a0d6c016828d005a012c03283ef069a0ffc022840100b50116022804b00ae013a02dc357089211ac26b405780ae009c025802d06ae01aa02bc0450096006c083804e808b00b4022804b00ca0d6c1ab805b0026009c02b844500f1015e035805680b700b41ad806500960d5c022818f00ae006c035802680af00cc0f1844518010116146802d8096016c2e2826b0bfa0194124810b012e00b4005807d1fea01140018d9103d600641f783ff080218241d4805710ea3c6c251405b80fa012c032831300fe025c1ae836f082e096c02d839b07dd01fe005804b00ca40e42fb8443088a033c66b407d8072012c03e809700ca002c1ac83ef0b8a100410085a508a206d4010800b00363c1415a407d80960194005810702160d3c15a85c500fa15041f783ff0802))) (q (q (ReplayFast.packedGroup 5 0x1bc816403d84d60944008803b00b23f0c1c5803d014a00941028a7b043240b201ec01104d6039c0488039173900ee57d8b1f01222c5a003c007002209ac01d8251007a010e6708d0701fa341201ec26b04a2004401e8d3d02fa2bea01ec01104a209ac0278b1f01fa2c7201dc039032600f40038019004e09ac0088251008600ec032404388d6020c04a828a807b0044135805b004a282201dc0bf005a04bc5cf4011802200e4013801d803600e402e4011803a004401d803d007f019401f8e2f03ea068c0af403d801209441f4823a80770054030803d04a200ec00384771b6100f613a80e700c20d6c02a401d8022007404880110012007412880390b52016c5cc401d803a00e4128803d00b62ec201ec03904ea01840738054802300241288057002200a61a381f0802309d4030800d08ee01b403281f10a96086409480291571002605e803d00720024141826b00b6004400f8b40801300e401e800900b6023a01ec26b0012006c033403786b60742014c025143100860d0800a803b0074014801b005e00840328017000205cc717854b048a054c01b81cf117e081c019403787d22f62014c029005e010c0054029803a01d40148045004a018c02483e900f900a621388f711f60f7403285d10b4e056c0258037041a06e40db824b0b69007603f802f003a00a4006828307d2021a014c21b03e2026200ec08d00fe00bc00e8283028e00a413a801700c201dc1f48ae28053054404983e90052035483e8b32805305445218ae700f6335a00ec07f005e054400e8d73039e01ac1f48cbc803b01fc02c801d011a00bc0a88275002e018403b802900e632e401e8b0e805309d4030813b14da05ec026401d811a01fc017801d00b6023c503802900be00040e0408f82a20a0c008900d003e04ec0f88a24803b00240168d2b003a0262046c025017a00841f4819480ff006c03f80438086012400983e915ad01fe03c83e700360a5c02b40798036004c0278af880b3016403c807f011a02640038045005608dc15f8b04811b0094009808d07ce015c03f808f005a009c0a3807503022fca047c07f0162023403f800907ce015c02080751bc607645f9408d80260f9c02b8275148a28640d3804907d228d203fc26b00fe002a02cc05900f300e403c80270036017203cc0790072023a03cc039011a00e414181470242018c04b8275019201e40bf80270376086c56840978072016c04b409d82ee026e000800a8133094402b409784a22d6a047c03f008e05cc10c8b36811b016c5a84089846a023a011c02314f102160128b048007000c091406d800601b202bc057009e2c1a02bc0851a7a) (ReplayFast.packedGroup 4 0x15c03a8e2103de001a006c003002a0074010806503ea086c0068211002e016c0168019008a382c2fa85d104ea00ac1168bd1004615f45df4023800617bc81a8fed1e9a2fe4191838b209a001a010c02900ae005c038401d800600540a3801d05762ae200ec01f001a043402b8275045602b42e74015802a051c0028bf7000a349c00cc219035100560028011809e2bf2001c003009e0042001c0050006051c019401195f6000e0018011000a006c67e8041009e3824576814719de18a45f24011813a003c53d827500c229dc00a802280070084008800f0036006401b8cff0006007201bc00f003600dc0488066806f006c68380df004a00ea008c011017a3492008c005002234ca010c02100ba008400d80271d0200e40328245006d00e605580e7171d00de02d8b40804300147408021006734cc0088d248043006c012800f006e00760278b1f01162af2003c04f000d00460288bf48013059c0194007810a298a002c01d00220024128826b000e00146b18d5d19de02446924005800e0044128826b0072010c01080051a79008601e8021014900f613a8091002a361201cc007007a00e4013403d80220944135803d009605f4052817907d20a24034404b84d634f40378276807b004402c8fc307160944135803b007a34d4135802514b2)) (q (ReplayFast.packedGroup 3 0x1c0078049002600442818cdc8027000c003821902e6011c02981471731004600180890009003e00780250006001404d80098006001402780650a9617440058011007e05cc004820e8023001c00180bd1626076455d400f800a000c003800b001e00040088177003e2892008c003000a001c000817701a1003e00180050016003613a8065000207c4015854b0013054c0044007801e001600380038022000c0068107000900460598011003600c2008c005020e00ba002c01500f2005400b80050036004c0084017806a00541c880130036013c55c4015804e0d64033400d86b2009a003c0810006005400e8021001a) (ReplayFast.packedGroup 1 0xb000600140068003000a001c00080250011001e0018005000e003c0de8a24801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24836 : (runProg 6 (evenMask 217) (s24836,get4 s24836 0) p24836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h50 h51 h57 h67 h69 h74 h83 h85 h89 h101 h102 h108 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u103 := (R (R (R u101 (R (R Z1920 u69 69) u97 97) 101) u102 102) u117 117)
  have u109 := (R (R (R u101 (R (R Z1922 u69 69) u97 97) 101) u102 102) u117 117)
  have u39 := (R u103 Z1977 103)
  have u45 := (R u109 Z2295 109)
  have u111 := (R u112 (R u109 (R u103 Z2429 103) 109) 112)
  have good : Claims4 f s24836 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4761,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1244 96),Z6733,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u109 Z2377 109) 112),(R (R Z7226 u74 74) u83 83),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,Z3677⟩,⟨⟨Z354,Z5046,Z354,Z354⟩,⟨(R (R Z1514 u85 85) u89 89),Z6866,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2958,Z7381,Z2958,Z2958⟩,Z3931⟩,⟨⟨(R u109 Z651 109),Z6006,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6967 u83 83),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u118 Z3189 118),Z7535,(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4202⟩,⟨⟨Z1015,Z6287,Z1015,Z1015⟩,⟨(R u109 Z2110 109),(R Z7097 u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3445,Z7781,Z3445,Z3445⟩,(R Z4434 u102 102)⟩⟩,⟨⟨⟨Z161,Z4831,Z161,Z161⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6761 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z7280 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3763⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5158 u102 102),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1549 96),(R Z6888 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2997 u114 114),(R Z7413 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4022⟩,⟨⟨Z721,Z6066,Z721,Z721⟩,⟨Z1821,Z7016,Z1821,Z1821⟩,⟨(R Z3261 u111 111),Z7565,(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4259⟩,⟨⟨(R u21 Z1052 21),Z6373,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R Z2184 u74 74) u108 108),Z7142,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3491,Z7830,Z3491,Z3491⟩,Z4514⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4922,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6791,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u49 Z2692 49),Z7305,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3832⟩,⟨⟨Z542,Z5255,Z542,Z542⟩,⟨(R u32 Z1581 32),(R Z6914 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z3047 u115 115),Z7457,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4082⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6154,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1942,(R Z7044 u74 74),Z1942,Z1942⟩,⟨Z3323,(R Z7614 u83 83),Z3323,Z3323⟩,Z4326⟩,⟨⟨(R u118 Z1141 118),Z6543,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7178 u74 74),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3522,Z4582⟩⟩,⟨⟨⟨Z287,Z4984,Z287,Z287⟩,⟨(R u96 Z1446 96),(R Z6815 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7329 u83 83),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3874⟩,⟨⟨Z591,(R Z5618 u102 102),Z591,Z591⟩,⟨(R u96 Z1643 96),Z6942,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3105,(R Z7492 u83 83),Z3105,Z3105⟩,Z4138⟩,⟨⟨(R Z932 u114 114),(R Z6226 u74 74),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u48 Z2041 48),Z7072,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3388,Z7739,Z3388,Z3388⟩,(R Z4386 u102 102)⟩,⟨⟨Z1201,Z6706,Z1201,Z1201⟩,⟨(R u109 (R u101 Z2329 101) 109),(R (R Z7202 u74 74) u83 83),(R u109 (R u101 Z2329 101) 109),(R u109 (R u101 Z2329 101) 109)⟩,Z3620,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4770,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z6739,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2390 112),(R Z7254 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3703⟩,⟨⟨Z378,Z5066,Z378,Z378⟩,⟨(R (R Z1518 u85 85) u89 89),Z6871,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7393,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3982⟩,⟨⟨(R Z665 u69 69),Z6026,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u114 114),Z6992,(R (R (R Z1759 u97 97) u102 102) u114 114),(R (R (R Z1759 u97 97) u102 102) u114 114)⟩,⟨(R u118 Z3201 118),Z7546,(R u118 Z3201 118),(R u118 Z3201 118)⟩,(R Z4218 u102 102)⟩,⟨⟨Z1031,Z6310,Z1031,Z1031⟩,⟨(R Z2133 u97 97),(R Z7103 u83 83),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3452,Z7791,Z3452,Z3452⟩,Z4458⟩⟩,⟨⟨⟨Z180,Z4862,Z180,Z180⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6766 u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2645,(R Z7288 u74 74),Z2645,Z2645⟩,Z3771⟩,⟨⟨Z478,Z5198,Z478,Z478⟩,⟨(R u96 Z1559 96),Z6895,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z3006,(R Z7419 u83 83),Z3006,Z3006⟩,Z4042⟩,⟨⟨Z739,Z6078,Z739,Z739⟩,⟨Z1840,Z7021,Z1840,Z1840⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7591 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4274⟩,⟨⟨(R u21 Z1062 21),Z6390,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2189,Z7156,Z2189,Z2189⟩,⟨Z3498,Z7842,Z3498,Z3498⟩,Z4527⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z4928 u102 102),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1414 32),Z6797,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),Z7311,(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118)⟩,Z3854⟩,⟨⟨Z550,Z5302,Z550,Z550⟩,⟨(R u96 Z1601 96),(R Z6919 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z3052,Z7470,Z3052,Z3052⟩,Z4098⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6177 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1950 u54 54),(R Z7051 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3327,(R Z7619 u83 83),Z3327,Z3327⟩,Z4342⟩,⟨⟨(R u21 Z1151 21),Z6574,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2247 48),(R Z7185 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3555,(R Z4610 u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4999,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u96 Z1456 96),Z6841,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2866 u54 54),Z7355,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3878⟩,⟨⟨(R Z616 u108 108),(R Z5887 u74 74),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1648 96),(R Z6946 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3132,(R Z7498 u83 83),Z3132,Z3132⟩,Z4150⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6238,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2048 48),Z7079,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3395,Z7753,Z3395,Z3395⟩,Z4398⟩,⟨⟨(R u32 Z1212 32),Z6715,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u109 (R u101 Z2339 101) 109),(R Z7209 u74 74),(R u109 (R u101 Z2339 101) 109),(R u109 (R u101 Z2339 101) 109)⟩,Z3639,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4775 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z6745,Z1307,Z1307⟩,⟨(R u48 Z2456 48),(R Z7262 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3719⟩,⟨⟨Z392,Z5105,Z392,Z392⟩,⟨(R u32 Z1531 32),Z6880,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2982,Z7401,Z2982,Z2982⟩,Z3994⟩,⟨⟨Z694,Z6038,Z694,Z694⟩,⟨(R (R (R Z1763 u97 97) u102 102) u114 114),Z6999,(R (R (R Z1763 u97 97) u102 102) u114 114),(R (R (R Z1763 u97 97) u102 102) u114 114)⟩,⟨Z3233,Z7551,Z3233,Z3233⟩,Z4230⟩,⟨⟨(R Z1039 u83 83),Z6334,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z2145,Z7130,Z2145,Z2145⟩,⟨Z3460,Z7795,Z3460,Z3460⟩,Z4474⟩⟩,⟨⟨⟨Z185,Z4906,Z185,Z185⟩,⟨(R u25 Z1371 25),Z6778,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7292 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3820⟩,⟨⟨Z518,Z5222,Z518,Z518⟩,⟨(R u32 Z1573 32),Z6900,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7444,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4054⟩,⟨⟨Z761,(R Z6102 u74 74),Z761,Z761⟩,⟨Z1848,Z7033,Z1848,Z1848⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7596 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4298⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R Z6414 u83 83),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2209,Z7162,Z2209,Z2209⟩,⟨Z3505,Z7852,Z3505,Z3505⟩,Z4542⟩⟩,⟨⟨⟨Z256,Z4940,Z256,Z256⟩,⟨(R u32 Z1424 32),Z6803,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),Z7317,(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118)⟩,Z3861⟩,⟨⟨(R Z562 u67 67),Z5357,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1606 96),Z6929,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z3078,Z7477,Z3078,Z3078⟩,Z4118⟩,⟨⟨Z883,(R (R Z6184 u74 74) u83 83),Z883,Z883⟩,⟨(R u103 Z2009 103),Z7058,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3337,(R Z7628 u83 83),Z3337,Z3337⟩,Z4366⟩,⟨⟨(R u21 Z1164 21),Z6598,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2254 48),(R (R Z7189 u74 74) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3561,Z4658⟩⟩,⟨⟨⟨Z314,Z5014,Z314,Z314⟩,⟨(R u25 (R u21 Z1477 21) 25),Z6847,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨Z2891,Z7361,Z2891,Z2891⟩,Z3882⟩,⟨⟨Z621,Z5966,Z621,Z621⟩,⟨(R u96 Z1653 96),Z6955,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 Z3141 109),Z7524,(R u109 Z3141 109),(R u109 Z3141 109)⟩,Z4167⟩,⟨⟨Z989,Z6258,Z989,Z989⟩,⟨(R u112 (R u103 Z2065 103) 112),Z7085,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z3418,Z7764,Z3418,Z3418⟩,Z4410⟩,⟨⟨(R u32 Z1221 32),Z6721,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2348,(R Z7214 u74 74),Z2348,Z2348⟩,Z3645,Z4740⟩⟩⟩,⟨⟨⟨⟨Z141,Z4789,Z141,Z141⟩,⟨(R u25 Z1315 25),(R (R Z6751 u74 74) u83 83),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u112 Z2480 112),(R Z7275 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3759⟩,⟨⟨Z405,Z5120,Z405,Z405⟩,⟨(R u32 Z1535 32),(R Z6884 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2991,Z7407,Z2991,Z2991⟩,Z4006⟩,⟨⟨Z707,(R Z6050 u83 83),Z707,Z707⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),Z7005,(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨Z3248,Z7561,Z3248,Z3248⟩,Z4246⟩,⟨⟨(R u21 Z1045 21),(R Z6350 u83 83),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2167,Z7136,Z2167,Z2167⟩,⟨Z3465,Z7822,Z3465,Z3465⟩,Z4498⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z4912 u102 102),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1380,Z6784,Z1380,Z1380⟩,⟨(R (R Z2675 u114 114) u115 115),Z7298,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3825⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5236,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6904 u74 74) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z3035,Z7450,Z3035,Z3035⟩,Z4067⟩,⟨⟨(R Z774 u111 111),(R Z6118 u83 83),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1860,(R Z7038 u74 74),Z1860,Z1860⟩,⟨Z3319,(R Z7602 u83 83),Z3319,Z3319⟩,Z4314⟩,⟨⟨(R u21 Z1100 21),(R Z6446 u83 83),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2230,Z7171,Z2230,Z2230⟩,Z3515,(R Z4554 u102 102)⟩⟩,⟨⟨⟨Z263,Z4967,Z263,Z263⟩,⟨(R u32 Z1432 32),(R Z6809 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2810 u39 39) u51 51),(R Z7323 u83 83),(R (R Z2810 u39 39) u51 51),(R (R Z2810 u39 39) u51 51)⟩,Z3869⟩,⟨⟨Z567,Z5531,Z567,Z567⟩,⟨(R u32 Z1637 32),Z6936,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z3099 u108 108),Z7486,(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z4130⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6210 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u103 (R u101 Z2016 101) 103),Z7066,(R u103 (R u101 Z2016 101) 103),(R u103 (R u101 Z2016 101) 103)⟩,⟨Z3372,(R Z7632 u83 83),Z3372,Z3372⟩,Z4378⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z6650,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2261 48),(R Z7198 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3616,Z4678⟩⟩,⟨⟨⟨(R u103 Z336 103),Z5020,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u21 Z1486 21),Z6854,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u113 Z2930 113),Z7369,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3886⟩,⟨⟨Z645,(R Z5978 u83 83),Z645,Z645⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6961 u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3180 u54 54),Z7529,(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4190⟩,⟨⟨Z993,Z6278,Z993,Z993⟩,⟨Z2083,Z7091,Z2083,Z2083⟩,⟨Z3433,Z7768,Z3433,Z3433⟩,Z4422⟩,⟨⟨(R u96 Z1236 96),Z6727,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2362 48),(R (R Z7221 u74 74) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3654,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4762,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1245 96),Z6734,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u109 Z2378 109) 112),(R Z7248 u74 74),(R u112 (R u109 Z2378 109) 112),(R u112 (R u109 Z2378 109) 112)⟩,Z3697⟩,⟨⟨Z360,Z5058,Z360,Z360⟩,⟨(R Z1515 u89 89),Z6867,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2959,Z7382,Z2959,Z2959⟩,Z3974⟩,⟨⟨(R u109 Z654 109),Z6014,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6968 u83 83),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z3190,Z7536,Z3190,Z3190⟩,Z4206⟩,⟨⟨Z1027,Z6290,Z1027,Z1027⟩,⟨(R u109 Z2116 109),(R Z7098 u83 83),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3446,Z7784,Z3446,Z3446⟩,Z4442⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4839,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1355 u89 89),(R Z6762 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u113 Z2519 113),(R Z7281 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3765⟩,⟨⟨Z471,Z5194,Z471,Z471⟩,⟨(R u96 Z1556 96),Z6891,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2998 u114 114),(R Z7414 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4026⟩,⟨⟨(R Z723 u74 74),Z6074,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1822,Z7018,Z1822,Z1822⟩,⟨(R Z3262 u111 111),Z7566,(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z4262⟩,⟨⟨(R u21 Z1056 21),Z6374,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R Z2185 u74 74) u108 108),Z7144,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3493,Z7831,Z3493,Z3493⟩,(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4923,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1411 u83 83),Z6792,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z7306,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3842⟩,⟨⟨Z544,Z5257,Z544,Z544⟩,⟨(R u32 Z1582 32),(R Z6915 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z3049 u115 115),Z7459,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4083⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6166,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z7046 u74 74),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z3324,(R Z7615 u83 83),Z3324,Z3324⟩,Z4330⟩,⟨⟨(R Z1142 u85 85),Z6558,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7179 u74 74),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3524,Z4586⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z4992,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u96 Z1450 96),(R Z6816 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2840,(R Z7330 u83 83),Z2840,Z2840⟩,Z3875⟩,⟨⟨Z599,Z5694,Z599,Z599⟩,⟨(R u96 Z1644 96),Z6943,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z3127 u57 57),(R Z7494 u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4139⟩,⟨⟨(R Z933 u114 114),(R Z6230 u74 74),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u48 Z2044 48),Z7073,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3392,Z7740,Z3392,Z3392⟩,(R Z4387 u102 102)⟩,⟨⟨(R u32 Z1206 32),Z6710,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u109 (R u101 Z2330 101) 109),(R Z7205 u74 74),(R u109 (R u101 Z2330 101) 109),(R u109 (R u101 Z2330 101) 109)⟩,Z3632,Z4722⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4771,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z6741,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2407 48),(R Z7255 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3704⟩,⟨⟨Z379,Z5067,Z379,Z379⟩,⟨Z1519,Z6872,Z1519,Z1519⟩,⟨(R (R Z2971 u50 50) u57 57),Z7394,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3986⟩,⟨⟨Z676,Z6030,Z676,Z676⟩,⟨(R (R Z1760 u97 97) u102 102),Z6994,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z3207,Z7548,Z3207,Z3207⟩,(R Z4219 u102 102)⟩,⟨⟨(R Z1036 u83 83),Z6314,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2136,(R Z7104 u83 83),Z2136,Z2136⟩,⟨Z3454,Z7792,Z3454,Z3454⟩,Z4462⟩⟩,⟨⟨⟨Z181,(R Z4870 u102 102),Z181,Z181⟩,⟨(R Z1359 u74 74),Z6769,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2646,(R Z7289 u74 74),Z2646,Z2646⟩,Z3773⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5202,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),Z6897,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z3009,(R Z7420 u83 83),Z3009,Z3009⟩,Z4046⟩,⟨⟨Z747,Z6090,Z747,Z747⟩,⟨Z1844,Z7025,Z1844,Z1844⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7593 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,(R Z4278 u102 102)⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6393,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2203,Z7159,Z2203,Z2203⟩,⟨Z3500,Z7849,Z3500,Z3500⟩,Z4530⟩⟩,⟨⟨⟨Z247,Z4930,Z247,Z247⟩,⟨(R u32 Z1418 32),Z6799,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7313,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3858⟩,⟨⟨Z557,Z5342,Z557,Z557⟩,⟨(R u96 Z1603 96),Z6922,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z3054,Z7471,Z3054,Z3054⟩,Z4106⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6178 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u103 (R u101 Z2004 101) 103),(R Z7052 u74 74),(R u103 (R u101 Z2004 101) 103),(R u103 (R u101 Z2004 101) 103)⟩,⟨Z3328,(R Z7620 u83 83),Z3328,Z3328⟩,Z4346⟩,⟨⟨(R u21 Z1159 21),Z6586,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2248 48),(R Z7186 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3557,(R Z4614 u102 102)⟩⟩,⟨⟨⟨Z300,Z5001,Z300,Z300⟩,⟨(R u96 Z1457 96),Z6842,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u118 Z2867 118),Z7358,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3879⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5954,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u96 Z1649 96),Z6949,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u109 Z3134 109),(R Z7499 u83 83),(R u109 Z3134 109),(R u109 Z3134 109)⟩,(R Z4154 u102 102)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6242 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2050 48),Z7080,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3397,Z7757,Z3397,Z3397⟩,Z4399⟩,⟨⟨(R u32 Z1215 32),Z6716,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u109 Z2340 109),(R Z7211 u74 74),(R u109 Z2340 109),(R u109 Z2340 109)⟩,Z3641,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4777,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u25 Z1309 25),Z6746,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u48 Z2462 48),(R Z7263 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3724⟩,⟨⟨Z401,Z5108,Z401,Z401⟩,⟨(R u32 Z1532 32),Z6881,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2984,Z7402,Z2984,Z2984⟩,Z3995⟩,⟨⟨Z695,Z6042,Z695,Z695⟩,⟨Z1765,Z7000,Z1765,Z1765⟩,⟨Z3234,Z7553,Z3234,Z3234⟩,Z4231⟩,⟨⟨(R Z1040 u83 83),Z6338,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2146,Z7133,Z2146,Z2146⟩,⟨Z3462,Z7796,Z3462,Z3462⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨Z187,Z4908,Z187,Z187⟩,⟨(R u25 Z1374 25),Z6779,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2671,Z7293,Z2671,Z2671⟩,Z3821⟩,⟨⟨Z519,Z5223,Z519,Z519⟩,⟨(R u32 Z1574 32),(R Z6901 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z3026,Z7446,Z3026,Z3026⟩,Z4058⟩,⟨⟨Z762,Z6106,Z762,Z762⟩,⟨Z1850,Z7035,Z1850,Z1850⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7598 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4302⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z6422 u83 83),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2211,Z7167,Z2211,Z2211⟩,Z3506,Z4546⟩⟩,⟨⟨⟨Z257,Z4942,Z257,Z257⟩,⟨(R u32 Z1425 32),Z6804,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2787,Z7318,Z2787,Z2787⟩,Z3863⟩,⟨⟨(R Z563 u67 67),Z5375,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1607 96),Z6931,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z3080,Z7478,Z3080,Z3080⟩,Z4122⟩,⟨⟨Z894,(R Z6194 u74 74),Z894,Z894⟩,⟨(R u103 Z2010 103),Z7059,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3339,(R Z7629 u83 83),Z3339,Z3339⟩,Z4370⟩,⟨⟨Z1167,Z6630,Z1167,Z1167⟩,⟨(R u48 Z2255 48),(R Z7192 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3613,Z4662⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),Z5015,(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨(R u25 (R u21 Z1483 21) 25),Z6850,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R u113 Z2921 113),Z7363,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3883⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z5970,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R u96 Z1655 96),Z6956,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u109 Z3147 109),Z7525,(R u109 Z3147 109),(R u109 Z3147 109)⟩,Z4178⟩,⟨⟨Z990,Z6266,Z990,Z990⟩,⟨(R u112 Z2073 112),Z7086,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3420,Z7765,Z3420,Z3420⟩,Z4411⟩,⟨⟨(R u96 Z1229 96),Z6722,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2359 48),(R (R Z7217 u74 74) u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3647,Z4741⟩⟩⟩,⟨⟨⟨⟨Z158,Z4807,Z158,Z158⟩,⟨(R u25 Z1316 25),(R Z6754 u74 74),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2485 112),(R Z7276 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3760⟩,⟨⟨(R u65 Z443 65),Z5128,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1546 96),Z6885,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2993 u114 114),Z7408,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4010⟩,⟨⟨(R Z718 u74 74),Z6061,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u103 Z1796 103),Z7006,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z3252,Z7562,Z3252,Z3252⟩,Z4250⟩,⟨⟨(R u21 Z1046 21),Z6361,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2170,Z7138,Z2170,Z2170⟩,⟨Z3467,Z7827,Z3467,Z3467⟩,Z4502⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4915,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1407 u83 83) u89 89),Z6786,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7301,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3829⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5237,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6907 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z3041,Z7451,Z3041,Z3041⟩,Z4070⟩,⟨⟨(R Z775 u111 111),Z6130,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1865 u108 108),(R Z7039 u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3320,(R Z7603 u83 83),Z3320,Z3320⟩,Z4315⟩,⟨⟨(R u21 Z1101 21),Z6534,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2231,(R Z7173 u74 74),Z2231,Z2231⟩,Z3517,Z4566⟩⟩,⟨⟨⟨Z267,Z4973,Z267,Z267⟩,⟨(R u96 Z1440 96),(R Z6811 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2813 u39 39) u51 51),(R Z7325 u83 83),(R (R Z2813 u39 39) u51 51),(R (R Z2813 u39 39) u51 51)⟩,Z3870⟩,⟨⟨Z568,Z5601,Z568,Z568⟩,⟨(R u32 Z1638 32),Z6937,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z3101 u108 108),Z7487,(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4131⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6221 u74 74),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u103 (R u101 Z2019 101) 103),Z7067,(R u103 (R u101 Z2019 101) 103),(R u103 (R u101 Z2019 101) 103)⟩,⟨Z3375,Z7734,Z3375,Z3375⟩,Z4379⟩,⟨⟨(R Z1198 u85 85),Z6658,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u109 (R u101 Z2326 101) 109),(R Z7199 u74 74),(R u109 (R u101 Z2326 101) 109),(R u109 (R u101 Z2326 101) 109)⟩,Z3617,Z4682⟩⟩,⟨⟨⟨(R u103 Z346 103),(R Z5022 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1502,Z6855,Z1502,Z1502⟩,⟨(R u113 Z2933 113),Z7377,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3919⟩,⟨⟨Z647,(R Z5979 u83 83),Z647,Z647⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6962 u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3181,Z7530,Z3181,Z3181⟩,Z4194⟩,⟨⟨Z999,Z6282,Z999,Z999⟩,⟨(R (R Z2105 u9 9) u45 45),Z7092,(R (R Z2105 u9 9) u45 45),(R (R Z2105 u9 9) u45 45)⟩,⟨Z3434,Z7778,Z3434,Z3434⟩,Z4426⟩,⟨⟨(R u96 Z1238 96),Z6728,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2363 48),(R (R Z7223 u74 74) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3672,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4768,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1247 96),(R Z6735 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2386 112),(R Z7250 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3699⟩,⟨⟨Z375,Z5063,Z375,Z375⟩,⟨(R Z1516 u85 85),Z6868,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2962,Z7386,Z2962,Z2962⟩,Z3978⟩,⟨⟨(R u109 Z660 109),Z6018,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6969 u83 83),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u118 Z3192 118),Z7537,(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z4210⟩,⟨⟨Z1029,Z6293,Z1029,Z1029⟩,⟨(R u109 Z2121 109),(R Z7100 u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3447,Z7785,Z3447,Z3447⟩,Z4446⟩⟩,⟨⟨⟨Z178,(R Z4859 u102 102),Z178,Z178⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6763 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z7282 u74 74),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3767⟩,⟨⟨Z472,Z5195,Z472,Z472⟩,⟨(R u96 Z1557 96),Z6892,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2999,(R Z7416 u83 83),Z2999,Z2999⟩,Z4034⟩,⟨⟨Z724,Z6076,Z724,Z724⟩,⟨Z1828,Z7019,Z1828,Z1828⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7588 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4266⟩,⟨⟨(R u21 Z1057 21),Z6378,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7154,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3495,Z7832,Z3495,Z3495⟩,(R Z4519 u102 102)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4926,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6793 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7307 u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3848⟩,⟨⟨Z545,(R Z5279 u102 102),Z545,Z545⟩,⟨(R u96 Z1599 96),(R Z6916 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z3050 u115 115),Z7460,(R Z3050 u115 115),(R Z3050 u115 115)⟩,(R Z4086 u102 102)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6170 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1946 u37 37),(R Z7049 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z3325,(R Z7616 u83 83),Z3325,Z3325⟩,(R Z4334 u102 102)⟩,⟨⟨Z1148,Z6562,Z1148,Z1148⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7181 u74 74),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3525,(R Z4594 u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4996,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u96 Z1451 96),(R Z6817 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2864 u54 54),(R Z7331 u83 83),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3876⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5695,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u96 Z1645 96),Z6944,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z3130 u45 45) u57 57),(R Z7495 u83 83),(R (R Z3130 u45 45) u57 57),(R (R Z3130 u45 45) u57 57)⟩,Z4142⟩,⟨⟨(R Z934 u114 114),Z6234,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u48 Z2045 48),Z7075,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3393,Z7750,Z3393,Z3393⟩,Z4394⟩,⟨⟨(R u32 Z1209 32),Z6713,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u109 Z2331 109),(R Z7206 u74 74),(R u109 Z2331 109),(R u109 Z2331 109)⟩,Z3633,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z6742,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2408 48),(R Z7256 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3706⟩,⟨⟨Z380,Z5075,Z380,Z380⟩,⟨(R u32 Z1520 32),Z6873,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2973,Z7395,Z2973,Z2973⟩,Z3990⟩,⟨⟨Z692,(R Z6034 u74 74),Z692,Z692⟩,⟨(R (R (R Z1761 u97 97) u102 102) u114 114),Z6997,(R (R (R Z1761 u97 97) u102 102) u114 114),(R (R (R Z1761 u97 97) u102 102) u114 114)⟩,⟨Z3211,Z7549,Z3211,Z3211⟩,Z4226⟩,⟨⟨(R Z1037 u83 83),Z6322,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z2138,(R Z7106 u83 83),Z2138,Z2138⟩,⟨Z3455,Z7793,Z3455,Z3455⟩,Z4466⟩⟩,⟨⟨⟨Z182,Z4904,Z182,Z182⟩,⟨Z1360,Z6770,Z1360,Z1360⟩,⟨Z2647,(R Z7290 u74 74),Z2647,Z2647⟩,Z3774⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5208,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z6898,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z3018,(R Z7421 u83 83),Z3018,Z3018⟩,Z4050⟩,⟨⟨Z748,Z6094,Z748,Z748⟩,⟨Z1845,Z7026,Z1845,Z1845⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7594 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4286⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z6397,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2204,Z7160,Z2204,Z2204⟩,⟨Z3501,Z7850,Z3501,Z3501⟩,Z4531⟩⟩,⟨⟨⟨Z249,Z4933,Z249,Z249⟩,⟨(R u32 Z1419 32),Z6800,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),Z7314,(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118)⟩,Z3859⟩,⟨⟨(R Z559 u67 67),Z5345,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1604 96),Z6923,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z3075,Z7472,Z3075,Z3075⟩,Z4110⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6180 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u103 (R u101 Z2006 101) 103),Z7053,(R u103 (R u101 Z2006 101) 103),(R u103 (R u101 Z2006 101) 103)⟩,⟨Z3333,(R Z7621 u83 83),Z3333,Z3333⟩,Z4358⟩,⟨⟨(R u21 Z1160 21),Z6590,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2249 48),(R Z7187 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3559,(R Z4618 u102 102)⟩⟩,⟨⟨⟨Z302,Z5002,Z302,Z302⟩,⟨(R u96 Z1458 96),Z6844,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2872,Z7359,Z2872,Z2872⟩,Z3880⟩,⟨⟨Z618,Z5955,Z618,Z618⟩,⟨(R u96 Z1650 96),Z6950,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z3135,(R Z7500 u83 83),Z3135,Z3135⟩,(R Z4155 u102 102)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6254,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z7081,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z3412,Z7758,Z3412,Z3412⟩,Z4406⟩,⟨⟨(R u32 Z1218 32),Z6717,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u109 (R u101 Z2341 101) 109),(R Z7212 u74 74),(R u109 (R u101 Z2341 101) 109),(R u109 (R u101 Z2341 101) 109)⟩,Z3642,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u25 Z1312 25),Z6747,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u48 Z2471 48),(R Z7264 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3756⟩,⟨⟨Z403,Z5116,Z403,Z403⟩,⟨(R u32 Z1533 32),Z6882,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2985,Z7404,Z2985,Z2985⟩,Z3998⟩,⟨⟨Z697,Z6046,Z697,Z697⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),Z7002,(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨Z3235,Z7555,Z3235,Z3235⟩,Z4238⟩,⟨⟨Z1041,Z6342,Z1041,Z1041⟩,⟨Z2156,Z7134,Z2156,Z2156⟩,⟨Z3463,Z7819,Z3463,Z3463⟩,Z4486⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4910,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u25 Z1375 25),(R Z6780 u83 83),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2672,(R Z7294 u83 83),Z2672,Z2672⟩,Z3823⟩,⟨⟨Z522,Z5224,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z6902 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z3031,Z7447,Z3031,Z3031⟩,Z4062⟩,⟨⟨(R Z772 u111 111),Z6110,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1854,Z7036,Z1854,Z1854⟩,⟨Z3317,(R Z7599 u83 83),Z3317,Z3317⟩,Z4306⟩,⟨⟨Z1095,(R Z6426 u83 83),Z1095,Z1095⟩,⟨Z2212,Z7168,Z2212,Z2212⟩,Z3510,Z4550⟩⟩,⟨⟨⟨Z261,Z4946,Z261,Z261⟩,⟨(R u32 Z1426 32),Z6805,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2789,Z7319,Z2789,Z2789⟩,Z3866⟩,⟨⟨(R Z564 u67 67),Z5514,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1608 96),Z6932,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z3082,Z7484,Z3082,Z3082⟩,Z4123⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6198 u74 74),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u103 Z2013 103),Z7061,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3351,(R Z7630 u83 83),Z3351,Z3351⟩,Z4374⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6642,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2259 48),(R Z7193 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3614,Z4666⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),Z5017,(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨(R u25 (R u21 Z1484 21) 25),Z6852,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u113 Z2924 113),Z7366,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3884⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z5974,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,⟨(R u96 Z1658 96),Z6957,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z3153 u117 117),Z7527,(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4182⟩,⟨⟨Z991,Z6270,Z991,Z991⟩,⟨(R u112 Z2074 112),Z7088,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3424,Z7766,Z3424,Z3424⟩,Z4414⟩,⟨⟨(R u96 Z1232 96),Z6724,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2360 48),(R (R Z7218 u74 74) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3649,(R Z4742 u102 102)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4814,Z159,Z159⟩,⟨(R u25 Z1317 25),(R Z6755 u74 74),(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u112 (R (R Z2487 u108 108) u111 111) 112),(R Z7277 u74 74),(R u112 (R (R Z2487 u108 108) u111 111) 112),(R u112 (R (R Z2487 u108 108) u111 111) 112)⟩,Z3761⟩,⟨⟨(R u65 Z447 65),Z5141,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1547 96),Z6886,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2994 u114 114),Z7409,(R Z2994 u114 114),(R Z2994 u114 114)⟩,(R Z4014 u102 102)⟩,⟨⟨(R Z719 u74 74),Z6062,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7007,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z3258 u111 111),Z7563,(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4254⟩,⟨⟨(R u21 Z1050 21),Z6362,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2179,Z7139,Z2179,Z2179⟩,⟨Z3488,Z7828,Z3488,Z3488⟩,Z4506⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4917,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6787,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7303,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3830⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5240,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6908 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z3044,Z7452,Z3044,Z3044⟩,Z4074⟩,⟨⟨Z777,Z6132,Z777,Z777⟩,⟨(R Z1866 u108 108),(R (R Z7040 u74 74) u83 83),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3321,(R Z7604 u83 83),Z3321,Z3321⟩,Z4318⟩,⟨⟨(R u118 Z1137 118),Z6541,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2235,(R Z7174 u74 74),Z2235,Z2235⟩,Z3519,Z4574⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4980,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1444 96),(R Z6812 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u103 Z2823 103),(R Z7326 u83 83),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3871⟩,⟨⟨Z588,Z5602,Z588,Z588⟩,⟨(R u32 Z1639 32),Z6939,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z3103 u108 108),Z7488,(R Z3103 u108 108),(R Z3103 u108 108)⟩,Z4134⟩,⟨⟨Z923,(R Z6222 u74 74),Z923,Z923⟩,⟨(R (R u103 Z2028 103) u111 111),Z7068,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z3384,Z7735,Z3384,Z3384⟩,Z4382⟩,⟨⟨(R Z1199 u83 83),Z6666,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u109 Z2327 109),(R Z7200 u74 74),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3618,Z4690⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5023 u102 102),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1508,Z6863,Z1508,Z1508⟩,⟨(R u113 Z2936 113),Z7379,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3923⟩,⟨⟨(R u109 Z648 109),Z5990,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1712,(R Z6964 u83 83),Z1712,Z1712⟩,⟨(R Z3182 u54 54),Z7532,(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4198⟩,⟨⟨Z1005,Z6285,Z1005,Z1005⟩,⟨(R (R (R Z2108 u9 9) u45 45) u57 57),Z7093,(R (R (R Z2108 u9 9) u45 45) u57 57),(R (R (R Z2108 u9 9) u45 45) u57 57)⟩,⟨Z3437,Z7779,Z3437,Z3437⟩,Z4427⟩,⟨⟨(R u96 Z1241 96),Z6729,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2364 48),(R (R Z7224 u74 74) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3674,Z4755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u25 Z1255 25),Z6738,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2387 112),(R Z7253 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3701⟩,⟨⟨Z377,(R Z5064 u102 102),Z377,Z377⟩,⟨(R (R Z1517 u85 85) u89 89),Z6870,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2965,Z7387,Z2965,Z2965⟩,Z3979⟩,⟨⟨(R u109 Z663 109),Z6022,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1753,(R Z6970 u83 83),Z1753,Z1753⟩,⟨(R u118 Z3193 118),Z7538,(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4214⟩,⟨⟨Z1030,(R Z6298 u83 83),Z1030,Z1030⟩,⟨(R u109 Z2122 109),(R Z7101 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3451,Z7786,Z3451,Z3451⟩,Z4454⟩⟩,⟨⟨⟨Z179,Z4861,Z179,Z179⟩,⟨(R (R Z1357 u74 74) u89 89),Z6765,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2628,(R Z7287 u74 74),Z2628,Z2628⟩,Z3769⟩,⟨⟨Z475,Z5196,Z475,Z475⟩,⟨(R u96 Z1558 96),Z6894,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z3005,(R Z7417 u83 83),Z3005,Z3005⟩,Z4038⟩,⟨⟨Z735,Z6077,Z735,Z735⟩,⟨Z1834,Z7020,Z1834,Z1834⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7590 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4270⟩,⟨⟨(R u21 Z1058 21),Z6389,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R Z2188 u74 74) u108 108),Z7155,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3496,Z7838,Z3496,Z3496⟩,Z4526⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4927,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1413,Z6796,Z1413,Z1413⟩,⟨(R u118 Z2775 118),Z7310,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3852⟩,⟨⟨Z548,Z5299,Z548,Z548⟩,⟨(R u96 Z1600 96),Z6918,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z3051 u115 115),Z7468,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4094⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6174 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z7050 u74 74),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z3326,(R Z7617 u83 83),Z3326,Z3326⟩,(R Z4335 u102 102)⟩,⟨⟨(R u21 Z1149 21),Z6566,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2243 48),(R Z7184 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3553,(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4998,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u96 Z1452 96),Z6839,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2865,Z7353,Z2865,Z2865⟩,Z3877⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5697,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1646 96),Z6945,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z3131 u45 45) u57 57),(R Z7497 u83 83),(R (R Z3131 u45 45) u57 57),(R (R Z3131 u45 45) u57 57)⟩,Z4146⟩,⟨⟨Z941,Z6237,Z941,Z941⟩,⟨(R u48 Z2047 48),Z7078,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3394,Z7752,Z3394,Z3394⟩,Z4395⟩,⟨⟨(R u32 Z1210 32),(R Z6714 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u109 (R u101 Z2338 101) 109),(R Z7208 u74 74),(R u109 (R u101 Z2338 101) 109),(R u109 (R u101 Z2338 101) 109)⟩,Z3637,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6744,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2411 48),(R Z7258 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3708⟩,⟨⟨Z391,Z5078,Z391,Z391⟩,⟨(R u32 Z1530 32),Z6879,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2978,(R Z7398 u83 83),Z2978,Z2978⟩,Z3991⟩,⟨⟨Z693,(R Z6035 u74 74),Z693,Z693⟩,⟨(R (R Z1762 u97 97) u114 114),Z6998,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z3222,Z7550,Z3222,Z3222⟩,Z4227⟩,⟨⟨(R Z1038 u83 83),Z6324,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z2144,Z7128,Z2144,Z2144⟩,⟨Z3456,Z7794,Z3456,Z3456⟩,Z4470⟩⟩,⟨⟨⟨Z184,Z4905,Z184,Z184⟩,⟨(R u25 Z1362 25),Z6773,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2648,(R Z7291 u74 74),Z2648,Z2648⟩,Z3799⟩,⟨⟨Z512,(R Z5213 u102 102),Z512,Z512⟩,⟨Z1572,Z6899,Z1572,Z1572⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7422 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4051⟩,⟨⟨Z749,Z6098,Z749,Z749⟩,⟨Z1847,Z7032,Z1847,Z1847⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7595 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4290⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R Z6410 u83 83),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2205,Z7161,Z2205,Z2205⟩,⟨Z3503,Z7851,Z3503,Z3503⟩,Z4538⟩⟩,⟨⟨⟨Z251,Z4939,Z251,Z251⟩,⟨(R u32 Z1420 32),Z6802,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u118 (R (R Z2784 u102 102) u117 117) 118),Z7316,(R u118 (R (R Z2784 u102 102) u117 117) 118),(R u118 (R (R Z2784 u102 102) u117 117) 118)⟩,Z3860⟩,⟨⟨(R Z560 u67 67),Z5353,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1605 96),Z6925,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z3077,Z7473,Z3077,Z3077⟩,Z4114⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6182 u74 74) u83 83),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u101 Z2007 101) 103),(R Z7055 u83 83),(R u103 (R u101 Z2007 101) 103),(R u103 (R u101 Z2007 101) 103)⟩,⟨Z3335,(R Z7627 u83 83),Z3335,Z3335⟩,Z4362⟩,⟨⟨(R u21 Z1161 21),Z6594,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2253 48),(R Z7188 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3560,Z4650⟩⟩,⟨⟨⟨Z308,(R Z5012 u102 102),Z308,Z308⟩,⟨Z1466,Z6846,Z1466,Z1466⟩,⟨(R u118 Z2878 118),Z7360,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3881⟩,⟨⟨Z620,(R Z5962 u74 74),Z620,Z620⟩,⟨(R u96 Z1652 96),Z6952,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u109 Z3137 109),Z7522,(R u109 Z3137 109),(R u109 Z3137 109)⟩,Z4162⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6255,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z7082 u83 83),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z3417,Z7763,Z3417,Z3417⟩,Z4407⟩,⟨⟨(R u32 Z1219 32),(R Z6718 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R u109 Z2344 109) u111 111),(R Z7213 u74 74),(R (R u109 Z2344 109) u111 111),(R (R u109 Z2344 109) u111 111)⟩,Z3644,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u25 Z1313 25),(R Z6750 u74 74),(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R u112 Z2478 112),(R Z7274 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3758⟩,⟨⟨Z404,Z5117,Z404,Z404⟩,⟨(R u32 Z1534 32),Z6883,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2988,Z7405,Z2988,Z2988⟩,Z4002⟩,⟨⟨Z705,Z6048,Z705,Z705⟩,⟨(R (R Z1789 u3 3) u51 51),Z7003,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3236,Z7556,Z3236,Z3236⟩,Z4242⟩,⟨⟨(R u21 Z1044 21),Z6346,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2158,Z7135,Z2158,Z2158⟩,⟨Z3464,Z7820,Z3464,Z3464⟩,Z4490⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4911,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u25 Z1376 25),Z6783,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2673,Z7297,Z2673,Z2673⟩,Z3824⟩,⟨⟨Z531,Z5229,Z531,Z531⟩,⟨(R u32 Z1576 32),(R Z6903 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z3032,Z7449,Z3032,Z3032⟩,Z4066⟩,⟨⟨(R Z773 u111 111),Z6114,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1857,(R Z7037 u74 74),Z1857,Z1857⟩,⟨Z3318,(R Z7601 u83 83),Z3318,Z3318⟩,Z4310⟩,⟨⟨(R u21 Z1096 21),(R Z6442 u83 83),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2229,Z7169,Z2229,Z2229⟩,Z3512,Z4551⟩⟩,⟨⟨⟨Z262,(R Z4957 u102 102),Z262,Z262⟩,⟨(R u32 Z1430 32),(R Z6808 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2796,(R Z7322 u83 83),Z2796,Z2796⟩,Z3868⟩,⟨⟨Z565,Z5526,Z565,Z565⟩,⟨Z1624,(R Z6933 u83 83),Z1624,Z1624⟩,⟨Z3093,Z7485,Z3093,Z3093⟩,Z4126⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6206 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u103 (R u101 Z2015 101) 103),Z7064,(R u103 (R u101 Z2015 101) 103),(R u103 (R u101 Z2015 101) 103)⟩,⟨Z3352,(R Z7631 u83 83),Z3352,Z3352⟩,Z4375⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z6646,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2260 48),(R Z7195 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3615,Z4670⟩⟩,⟨⟨⟨(R u103 Z335 103),Z5019,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u25 Z1485 25),Z6853,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u113 Z2927 113),Z7368,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3885⟩,⟨⟨(R (R Z644 u9 9) u45 45),(R Z5977 u83 83),(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6958,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3158,Z7528,Z3158,Z3158⟩,Z4186⟩,⟨⟨Z992,Z6272,Z992,Z992⟩,⟨(R u112 Z2076 112),Z7089,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3427,Z7767,Z3427,Z3427⟩,Z4418⟩,⟨⟨(R u96 Z1235 96),Z6725,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2361 48),(R (R Z7220 u74 74) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3651,Z4744⟩⟩⟩,⟨⟨⟨⟨Z160,Z4828,Z160,Z160⟩,⟨Z1327,(R Z6758 u74 74),Z1327,Z1327⟩,⟨(R u49 Z2500 49),(R Z7279 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3762⟩,⟨⟨(R u65 Z450 65),(R Z5148 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1548 96),Z6887,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2996 u114 114),Z7410,(R Z2996 u114 114),(R Z2996 u114 114)⟩,(R Z4015 u102 102)⟩,⟨⟨(R Z720 u74 74),Z6064,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1818,Z7008,Z1818,Z1818⟩,⟨(R Z3260 u111 111),Z7564,(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4258⟩,⟨⟨(R u21 Z1051 21),Z6366,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z2183 u108 108),Z7141,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3489,Z7829,Z3489,Z3489⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4921,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1409 u89 89),Z6790,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7304,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3831⟩,⟨⟨Z541,Z5254,Z541,Z541⟩,⟨(R u32 Z1580 32),(R Z6910 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z3046 u115 115),Z7454,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4078⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6142,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1869 u108 108),(R Z7043 u74 74),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3322,(R Z7612 u83 83),Z3322,Z3322⟩,Z4322⟩,⟨⟨(R u118 Z1140 118),Z6542,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7175 u74 74) u83 83),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3521,Z4578⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4981,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1445 96),(R Z6814 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u103 Z2833 103),(R Z7328 u83 83),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3872⟩,⟨⟨Z590,Z5610,Z590,Z590⟩,⟨(R u32 Z1642 32),Z6940,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z3104 u108 108),(R Z7491 u83 83),(R Z3104 u108 108),(R Z3104 u108 108)⟩,Z4135⟩,⟨⟨Z930,(R Z6223 u74 74),Z930,Z930⟩,⟨Z2030,(R Z7069 u83 83),Z2030,Z2030⟩,⟨Z3385,Z7737,Z3385,Z3385⟩,Z4383⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z6694,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u109 Z2328 109),(R Z7201 u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3619,Z4710⟩⟩,⟨⟨⟨Z353,Z5043,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z6865,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2946,Z7380,Z2946,Z2946⟩,Z3927⟩,⟨⟨Z650,Z6002,Z650,Z650⟩,⟨Z1723,(R Z6965 u83 83),Z1723,Z1723⟩,⟨(R Z3184 u54 54),Z7533,(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4199⟩,⟨⟨Z1014,Z6286,Z1014,Z1014⟩,⟨(R (R (R Z2109 u9 9) u45 45) u57 57),Z7094,(R (R (R Z2109 u9 9) u45 45) u57 57),(R (R (R Z2109 u9 9) u45 45) u57 57)⟩,⟨Z3439,Z7780,Z3439,Z3439⟩,Z4430⟩,⟨⟨(R u96 Z1242 96),Z6730,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u109 Z2375 109) 112),(R (R Z7225 u74 74) u83 83),(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,Z3675,Z4758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24836 ok24836)
