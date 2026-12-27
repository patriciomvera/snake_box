import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 129753513033766) (lf 57349)) (node (lf 10551960982613844549646) (lf 1144050657881211000) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309023) (lf 8043618180232095678508) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1107976778603741222) (lf 6241869901) (lf 6241869901))) (node (node (lf 42333143965709) (lf 3326251) (lf 16778215528) (lf 42333143965709)) (node (lf 1417261) (lf 6346382606463792283672) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 7822320309438543102010) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 1056872) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316510998665) (lf 3408225) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879653521) (lf 9372062965723380514840) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 9372026973210245202010) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 97865662087176) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963857191877664914) (lf 878304192119652376) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825639449) (lf 9298122869240100470812) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 882783596853862414) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410180837560) (lf 7748380189865518874644) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 137450362978346) (lf 2617319431)) (node (lf 1319071) (lf 6862891436130552741904) (lf 1319071) (lf 1319071)) (node (lf 9371806279240076607646) (lf 7527091336166825705524) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 1062942981353209898) (lf 16980353229) (lf 16980353229))) (node (node (lf 774704907479523466) (lf 3506491) (lf 9224471030620763357266) (lf 774704907479523466)) (node (lf 11879686285) (lf 6641539518842936737816) (lf 11879686285) (lf 11879686285)) (node (lf 113813212455051) (lf 9298276008120105762874) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 141300801011786) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322962) (lf 9371657643955939688476) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16174948559) (lf 1157502079175065608) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 81373255860236) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007061) (lf 878296495940796446) (lf 119309428007061) (lf 119309428007061)) (node (lf 33539064487979) (lf 7600869293167915466782) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441748119) (lf 765700457271476244) (lf 119311441748119) (lf 119311441748119)) (node (lf 138004481663163) (lf 129752305074196) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 79791760605869319544422404) (lf 3522833) (lf 1062947375842918450) (lf 79791760605869319544422404)) (node (lf 100617059377319) (lf 7526983229984559317008) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548473) (lf 7822347327737772490804) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 1157554858552557618) (lf 14967070879) (lf 14967070879))) (node (node (lf 81604190059559036492267526) (lf 3408201) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702699) (lf 6715425574329711493144) (lf 11879702699) (lf 11879702699)) (node (lf 59928551661581) (lf 9372026963314640552008) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1126015366369067090) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339658901) (lf 3277179) (lf 99516339658901) (lf 99516339658901)) (node (lf 16443154581) (lf 7822230220953321111580) (lf 16443154581) (lf 16443154581)) (node (lf 118211795902611) (lf 1157559253780561928) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 9076680866765797359628) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12550660235) (lf 900827139937992756) (lf 12550660235) (lf 12550660235)) (node (lf 12550824107) (lf 9371864810638310735902) (lf 12550824107) (lf 12550824107)) (node (lf 5973401625) (lf 1157559254585868308) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 765694407004733462) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 5033517067) (lf 3490077) (lf 1126007667170279492) (lf 5033517067)) (node (lf 1400875) (lf 7600878292670588829712) (lf 1400875) (lf 1400875)) (node (lf 46734412128261) (lf 9371783759039157452854) (lf 46734412128261) (lf 46734412128261)) (node (lf 663585) (lf 1062957271447273505) (lf 663585) (lf 663585))) (node (node (lf 1187857) (lf 3162451) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 9371846792941266337816) (lf 3288719401) (lf 3288719401)) (node (lf 130305886822541) (lf 9372062995410194464846) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734799) (lf 6567671468958578475016) (lf 17114734799) (lf 17114734799))) (node (node (lf 30238650327047) (lf 3539327) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418983) (lf 7527172387765978988572) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 909815644810723340) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 93468018163726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736230924) (lf 963882483530252364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 9372080983420424912926) (lf 12685107373) (lf 12685107373)) (node (lf 9150562459341049888920) (lf 1157560354231730198) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114816735) (lf 9224434968838395494422) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 945847188192903206) (lf 1204363)) (node (lf 14966579351) (lf 6346364587667236257808) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 7600977387255553949740) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 801734202965245994) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217805837) (lf 3506477) (lf 135256305746036) (lf 42334217805837)) (node (lf 59926403964941) (lf 6862891440528599253016) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882211803272) (lf 9371846811632964010042) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16242262210) (lf 16375881844) (lf 16242262210) (lf 16242262210))) (node (node (lf 7674638256168252850312) (lf 3514795) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 32439284441139) (lf 6420178592157042720796) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 9298276037806919712880) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011597390000) (lf 111059801817096) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1253401) (lf 963877532842246168) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 9372080982320913285148) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406036) (lf 10805690382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727731871803) (lf 7231925398996240449556) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1122313) (lf 3244301) (lf 1125993373519118378) (lf 1122313)) (node (lf 12148121769) (lf 7822122127965194256400) (lf 12148121769) (lf 12148121769)) (node (lf 499769) (lf 7822257255745224917044) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 1157560355573907498) (lf 6376087639) (lf 6376087639))) (node (node (lf 918828892453732493) (lf 3408193) (lf 1126034055449444456) (lf 918828892453732493)) (node (lf 15906349229) (lf 7526983234382605828120) (lf 15906349229) (lf 15906349229)) (node (lf 8634058124478226456770) (lf 8855355999663247949896) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 1107996569813041226) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 3309941) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 7379472334386467536924) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 801729253485199368) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 82472767504396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161560200) (lf 918841536971112478) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11585104751533025091634) (lf 7600878300367170224158) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804116164759) (lf 882786899482673172) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298289549712696230074) (lf 9002920916466635718676) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 110512261243017) (lf 3293461) (lf 9076861031641613434930) (lf 110512261243017)) (node (lf 12215238823) (lf 8855148803294062952464) (lf 12215238823) (lf 12215238823)) (node (lf 1515697) (lf 8043744285419708792884) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 1125997774183022642) (lf 17114587343) (lf 17114587343))) (node (node (lf 96216999387275) (lf 3539273) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904807) (lf 7896017195049270280216) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114897932) (lf 8043735291414593568844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788193594314162220) (lf 135247849914401) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 810733705035423890) (lf 3391869) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424633258023) (lf 6863008536317934354460) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056162730178) (lf 725160913262510092) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982617780) (lf 129751768203276) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14698373259) (lf 963877534855512118) (lf 14698373259) (lf 14698373259)) (node (lf 9224227824150620029098) (lf 8855392005370522796062) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 882787994900373526) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180221) (lf 107762206408726) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13624254603) (lf 3490079) (lf 129755928952906) (lf 13624254603)) (node (lf 1342104577746755594) (lf 7527172381168909221904) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 117111747322053) (lf 9371873831031705026614) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 1098986072023400516) (lf 1827025) (lf 1827025))) (node (node (lf 26939175854089) (lf 3342675) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 9298077831044803428376) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 9298140914424935563348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114685615) (lf 78074452492296) (lf 17114685615) (lf 17114685615))) (node (node (lf 10256632915856673923078) (lf 878296495001272336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 9371846795140289593372) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400518164) (lf 1157540562351046668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028513516011702) (lf 111060204470286) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12684861581) (lf 1144026468625399884) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 9371783751342576058408) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 1157522971909570598) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114783935) (lf 7748398214159633039398) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 872488965) (lf 3326211) (lf 107763548586026) (lf 872488965)) (node (lf 105014031999119) (lf 7526956208386795044880) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 9298140892434703007788) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 11409825834) (lf 8389369885) (lf 8389369885))) (node (node (lf 95117487743115) (lf 3227955) (lf 9002956974950468698186) (lf 95117487743115)) (node (lf 11879686315) (lf 7822122132363240767512) (lf 11879686315) (lf 11879686315)) (node (lf 972891882211803272) (lf 9298113878533520130106) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 196820501069862) (lf 16778215457) (lf 196820501069862) (lf 196820501069862))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 102816619602099) (lf 7526983236581629083676) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448841) (lf 88520216551438) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 134149546344456) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 878304192388087836) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622839) (lf 7822194193255813709854) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 1062938032275816462) (lf 1761367) (lf 1761367)) (node (lf 1702429936633724986) (lf 7453367392674450538516) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 13745036271621) (lf 3211535) (lf 115460666966066) (lf 13745036271621)) (node (lf 1474728) (lf 9150287701274697891856) (lf 1474728) (lf 1474728)) (node (lf 466977) (lf 8043681235024925491252) (lf 466977) (lf 466977)) (node (lf 6376054863) (lf 11946696754) (lf 6376054863) (lf 6376054863))) (node (node (lf 25839664226311) (lf 3522881) (lf 25839664226311) (lf 25839664226311)) (node (lf 1433647) (lf 8043492068447412797464) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 7822347338732888768584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925291) (lf 141301337882706) (lf 1925291) (lf 1925291))) (node (node (lf 10182981059645284720644) (lf 3408249) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058227) (lf 7379481341585722294300) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 9127862280) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 7453232280287582666764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698143901) (lf 1144021518340046878) (lf 14698143901) (lf 14698143901)) (node (lf 138001394393267) (lf 9371765731446508404766) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002144061571222) (lf 909815645347594260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084829) (lf 1125981278891212820) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 109962438312073) (lf 3408153) (lf 129755526299716) (lf 109962438312073)) (node (lf 10920940896786848227336) (lf 7379472327789397770256) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 2105521) (lf 9298140896832749518900) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 17248583748) (lf 778329) (lf 778329))) (node (node (lf 113811198713999) (lf 3293515) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226795) (lf 7527091320773662916632) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871749) (lf 9371909871923351961676) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 141304022384744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519273109) (lf 3506557) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 101717107957927) (lf 7896026204447548293148) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056095482002) (lf 1157516373094875148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69826975031351) (lf 9002956940865608237068) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983952629898) (lf 918844288233209928) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 8389107771) (lf 8043744273325080887326) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 17248206870) (lf 16711885015) (lf 16711885015)) (node (lf 9445872510601273245884) (lf 129752439291926) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1400971) (lf 3457321) (lf 14093713490) (lf 1400971)) (node (lf 102815948431499) (lf 7896125277042280857616) (lf 102815948431499) (lf 102815948431499)) (node (lf 116561924366530) (lf 8043744286519220420662) (lf 116561924366530) (lf 116561924366530)) (node (lf 1810641) (lf 1126007669787672644) (lf 1810641) (lf 1810641))) (node (node (lf 82209907356971112272592904) (lf 3359063) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583703057) (lf 9298113859841822457880) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 9372062998708729348180) (lf 1695823) (lf 1695823)) (node (lf 139654084772014) (lf 81372987424776) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 118207768879251) (lf 918841536031588368) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 8043699236229295472668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 1157559254048997388) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 134149948997646) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117414157133615890572) (lf 1117009268907638868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 9298140890235679752232) (lf 16980091037) (lf 16980091037)) (node (lf 14967070931) (lf 11141390374) (lf 14967070931) (lf 14967070931)) (node (lf 1056895) (lf 8707664934791293583398) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 4630618117) (lf 3482023) (lf 11409358890) (lf 4630618117)) (node (lf 270367) (lf 5829873768000938803216) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 9371765740242601426990) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 945849391041364010) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293082253) (lf 3391797) (lf 1126010965705162826) (lf 95118293082253)) (node (lf 15906218155) (lf 9297861658262689251352) (lf 15906218155) (lf 15906218155)) (node (lf 1486230763086635018) (lf 9298140900131284402234) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8121032777) (lf 945866977925742625) (lf 8121032777) (lf 8121032777))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 837769598330101906) (lf 8043492070646436053020) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436416017) (lf 17247830049) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 78074720927756) (lf 16846315731) (lf 16846315731))) (node (node (lf 84122774184073) (lf 981891931620196380) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 7379481342685233922078) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 1125977980355747854) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067229403) (lf 9224254823753788719124) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 40133852274697) (lf 3408145) (lf 135251876560946) (lf 40133852274697)) (node (lf 3691372583) (lf 6641539514444890226704) (lf 3691372583) (lf 3691372583)) (node (lf 1564857) (lf 7896125296833490157620) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 945853789087875122) (lf 8523603999) (lf 8523603999))) (node (node (lf 43433863553039) (lf 3260741) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770743823) (lf 9371657641756916432920) (lf 34637770743823) (lf 34637770743823)) (node (lf 42336231399437) (lf 8855419050058031251528) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1098993768604794962) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443187381) (lf 6715425576528734748700) (lf 16443187381) (lf 16443187381)) (node (lf 185823505580115) (lf 1157540562082611208) (lf 185823505580115) (lf 185823505580115)) (node (lf 134706483601589) (lf 765688909446594572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14698127499) (lf 1116999921515298860) (lf 14698127499) (lf 14698127499)) (node (lf 12819325107) (lf 7527172388865490616350) (lf 12819325107) (lf 12819325107)) (node (lf 1777753) (lf 141297177133076) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 91269531746326) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2885787659) (lf 3522841) (lf 945863680867319876) (lf 2885787659)) (node (lf 97318121824393) (lf 9371720687753653223440) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 9372080995515052818484) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 945863684692525124) (lf 761937) (lf 761937))) (node (node (lf 927828394321764490) (lf 3539277) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11745419407) (lf 9371765728147973521432) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 9372026965513663807564) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218401956012) (lf 1157562559563251828) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 7527109337371195686940) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135158341) (lf 882794047046451212) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 82472901722126) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51131384569877) (lf 1117002671837872200) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094009373) (lf 9371909846634584522782) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 1157554856673509398) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 909809595080851478) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 15944059559947) (lf 3195179) (lf 137453047332946) (lf 15944059559947)) (node (lf 837765199746654346) (lf 9372026932528314974224) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933166948361) (lf 9372026953419035902006) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105561) (lf 14094180434) (lf 2105561) (lf 2105561))) (node (node (lf 79724190736521) (lf 3391835) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686383) (lf 9371909843336049639448) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 9372062999808240975958) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 7231871349203642138632) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 878287699444989976) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 8043735265026314502172) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 725160913396727822) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955257345633878072) (lf 82473304375316) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52231030431759) (lf 1144031966183538774) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341807) (lf 7527055302971760164908) (lf 4228341807) (lf 4228341807)) (node (lf 16846119123) (lf 945847192018108454) (lf 16846119123) (lf 16846119123)) (node (lf 2105599) (lf 9002893904764476096550) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 134151559610406) (lf 90117)) (node (lf 86441664369572614550765582) (lf 1144052856904466556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 8855274919476792344620) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 1157560355305472038) (lf 8389369947) (lf 8389369947))) (node (node (lf 42334217707533) (lf 3375405) (lf 134156257230956) (lf 42334217707533)) (node (lf 26941055131661) (lf 6420169582758764707864) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 8043681238323460374586) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 2105448) (lf 1990891) (lf 1990891))) (node (node (lf 114908697043081) (lf 3440993) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686377) (lf 9372080980121890029592) (lf 16174686377) (lf 16174686377)) (node (lf 13893197967) (lf 9298276025712291807322) (lf 13893197967) (lf 13893197967)) (node (lf 16175177937) (lf 107761266884616) (lf 16175177937) (lf 16175177937))) (node (node (lf 963870386017198226) (lf 900827138058944536) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639541) (lf 9371909845535072895004) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 882794047180668942) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 9002758786880050085908) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 909820590197129258) (lf 1543626759)) (node (lf 1319069) (lf 7379400270195359711248) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 7822239241346715402292) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 1098971778372239402) (lf 14832738461) (lf 14832738461))) (node (node (lf 918820095555379338) (lf 3211583) (lf 1108015258624950376) (lf 918820095555379338)) (node (lf 15906250925) (lf 6715326495137909162008) (lf 15906250925) (lf 15906250925)) (node (lf 129207314784459) (lf 9372062984415078187066) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 1062960573539254346) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 15944596496389) (lf 3506545) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 6420223628153316507676) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 725157614459142152) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 666609717644263436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6789122479188201341064) (lf 878297595452440606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576115755) (lf 7822230222052832739358) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415255) (lf 801729254290505748) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372081034555501134042) (lf 134150351650836) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 92919001391241) (lf 3178773) (lf 1098976173398753330) (lf 92919001391241)) (node (lf 100067236446375) (lf 7822131135164449013776) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548465) (lf 7896161325630509187124) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 1098976176418750514) (lf 14967038159) (lf 14967038159))) (node (node (lf 81605370723237347941498886) (lf 3424585) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 7379508360984463310872) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 9298276015816687157320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639378441600868428) (lf 1157562557281550418) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117108525703317) (lf 3309947) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 7896017197248293535772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133605361361107) (lf 1107974028146950152) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863540) (lf 111060070252556) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14698143883) (lf 918841538447507508) (lf 14698143883) (lf 14698143883)) (node (lf 138001260109995) (lf 7896134291938117009438) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 1157560354097512468) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245805) (lf 9076563778673043652630) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9597722763) (lf 3522845) (lf 9003074065242245660740) (lf 9597722763)) (node (lf 32438747504683) (lf 7896026197850478526480) (lf 32438747504683) (lf 32438747504683)) (node (lf 1459208065542299652) (lf 9371846809433940754486) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 106390194915959185433296928) (lf 1062957275004371012) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9346855575561) (lf 3227987) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719377) (lf 7822338305145354944536) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629901) (lf 8043744303011894837332) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734767) (lf 7231754255613330292744) (lf 17114734767) (lf 17114734767))) (node (node (lf 47830836371463) (lf 878285499884830736) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418967) (lf 7822320292945868685340) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 1157536164304470028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310192311) (lf 7453250295785603809294) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537312397) (lf 981896882039767116) (lf 10537312397) (lf 10537312397)) (node (lf 12685107357) (lf 9371765736944066543656) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 1125988427595989014) (lf 1794139) (lf 1794139)) (node (lf 17114816703) (lf 7231889380094826070054) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 9002956955159259398182) (lf 1597579)) (node (lf 12819095695) (lf 6420151563962208682000) (lf 12819095695) (lf 12819095695)) (node (lf 96114251522628260181950494) (lf 9298077842039919706156) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241820701) (lf 1157522972178006058) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000833945388945089052676) (lf 3359023) (lf 137455329034356) (lf 81000833945388945089052676)) (node (lf 11068316686594672508940) (lf 7379400274593406222360) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114362699776136) (lf 7822338323837052616762) (lf 114362699776136) (lf 114362699776136)) (node (lf 974953) (lf 17248977012) (lf 974953) (lf 974953))) (node (node (lf 7674638256168252833928) (lf 3539297) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 168228903354419) (lf 6641539521041959993372) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465225) (lf 9372063014101892137072) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 115457848393736) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 1144021517937393688) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 7379472335485979164702) (lf 12416639157) (lf 12416639157)) (node (lf 9002984002601856041108) (lf 909815644944941070) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827243499579) (lf 97866467393556) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 13745036271623) (lf 3293453) (lf 107764085456946) (lf 13745036271623)) (node (lf 12081004712) (lf 7895909104260166680592) (lf 12081004712) (lf 12081004712)) (node (lf 499761) (lf 7527172400960118521908) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 1157562554597195818) (lf 6376087631) (lf 6376087631))) (node (node (lf 1171471) (lf 3440961) (lf 1126035154961088616) (lf 1171471)) (node (lf 15906218125) (lf 7600770210677578252312) (lf 15906218125) (lf 15906218125)) (node (lf 8043708269824413548682) (lf 9150503904843137646664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726059) (lf 1157560357721391178) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 3342709) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950966136882) (lf 7600833263271384809500) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948553) (lf 882794046778015752) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 6272640659568023879692) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10671595667) (lf 954870333990141982) (lf 10671595667) (lf 10671595667)) (node (lf 11585104751533025091626) (lf 8855256897381701435422) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804653068439) (lf 1157532866306408468) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372076526007534436538) (lf 8707809040083765051412) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 92369178460297) (lf 3326229) (lf 111063828348996) (lf 92369178460297)) (node (lf 1384489) (lf 9297870661063897497616) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 9298122882434240004148) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 1157562555134066738) (lf 14966972575) (lf 14966972575))) (node (node (lf 113809185431691) (lf 3162443) (lf 113809185431691) (lf 113809185431691)) (node (lf 96218744414351) (lf 8043591147639215128600) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 9298113888429124780108) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091627) (lf 135250735710312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954848893111279762) (lf 3416479) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 65424633258007) (lf 7379517370382741323804) (lf 65424633258007) (lf 65424633258007)) (node (lf 8043744303020015894674) (lf 1157506477490077708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 134149814779916) (lf 2023543) (lf 2023543))) (node (node (lf 837756402579685514) (lf 1144021519950659638) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 1548349) (lf 9150539910550412492830) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 882787998994300950) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131196) (lf 111060741341206) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1171595) (lf 3522847) (lf 134153975529546) (lf 1171595)) (node (lf 1342104577880973322) (lf 7822320286348798918672) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 954875284611965122) (lf 7896161326730020814902) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105567) (lf 1157559257807093828) (lf 2105567) (lf 2105567))) (node (node (lf 44531361898505) (lf 3391829) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703085) (lf 9371864807339775852568) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 9371927890719907987540) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772278959) (lf 6124985639985762959368) (lf 15772278959) (lf 15772278959))) (node (node (lf 10256777044238889312262) (lf 878297594512916496) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 7600977378459460927516) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 141296640262156) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371592886) (lf 115458251046926) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14832345229) (lf 963883583041880142) (lf 14832345229) (lf 14832345229)) (node (lf 16980091061) (lf 7527172394363048755240) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185298) (lf 882796790993436705) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204310257855) (lf 8707628905994274553894) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 882798992432857130) (lf 1409359877)) (node (lf 122608365592719) (lf 7822104113566684741648) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 9150666019036560490540) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 17248370730) (lf 14832853205) (lf 14832853205))) (node (node (lf 112709673787531) (lf 3277107) (lf 1062960569982451786) (lf 112709673787531)) (node (lf 97318390292621) (lf 7895909108658213191704) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 9371900854828492554298) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 16778535034) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 100617462112403) (lf 7600770212876601507868) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583965261) (lf 1319041) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 135249057988616) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107210772) (lf 900827138327379996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 7895981169550786134046) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587159) (lf 1098966829294845966) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204713140467) (lf 7748515297854340235284) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 40133315338245) (lf 3244303) (lf 11946229810) (lf 40133315338245)) (node (lf 1474732) (lf 9371648630159615164432) (lf 1474732) (lf 1474732)) (node (lf 401441) (lf 9298059832039456702516) (lf 401441) (lf 401441)) (node (lf 8523604055) (lf 17248436274) (lf 8523604055) (lf 8523604055))) (node (node (lf 43431850270727) (lf 3547567) (lf 43431850270727) (lf 43431850270727)) (node (lf 26941189349415) (lf 8855148807692109463576) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 7896161336625625464904) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 1062964968028782625) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981059645553156100) (lf 3424633) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12148170901) (lf 7527055294175667142684) (lf 12148170901) (lf 12148170901)) (node (lf 50033618231379) (lf 17248092168) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 8707610877302113878028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550643859) (lf 954870334661230632) (lf 12550643859) (lf 12550643859)) (node (lf 12685107371) (lf 7379535385880762466334) (lf 12685107371) (lf 12685107371)) (node (lf 1108004270019068054) (lf 945837291111456788) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727732084797) (lf 9003074038853966594068) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 900812294652559497) (lf 3424537) (lf 134153572876356) (lf 900812294652559497)) (node (lf 11879653543) (lf 7527046280379342618640) (lf 11879653543) (lf 11879653543)) (node (lf 2105505) (lf 9371927873127721943092) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 909834881834975265) (lf 778321) (lf 778321))) (node (node (lf 113810124955787) (lf 3342667) (lf 113810124955787) (lf 113810124955787)) (node (lf 11745452175) (lf 7822239225953552613400) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1157559260491448428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 9297978754052024352796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 765700456734605324) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1125976880844701708) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983818330250) (lf 927851487487967304) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 4094074925) (lf 8855401012569777553438) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 909809593067249686) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 134150485868566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1663115) (lf 3506473) (lf 129756465823826) (lf 1663115)) (node (lf 129205167038635) (lf 9371864802941729341456) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 13556596769) (lf 2105565) (lf 2105565))) (node (node (lf 82209907429036952849072140) (lf 3424599) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702701) (lf 9371900836136794882072) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139599) (lf 9372081013107238862932) (lf 44535523139599) (lf 44535523139599)) (node (lf 131957100495022) (lf 82472499068936) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 100615985504407) (lf 963877532305375248) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 9298077833243826683932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 1107974028415385612) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950943320) (lf 135249460641806) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1302559) (lf 1135023667417153620) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 9371927866530652176424) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967070923) (lf 17248337958) (lf 14967070923) (lf 14967070923)) (node (lf 1056893) (lf 9224173768856100552742) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 4630683653) (lf 3514795) (lf 129753781469226) (lf 4630683653)) (node (lf 270365) (lf 6198808649475800924176) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 7822257252446690033710) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1157540564364312618) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479126669) (lf 3424565) (lf 1108000964973756498) (lf 112710479126669)) (node (lf 103915460059277) (lf 9371648634557661675544) (lf 103915460059277) (lf 103915460059277)) (node (lf 1486237360156401674) (lf 9150666026733141884986) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8121032745) (lf 945866983227408458) (lf 8121032745) (lf 8121032745))) (node (node (lf 1466515) (lf 3408241) (lf 1466515) (lf 1466515)) (node (lf 1089973376620331187) (lf 8855148809891132719132) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965201) (lf 141303082745889) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 7453124193896525578252) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462613) (lf 1080971123422527516) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622825) (lf 7527055295275178770462) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 1125988427059118094) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067032763) (lf 111060607123476) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40134926082057) (lf 3440913) (lf 137450899849266) (lf 40134926082057)) (node (lf 3154436103) (lf 6715326490739862650896) (lf 3154436103) (lf 3154436103)) (node (lf 1564849) (lf 8043699249423435006004) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 97867340251186) (lf 14967070935) (lf 14967070935))) (node (node (lf 43432789794827) (lf 3293509) (lf 43432789794827) (lf 43432789794827)) (node (lf 11142112670088899641358) (lf 6641602569237720039448) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551710733) (lf 9371927884122838220872) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1157559258746617938) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 6862999529118679597084) (lf 134702591025301) (lf 134702591025301)) (node (lf 185823505596499) (lf 88519813693448) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 7231925394598193938444) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14698373277) (lf 918841538044854318) (lf 14698373277) (lf 14698373277)) (node (lf 138001528610995) (lf 7896107270340352737310) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 1157554856539291668) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 8707610882799672016918) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 5033271307) (lf 3375389) (lf 8707809066472044118084) (lf 5033271307)) (node (lf 11879653513) (lf 7527055287578597376016) (lf 11879653513) (lf 11879653513)) (node (lf 1728707) (lf 7822257256844736544822) (lf 1728707) (lf 1728707)) (node (lf 761889) (lf 945863682545041476) (lf 761889) (lf 761889))) (node (node (lf 927837190414786698) (lf 3359055) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819226767) (lf 7822257240352062128152) (lf 12819226767) (lf 12819226767)) (node (lf 114912724033677) (lf 9372062994310682837068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 5460866824533992112136) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 30238247673863) (lf 3441023) (lf 30238247673863) (lf 30238247673863)) (node (lf 105015642841239) (lf 7822257242551085383708) (lf 105015642841239) (lf 105015642841239)) (node (lf 46734814781461) (lf 1157532865769537548) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672183) (lf 9224047654872394416142) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478164982626875768844) (lf 1135017070347386952) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8389107757) (lf 9150566932148176764958) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 1098966829831716886) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 9076707893861119770646) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 15944059559941) (lf 3244331) (lf 15838576744) (lf 15944059559941)) (node (lf 1053937981860438154) (lf 9372062961325334003728) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729259970569) (lf 9372062982216054931510) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 17248698450) (lf 1777825) (lf 1777825))) (node (node (lf 97316511015053) (lf 3490139) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686313) (lf 9298140881439586730008) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 9372081014206750490710) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 91268592222216) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 878288798956634136) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 9298113862040845713436) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 747686058359308302) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775554777) (lf 7748308132271480815636) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10551816850933027094542) (lf 1144034165206794330) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228341791) (lf 7822230229749414133804) (lf 4228341791) (lf 4228341791)) (node (lf 16846119115) (lf 141298385092646) (lf 16846119115) (lf 16846119115)) (node (lf 2105597) (lf 111061815083046) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 135251071254566) (lf 90119)) (node (lf 10671546511) (lf 5756068777307456864272) (lf 10671546511) (lf 10671546511)) (node (lf 4228243487) (lf 9371783753541599313964) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1125991174495322145) (lf 6241869853) (lf 6241869853))) (node (node (lf 42333143932933) (lf 3391789) (lf 135255768875116) (lf 42333143932933)) (node (lf 59926672416811) (lf 6641530511643681980440) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 8855337977568157040698) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925315) (lf 15839010924) (lf 1925315) (lf 1925315))) (node (node (lf 6493974569610265067656) (lf 3473761) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174686353) (lf 6198817663272125448220) (lf 16174686353) (lf 16174686353)) (node (lf 14966972559) (lf 9372063002007264231514) (lf 14966972559) (lf 14966972559)) (node (lf 16175177905) (lf 7453367386077380771848) (lf 16175177905) (lf 16175177905))) (node (node (lf 963870386419859607) (lf 918841536568459288) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825541145) (lf 9372026939125384740892) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 1157532865903755278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979483) (lf 93468420816916) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 945849387216158762) (lf 2617368583)) (node (lf 1319065) (lf 7526974222785304559632) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 7896026217641687826484) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 1157559256062263338) (lf 16980353181) (lf 16980353181))) (node (node (lf 918828891648401546) (lf 3350935) (lf 1126029657402867816) (lf 918828891648401546)) (node (lf 130304007577741) (lf 6862900447727854010392) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221707) (lf 9372080998813587701818) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941739) (lf 1098989370558283850) (lf 1941739) (lf 1941739))) (node (node (lf 29139004497941) (lf 3178869) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 7379454319987958022172) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 725160912994074632) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 6124994649384040972300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7969822190145161576596) (lf 878304192522305566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67624193450035) (lf 7896017198347805163550) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068499) (lf 882786895388745748) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134010) (lf 135249863294996) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 110511187435657) (lf 3227925) (lf 1107983372787712050) (lf 110511187435657)) (node (lf 11678318759) (lf 7895918111459421437968) (lf 11678318759) (lf 11678318759)) (node (lf 1548449) (lf 9298113875234985246772) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 1157559256599134258) (lf 17114587351) (lf 17114587351))) (node (node (lf 81605370723245044522893318) (lf 3457353) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702695) (lf 7527082313574408159256) (lf 11879702695) (lf 11879702695)) (node (lf 100344237589254090412032012) (lf 9372062992111659581512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639371844329504812) (lf 141303082745960) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 117110136316053) (lf 3342715) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 725157614727577612) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004367540) (lf 115458116829196) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14698373279) (lf 1144021519816441908) (lf 14698373279) (lf 14698373279)) (node (lf 16845856947) (lf 7896161313535881281566) (lf 16845856947) (lf 16845856947)) (node (lf 8120901717) (lf 1125981278890631188) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 97866601611286) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1155211) (lf 3359007) (lf 115462277578826) (lf 1155211)) (node (lf 1342104577880981547) (lf 9371765723749927010320) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1459212463588810756) (lf 9298077847537477845046) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827037) (lf 1157554859760517188) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 3277139) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703087) (lf 7896125281440327368728) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 9298122900026426048596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16174932143) (lf 76974940848136) (lf 16174932143) (lf 16174932143))) (node (node (lf 47832447049751) (lf 878287698908119056) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 7896107269240841109532) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 945832893064945676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050661371822294) (lf 97866064740366) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12684861589) (lf 1117004870861127756) (lf 12684861589) (lf 12684861589)) (node (lf 16980091067) (lf 8043618178033072422952) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978131) (lf 765703206922960934) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578693311) (lf 93469628776486) (lf 140204578693311) (lf 140204578693311))))) (node (node (node (node (lf 1597587) (lf 3293443) (lf 9076743931454231822374) (lf 1597587)) (node (lf 14966579343) (lf 6715299469142098378768) (lf 14966579343) (lf 14966579343)) (node (lf 12819325111) (lf 9371864818334892130348) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 882798996258062378) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000834017446539126980612) (lf 3162419) (lf 137455463252086) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 7526974227183351070744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118760746287240) (lf 9371864826031473524794) (lf 118760746287240) (lf 118760746287240)) (node (lf 860199) (lf 16510099574) (lf 860199) (lf 860199))) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (node (lf 168229171789875) (lf 6715326497336932417564) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965263) (lf 9372081028500401651824) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9127657480) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759301653) (lf 878288799225069596) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639145) (lf 7527046288075924013086) (lf 12416639145) (lf 12416639145)) (node (lf 9003002017000365523092) (lf 945844441963970574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1702429936701104186) (lf 9076599806370551054356) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 40133315338247) (lf 3326221) (lf 882803390479368242) (lf 40133315338247)) (node (lf 12081004712) (lf 8043483056850111528976) (lf 12081004712) (lf 12081004712)) (node (lf 499745) (lf 7822320306140008218676) (lf 499745) (lf 499745)) (node (lf 8523604059) (lf 882803388063301665) (lf 8523604059) (lf 8523604059))) (node (node (lf 17043571204107) (lf 3473729) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812884109) (lf 7822131139562495524888) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634004080183119200394) (lf 9298077857433082495048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056427) (lf 1126010968322555978) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122309) (lf 3252619) (lf 46732801122309) (lf 46732801122309)) (node (lf 11363716799950966136852) (lf 8855211860285916020764) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027399313) (lf 9127075848) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 7231871351402665394188) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10671595659) (lf 963877533244899358) (lf 10671595659) (lf 10671595659)) (node (lf 103916399648939) (lf 9150404802561591132190) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568621101266) (lf 10805739540) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2072701) (lf 1098959680724336660) (lf 2072701) (lf 2072701)))) (node (node (node (lf 109961364504713) (lf 3211543) (lf 115461874925636) (lf 109961364504713)) (node (lf 10920724719606218145800) (lf 9371657637358869921808) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 2105529) (lf 9371909858729212428340) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 13153894433) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938927759) (lf 3244363) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745452199) (lf 9297969744653746339864) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 9371900864724097204300) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 141303753916520) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087250813074) (lf 3441021) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424633159703) (lf 7527091322972686172188) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 1157507577001721868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 135249326424076) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590655541386) (lf 918841538850160698) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 4094124085) (lf 9298113863140357341214) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 10066599958) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 115458787917846) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11476787339) (lf 3211559) (lf 135253487173706) (lf 11476787339)) (node (lf 102816082665643) (lf 9298059812248247402512) (lf 102816082665643) (lf 102816082665643)) (node (lf 112163609419970) (lf 9298113876334496874550) (lf 112163609419970) (lf 112163609419970)) (node (lf 1826977) (lf 1107993271278157892) (lf 1826977) (lf 1826977))) (node (node (lf 44531361882121) (lf 3424597) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288670225) (lf 7896161310237346398232) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 9150666041026793046100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114456239) (lf 6567707497755597504520) (lf 17114456239) (lf 17114456239))) (node (node (lf 87421443301523) (lf 878304191582781456) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 7822338307344378200092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530389) (lf 1157554856002420748) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050111280234678) (lf 9530310670) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14832607389) (lf 963886881576763476) (lf 14832607389) (lf 14832607389)) (node (lf 12684992669) (lf 9371846801737359360040) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844770185290) (lf 882796797234806822) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445881521099733975230) (lf 9224137740059081523238) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 111062083518506) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 7895891089861657165840) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 9372026947921477763116) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 909820594022334506) (lf 14832853197) (lf 14832853197))) (node (node (lf 112710479093899) (lf 3309875) (lf 1098989367538286666) (lf 112710479093899)) (node (lf 12684992683) (lf 8043483061248158040088) (lf 12684992683) (lf 12684992683)) (node (lf 50033081294923) (lf 8855419042361449857082) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161865) (lf 16778272890) (lf 7584161865) (lf 7584161865))) (node (node (lf 1237139) (lf 3342701) (lf 1237139) (lf 1237139)) (node (lf 133603213615283) (lf 7822131141761518780444) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448785) (lf 111061479989322) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 137448081276936) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107210760) (lf 954870333855924252) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 8043555122140730982430) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 1157559254183215118) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204713140443) (lf 8707745989688981749780) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 40133852209157) (lf 3260687) (lf 129754318340146) (lf 40133852209157)) (node (lf 1368103) (lf 6346391609265000529936) (lf 1368103) (lf 1368103)) (node (lf 96718788214909369626001440) (lf 9371846808334429126708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 909824992068845618) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3178821) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770743847) (lf 9150296712871999160344) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388921925) (lf 9298113886230101524552) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 1062964971585765458) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443154611) (lf 7600842270470639566876) (lf 16443154611) (lf 16443154611)) (node (lf 1522266157846528083) (lf 909815644542287880) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 93467883945996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127507) (lf 918841537910636588) (lf 14698127507) (lf 14698127507)) (node (lf 138001394393259) (lf 7527109338470707314718) (lf 138001394393259) (lf 138001394393259)) (node (lf 1108007568621101206) (lf 945844442366623764) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727732019261) (lf 9224480003735157653524) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1138699) (lf 3473689) (lf 135253084520516) (lf 1138699)) (node (lf 12416524455) (lf 7600833256674315042832) (lf 12416524455) (lf 12416524455)) (node (lf 9445588753034933305504) (lf 9372026952319524274228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778273) (lf 909834887673495620) (lf 778273) (lf 778273))) (node (node (lf 113811198697611) (lf 3391821) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105872015) (lf 7896026202248525037592) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629963) (lf 9371927886321861476428) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416012) (lf 1157560360003092588) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 17044108140551) (lf 3359103) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107859607) (lf 9371765730346996776988) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 801729253753634828) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672243) (lf 81373390077966) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 981886983952547978) (lf 954873085252239432) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 4094074909) (lf 9150548917749667250206) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 945844442500841494) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 135249997512726) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13624500363) (lf 3522857) (lf 134154512400466) (lf 13624500363)) (node (lf 129204227498123) (lf 9298113855443775946768) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 9298140897932261146678) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810593) (lf 13557309514) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072136) (lf 3473751) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879702697) (lf 8043744270026546003992) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 9298140915524447191126) (lf 52232104534031) (lf 52232104534031)) (node (lf 139654084542638) (lf 7748308125674411048968) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 118208171548823) (lf 1135014318145765392) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 9371864809538799108124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319253) (lf 1125988426924900364) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950812216) (lf 137448483930126) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696838159) (lf 1144030866671910996) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 9372026945722454507560) (lf 1564735) (lf 1564735)) (node (lf 16846151899) (lf 909818394999078950) (lf 16846151899) (lf 16846151899)) (node (lf 1056889) (lf 107763280150566) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1006706695) (lf 3547567) (lf 134151828045866) (lf 1006706695)) (node (lf 270361) (lf 6346382602065745772560) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 9372026949020989390894) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 93469293740074) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552868493) (lf 3424567) (lf 1126015363751673938) (lf 112711552868493)) (node (lf 130304812884139) (lf 6346391613663047041048) (lf 130304812884139) (lf 130304812884139)) (node (lf 1486237360290619402) (lf 9298239979323086733370) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 66528037642313) (lf 1157540566511796298) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1728659) (lf 3441009) (lf 1728659) (lf 1728659)) (node (lf 1089971177462849682) (lf 9150296715071022415900) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027448525) (lf 141303619682337) (lf 14027448525) (lf 14027448525)) (node (lf 16309182643) (lf 6567707499954620760076) (lf 16309182643) (lf 16309182643))) (node (node (lf 119307280507029) (lf 1135014318951071772) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 7822203200455068467230) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151126) (lf 725162013311025172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578857147) (lf 115458653700116) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 79790579942186610048679940) (lf 3457297) (lf 909824988243640370) (lf 79790579942186610048679940)) (node (lf 3691307015) (lf 6862900443329807499280) (lf 3691307015) (lf 3691307015)) (node (lf 1564833) (lf 9298077846437966217268) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 141299190399026) (lf 14967070927) (lf 14967070927))) (node (node (lf 43433863536647) (lf 3342661) (lf 43433863536647) (lf 43433863536647)) (node (lf 97318524510375) (lf 7527046284777389129752) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 9150666034429723279432) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 1108000967859552338) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058197) (lf 7379508363183486566428) (lf 12685058197) (lf 12685058197)) (node (lf 120410953392339) (lf 141296371826696) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 97865930522636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12550660243) (lf 954870335063883822) (lf 12550660243) (lf 12550660243)) (node (lf 12819325099) (lf 7600977379558972555294) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 1098959680723755028) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 9224119716864478986262) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2885804043) (lf 3391773) (lf 9002956971651933814852) (lf 2885804043)) (node (lf 12416524425) (lf 7379508356586416799760) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 107762944901188) (lf 729169) (lf 729169))) (node (node (lf 927837191354318991) (lf 3440975) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7010555477762724118670) (lf 7822320290746845429784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 9372081008709192351820) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399170220) (lf 6124949611188743929864) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47830433718279) (lf 3473791) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802505322675) (lf 8855274910680699322396) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135158293) (lf 10805673996) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 6272640660667535507470) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020239958036) (lf 1144024269602144328) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8389107741) (lf 9372026940224896368670) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 1157559254720086038) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 1062931982680129558) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 42332338626565) (lf 3260715) (lf 16375513192) (lf 42332338626565)) (node (lf 1053944578930204810) (lf 9372080975723843518480) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12101532535098593321028) (lf 9372080996614564446262) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105553) (lf 852001) (lf 2105553) (lf 2105553))) (node (node (lf 114908697059469) (lf 3318163) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686289) (lf 9371927857734559154200) (lf 11879686289) (lf 11879686289)) (node (lf 14027448463) (lf 9150666044325327929434) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161132188794928) (lf 93467615510536) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782210711) (lf 878296495538143256) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 9371900838335818137628) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 765700456868823054) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 7231871355800711905300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960966121102950414) (lf 1117024662070427760) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 8523341883) (lf 9371765739143089799212) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 1157554857747251238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105593) (lf 115459861659686) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 141837671120900) (lf 3227907) (lf 137450094542886) (lf 141837671120900)) (node (lf 12819095703) (lf 5829855753602429288464) (lf 12819095703) (lf 12819095703)) (node (lf 8523341871) (lf 7527172396562072010796) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1125991177113255974) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217674757) (lf 3457325) (lf 137454792163436) (lf 42334217674757)) (node (lf 33538124898317) (lf 6715317487938654404632) (lf 33538124898317) (lf 33538124898317)) (node (lf 118761216090308) (lf 9298059835337991585850) (lf 118761216090308) (lf 118761216090308)) (node (lf 1990851) (lf 17248911468) (lf 1990851) (lf 1990851))) (node (node (lf 7674638256168252850316) (lf 3490145) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 6346391615862070296604) (lf 1466419) (lf 1466419)) (node (lf 999913480378728590) (lf 9372081016405773746266) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16174948529) (lf 9076680864566774104072) (lf 16174948529) (lf 16174948529))) (node (node (lf 963870386419851410) (lf 954870333587488792) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639529) (lf 9372062967922403770396) (lf 8120639529) (lf 8120639529)) (node (lf 8117540287063797563540) (lf 9529729038) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827377979451) (lf 9002776801278559600660) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 1098971775352242218) (lf 2617434119)) (node (lf 1319057) (lf 7600761199080276983824) (lf 1319057) (lf 1319057)) (node (lf 516129) (lf 9371765743541136310324) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 1107978977626996778) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453707914) (lf 3375425) (lf 1108019656671527016) (lf 918828892453707914)) (node (lf 12684992653) (lf 7379409281792660979736) (lf 12684992653) (lf 12684992653)) (node (lf 120410416439435) (lf 7600977402648716738632) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 1157559258209747018) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 3277173) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834773) (lf 6641602571436743295004) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948557) (lf 1157506477221642248) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 6567716507153875517452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7969822190145161576584) (lf 900827138461597726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67623924949035) (lf 7527091324072197799966) (lf 67623924949035) (lf 67623924949035)) (node (lf 122609976631447) (lf 882794047583322132) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034554964132026) (lf 137448886583316) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 110512261177481) (lf 3277077) (lf 1125997771565629490) (lf 110512261177481)) (node (lf 12215189671) (lf 8043492064049366286352) (lf 12215189671) (lf 12215189671)) (node (lf 2105533) (lf 9371900851529957670964) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 1107983375673507890) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365067) (lf 3490121) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702671) (lf 7822230218754297856024) (lf 11879702671) (lf 11879702671)) (node (lf 100344827939109294114947084) (lf 9372081006510169096264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441399271468) (lf 141303619682408) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 9371756723147742019612) (lf 30239992635415) (lf 30239992635415)) (node (lf 133604958691475) (lf 1157503178955145228) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135041812513849524) (lf 9396092940) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14698373267) (lf 954870335600754742) (lf 14698373267) (lf 14698373267)) (node (lf 16845856939) (lf 8043735266125826129950) (lf 16845856939) (lf 16845856939)) (node (lf 5973385241) (lf 1157518572789252118) (lf 5973385241) (lf 5973385241)) (node (lf 139105067180253) (lf 8707664925995200561174) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11476770955) (lf 3408159) (lf 13556842570) (lf 11476770955)) (node (lf 1342097980676988938) (lf 7527109330774125920272) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1459212463857246212) (lf 9371864823832450269238) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827033) (lf 1098986069003108385) (lf 1827033) (lf 1827033))) (node (node (lf 44531361898509) (lf 3293523) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288703017) (lf 8043699234030272217112) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 9371909876321398472788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114685647) (lf 9076428662987640897544) (lf 17114685647) (lf 17114685647))) (node (node (lf 47832446984199) (lf 878288798419763216) (lf 47832446984199) (lf 47832446984199)) (node (lf 135802505322663) (lf 9298059818845317169180) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 945844441829752844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822262) (lf 107761669537806) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14832345237) (lf 1135019269370642508) (lf 14832345237) (lf 14832345237)) (node (lf 12685058221) (lf 9297996775047603634216) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 801732003941990438) (lf 67626341195859) (lf 67626341195859)) (node (lf 17114783967) (lf 7453250308979743342630) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 13020315786) (lf 3318163) (lf 97867943788586) (lf 13020315786)) (node (lf 14966841503) (lf 6862873421732043227152) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 8043744281021662281772) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 11408850977) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136196747268) (lf 3195187) (lf 945866979402203210) (lf 81000834017453136196747268)) (node (lf 11068532865974057410572) (lf 7600761203478323494936) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 118761216090248) (lf 7896161328929044070458) (lf 118761216090248) (lf 118761216090248)) (node (lf 974887) (lf 17248993398) (lf 974887) (lf 974887))) (node (node (lf 1220755) (lf 3178861) (lf 1220755) (lf 1220755)) (node (lf 168229171806259) (lf 7379409283991684235292) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465169) (lf 9372081032898448162936) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 878300893853155356) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 7600833264370896437278) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834291348) (lf 88520216346638) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1702428837122097210) (lf 107762072190996) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 40133852209159) (lf 3162383) (lf 111062620389426) (lf 40133852209159)) (node (lf 1409192) (lf 8855139796094808195088) (lf 1409192) (lf 1409192)) (node (lf 466993) (lf 7896107282434980642868) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 882803394304573490) (lf 6376087583) (lf 6376087583))) (node (node (lf 43431850270731) (lf 3506497) (lf 43431850270731) (lf 43431850270731)) (node (lf 8707709976289488486540) (lf 7895918115857467949080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634058123378647646346) (lf 9371864833728054919240) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 1157562556744679498) (lf 1925323) (lf 1925323))) (node (node (lf 10182981046451145187332) (lf 3375481) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416622771) (lf 9371720694350722990108) (lf 12416622771) (lf 12416622771)) (node (lf 16174948497) (lf 10805641224) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 91268860657676) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12550660253) (lf 981891931754414110) (lf 12550660253) (lf 12550660253)) (node (lf 12685107379) (lf 9297978755151535980574) (lf 12685107379) (lf 12685107379)) (node (lf 999917878962176150) (lf 17248190484) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727732084845) (lf 1107966880113295380) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 109962438246537) (lf 3277079) (lf 13154189380) (lf 109962438246537)) (node (lf 89464347826477860678582280) (lf 6420241635954756255760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1450145) (lf 9150566944242804670516) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 13154656324) (lf 778333) (lf 778333))) (node (node (lf 113810124972175) (lf 3260747) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904783) (lf 9371756720948718764056) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849541) (lf 9298122895628379537484) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 137447141605409) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087519248530) (lf 3473789) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855638) (lf 7822239228152575868956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206032956583854226) (lf 747686058225090572) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440148023) (lf 137448349712396) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952629906) (lf 954870335869190202) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 4094124061) (lf 9371900839435329765406) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 10805755926) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 10067181590) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13624270987) (lf 3424553) (lf 137452510462026) (lf 13624270987)) (node (lf 96218878664843) (lf 7600977371862391160848) (lf 96218878664843) (lf 96218878664843)) (node (lf 116561655931074) (lf 9371900852629469298742) (lf 116561655931074) (lf 116561655931074)) (node (lf 1810649) (lf 1126007667169984545) (lf 1810649) (lf 1810649))) (node (node (lf 82208726765350394861289480) (lf 3539285) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703081) (lf 8043735262827291246616) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 9372026969911710318676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654084772046) (lf 7231790284410349322248) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 100615582834835) (lf 900827137522073616) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 7896125283639350624284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785989) (lf 1098966829160628236) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 129751902421006) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 981901280086278228) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 9371864816135868874792) (lf 16980091053) (lf 16980091053)) (node (lf 16846135515) (lf 11140382753) (lf 16846135515) (lf 16846135515)) (node (lf 2105473) (lf 97867675353126) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1409392645) (lf 3449251) (lf 115460130095146) (lf 1409392645)) (node (lf 1318945) (lf 9371630615761105649680) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 9372080991117006307372) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 1157536166317735978) (lf 16980353243) (lf 16980353243))) (node (node (lf 112711552835723) (lf 3326259) (lf 1107996566927245386) (lf 112711552835723)) (node (lf 11611234445) (lf 8855139800492854706200) (lf 11611234445) (lf 11611234445)) (node (lf 1486237360290627659) (lf 9150566947541339553850) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7584161833) (lf 17249026170) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 7895918118056491204636) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965257) (lf 141301337702433) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 6272532573176966791180) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107194376) (lf 963877533110681628) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622837) (lf 9371720695450234617886) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 1107974028549603342) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204713140411) (lf 9076680871163843870740) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 22541666230281) (lf 3375377) (lf 134152364916786) (lf 22541666230281)) (node (lf 3154452519) (lf 6420178585559972954128) (lf 3154452519) (lf 3154452519)) (node (lf 1564861) (lf 7822338320538517733428) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 1157536166854606898) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789811215) (lf 3227973) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841409253391) (lf 9297870665461944008728) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 9298122893429356281928) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 1098993765584617505) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622741) (lf 8855220867485170778140) (lf 12416622741) (lf 12416622741)) (node (lf 185823237144659) (lf 945844441561317384) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 7453250294686092181516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550643851) (lf 954870334929666092) (lf 12550643851) (lf 12550643851)) (node (lf 16845873339) (lf 7822257243650597011486) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568553951382) (lf 1157540562887917588) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366109) (lf 6567788570245471715350) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1006739467) (lf 3490073) (lf 137452107808836) (lf 1006739467)) (node (lf 11342766217) (lf 7895981161854204739600) (lf 11342766217) (lf 11342766217)) (node (lf 1614019) (lf 9372062981116543303732) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 945863679390810145) (lf 761945) (lf 761945))) (node (node (lf 783713206245908618) (lf 3490125) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819226791) (lf 9297978751853001097240) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 9150666036628746534988) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399415980) (lf 1126034058066739316) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 7379535384781250838556) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995625029) (lf 882782497342234636) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775538359) (lf 6567716508253387145230) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286173) (lf 963880284506996808) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 9298122870339612098590) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 141297311350806) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 137449020801046) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1155085) (lf 3162411) (lf 135254024044626) (lf 1155085)) (node (lf 129205167055019) (lf 8043744265628499492880) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333745221) (lf 9371927874227233570870) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777873) (lf 17248632906) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849055752) (lf 3359067) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702673) (lf 9298122867041077215256) (lf 11879702673) (lf 11879702673)) (node (lf 1504253957957607438) (lf 9372026971011221946454) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139653681889454) (lf 9224047651573859532808) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 118209782161559) (lf 1144021517400522768) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 7896161312436369653788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 1157562552583929868) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445145505848) (lf 7231799298206673846292) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882882575) (lf 1135024766928781398) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341815) (lf 9372080988917983051816) (lf 4228341815) (lf 4228341815)) (node (lf 14698569931) (lf 1157536166049300518) (lf 14698569931) (lf 14698569931)) (node (lf 1056881) (lf 7748515307749944885286) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1543577607) (lf 3383707) (lf 135251339690026) (lf 1543577607)) (node (lf 270353) (lf 6420169578360718196752) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 7379517383576880857140) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 141298653528106) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552966797) (lf 3391803) (lf 9003074072938827055186) (lf 112711552966797)) (node (lf 130303739125901) (lf 6420178589958019465240) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416455883) (lf 9372026955618059157562) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 111061479784522) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161436819) (lf 3457393) (lf 14161436819) (lf 14161436819)) (node (lf 1089973376486105234) (lf 9297870667660967264284) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448521) (lf 725156514947497992) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507017) (lf 1144021518205829148) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 6715425577628246376478) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822102) (lf 1157507577538592788) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140204578791611) (lf 9932963860) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 79791760605864921497911300) (lf 3490065) (lf 945853785262669874) (lf 79791760605864921497911300)) (node (lf 10846928735012546469894) (lf 7379409277394614468624) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 2105535) (lf 9371864822732938641460) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 1062947379399721010) (lf 17114587355) (lf 17114587355))) (node (node (lf 43433863667727) (lf 3375433) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 7527055291976643887128) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 9298239987019668127816) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722466349) (lf 1126015363751493665) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 3244411) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443220149) (lf 7527082315773431414812) (lf 16443220149) (lf 16443220149)) (node (lf 133605092925651) (lf 1157554855733985288) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664330421) (lf 107761535320076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14698143891) (lf 963877534318641198) (lf 14698143891) (lf 14698143891)) (node (lf 16845889723) (lf 7896125284738862252062) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 1098966829697499156) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 93468555034646) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 5033287691) (lf 3440925) (lf 9076743947946906239044) (lf 5033287691)) (node (lf 828759099802173576) (lf 9371756716550672252944) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 46734412161093) (lf 9297996782744185028662) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 141300398358596) (lf 729121) (lf 729121))) (node (node (lf 927837191354310794) (lf 3457359) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288719405) (lf 9298059816646293913624) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 9372026966613175435342) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175161551) (lf 6272523563778688778248) (lf 16175161551) (lf 16175161551))) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 9371783744745506291740) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 17248124940) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 91268994875406) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020239958028) (lf 954875284275494988) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107381) (lf 9372062969021915398174) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 1107974029086474262) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889919) (lf 9076861016248450646038) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 24740957921293) (lf 3309867) (lf 16509747304) (lf 24740957921293)) (node (lf 1053944579064422538) (lf 5829873772398985314328) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12101532535098593320968) (lf 7527172404258653405242) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1712289) (lf 1319016) (lf 1712289) (lf 1712289))) (node (node (lf 97316511015049) (lf 3375457) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686381) (lf 9372026936926361485336) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 9298239996915272777818) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161131920359472) (lf 7231925392399170682888) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 819742003801809042) (lf 878297595049787416) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 121510330671253) (lf 801729253887852558) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315055288) (lf 91269397528596) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10551960982613844549654) (lf 1144046259834699888) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4228309039) (lf 7527109346167288709164) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 1157559255793827878) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 11140923430) (lf 2105585) (lf 2105585)))))))
set_option maxRecDepth 524288 in
private def p36723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c17791f30242477c8fb8779126224cc40a88171292247438086590a361f0453283dd013a47aa8fbc7ff0ff61a9436a87f90ffa31ec33e86790b8a172463791ef18c5477e8f981210d4a1fec3fc87fd18f631f44e5844d088e1c843928c2723be0d0a8f9c7f90ffa31ec6348be3070e14c43ff87fb0d4a1b5436b91e918fa1fbc33c8453089a47cc63791f723f21de43928c2723f634f48fa8a65006e2b640a281a8a3eb19f4229845123e947ee3fc87ff18f20bbc3fe8c7b070e47a435c87ef005209444378871102e206448e88550e02198428b851b032e318c532804515b147e63f787fb0ff231f43fe8c7b23d214c46348be3070e47cc63786a5139616fc639853f0d1147de3fc87ff18f20bbc3fe8c7b070e1fec35286d50dae47a435c87ef0cfa114c2288933126e205c40c891d10e21c04128851b005229948fac09d021547ce39185c50c121de42b39161126122ee47e88baa3bf1c743444c698ffe1fec35286d70ff21ff463d8c7d1396111c21f91f10d121c7438c8229184e1c948ef91e518d1477e35287ff0ff61b5c14f91dea3e31c3c34451ef88d2121a8f6c7fb0ff231f43fe8c7b18de1c8c8ef4859903a21628f5c1f116a947a63fc87fd18f61ffc3498c7898ef3a8476887f90ce619ac2fe8eb10bd231da6e1cdc30ee236e2634c3c918c12ec663486371761479e30881e0a3cb3b6471283a71c89478e08d800ea3c343f449851d5a3aa2d528eec67308a6111c8ee51df8ff219cc2298447183247545aa91dd821e07c28eac7f90cf2114c2268447023604540878343034a3704613812515b130663fc89cb001e35c460c806b23aa476e12b8246a3b30abc8ebc071001d365635687a6983337fc3fc8451087e01c40358e251b2a0b7415b8c18a3ab36543fc867d08a611446a0810901c629928e9c71b078a046c19051d180be1262861c7112185473e03581d4a39b1ffc3fd86a50da9472e29d91c9800e239448b8808a38f0f140e551858ffe1ff43fc91850ddd47160c591c3800e01044008821927620828e0c11d237f01ac00751bd8bd214e28ddc7f50b7e18a433151b9a2d207828dbc97b036f06dc0d9800ea36b0e641ca8230a3670194052517d80ca45f28d8c7170641458e33191630ad146b633191ad0fad46be3319101235b457447f51ab836a06e400751a9902a226419651a785ea090412f495592aa255c4a351a584460f8c2068454a347160c8d0c10f0299467e20a824122ee43428cec70d0d11466e17982ae9e47019400741d18d1a3c8a0e7c1d10012073a8ccc4570a3e18f48c791830d02127c2ea8470a32f14ac24751538ffe454a6adcd591ab611528cac66b0cda11528c9c4690c36139a8c8c5d5091d1c263ff8708a31f184c30a8470a31b1c4c884518b893e141a8c4c10f0291461e4548434a30b1a0c3b251838a3e141a8c0c0730a0d45fe22b846ea2fb08a4052517b88ae11c28bcc70b0ecd45de1ba91758e2e0c7a8b9c065014145c68ae885aa2df0e9c187516d903a242a868c24106d9229e20188a6909b4344426516b902e24ca8b4c66310ba252c48051658bfe45928b3c94b1109459631485bb0a66198c2b29163920245864a588ea920f206c4838662a2bf0f6c44448d78cce141a444c60d0d820a3c26488891212235a453c37b0ea210d488088a722bb255c4aa515b927a21328acc94b1131455e2ed877ea2ab019c00751538a561c228a8c6a70db5453e1dd8359229b1c6c190514b8d4e1b628a4c225224219e422a514783c20cb442f9145926a226a8a1c7130d1145061f382fb08a9068e11281a2a27f11a4248513d8d4e1a2289dc6ad22730b5c3f186f6a26f18843e851358fc61bc2899c33722630954118512f8d0e003a896c399225144ae48b887ca2531764890512786660522892c4992183430413451238e361a220d3c2250bba069a890c225034d447e22b800ea23b14e424d911b919a238a4a1c8fd1285446635a8688a22f1c4c22b9108a22b1ac43444833925a20ca3edc7f10c661f6a889c5970b26198a888c113001d443e22b910d8e364422885c6b1078609fa884c6ad0d11441e3ee876c898b125426251058fba1ab437751038966126a880c7f10fb543fe3f98611086a078445490fd9296217287dc8e3127f24b449f50f980ce0a5c05048f18e2e1a22473c95711e1236e48c895711b5203e29c88e70e5e203c49450f790ee243e49d890ea1eb21dc401890f0d8d43ce1a08232909f245c42750f18cfa114c228809d020d433e38a90cea1df431c24e4807900e001a876c061093a43ae860826a9103017415b826a9027204c44050e990fe2036003880f101920c649e8830919b24b446650d78ffe1fec86b50e788b2134c23850e5a176238286dc7ff0ff6436a421c93b1085438e392872321c30c348698538a1bf23f447350dd922e239286dc2990dad4366086800ea1af134436a50d58a760c3c869c8e711fa2252868c93d111d433e3fe87f9089a10fc3b287670b520db2866c1291b81209e49d8826a197245c44950c98936431e00388cd125a201a862c0610935430e3fe87fb066a1d0a860c87f217f23f446850bd919642ee49d88b4a173018c07c80daa16f047c19050b5822e003a859c063001d21ee496887aa1631d941b185ae90db24f443650af8ffe1fe416686f0a15b145c17786a10dfd) (ReplayFast.packedGroup 6 0x1ff463d828d18c61a742e4842f0ff631f433e86731d8a1af435d8bfd18ce31842778077013a027c5328b5523f62302630c7f90ffe31e43fd8c7d085e1ff463d828d18c61a7476286bb18ce1af45fe87210cba17242c1857118c201dc269809d013e31dc5328b550e1a23043a1838723e531863fc87ff18f21ff463d828d18c61a746dc87fb18fa10bc76286bb18ce1af45fe89cb0cfa19e4339845308a2113422382af09d607c403a8b5518c22b6490081a498c31fe43ff8c790ffa31ec1468c630d3a17243f78389024a1de46138937045220645f1887105de00ec128465d8ff20a344e5846f0cb92ec65fe87bb8d7a3b1232ec7f918de19cc33e842f0ff21fec63e87ff18f20a34631865d18ce13bc03b87fd18f61a7476286bd17fa027404f8a6516aa47ec630465d8d76117c732428d8ff2272c33e8679051a00a432e87bb08e212423ddd1e908ba10bc3fc87ff18f21fec63e865d18ce1aec68d85130c1a0a3401487fd18f61fbc228844d1d8a1a7c5f1825f04921eec03b8065099231cc46a88151202246c3318bb114ca0bc437e4bb18ff219f42298451021203440668bb08f771fe432e8c67051a00a433e845308a2042c3dd8a64a3d30a3401486790cfa124232ec28d005219f433c913f0ff21ffc63c87fd18f619745f1869f070e0a34014842f0ff631f44e587ef0cfa19e43398453089a31bc39185c50c121de4498881511d647a435e8bfd23ea299401b8ad903524484090810d0ad2117427291d909dd47a63fc87fd18f61ffc63c865d17c61a7c8f4465d851a00a421787f913961ff43fd867d0cf219cc229844d088e19748fe8ed3092211a46378749068236ec0d48ad9024e062c5aa8dd903e20254900c115001d47fe00a8462a3fb10bc3fc87fd18f61fec63e89cb0cfa19e433987210e461c946378c2708d2163c27284ef027e4766034800e8cbb0a34014867d0cf2197424851d5827e003a639c28d00521fe43fe8c7b139619e4229844d0b962b640d48139001d23063fd87f918fa0f74308821f0ffa31ec3f788c098c31fec3fc8c7d07ba184410f87fd18f61fbc39185c511831de48ff89308cbb1fec3fc8c7d08d231bc3fe8c7b0e461ffc63c828d00521af45fe842f13961144226844704be08a41248749059a0abc04b809f23aa003a146c42f0ff21ff463d87ff18f21fec63e867d0cf2197434f8be3051a34fc24886bd0d762ff4633822908d2309c3a487251a810a363fc87ff18f21ff463d865d0d3e2f8c3fd8c7d0fde2304024804715b2299410e851b051a319c35d87bb00ee03dc41f881b12461bf23ddc7f90ffe31e43fd8c7d0d7610bc4e58451088e35b4040808316aa2ff48ee91d8851b1fe43ff8c790ffa31ec32e869f17c6011c532804915b231cc460842f139619f4339828d09de13ac23487bb18c22ff403f8b5523ba47b6039800e98c31fe43ff8c790ffa31ec34f8be30ff647b411487488f771fec3fc8c7d0ffa31ec6378723085e1ffc63c8d6d1ae21af43a4822917f90a363fc87ff18f2146c3fe8c7b0b96087421787fb18fa272c3f7807701ee20e441d8815102e2174442894910a6065c09091f716aa027c04a8bfd001e047408d81b30d7a0f6c14691eb1c8231841d387baa3ef1fec3fc8c7d0c220f740ef465d885e1fe43ff8c790ff631f433e867323d21af435d8bfd18ce47f48fb865d09de01dc04e809f14ca2d5410f82f10c220f7432b883923ff205442e81dea3fb1fe43ff8c790ff631f435e8bfd0ffa31ec8fdc38707062f8c1148c26a3ef34f43fc87fd18f631bc2e287fb18fa1c8c3f78779126e206443887ff18f247a435e8bfd11823b1c128874923e708a45f1465780ee0274532821f0cad47a62178ec498e70e1c1c48be300922b62460c2ef05e22f8c0238a648cbb10bc3fc87ff18f21fec63e84690cb3319c35d8ec48caf146c07b447d832e2304428442fa3d21a9435c87f90ffa31ec3ff8c790ff631f43f786790ce619ac36b86d50cb210bc32b865d0b7e17142e485cb18e631bc6318ad908d216142c38721028605145aa874307ba1c2c3e085b11292066440a91f5123629941788700885f19643ff87fb0d4a1b548f487f90ffa31ec63e86790ce647cc090842f0e421c8c3928c6f184e16140a2814708ba11a456c8b5518c6087430883dd08fa230640a885d03b911f63fc87ff18f2145c460847c885f47cc09091e90d721fe43fe8c7b0ffe31e43fd8c7d0fde19f4229845123ee2d5410d861107ba477c3e0842f070e0e244a4895117c62b6440a881b1236218438081e10a2e146c03b8c6314ca012408551f7a3e604843ff87fb0d4a1b5436b91e90d721fe43fe8c7b18f21fbc8fb8779126224cc49c8815102e206c4a4891d10ae47ec56c821d032e00a48fa8a6505e2146c38051fb8ff61fe463e87ef028605046378c270c1247e61eb87c0a3ef0e241c18ad90282309a8f9c6590ffe1fec35286d50dae1fe43398453088e47ac8f98b55013e07c28f9d1e90d721fe43fe8c7b0ffe31e43fd8c7d0fde19e4229844d0c220f743e091df129210bc1c38389102a2f8c56c891b03521c04024851718c547ae3fc87fd18f61fec63e86790ce61c84391858918dd477e1ee86110ef21f044988c699296252232cc7ff0ff61a9436a86d723d21ae43fc87fd18f631e463e87ef0ce6114c2238c6917c6)) (q (ReplayFast.packedGroup 6 0x113421f85cb0f6a04945ba8065172e205444c894906560c1c52684351156205c49987750e9606dc0078c8d022a0c241b8828c949b1fe43fd8cdd0fde29345e081af0362323466a83a50c061ef2526c7f913d20fec5264b978ffa1fe466d83830ff633741eb87ff19b20bc410f89e90fde22a421a81b7001e32340d583fb17811ed63fe87f919b6172c1c187fb19ba0f5c3ff8cd90a360bc410f865d00ee1fbc3358453087e0cb444c88151072214445480f3032610d4055815303ea08545e0465da39a1ff43fc8cdb0ff633743ff8cd90ce6114c228844d088e1ed434e869f195e2fbc4728a730cba087c5cb82af045230fc1eb8c6103e22dd460c83830052012457585cb024a065c196915910a131863fe87f919b60e0c3fd8cdd07ae1ffc66c869f17de1a746578121065a226440a885118c200a40248aeb0b96065a630c451089a306612f8bfd8d6242ba5cbc65d0ff21ff466d87ff19b21ed434e8caf0d3e2fbc4728a73239a1fec66e867308a6111c60686bd1ada3b4c03f8b7521e607c232ec7f90ffa336c3ff8cd90f6a1a74657869f17de239453991cd0ff633743398453088e1c943918c3f199a08a4606865d16ea051c0f848e58cfa114c2288047021522d60d48aea869337f41b7834905191ed622391cd08a21fe43ff8cd90ff6337476286bd181a0abc4f487b51d8e1ebc76886b522321c4c766868f215e37ea401c89311ca0c2c3a785368f6b111c8e684510ff21ffc66c87fb19ba3b1435e8c0d055e27a435886890e421fe43fd8cdd239a3b146b589e90ffa336c33c867308a61134223870d0e1e3b445c187b5187e1d24401858303e236e4118846d16ea049457580490351200e2a983831d621fbc33c86730b0e397c090801908ce0cb445a88991006205447089310a6e16fc3bc4b838e1e3ac43fc89e9068236e439c8471199a156c72f4ad997de1a7c7634a4d836e323248fc7ff0ffa1fec3a186830da9246e42e894b10a11c0640c891e8cbb075c14086bd00fe02a46b6442f82a60a340ab865d02420df43ff87fd0ff61fe43f7867308a6111c217872112362f845ee8bdf0d3a477c3bc8b21126607c440b891d0e020bac1788b970132293248dc42f0e42054c14681570cba057c090837d0cd6114c21f821515b22e0c39c891a97b31ff43fc87669237054c3fe87f90ece01ac48d8bd917c704740074bd98ffe1ff43fc87ef0cf219cc33585870b62117467b8cf90d3a2f3e3bc8481176324dc462c92111892e0e0a9828d0ffe1ff43fd87f90cf219ac3a1870b0e1e1c442d88cf719f21a7471e834b1d992b66390828d02be054c090837d15b21ffc3fe87fb0ff21fbc0938cef19e633c434e91de95b31ffc3fe87fb0ff219e4339866b08a6111c3a086830e161c3c2d88cf719f22e0c34e81f11d8a299615586d6885f054c14681570cba057c090866b08a610fc2178ad914ca085256cc7ff0ffa1fec3fc8be117ba2f7c5e7869d0e463b1a532c28d0242054c0ab815f0cba10bc3fc844d088e299408d81ab06862b645be8125188d2b660948127168d29960a9806b051a057c48d800e93971c5c3b3491b8ff219e4335845b0b5e27e2460c1ab001d19763ff87f90cd6114c21f85170a32142c5ee8a7919be033c10a442f8cf219cc2c784570b121ffc3fc867d0cd6114c228843f085e197410a8bd917ba150417582f1172e29340838091001d197633c86730b120474035911f0b1d10be22e866b08a610fc32e842f042919763ff87fd0ff21fbc5ee8bdf0d3a120438088c3126a2472217c06b023a447a146c7ff0ffa1fec3fc87ef0cf219cc63e8c7918f60a3463185170b921a7432e8c6113962b6410e8389085e2ff417586bd0e02247440b88531186246c0cb88c10901246e48d80770ff2272c56c828d18c619f42298451005200e40858a6492371fe43ff8c79051a318c28b87fd18f61a743fd8c7d085e2ff435e87ef05d61966380891b102a221432bc3db051d10be3fc87ff18f21ff463d828d18c61a7421787fb18fa195c32c48c188ba04842c746578ff2272c56c821d0ffe31e45d888c100ee027c04e8b5514ca0bc432b8839102a21748fb48c197621fe43fe8c7b0ff631f44608725184e272c56c83890ffe31e41468c630d3a172428b842f0cfa19cc277845d045212045f188c905de21d6128881d10e923063fc87fd18f6272c56c838918c21ffc63c828d18c61a742e48517085e1fec63e87ef0cfa19cc76987790d7624dc6338819118a2ec424088c108ba13ba5d8c7f913962b641468c63005200e48fa8a64939719743fc87ff18f21ff463d828d18c61a742e487fb18fa1fbc63b89cb0242051461383d707061de48d4893093971fe43ff8c790ff631f4630842f18ee3b4c35d8c67176219744e586790ce6114c2268589034a04640078097183131de5d88c610cba0a3421787f90ffa31ec3fd8c7d139619e43398451089a111c3928c27028a163c8f58343023e1c74639832108da025c13882ae97631fe43ff8c790ffa31ec1468c630d3a10bc3fd8bb118f9230603b87f90ffe31e43fe8c7b051a318c34e85c90a2e1fbc1c487791266205c460821d10762d5404c8a6505e203da460c0770ff21ffc63c87fd18f60a34631869d0b921fec63e87ef23be230435d8a65013a319a639c67908a6113485a81a498c31c843fc87ff18f2) (q (ReplayFast.packedGroup 6 0x1fec68686110a321fbc2e4821b1202198c31a8cf7115220e41ee8679089a03dc0798029007207e457f843522420dfc0bb828c99e3086c3178ce1a2d2077a2b2c67d0ce6159266dc3890eea065c49c8cd99212215a66ac6a50dad3316037800e991b1ffc3fc82d90de131de3ff87f90d4a1bba630c10f237d315e25991cc97db0f740f04bdf8ffe1fe4289850919bd29ce39291f8949b2fb472840d381a61c8c2a98c0d1d1519767228dff089a10fc6ee836d0cb907263ff87fd0ff61d0434186d682771ffc3fc813b0d3a29ca09dc7ff0ff2293466040d381a6072409d4a0198f223fa09dcc6102761fe43fe8a010cfa19cc5c3c4e7021e47b209ec66310a624d4481413b8ffa1fe45008c61170e0254007813b027a315c3948e8a970f154c4a7c10f029507263fe87f91402034c630867d0ce6253c0e4872918ae04dc007807309ce025c04991729603206441e41c98ffa1fe463080d3129e2e1c1ee81c90c1204843f78a7b8f82254440d886103b9253e3fe87f9140219f43398135001e02542b2c07309cd07263fe87f9043608745c38b01129e050468e872918ad034e63085530ffa1fe433e845308a2115c270846f18ee034c10e821f160229ec022810a81a71ff43fc8c7708ae154c2378c6109a21824090867d0cf219ac22680d30ca216ec2e38cf91602159464685b50b5e448438a80450a9e003c53d8cc5037207240358bdf170e328c28383fb07ba0774670885b016e207c4328200991b19f433c8199091d31e64ab88648acb19e43358113021a16ba069c7fd0ff231dc3ff8d0b18c2134422e84570c121fbc33e866b18f215940698c8d0cc5034e630845709a231dc3fe87f90cfa19ac08780d31a0a33145ef863719c246fc2834cc5821e32be0e1800e81a71ff43fc867d0cd618ac3178ce117be141c069800e991b143428d8ce114f6141c0688c7b8d4a1bc22b2c60902421ff43fc87ef0cf219cc33588ff1202240c40f8815102e219442e88eb1292214c2b485650f7e1ca4298878318ae17f468287890a66179c65181dd19f22e1c0d785af02822f7c0a98b0103fe108c0c94c798ffa1fe41ee83d1170e06dc6514c7788ba182409087ef0e4617142b488eb11da205440b8931129a1f042148c638ef21a2c3ba4c618aa645ec6318349065631843918e8a98c319f433c84870ffa1fe46308cc50d2a397a631c3490656154c3ff87fd0ff219f433c89ff1a161c8c2388e6b08be121c6604c618ffa1fe433e867908ba117c2438cc4981b1fec6064c19832e246c0f043498ff60d24606c7fd06821d2248fc2570461202e3fe87fb0ff21c2c3b287670e8616441a28323100714dc869830a869315d43dc880306561ff43fd86790cd6113421f891f0682430c118874304ae1c2c1b785ad06920a3474787ff0ffa1fe44054bef821e003a3dcc4570f71200e1958e5117da247c33c867d0912200a5f6cd3308f63a0a401c8031d0d247e1a0891e90071ffc3fd87f9198e1aec66047bb8ffe1fec3fc87bb100634325cbc075055d0d267208ed5089a10fc1a44b83821629e256cc341046129ce3518bf4949b1a7c5f6494f8ffa1fec0a181410e9122d62d787649017202c35d8d0b11331d3c67b480b8ffa1fec3fc8d0f0e9e33ea401c6bf182d1eee3ff87f90f7500ee3ff87fd0ff2342c57f8bf519821a8c01d8d3c8f771aec3608c14827b1ff43fd813d02761d223dcc58308e11ed639290cc8cbb0d1c14646598596091232bc81d10810cae8e687f90ffa336c3fd8cdd0ffe33641958bef0d3e195c3dd8c0c8caf1ff43fc8cdb0ffe33641958bef0d3e197414b86592186195c71e8e1f0ff2111c21f8ed107920e9c64646578ffa1fe466d87ff19b20cac5f7869f0cb2195c5c189e92211196632b865d052e0a0419187fd0ff2336c3ff8cd906562fbc34f82ef070e01dc8e689e90ff6337422684470cb21c8c6668e1f1d8a34643d787b91da21ed435686890e361c4c38c83431c7a3b347588121028e200c5ba880b21fe21f41d182648f6b1ab415887f90ffe1bc232cc7fd0ff2336c3ff8cd906562b6232bc2310657197403b87f913d21ff466d87fb19ba1ffc66c87ef065632bc2e485170d3a195c6068229187e11b439283d707061de4498881511320cb40908ec70ffa1fec33c86730e861d2438785868caf0bac35e86588657197403b87f90ff633743ff8cd90f6a00a40238a73043e0bc428d80f710722054442832b187e08a460686bd0cad0cae3fc87b500922bac0238a730ffa336c3fd8cdd0e4a0caa3dac65d0ff227a43fe8cdb0ff6337433c8673089a111c3da87210e4a1c8c61f8ccd0452220c0a385890686221e032811f001d220e33e845308a202a4053806302111ed632e80770ffa1fe466d87fb19ba19f433c845308a211343da8a730212018c4418b75014e18441ee8229187e0e0c4438121024a22d2443c21b228d220e33e845108a60424055865d00ee47343fc87fb19ba1ffc66c87ef0cf2113404c8c0d05d61af41ed8d1b1da634fc1478883110e08cc40f8819068221944a781a91b761f04575818b0c9e37640fe820517811ed632e80e122fa1fe410f865d00ee1ff466d87fb19ba19e4229844d187e0f5c1c1832b15d606a4090832d1136205c42f81e323ce2dd2195c7fd0ff2336c1c187fb19ba0f5c3ff8cd905e2087c32e89e90fde) (ReplayFast.packedGroup 6 0x1ffc3fe8d0b10a203cc57f83830ff634343928323126220e410d89ff0fde19e4229844d0eea1de40fc8121025606a40d28cef00521ed40078883113229e413780f101ed09be04987ff0ff2145428c832b198211a42b240f180521ffc3fc8451087e0bb417482e317ea305460e804904de330428c891f01e202ac16e48998086011409d488388a611343fc87ff0ffa342c42880f315fe19e40fc8121034a0e0c3fd8d0d0e4a1fbc49887751152219c1ee821b012619f4228888719ee05d40bb8bdd051a10040fd84350156039444148879202219c3fd87f90ffe3434308821b01261ff468587ef0cfa114c228874f051a05cc5ee86350cc607f405580e71107041c53c47b58ff21ff43ff8d0b02e205bc67b874f05191d863fc87ff13fe0cac2368081008a29e232ec565001d07e63fc87fd0ffe342c1c187fb1a1a1c941ee861102f7086c196889b102e217c0ee40f38706086c2e581250325024e3fd87f90ffe34343fe8d0b00ee07e457f821d0b960e240498c5501e637f407987f90ffe05ec5ee81f915fe08744ff8065036e19740078c9f128e06d41fd881f1a02219431781fe8cbb1fec3fc87ff1a1a1ff4685809318aa1c941eb89ff0fde01940db800f193e06d468086030f121ef2079c7fb0ff21ffc68687fd1a16024c62a872502f62f740fc8aff0712172c03b89ff0fde113421f815302b2055c67b828d01e60dc43a587610eea24c440a885d0cba2e1403281e3001e04743a187b48cbb0874308812517d903ce3ff87f903f22bfc0bd8bdd02b233dc0a9865d13fe19e43358819110e16c2049c0932186024c3fc87ff02f62f740fc8aff13fe03cc032800f022e0c4c6fd8ddc81e7024c07987f90ffe1fec68689ff0ffa342c33c86730e4633bc443858890a7370c6e048198ffa1fe41b089ca81e70ccc049c0930cfa214c33c80f3091d1ede12688550dd7248443840f38f6e024c0fc8029009603cc07c8e6501261fe43ff89ff045e02648788b85065611c439c87fb0ff21ffc68683dd0c2205ec5ee865d0ffa342c0fc8aff0b9601dc4ff87ef0ce619ac12286890d5e1ab437585fd17be33c468047b78126214c33e8679090d0b9e10e8c1881e71fe43ff809317ea05ec5ee865d046a1ff468581f915fe0e242e5821d089a111c1a1812101e6065c76888550f6e206460a887105ce0932429c1f900a200ea3dbc65d0ffe1fe4123874b02422fd40bd8bdd0ffa342c0fc8aff0b9608743fd8d0d13fe1fbc33e867905561edc0ac8cf70ec21a244298cef0e463b1c66d813b005200dc2488a79013a11c2429c65d0ffe1fe4122812117ea1ff468581f915fe0e242e5807713fe04fc00786eb0122025c66f8a790656142401b82ed1a651ede3fd87f90ffe34346ee8cf90f6e3762079c7f90ffe27fc0868f2281271fe43ff817b17ba19743fe8d0b03f22bfc1c485cb043a1fec68687ef113204841148c1507b6024c0a9810d032605fc4298241102e3074455840505be10d2049c7f90ffe3b341148c150cba095c44c817b17ba07e457f87fb1a1a1ff46858e41012633bc304872319f239146fd40938ff61fe43ff8d0d182a0f6c090817b17ba07e457f821d00ee27fc3fe8d0b027e051c0078b851106024c30881e108d229e442e8cc105d2252c0794ed1889a10fc1b8828d02ae37746eb87711bc13b361a088998ff21ffc0bd8bdd0cba07e457f844d088e0d0c12b82290e4230547208e45051a055c7328ec5113204540bf4ec58ffa1fe48bc48998ff21ff43ff8d0b0cf219ac6f085b1113139963fe87fb0ae2397e38787409c8b1fec3fc87ff1a1a0f6c0bd8bdd0cba1ff468581f915fe0e242e5821d13fe1fbc226843f0482307420282df086a22ac40b89330eea1d2c6e883709c831fe43ff867d0cf212445268cc09c7b10d40ca88ab1bff24d4429417b80ca1fe43ff89ff23c601943ff87f913fe113421f817b1bfe0dc40bc800e9bff01943fc87ff13fe003c3fc87ff13fe01945f7874b0ffa342c0fc8aff0712172c10e80770ff634343f781ab023a2e143da861107ba1c840ef91e10ee905ee03287f90ffe07e457f89ff0ffa05ec3b3870b0e2a2fbc3dac7fb0ff21ffc68687fd1a1619e4339844d088e0d0c2c487b482f70a3403287f90ffe27fc0bd800e9bfb2e14308812517da246c0c9417b8ff21ff43ff8d0b0cf219ac6fe874f19ee05ec08e85b09bfb1fe43ff81f915fe19e43358115023a37842d88dfc8cbb1ffc3fc89ff0cba374603292008cbb1fe43ff81f915fe27fc22684471ba20194007810f0cba2f6468dc11b06852f663ff87fd0ff61fe433c866b089a10fc8618d1b06da1d04146815f19ee15045ec85b08cbb1ffc3fe87fb0ff2315432e8d1b0e8519763fd87f90ffe34343fe8d0b0e4a046c32e4d1b8ffe1fe433c866b089a10fc385870f06ea16c468d4dfd82be33da6fdc15705191ed667787b518a936ee3ff87f908a210fc05582b705ba307269fc11f068534ce10e819701ee214c49a883a9a3b33bc0a38c549a3733dc0af828c99f304843fc87fd0ffe342c0fc8aff0712172c10e80770ff634346ee81930e461c944288cef18aa20540a3885d17da2e120fcc1f9022a33e268cc7fb0ff21ffc68687fd1a161c8c3928cef028a315267cc7ff0ff227fc79141f98ffe1fe44ff8065001e114c2268679021e0692079c7ff0ff2)))) (q (q (ReplayFast.packedGroup 6 0x1eec0078d77055e09d413887a482db024c3ff87f913fe19f42298451088e020404482ec827f1fe43ff87fb1a1a1ff468581f90e4a315439080e501e2035440a813b06562174308821b012627fc33e845308a2111c5f6816d0102022409f82ed94f2305408382af05d301b400741f981ca035440a885d0ff21ffc3fe8d0b05d21d8457f85cb03f10ba63fd87f90ffe3434145c3dd0c22086c0ef41f98ff21ffc19587ef01e20394014821b01261ff468580810ec229e457f88e5071206545fa8857103624e434d877882770cac4a487fb0ff21ffc68683dd0c22024c4ff87fd1a161fbc228844719de1c8c2e287c10f760abc0fc8471027507e6475885d0c22086c5f684c10ad104ee04987ff0ff227fc228844d088e10fc0938aff04de01140078a7900ea02046b184b71ab503c606a881512921fec3fc87ff1a1a0f74308809313fe1ff468587ef0cfa19cc66080f119de1c8c3e086b908de13bc195845f0f7639ac3a48229027505c635c867d0ce61144223807100e60abc27587bb065503c607280d5102a252444287fb0ff21ffc6868611012627fc3fe8d0b0fde114422380f10276095c0fc8c5514e6049435c8aff04de003c035807102e20abc60a426f88a611340908679022a069209dc0e501261ffc3fc89ff0ffa342c33e845308a204ec6eb804f020e07ee035920083f303c409080e501aa20544a488850ff61fe43ff8d0d07ba184404989ff0fde19f433c867308a611341148257182a05c40fc87210f821ae43dd832b00d613ac00781fb0d6e09ec13e8115038e069425880d1009907ee06a881510ba1fec3fc87ff1a1a0f74308821b022a077c1448dc683f31ffc3fc89ff0cf219cc22684470686162408f91be82e31fec3fc87ff1a1a0f74049867d08a611440838a7900fe0ba46a8828b1a8e09846dd40f181aa205442e80f082db1ff43fc86790ce611342238d9f0686162442985a906c61daa073c7ff0ff2038403f80e7182903a639283830659039e114804e81cb035440a885d0ff61fe43ff8d0d0c22086c04987fd1a1619f42298451021629e40728cef02e21c843928c5501ce2fb403f8c15045205b4660803b028a03a20b6c0930ff21ffc33e845108a6042c53c87fb1a1a184410d80d5102a21740b887210ffa342c3928c5501ce2fb4040832b01ca33bc33c913e81cf1ffc3fc80e519de19f422884530126042c53c88d510ba1fec68686110cf219cc226812101ce06a42c78aff08ba11a419580810a2a05b426441718ffe1fe406a881501ca33bc33e845108a6024c0858a79129221743fd8d0d07ba18443f78679089a1f04078812103522bfc0928c5501ce1244234832b010205b63dd8d21045200dc5fa40e78ff21ffc229844d0cf204840d48aff024a315433e84510126042c53c8cc10076039c079c22900fe3052078c7f90ffe1fec68683dd0c2203ae10d81dc81d31fe43ff867d08a2114c049810b14f219e422681a91a4e00e457f40e58ff21ffc33e845108a6024c0858a79129223ac42e87fb1a1a0f74308821b0ffa342c3f786730e4617143e086b901ca2fb42b4808108ba13bc19540e58ffe1fe433c8453089a048409380e481cf1fe43ff867d08a2114c049810b14f21fec68683dd0c22086c33c844d03c23484090803901cb06a457f40d58ff61fe43ff8d0d07ba086c04987fd1a1619f433c845308a221440728c5501aa2bfc2e58389032a064c0148127021633bc53c803700722fd46608229182a01fc24882e908ba11a41958515111103563fc87ff01ca315433c8453089a03540d28d190682377206ac93101261fe43fe87ff1a161fbc33e845308a203c467b85bf01aa29e4085889900862fd41c38d6b110e1dda06ac7f90ffa1ffc68580f119ee16fc48088670ff63434308821b01261fbc06a8423070e0dfc5fa828d01e605cc0cc8bdd0c6a198c10180eb01ce348206ac9310ff21ffc0728c550ffa342c0788cf70b7e240443387fb1a1a184410d80930fde035468c81990eea1d3c146817317ba18d4331888703fa03ac69040d59152086c3fd87f90ffe34341ee87ef126203a421a8901089a1fe43fe87ff1a1616fc4ff87ef088e03540078c730f6a0d0c390877481ab1fe43fe87ff1a1616fc3fd8d0d0c22086c3f7867d0cd605b45ee8635080a198c60e85150a1e0cac66f80d50942141a0b6c7ff0ff205cc14683f70382327a079c453089a19e40d487f90ffa1ffc68585bf12021fec6868611043627fc3f780491982146433191bb0c6a34045ee816d195d03c63fc87ff11521fec68683dd04361ff468587ef02ea05dc5ee828d06fe100421a87f90ffe039462a88670436024c33e845308a203a453c8107015607ea074c7ff0ff20bb41748bf504523052072c8a910ce21443fd87f90ffe34341ee821b01261ff468587ef0cfa114c2288725070603cc57f80f10ca216fc2e285c919ee33bc660817103f205d40bb8bdd051a100421a82030156041c53c80e501d107e604987ff0ff227fc33c8453089a06946ee83490b0619720b8c67908a611340b88139034903963ff87f90cf2113421282ed01ca2fd4101804917ba05d489040e98ff21ffc3fe8d0b01e2172466085bf19ee194442880f315fe0e0c45488670ff634341ee821b01261fbc6a6817502ee2f741468401086a080c17680e917ea012469040f18ff2) (ReplayFast.packedGroup 6 0x1fec36b40d580761ff43fc8ca30d3e2fa2069c7ff0ff21bba049c0931466022452c40938102020c597403b888e024c33984530ff21ffc01d8b8503e203541a491dd0ff634344ff867d001e05c4039856509d6160c0698cee81ab024c3fc87ff00762e1406a91dd0ff634344ff800f036e05c40dc8c9f1da634043c48ed90d4e1e9a06ac447012619cc22987f90ffe00ec5c281f10ff634343fe8d0b0e461c9468e403b81261fec3fc87ff1a1a1ff4685867d08a611442268447087e03540a980e70216452453c8aff00760cac0408d21031600dc6a58bf5069235c43928c550452039636e87bb1ad900ee3fc87fd0ffe342c228843f088e113406a815301ce452457f867d08a6024c0858a7901ca1fec68680e90e461c946778c552326330401d803901e63482074c0e90cfa024c07287f90ffe114421f8447089a03540a980e722922bfc229810b14f2075c6a08d71031600e401b807f1b8233045fa8c15232608a40a840e98cfa024c072867309ce13ac35c87f90ffa1ffc6858451087e111c22680d502a6039c8a48aff0712172c229810b14f21fec68683dd0c22086c3f786790cd61c8473287c11292205448089310eea1d2c2d88cf70b32166c6b48d3901da198a073c0e501aa054c3fd87f90ffe34341ee861101261ff468587ef0cfa19e4339866b005204ec67780e915fe172c1c480e70e4205b419584eb09ce1ae42b887c11292205449887750e9616c467b85991cf505b6073821b0ff61fe43ff8d0d0c220f74014813b19de07740ef80e915fe1ff468585cb071204fc0928c5501aa054c04989ff0cfa114c22884470102022453c8c15020e05b4157806d0452003c32c8bd882db1fe43ff821b0ff6343430883dd005204ec67781dd03be022460a80e915fe1ff468585cb071204fc0928c5501ce1c8406a81530fde113421f86b90f82430c1148949102a24c43ba874b06e20a34123834b069a37a2073c21b0ff61fe43ff8d0d0c220f74014813b19de07740ef80e915fe1ff468585cb071204fc0928c55024219e4339844d088e16241a1811f01ce05b419540e78ff61fe43ff8d0d0c220f74014813b19de03a457f87fd1a16172c1c4813f024219e43398589024a315422684470686047c2c7821b03ba077c04989ff0cfa114c228846901ce29e48df810683bb1fe43ff8029027633bc0748aff0ff6343430883dd0ffa342c2e58389027e049462a812101ca035404987ef0cfa19e4339844d088e218440d895103ba1c842c4858f0686047c0f0832b08d213ac66086b9085e1efc1888c9f0f12340429e8cf702b22f740e1911e83c31fec3fc87ff1a1a18441ee8029027633bc0748aff0ffa342c2e58389027e048433c867303ba1c842c4812518aa11342238343023e024c25981e104de05b68e6816c84df12cc8e68d6c83c31fe43ff87fb1a1a18441ee8029027633bc0748aff0ffa342c2e58389027e048433c86730e4211340928c55088e16241a1811f0126114435c87af0f7605b41578d770d6a0f042fc87a683bb217440a89310ff21ffc014813b19de03a457f87fd1a16172c1c487ef18c504fe10d847c81d303540a987fb0ff21ffc68683dd0c22086c3fe8d0b0cf2114c22681a5028a048462a81dd10be205c44d80e882771fe43fe87ff1a1617143fd8d0d0e46039406a815307ba184410d80930fde19f433c867308a611340788aff034a04840ee885f10c2205c40d88ed12a215a43e0845d09ce0cac1a484c11ae103c62e2821b0712049c23e40e58ffe1fe40788d0100e6035407285f702a61ffc3fc86790cd6114c226810f037e06945ee8aff02b216bc67b40f180e603540a987f90ffe27fc33c866b01e218a467b8be30b5d03c62f1807303ae1fec3fc87ff1a1a03c464f81d30f12046c09f40f180e604ec078811b01cb1ffc3fc80e481e301cc3ff87f913fe111c21f83c90d6e07845f780d502a6024c3ff87f90cf2114c22681a51a9603c457f41e181aa054c3ff87f913fe19e4229844d088e04840d28aff024a049c62a8cef06861ce4344413f89261fec3fc87ff1a1a0f74308821b0ffa342c3f7844d088e17b447b881f10b6251c0ee87bd02421c84392834318a904ee2f1849301aa054c3fd87f90ffe34341ee8611043619e43358453089a10fc3c183c50d6617b43d188f70e261c6440f83710b62216c1468cf703ba057c09081a515fd03c63fc87fd0ffe342c1c485cb0ff634341ee86110436024c3f7867d08a611440ee885d102a214448081970cc600a40768b8281cb27fc00740d581ca47343ff87f90ff634343fe8d0b07ba035440a89490c221fbc07286b90f821c8c677872114e63154078809313fe19e433984690aca47542c740e581e2039406a881511d61fec3fc87ff1a1a184404989ff0ffa342c33e867308a2111c09d84ef09d611742348cef0e4617142b4812715fe09bc024800f172e08ba09dc0f101ca035440a86790ce60cac09d813f03c205b408e85850692161a0f0c13f01aa205407280f102760cac42e87fb0ff21ffc68683dd0c22086c04989ff0cf219cc228844d088e10fc6a681e11ab635b409084b70f76161c6b182af023207e603a800e827f035440a80e501e204ec19580930ffe1fe43fd8d0d13fe1ff468586790ce61144226844703f21c843928c55027e04842c483430e3a047c0b68d6d0f5e)) (q (ReplayFast.packedGroup 6 0x7c633d866f07d207c2246c2fd020d122e32285ac8903122c33b848c88fb14748c544718a4a185434044538fee1bfa212c52d020d108e39f861d0f990fee11181f0870f09b48cd437f85fa0aba0bbc3dd0f7d03b630187f30c5e08641e8878907f603b43df40f182ee0e3c07842ef8cca19a427542758d4a1bda101c6631402080a0fbc6d308e1077e3f986090e521f020e4c70f08b6044c2ba854e82e301a425540f18ba60692072c447089a19cc33c84530ff21fec50181c902e207dc072806d03be2c0c1bf858f01e209d467981f1171204ac2118c5883bf05c4072806d0ff61fe450181df17de09d60b880e500da1fec3fc8a0305de003a0efc1f703921fec3fc84530cf219cc22381210b1e03c40f8838681cb0394078817100c61fec3fc827481e305c403180ab0ff61fe4501803b01e200a407c800f14fa109410f82f10a3603d45c48837036e06ac0da8957194a2f84683886507f618bc10040f18392113422387f90ff619e40fb86730b1e33cc3fe8d0f01e21c9c62c834302e2018c50191e281e31fe43fd8453089a19e40d48b030392280c6a08dc1031637446ee40e58ce619f40fb80e509ce05c403781df00521fec3fc8a03001e47740788b88885f1c4c3d2442583ee07243fd87f9140619e4339844d088e163c67982ef0256049c62c8b03084731cc1a142ef8ff61fe40e4867903ee19cc2c78cf30ffa343c22684471b8236ac393855918b234fc6db40f183ee07243fd87f90ffa343c22986790ce61134223811b022a043c0d2858f06862c0c6798c590c160f5407840e582e21fec3fc8a0308a2111c66e91cd055e305c0728089171247748df41df8ff21fec33e81df03ef05c405581c90ff61fe43fe8d0f140600ec33e8679089a111c0fb842319e61714741869d0d3e331c5fb848f008e012401482ef001e29f4581821f0a3603d41c4883d124221540cb81210252346c62c44239d0607dc0b880ab03921fec3fc87fd1a1e280c01d867d0cf219cc34e869f198e2fdc2478469008e00a4177804919ba003c53e8b030a26087c1c485cb01ea210441e88b31242242c42a8197024216242a0854519f6341c30091ba88030b2c13f438799e6049c5c4437f8ff61fe45018bef03ef01ac0b841f58d56436a0efc67906fd07662698069014505c60b8803b0ff61fe43fe8d0f198e1a7474141718cfa05c433c848e82e31fec3fc87fd1a1e280c01d84530cf219ac21f80291d061a7434f8cc717ee0bbc0248047160629f410e83890b96146c0b880f71a6620fc420883d121222cc49088af121621540ca8153042a2f840ac8cfb0b5e07743fd87f90cd610fc2298153042a2f8409087ef0ce6111c6a381f103ea07dc5c4843503b2198a0b8c7f90ff600ec3fe8d0f1d061a74663869f17ee011c53e8049160619f433c848705de00a42298673088e01dc0b8812103e22e2403f8125182e08a462c417180ee00ec28d87fb0ff21ff46878b030b960e2410e81c914061fbc0cb88571212248c37e81711712077c0408c1719ba08a42348c59070e33cc3938dc082e347740b8800e870f05348ee815085df00ec3fd87f905de0bc45fb804714f90d264918909107d09c630084c48393111c0e4867308a60d240f880650e421fec3fc87fd1a1e280c3f786790cd6113400781b7023a06ac0da8115023632945f08d07034a09c41fd82190c5e2c0c3a583890b961dd4497895710ca07fc0ac840086ff12445268cc686930d243fc87fb0ffa343c01d867d0cf23a0c34e8487198d0d3649b892110e209421a4c7f90ff62e2410d81c90e421ff4687803b0fde114c33c844d08ba39941a68cc70a2e1a742e48eb1070e00a41a4848108460dfc1c488bf118e31f4581895712120694432893902a605dc0b9877319f62f842ca81fe870f00ec3fd87f90ffa343c34e8db91406114c33e867908a211340d48d3d160600e40c58a7d1bae042c084811521650d363fc87fb171219f433c848f0ff61fe43fe8d0f069a0e1c1c48bf700922c0a1a6c0291cca072439087fb0ff21ff4687803b0fde19e4335834d1606172c212869f17ee011c53e82f10a3610bc3ba874b0b5a33ec23e8cdd08d233cc0938dae88fb086c307808101ee210441e88b31242242c42a86630b360652217c03b0a360bc43fd87f90ffa343c2e5821b126624e449a89091076215c07b81970102049c66e846919e510963fd87f90ffa343c1a68b030b9600a4732821b03921c8401d87ef0cf219ac6dc8eb10ef2049c499893919e624d448484691206215c66e81950a26183c0a99113080316bc67d434d8ff61fe43fe8d0f007601245fb869f1d050d2628b869d0b922f3a176c049046107760328be283931fec3fc8a0305da0d240e481e103b90726176834902421fec3fc8a0300761ff43f786790ce619ac22e8e650b0633cc0e487410e1a1c2c1a685ad1a0e33ec2998e871a2e3ac437d9164869b17f42528bee85db0bb41a487fb0ff2280c33e8673181a160c5c342ed8ff21fec1a4809704eb280c5f742718ff61fe43fe8d0f0cf219ac226843f0b620dc467d828d0e9e05946f0426f8c222fb409d87c083c301945f740e58ffe1fec072832a83bf00ec3fd87f90d7a01fc5c441dd8cfa19cc27384ef0d52039a0b6c61107ba29ea09dc95112122182079c70b0d1103b64a9820101d3207443540e78ffe) (q (ReplayFast.packedGroup 6 0x74408416b8316004c00f816b17ef213c4044bf5901a22541854bf3802620425f4c06b17c3081406b4bd987620c7a52cc38d06e128061db8a588f8b1c3435687ab0f521f8c3e2845493cb0ce489849b986520c2a42ecb871d0639fc42e903323a624341a883590662115242ec06110ba0a041448f471cfe3a0c5c386ad0e9601944dc8a0120fa2f641a2874d069609241238fcf05ae0b6412a8257022a374422a877d17d207a44f280a117bf14a40844bd980ca39fc7418b8710062f647cf810f03c62fa424d82332266178c19e81d314b30efc22a4a01a33a24d4879800d209e3e7c5f4890893731d4c52c811517d224dc8278233045e0c8c12b830b1e1a225400a88bb217e280242ece7f1d062e1c35680610e962f845ef907d10ba0d143a6834b0492091c7e782d705b2095412b81151eda1df422a8f0d17d225047a38dd1054e26e242ec06104c22184401839f1f3e043c5f4885d1122238c18585370a760c8c2a985e3029e23fc0f28bed855e08ca5efce7f1d062e1c356870d233a00345ef8be9068a2174124824711c60b5c12a853708aa154c19f87c50e8d2f8635680610e961d4c52c8861022a0e7c5ef907d17c22fa424d885d0bc6224441f830b1eda0c8c1948f9f11fe3d1c118894104ae3c325f4c4bb096e3d1c49b904e97c321841cf81151cfe3a0c5c388cf11a6432c86e88130616099c191832905623e7c124836506aa11540f2814f0292154c0b985390bc6073a5efc6ad0e1a24d482784b710ba224445b830b0646247c1188f0d04aa005423385530ab61d147cf877f0bbe05325eec33d04652f6646790cb06160c8c1194bcf8492091412a8370972f18941f883fa970f0b145c2c25304892e0e44d888c965f105c10a493b84ae24ea57fc013101929f625b91fe94f7038c0464a7986460c32539c52106061c2248bc4b70ab6245a52dc345049129662cc8fce9403119c299849a93ff446c86249cb803e20324abc82b10fd252e16c824490bb018443d88cd1146099c24c86c5056221724a4c3ef0fa1200e2ae83291005250e16c859a9213156c4844941803a038c00888071052023249ec35f23a524ee1588244926f019488f493588ae4672499c30d04d224be191892d850208ca493c3e1055d24962ac853692430cd448649178036119a488c28909761b1a486c71b078a23d2485c68b1ffd242600d89058a6e240e872846692031ca418648ff80ca043c0f181d291fb12ec24c48fb850243ca47cc71b022e0c8247bc6f70bc613c424e48f582360c7a479c6fd0e022262476c21b2371207e039881e84df086c13748eb8c0a33c2472c38d233d05b610d816c91bf01ac8c046ff80e61bfa0fbc45703ed05de3f9817691ab1fd453948d187264502459c38d21a11de63fa87788eef1fd43bb41db8436076a3ebc7f10fad1f663f887d88fab1fc43ea40ef843e03ba3bac7f50ee903de10f80f6832f08740cb4193843a064a0cac21d03291ef63f987bc8f831fcc3e047bf8fe61efa37ec7f70df9218e4598862918f242447d48a59212231a434c90910d120464528810912f229444b484b914a212a416c8a5105920964528824909323f4424482b91fa20aa461c92111bd22fe49a88f2916b24d447648b1926a230a44ec935113922be4a588f8915b252c46a489f9296227a455c95711ed22a648b8926908f245c42348a3925a2442414c92d1051102e49e840a904724f4411489b92762492348c90d0d21198e48586629133241433148939206198a445c9010cc5222647f8662886b22bc21a4801915a10d2205c8a30815001e4008006902320440034805900a001a443c457216507f610c81fc83ff08640ff42018432080207ac21f01e91eee35987ba88fb18f423e44238ff6108a442c7fd22ad1236113848c884b089c212417188b205c21c3c3e1070d077e1eb81de9107115c8c748718ff644da085c2270215041611381048213089c084446d88ae11b2083c227020d12b622c84ac842b088410a454d88b615322a5c45b0a95152622d854890df1fdc856446b88ae11aa2a7c45b0a9d154622d85508953116425444b188b212c20d4c2250351069611281a48957116425544af88b212ba435c6a921ad1f463fd87d08f031ff43c0477f8ffa1dfa3bec7fd0ef91fb63fc87ec8f9f1fec3e747cd8ff61f323e5c7fb0f952056033881481e3089407848678ee6384a432c93510dd2186187885304d1217637c84f10de5215e21a866322da22c242ac30f04d6214e895889290a3081406c484180c603e4052483f822a08148e7459b80d6166a41ec957111520ee1a2830e90730dac45a440180da100240fc459096220760e280de8ec31ff43fc86790cd61d8240dc11906e1205e4a188d0902b1aac14f827c9013202400347ef85960922217c7fb0ff210ba061c0e301851eee3fd87f90bf61c4c3d147b58bc60e7c86a47a78e161d023b9cbfd1be61a3474147618e2e42c43b3473591be248447a46ff8bee12c237dc91712811a763fe87f90076341434f8bf28cbb19cc3358565823a17f2146c5650a8a1fec14685650f0e31d2328c7ff0ff600ec67f8787192918be08a8205030d166e10280de8acb1fec1468c5d0f0a317a2a2c78b0f1203922a0c0612249145e60087871821144e00b808c8993296c53780bf148113166568c070d7a32a2252c7350d11) (ReplayFast.packedGroup 6 0x1c9e3ff87fd0a861c3c676845f1cd5151634a87ff0ffa1fec2a243d984360f640448ce08d3b3a9c25b8e6a8a8b1a64684442f81aa3a1a0fac257045d03560fa854518ee13c406a84e12399035606a8e1f1ad61a7463d82b10ffe1fec4698813085e434234ec81901aa3a8470f8c57226115163528cbc885f0a0466a428d88c642ec43b40e7853e139a06ac1f50d3a2064339866b01ce1a945328c9d085e03547578e171d4e2fc4183881918f61ff43fc828d1d3a1c5486782410ecd0a3621788191d5e0e9c63d82b10ffe1ff43fd87f9051a1dac2c886d70502099443f887d21be432c29b830d0e521c9c650428d903231ec120868d1bed035634e86a514ca3274217830718f60ac4228843f10160a342a288531a060352429c34518e638aa2a2cc9d085e039c3ff87fd0ff61fe43b3876b0e2a164436b86d5050212cc6b6828101aa08a42a28ebb21fe38922a2c8190a8a2ff488445458ffa1fec2f48c4f192e1c9464c428d90161a743528a65193a10bc18380e70ffe1ff43fd87f923ca214c3b387150dae1b5414084b31ada0e9c2a2828d1c360c24627822901a9313e3fe87fb0ff2313c62890e318a535b663d82b11c560184133887f217e2ff424c485394ca0c1c34e86a5193a202c63d8451087e0d144298d03848222cc41f82dc90a7299434e86a5193a10bc40580d51c5601847158c7b0562214a405c69d0d4a299464e842f103219cc335880a993b0c1c40c8c7b05621ff43fd87f9088e10fc1cf83c90e261e8c3b287670bc617e42c8834521aa3a7470d8c7380c221525fec4f118ed299634e86a514ca45a422b86890e2e38ca5f8c0d5101717f43b0c45b0e2a1a22073c6a50ffa1fec38587410aa61d0c40c8c7b05621ffc339866b1bd2039c36a84b30ec22ff41148c730bc617f4217839f17e2202c71b806121d643125f8c81917e23a72639c7fd0ff61c2c3a085530ff2111c21f87a307920354761880b1c952ff63fe87fb0e161d042a98e1b1016382a34ec69d17f91946030865097e31a9c63d82b10ffe1fec3fc870d01ce1b543d287a3050209b425985e31c3643140308c7297cf0f1c40a4be5849635b234ec81918f60ac43ff87fb0ff21a2c35286ef239a3aac36b84f109660184140865198e6126206ac65101aa151434e46518ffe1ff43fd86510a8a1e1464e8ca10d3e2f9a328c7fb0ca2340c34f8bf10f0e2f92681c7fd0ff6340c3c38c969c07111c21f90f097fb1a2c3468e2917fa380a65eca6522d11a5e3ff87fd0d361a5c65e4a658ffe1fec532516990321ffc3fd867d0ce6139c36a51598e1e455e3528688991315143fd87f919121e146434e8f8d163a3a435c7ff0ff2114421f82dd0a061bba40cc8190f773a0c3458e8f0f763a5a40cc6a90ffe1fec36a886710d631ec15884b309ae20647415153874e4526874826a90331e0c3b987ff0ffa111c21f868b0d1a3a3c6f98d5f1032006402c83c91c660e9c135887f1176118c34c8695193521ae4358e50a28f1bec43e51418d560a7c033827aa27f047c2a8513798d2222a89ac5e90a7544c60308498a25701c41e3827ea24b127c2fe4a7b80ae29ea4a0c0571281444e1e0827ea2133a742a08e1aa1c71e1c87150ff8bd227fa878c11b0791436e12b8244a1af1a9c8ce50d180b2099a430c059074e218263dc7ff0ff231ea866c16f034942d635484aca1630e443bf50af8e360444199831ea15b0fb41574d859b0636143404cf98e3217e467c4f8381be036417b810a9e7700840138ef29e5b0ac452d4ed9845e08c4140832306ed3b5610582d501bd3b4e2cc816a9da3174c0d44ecd896e119c24d85530bc6153a758d0e904d12bfe12382b1068a215253cca790465228600f8afe87530ea42f588c7114139ee2fc811d19e1391612a8351048d24b649682689c830bec157485d9bf62172709c7190d11077622d81dc9bfb1ab422d919c9bf71ab438c8de988b61a226f0c45b2381377603581d29bb30f9c17984549ad31eac3d286171a2d359e6b48d6708a9375e35682d722691cfe386873f0f51371e2ac872e9b87352c181846d1b83149c3844dbb897612dc79d4db98ab23e0a6dbc4bb096e3cb26d7c2250cea088c33d858502952f6638d833117b136ae00390bb1a41367e1448bf89aef07a41a14853846208bc19182810616214c1334d718bb206926b6c3230461358e0cc814c97e700845f94a7d88f629f26adc8cd093535461c9825e9a9b0cd418e4d4ba2a60c0c17f822e90bb1ae4345890b10ba41c26a3c10f1efd350600d8c17122d34fe19b82309a6716646994d3d85120232485c68f121534e6259917a98e731cc469483b90760922699c34b02d5349e23385530a9d348625b84669a3b0ac41354d1b861e346686588089a2f0fac3e84d0f86960c3a686c11f063d342e345907086ef09a4429830c86e70ddc21c83729a0b178c2a785531a03305c2334cff8a5617542434cf9823a153a67bc57122f533c638c855099df03ec05049ff93fe14ea66fcc1708c5336e0f481ca9983007c0098808994b127488d853899470dc41214c9f8d5a24d264ac1cd044607ac3404c7da39214da63ac5530a7131ce409826698c70e2442b4c5f90d210d262ec4b318ab154c8bd4c1d8e9a1cb260cd0bd0931305e85d8006982b0adc1334c1184ae08aa3b8c7710e591f1650087c4981b))))) (q (q (q (ReplayFast.packedGroup 6 0x19c42744e25808606a270fc7670eda20be2e88780904b209445e4821904220ba70dc18b0081385e358827c9c171ac437b442f8b9e10ba701c6ab0d1137de85887570d110ed61da827c9be722dc46691d09bd318542734dd9848a09fc13d840d1adb0e3464a4d6b84fe325413d4d5f882e05f4684c6470429340e325864d0ded1b0635b86c0992b0bec1f080d4991b0e3406a4c898ac21192642c227044a321262bc221044a315a643c22104460f040e54c8584ae012a641c2270442300a63fc223044a04448934c0594a2119a601c2cb01ad30062c290f30b0d29ce02e881094a3439429c4a4d8792072a500c2d3044e088406b49fd844e089402549578e3a1532211c3eb0d9a108c8bd48d1859a0922435c6f10dee29cc1224867896e44c2068c6ef01a21bc23ffc06f0d6612ba1c8c3910f010bae35e82ea8ffb17443bf47fb823216a438a854c8ff30e6c3c047c5824a17040c947bb82e606923b9c3830e4a1dd2175c2eb0df9076e04081da8e73191435f473780d6036a35fc4190ec61fb2015c4d121690016002802b01151a061f786d30f9d19f62ef839d035119e633c80810112294233ccb290106288a339c5cf0bba060a335c5df0349151e1448d3d12ae43422a1c5df0f01145e39b83eb0d121ab43e744a789c211b2238c06704f6103c13e4455814e028c17e810888a3053c0a58395224100ee01d8dd8889b00ec3e244478076325221fc03b140110be01d8470862b00ec8cc42658076234209bc03b2349039601d868081ab115401dc42f00761e0c3dd40d3982e119201dc86700763a5c1d38e331a061c5c7478e828077035474388671a061a0c3ff87f90de20ac474b842f0076099443b887d121e1bec06986c70f1e12cc68440d38ee6114422380d50076151c157842f00d2340c34187ff0ff21bc44358e9708b219f433c843f0f5e19ac1e480d301ca1e1418a8487094e293412b865d001e091c11881370899129e64286bb18fd034e2178d030d061dcc3ff87f90de221ac06985031d2e19f433c847d09a6121c2538a4d1912320a01dc42f1a061a0c3b987ff0ff21bc443580d30a063a5c33e86790502150c0fa8487149a1afc4fe847d0a2e1af4646803a8a8f340c34187ff0ff21bc4158842f01a6140c3b98e97088e10fc132887710fa243c37d8547096611f436387af0cd60f246028785180119ae3358d028a8f340c341842f0ee63a5c3ff8447087e1ff42f1878f0f5e151c1e4866b8e221c5c7478ec68a8f19ac6014543885e340c34187730ffe1fe4378886b01a6116433e86790ce607d4119848f08da45fc250873923aa003c2a385888a2f19e433e842f1a061a0c3b987ff0ff21bc4435848701a6116406a87fb0ce6128427784a7149a321c701800e894f07d412b809d009d0c562178d030d061dcc3ff87f90de221ac06984590cfa19e4339831508da45ec3fe848f0a86129c12b8bef04621ce42c44315885e340c34180d30a061dcc74b80d50ff61144223843f08fa134c157851704660c541e44d098bc61ff2681c42f19fb1164357868899db22ec4944ce1a1be24a266bc28921a1335631c84092359330e2ac8904997f2c5c0ab8a92997b2c340ac8a8699731c4c88c4cab8d6a0f1c654c29704f932861a18232993b04742fc81cc993702dc05a865090771ad41e3827c86570ac441d40e581ca0caa64cc013003e4712217c42f1d0521460358850992f1ad48954c8d8f0a32e263dc0710236075263bc3a710a931ce1e0832098af0d7c0bf4c5180ce0292226c679089a4332627d16b112530ae2398464982715642324c0ba1960c2a5fec06117e343048624beb80ca078c0534a65a1ba14d2429c86903fd20e60f18819821e053a3fec073095d039601d86bb01c91b0603a827c8d2f01d413f466b8d762ffa2a2c06909a612b2217c6c1107219f433c866b085e12cc236848f0a8a141c3468df30d270b6486d442f907210bc2a2c7f90ffe1bbc34187fd0cf219ac3468e8f1be646143b3836b03ba16ba217c8670d2e39dc21785450ffa1fec33e86790cd613c428391311196243c40c8e970f5e1b0c363868d0d260a046f98cc303ea123a40cc6ad103120e634b842f1cee03543ff87f90cfa19cc275885309e2219c6af883909760a243568a650ca1214e3ff87f90dde1ab441cc77308a2111c06a82af0ff6219c6af8e97051212ec3d78c0a8d2f1a5c74546c18a8a10bc33e867301aa139433c84870d2e39dc74586c1096e394235fc7ff0ff61afa360c7ff0ffa1fec6548cad195627f4392869f180e214c615469781aa3a1c2a280d50ffe1fec33e86790ce61a5c41c8e6509ca121c4fe86bf8d7e1b0465f49fd8ffe1fec65486bd195920e64fe883894cb0ac437846978d2e27f63858e8e8d2f39dc2a280d50ffa1fec33e86790ce61d0c41c8e6509ca121c34b8e51096e2fac1148c0690731ff43fc86790cd61a347478df310723b12429c22917d515163ff87f90cfa19ac2a286ad0dde141c40ccc8d0d1a37ca2a2c5451d2d202e14b822e8e4f178c6ca469d8102338232ec25700a115163c18695007615143c2869d0d3203543ff87fd0cfa19cc67e8cd70cba13ac49b84e48d3b10bc2a287af0d2a00ec3c287870f0611cc3ff87fd09661b0434c8cfd1936304c23686730cd617f43fe87ff13fa111c21f87270d1209cc1e490c30d39) (ReplayFast.packedGroup 6 0x2f5a927c4450cea49043e6524d91e62c6a925c0191a0104f609e81949c7b172c1c48e3ca4931c4c3d452478c221f02922c8b50ad1490e28a8081111622b426352418cda10f43f6923f8d4a03ca91ec7dd0f5548ee243804c98c7140c70e48f385e2146c4794bd78b96318a5d7c6a900d2135c2574b5980fe2d62580c2210446073a380c67f0cea116422b84e48dfb08841128ab7175e057c5eb45178e122c6a252c2b101ad0bae91c8223044e088450c851b05e21fdc4c6822514fe085c2228675112622646ff8b010e02065c07a80f70dfa005c011880710520bac58f87d10a2e1294585812916290bae17586bb011d48e61118221044a29fc2e085cb162e1d6458e52378dc22c4a3acc67b08961d643bf52358cf6112c3ad877ea4671ad43d448bf9126167645f859ca4631fd41c485cb189e1dda917c67f089e1c2209cc139034948b61b091d2905f1f743b3882f220d48ae08d83af063d305602e8c14a453086c10f82191432011458752278c7616ba912c395028a17640d447758d621bca2e2c5c50e461dd2714c6b71c51488e04f8e968e7b0e5c39e8780a4430bf4085457d8bb216122bbc5770afa039290fc4d1095d487635882d304fd486e1b58e36a4331234291852f0de9485e38986a70f554856257851d096136ae0308daaa4271a9c38687c30f51482630a84ea97e3016414484bb17e1108e15591db09c21b6421186daa3e3116c8f851ff8ae645ea646c3c100e20ccc18c831f0d06444c13e823105e6105414a8c8ca3f72244471830d0a720c8c8fbc553029d0016002812ea38f43742d0512b8c9a1fb237fc459023a1bfc2fb86830aa143ee16782bf01a906ce0d980a69d97134c2554d6d881a08cc6b682308b43156c29c456d8ada16842a54e1d8d5e12c2700c53921f61e3a5e1c02b0c7a12ba056c6750cda47dc29880ad0bfa2f0c63c8d8f8d6a0b4c8954d859c021a347654d618236471a5e1c0ad240647fc593cb2700ae017c6b04b279b16016c6a24abb8446089455d8127164d127e113822100aa300c25140ad815a127c02a8bc30a06481a5e1c2270446028a056c2270442015406c80ac975339fc3468df08947384402c8d5c815b39fc056805509461a346f8867f089e47ec2568ba9059a1b4413d4ba9859a1bca056c055094612b425991f7044e088c2f18a6103b236145d4805d1c3a11640564ba98bc647dc02a84a3095a12cc113822314c207646c284591b1e02b634586890e1602b2251c2270446015435b84a3240a028c530d2091aa601746a24a3b8b32242205dc59921a902b629882210446089402a92051b2e01747138c871c8e484c05640af8b220602056c05500ba389c643867b0cda112c1138221087a08942d883711bbe02ec0568a3b015e46e40af8a06815b089c1108225015a05948dc4a3b84420894555815f178502ee1138221017629840568ba88177089c11080af017628ea909c11503960e7c0bf8181068a164486a52119d1a1a3c6f8520f8ab630126c2cd85241a388c02e8d929b0b19ec336867f0cea361402e8e0ca41b000c871520b8f5e203a904c05900ae35f203cc2270442088c1128078a40f357402b8d8880f332fc03c91b8a40b089c11080d8a3ef47f48fb4c878236321a8fec5f71cf147de8fb91fd2407480c030805f1af9480e70a805d1b1547f68fb91fd00b6017c6a291ff844e088c87c51fda3ee089c1118d8b00ae43e46b051fb859a1c2437951f7a3f647d48fb806103ba38628fbc1dd1d3531e663c8e10a3eb47dc8fa51fb844e015411091f985a6035a8fbc06100b235828facd5300b6385263cc0611ce9216e07581ff18f2216a8f9c639081208028f5c3dd0f7947a628180d8a3cf088411181caa3cb11ec69743b18e360ec43d251e187260e2c12351df8d060f9c1f586daa3bb212445d880d026200bc23251db855608ca8eac0d5075e0dc28e6c06b040a20fc08a91c58396470630c83faa377012c028852d091946e65228157142946b61c582308b6f0bc428d84528b6716dc33385b2a353116c22c86430a0e19dc2d651a788ae19fc33d8486a34b173c2d6518388b2460a8cfc38d234d46663268214a327009400e8efaa31f0aa415180d4a3170a8415380d4a30b1acc8a141f783ee1d228c0c6af0a0612b28bec365049145e642588bca2db154c0a5516984ae07d486d8b8704620b5c01d865d8cba449e1c782468cbb012c212865ca233148c085510998220e2c8ed50ff84fa09fc14a829105920352238c29708e1439629086e504f60a4414c870888e309ec13e84711d39438e2ac8c04a19f1adc20e84130d2d11be2ed85d708dd1b0603a86b71d1608cc117827d07be1b02866c4190fd9430e03a86b71d8a38a2860c6ef0dee42d617c87089d8f18ec07285cf0b9a11ba762d17b095e11b42ea863d0c26147c072442f8c7610ba761c52902153aee25c84629d3b0a5c4058e651d3a08ca757c7af0e5d32962f48ca49d5701c413e4ea184fa09ec11782331d160f7c7504e9d87be3a72753c6b104f51b0635b86c104f63a862078e9d85ea035274bc62307f53a3e30f83fa9d1708cc1c9822e9d0f09741174e83905a245273bc25d046139ae23d84629ccb0a5c405839304653946071803e9c97095c7154e3785b20922719c61b01c938ae11783e7046138a603a84ac89db0f7c11944e989da)) (q (ReplayFast.packedGroup 6 0x163a765c6710cee163a763c7dd0f452e7e6128b9f02b22b02550caa1174a055c5644ec5871e0692550c16502be2a826f1c54d1bc6154274ec41b042938f611282230291382e17b81089bc7184c2c74ddf83d203521dac06707690ab67b9868b1ed90a9615682a501a9376608f8dd897072e0c3974ddb822237661b0831c9bab047c18e4dbf8c26186c2574d9d823a154247ac8d3093516361e088f48b171634337858a9a7b0a045f543b585360ed2670cce10e59343617b80a099ab0524894814e991b178c25984ae990f1a347b64c8385260b0413d4c7ba39214e2002c0170009315e10f9242914f1fc44534c4f843a38f2601c40d23a9151e02c854697b7086466a43d98c1e0f62223c065088d2f5e10e92308cbb095c32e4bd5990a45a25e9c4571d8d2f2e2078e9c979337641244bc79d8a12b25e2c0591a7909be1ee826e97870e348d64bad89a22f0a5d5c11b191906ce00481b294f7004453d41db8c1e076a3e2c3810f892e861648244963f0af45c2416d8fe605b21edc73b07b50bae1cd82ea963318448f541398bb204e2587c6a9243d2c362c1917e96171c7489f456d821a15b255ac0691d951eee1c787ba956701b46414aab822e315a4abc06d180524e6389910692630b3470548f3878231ea46ac071222505de30881769167105445946bf8d6e1afa28bc1170a2d20ee1f692228e7b175c39e47f780da48723d9c41f22551ec620f91988f3f01c4643479d8bb61fe22a1c39d0a8511be22b846e8ee701c441d475d823e255a335c39d0cd51a0631086808d2f1adc34b474f8e3a42da392c71d1a191c8e00a847b08c91bf6007804d021e0454376c39903491b9e29181068d7f01d425746bd87de198e30e87ce876b1ad41da4657887611241b645c5858a09222dfc36b0491145e38b83630639102e388874487b70fac1cb87cd0cde1e021c1c2f305b90bae2eb878085cb0aac117427185ca114a07bc2f5082a090416e4037806e2c0433d866d0442088c2228675087a1e743f6870b0e2a1d743af87170eaa1f341e48071039a043c2c4827105d60e0c30880f6870719d433d858904420e0c5e3862917890e0e11082250e463b5c75c8dbf0bce049c55842eb844208940c28ab517aa2eb45ed8bcb02be14cc6ea42718cea19ec2c48221044a061437e8bcd1baa376c2ae8d9c81ef1fd4336843d16021e743f68717088a112c385822304420f2403881cd021e0d0c33a87150cf616243af875d0e9600dc1138217044a03dc2058271148e2ac428785cb189e0baa07bc3dd0fea089c1108217044a1b8437680f707b6281c5578aa1153e2a8c178851b0b7e0e0c1ff8856881708841128aab174204943928dbe87b70f743fa82270442085c2e582eb126224e487e890701d6146c0928a3884e319b421e8b010f3a1fb438b844508961c2c1118221079201c40e6810f068619d438a867b0b121d743a58683006e13c413886f304da08ca138c7f5044e088410b867f089e1b8c13d87090da21ae413885cb05d624c449c8c69120e23542878a3885d70e242e585c50ee62e8a138c7f5044e088410b8225140e2abc55485bf092a490a07bc221044a06145e48ab317a62eac391815f1bb500de5808221044619fc2278b190f621b9c01b87f70a2d00de110822324721ec43d98b1f0fe6180c1138a191626143c10b862b0cc621644798b1d0cfe113c01b8517044208941118a7f24721ecc58f87f3044e2864589850f042e198c42c88f3163a0e240cb81950cae241c4a882f108160bac58680f701ea056c03b801700ae02e44048b09108e0e1c58383db0d7a1f0446a8723026500de1108225044629fc1c487b10f662c7c3f986032472089c50c850f042e18ac44588ad120e24e44c6867b0cfe00a401b8039160a2c3c35f874b0b8a1dcc58a8b0b092211a4114845d16222c1c04182708d7f19b421e87ed0f3e1a22175c223044e088450c82f10df2089453f92390f662c7c3f98b130a1e085c331885911e62c741c48657120e248c33686bf0f3e114c34f8b0505d600a48cf86f285d7088c113822114320bc491c822514fe065407b80f500ae0baa205c221044a088c53f92390f662c7c3f9822714322c4c28782170cc621644798b1d0712195c3e9839f162e1d3c1a28bd7032a03dc07a819702ba01dc00b8057017220142058b0910ae0e1c1ed8b0697af088c11382211432089453f802900722c3c33d867f091d1d3e1118221162e089453f8b1d161a06140af874f0ed2377a479d239044208941118a7f044e286433d867f246a1d645868b1706fa057c0ca80290072123c58746e78442088c58c8b01131a1b8458d86e70d121fde3fb822104461ec43d98b1f0c0648e41128a7f044e28643368217087a1e743f6870b0eba1d7c58b8b0d030a18a40af8ddb11e61ebc6f147b3888a19d43cb87ce8f630884111822714321ec428d850f246e2c6a3d8c221044626343d98b1f0c061fcc35c9239044e28643368217087a1a943d886e1163623cc3148b1717ae1fb43ce868897af0884111898d0d4a1d7434447b18442088c4c687b3163e180c3f986b92472089c50c8217162618ac3d8924c8f671e5c92747b18446088458986a5044a29fc1138a19131a19b410b843d0dc62c2406e82e301723444344879d0fda493c9208d9b0ebe1d5458f8d930f661ec45868b1d07fe) (q (ReplayFast.packedGroup 6 0x4ae4357929125fa4a6a142d1eb253e0e9c9a992f1001a002492b92b90d121c2c94a85590f5e38042f185e90bce4a4470e84af0a0612cc4828467116e22f4451893f112e4a34363878d061a0c3c6c383d3050a229a92bd29f23d60e9c978800d247e4a542ac92971a8e4c5c0878ef12536495c3918059117a3c8444b9326a52f4a7c1d392f100124cbc1a39291061e4a5c44a5357821e3bc29aac5e9096e2ff29a8d2f1253e4cbc3579290a3d74a7435893511a8e4bc4006800926a603cc98b92950ab2043c6d68ef108e2007c8f55351a5e2003400480270d1e4d4497f9341252a15648f5d1eb0d62043c790805700b63d5440e9290a5e304549785353a6a2043c9a24a5194a234829a8c10f1f4947ae40891eb11d214e42f49290a69f1abc079534d98d21f029a5c503096145c68b89100a69340e43459032a68f3e949a2c68b1f3d4d0e3579014a6831c2c88a533f8e164bce86586fb061a4bcc3c740bb869602ea99ed0011be23a8299dce7f1d4241ea99cce8d1d424212374c6e904914c0e35286daa3d7204468088e909664c0c29c429d8d560a741d9827c975f0aac87944d7975e135c15591eaa66f0c040845335866a476a98ac02317f7017c4064abb95762fea3b8c77113714036345900c9207003498a44b18ab6006c25684b10966178c48153338f861d1a481c9030b413cce25c8f32a663008c408532f80c24cb61d392daa56f0c3444a888d1176226c95b492d8ab617a41d385a121c2238c191887b12593c6e02c8f1a99433a8414c844508963282995d2750261272e00a89caa13b1a3484e4ea18d563a82993d32706194b6e01392daa65301841d38d1aa64f0c8c8ed50ed8bd20e9c87648e791ce167a992c2ab10814c8e030849c9d43002414c8ea0a643003498fc71322794b9e01283a700ba4b9a60ac05d1829258642c8960a63b17ec2cc84af0966242298dc29517b92f965f291790e452f9600d8be4a633005492b50d38b32434c6875317990a4c227aec06100be3d7285bc55b216d2f960c5804117ca04c2020c01b00814c56356919c97930b343588bc881d303a44b053038bc61afa97fd2ff2605408e3469022a6270a5c11953118d6a09fa85bc329216d4c3e0878db4a1371a3c84d530d8d6209fa985c7450d7b1af43a151238d66448a984ce4b21b6095c0fa824704620bcc20a91e101a93abe1948eaea60f478401d53058d6a4672981c6b108e1386e00f8e1aa60311c497fc29724694bf603084b725ad4bee19f8232a5f3130423352f791a643128e1c01f031611ec8e152f5801a4632979c7ad25e5384e3598e12a5e70c8c3a348fb91f62ff2978c10f1ef14bbe01292a8a5db045408e8fcca5d71a2c7ea4771911a226c3b852e9896e356a60ac0251829313e3fa8c4ea5cf43a444052e5873e0c3a971c897047a26e2970c34717e9031641880c4a5bf0f7c1a150258d1a409296ec68d1f3d4b6e1a38d1aa5b31a3482052d7802a11ec00f8cde97631ddc5d8847ea5ab43dc362524389ba490a969c7e30f49423e346908ea5a3219c85e8d20a07f1a3481f52cf8d1a4062966c11d1ff94b2e2b0818b0261157e346907088ef11dc2af8464a59317ec5d746fd8dfa013a6adcd5b08cd4b1e194813102b60c2a962c11b20694b0e0eb8132a58317ec25752bf823640ba62bc60f18ad4af6346907aa5771a3483e52b9821e3e8295bc4650d321cb295ac68d20654ace346903ca5631a3483352af80be3502956c11b201d4aae741808e982b203460a52a98982015c68052a7804e3402952c3ef0f494a869509032a5471a2c81c52a18d1a3fba94fc10f02363e2a94ec10f1f094a6e0878f9ea16f006c4848467117a212c44b90b6a517043c9455299882a0b7294bc8bb21be4a3e9478466a5174a2c7cf5295821e3e8a949c13102be14da948c10f1f354a3e6468538903b0024281881ca51b008c539528b8d1a3dfa944c55d0a714a1e00d85611a014a1637c9104a50720f415d5281874e09aa7eec1151fb93dee08e8f7a995322d42b341b380120a5c0d98ca8a4ff016c680527d86520c3293dc28904d13dee08781151ef549e62398050a4ef1304680527590862232939c3ed04f949c616c886aa4df012c2128050903f1fdc1698503103d3e1e2ad8f869f67156c2ac8fb29f5b156c2ac8fac918f231c4a8526d85fe1c224a9c85912a53e1e2ac8f8695ff436c12b8afea4d717ec2584c1590fe305240ec81d096149a62f190e0a4cf03e4050526586ae092240ec7f705a62072931c36b048d49861948130a13f158484f43c3878609f292fc55d18f51bb6376804ea4bb494c025525b85ee0352020c01f031611ec3918825008149662ac855b1f45495e391801f182d356e6ad88b6a4ab0d841565253834606942ee804ea4a317342c3524f8cca19bc2d7524d852609f28cac0d5232a19ec2d7524389c60392920c1e3029548e6338861b08a90eb61d683e704f92f7e0508bdf014d48de1cb8780a46b088c11380a0a2570fa41f3912b08860fa41f38109014148c62e6858ea41717a490552238f5e1e3a90fcc871ebd434e8698536a43b105401d51eb836a029a0f7c4e303de029a68ccd19061947561b391ad85ae09228ccc67722d3139422a513f883a1d9a895c0a70a520282894c40d01a9444e2069107881e092285bc30b02be04c276bc6650cce) (ReplayFast.packedGroup 6 0x28a962c41107914b0625b8fea873b177c1ce877ea57f0f2495cc41103994ade44b8133061a075c1cf81d2885f45ec217854e9c6745fc23685cd1c654ab60e5864103a520ce269846c818720cc06152a9874e438294bc00323db11648f652958ab22f92947d2150c4613ba453c633114d2f6e3f88bda9957019c6554e1388b2384a8c2c4592309386e0098e1a903f1abc40f465d88921972137c7f304dd2ace0368ab2a49b019c9264dd98e2a37621e1c6b5078509c628682709907019c6414bad8d522eb2451c07311452236039888c853b01c414e51dd8036477252cc1e303951fbe036800f0d0a1fbc32c84011566103452c528b856e21520fcc45903f149f637b90e5a1ca1bc2160c2c101a9425e3469096a4d7419c345906ca4af1f0c3d151eb8d16407a646c55b00812ace1658ab324ca32328adcfff22a31a2c80250ab8d1a42aa891c68d20fd43fe14c90f2a1a71a34814447180ce11c285bc06725fd422601392e09a8f01b413e4c8d8cb20b2c4758d6a97cb23a445e928e918b11646624003800623146468be499431f0c8a84c8d8d1631ae08a8fce97cb04547ea44d78012135a5ebc25705c92bfe80f868b20312b567a6868b1e8d242619c8e7687a7392c642825703ea0a441e940038006006c48448a38d664b02446c6b324d5000e001888d253e228c95f855b118a2b542cc853711c242ec48b92c50d4e003434586890e3640ca56ac11b2071223646289090ab60484001845d111a2b54481931715fe16641a5868b100641f257fd07f17ca3c4a56ac53102a616cc183900506e6240c2cc834b0b1631aa446c8c51212000c1a3868f0d1a240c446908892134d4c462c00d231a000a451c8a31212000c006912311892426001800d2309231694f80030d66002498e90389147228c00186b3001217ec25784b3001a1a248c290b712121c342cc90889147000c006918526a5207670893091df9179634590888007000c2f281151fad17962f28003023640ea2f2c003021e3e9c2ad801b001a207480380270bca1a248ab91150d5e421c8108dab20dd207698b8f1517ca42022f2c003021e3e9c00d868f068e1a34846888d03671c2c84540038366006c001929e896321ec8658932800706cc00a801b000612c4341800d222a179494e44b18366005400d8003096217961d3935715fe4a2a258c1b300360064004929d26020a160878f208367046c0d98285022a3f12142c4b103660a142ad881d0bca1abc462481d8d561adc40e8a51191912c645181b3050a12c4462c8c5191912c614281b31146156c00484b1022a0e9c0068bd715aa4c5c7e78ef30d161c8c7ea88bd01e6225c93e8fd297af4b9c2818f58914706cc14285e511462f5c64648a38ab629444514c8d822a3f2a5ebc55b001212c4451850317ae323495492ef003a2b541668115048a095c7794c8d822a3d625ebc009022a4bfc7944ad5822a3ee2451c81d022a373c750481d822a3f422f2c1151f7d06ce2f281b3050a156c08d86a5206a2944357902e8bcb06cc14285e511462072496c231046609548c548eb86ce0b5412448a38ab61abc45188c580c224b2451c8c51ff520762ad881d14a2228c35788c5a62e3c245f29066903b156c40e9317118a17a42d088e1217623ac3558f0f0e464cea475d3171dfa1c8c80c48c5918a406c35b9068918b1aac35490148bcb06cc2f28284913340542f3c05b1e69179601383470ab62b541d392db0d1a0c3c02c888f112a22448ad88491176437c49f846708ca168429b878d0b7a14442f285e717422264462847f031604c40978169064e23aa5d0c219043a05a256ac55b15aa2944358934294a317a45284ad58d4a1ac480d48a39fca1adc7fd41b383660a1408d88a3255a156c56a8fef262e3c045f2903295ab002456a805d00c23d949a5902e95ab009c2ad8009254e204425988e90b42178c2f484af205d228e718855b001a00247508471206a3cf4260890908ce166445b88b92072228c45486890e1640dc3d7872f125e1b1a40ed33d1fc906ce142855b03660e9c40e8ad521a6401483f8be5163f4c5c7894ad580121a3c99792e720da4d2c7b9481d874e156c006881d01e62b548f58329256d2b5600680f30ab6002483e8329216e438425985e30bd212bc833481d8e960e9c2ad800d00124cbc1a3868d111a0c3c44a86891176437c38584670b42323483541b3850a046c0a9855b001a00240d9881d17422b545f28bd713ca1a2c004901f1d1a3c4c58f8ea108e243fc12b81f518060e1c1214bd7801a046c298871f0d112b5629881530b660484344871f13ca4c5c0d18f0d20fe39fc80c818b0696166487f8b1f18062b525d0cbd71476401240ec1b3050a156c004868f004e407c746933908e23d3426092a9254e3dcc02d881d20d906ce142811b001a03cc5d08d470242156c8f590b709662f5c5f293171dfa06cc6508ee509823c3a8f5d00317ca4c5c7884d47801a03cc83e90b70966406499d81b309823d1a5ebc4b31fca4cf40d984c11e5d2e8634683470e96156c090800d111a03cc0138ba0911b156c1948803216e26e42cb8895111a212445d889b026604c4232872d0c1e14445eb4ba18012407465092ff21063d2c95484c11ee2340440e805b20d51e363f887f30f190f4e5d080d4850b47ac978828526a2351c98b93570d4a)))) (q (q (ReplayFast.packedGroup 6 0xfec33781a502de04b451f8049013d04b61fd861f1d2e11cc235812c82730fb41f18a3504c628f2096c219043e29141fd91c10c3e290c2a58312813f086410f80f1148a259c1c7865b085a19540db9253147a05bc1318bb7146a01cc0dc83ed1076291c1fd8a410c3e1894521854b149614cc3c48d651d3217ac25d88ab128e1efa04dc38f01e2027c09c8065012a087c10c809b12ce2edc6e881b70236494c51e88b304c628da04dc38f01e2027c09c81e9012a085c10c80f9008a040404d813701aa105409689a504c6268a096c219012a2e645cd838f068a04b45ce85d91ba20692096c0650aa6117c2358dd1001e046c10e82191b9236946c08e2d00ba008c5fb812d109904e6032821f043228d44d08b93008a026c6e881dd001e2e2c5c681b502722e545c8846b0591314622f8e56813f0e3c10f8219013e026452089671ba206942ee85d9147e11ac521845f1c992ede10f821912ce003a4d5c9ab001d2ece4d3800e97332ecc1318b98973b2edc1318b9c976b188c8ba824506e92e6e5cd82631769227e02181410461206e4d2800e8a931d742a585490e2a206a405c45f1b020adc6f546dd8dba14cc759461981321232200c263153d0eae07b822a812b383c0388094857b202c0834095857a086c10e8095080225e400742bd88020af404a8e0f085a109c32a821d043606f40bc81bf15122a5430c87b115361e2c1d5889f12b21f62405c2f70de9100662882bd012a383c10b81af0356100404c8e168803105c40582f7019a109400780510d0a0e342004c519c1e0af462881af1c2d314615e8417012a085c58ac04b071a4cf215ec095057a086410e821b236e29fa3d3c38d04550af610e8219012a085c707821b14fe087c50382bd0d621e9c2004ab38c4a1f42405c27905fa0fb406a87a7871639da15ec415081a4c3204ace0f012a0af420a840d00e209fc3428bee857b383c03882bc8c4709141b6440184fe09f417b83ed01a90af67078095021e003c04a810f042e0af40cc838f0436087c10c8685131a259c3d3880b03ca496a15ec199071e105c200821500e2043c3208623001e1a1440582bd01aa07941d981d2901735ac1224623821e01c41c7836d06ea0f048ba814103a5100620b8199071e188c08784008c471a1408782e8812b0e3c10b8095082e1eec0b98667042a188c358840180da1e9c2008ab307820dc23d3c36d06ea0f0446a9175007609f2311c417042a18660de87f6812b0e3c10d8219012a17640d2816f26b218644c691d6860b14bc18246198c3e186403381010132003c09b868504f918661fd807107c6003c3428f808627087c10c86230c32290452382c988be14cc72b40958436087c10c809514862c544d582c900e20e3c007816f034a19bc33b83fb036e4c7421b844307da09e41b682cb020d0b2610c8095043e290c021880a812b02541c7807105920a748bf804500924d640b792528593116c5f1429d853a395c6d985611d6d0a7614e8da50aba399a14ec5590ab636f204ad357071e086c10c8095059210dc628898d1aae003c0b7866b053a0c4c1f587a706e1355e10d8219162a2c44914845f043e2864221807500ce01b49268e531aae041c1f383eb097614bc36e8e6098a30b241f483f10e8e1d2438584ef8bbe42c2164c217059213bc628924d07f61894038912f0e8d493610d821f04324d0c50c4c51842e0b2410d821900ce31444c6800e98a30e3c10b809518a2035420a81370cad3146149810118a11de6342924c89df085c164838f0436087c10c83d301aa44a420a84190cae13bc50c898d00860ba490c822e8caf019c14b827889df470403881d487a70a441a6c25b045d0b261c7800902de0694335866f053a0c4c1e98ea106e6195c1b6870b225210543a093110f9d0a76004874508161a0c385837306e20b241de827e812b4d5c390838f0cbe10cc218821b043200a49ad816f034a19ac3378677012a010c14e9229160a2c74351834d0ef10a7604d8e97053a13ba04ad357012a4d6c0b7866b001a002410d821f04322864027883b26ba0c4c45981b704f14d763a2840b0d0622cc13d535b8436087c10c935b00ce003c4c6809b12cd4d6e0fc821b043213a435593590a52139c3118621131a0ba424683050dad4d6610f821912ce475a04ac38f043e0864239804500921494914896724a6188c0b7800f03f202542735357871e115c8bf80450092494c0b791d6a6a707940a4484590522112984c711066a4c2299ec3ed01aa0bec99e535185f642b29a5c2fd045d4d0e0218230a67b0bf40254bf797ee2e8299dc41703a94ce603490d8a6570fa41fd521d80b2005c4025129871644a2885c55d06524cac4dc4b8585862e121e1c38b0786487488552d585ae45f2429d2d504cd10d631b885308692136185884d02d12e7e388831e95430d7c12342d195422e7a0a2c14503490b0616882c0a4e70cd4116500b823e16a41b181869ff31c5c1b0876c9f0301c493981ca9b7336e47fb8ff90aba3df26dcd00b1b723e02805c5610ab6402a997c295066208ca6eac71d1ba94c9e1e0807104f14c7603891e2860b0c1408353099ada0c7a17cc41505f20352980c18b002604c21f7c6d90daa0fbc30e87cca5ff1c3c2b8854c9d8f1ab476352fd8c26173431d80e4885f10bc8bf52f180b612e424d52e183c6) (ReplayFast.packedGroup 6 0x14404d821b043e08640148091008a28649148043060a2c1458d86a1009e0256432891d10dd013e219843104a1011673e805102e6105c10a86670c96190433487b101360254130821b043e0114021804901ee25945138a2d143e1bf40e080731ce6288437a849504c60c0c5128a1d0da21c22022c05102e6105c10a86670f76043c6af864b0c8219a43d880910136025432f865b085a109c32a821b043e013c063804512ca28ac5118a33145a121c00781c114421e2c09c8145026a42d434d812c828b1174090869f14621f642a189590e42160c8b08569145104e6510838f0c462ed41838145075214cc5144045808a041c246899305ee2ca40078b3104c607045ab40c794360114592404f80a205cc20b82150cd2024404d80950436087c0278a1b020e0bdc6c380c71645013e239805102e6105c10a86670f76043c33480910136025410d821f0d4204d4182804e826b28bc4cd8107091a003c17b8b2d03822cdc1318b5c825b1a9409689651bee28c2078cb1d0bbe1b7c6fb40918122361c04d82190436263407880231ba23732078c09500a2087c04d82190436286402180c700ba26341a280c1106a213c6e8821d043205a46e640c785620adc1228dee812301441c7809b0436085c10f841702e608543d886670c821eec47f81e1133e25944cc810101aa10fc1f28e910f0a2672028c09b043a086c10f821914fe281420b80c7012208543d886690c82192c54a8a8f026a0144540809d151a05c424a8e7280a3087404d821b043229fc0638417012202546af8a930f620854334864b026a01943208a951536199c4bc82610cb6109c32a8281014e03c4541800f037a2a243c587d912b222bc2f58533152203dc8f7805081e3087410d821914fe25e413180f1151104d610d821d043e2814096c3050579024604d80c70436087410c8a7f043e28144bc8179001e04b454082fd0122041c3738529151e2a3403981c31ce6125454a412d843a086c04d8979043229fc0bc8095018e003c10f8a05026a14b409c810705ee04b209cc21b043a026c4bc8dd0826b087410d809b12f2086453f8179012a031c007826100a203dc096ca8304c6070454440c78436087404d821914fe081406340f1837a003a063cbc30136086c10e821914fe087c50280c712f2478c10d821d0136086453f8417043e2814066836d04ae188a04dc09b0356026c20b80f107d2085c1c580d5025a06b404f82fd012a06bc0db82c8825b06dc04d83e9043a087c04a81af082e085c1c580d505da4cf40f840f18372304404d841701e204b40d78205027104b60dc81b701360254130821d025a110c1f19299035a0962096c09b01e206e40db8417012a087410b81af01aa06b4096813505ee0bb617a804a81e306e40db80f101360254224838d24de06bc02580cd018e0b2610e8259825a04d609a800e83e3282c5048263141d06e60db809b082e085c5e1933c836f03c404d8417042e0e3c0b981ab035e06dc09c81b907da035412c82f3176906e6078809b036e105c1c78173035606bc6088138836f05040f887ba827345dc1b640f18136105c10b80f1071e04e40808dde8273026c07881ab02e60e3c20b8095042e087c09c8215035e07a40f190b312da035492982fb05ea25a4131896a8273026c07881730cce078c76240f18136087410f80f101f2018c4b188c081e3026c20b821701e204046ef80f101320e2c3d3413592fa098c4bf412d9302003a078c09b082e0254130821d042e087c58a804b141203dc5058263035e283a04dc21d0136086410f8a0701e2026454e810101f207a44bd809504c2085c0db8aa504c62a7c20a809f22120b72078c21f0432087404d8a0712f602541308217178603c454e83ed06fe0bf406a813708322a9455c812d046249e45538425235601ac6f091cf15622fbc08d878b07f63a5c1a1861f22f6484c5568e6f1d7e156c6e2412d843a086404d809504c22f0c10f8a0701e22a7417e821707da035420c8ab9026e2a9404f8a9f06fe25ec114825723562ac43c58135025a07ec90c4135823624348e78e05056e3662096c373242e38143468ece81e3086410e809b12f60254130812d036e2a940788400825b0a0404a8bc3043e086410e809b140e25ec10b822b07d2027c54f8263036e2a92078c0f7235607ec8e7811b1165026e04d889f01360504118842d0cb6026c0a08219043e28e40788a4b0286290c394843102420cb48a2894d0f821ae44b381e3012a098412d81b7215a04b451a40f181360504176821f043203c409c8a350136050c5218967028206640f18135012a098451f917f04620bec12b8bb7036e42b403588e50da628dc4058a408273087c10c80f112ce06dc096c281043e026c10c8141033204d404a8a3d04c628dc472822a81e3227c04d409f882a496a04dc09f008608c404f804301360e3c04a826107d24cac0f88671034a085c117837f0c32463c20691cc813f026c078838f012a087c10c8a45013e28dc09683ed07c60fc41f48a3d027217640d28219043e259c13081fb075504e610c821f1472292c4b3865b085a290c39491ab148e1e2409c88c70f7904e632d86550f1214cc2f5412d882a086410f8a45042e0fec74b91c105f2035430f86251482291c52482f31486152452586bb0db9027e04d80f1071e025410f82190272)) (q (ReplayFast.packedGroup 6 0x1c06353844b044611141128469029624d41a1447d88ae089c3808e3f051211f4529478988ae12cc25d8e3f0e031a9c36d87990d1111f605685e3218a234c4098267044235fc64d80b9171a11f45c7465f8bee17ec26242c9815e04541b78d551c12178c11082251c6a12e486288cf21ba06042c882c90cb702bc2d4865a8593117471c82c91b46156c29a45eb8cea19fc1b7845d09ce38d40288d551c12178c1108223039617ac1cf879b0e022fc436d8e3e86df019404bc227044648d404b80a2815f02bc08c8221044a0dbc0bf836b0cbd10c6035843086df02bc08c83070896088421e822506de06023bbcded0d1a397233cc227044619e45b08a6900fe301a3acc221044601c40e64701888a10f43d083c88dfb088c112857302951ba6268846c86df05fc2d4836e8dcf472c40685e3112a4b9458040af822a1b9c1a280ae8dcf0884112817e815f1ba473c8221044a02bc37346e9860e19ec3368221044a1a840c085ad00164632373c2210446072c3da81cc8dbf072c0e6839f24d11a8603884c58442088c222843d090e0f241d5c0730395032606484c523c60eaa2f6c4b9250d13161d580c90a1e08841118d6087570eac06480510896089c22782250bd64634117825f234e01321d5c0c900a219b422584450cfe113c21e84c50bd6463435687dd08b60eac1178263232a141c49c88b30ded131606485ed00a2089c11184450cea48b41b08e370a1e455c3e780a1098903262f68051001608cc34480c9066a1a841b086e902711a86005806b0cfe17b48ab866d0a0e1a8236ecda1002e204235dc025255d1a8e7528db1250e3952350c6750cfe0144113822322e613ac0358d5d089e10f416e80511b1215246f880511c223a1415b8d9e8193002c8c68675088a17b48ab87cf0cfe0144113822322e601ac11980090cda0884227843d044a121c1e48b01098a0b7428380c903021a82064c44b04461114112853d029603243ac922f0de91a86225843d06da153439e87688a93089c11085490d421a8c0448a35017e293a351c2270442088c50f80bf14311a861108223010602dc0408b068a93198404085488cc3089c1118a550112289a262c1f5089e19fc384867509d619ec33682270446141c247846d057a131433086791ab91986113822114d22ee405b8ca6898b089c1118d451b2219e426245ed8e2e1a82028cba90cbe014471b826306c21a842f640518cda19fc283865f175201443308009023617aa330c50f0cbe1a8c38a86608d47197c3368221044619d424385fd0e2e17b40e6450f8cda088411186750016003422d85fd0399014633d8c850cfe123c3a5844b044e088411184450cea113c21e8783231a1ab43ee910508ae003422d83ab0dee42d41648587057a465436889d312de264c4d389d513ba275c028850f0b762f6a350c7150e26121a34fce351b620ca4752466b80d60732330c5ed001d0af615e8e4e8cbf3a343458e7e8cb7391c3458e3a8cab208c40246258d1e361230ec3c50bf22c022f6c00b088a113c8ab8065055d17ae21884868bbf04540e645498442088c59a80b5162513be38c913c890f19b42228675087a0f242fe8b00886701ac06b44318442088c222843d023a32745264427844e088c00480a2884b364c2b08d78881730ac02644018cda08841118675039a072c1e385fc875719ec3368221044a003422d817f03020dac2d640e78cfe19d407384e487531c4c7634373868238f2189c227044a0132182c01b00323522179c45d0cf6089c33f822524750b2633d82230cea089471e814b0682161204bc09705560b24380800f05db000c73c42c9812e0aac3808be2857b479473f4263844e088412cc2d901ad0946030824fa18e44c211bc003023a3a6a0f8c5790afe03920e0c717063906f61cd81b985f6097a0dbc7111a9906be12a8246835b11bc3bf41ab8b8a092420d80d482f30cd4205405384b64d2c02941718972356a0a2c145034905be3bf87fd0bae15320b4c3951ba905162e985d90a9904e638b87671ff2174491b41358e2e376a085c301021504b691f870881ff173430e80e481e31da43f640c99cbe0d0a063c6330f0e1f5c4aa87bc813711b42c340918a3a139c27486210dad0146307860b13bd013e44588af0bd90116027841700a20e3c0b9804501220db408d821f0136086c0638965237d031e10b804301fe38ac06a409180a2013c0b98417008a0e3c063809100860334311409180a2013c0b9838f043e086c04d8045012203240078257021e494a064c06b0089031e10f821b01360144022804f0122025608d91be8123259402180cd0489013e02280510136086c10f8219143226349148043009e0324007894b02de086c10c8415160a0e3c1b681110cd62c743518e7c809f086c04d821900a2087c50c8043160a011491480ab0cc2197c21984310caa00a40488b1b009e237404a847f10ea232204ac0f109ee2c4a027c2190436026c01480512452087c50c8043160a024458d86610cbe10c48b588b1009e2c4c063809516421d2c3ad8b1d0d461dda027c21b0432013c078c98d0d4603c2027c865009d031e458809b04360864028821f1432010c5828045245202ac330865f084e195401480950e9644044ae88c309ed025623f86a309de2c72048c21b04322c2421984310d42025411b824e808b) (q (ReplayFast.packedGroup 6 0x6402c8227044209ac43f880d04b20b221b7c36f1ab9102e1408eb0875701cc2564305844e088c02880a91ab905ae1138221044a02fc05c8a068127025c3c5867b044e08941cf8b010bc602b40e3811f0e3a1c943a783450756019403887a10f4e159434b80931a8a31fc19a83051a92378c6b785910ac24a340b588bd0816347a049c097073e2c040e387250e9e0eac032811f00e21e843d385e3015a159434b80510032024c25c866b11a61b7463f8335084a356a36ed28d0f15024e00c839f038e1c94191874f0e3a047c58080ad0f1619ec11382231d5a362c0118c7f066a36c46f18ea50e724a1c2b0928d012624ac3c3872e8d2f01441a2871d023e02b43c5867b089e35646c18e5518fe0cd46d38de3002e1644946816b11a634ac32d8c85253119ae25c90c48acb1e2c7068d531afa385425c80230936234c63f86dc8757025c1cf81c7023e479a176c6af09590b263c580271be1071e580866d0442088c33a85fd02360eaa04bc22104460bb40388e4f012e0e7c58081cb06e6000c8fe409785da01c404b82c9001d025e1768e4f012e08dc056878b0cda19d4213811d021e071c00185fd0cd60c1434b92db059a37e211bc0710442088c35f8237039905860018e9a812f393c1768071089608841118445089e10f404b80ad00b60734213811d02b7000c6b3409785da056c7278071012e35720adc2ed1c9e15941a282270442006425c815b12ae1e2c3bb802300e2346c0b04777844e08844ab878b1afe0c3c44a89cb0cbf32146914565844e0bb41108e4f003212e40ad807109260dcc3c582230aca1ddc0ab8a41162201fc32f8b8c8eef089c1118225151a284403f8abd0cbf09b412441618f1605846bf933111a5056e03880af089610f41b6815b0f16379c0b08027218d1596038878b044208945d38ad102aa201c466856502c3392424d82210446178c2f481cd023a38e20adc78b0442089496d8e070aca197c24d88d31022056c0b08aa88cbf088411185e30bd2073408e8df88acb1e2c1108225061e2e9c5688895090f055440643738cda08841118675160215940e540c38186201a176c2ed0cf619d43bb858f088a112c1a187bb06e6131421e83c90442088c0e5865f086201944328d491ade35646ba84871aa52196432889e8eef1eec1b984c5088a10f41e48b010442088c0e5865f0862019471e832310ea227c00c80111a5632143bb48759a8a35646ba8d5310ea0e9c1868d1f1122321443d88811a9d1eee1b98445087a0f2471787bb160202b42f18223044a197c1b78e351aaa052c00c84b90aa6356a3ddce2f05da390c1b984450cf6112c33a83430b1e368c2b087bb0cbe0dbc71a84b91aa90dce176811d088a10f41e4867b089619d42c2866b021e0d0c4558e691c1a39c472c8da7074e15741b948ab80063ae47608e19261e121e1d3856106e70ca461442ed888a10f41e4844b089e0dcc2628487084e043c33582ed1ace000c6ac42ed8cea19ec2c382ed10cb006400b8da685db0024113822123d22c04056886505020bb43c58e0d1ce2360c1d380231d61219658080ad0bc61e2c4328e0d1ce2360c72c83a7004602ec404933f1cd9219658080ad0bc61e2c0018d8d1d823864011928d074e20244a2878f10ca4bcc3d68eb50d061b6a335c66b1c5d0dce222843d07922c0405685e30f160884111811d0396197c218806500a20dcc437889f1c5e382471a8d7f0972008c86390c4913f014458080ad0bc61e2c44f8e0d1c2a35f425c80232191227e3c58b010bc6227c7388ead1b3612e494692f6913f089c11183a7113e360c6c584b917fe2d64533489f874e1e2c58080ad0cda19fc011880d10fe09ac158850708f921be00c801721e6369a1b9c445087a0f2458080ad0f1635146aa8d591aea354c011886f06e60c12437c3a70f1620344374875874e1e2c05689cb002a21be43f889525b609ac8b78f2d1a9d2196260828917fd213662a85388f4304743d04835859a3a9a405c6a708ae1a2237ec1130df9197e110822300e6197c0e647bd844608944a747a18442088c3d047bb8446089461b8b6d024a2b8a3d3c22104461e9a3dac05122e51e9e03581ca8f4317dc03981cc8f3711cc8bf479983b245cc87c80508f1702bc6e747898e261da201ac2270442089451f8035140d1c0614c822e8cab016c47e42c988b2003422d8400807f195401f40af815e1e7c164466b800638e2312c227044201b48fc45df8ab6340229ac221044619aa164c53500a208cc08a82c916020884112817f062202be0578e308a6b0b24110822300e6177a189c01110210b261648313022e47b2264ca2b14ae0224538447d844e08841118549099211f45fc807f166511f605a80b917790c4e1648117155602b42f1866d0442088c33a844f087a089402883130bfa35848e9806b00ca0d8c0c082dd0b2211f431285530a6a1a3c75e8e271b2e35cc32d8a65119d196e05685e30cb514d6227843d05ba37e46bd8de51a9e14d447188cd0cb518962f186251bf237946a789ff096612e48bd8dec8cb7431424e84f10a9111f6754868f1be90c4e164822120162aac90842c98442089408a82c90cb60602164c0af022a197c1648e2f08ae38d40288e09015a178c11382230cfe121c0fd823322e635fc6aa8789218a234c23e92090e020c4c69480111819) (ReplayFast.packedGroup 6 0x2b403580310126115c73a826305920dbc1748e1080ff02bc33d866d0b5e19b433a85fd16020e7c3c580af089608841118445087a089457a8bd116fe055c638807f07920db4038807b062e062c0928127190a098218bcdb521aa368a03fc22515ea1e2c1108bd102ae31c41118b7f044e29dc580867b0cda19fc18b83110f3e111c71e8c4900a20494607807f1a9111f61648c8505e511a693d8e84812f018c3128096886317a424d44019c22431473a42f38f16007c697407b81261bf40878400806300c4113822321f2024c019c1d90f6900c60188d5d0066005c6d6403381261e2c057867b0cda112c1138221044610f411286fd18fe00cc1b885b105e610c40ac8cbd00f62832019c22504464624087814b0aa60c8c63f80930dfa004422b8221231a131435087590396178c1cf803304c110c6113822316a201ec53142f38f16089c1108223044a059465f807b2371098669b90e11a5101f60498457222a1a2435780c8806301f401880171ab900c6018809322fe154c2368221044608940198d3b1a4a1bf463f8d371a521a2c6a18261021e462435083230dbd00d635788f0806732145d440318442089401a803100662a9a130c7130126115c33f8675230a44f4275407d80fa3572127d1170125021619482d080fb024c00b807d08d21ef46d6407d844e08841118085143201f45884085844e0884042807b148108de08d91ec812708dc0498e4f0006102a11bd1ed012505862f4920e81cf43c40e640938126089c111867f0cea139c8b980e700a1025e02892348127024c451809682b70204044c089141105561138223044a101454080831409025e04981550e36025c72a878b0442088c6b0879f078a002c02a806500d638340288b011ab2360c1278023251a2034469887f0cb60ac4130826682ab025c72a80930f16056c6ac805b02aa01443128d83004605841e3800d023a043c5808e591b4e178c00b91cb0b3232e47364155812e39540ad8d5908fa0af411b8e0d00b638bc049878b044e0bcc734886f1942398c25d840514a6055c0aa815919361b9c6c184311cb10bce04b8e2f012619ec1118675044a1c8417991891b4e163c1948aba85e71c84225844506460d0c17985f916020e7c1bb447d812e08dc7068093089611141448e63194208cc1a182f3060b116c27742378ee6024a0adc093044e088c21380a902c2014204bc0970032056c6ae8227044602a4051806700a1056e4518092812f024c45180970126112c1108223088a113c21e823700e2058464e842702b508de04b830482c308841118236812f024c110822302c2025c087823780e23274200409782c2043c3c58051057a025c2028155046e088c112916d1a01025e0288161046e024c11182250972130404b8ea319420bcc30e85f91c6a2c048c4839f06463462179c10f1b5d058611b80930f061e2c33d82170cea0bcc25c84c1097a12fc68a8db11d4605840288097057a3284408858f1d4a23a467c85611d3614dc2d086350b26013a0b0c221044601c464e8161080108de03b80ad00b608dc8fa42f381261e2c179862500a2101415e815502b2055c40888d30c4a0884111806b193a358423e80030dce17ac0e6447da40a13c470c91311d350af624382bc880b088c112848915190bce049840509220bcc6d8878b004601446d086dd11a611f2248c78b0126101401192871022234c2488051094a3284711847d0d451296028878b0046201c43d8007104e129470a8ea30512099c5e280b505791296028878b0046204446984a51c4211f689890c509e2178c23e8b0105620e7c8a444a58f16008c40888bd1a4235042a98cf91cf11246049840505e7088411180710ee60f1c64e82810396250400182f31a6d101611082231af2101403883c7193a072c0018d8c880b362c3c580511afa1014013801f0cbe35ea244c227044a2af403f8a10880b204494388d31b26431465085e31b222c04144839f0809121e11382210446121c588807f1481121e1138221044602240418a18812f1e2c00f80271a6a32146fa40938126025c3cf8e10884b01bc8c0436f844e0884408914911a60ac424e84f101b90af6113822104462e3458380811469098614491571cc5024e0498e4e849f005c63f8da684031c5c8ab40938126025c1b782bd0a1e093c10080951b15080613080510032016425c8405040244c421988d3084a204c68e42018972046c00c8059044e088427882010a6a03742f182b121d619aa100c0590f1608041358c7f10fe35e44508d23229232140138d7a880b1e2c110822504d22af45c6848710fd0806688878b044e088410b822505060a1c63f8d79080a01fc5088201148110163c58221042e088c1128b11151a080620286370402063462f4433844e088c5378c0900fe2daa212c2610a1e0144113822109e215041448433088a19d46c886a50911093e15e826100a20dbc00c805901261e2c011856505620adc23e84f1084a12e4127442584c2014433d867f1bea321469a8e9f092211ec33c42bd86de006402c80930f160af425284248acb016400c878b094b008c8a442ed80e60bb215ec425056e0af46f8440b8f4239e215ec09306de016400c878b084a008c20582bc8913455c36d87110f990af633d867f190a122415e8678884b36241b78093044e088403784a500de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63601890fa82d700c46b64167806232520b1c03117a5056e0188bca82ab00c436040e78062430a072c031178d00ee018803a81ab00c422640c9806210fa057c031062902b60188264815300c407240978062035204ad20d0ab2356a049d20d0ab24472044c363236102160378c6281070274910407b85460c0c117407980de2eb2028c06b041a3e0a01bc2050c5e0604019c38f035100c60498223044e1e64028807b00d6021403c8031012600dc37e880d112a089411191890646088401985e3039e0e7c73c85e91d260c341e28e3080a301ec0398e74806f01ec03980371cea014403d80711c210146018807b00d6021403c881111a6203443f80511aba12cc1108223218a44c42f181cf073e09a4135828705063624315878b044e088410b822309e60ae405f80b902d628640c6818f0c0a344c42b4037812619d4028867f00f601cc275806b010a01c4259807908ae00c411082231b4236c46bc8a73101a234c43f90c52262178c27881cf0d4a0e7c1358689056202fc01b86f680fb115c8ab407b844e088403d82c904b2021203dc221044600cc2f181cd023604740e7839f00a201e4049845700621e2c33f867500f613ac40688951cea39e471885e91a1e3a4c98f8e8c80f7088411180330bc6073408d80790062203444a807d00f6088411180330bc6073c1cf807900621e2c718830f25b60d144688df080fb01e4018880d10fe024c02884d10442088c01985e3039e0e7c6ae83c708d23842028c0510c4a088411180830066178c0e783c700fa17a4749407d80fa39e2041c0850f3e01c403c809308ae00c43c58221044600cc2f181cf039a1afc1cf810f1c6a203444a830d25b60c3c687869f1bea0d1475480f304ee092203ec11d00fa1d6203fc715222901460418d891aba020c028807d01290146057867b0cda19fc0288507057a01fc05b8089019216d2044c78b057a02240ac822704461322044c227044a10140448154812b01cc451807a810b0c5c3c5408384c601e4018880d112a01ac110822300fa073408d81cf073e01ec3c5824f1c62343c746407f844610cc330808301022caa03ec5e3006501ee1108223088a10f407381ce80f308841118445087a015405681cf039a046c03c842700f629848fa87ff079101ee110822300aa02b40e68079084e1afc5008b2680f301e4049807b2406134c530407b84460154113807b0142481a03dc09300f6134c903407b852e2c9a03cc22100aa089c06c850300aa280463c403380f200cc0568b01073e01f403d830f0442088c0198055015a073408d8e3080f7225c03d407d8f160884112816502be2ac203dc78b00f20884111803300aa02b40e6811d1cf21664746810f1b5a024c22b822711d214e42ae8e8900f607649a084a280f700cc110822300aa02b40e688e9023a39e40878dad0a72157474480950966234c73a840100be28046c4403380fe00c404982270442088c408880711d221ec03e807b1c62046c3cf8e11006607640398d5d03960e7c29c82690aa60a2474284d122f501ee03f8031102201ea019c07900fe39d43c5807d0b2e164c018881111a600cc6898227044608942008051093a12cc05485091aba05541ec8081141101f603f803100f22024423881111a600cc2c88093044e088c1128e7908161bf473a8dad093612cc03d8e310f3e1d740288553015204bc0ad8d5c80f723a403c816300f636b42c88097010a39e42ae8e890f161664746870b00f902166d6830701261e2c057844b0442111421e8225023a153497f87151d120d0c1b8808482c701e403f807b1b5a00c440488470066164404992610a723a2473c811d25fd025e03f807b1b5a00c440488470066024c2a992610a723a242b88e7880f7024c11182250dfa043c73c8c75029500ce03c807f00621e2c111822502be00cc3cf8e3100f6102c4088bf511d20c8c29c8553025205446d6407b80f201fc3c5809700661e7c718815f006239d403d8811101a36b447488d3112a26e47449103012b024c8bd8cf70aa614e473c40338126089c111803300f201fc708878b02b200c40498445089e357404a840b1022201c474887b02c60abc268884c82c71e840498221057a1344742828904d22e541cf85fb1d26071c1d38e30812b1e2c03c815900fe00c404a40978f1601e40ac807f0062019403880731aba02560288e75057a204425988f480ff01e43c58221044a058c0b3815d15461e2c011809308ae02bc113822105e636244fe806b01ae0254459407988fa01fc20580930446089c0ec80790946098203cc07f08fa1e7c3d080930446089c0ec878b015e112c222844f087a46546ae836f00f202b4903849f06da31c203fc78b012e189403f83178046362203fc09700e2088403f8223193a0f1c58080ad06dd025e03f8031044e08841118317012e01ac8fa8c9d04c6204446980d909e2472c24e8e9a86df00c48e58e7884c701ac13182c8862f1e2c901807f006202bc33d866d1b12008c8e58e791cf6093c2da42618062472a03fc0310126115c3c5866d044e088c33f807f04c239d474985071b12008c02f881111a6251424d84b306de014470880a91aba12ec2a48e8505621a9418b86890e3a38c21b7ce9300621e2c038879f06e638c41cf879125b61f4c4988df0862f00c48a9426180fe04743d3839f0a6a) (ReplayFast.packedGroup 6 0x46c01849a382321c741af874f0639268633486770b5d266e26580a8931b1c3499949818e1a1a9c92b497f9baa1d3e4bd874e8e8b04748f6407980f201bc11084fb005506f61a090f315b206f43a24179836e42c40bc497b87be444c2e2897a92fb078c0a448dd82220ccc46e497ba3c2025a4bcc7ad21ba432c35687130fba0ea43d285e3073e240429c496b89f612b20ccc19902fd14d62f8853492d3132c0f84967a26604341af83330991121e034848692cb060c33e876892c7186c054495d866645d24abc5e92551235e46b806511a125163f483671c3d24d6199831f11bb05ac18e48db8b8a025a46bc8bf11b6000c46888d703c623748998cd491bb005445f88db00062344786868b1e26078c19b8935045e094c46e88eb17bd24d6150822903b21e844728242826b0ccc09a48d7917e236c00188d70e42234400a800f0d0e24d47868015123524d689985bf06d6387c2e2841d11b924b616a917c91bb44cc46e48db917e005446d81131e15236e46d845b001d205e86288172445246e3458f1291fb103420b81ca91cb13bc20d81ca91b7005478548d791a222fc00a88d711ca0d044f288fd1236236c77a491d822200c248dc8bf11ca0d0446892d504c1236e45f8153021e236a47ec8bf11ca0d0446890f305560984001800f0d0a23d616b886b08320922472c0151e212376130833d012d236e0f18cd491af22fc22d911091a3006400a8ee491933c4c463c68b1e19230e722914f17b223065c38096917f006c00a8ef09167018c67748b1823e00c2457c45923b122ae455801b0032005476d48ab91563bbc0088f1e9157005c0098ee2913f0dd41298096912710ec1ac825e911f0dc421b8342875f391420e888f058a0ebc04b488f883a391416280970662243420e8e45058a025c198922b083a3914162809706621c5c3d987ed0c7e223c120811b0631223e72282c5012e0cc411683ed039d222e345908090eb0cbc01d486f8cee235a432c063040a045443280970192336a432c063058e03ec06b485b8bba176433b866f22fe139a0c9c37d02be064a42bc40f02cd101610e840484c70f7c131469d8a2a1a72426c12507aa1f1448d80ea8fff18f428e80a88fa70a4404b8413083a09fa0b4c30b02d2223c2a9882322fe11cc70d4169861649d49804145828a176476281688f7b10dc22182dc8f77130414486c68f6b116499c47a7803632223cdc233045e0c8c12593011c36154c3cd46ff8bee134c26584cf00e615cc2b580a907c6191c32586fe87c707540e683e31d2d1e861ab836703b109ee342827a8f3f01c4380c6ab05321c0413dc27d04f61e661198e8b05ea13ba3c8c4590e0e147427285ef0c420ea2383c7dd0d5a441486087071b811e2e1cc825e8eef3a2c1528ea68eb344cc0d5833d26a51bf6236917f0a3a07c2373d1df046511f606b847d01bd1b7e8be8365083605fa36ec6990e5508560e6821503a51b06379866d0ddd1a8e2f18d5a8d43178c693469f88f63c2a34bd0810d16423233fc0fd014519ee2b98cf88297174c0a541c5822e071213bc71b00e2474c13b858c8cf30c0c1c680968a9b0f3c0ac885a8a1b0c0c09687f88a171f7435686f089ef142c2a642718a1a09c446d84f68ceb0eec3d58419064119b620e87ec8cc315bc8bd465f8d1a3f3a2dbc40d02cd0d2604081251db503d62db834901e900c601881b68cb7006493f46378736025a312c3dd248d05de10d8611226e05da30ec5c308be458a302c86301d517ae82b83a72021170608690b28b6316c42e08b6d0bfe2dc22e0c6010c0e2de22d8c60b0c1e1814664459382ae0df40ca45778396073c03985fc8ae314cc31488be842b104410a40838a52020a2b2c06310820fb4051454d8c6213da2a4c63502ca216a28dc1df025218243949245129903d628d80f488670e0421945418f3a1dfc3858746851f461c8b3828e8a6b1c542d285508a471e0412f82fb21e5143e124841b23c2091c0bf81870ba60ccc12b81a889df0f7c2078096899308cc1188319098b441c0b344a5a196437437d830d0a721ca43c744a3848a091c118822f082a0ae224fc071049d12460158b0f015e1ba2244c56b0151121e35784d301c911f6291810a8817180c10e81290e52102a238c20502fd11a629786ee889f3c04819847b2055113631d81cc88973f247e7847b1de5111e32186450ded1116093813e83ff0e8c31c83a703fe03a43eb443f83e245fa21ec5331cb64592219c129032d10be7ca8fb31f5504ee09d8b18884f178c0e9440b8c5214cc2dd8ca9112510162e0888a85e30e0409f40f585e203d2200c44308920d0a1ecc39503450f0e089857305790dce22d871506d616a40c38caf0aa1060660e89b8806706040c385d900650dbe1028180838b402c2d48089038a2c2a18bc06100b23cc2113c22703f10c56086819903010be638986ad24790bce387857105790b262e685ac857b0af42a640db8012036a160c9d10d1100c60189308857b00c421742b980624c1a04fc031013d0a9601882c0852f00c471941f1806207c207fc03101fd0a1e01882f884ef00c41e1426580624bf2131c031225106ae01881aa84c300c449642598062490a127c0311791089e0188ea0844b00c4238422380620a92110c0310aed085e0188baa83b300c48c541c78062300a0c7c031231d)) (q (ReplayFast.packedGroup 6 0x1b4433786670c6a0f6c014846b0d7216c40a880eb053a059c20883f50286100c2a4cb6d16ee2df44b08b628807146c30f8633069244044ad8dff061214445a68a8d0b262c42184ca8b08662cf214ec15108060a7428d861f06121dec59f85111679100e1378a9116da2ddc5be8b63043a2582075c3030e1203ac1fbc3f5031d09be13783f707fa31ba137cc930806316a075c21b02a20c0c38486d10cde199c31a85b107b600a423586b904de476c24680ab031e0b6c13a80cf0196003c075837d0812130c1a783d502562adc2a48ad689872b145618961159d10260c2812705e20b447bd80031eed0bc61ea82f081d7182c4d383d501d6130c57940eb87aa18cc880895912be43f443480eb23e60494556426f8da216c418183db00521024368830307b600a435c826e87b7097c8d6818e84df0df413783d50256189c075863322e109be1ed821304de2b121edc21b07b60d246298c5914be18a43f983dd0d3918d618187090da21a942fe842500e612b4372824904be0aac246804c8c4f0d3c1ea812b05e22c0a222c7f10c660d2462b851107b60d3c53642c18582084a1edc51107b50df63138c4b184a2b241ee837d0889189e1a783d502560bc457b46118a36184430fcb4316de2e04549840b16c9184631983492202256463486110426077c59f46118a221454511451b96ea2a6c5b48b471712102e22f851a881307f4204840b16da2ddc5be81650691102e0fe840b0c1733946218aed07ba130a205c409134e0f5420584c38702049409f440b95e6284c56e85190691102610f821b1451031e28880c683272d14619819318950f6e61a8a5d0a2a0d220c9c45f0a22130c1a488d9159e309c42c8192869f1ca4095816c869318cc3e542c187ba09bc5758ae515a22afc5088ac505c6229a137c3dd024e05b4075872910be30e43658c20842730f45748ccf16e631940af884c83fb07f410986090c162dca109c1fd16da184466541fd8c0e18343078b7a82cb144428a8a6a82932ba42888ade8287086410e829d155900e63198639155e2e945df8a45162e2eec01c834881d32bac6688c67187e2f045ba81651099031e22f84c281370c0c38486a5073604b422c868708b608cc368809b0e8e150c3be87810f3a052433786670b7217441a780c70bfa03a4076c3b70f49031e006800b018e0fb409b933b012d031e3a5800d029a1a1c3a3845b08ae002c35c85b1018e03b414e814313f2277450189c513d227ec4c587f30a22102a0a1c00d0016084c0a191010f96256463481fd03be276c28889e683fb270428889c282870fd41fe840902ce206a076c00d001627544ef89f313ea27bc4d585110f0a2f6a04dc3030e1208cc36884570736175c67f877f0286026c30980ed0736002c00680c703f9084e3168639135d07f6006800b0399031e20b80c681db0c0c38482330736175c3bf814905d6026c2c0866508b6003434386a50eda493c0768e2502fe07f437b841b019a088c24641fd88b2033c28340ed81360e6c2eb877f06061c2411981490c260bac2c086d108ae33fc076414987361fa40c740ed8736175c3bf814300160034063800b001a1a1c8ea825f009a35c41b4876d02ea0732063c16703a5026e1cd830304661c2436885d708ae33fc3bf814305d61c8422d800d025a02a404d81210292031c02191db0215031e36886a50d720e6c10980c707c207f2063c303012e031c20781fc818f0fd43f386270e961a1c35286b91a0609d4321863d0eda10341b3825f008a031c4f38971137626a44f189cd016a03b2063c26f131e26644ce8997133e26441eb8601018d09be288860f0582020413789f7140616f43e542c192ea25b44b9897707ba031a109c6870582264c1ed808112dd050e22d83ed0c3e025c054809b0286084c30c804d23aa097a109c00b0a0a084c16d80de87b7264c13789da869f1a1c70f877c825b04b4119820385fe1b3c38441fd801a002c956412d825a0fac1cb83db0e7a1cec1a785430f0219bc2e885db1a2e1b3436780e9045d05663ad8797064103a62dc874b0f061a1c34284590606025c3ee893907ea10544a28369082e1bdc12f886f008a02ac074815913f218d44d841598ca6193c5ed8633135903a6006800b03fa080c0ac89ed135627d407489868407003400589d717662774074898282b3181c22b851108be1f2c4fc89b1131605646e582028f971fc48d741fd93c226144d489e901d305643eb80e903f91cc627f90c08c3b1bdc2e3c63d03a910ce2e384328a1b1444303861c869f0e5c39d877c825b04b48c68730825b1cc41ed812d0e161434367823286130d3c1848b75151a2d3409487ca869f2da45a58b57069e2a2a184c6070a22117c3bd8a9b16aa2d7c09483091f111dee3f88633235e0ff42018b48869f0dec3bd840302be0c244ad889d069d274e10d8add15e62b8c56d85110fe218cc30783fd235d064e0938192934f2b1c61b8b411846311c616821d0c1e100c4b0c7f10c6614448d747db92c21dea3e5c77b12c2064a3bdc4030fb51b2e6ff8192825b04b428686cb0d11143638484430f9504b61ed87310ef604b428682ff04591cc64e9877f0efa19bc39886890d961c2422186ad134d274e224839707361c24367822c887b144422f81290879269e3e687cf0e62455a3ebc4090fad04ee09d828a934b) (q (ReplayFast.packedGroup 6 0x19bc333839d02be031c0a881fd008a311461b8ac7185a310c5a087f307ba1f0410e851112a2241c3198631188e1b84620404586061c2436886a50d7203a4075804515e62bc456e8a9115da2b8c56d87f10f0e18cc2888176808b0c0c38486d103fa11ac35c8127079a04ac6658cb519e62dec67285110fe20ff43a88633024a23b4636854d00ee02040228bcd14ea09d4067810682570f341c087c1128e25348ae8dff0256339c5bb8cb30f0e04947d88f9908f6065a095c12b16fa0ff43c386330fb104ae092816c824f07f45ad8c931916323c6488c8107aa1fc431987c10a2231a420240e98da21a9407586d101d22a444e98aec81d31b440fe846b0d72087407481251f2e3ed47d78f8d024e04ac0b68cf28257049410e812b0f0e32d423d82f08257322c64789611901049e13783a5008a324c2038c1a81d32df42a483fd16b5031e09487470736059c1fa841108261c2c3bf866f0ffa1c840748143024e057c0fe8549018e2bcc56e8aed12c22b8a094c73322ad049e6228c37174630b4623860d0c7214443e540e9873616dc0b384130e421d2c3bf87fd0cde175c0af81fd01d2049c0638c43188e1d44611412795e62bb43a88ad281d32d3c5bb875116f9031e1c083d5024a05ea01cc0cb0e420c0c38486d101361a9435c839b025a154c3a3846b131a1c2c387839d0efe1ff433786670072057c093816710ae104c13a88df0d72154c337815f02ce104c2db80c7082207f40a8800f07b600a4204837d01d22b3c3a88ac081d3031c2a981fd02a2052407440c78c3e146c3a880c681d3154c0fe818501d2084c3a8834f1699049e2a9815103fa04a4093816502560d3c574412b824e154c0a881fd02ca061409583d50702064c0a68cad027e11ec7cf418595ca064c667416582560f540a4819302ca32dc22f81850ad1059609583d502ca159c0c2c60511dd05962cc884c829b04ac2b48f9311de166442c87c4829304ac10d834f02922b7c57b845f1b52458c2ca8f92824f086c2a981fd024e2b145668ac315921fcc312851108be25344a88907116a16542b141278aa60544093814d02ca05b461e416582da316461987b3219a117c0c282d11eed0536093821b0fe2053461e8c33189618cc286414d824e05b2094c55303fa187c0a690cd0a361fc43198129167e2d1459e8a85167614441e8934d080904a63f88165043a04a40c98b730a1a2d9a0c9c1290702077c1eb894d228a0cb20b2c7f10aa607f45468a8b15322a24288845f03be1e1c7379136829b187c06387510a3603ae37087b3075617f40e740c7969a2d2c5438b5308162ce201cc39b06061c241fb839b019604b418187090aa61d1c385877f0cce19bc3fe839d0e1e263401c80ea808b0aa414340398b6e0c0c38486d10aa61a940b285fd084a0eac370818f0bfa01cc24985530d7210dc20b8039036a476c0a683fa8073154c0a881fd1f4a011408484550326146c01c910112b231a445680c70252077c54c40c7967e031c59e4193843606c2022c55303fa00a40228193036304ac09384c31591064e2a981fd0a36187c31983492202256c6ff83090a222cfc0948a8c82cb059420b818e82cb073c0afd1a107da057a075c39b019604b418187090aa61d1c385877f0cce19bc3fe839d0e1e263436886a501d61fb437087b3082610dc1d585fd039e46840afd1db07f504f60eb81ce81d7199c33783030e121b442a9846b0d4a1ae407585fd0926109403984ad0dca04f40a8815f1f4a07f40b2821b0582064c09381b08327086c30385150102131c46c88630516076c09581928363086c3038a17088a28520b2c611043e0874502415f86061c248ed8106827b0fb40dd81b10842025a075c6b907b600a4214813d01d6057c1bd829d05d5057e0b2815f0c5a077c4aa910082cb0bac0b28c4d043230d2175caf915c20866299845f20bd03ae214813d01d6086457e8c53081632ea10cc15f03be251c4a6915d1bfe4404219840281d710a41bd8d0681970c0c38486d101361a9435c839b025a150c3be878105d61d2c478866f0cce174423591570e261c543aa87570c6a0f6c01480eb07da025c1fa80cb043210a62ff86090c0e334a10cc13d04320dec0af81df128e25348ae8dff0faa44042198785080718cc57a415f82be2b245658ac30a663144261415f843a100c3298511220230bc60f8c3112b614cc0af859c88071fc41a491af0c5a31221bdc37b2202256c6ff8403043a10cc3e585111865100e57b814915f62b7c2998c5106910dee316863319e9086610c8d0716060a7662c8cc719f6087421e42198fe608645678c53189a30d4613821d0a22057c2b8421983be1ca44a68dff08662be457e8ae10a66117c82e413d827a30fc575816519b904f609e8c3d199e2ba463287db086504f609e8c3b15ce0596219895303bd04f63168785220225644ad8c691bfe1efc0ef842918722b14610815f0329032e1f6809707ea1ae40658cc9199a332c61b86030c5a1e1488083d712aa1efa065c3ed012e0fd401486b9043204f40b285090a22186404c8cb101962fbc1fd413d827a33946718ce715da1fcc316821d235d04f614e8ceb19e62bcc6378c470c521fcc10e837b02be04f214ec6330692440410e842d12b22bbc5788c690f0a1efa10cc6010c1a33a20a1c219043a2ab2075c3030e12) (ReplayFast.packedGroup 6 0x1f6e1a9831c8fb3160c0c947d789c221023eac8d325e11f4e2ad87228ae3007c2b847cb8b32007c8e547c58aa610223e0c34b00462fd23dfc45b22b11e768a3922285ff0bfc04b479799da1cba3c8c4e122f51e1e31f83908f0b156c528477f80c21dee8e491bc8c57116c88a42718d8a18ac138477188f6008466f475f8972492a3aec0610a851d6e2ae83290ee1108e35284228eaf0d0458681a7234507de1a090f30b0607da3aace45031e49ca1fbc71706c20fda3a8c21101ad01261a08b0d0092468a3a7c70b0b0606f21bdc71711ba0dea3a3c44119a91d0660b87228e7f0ccc392473da2f24c02392cdd502d61c921afc3350e2206dc1fe83ab06be0e341f2831e8c470cdc73b4485890a188a376c6ed00991cd628e89628c6314f4928459f88f63cfa27bc5bd0c6213dc39a859e8e67148437847318c7e1bda395d1c710111ca632486048dff126c372d11b23791b2e030826a87231d941c8876c89f3352c23644a98d5e12a4261c4f90985198e1f2866289f714ac37443ef8d520fba26ec4fb09b91afe236917b262e464234ec6650cce162233ac32907b919b671480af0d7d194e34186f28c9f4b0c0e946398ae645fa244c61b091117c6585875d0be2122231bc5291c1518d634087cf07d608ca2a8c3e7055d152e2a8854b0e1e3b5a319c2331d164b7a316c2fb124d189e84c90930f5e4252312c4db08d9188e24180a88c3f133c4cd461980de25aa308c4d9090611b2299c8d30a6518362ae8329101d182e3d882d08c131c541e146058ebe4332146c01909820a32301c05d18ed17fe31f812a8bab1754346900c8bab426c80445b9a18219b43f686f30876370210ec3a7043910be21785b920b6157483145b98ab6427a146c28d19ad0ae615c83828b6f002404b912b04c103d643f88771056243c04680f50d8916c61298255012d077e129825503be09822b2c0f90ac901e603784d102a22c3c8bd888300f216222cecfd30ab23f32277c2fb0c6d0afe6df85d5015100ee15f82cf007613bc6a345938ab2338449245718ab2166463e43b18f920ec22b4c1471d1d159e0128f188ac72e5c0e9454d80e617ec0ea45498fe61fd43954543900e20444668533917a3b32296c59919850fde1fb831c8a470e4c277451b808605fa033c29b00ce385a287c5cf0b5d14360328a588a0b11ec72845018f921b5a27ec71b06421ea418f83eb0716025a26ad215095e135405444e78012439c41985451b7e175426ec5010151135e1448940898f11a40d144c389fe02a223bc849260111ae820868b209111a61cc912687e30fc4559445f89a6228a222c165048d10f602b8017101110ce3459054837f3f24769905481bf140c04281bf01bd10b603084088853296c8b7440b80460174539880917ea23a44239292881333044239300880f1a34809440580c24a02201d22507b20cdc0d3917e87fb1d0c3a385d721610fde4bd832087db0dac0c343dd874e1ebc0bb41c1863e05ac0e043db80b612e496b43d7887623921eac4570f210bc600c82f082b31d540ac438d871a227a1e8c38b111d0f3614a87d2828b1c740a243ad8736148a01bc115006d0146334805082730d8409c41db8716076a1d5c439112509ee005827a874b1c6c33a439d823a1bfa1b9c10f06e50e0622c934e86fb1a4c5ea437b822225721b7c10f12f901a622c8068810302041814129823604a21abc11b18e50d3e08a836e865b01841334309803611da181c6150ffd022608b808885ff1ac464142f780024b1a023c52d008e4cda178c05924ed0bae4d0826485a31db43b3924f1342191c2e880a88583002412740df80120b6406f429d8976016c2f490c885171a3c80f421389fa11a4109414b8b9a052a143c5210ded029626e80a484df17442e9876702fe16ca10ec3470439084e06c8505042508ae7dc90050b323ff2111c06104d1087602e928a8433239c444421389fa02a20c9c70d0326455a0d8c66f0cee139a0c9c98d036208a438687c30e8226341cb81b107ce1a9c0c986d504260864006800b15b2063c1728e970826107c0e5421988ae116435387c30e1a1e944c083bf0c2a088c27342138f861a9c3868741131a0e5c0d883e703261b5428e86ef0d4e1b5428e8677072e084c01d86f284270e5c0fec7df0efd064e35387c30e1a0bfc0c941df867e025a0edc3df081a0c4414386790c4506ee00580df01b20bdc27741b18f861c343a0898d072e08bc35387c30dae1c34181833f0327025c0c2c7e301921e920bdc28914f505de5c1830c82db37641b0874e82cf1ac41c58311075a0a9413f416586ce0d5c04b415f8bf233e448683c50d5a1cfa0a8c4d10dd217548bd402b89a200ac5d6815082b71c542a84151a2f611b428f81f080d301a426b800e829b025c0ec825b0455052640a815b2281050e25b8092812b12e404a413f8682053a096c655002212ec07188cb104e2f12095c6690d5e1cc2094c3c10631049e296846c824b0d7c2e2850f012d041e0f1917281d718f40e740e988b61c548ab40cb88b6475a063c8272176023c23381d723ed026e20d8d08807300e411940818cce19bc8924045822a060a01cc09b06061c241cd8045007216e43fc923f0efd01161cd8885247e1e7201cc3030e121b4404d86b9073604b40658721007204a43a3898d0e161c44387877f0ffa)))) (q (q (ReplayFast.packedGroup 6 0x4428147ef822a27da181c67706050c5e4c58316842f046c10b4607802623ba056c0ad0fdd139e02e8a10895f139c25745db80d63b522ddc3412345084e33882128a83176c2a044f58c760c52279c66511e111862f490ed218a46f489a84f509e6181c2dd846122c528e62ae865891032fcc47492888f3b1e744404a37a1ee244251ac4df0afe45ea4edccd721ee1eea416c9db105925a615b84048cdb19b44b4917e82571f9c0954a3382220c62518d18d00f128be22d918c945b19dc43790c0905f455c7a445ff8e3a33f22dcc073105d12b63578e1d095a17fc26585b8928f45ec2368151232e251a515c6410bf90fde08d83f694531c0c2474a0b82a2282a513c71519f928961db82f881db1f740764a2381d20ab2442c0711109282e268917b0aa6282a248c073092128863868cfc92cb031c465446980ae3cda1b9c37312c904f660b8c128117178c00e8007104e201441880e308d2030424a81f3027a022a50fd2b911fd28760eb81cc9437000c81544a7896634f20f0c45703c1011e27084a7008e46ca453c01d101a26ac4534a198006278a50bd0790006415a50acf9d00063e3a503ca0720e9284e2ee848e9423018478d4503803a015c2814a0f80ba00444c9485389e24a144294a0da31a40e2505c5390afe178c25440ed8d4e03b2504c4b920a120be53992948e8300743a045d98e2620ba2a2c8390bb20dba281c0e3007d10d626888a285071acc2fd88a300e64a3c0e940c381c6007402e80c304ce03041418434895f00242a284d30a0612ba503c00320a528167b580031ecd280e011801f1dd128064f08fd493ff12e406349fd8d4a01f4394c6f10e521bca4fdd07b13f31a2c84249f7840a072a06fc0df1189260e2f780c9130527ce4508f0a93df41ec42e906687631ab437883b10cf123d647a8bce93d301ac4d3459d8b3a3f22076c7c901d926c618690e1112a154c85f89b093cf270c80e49d7874e275a3a3c20d0bf90f7e1e483df0e8d014631e80508853201c43d842893c7342c83b49e18d163f3a36cc6150bf9162607c804a859719c433b858882b7063c36c413783aa04dc0e640ad859602b434188d4823304640ad49658232259232cc329081116362ae926087db0dac1f64469803a030a056c2cb06ae16349938359015a19621f6c3ed030611a40d549db9152270a428c66f0cce17f2061c057018517c622d81fa860714a418188508b4b16942f8415b8b52056a323c2eb0b6a191c0e649658e2a0dac2d489648187004406142518976005c12849d780b227344e9c01121d110a61d3826b085220224e6c05924f5270602c80171381271603988849387157475749c1a1d2335a4ddc45903c12056004802b092113761e0881486c70d8c31744ab873a137425549b19a72126a4d7c05b00c23b7a4d5c01d17f526a603889a7821e447a23ec47d0489267e035820508f920b6012843c8b2b165402740b1816220b45e2499d8d2a1b124cdc281219629e20a7c341029d1f5600c87d4933317a49784997804a4a1a4c9c023251a4c5400388d310fe209c32a4991847a08ec42a498f80323aea04ac019012926366db8f329317018402d8f2a862f0c5c7f3498383da074a456c019115925f67e1868b1f8105c600c81708ee312dc3b8497780b24c622b4c56912a525d6234912092e31a34830496b92d63f6a4b6c68d213125ae3458fd892c70c045ef496192c2004c00b8ee092c33bb40088f1c92bf22fc77f80131f11257645f8ef900263df24adc68f215525664ac8f0700323b9a4acc011002a3d020dcc231037208ca0a7c953029d2556346868f2145254e1189351046523ce25c8cde86a30b948ed83310b61085e1e08071042e23cc99791c4863f016c02f80611e2d071e1a88359170e071c04b8331063d254616b85b08cab195425d8cd701722f12231cdf308c524ce44a887f126525362b0930092670e9c499450580321412092c1170249132672284c88b9317245d845ed80b617b2477c01f11dd223e087888e8ee300543b8466d8cda11b24a3c4d107dd13f61d284fc83831c5c0e04935822224d21ebc43907ad251600c92ee8e9f01243a74635821e4902310c6210c69135635484d4828b047c0a246318c2618c2024c04915b1198626786608a1b043c2864199821a0662493c0151cd50bae29e82ea8ad30fa42b4452385ea148a063c019018d084e33b82128eb3043c3ac45418736150247bc4391289196e25c865a82cf01c42c6816706ad10a615890cb085123c633491688197047406548ef831600f2476c68b1e99239e22d90d691cb041c92e48df80d6447a46ed18d1fa923662c88032916b186c2c34865a3a624341c5835b10c922b640888d30972341497848a780ae3d0a44fd18d1e2522768c68f72911f0f1c4478c96912747140ea488f91fe14342fa8e9c91131ab43ee88f705f1221622b920090d31ab438987dd254a185a431d131217a119a3b2c00d2219175e2eb8764850f1ab43ee82870a15217e219904e90b30da449c48578a42141a30bc7dd0e261ab417c87a50c2e1f42426c68d0d1e4112420c68f212d206e34690428fff463495147fd8ab615647d447d590221f5230cc027250d140e0578832884b1094281870689cf134c30c84e68ff31a347a340798d1e448a015c06f005601e23f9c68d209d1fc603682d31d4d) (ReplayFast.packedGroup 6 0x34429c81428a9303444b64509a04a1424028804f2046152415591db06461a3481385e90ab2024c40784b30f5a4c0a2a4c5e9203a050c80d45398bc61292284c0d121a512960f18065257e23fa203c33d054e08ca028c68f006201441bd905480a319ac346840700621a84027807720b240b4043892f0bd201841d3826910fa014482940878bd201841d3830d06ee225444890bf10f624fc2ea9323080a1e3c28482b322bd01461d384a4809f132c0279037009e021c81892b300a23cf225fc5e902e1013e04380d10f26013c25f90a121223d4400c84bc897f41ac7a584b9097e0e9c2f485d517fa266c46744bf81a2422a027c0870f26013c7a280870f26013c83280d1003241e425ec061074e26441d38061265208e48a4404f81a2156402780511e9e0bee1d385e9237a1294474887d112e0bec202405181a202542f48110809f3d0c02c804f004e20947e580d1047608f442a839f00a1013e02c80190ab2340440888090f7212f425f88e9117a24ac42790cb0d1e249429c8c130a9218a42de884d068e45bc5d0804e909b374c10c4825804a3da23dcc153003215646808811097a12fc47488bd12561a3c49285391826152431485bd1ce608623c9d01d202e405479a80d1012a17a48104087806240ac01890530062101c79f8031209a016433583a70d4217a425288cf10fa17542028269010e08ec40446a18062412a335c03101a225c2203c031080d014641f806b040a1fbc0f385fd0c760c54028450588f61414412898e851b0ac41464411917642fc208465180b622b2068cdfb01a115d6030801919ae15064098532827f044c2ba813e8823006425c86a10cd50346068868d0a8240ca1e9c09701920eb6105850c821b076411740d18abe03441e98cab0d1a00c408687f300063f3c7a38027003212e402d90890ee60c8c14083ac821b32ac3c6868d046a3d1c208907d0e1a43fc086907b0aa625146c78f6c8823016c25c80190ab21e4c6808025040a3db21e9c84d0f190eb602d82ea821b04341a08d6303790bae00c80c7000d097e136886883334c6c1e98623012d034603c855f0e260344353823504be43cc56c83410f86064c15487430af613bc1d687df13021e940b5841103320bac49c425fa59e03443dc868d00621fcc4268061092608d483e8fcf0ab2009c3af8f470ca2476c15582e503c6041c19b88b301f2097a426c68d0fa34a5c83347b9a59e03443c6868d20fa15648c2906700c2194410287931e8e476c15581e30a1a0cdc45980c88f27156400c84b90ebe330c0108591062a3c32328d0670d4e3db41c880250ebe3d1c8ed82e5066e03de07b85d88627008418940d181a201e487992cf0f1a1a34140907b0702419c25b842509cf01844298650884b0ac4178c50b050e49b2068c07909ce02ac21292cf0f1a0bc42af8063084a1f74356868d256241f483d81430bc60ea451281e310e21f4405380a30ce2080c06842f18abe1d2c34692b120fa41ec7a380610ab212dc00c82f1120a4a9c431823b09ee0a323c6c0310fe5185e2ac894489cf461438982350d5a1f741c882b10f7a139c30b831f073e103c16e84491c3e0d1442a92ce89cf1ef430b840f00ca078c1c18d0d05b90e463ee8713050e1bdc43785070c860e4218fc4e7063d1d4616d87508f171ab43f18793031e1b5a3bbc7dd0e261ab46b48869046500c601880788e9f138415582e51d16452c03dc07b04bd00c622b918d00611a063c884e10556476c0a380a68cdb018c26d867e85430a840ec80c90c73081c28645418e3624d227dc635080620e2018c0310c1201e227cc2350d1a044490f9033203208747e744f58e2a01e20a8ca130c7100c60a8879f006112a6223876a87df1bc437b85270a0d054601883ef259e054401843ef80561242018c031257905462af842309960544254828107de08ca254c65f0d1a04448198f47068e21821f7c4cb06461a34088903320ce17a41d38061136105460a884f9259d05460fb8a3509a20544374917b07de13ec254848f0152190427a44f983ee132c22b81fb0abe4ac4234c2350d1a487c088903309f241f20fbc58321e62c3456c87b9068207dc3408540863f0c7c2348f628bab17a486244f9874e17a4252887d12d100c601889e9190d133e1d389cc81cf012407344cb86f601e2230d0bf21be431421fcc5d23790bee11c916e806300c403c40e7a1e62b642dd82fb0f1500c605580310d721184346901901ce419a15fc2bf08da45ec2bf8484857f133c2658485087d0556237878081cf1ac498d80e700ea055409584cb0cda187c15f926d0bba468419b82a5079a1bc2230c031004a1ae408892cf26361a3483890b71e8e08fc786862307a6025c35882a50fd21bc46e084f886330a94358807104ff1ddc13f8291077a025a11fc011053900c603c803106f6044495a821d0d1a419c4e28fce82231a348404031856e017411a812100620444426868f12b6101497383a7126621f485f90df0df61a342ea878d1d9217a43ce8460822300c411a874f0d1a41f48409071206617a41d3879c80630adc02e8025046a04441bd8333006208cc118828104961a34347826710f221b411f834506320e7c85385d512b617a43ce4741802a1d022efc01b0bbd23c6220898291df11744c6417180b605c21afc25706bd141600e85048a07)) (q (ReplayFast.packedGroup 6 0x3a7404b887506a604a21c4c6650c820fec1c44581804e0f043fb450f87823aaa27bc6770349024e1128683012512d691281a910b645ea237d1a5059245fa1c4c3c1023601c40e942979342143c14b4363809e4b720e8cef1029b0044790413188de48da013c237259e26942c0814d03a24ac402787f325ba156c00d8027211608743bf8a510966009401090831ee24c9478840278222006c2ad80610bd20ad4652821d0efe220434788e311c212d43468025004e08ec43d88432176099c3d3828109ee08cc191859302620e242e441d18b020534958804f0fe60d8c7d18fa70ab217a40b881d086c70d8c84582791e950d8e00d855b00c21a3c34685871e9e423425c875f19864a9c01285911fae0d8c7ba458784f23d1a28bc32f1ced142610580d6829b4b3c4d292b1029a160402792dd08ae1a34088807920fa145c100855d0646482c83d44cb8646046c0e0414d8b02142495884cb029a01e2265c04f1e761a347cf868d0222132c7864509a5621604027868d02223f3c7cf907d1e8e009c284458180a6157a2a4cf9d13e63f32265c06100262fcc3bf88d30aa634e42ea414d8e2e15241198e77054e132c0a6454986620cbc26584d08a13005c253c55d0efd10b6119862d04610c9e4a983e90289059e44185fc828b3a3c74b917a80a71c740b385ff0906014a08fc0591e85014e02981dd009e22c46f0832700a622c402784a680a71d1403c872506461c74027811f057a07140a28053259e154c34692b11f3e3f3c2168f0c89071c7422d915680a71c742a08725065e142404b811f057a15bc02984830b4a12122a0c33124550d5e04b818f0699024e03283c1265e39941ab86570126105404b45398e9e108a207c40f09a1142608f871d06ba0c8227ac0131e05134604b81d90699132e1ae87e91c3d0c861dc832088ef11dc49444b18f2e3482253c68d08b601e47cf907d209e080483d80790d1a4ac40e28061096e18647e7437f868e3c8400d8f3e868f006400b8f8e864f3e1479a9011203a406c7b0856112890c967c280171e690c661bf925c85f707ec79442f392f21cba175d0711eda000c46242e99a3224bc75842cf823a0bca14ac76105290ad62f49288856713444a3429d822a47b214ac3a90fba184c31885d70b0d0a3e35484d101c90a2e8a48d191d620acc15a8325064e0a3a13fc11d115909e625c821d8ab6044e37285d481a306c445a404f8996013c03f804f1bc2034427c8113009e01e40ccc45b21b204642d481c30629044e018868d0226413a0a1ca37099d044e34690330286013c089845b05d21a343478143009e044c22d80d1043a1ae413c827f033217048ed81bd06460d1c1858895203201844e58f0c83331a3c0e4827f11a212f40cc427f81d221020cccefd0042066213cc04f08b61aa427a8688843b013c22d81430226034410e85f12166234413c8efd1de63c5478489af265909e6010819904f2018413f8fd1265a421a13fc0610d1e09fc1d3908d0e2a150a13fc0610d1e4b6c7948fd5139a1c542a04279a0de3d0c4eb90688333066480a421d8286013c089845b1989050e0a1804f00ff116c03f80788287013c068803104f21a3c8088f6720ae40ac82a83a7043a04fc0748fc920a641440a1811884f34ad406882350d1a044490f8f0d0c4e40620e4c0e9211906f67ea80e91fa106661458f350e2a194209fc45b039246ac09f404f8abe013c3c64093852208bc17a8278809f013c03c406d80e20a541d98e16809f024c027806d00064c6c0de81990c460ba4167868504fd06f6027806d0e021a3406881bd26262344088907b1e1a3d1c3e880210539024e049804f0c464c6c18c4093809e1a3406882350f3e024c85b921f20fa3d1c30b907a8407199c31d878683df009c7e241bd866e0cf418c40398072063a027c04f0abd050e2f1879c809f1e3494b804e81270d0456c814321e502064048807074e12c2027c04f123a157c02790f301020aac203828106820344018868d203206f481e9047205a41049aa839f012506f6346901901a243cc155828125621e3408883a726aa41ea0a1c70b037206f41cd86bc8127043c41c84a50a1a160451540818abe4ac402790f305020d04018814300c21a3404085e90fe6000c0498f4681031a3406880811ea500e6352870b0fd209d43788521040600e43a14143a562013c879828106820344018868d20263ce4814800300b617a4049d2f109722592040c66b0006018425c82eb018e08ec43b90d080a317a42ac814305f64102027c4cb012641d4049903f00a2142425380930a92013c20380d10a720aac8ed82e51d16043c0f18065094a2fac08381ef01020c042fe80970c7e0f5c13a4539874e101c068810f094a178c83984b7102d129e84780938a92142402780510a72024c40d80610bd2000c1d381e323f621ec4668269094e1752049c5e90b7a0aac5f584b3012516f62ac82fb0bd2050c96c453980a214242a4804f0b7a41ac8ed8323000603442ac92b3080e0e9c29c90e08b7b1a342de90948c4f005497345bd8d1a40f402885590d1a000c2848549009e101c06883a7094a178c3138e008a93034484e8051009e03442a485bd0d1a42a41558e8b05ca000c20381e300ca2fac08384b30602024c04b85e3143d16f602780510a92034434690a9080e1a3406890a50006) (q (ReplayFast.packedGroup 6 0x1d493e43138e320c4c765854e86271c642a78cf11dae03fa175c58b05d50bc64e4898902ae26b2175c5b31b7208ac4f642d3a4ba46ec27b848c858f1d9446142b786ca063a15ac5b1031e2f7214ac9e5031e08bc119833f0b610a2e4f282c505ae063c97d809684e313fc03985f31c39097e1c38799045d096e4a48d170465094603089330bd2118211ec01d1ebd08ee9858232844f004c253421980463ee20ffd0030326401a0f7cf2f00ae3d7a08fc5850c690446030805d1ed103d60d4867d0b461da2049c061023d01be330806f0bee153c2b584aa810f24240ec92fb09a101fe50d903080f326042099212804f24240434021804e00841c0807880f7302c4674027804e0d8a027c415227d009e01392b0805718a410c40278042009c03f8cab046a013c01592ce809f1ab438687c323b60b9403d833f0672096c0c284d08057044403f80270042013c01581ef12121a342af807920f6413c00d855b01264b4427880f483df01840f7868d20f60d6c78641efa09a41c483987711e1500ae015807e8223094403f40f5a1721c1c16382db0aca025a03dc6ad0f86476c17282ab0dae0ce403d407f804e42dc07a8027216e160403f92cf0222018449990bf21be157c21f85d480ff0b3c010402b9bfa0082013d2b1004e008402781ef0e1a00ac35387c303260a5403c402b83fe07bc027802709d21fe425c802b00fe01e404987f105a60bc2015c68d259e01e483d8289005507fe01387f283df009c07a87f3009e0dfc3fc84b90d1a01fc088816120e103d618992ce810f063c97d83568057463427384251369009e013802108ae4d0403c40278b021a347a392cf2562094407a908080430d8c013802b00421adc1124027804e00ac1138020804f1a3483e80210056021c3468f4720f61a34013903300f2116411a918d022220b440f921e810f157c043802a818b0e64116402ba562008485b92bb03fe08ec2ad804f0056006c346868f0042009c1388f4700b612e43af8467004a08f445b88bd1172233444b90dd093226e427880c5207207bc7b2859b0532097a138c01b04e23d1c25c8071025109c679e903b012b17a404a423b83fe00ac83a80270ac2006c7a290310972119c2f692e3117907fe95d80210f3e07fc3f9802108ae32e403c41ff8b0207fc346907b06521574905811083ff00ac2af41298652000c2b0846721c622f42f1884b256d03163b98270805701fc010d2cf009e4b74010812908b208ec2c080c50d1a0084015801b02224b9c175402b8b0203143468021025201a411a8f470fe6044400b802b25ce487a094c04f25ba00842c080c50d1a01e4838907d20f64614194855d07ba0442062c021010f289c03c402180424b3a028c2b5008f0b94155804680434ac40438051004204a4189804f25ba160403b804f0b160184346868f00f2157c83e8f6d209e39f474086ad0e261f74194855d004a0adc957801b1a020a2c34489f5211231ec402849503fe0312189c68d004e013c1899032825301842c0832f06c60c14346907d1eda413c094907a865f013c189c68d25ba413c840801b0979021e9588051010e115c518802708d2157a043cdfb08ae014401080271ba213e2028d2b1010e00841898027009e08d419785810d1a009c02780790abe41ec83e904f00a24b742ac850f122e006c258897911710146346855f20fa413c02890808627009c027823506260cbe8ed82e5055610041c9834307d2018c6a84313809e16043468dfb25ba143c83d907d209e0ec484042b585561f5c29c4087a562117422b868d004201dc02785811bc201e496e855f231a143c043908080c7018c9334271a06e40c481d82b51f1508e6678871908b6463435685b50c8e19141f887a280434b3c95880610042013c11c868d06264b74027868d1e8e09c43f983050b160d1c287908909721a3411a80790abe41f47e7918d26423eb404a85df0016277c2f1802507c6081490f427188ae08ee98f80788473013c34683131e8e044496e80f5802e12f2010d2cf2562013c96e83bb065e013c3fc825109d2162c1fe8581004210bc4ef82708043005c030868d0512008460a80f519ae08ec11c850f17e916063468313804e40ca128c45714610086030868d00420c4c469891504a109c68c6895484a3018400b8007104e12ec14489c104a205ec13890c48a1f0ca483e43fd897628221ddcdfb065d0ec62b083dc865f4b3c013832f0d1a4ac408884bd20650cbe027868d25ba005c7a341438f5e050a18ec013002e3b92029cf0d00223d1a013c0271242014a08bc1170639080604b870502b5070628b811706a62f641ab40538382014c0138079040200341c44311917e0c44782431d865e1f6a0e0c053004e01e438d82010fba00340e0831d031e1764117919f07610c761978bc306390e2628b8bd903820d5a029c23700a506e61198231037211047204053804e09dc0294311917e004c7c841c187760d748a64053804e24849678079004e014c02783890a2e46343bb85d9062207021c4c68d231a157c95892dd20f63c3422b806106b700846a0904e838300340e0435387760d6c47c42178fbe387a0bcc335173e06dc38883fd0cc61f3c3378178825312dc4cb40938d1a08d4838921f20ce41ec35d92dc804f009c2c0804f0126085c03683890d62143c46a82910836) (ReplayFast.packedGroup 6 0x4c5c0108225008610e41bc825d236a34fc74389091cee16240258281013202742c58db907160e5c15c921f132a26f44e3898713be26cc4f883dd0436183c1ff82e10fea172c126819710e61bac0918cd9100206541e782cd1d623f92021c68508b2013403180a100861ec420d817f0c96027a021c02108b64c5c050921f009a021c11585b300c63ee4006800b135a02d44f580bf016e26fc4b9832f082a27240ab8989008608bc04c81ca816b0134050800b08b221bc05a85072306040c28e92e10dd902d6050845b009a021c2d99317004208ac4d6921f00c610ec7dc800d00161a14334863d0c920754197840d137e1bc44e480b502ae25cc4c480430669028603182db01f2018c06b80ab009a116c98b8021010e08ac2d98077005203bc4df408780c6002c04380f90a12021c16d8062810f01343428225010e0cbc080409f8e66141a043c45b0d0a01340318687010e103420987670eda174422385ae810f018c04387eb041e003400586850c39021e0268087013e116c006800b08b207ac0ea831b0bf9027e22d8687165e182a043c063009a116c0068687001623f404f4063809a008422d9317001a1a1c005808703b213441b0806304660cf41f4833105ba0db404fc60b0395013634282250042116c98b8457001600a40a98203009a021c08681d909a20d84031823307960cf43de83e90efa162c6dc80a1137a273c4db89f100860fe416f8c4f130d0136103820308b6003417580d9009a116c101800d0d0e002c04f81870a3609bc11785ad0132113204fc4370d0a027c37b40d9809a040c10180d90876008422c886f2352141c18a863d0c920692026c20301b20034005868508b201340c38415083210340bf86f10a420b9a0bfc6850ded0136101817f033e173c026417f88b6003400586850b5a18ec0ea832f088d036600680f90422035c0c380d90ba605fa101c00b040603e43a8806383b21344031823284070a1c22d8687001611641788369010e0764268836104660fa41ad82030db2029a1b4c6870d0a11641b487e90eda1bdc378844710ad0d860ec84ed09a10d6e178800d00160d6c0ec84d104660fa40e9435b86d21fa4103842085e30a1c98b8685044a0034343800b0f7a0cbc268841d08360da43b685ab05e2075219ac2e50e110bc622d800d001611642fe81eb03950a1e34386850fba0a1c19782f10f550a1e3ee868508b20c6c14386f705f20ea428383e5088e2164268432f8d0a089498b87bd081d0bc6178831b8d0a11643ee82870dee18f428342f18bc6116422d93170d0a0894010921f07ba1a1c15887bd0fba13443d2804f06d21db42c88e1f0e763ff411982810a76238c43d82671fc90bae20c82eb030e067c24542eb883e10640bf41a588b64c5c0068687001604dc0c3876d1f72069411582f081df116c2d9822b12e6272417180ef07fe4a0c41b42e78b8e141a16ec45b08ae0baa06cc45b001a002c06c81870c8616b2080d31705ce0b741c1810105ea2392173c45b001a1a1c00584150fd2106c027876d03aa1744913406387d2018a06bc00b082a105c06b42cd8046487a0cbc38505ce065c21587b6827304e41568e450e2e0d84123831b098a08ca09cd255055a0cd409c83af04910916722809f0489060e12b8aa082c7061c0c18207236a0e4425a84608227011c02a81128263083c0e741138e020c7a020c2550d4e16c40c7850080734c5c0898ee900720d6c2df82ac8073288c98b8ee909ee3d5400984451eda00e47b8811304960cbc7b5855d02620ab47b385bf00823d62098cf75008e0acc78c8f6900b61dea01cc44500720cfc1d585b08073044c22282ad04aa00e41194113888a095416b818f04660ab4222825505ae063c35285b107d61b5c3718703067e1b6c19783e90a460904129931701d2044c2db8a0501370acc08a809a822713dc222825505ae063c35285b107d60cfc07486db09663dc419782cd1ed63dd47b08f550aba044c8f68f68813713e409884df01361dac0b181ce89f306c46f487810136073a222ce2b055a08bc151844481371ec404d876a89ef0e441d5d1d505590e46899818f056a08ba1afd31703ee0acc03e913309460ad416b824913fa0d9c1d584190e061c7c13a857310de123c8bf432f855a03de3529143230a1f7400591d5065e2e1c23091e1031e025c117833f01ee0e420dbcc871ebe05b415641798e1e06dc19a922b06c20d640bc835f0ea908a611484a285a7391412b891f03ea0ccc16944e780b2004400f8080897b016c3ea44b1a62e0dca190c11b064112ae20384a4894f006c3ae449594063d62246c1111ec1122620e85b088d309548f0822c88c308c411982a90b6110fe2a981931b7110be7b4906520ce156c3a04425a5aa0b2415a8e2a87c70b248ab82a90dcd03160bf81871da20e5406242c9970e4b5404b835507c509967fe90e3200503fe13282c901fe0ea208bc71b06a6045c0c742b786aa0ada1f1d2d50b62091a1eec05d1eba3f9a1b2c1150192025c1b2820702fe072c0c385d30352050411943cd8dc236521ddc7ef17bd0ec600e8f68870f045423843638b3644645f0435b803e00747ac42718cee19a430f80e480eb09c403a40f784aa03da0efc9e503be0432197c2cd21ca24c203ac075106a0b3419790cf079a49943f643478c220af4244846c865f))))) (q (q (q (ReplayFast.packedGroup 6 0x487c02f809f000a487c0018121200e009c038806d19561dcc64b83c711263cbc14082910836250404b89091df5009e8038005243e017c2ad801b1fca013468080271cee464a026cfe50672009e02f8467180a340443188b70bc6464c05e887b065a0354140834c800b001400184930ab6006c4828c0502c216442f1900719563f9403088631a0213c402690b31f720814317834f107e05ac1ca81ba800b3cbc0138efb000a3ee41ed8ffe800b3cbc0138efb000a400439082050ab6006c0018121097e241446c81fe800b016c035855b0006245c6a08171116e22f400f85e31052212c7dc8005040a2872013c05b0e4201ac249855b0036000c013800f1212400448b8d4102e2241445b804d0bc616444668fb90c5e1264102883f02d613c40dd404d9ff601ac0a9855b0036000c22e81210a62007c77d804d1e5e12e400780a31fde02b48018027121213a44ef89051ae205744c24027a006000c0268f2f097201ac09087011fca087480381ff004e10dc10583bf1d1e072a056c01b0251028e34389a50a2e15042c582dd13be021c1ab84e881071a2c7d2406791d6077a031c6ad0de500ee0f18065021e033404181cd041600ec0ec8337236a0dba01dc08311fe043c0f180cd00ca0734105803b009a018c10283df076e27a40ee8beb116643cc0338097066e040a041c9bb021e033402680210076077403181e300ca178c04186670bea190431e850d073e02b45f590f30966101c1198e8b07920c8c0dd85db0b823fec801845101a6154c34080a3019e4312056c0830c8214341cf863d0c7617d433385e31376043c066804d004200ec0ee806303c6019414082ab054e0f2421c88fd0bb618bc7fd845119aa154c19183412006028c11180ad10f9028e7f481011fd5020e2f189bb021e033402680210076018c0f1808317d60aac15380a30cde17bc3098635107245ec228839506460d040fd811f040a07641cf81bb222613c47fd9003017e033e46780ada1961bec05640bfa646125c9608fe28147020c5f580cd014603ec06789bb03ba17f40548545066e03241d681d88107033405180fb1376043c02681dd0c2a020c2fe84071d160f4a051c0cf1376043c066804d03c601948b980a30556185405f84e4819f043c066804d03ba078c03286710cee19b407e80a30606147422880cf0b0a0dbc8968ad8819f078c8b980cd00ca043c19b81d904160f5c06e40cd8076077403181e300ca043c06680cf22e6028c15384a501ae185433484cd0bf9035e03281e3019e028c01d8063021e03348b982a7094a185415581e1115e1392067c9bb019e03340878063007612ac30a852903c2139417280d7266d034e0338c0108a1033e066803b03ba018c0878beb01b20a9c25280d7021219c433486770bfa1ed406740ad861a02b2066c10f01a607840f18065021e0334078866f0cee115407782150bf6139415582e512c6041a078c0cd019e03be07782a1020e043499b822e81df066c19b836e819f07840ee81e300ca043c22882150c2616141a08ad906de0e6466a40cd83c207740f18065021e199433385f5039a08243258451111a16145d784f2817f01940f180b703e202a431a819d09f502de26d8127014502b67f892231fe500ee0878937137607740f180650076055c31a836f015a223c64b83b517ce0f1c0c688ff0a1a0cec2f780cd0b0a028c33b84e4815b055c31a81e300ca043c06b80bf015a19bc30d861317d6065c0e640ad9376055c31a80bf032a0ef41d9836f03ba078c032810f015a041c5f5810d1166139404b9141067603342c28851039902b64dd81570c6a02fc0ca83bd076600ec031810f015a02dc1b781dd03c60194149829f04e609b404b83970676161433b86670296214427281cd0146033c8aa868701e21bda05fc0d702ae18d401d89bb03ba078c032810f247202fc14f84f301dd02fe0ee815706de01940f180d70c6a48e408789bb007603e42c2833b017d055e08780d3007626ec0ee81e300ca043c0ab829f02fe223c27982150bfa214491c845082ff055c14d8293137607746c7819f034205fa0cfcd8f021e00ec0ab89bb03ba078c0328451032a09cc1368197039a184c2fe863d0e61065e4dd803b03c6043c228819504da0a7c1498065041a065c3ba8735019e028a0cbd26d1b8219fa0cac1dd11fe1434309874682ff214404b83bd11fd055e01d89bb03c6043c0838beb021a019c27291410fe218da033c66f0c36114201dc06702ae010c4dd81dd03c6019431a836f00760a4c14d829f012e0e2c19d8387247246642c2403b86de18d402189bb021e041c5f5810d0c3613948a086ab0c6e00ec1c5847080cf055c0cd806707660bfa033c19b02ae043c03380970ef245520abc3bd0c71047e06c804303ba078c032850d0fde081c22a80970ce219dc0cd833b023d048e1f092c4821b041c2948bea820720e42be836e8203482c7f640f98cde199c077c5fd042903660f1806501460bf45f540d7821e034e032804a817f1ac40388ea704fa0ecc15240b783c6043c03288fd06da0e3c1c5836e816b463480240a183ae20ec62a812e813f17a437f40438086374204ec55b01a5026639e8722810f1c5c1ae832080c7046c03281e3066608c41b78233073207641dc88fd1465013602190b28097003c021c07700521164342845708b6) (ReplayFast.packedGroup 6 0x43cc249807900ee016c05680190972034c1c8913301de028c1df80cf0f8e07d408787730d4e0c1407891bf00724b5489c84f10932118c57f88d3251a112a078d13301de1df40fa848104660efc21d8437021e12e400c805b00160d9405985b303aa072c2f185f50f2a05040a38d5b097a17842ce80a90426280a077c71306ce085a069c0a3010e1a9c6fd808d01ae034c38982331d160d0c3e4808981121ea2069c0871bf6028c04680d701a6002c00682331d162e1c1a187c901b3028c35380891b2a1b6c36b80cf03a61f840d88527012e07b405440d39bf61a9c051808d03ea021c1198e8b045e0c8c1a184370f9201040448d950dc609241a283d101a620fc01c40d7876e0efc2d8822d08d20d0a056c0a3015a4134051904f08b64c7c21940ad814601e403b84930a6202340568391209e1a2c82a80d18e2623da067c6a701121f8c6ca40ad8a62028c04680870d4e08cc74584010686413c06487c90d1602249249054811b064c65090f301a101e63b980a3010e1a9c03c90111e7e018401d808509c6023482682e523b607d4745825301920354781832300763e3c0329053068615740f4840907763f22046c0a319f239ec3df923080f31dcc04684b3015a02e403c803b0146033c0fa8f9d20ea162c838869f0902158434589d5263e41da03cc03b0f7e064c7ce90170aa6077c00d80610d4601e205cc03b0966021c35382e523b607d47458253117e032405c80d58e1a1f0c96981de8173000c032803b24b20d0c60281e9084d02b604684b30ee602447a381f51dca4b5c3458f291e9a486c07b408d8ee632840428f4b01220c147a281f50ab23b947a3874126321a2c01c8f2924363d32042c0870076328435391db0db63a2c3e48342804f028c0438ff5060a3ff40428f2f007601a41558ffb004e3dfc65084b3000902161828ffd01463fd403b8019010a400c05685590f3e3f9403680931ff612e4661846710c6164445b88bd117220a443d889711520234140823306460c2c39683450ea61dbc3c49004811b13c4046826701c202e41588737243d02167fe80a31fea1e0c06a80851ff503563e1870d01463fd47fe86a7009a3dfc56c834121e61d0c15182a90736061427740cf99f239ec2e6811d0146021c01d80650556476c4738e8b0802163c478834281470c1405140cd88da45fc26c81f08147022c01080a2816b1a2c05a40ad8042021c0138ffc8117033c98b808b072215e40668dd7145211b2045c0cf0aa64c5c0438457263e327c21a86a705961a7407f80ad0072044c023850722721184191934901a60d1412482b10116027e18e81d081174d243cf80d520ee407c7a6906d1e26027c00e808b18f503563e0868b18d6058c7e740d381aa00745fa831d029902b698b8457170a07ec16c86bf179e138476180ac819f4c5c0438457263e327c3cf843522f645fc3c884d9019e04540fd82c925aa00e418f8e2b07221184247824b064619cc1a2917f08e6035c9a4801d17ea140c06940d788ae035644f8f0d1de23c04785875b1e21033e8bd84d922fe4c5c24784a304a60954064931722f613643c8810b049601f422b931f0f3e10d404380cf01aa0b640568bce81ab45fc239917b09661e4498b8457263e1a9c01c831f10de1bbc13a86cd05ae36541c885e324d6126c46980d5118e227a06ac01d0a062044069c0131e41033e3c587e30dc62f3a066c391077e13640f885f502621f940a38d950da608ca05fc01d00223942059c437082e06aa056c06b05aa1422052d07f1f9e34cc7cf409180c2179a043c71b10160f14857808681131b6c36b85271bd1021e08d86a7010e02941d283510111021e08d8bd91242008435380ad121a474c1c5832304ee08dc0488087071248b404b895d1ff60224801843f062e178c382818f0042056c36b84b30f5a126c6ad80bf1fed024608d8bd9121a474c1c58091229e063c2d8822e8123024449080210e3602ca05fc8cb119e226c86e92891b8e3df2048c11b17b224348e9838b046e0d4c08b809701220bd41174091812e1a9c10087050122018a052c11b17b217d4353890d23a60e2c11b806505ca0aac05280bf06a6070404b8679233e0c040ad86d717c21e541f740bf85ca248408d8bd900421c6c8e9838d229e02ce16e913c814b0b9408d8bd923a6021c1c48679233e142a044c6a7015a24348e9838b0e360f1408d92130f561ea41d284fd0b161f1c3e48357031e02cc1fd806505ca075433c82f5060219340ad80a504b202fc04481590ec60f6424085e0817f193448691d3071608dc1ba806310ca141a059c3c50236074c005910c815b1c6c1e2811b02be17e418987a8804f3dfc0518ff5004e12cc4518ffb009a3cbc03282e50556476c1c98d77014d028e22b918d22b5027e1cf863305020dda042c06d1efe116480388a30d6612cc8ce802680db01cc22c8bee809b12e40024043921640149a0827b045d009e0028ffb00e6156c00d80030a62400c13280ad0bc6119c7f788bd010a487c01383c11fca4a3414e8fb8804f212c03981d303ae04cc191917522b500162ad801b000614c4002900304ca178c2f48467200e22dc45e882910f623344258027243e01ac0568fef121a0f14191864e804f017c8e892870166464c10c80bd00863cbc28982810ee63f94365839f05f2456a002c55b000a)) (q (ReplayFast.packedGroup 6 0x3e608d903120f20e9c03a815312663b6412b8548809301243ab40f181e20b0480b40f193c6046c818904d262e235c03a800d1e16463400f8a170102018402e906501be3daa076c061002212ec1448811122a1b1206cc075065205a205bc9e500120e040d680b681a7112422082af1d15023690d8f6a80eb0454046811d01e201d44b580f101a603647ef868b1fb9036607880d912fa03b4006885d11b903de08d86ad05b223d2078d2f501db03b403a8fca81db03b406c8fcd1f7e09447eb40ed82363f1206dd3170b762c342ee897481b300841608fb881a7028c06940d78946095408d843705ae0d0c12489fd04661c0c36886be81a701d47e580090e023efc08d8fc51fae094497640cf8bd2497a03ac075011a00241478fd0816f1abc0728271193e0cfc31084ad0e9213fc1104075816e01d43478fb880eb01d47ea40b7811a1abc25780090582037c1be80e509663bcc7df8f2909ae3d62056ce4b03ea095c18c4075811a01d407488148157002426988330d7e02dc28f81b515690226044849480eb197c046811b001a00248c686af070212bc07284b300ea02ac7db8fc71e4e037c98b82891eae250478040ab811a002435780e5096612bc05580df262e3ca406780ad1fa5033e7f08f5b09ae3bda056c0a91fa102ae7de90031f763c94054c7af051243d426740759f721abc03a8fbe811b3f2400192ec811302ac501801d1de5021e00e8f02808712fc013d007004e401c02d84b90926006480080430932126c04284f10bc63f941448087122624544158813178a195404789cd19ae03847af81d7073e0ac406d8ddc810f124c0428fe500b612e424d85e312221eb41d4885d2009010e80090070972006446588d3104e42ec4878813131e119c2e180431fca0a244e68cd7178a1b1415883f905c6146437c869508a6246449186ad0de620f445284f1057604b423f4043803212e446590bb08ce263c46790cb121e400480386b522b61c4c7ff86950fba1b1436182810f5a010c3d2827720060e7c4808fee810b3fec02d84b9010a021c7fe8431200e1c4c8ad4087810a1c548ad4085810a000c96640859ff612e400c808500b60224043862b1ff902267fd84b90032021470140878936178c218900700e20f1c91981d3260a0fc2042c05b0936178c0058687001a116c7fe8431200e009c3b983c720020a0491981d30f5a075c95586c680a301447fa803b1efe00142598087010a400a043c0511fea00ec7bf855b004e401c8de88e1113642ec3d391db06461cb434c8ffe80ff13747f780511fea01a40a48baf23b63fec7f28f7f0646156c013807e810b4cd47f7806902922ebc8ed82ab1ff63f947bf83231942156c03fc957200d01be0139006806f047438a82bd0c123dfc1679003023a1c542a9856b03ba3cbc03f8efb006e3ee404281ef00b601bc7fd4085859e400c204832306521c947f740379efe3cbc00b81c50b523fbc01b832903de021203fc11d1bc201fc7af4085823217e480381c51fde16a438a845b1df600dc11e8d19074e021203fc5350ad615bc2a986091efe1c5422b848508da0d1c1ce9001011201fc0438f2e81130b3c8018885038a04647f28fef0bf219d48034087802e015c7fd8fb91326021688a8fe480ff121431280a880f301e40108027810e009c7f74079846a01e408e80a3010e010403f407980f217ec45180cf011244cc1c880c90a9a107c0428d94811301e40678459263e228c44684a1259217ec11a808901a6158c06b40899c26228c25980a3010e01048188fc51f1640e451d902a80f3028c03c80890f7e03dc0464089810e022411a804126910226067807901461a9c98f8713015a116404440d79b2a1a9c3d4807905921104154878b01b21b8444640d5925a0e42069c0c906aa06ba044c2a90f920edc04440cf854602e6129822e810b1b346eb4079810e00ec03282ab05ca476c0fa8e8b04a6032403c8343086e07a489587ef1c6e0dc438980ec80f31a9c06a40418146009c03c80cf1bf60214140829905520aac07b80411146412c80a90651f3641ac3fe809306520ddc1cf93171e1210247e591cd085d010604286d11bae010425140858146034c389885f019e37ec04280d30e2602e451085fb111a01cc04380d714321a9c0e98b97079a1b5a069ccfd0173033c042877300f2405404980d2810b37ec03c80a300d2021482580b920c9033e03c8391086e10ec1df80cf01e202b407c8dfb07220efc0679133087610dc056877d0466028c0fa8481021e49ac039854d06ca074c10785b30282051c2f084d481f317ec93540f1872203e407f85fb01e103fe1df8d9501fb106407dc41d049103e63678dd6819f44cc1c886a70e1a064c3e183410af603e203cc07901ee033a07cc74303fa1e9207bc6a70e1a1f0c15189e5030a063a067c0790926033c1c880f1877e1a9c3f191391bae1b3c38187a51b2a1a1c2fa8c610a0d03be80890191f7e0f6c79a40cf80f237ec04380a305460aa405682ab06fe0a640488281262e033c1a282b701de03dc07c89cb10fe2bfc1348267073e0ac45e7841901e103e67858f111de23c343ad8f1281ef3f347e78fd31ef21d6c7ea40f18d4e007c89c8dd709e21b3c39390ee81df3c0c7c781bf2099033e1238951049102b60b2824704aa03bc2d84079892601e403b805b01a6) (q (ReplayFast.packedGroup 6 0x2120b7c34102d3032c7fe900301ca3fec03890b71e5e010c0a38ff48087156402140dd8f6603720b1c4b91832263a001c003237d012e001804a818b000c06241618006129a0a7c003029d057e001817882bb000c3ae415b800610420acc0030471055e00189fe829b000c2ba414b80060a0a09bc003026d052600183ec828f000c88f41458006237a0a0c003038d04ee00185428263000c2a5412d800614ca063c003018d049e00186de823f000c264411d800615da019c0030065046e0018f22822f000c15e411580063352089c00302dd043e00191ec821b000c859410b80062312084c0031bc5040e00186728203000c0c3400f8006003a07bc00303a903d600181cc81e3000c0e940ed9e5e130480040e5800607e206dc03b1dd50366001865081af000c45740bb83060b4a05bc0f50345027600d809c816b01ac1b140b38fce12a2056c07907a902ae2b38f2e814710e40594025804a086204dc7d903ed01d603587ee809300847fd404180b6264a006c003110d002649b80038012003484080f100423ffc001904f015a01d4160931720323c3412884e720ce02ac7a3400d81e200240568075120641f497a907f0b320d2c401929a8013008407880ad0006010404d800d1fea0124803868b200a002480180a1870209447fd4009804203c40018ff5015a00241288ffb090e1abc07280b71e5d01260108049001b003498b80a301423c54345889e8143128c02086b9016a370c051809b01421a2c05d40a181ae01d400f84a300821ae405a8dc30146092c98b809b02a600348c6908b01b60e042638fa720de004c0c58061101a20244028c991226211c41184730d2a1e6c050846d152e03b414084b302761b2206bc0f10946010435c80b51b86028c04d80ad00ea003434580bb231a035c7a780ab20de01840878a391f4d035e03a801f015a03c402c8011000e210c0878fa70652157498040bb80ea007c2518255262e2e1c35c8153023600348468dd701ee2f3c2db889d05623d3402e89d319ad02d605180f10006003482b918d0865028e07885310136010435c80ad00ea1a2c05180bb09ce02d406b810f1429035e07880ad04a24a440558284817703c498b80ad0006002478182511e1202ac35780e51dca02de25980a8814703c498b80ad000601d405184e71e063c44789825107023c22051c0f10a62000c05180b7140e415405d8f3e816f03c40568251016e02ac836906b01770d9c0ef40b79e963d341c08f42814703c42518255262e2e1c05680031c6e092416b85b70b623cfc7a580b704a23d0a04dc04101360b0440e80a3204202ec80e8aff00ea007c16080f10702405411f8f35019f47540ef40bba0424a7405ac0ad01e201d4194855d08ee270a051c09b058200348c691ea813700840068fe5013602d4803409b804242dc79780f1008202b403a809b20061ebc0878f7f065215744e18177125224ac454839f1092225c3fb921f05ee10f204dc0210d620034079915a8093003405a4041820201241a280410145012605d80f10a62128c12a9317170e040400180751c6e092450182d70b6e0124808901b103a3cd440a807906be0a2c0898011202a40847c280cf2039012605d84a304aa2e1c98b8e3704920b5c2db8101015a01d404d80491e1e3d242739086813703c429884a304920b5c2d88255170e4c5c71b85b7056201d450180ad0006046c00686a522ae00e41c88461031e477c02e833f12f60fac1f480790e3e1b5c38186e3013617ac1bf91488177040401080f1015a000c2988075001a3fd48008fe5102a01047fd834b04a24014034d18d200d01060788021015a000c03a80412002414498b8f0f0092421c12884e720d202ac7a44049801a46344fc4041804203c405680030a6201247fa88151ff60944020900680931a94078853100ea054c00693170946095406b890301e601a440a842300920a2c14a8249086e02cc20c840d028a09d40e7863d02cd01a607880ad000601d42f58f0320ae415405d84e70bd23cfc034904a81af0034078853122ae046c06b80790e3d035e07885310946092c98b80ad00ea00348c6810f0206205406c80d708c20c8c0b48f15020f09447844103815a03c4001853100ea28547818a070316004c88540d9801a463407880ad0a6220540818fa704a23e6a051c10101e200840568003001a404480d8fe50d4a128c40e824b0146407434580d9203e3e148c6810386be23ac1c840a380423f94251825501e214c40019011102a4054056807502a6003402480a301e63e14211901f012234ca080c0210012093c380900081ff157433a40ad815a046c81940ad801202b412780fe815b03c4001811b2056046c807868d02363fbc07885310202046c817881501564a7c08d8f3d01a601d40a98121015a3c0403a801f243a208c08d84a30496181c07180df1ec9040607880750236003403080ff02021d2c98b84a31e02092c94f8c99198211cc86e917f0aa646f4506903a8203046c95140ff8d1a046c7f740f98f8a3bf2078c11d01e200847fe40f18012093c83880f10012405c4d380ff01e201d40a98f9d01f2028c83984a30496095c0808f0b0a923d1464c8913051211cc23684b31339040607880a300ea095412b8dc31e16007c0098cc1100a211c411879b1bae076207fc0f100c2016483280ab1e89) (ReplayFast.packedGroup 6 0x257c0198e37011233f48178067017a039457f846b02ba40aa019c10d00920e2c1a183e7017a37ec98b80330d06045c1178dc3233e1ca208bc0330d064c5c6fd80bd0946467c43586050e7218fc098410981ca01ee77e801d1ec100ce086804907160d0c1f483d10802098c0198d9d02fa073a019c45b021a01241e8800f262e01ec08b853d006501ee086931700920f441c5834307ce08bc8cf845b001e01546fd834508020c8c05e8109219a01ec37a87090a5e01945f488ab26922fd4089c0dd055901ee278810d0bc6116c007805519fa49ac9a4807b0939042633385a7021101263878cfd0091043638e816d134605044bf40e98bca41f2069c0e502da12c4033900e806700cc0e18d9c817b120c05e80e902bd02f607280bd201e019c2588afe817b043498b806708b6046c0fd8039022602f403384b1021e03740698ed904aa0ba4212837e825b252c16c899e8227019c03c84b1074e1a5a07cc05d02d2037600e88c881a703940498898817b034c08680f900ce01e416782b306e6051c02a842301ca116c16483e325aa2e1c2208e2b09663b0c15a8461013e0c8c93580dd017a2bfa06ec07921021a2c0e440bd874e24cc040830d217e224424c887b09e2101415880bd04ea037401c410d8d4a1d849a440f9a62e034e03e871502bd01de2cf8f4680df034c11782311c5615448cd843b1945019e3a2807700de044c072810d00ce03e480893171dfa0394167901d025a3e143048afe825b039419484090aa62bfc38a811681f301bc03b810d00ce044c0ee8f3f262e0b3c7a58ee5003e04b4790809f06521024040855301f104b67a3860911d9044624786690a3e1b02086c45b025a024c0868110825b039422d8f35202a043402f848c81f333e47a7406780ee019c0ee8f4280cf01bc03b830700ce095c86d8693048e0ac416b834501f2077478c865d0c060dc45178f4e81f301dc072845b02363cd2033c06700ee01bc08980e511ae03e479a901d1dfa007c0038843007605347c240f980ee01bc089845b01f23b94096810d140504b646b8dfb08523c5207cc06f11ae117403b8113003e001c42180f91bf600ec214816902a23e9c194812c81f303e438c84291e9d03e622d813b105d01de6fd807681b30b0c16a809680ef01dc037811301ca03643a290150122056c6f08f6102d60b3c80e81771f0a0c9419487c1203e1c5408b931701f105de07280d9022601bc3a2815b1bc23d840b58077202a024430491330ae6407c8bf9317034e3bf48d0801106461f020b5c07701ca4054048901104fe1c5457f415b81b20394089845b0046000c7b041599e063c440ac8f0e81b31d1406c4159898202a206cc17702d6016403b806f0226036438a931702b2246c02c801f002210a20acd3171e1a014c0ac40d980de05e4089817f209e03640ad801f10fe3c3449d840482ff05e422d806722ae05fc829814320a105fe037845b22ae0e9c08983db02b621fc44a830d099e088c1918f0f050230420bcc2cf00de044c98b84e71e1a3c440a18f0f0d1603a4789416b80b201bc089888b211a1c540b582cf262e0f0c08b908b1e2a3e9c2a9865882d701dc98b816a82ef41bc0378113262e139c7844159803e10a2096c0e51e2a17ac4a68fa680df1d1408980ef00423fec09681791e5e378490f806f003205da037c061008201bc800412d804206140bf80ef1ff60184096802100763dfc03280ef1ff601840bf818500de400438c8e7b19f217e40b085cd1fea0b3c0ac406f810201ba0c2c45b021a00920bfc02100763dfc00d81779fea00de01b915a82a3019c84540ef81ca03ba0a6c329259504b604090068227044c7e78fcb144e4baa089c9e102263d647ea812d08b60434794871501ca3efc035814702b63f22096c1131eb2116c0868f2910fe03947df845b11ba06f42678fd682273f540728fbf00c2116c46e8fd700423ee449993171de626ac46b80131f9218247bc40b188b647fc2b9917f0a4a123c0a8856d2356253a055d2d503bd0126033870f0f7e077402482c91bf60df4220833f06e6044c11d404983ba1efc09f802100ce0b3c0728049062e17c47af8ff511de4004387817701ca0004055812d1fca02c40a641778e1e0b3c072837f02ba3f920afc02122b5019e4d2806702be37ec09f802100c20b3c0bb8fef200e3fd47bf801b010205e66f0802482ef04fc38782cf0f7e4c5c0bb8f8b1f8a40ac81a817f1e0105de167813f262e05bc3df80610e1e05dc0c283a702f106167eb8fa7210e3c540bfc01f02c105e698b806108b605a4044810d1c6e0d141878895112e056c0968f4882ef4c5c0728fc90bd63c0c00f816882df22fc27a8f8e81df00847f2406781ca3efc010815f059e03948088fe50f7e406c98b9019096e3bf496b80ef15fe017c033848c82bf039480a80491bf64c5c0af8de1011237ec837902f059e04fc024931706220e9c088816882d7415c8408f1507b63d3a0b4c80921960cac8a44025804a487a08fc1b71ec90396010804c81b7098c0b540cb86b2047a063c01f1f99013624f804c80ff13ac0f8917a80e3327c803405b81b63b72026c04d1fea01c40a3404d80b63dfc0b480cb1ffa03947fd8005200201fc0268f2e800b12dc002408580763cba02dc16f13523fd40728ffb00763cbc25c805b02d243cc14080c71196)))) (q (q (ReplayFast.packedGroup 6 0x4d24819809b053a486c931902f1eca092c282409b800208d4026900f00b240c47e283db263240bc2ac84590d5e03cc81b40158002009c09a89671402278c0138135123a03a42ac8235009a048400a807f11ae00ec04d868b1e9a25dc789409b9e8e3c3483f80590ae1021600087e90e160b44210407fa62e009a037c333123d01a611a804d08820abc2344067812e0cf40f2811480c748fc0a7405b867a079440c40278042009a024c0932029010602e80570081009e0428001009a3f9402d92a11ffa00c47fa806d1ff6012425c802720060e9c2f488fa809f01e40a5404980023fec7fa8ffd00860212020c03b1e6900c60249317007600c422b804102be00dc02d8f2f1fde463402c90071266094486f8ffb057e282c095404980020124899803b006201340278aff13d2019c1648425067a38ac119842d12a6370c1408819231215fc2bc806f049205cc03f8069023a073c03180af0df901fe67e84c30ca501be1648e2b055a0174158824104ce21fc43b882b121e0a7400082c91c56092c034846f020207cc037847308da12cc03f8f0d14f63d1a03fc68b0d2a1b14842406f80de1a2c7a680bf1e2501be78680bf1e8d01a633482ef0d7d019e0249133007600c40268067058a0b5c1c880bd012d019e000804f009244cc01d80690062013404d806f1b86019c19e8333080616c46eb871f19fa01fc334866705de123c236407f800200ec034806f1b86375c38f8cfd00620134054856903ce45ec8bf852500fd02a601d806f129e15fc12480011b86375c12980db0832105c37a80eb023901be018804d04620ccc037409b809e00ec02480690722026c12480488137000403e835901161c7a027c03b009201a48998031009a013c5c288eb0722025c19e895324360452034c031009a160c04d814e809f01a40248135226600ec018804d08ae055405484730172032c93185bf0b8a040c12582b1091e19c429585250a3e45ec027839104be15a48c682ed0002059c0e781f30002051c02a80b1018202fc0598f34818303147b040bf803a038c05f88210181013e8bd85bf086e049c068804f0f9a489434186d517d9032e00080b900760124899815500d200c402682970ed603ec8998391017a236a05cc049226600ec018804d06ce0dac1c880b9017b0cf403340b980920d9c0b285b1017208a411840a9809244cc034803b006201348bf80cd0ad202f41b58115067a02a205ec001009201a48bf85790062013401d80cd0ad244cc0aa80bd0b5e04543b5833d0946122412440bd800201a4024846d22fe15e430f8031009a00ec06685690afe096c259913302aa16fc12f80bd0196445c08e40cb82ea1d62062c00108ae3d947b58f69231a031205ec001009216fc1588031009a00ec18f813502921e2419e83f3050202f47b28f611ed63da4062c2511ee902f605880bd12823cd205ec00104ce21fc4158a7b01673cf47a18f4504a23d3a058c001103a3c0478a81071e1501a602486670cd2123c586846d00d21ba409540a982ca08a405c4069a266055401d82ef07220d9c3f587670d060b5c059406792a60452024c0e7009200ec018804d02be00dc02d91851fde401c15983a703720c8c186889110f63cbc267900080a7115c029404980623fec024845702be00dc02d80531fdd016e1bd815e80a709440344049806201060008ffc806f01347f240258666032a00acf85026a2bfa000c037002a00046f08021243e012402e80bd20023fd47bf801b008200947f7806702321fec2f1855325d23fec3578a2f23e2401c33a9002804b010438a8015000237840108f7f006e3fd400d80bd2002487c024805d038a00940b08ffb10221abc51788bd125647c47ff9003200e1e9c2b087af0db900de0008021006d00560008021002a19ec80391ff09661cfc09f9003009202f47f790010152021200ac0410002008405e90010e7e00040108053002a289c7fd4015804200047fa80670232178c3fd8553004200040908de1243e012402e92e902e200540cc805a80a700840008fee80930004077404182be00060ee80008067019422182a703d22f7a000cde1000228bc00084b100ce043405e80d31f8a40d408f8f3d00664c5c3048a2712c201048174033817a00042588067021a40d481d8049206e1ebc79e80d3006640ac86d82b113b500ce05e80e520763cf48078f01206e40d408f902b09821ebc0bd8e830f7500066fd8000801f235c97c4001a62e04ec019800f0162000414e813a80674b54164840700660982007c10d269201246f0845b001e015402980c50299014e4ac868b00a5037602c8f18818b042405e82ad0d2e00740ac8ee48003116c08d837d08b6000c08d809f0002043422d800f00aa050c9a44001821a116c007805500920004156926b003a3b9408b8f00806702f40198e371bf64c5c06e8683027608a48f08247018a1ecc14e81410352011429f81131b8604448bf4113827600cc71b931708b637440078055026222ac089814d9bf6050e0728aff08521a5a0a0c0bd145904ee0868067269103760868049006638dc6fd931719fa03740a3805500ca027c9358ad52692045e05e80e515fe0ab434b80e91266050c4538f0e81bb4c5c6fd80331c6e039422d8117001e374402a88ab02622bfc156869701ba0202098c10d2691045e0868067262e) (ReplayFast.packedGroup 6 0x41d438987dd0d5a46343d289d90e7608c201fc00120e2008c01d801b005a4b54164921b24c611047b5824b04ae3c2c34f801d19be00fc28184b301c23d140ec91b28077000401b8023005a00ec8268457262e3c2c8c6801320f210a400e808d018d00ee01b802d046a0134005803b009217ac01c816f1e0605a404380a8809300b498b803b005a00f47b38023001605bc781801d101222a40249053065215741794049801605bc781802d007a3d9c00e881111a600dc11a804d23aa05a40ef804e807b1ab43ee8713129638dc16c921b11d649c42d8850b08c21f240ed87a48077115c8c6802d262e00dc011810f007a0944499803b1e12228443d80131f96201c90d83b0807b0124423810f005a4c5c22b803700460c1c78a906f0026000c062801d135620140b4887f104620c41cf83a3074200f47eb818b0f361634140908b065a48fc4f282b1210e283c7a787a1010a076201ec01d00263a54748845702a6498c2df8dd104960ac47a780c301c6064401e4049821e00b498b8037004608d4026830710fa00ec78a8013198220247eb801d2436030201dc25112660e9c784826b11420ac42df8fca806f0004011802d046a013480b9019006e00e477e803b2022115c8c69021028a3d8400e880d1012204449490dd11a6010480a84910702279c80d4041a37a3174218403b800208d402690170ab61d0498c8f6124363efa01bc023005a08d402680131039009e808805d1ecd003e0008023005a3c2c7878f031dca156c00740238002009c0168235009a002c7ce8f851f36008c01c816f006e09447d34039a62e00b201bc00b004605bc22b918d268d008e00580271f3600b411a804d1f0a01840118f55170a1a4c4a58e3705b23bc412a83451f3e1a2c7d2921b1ef2007c408932911a63e9c06488888047002c01186ad007200dc7c74023801600b411a804d1f0a008c0138f9b00c210a47d34039805a002c0138f9b007201e47d040398002002c11a804d1f0a0184011880d10fe001c4138a7311a63e746d588670caa49642788f212276077a01bc0010016009c7cd802d046a01347c28f9d08ae09447d39143268d009e000802d046a013400580df0d5e3e147aa805d006e008c40680391f1e121c49982e91f4e0e7c04580268047002c00e80231de23de412b9263268d00e6000800b00723e8c2dc8f9c80730174005802d262e28847788fa7003a10a201bc00b006e035c1bf403780164c5c243809e805b008401640318652477444a8929030100b6000802d00163dfc7fe8ff5003600c403c9001000a3fec03988a3096604a45109002806300040058f7f1ffa00b47fa855b009a3f94803803112ae00dc7fd4031864600c201bc00100e6401c0268fe5074e002c7bf8ffd005a3fd42ad801b060e0c348708895112e178c42488bb17ca04cc23386a903ae12cc07680f101ea048c0534031800201347f2900700163dfc7fe802d1fea00c47978279021e3fea018c0011ffa476c800800501ae3fea016c001006e178c0188ffb1ffa00b4801800b1efe1574194804d1fca01cc587900101fe401c22f88a31e5e12cc02c801705120ddc1cf80f103ae023c4228132806f00040188ffb1ffa00b4801800b1efe1574194804d1fca4a2430690e111c223a43d6839f074e226c44b90070e5a26e435985fb0e9a1ea4389900480630004016804d1fca002c8018f7f06523ff42ae8957200e01e4800885d00a64012016c071006e057c00080a11ff9009e2fd8073064e03c200ac9a52005002e01d8027046a013400580910082042c024400b800201fc013801511ae00ec016800b1e8a1a7c0369065007223ca005c10f002a00ec03f8027046a013401c800b1dca3c2425e865b0bd2154c2ac8f1501363c42005c02d00fe009c00a88d70072001c85d868b0062120401d847b124e1c8c09e85530aae155402d806700c644cc460843b020a002a031c68b002a249c03487230aa600ec0138235009a01dc031906a80ef005423d803b131e29f47a5870b105d01a600a803b1e9a12e4935400b87ea002c889896f014603dc10f85150bc6472c1a480fd13b9019e5c2806b2266025c06c80a308f900e601d807f004e00e4784801f076204b47e54039805a1a2c00a803b00fe009c033839100d200e478988eb25aa022201cc47b003a058c01c84f10bb501a67728f4d003a23ac78c4067806201fc2408015007613a40338ee51e9201dc00e801f096e274417d8f1880cf00b4345803100fe120400a803b004e08d402684b900ce04b403d802700fe00ec00a8031090200b434584b900ce02bc00e8f131e1e16fc164828905620cf4133815710ed019e0448b85000601a44e8806708f623ac78940af80fe005401d8027025a0ab47748f6f0b7e11ec146402d806201fc2408027002a235c01d8235009a3d1c786901900da419c25c80af003a007c7b68fcf170a000c06a80b509d241ec15889d1005a151a057c00120e23d1c25e865b0bd2154c2ac908120fa026e03c814e8083010406e8f60802b005403f80311e06009c827868b20aa026c00e80a9803e3d9c90d8fc8813700c4827868b20aa01fc781803b1e7e00440138235009a404402c8807119a05a4027d0111e7e01641cf85eb009e01e417c904b0bc60ff424d4015802a009c018902b026a217a00ac03b00fe009c00a8f3d1e02)) (q (ReplayFast.packedGroup 6 0xc25c8009006e02542ea88cb21760044493907d002724747cf4011934a3c42007c02d0013000c0038037001e12e410e8011001240ea008c0370006003c25c821d001a0fdc020400f803600360008003000e043c0108ffb1ffa4a840218014800700040108003000e4a847fa89a520063ff40af871706f63dfc2ae8001004226948018ffd021e3fec03e80392001000e003800d262e000a006c01b00560014007910f07ee00dc08780930022051409c8013001a007c786908120fe00742f487cb044e005c7e7400d800a003c88789a5006e043c0498f11001a422a00fc013028a04e4002800f221e0fdc01b800b0d2e1a2c7898fa5003a089a00bc9671f3d00460088017003d003e00780ba803f00cc789401b821e009a001c001000600bc0879031205e40ac25c80090036232c85d89272065002603c8008800700bc0038001021e40bc81884570022002401b8005012601e4001903b1eca003600e8a7311d200ea004c00d000a00240128007205636ec00080051e7a006401b828900423fbc818810f012600b498b855b1a823c049688941003e13c47b289431f8900960878007205d0026003800108ae001401b810f004240c48178fef1e7a12ec004903b0baa232c41380031eca05ec1be8f00801340cc22b87fe800b00140048013800200d2004c005021e0024013400d800e40d2004c005001200341fb934706660094130400d805a0026004800500260fdc00689fb000a0fdc17282571191003600283f71c8a002401b806113f6476c0068323066200fc2ad8409024a2802009c03d002600c201ec009000e001481a8bd71e0100c6004803700c20014003903505ca092c018800d801a011a018d0332056156c34591c30e8240e47e2921b1ec90026004803d0242001401883f700ca012c0b7803f0f0a01061638696807f00ac0024031806200f40908065009605bc2408037096e1e14003903b10ba046c2279039015a274201ec005005a0fdc00593468077234c0204005800200dc08780211ff63ff4028900100163dfc0028ff5007626947f7825100e100ee00080211ffa043c7fd80512002002c7bf80051fea3ffc01b90030aba00e47f7805322a100e622b8021221a401c90584cb02bd00de01080e51fca001c80783f715fd00d60038028805b002c016403380164d12018c007205500be0038f00805b001c7c5402b87ee217a014d03107ee00aa011c02100463fec013c007205e0fdc9354023a62e1164003815f006a3fba00dd02f133240ea007c51704ae01bc0c18e4b24ba03641228242800f0004011802d046a01340058007262e003c00d901720323bf40138f6100be015c80a8f35006611643578487059203cc8088fbf203a3e1c0144027800208d402690171296486c0a2824b1f7e3234808401b8002001c02c805d00c2003c0168055262e008c11a804d0016006c7b58ee91eda3c647b484590d5e121c6e880f3004e3d6492c8f7100530ca404c401b8002252c90d80df028e092c8258f0920ca419c6468fca801f001c0168235009a2bfc030805d24d6037c1564007804600b411a804d001e2bfc00d8013000e28044508cc10316211c0158d330b1a00a40749055193e24cc34b402b8002278a014c023001e006c00980071402007c40888bd00161f4c05240078002003c00d802d00460b245c3844100561a2c83b800720aa156c391874111720ab486e8e370b42178c0358205026d001e007801b005200b4003802f0559001e000802d028e003c015868b0046006c0098235009a2bfc00e880d1022001c040887f11a6209c34b808b001201cc8428f4d0caa49aa015c001005a008c007801b002608d40268aff20fe00ac827814700620ab400e80810d2e022c03989ee806300b400d8029005f0034096402b8002003c83f9071005a006c01480230ab600ac07480ab1e8e00bc09682ac805f000483880230ab600b4007801b20fe3a0473e8013005208d40268aff01f200741d3809d0e56177c63e865b08ea11e43008594805700c4011401b805a006c34593171e19006e58f802c801f008c016874b006e00ec22e801b007e156c01c815324c616fc12b82b1007a1194233802f0a2234b46988f0d061200ac164921b11c621ec1358033074e003c03c8f14805f00ec011803f0ab6006c01e846708ca00b401c85bf0562054c01b874b0fa639f4740847508f200ac47188e111d221ec421881104d60074017839f1eda04bc0eb80748057008c2ad85a10a6e1804015403d805a00e42df82b124c6095c12a836b0076008c01f855b003600dc00588b7117a22e443d884b21ba09ac29b83a70b2201140c4867d016e49843c481b28073012401c803b004600fc2ad801b08ba1d2c0168235007a022404e872b0bbe202423d844b08ea11e430090dd1cfa3a0434885370b2e241a01ec04f112a012401d8023007e156c01b802d1c6e00f41a2916f21024c647eb404f809200e401d8023007e156c00d845d117622842258464809300e401d8023007e156c00d8037005a3bcc0248f110652102c77480df007a3c244ab8f14809300e401f803b005a0e047848049019e3b92024c0230ab600b432d84bf011200f478a403f800200b401f93171e1500fe000803f1f9a41c4011803b0036117401b802d005211ec06391c326321204214816904961a6c2b09079073e) (q (ReplayFast.packedGroup 2 0x1c79e4003800a00840008f2f07ee2b52000c001000e0034014800d000600640038037021e001404980090016008c784902f1f360fdc4b3891d20da3f2c2b8906a8017003400783f70012002c48e80830025002e008800d001e0fdc00184b9001200640058fa31f4e3e94296893d1ef10046006800f262e) (ReplayFast.packedGroup 0 0x280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36723 : (runProg 6 (evenMask 217) (s36723,get4 s36723 0) p36723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h35 h50 h51 h57 h66 h67 h77 h82 h99 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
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
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s36723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R Z7600 u35 35) u99 99),(R u1 Z3 1)⟩,⟨(R Z748 u13 13),Z4728,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1578 32),Z5459,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6442,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z262,Z3525,(R (R (R Z7786 u35 35) u99 99) u116 116),Z262⟩,⟨Z1095,Z4906,Z1095,Z1095⟩,⟨Z1844,Z5710,Z1844,Z1844⟩,⟨(R u112 Z2487 112),(R (R (R Z6579 u35 35) u99 99) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z391,Z3759,Z391,Z391⟩,⟨(R u96 Z1244 96),Z5055,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z5865,Z2018,Z2018⟩,⟨Z2866,(R (R Z6830 u35 35) u99 99),Z2866,Z2866⟩⟩,⟨⟨(R Z560 u67 67),Z4080,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1425 32),Z5181,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2181,Z6129,Z2181,Z2181⟩,⟨(R Z3104 u116 116),Z7220,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R (R Z7659 u35 35) u99 99),(R u1 Z91 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4757,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1624,Z5589,Z1624,Z1624⟩,⟨(R u112 Z2388 112),Z6474,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3595,Z7831,(R Z294 u66 66)⟩,⟨(R u82 Z1133 82),Z4924,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1901,Z5750,Z1901,Z1901⟩,⟨Z2647,(R Z6608 u116 116),Z2647,Z2647⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨(R Z1306 u81 81),Z5072,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2064 112),Z5956,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R (R Z6908 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z607,Z4196,Z607,Z607⟩,⟨Z1471,Z5239,Z1471,Z1471⟩,⟨Z2219,Z6186,Z2219,Z2219⟩,⟨Z3151,(R (R Z7260 u35 35) u99 99),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z165,Z3399,(R Z7718 u116 116),Z165⟩,⟨Z967,Z4775,Z967,Z967⟩,⟨(R u96 Z1648 96),Z5625,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z6516,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z321,Z3653,Z321,Z321⟩,⟨(R u119 Z1178 119),Z4979,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1943,Z5785,Z1943,Z1943⟩,⟨Z2754,Z6650,Z2754,Z2754⟩⟩,⟨⟨Z497,Z3870,Z497,Z497⟩,⟨(R u82 Z1353 82),Z5120,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2113,Z6020,Z2113,Z2113⟩,⟨(R Z2993 u114 114),Z6999,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u77 Z658 77),Z4432,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u77 Z1509 77),Z5284,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2249 48),Z6224,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R Z7337 u116 116),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3456,(R Z7758 u116 116),(R u1 Z213 1)⟩,⟨Z1042,Z4841,Z1042,Z1042⟩,⟨Z1730,Z5662,Z1730,Z1730⟩,⟨(R u48 Z2469 48),Z6549,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z353,Z3697,Z353,Z353⟩,⟨(R u32 Z1206 32),Z5020,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1969,Z5836,Z1969,Z1969⟩,⟨(R u119 Z2821 119),Z6720,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z529,Z3886,Z529,Z529⟩,⟨Z1401,Z5148,Z1401,Z1401⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨Z3041,(R (R Z7109 u35 35) u99 99),Z3041,Z3041⟩⟩,⟨⟨Z697,Z4600,Z697,Z697⟩,⟨(R u96 Z1547 96),Z5312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2292,Z6288,Z2292,Z2292⟩,⟨(R u119 Z3251 119),Z7391,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R Z7612 u116 116),(R u65 Z28 65)⟩,⟨(R u77 Z763 77),Z4736,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1582 32),Z5473,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z6450,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z267,Z3533,(R (R Z7794 u35 35) u99 99),Z267⟩,⟨Z1105,Z4910,Z1105,Z1105⟩,⟨(R Z1866 u99 99),Z5716,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z6590 u35 35) u99 99),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z404,Z3763,Z404,Z404⟩,⟨Z1255,Z5059,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z5869,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u116 116),(R (R Z6848 u35 35) u99 99),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨(R u32 Z1432 32),Z5192,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2185,(R (R Z6134 u35 35) u99 99),Z2185,Z2185⟩,⟨Z3115,Z7238,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z141,Z3375,(R Z7677 u116 116),Z141⟩,⟨(R u82 Z920 82),Z4761,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u32 Z1632 32),Z5601,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),Z6488,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3615,(R Z7841 u116 116),(R Z299 u66 66)⟩,⟨(R u82 Z1139 82),Z4928,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1918,Z5757,Z1918,Z1918⟩,⟨(R u113 Z2713 113),Z6622,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z3848,Z475,Z475⟩,⟨Z1317,Z5092,Z1317,Z1317⟩,⟨(R u112 Z2071 112),Z5986,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R (R Z6923 u35 35) u99 99),Z2965,Z2965⟩⟩,⟨⟨Z617,Z4220,Z617,Z617⟩,⟨(R Z1489 u13 13),Z5250,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2231,Z6195,Z2231,Z2231⟩,⟨Z3156,Z7269,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z187,Z3418,Z7725,Z187⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4780,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5638,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6530,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z329,Z3660,Z329,Z329⟩,⟨Z1185,Z4985,Z1185,Z1185⟩,⟨Z1950,Z5797,Z1950,Z1950⟩,⟨(R Z2760 u50 50),(R Z6665 u116 116),(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨(R Z506 u66 66),Z3874,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2130,Z6034,Z2130,Z2130⟩,⟨(R Z2998 u114 114),(R (R Z7004 u35 35) u99 99),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z664 77),Z4492,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1514,Z5294,Z1514,Z1514⟩,⟨(R u48 Z2259 48),Z6253,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3193,(R (R Z7353 u35 35) u99 99),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3465,(R (R Z7771 u35 35) u99 99),(R u65 Z227 65)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4859,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1749,Z5686,Z1749,Z1749⟩,⟨(R u112 Z2474 112),Z6558,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z359,Z3706,Z359,Z359⟩,⟨(R u32 Z1215 32),Z5027,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1973,Z5845,Z1973,Z1973⟩,⟨(R u119 Z2828 119),(R (R Z6739 u35 35) u99 99),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z533 u9 9),Z3992,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1405,Z5156,Z1405,Z1405⟩,⟨Z2162,Z6076,Z2162,Z2162⟩,⟨(R Z3049 u115 115),(R (R Z7137 u35 35) u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 Z705 77),Z4620,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1557 96),Z5372,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6408,Z2312,Z2312⟩,⟨(R u119 Z3255 119),Z7571,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3327,(R (R Z7643 u35 35) u99 99),(R u1 Z36 1)⟩,⟨Z767,Z4742,Z767,Z767⟩,⟨(R u96 Z1601 96),Z5501,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R (R Z6458 u35 35) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z276,Z3557,Z7800,Z276⟩,⟨(R u82 Z1122 82),Z4914,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R Z1870 u116 116),Z5736,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u51 (R Z2600 u35 35) 51) u55 55),(R (R Z6597 u35 35) u99 99),(R (R u51 (R Z2600 u35 35) 51) u55 55),(R (R u51 (R Z2600 u35 35) 51) u55 55)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1281,Z5064,Z1281,Z1281⟩,⟨(R u48 Z2041 48),Z5883,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2928 113),(R (R Z6853 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,Z4148,Z579,Z579⟩,⟨(R u96 Z1446 96),Z5215,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R (R Z3131 u53 53) u57 57),Z7249,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z152,Z3384,(R (R Z7698 u35 35) u99 99),Z152⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4765,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1637 32),Z5612,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2406 48),(R (R Z6498 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z306,Z3619,Z306,Z306⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨Z1923,Z5761,Z1923,Z1923⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6632 u116 116),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R Z483 u9 9),Z3859,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u82 Z1338 82),Z5105,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2083,(R (R Z5995 u35 35) u99 99),Z2083,Z2083⟩,⟨Z2973,Z6963,Z2973,Z2973⟩⟩,⟨⟨(R u77 Z648 77),Z4252,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1499,Z5257,Z1499,Z1499⟩,⟨Z2238,Z6202,Z2238,Z2238⟩,⟨Z3164,(R Z7282 u116 116),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3433,(R (R Z7736 u35 35) u99 99),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1015 u18 18),Z4803,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u96 Z1656 96),Z5645,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),(R (R Z6536 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z336,Z3668,Z336,Z336⟩,⟨(R u119 Z1189 119),Z4993,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1956,Z5806,Z1956,Z1956⟩,⟨Z2776,(R Z6672 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R Z511 u66 66),Z3878,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1388,Z5132,Z1388,Z1388⟩,⟨Z2135,Z6052,Z2135,Z2135⟩,⟨Z3018,Z7019,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z668 77),Z4556,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1523 32),Z5298,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),(R (R Z6260 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3210,(R (R Z7365 u35 35) u99 99),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3512,(R (R (R Z7776 u35 35) u99 99) u116 116),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1076,Z4870,Z1076,Z1076⟩,⟨(R (R Z1763 u66 66) u114 114),Z5693,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2478 112),Z6566,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z375,Z3716,Z375,Z375⟩,⟨(R u32 Z1221 32),Z5040,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z5851,Z1977,Z1977⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z6755 u35 35) u99 99),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z542,Z4016,Z542,Z542⟩,⟨Z1409,Z5160,Z1409,Z1409⟩,⟨Z2170,Z6092,Z2170,Z2170⟩,⟨Z3054,(R (R Z7142 u35 35) u99 99),Z3054,Z3054⟩⟩,⟨⟨Z723,Z4664,Z723,Z723⟩,⟨(R u96 Z1561 96),Z5410,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2334 77),(R (R Z6414 u35 35) u99 99),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7583,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3335,(R (R (R Z7654 u35 35) u99 99) u116 116),(R u1 Z42 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4751,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z5531,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),Z6466,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z287,Z3564,(R Z7807 u116 116),Z287⟩,⟨(R u82 Z1128 82),Z4919,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5745,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 Z2636 51),Z6601,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1301 u81 81),Z5068,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2048 48),(R Z5930 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R (R Z6892 u35 35) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z593,Z4172,Z593,Z593⟩,⟨(R u96 Z1456 96),Z5225,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,Z6165,Z2205,Z2205⟩,⟨Z3137,Z7256,Z3137,Z3137⟩⟩⟩,⟨⟨⟨Z159,Z3393,(R (R Z7703 u35 35) u99 99),Z159⟩,⟨(R u51 Z954 51),Z4771,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1644 96),Z5619,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6506,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z310,Z3637,Z310,Z310⟩,⟨Z1162,Z4936,Z1162,Z1162⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨Z2734,Z6642,Z2734,Z2734⟩⟩,⟨⟨Z489,Z3863,Z489,Z489⟩,⟨(R u82 Z1348 82),Z5115,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6004,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2982,(R Z6976 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u77 Z653 77),Z4360,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u77 Z1504 77),Z5268,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2242,(R Z6212 u116 116),Z2242,Z2242⟩,⟨Z3176,(R (R Z7323 u35 35) u99 99),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3439,(R Z7748 u116 116),(R u1 Z200 1)⟩,⟨Z1021,Z4812,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5652,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),Z6542,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3679,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u119 Z1193 119),Z5001,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1962,Z5813,Z1962,Z1962⟩,⟨(R Z2783 u114 114),Z6708,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,⟨Z1397,Z5139,Z1397,Z1397⟩,⟨Z2144,Z6062,Z2144,Z2144⟩,⟨Z3031,(R (R Z7059 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨Z690,Z4580,Z690,Z690⟩,⟨(R u32 Z1533 32),Z5302,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z6276,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),(R Z7371 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z249,Z3519,(R (R Z7781 u35 35) u99 99),Z249⟩,⟨(R Z1089 u81 81),Z4900,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1833,Z5704,Z1833,Z1833⟩,⟨(R u112 Z2482 112),(R (R Z6574 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z380,Z3735,Z380,Z380⟩,⟨(R u96 Z1236 96),Z5046,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2006 119),Z5861,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2840,Z6808,Z2840,Z2840⟩⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,⟨Z1413,Z5173,Z1413,Z1413⟩,⟨Z2177,Z6102,Z2177,Z2177⟩,⟨Z3078,(R (R Z7179 u35 35) u99 99),Z3078,Z3078⟩⟩,⟨⟨Z744,Z4692,Z744,Z744⟩,⟨(R u32 Z1574 32),Z5422,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2340 77),Z6422,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7594,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R (R Z7602 u35 35) u99 99),(R u1 Z4 1)⟩,⟨Z749,Z4732,Z749,Z749⟩,⟨(R u32 Z1579 32),Z5460,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z6444,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z263,Z3527,(R (R Z7788 u35 35) u99 99),Z263⟩,⟨Z1098,Z4907,Z1098,Z1098⟩,⟨Z1857,Z5712,Z1857,Z1857⟩,⟨(R u113 Z2515 113),(R (R (R Z6580 u35 35) u99 99) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z392,Z3760,Z392,Z392⟩,⟨(R u96 Z1245 96),Z5056,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2019 119),Z5866,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2869 119),(R (R Z6839 u35 35) u99 99),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4084,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1426 32),Z5182,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2182,Z6130,Z2182,Z2182⟩,⟨Z3105,Z7224,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,(R Z7661 u116 116),(R u1 Z99 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4758,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5591,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),Z6482,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3608,(R Z7835 u116 116),(R Z295 u66 66)⟩,⟨(R u82 Z1134 82),Z4925,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1905,Z5751,Z1905,Z1905⟩,⟨Z2648,Z6610,Z2648,Z2648⟩⟩,⟨⟨Z470,Z3831,Z470,Z470⟩,⟨Z1307,Z5074,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z5958,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R Z6911 u116 116),Z2958,Z2958⟩⟩,⟨⟨Z612,Z4200,Z612,Z612⟩,⟨Z1477,Z5240,Z1477,Z1477⟩,⟨Z2225,Z6190,Z2225,Z2225⟩,⟨Z3152,(R (R Z7262 u35 35) u99 99),Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z184,Z3412,(R Z7720 u116 116),Z184⟩,⟨(R (R Z984 u81 81) u115 115),Z4777,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z5632,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z6522,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z323,Z3654,Z323,Z323⟩,⟨Z1180,Z4981,Z1180,Z1180⟩,⟨Z1945,Z5786,Z1945,Z1945⟩,⟨(R (R Z2755 u50 50) u53 53),Z6652,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z498,Z3871,Z498,Z498⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨Z2115,Z6022,Z2115,Z2115⟩,⟨(R Z2994 u114 114),(R (R Z7001 u35 35) u99 99),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u77 Z659 77),Z4436,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1510,Z5286,Z1510,Z1510⟩,⟨(R u48 Z2253 48),Z6228,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3189,Z7341,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3458,Z7760,(R u65 Z221 65)⟩,⟨Z1044,Z4843,Z1044,Z1044⟩,⟨(R (R Z1735 u33 33) u50 50),Z5671,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6550,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z354,Z3701,Z354,Z354⟩,⟨(R u32 Z1209 32),Z5022,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1970,Z5838,Z1970,Z1970⟩,⟨(R u119 Z2822 119),Z6721,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z530,Z3976,Z530,Z530⟩,⟨Z1402,Z5150,Z1402,Z1402⟩,⟨Z2157,Z6072,Z2157,Z2157⟩,⟨Z3044,Z7110,Z3044,Z3044⟩⟩,⟨⟨(R u77 Z702 77),Z4604,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1548 96),Z5362,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,Z6290,Z2295,Z2295⟩,⟨(R u119 Z3252 119),Z7568,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3324,Z7615,(R u65 Z30 65)⟩,⟨(R u77 Z764 77),Z4737,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1598,Z5479,Z1598,Z1598⟩,⟨(R u48 Z2361 48),Z6452,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z269,Z3536,(R (R Z7795 u35 35) u99 99),Z269⟩,⟨(R Z1116 u18 18),Z4911,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5718,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z6592 u35 35) u99 99),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z405,Z3764,Z405,Z405⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5060,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5870,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),(R (R Z6849 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4120,Z567,Z567⟩,⟨(R u96 Z1440 96),Z5212,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2186,Z6138,Z2186,Z2186⟩,⟨Z3121,(R (R Z7239 u35 35) u99 99),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z146,Z3378,(R (R Z7688 u35 35) u99 99),Z146⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4762,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u32 Z1633 32),Z5608,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z6492,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z300,Z3616,(R Z7842 u116 116),Z300⟩,⟨(R u82 Z1140 82),Z4929,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1919,Z5758,Z1919,Z1919⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z3849,Z478,Z478⟩,⟨(R Z1329 u18 18),Z5094,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2073 112),Z5990,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6959,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z645 77),Z4228,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R Z1490 u13 13),Z5254,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2234,Z6196,Z2234,Z2234⟩,⟨Z3157,Z7273,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3420,(R (R Z7733 u35 35) u99 99),(R (R Z188 u66 66) u67 67)⟩,⟨Z989,Z4782,Z989,Z989⟩,⟨(R u96 Z1653 96),Z5641,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6532,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z330,Z3661,Z330,Z330⟩,⟨Z1186,Z4986,Z1186,Z1186⟩,⟨Z1951,Z5800,Z1951,Z1951⟩,⟨Z2762,(R Z6666 u116 116),Z2762,Z2762⟩⟩,⟨⟨(R Z507 u66 66),Z3875,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1376,Z5128,Z1376,Z1376⟩,⟨Z2131,Z6036,Z2131,Z2131⟩,⟨Z2999,(R (R Z7006 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u77 Z665 77),Z4512,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨Z1519,Z5295,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6255,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3206,(R (R Z7362 u35 35) u99 99),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3467,(R (R Z7773 u35 35) u99 99),(R u77 (R u65 Z231 65) 77)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4861,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1759 u114 114),Z5687,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2475 112),Z6560,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z360,Z3708,Z360,Z360⟩,⟨(R u32 Z1216 32),Z5028,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1974,Z5846,Z1974,Z1974⟩,⟨(R u119 Z2829 119),Z6751,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z536 u9 9),Z3996,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1406,Z5157,Z1406,Z1406⟩,⟨Z2164,(R Z6080 u116 116),Z2164,Z2164⟩,⟨(R Z3050 u115 115),(R (R Z7138 u35 35) u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u77 Z706 77),Z4628,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1558 96),Z5373,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2318 u13 13),Z6409,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3256,Z7573,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3328,(R Z7646 u116 116),(R u1 Z37 1)⟩,⟨Z770,Z4744,Z770,Z770⟩,⟨(R u96 Z1602 96),Z5503,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R (R Z6460 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z277,Z3559,(R Z7803 u116 116),Z277⟩,⟨Z1124,Z4915,Z1124,Z1124⟩,⟨Z1871,Z5737,Z1871,Z1871⟩,⟨(R u51 Z2633 51),(R (R Z6598 u35 35) u99 99),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1283,Z5065,Z1283,Z1283⟩,⟨(R u48 Z2044 48),(R (R Z5919 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R (R Z6854 u35 35) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z588,Z4152,Z588,Z588⟩,⟨(R u96 Z1450 96),Z5216,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2193,Z6158,Z2193,Z2193⟩,⟨Z3132,Z7250,Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z154,Z3385,(R (R (R Z7699 u35 35) u99 99) u116 116),Z154⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4767,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1639 32),Z5615,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2407 48),(R (R Z6500 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z307,Z3620,Z307,Z307⟩,⟨Z1149,Z4933,Z1149,Z1149⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨(R u113 Z2724 113),Z6633,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z484 u9 9),Z3860,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u82 Z1341 82),Z5106,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2084,(R (R Z5996 u35 35) u99 99),Z2084,Z2084⟩,⟨Z2975,Z6966,Z2975,Z2975⟩⟩,⟨⟨(R u77 Z650 77),Z4288,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u77 Z1500 77),Z5258,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2239 u99 99),Z6205,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3165,Z7284,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3434,(R (R Z7738 u35 35) u99 99),(R Z192 u67 67)⟩,⟨(R u82 Z1016 82),Z4804,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u96 Z1657 96),Z5646,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z6537,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z341,Z3670,Z341,Z341⟩,⟨(R u119 Z1190 119),Z4995,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨Z2780,Z6680,Z2780,Z2780⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1389,Z5136,Z1389,Z1389⟩,⟨Z2136,Z6054,Z2136,Z2136⟩,⟨(R u51 Z3019 51),(R Z7026 u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u77 Z669 77),Z4560,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1530 32),Z5299,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z6261,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R (R Z7367 u35 35) u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3514,(R (R Z7777 u35 35) u99 99),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1077,Z4875,Z1077,Z1077⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R (R Z6569 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z377,Z3719,Z377,Z377⟩,⟨(R u96 Z1229 96),Z5041,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1981,Z5852,Z1981,Z1981⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z6770 u35 35) u99 99),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z544,Z4028,Z544,Z544⟩,⟨Z1410,Z5163,Z1410,Z1410⟩,⟨Z2171,Z6094,Z2171,Z2171⟩,⟨Z3073,(R (R Z7143 u35 35) u99 99),Z3073,Z3073⟩⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨Z1570,Z5411,Z1570,Z1570⟩,⟨(R u77 Z2336 77),(R (R Z6416 u35 35) u99 99),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7587,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3337,(R (R Z7655 u35 35) u99 99),(R u1 Z44 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4752,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5535,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),Z6468,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z288,Z3566,(R Z7821 u116 116),Z288⟩,⟨Z1129,Z4920,Z1129,Z1129⟩,⟨(R (R Z1896 u33 33) u53 53),Z5747,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 Z2637 51),Z6602,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z3827,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R Z1302 u81 81),Z5069,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2050 48),Z5934,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2937 113),Z6893,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z594,Z4176,Z594,Z594⟩,⟨(R u96 Z1457 96),Z5226,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,Z6166,Z2208,Z2208⟩,⟨Z3141,(R (R Z7257 u35 35) u99 99),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z161,Z3394,(R (R Z7704 u35 35) u99 99),Z161⟩,⟨(R u51 Z955 51),Z4772,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1645 96),Z5620,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R Z6510 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z315,Z3639,Z315,Z315⟩,⟨(R Z1173 u55 55),Z4953,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1934,Z5782,Z1934,Z1934⟩,⟨Z2748,Z6644,Z2748,Z2748⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨Z1349,Z5116,Z1349,Z1349⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6006 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6982,Z2985,Z2985⟩⟩,⟨⟨(R u77 Z654 77),Z4388,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1505,Z5271,Z1505,Z1505⟩,⟨(R u48 Z2243 48),Z6216,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3180,Z7327,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3451,Z7749,(R u1 Z201 1)⟩,⟨(R u82 Z1027 82),Z4817,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2464 48),Z6543,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3680,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u119 Z1194 119),Z5005,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1963,Z5815,Z1963,Z1963⟩,⟨(R Z2785 u114 114),Z6714,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z520,Z3883,Z520,Z520⟩,⟨Z1398,Z5141,Z1398,Z1398⟩,⟨Z2145,Z6064,Z2145,Z2145⟩,⟨Z3032,Z7067,Z3032,Z3032⟩⟩,⟨⟨(R Z693 u13 13),Z4584,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1534 32),Z5304,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z6282,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),Z7375,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z258,Z3521,(R (R (R Z7782 u35 35) u99 99) u116 116),Z258⟩,⟨(R Z1091 u81 81),Z4902,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1834,Z5706,Z1834,Z1834⟩,⟨(R u112 Z2483 112),(R (R Z6576 u35 35) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z382,Z3739,Z382,Z382⟩,⟨(R u96 Z1238 96),Z5049,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,Z5862,Z2007,Z2007⟩,⟨Z2852,(R (R Z6809 u35 35) u99 99),Z2852,Z2852⟩⟩,⟨⟨Z551,Z4056,Z551,Z551⟩,⟨(R u32 Z1414 32),Z5176,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨Z3081,Z7181,Z3081,Z3081⟩⟩,⟨⟨(R Z745 u13 13),Z4708,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1575 32),Z5436,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2341 77),(R Z6428 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7597 u35 35) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R (R Z7603 u35 35) u99 99),(R u1 Z8 1)⟩,⟨(R u77 Z761 77),Z4733,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u32 Z1580 32),Z5463,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z6445,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z265,Z3528,(R (R Z7789 u35 35) u99 99),Z265⟩,⟨Z1099,Z4908,Z1099,Z1099⟩,⟨Z1859,Z5713,Z1859,Z1859⟩,⟨(R u113 Z2516 113),(R (R Z6582 u35 35) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z400,Z3761,Z400,Z400⟩,⟨(R u96 Z1247 96),Z5057,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2023 119),Z5867,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2870 119),Z6840,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4088,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1430 32),Z5189,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2183,Z6132,Z2183,Z2183⟩,⟨Z3108,(R (R Z7229 u35 35) u99 99),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R Z7667 u116 116),(R u1 Z100 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4759,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5592,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z6484,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3613,(R Z7836 u116 116),(R Z296 u66 66)⟩,⟨Z1137,Z4926,Z1137,Z1137⟩,⟨Z1906,Z5752,Z1906,Z1906⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6618,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z471,Z3842,Z471,Z471⟩,⟨Z1310,Z5078,Z1310,Z1310⟩,⟨(R u112 Z2067 112),Z5962,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,Z6919,Z2959,Z2959⟩⟩,⟨⟨Z614,Z4212,Z614,Z614⟩,⟨Z1479,Z5241,Z1479,Z1479⟩,⟨Z2227,Z6193,Z2227,Z2227⟩,⟨Z3153,(R (R Z7263 u35 35) u99 99),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z185,Z3415,(R Z7721 u116 116),Z185⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4778,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5636,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z6524,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z326,Z3656,Z326,Z326⟩,⟨(R u119 Z1181 119),Z4982,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1946,Z5787,Z1946,Z1946⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6656 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z501,Z3872,Z501,Z501⟩,⟨Z1360,Z5125,Z1360,Z1360⟩,⟨Z2116,Z6030,Z2116,Z2116⟩,⟨(R Z2996 u114 114),(R (R Z7002 u35 35) u99 99),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u77 Z660 77),Z4468,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u77 Z1511 77),Z5292,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2254 48),Z6229,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,(R (R Z7344 u35 35) u99 99),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3460,(R (R Z7769 u35 35) u99 99),(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4848,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5678,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6552,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z356,Z3703,Z356,Z356⟩,⟨(R u32 Z1210 32),Z5023,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1971,Z5841,Z1971,Z1971⟩,⟨(R u119 Z2823 119),(R (R Z6722 u35 35) u99 99),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z531,Z3980,Z531,Z531⟩,⟨Z1403,Z5151,Z1403,Z1403⟩,⟨Z2158,Z6073,Z2158,Z2158⟩,⟨(R Z3046 u115 115),(R (R Z7119 u35 35) u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u77 Z703 77),Z4612,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1549 96),Z5368,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2301,Z6402,Z2301,Z2301⟩,⟨Z3253,(R (R Z7569 u35 35) u99 99),Z3253,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3325,Z7616,(R u65 Z32 65)⟩,⟨(R u77 Z765 77),Z4739,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1599 96),Z5480,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z6454,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z270,Z3553,(R (R Z7796 u35 35) u99 99),Z270⟩,⟨Z1119,Z4912,Z1119,Z1119⟩,⟨(R (R Z1868 u99 99) u116 116),Z5724,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z6594 u35 35) u99 99),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R u65 Z434 65),Z3791,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5061,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5871,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),(R (R (R Z6850 u35 35) u99 99) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z568,Z4124,Z568,Z568⟩,⟨(R u96 Z1444 96),Z5213,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2187,Z6142,Z2187,Z2187⟩,⟨(R (R Z3127 u53 53) u57 57),Z7246,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z148,Z3380,(R Z7691 u116 116),Z148⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4763,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u32 Z1634 32),Z5610,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2404 48),Z6493,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z302,Z3617,Z302,Z302⟩,⟨Z1141,Z4930,Z1141,Z1141⟩,⟨Z1920,Z5759,Z1920,Z1920⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6626,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z479,Z3854,Z479,Z479⟩,⟨(R Z1333 u18 18),Z5098,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2074 112),(R (R Z5993 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6961,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z646 77),Z4232,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1497,Z5255,Z1497,Z1497⟩,⟨(R Z2236 u99 99),(R (R Z6198 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3158,(R Z7280 u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3424,(R (R Z7734 u35 35) u99 99),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1010 u18 18),Z4783,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u96 Z1654 96),Z5642,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z6533 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R u119 Z1187 119),Z4989,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1954,Z5801,Z1954,Z1954⟩,⟨Z2774,(R Z6668 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R Z509 u66 66),Z3876,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1380,Z5129,Z1380,Z1380⟩,⟨Z2133,Z6040,Z2133,Z2133⟩,⟨(R u51 Z3008 51),(R (R Z7007 u35 35) u99 99),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u77 Z666 77),Z4520,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1520 32),Z5296,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R (R Z6257 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,(R (R Z7363 u35 35) u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3500,(R (R Z7774 u35 35) u99 99),(R u65 Z232 65)⟩,⟨Z1070,Z4866,Z1070,Z1070⟩,⟨(R (R Z1761 u66 66) u114 114),Z5691,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2476 112),Z6562,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z366,Z3710,Z366,Z366⟩,⟨(R u32 Z1218 32),Z5036,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1975,Z5847,Z1975,Z1975⟩,⟨(R u119 Z2833 119),Z6753,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z539,Z4008,Z539,Z539⟩,⟨Z1407,Z5158,Z1407,Z1407⟩,⟨Z2166,Z6084,Z2166,Z2166⟩,⟨(R Z3051 u115 115),(R (R (R Z7139 u35 35) u99 99) u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 Z707 77),Z4652,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1559 96),Z5381,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2319 u13 13),Z6410,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3260,Z7577,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3331,(R (R Z7652 u35 35) u99 99),(R u1 Z39 1)⟩,⟨Z775,Z4745,Z775,Z775⟩,⟨(R u96 Z1603 96),Z5505,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),Z6462,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z282,Z3560,(R Z7805 u116 116),Z282⟩,⟨(R u82 Z1126 82),Z4916,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1873,Z5743,Z1873,Z1873⟩,⟨(R u51 Z2634 51),(R (R Z6599 u35 35) u99 99),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3817,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1287,Z5066,Z1287,Z1287⟩,⟨(R u48 Z2045 48),Z5923,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R (R Z6855 u35 35) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z590,Z4164,Z590,Z590⟩,⟨(R u96 Z1451 96),Z5217,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z6160,Z2201,Z2201⟩,⟨Z3134,Z7252,Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z156,Z3386,(R (R Z7700 u35 35) u99 99),Z156⟩,⟨Z936,Z4769,Z936,Z936⟩,⟨(R u32 Z1642 32),Z5616,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6502,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z308,Z3632,Z308,Z308⟩,⟨Z1159,Z4934,Z1159,Z1159⟩,⟨Z1925,Z5772,Z1925,Z1925⟩,⟨(R u113 Z2725 113),Z6634,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z486,Z3861,Z486,Z486⟩,⟨(R u82 Z1342 82),Z5107,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5998,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,(R (R Z6973 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨(R u77 Z651 77),Z4336,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1501,Z5259,Z1501,Z1501⟩,⟨(R Z2240 u99 99),Z6206,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3167,Z7292,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z194,Z3436,(R (R Z7739 u35 35) u99 99),Z194⟩,⟨(R u82 Z1017 82),Z4805,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u96 Z1658 96),Z5649,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),Z6538,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z342,Z3672,Z342,Z342⟩,⟨Z1191,Z4996,Z1191,Z1191⟩,⟨Z1958,Z5810,Z1958,Z1958⟩,⟨(R Z2781 u114 114),Z6684,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2138,Z6058,Z2138,Z2138⟩,⟨Z3026,(R (R Z7044 u35 35) u99 99),Z3026,Z3026⟩⟩,⟨⟨(R u77 Z670 77),Z4564,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u32 Z1531 32),Z5300,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z6266,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),(R (R Z7368 u35 35) u99 99),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3515,(R (R Z7779 u35 35) u99 99),(R u65 Z239 65)⟩,⟨Z1078,Z4887,Z1078,Z1078⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨(R u112 Z2480 112),(R (R Z6570 u35 35) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z378,Z3721,Z378,Z378⟩,⟨(R u96 Z1232 96),Z5042,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,Z5855,Z1992,Z1992⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6772,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z545,Z4044,Z545,Z545⟩,⟨Z1411,Z5164,Z1411,Z1411⟩,⟨Z2172,Z6098,Z2172,Z2172⟩,⟨Z3075,(R (R Z7144 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨Z741,Z4672,Z741,Z741⟩,⟨Z1572,Z5414,Z1572,Z1572⟩,⟨(R u77 Z2337 77),Z6418,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7588 u35 35) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3339,(R (R Z7657 u35 35) u99 99),(R u1 Z89 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4753,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5583,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R Z6470 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z289,Z3575,(R Z7822 u116 116),Z289⟩,⟨Z1130,Z4922,Z1130,Z1130⟩,⟨(R (R Z1897 u33 33) u53 53),Z5748,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2645,Z6604,Z2645,Z2645⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3828,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1304 u81 81),Z5070,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2058 112),Z5942,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2939 113),Z6906,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z595,Z4184,Z595,Z595⟩,⟨(R u96 Z1458 96),Z5228,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨Z3144,(R (R Z7258 u35 35) u99 99),Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z162,Z3395,(R Z7706 u116 116),Z162⟩,⟨(R u51 Z956 51),Z4773,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u96 Z1646 96),Z5623,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R Z6512 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z319,Z3641,Z319,Z319⟩,⟨Z1175,Z4957,Z1175,Z1175⟩,⟨Z1937,Z5783,Z1937,Z1937⟩,⟨Z2749,Z6646,Z2749,Z2749⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨(R u82 Z1350 82),Z5117,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2110,(R Z6008 u116 116),Z2110,Z2110⟩,⟨Z2988,(R (R Z6983 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u77 Z656 77),Z4396,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u77 Z1506 77),Z5277,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2247 48),Z6221,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3181,Z7331,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3452,Z7751,(R u1 Z206 1)⟩,⟨(R u82 Z1029 82),Z4828,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u48 Z2465 48),(R Z6546 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3683,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1195,Z5014,Z1195,Z1195⟩,⟨Z1966,Z5816,Z1966,Z1966⟩,⟨(R Z2786 u114 114),Z6718,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z521,Z3884,Z521,Z521⟩,⟨Z1399,Z5144,Z1399,Z1399⟩,⟨Z2146,(R (R Z6066 u35 35) u99 99),Z2146,Z2146⟩,⟨Z3037,Z7095,Z3037,Z3037⟩⟩,⟨⟨(R Z694 u13 13),Z4588,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1535 32),Z5309,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z6284,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),(R Z7383 u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z260,Z3522,(R (R (R Z7784 u35 35) u99 99) u116 116),Z260⟩,⟨(R Z1093 u81 81),Z4903,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1839 u35 35),Z5707,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2484 112),(R (R (R Z6577 u35 35) u99 99) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z383,Z3756,Z383,Z383⟩,⟨(R u96 Z1241 96),Z5050,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2013 119),Z5863,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2864 u55 55),(R (R Z6820 u35 35) u99 99),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,⟨(R u32 Z1419 32),Z5177,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2179,Z6122,Z2179,Z2179⟩,⟨(R Z3100 u116 116),Z7217,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z746 u13 13),Z4712,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1576 32),Z5453,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,Z6432,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7598 u35 35) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3321,(R (R Z7604 u35 35) u99 99),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u77 Z762 77),Z4734,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u32 Z1581 32),Z5464,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z6446,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z266,Z3531,(R (R Z7790 u35 35) u99 99),Z266⟩,⟨Z1103,Z4909,Z1103,Z1103⟩,⟨(R (R Z1865 u99 99) u116 116),Z5715,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u113 Z2518 113),(R (R Z6584 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z403,Z3762,Z403,Z403⟩,⟨Z1254,Z5058,Z1254,Z1254⟩,⟨(R Z2025 u99 99),Z5868,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 Z2876 119),Z6846,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4096,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1431 32),Z5191,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2184,(R (R Z6133 u35 35) u99 99),Z2184,Z2184⟩,⟨Z3109,Z7235,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,(R Z7675 u116 116),(R u1 Z102 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4760,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1630 32),Z5597,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2401,Z6486,Z2401,Z2401⟩⟩,⟨⟨(R Z298 u66 66),Z3614,(R Z7840 u116 116),(R Z298 u66 66)⟩,⟨(R u82 Z1138 82),Z4927,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1912,Z5753,Z1912,Z1912⟩,⟨(R u113 Z2712 113),Z6620,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z472,Z3847,Z472,Z472⟩,⟨Z1313,Z5089,Z1313,Z1313⟩,⟨(R u112 Z2070 112),Z5964,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,Z6921,Z2962,Z2962⟩⟩,⟨⟨Z616,Z4216,Z616,Z616⟩,⟨Z1484,Z5249,Z1484,Z1484⟩,⟨Z2228,Z6194,Z2228,Z2228⟩,⟨Z3155,(R (R Z7264 u35 35) u99 99),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z186,Z3417,(R Z7722 u116 116),Z186⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4779,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5637,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6526,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z328,Z3658,Z328,Z328⟩,⟨(R u119 Z1184 119),Z4984,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6664 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨Z1374,Z5126,Z1374,Z1374⟩,⟨Z2119,Z6032,Z2119,Z2119⟩,⟨(R Z2997 u114 114),(R (R (R Z7003 u35 35) u99 99) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u77 Z663 77),Z4488,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u77 Z1512 77),Z5293,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2255 48),Z6248,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3192,Z7348,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3462,(R (R (R Z7770 u35 35) u99 99) u116 116),(R u65 Z226 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4850,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5679,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6557,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z357,Z3704,Z357,Z357⟩,⟨(R u32 Z1212 32),Z5024,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1972,Z5842,Z1972,Z1972⟩,⟨(R u119 Z2827 119),Z6729,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z532,Z3984,Z532,Z532⟩,⟨Z1404,Z5155,Z1404,Z1404⟩,⟨Z2159,Z6074,Z2159,Z2159⟩,⟨(R Z3047 u115 115),(R (R Z7128 u35 35) u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u77 Z704 77),Z4616,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1556 96),Z5371,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,Z6406,Z2307,Z2307⟩,⟨(R u119 Z3254 119),Z7570,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3326,(R (R Z7634 u35 35) u99 99),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u77 Z766 77),Z4740,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1600 96),Z5494,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R (R Z6457 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z272,Z3555,(R Z7797 u116 116),Z272⟩,⟨(R Z1121 u18 18),Z4913,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5732,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6596 u35 35) u99 99),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3810,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5063,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5872,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),(R (R Z6851 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z569,Z4140,Z569,Z569⟩,⟨(R u96 Z1445 96),Z5214,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2188,(R Z6146 u116 116),Z2188,Z2188⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7248 u35 35) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z150,Z3382,(R (R Z7697 u35 35) u99 99),Z150⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4764,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1636 32),Z5611,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6494,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z304,Z3618,Z304,Z304⟩,⟨Z1145,Z4931,Z1145,Z1145⟩,⟨Z1922,Z5760,Z1922,Z1922⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6628,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z481 u9 9),Z3858,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u82 Z1335 82),Z5101,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u112 Z2076 112),(R (R Z5994 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6962 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z647 77),Z4236,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u77 Z1498 77),Z5256,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R Z2237 u99 99),(R (R Z6200 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3163,(R Z7281 u116 116),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3427,(R (R (R Z7735 u35 35) u99 99) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨Z1014,Z4799,Z1014,Z1014⟩,⟨(R u96 Z1655 96),Z5644,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R (R Z6534 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z335,Z3666,Z335,Z335⟩,⟨Z1188,Z4990,Z1188,Z1188⟩,⟨Z1955,Z5805,Z1955,Z1955⟩,⟨Z2775,(R Z6669 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R Z510 u66 66),Z3877,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1383,Z5131,Z1383,Z1383⟩,⟨Z2134,Z6050,Z2134,Z2134⟩,⟨Z3009,(R (R Z7008 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u77 Z667 77),Z4528,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1522 32),Z5297,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),(R (R Z6258 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3208,(R (R (R Z7364 u35 35) u99 99) u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3510,(R (R Z7775 u35 35) u99 99),(R u65 Z233 65)⟩,⟨Z1071,Z4868,Z1071,Z1071⟩,⟨(R (R Z1762 u66 66) u114 114),Z5692,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2477 112),Z6565,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z374,Z3715,Z374,Z374⟩,⟨(R u32 Z1219 32),Z5037,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1976,Z5849,Z1976,Z1976⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6754,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z541,Z4012,Z541,Z541⟩,⟨Z1408,Z5159,Z1408,Z1408⟩,⟨Z2167,Z6090,Z2167,Z2167⟩,⟨Z3052,(R (R Z7140 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z715,Z4656,Z715,Z715⟩,⟨(R u96 Z1560 96),Z5389,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2331 77),(R (R Z6413 u35 35) u99 99),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3264,(R (R Z7579 u35 35) u99 99),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3333,(R (R Z7653 u35 35) u99 99),(R u1 Z40 1)⟩,⟨Z777,Z4750,Z777,Z777⟩,⟨(R u96 Z1604 96),Z5508,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),Z6464,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z283,Z3561,(R Z7806 u116 116),Z283⟩,⟨(R u82 Z1127 82),Z4917,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5744,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 Z2635 51),(R (R Z6600 u35 35) u99 99),(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z5067,Z1292,Z1292⟩,⟨(R u48 Z2047 48),Z5926,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2934 113),Z6889,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z591,Z4168,Z591,Z591⟩,⟨(R u96 Z1452 96),Z5221,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z6162,Z2202,Z2202⟩,⟨Z3135,Z7255,Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z158,Z3392,(R (R Z7702 u35 35) u99 99),Z158⟩,⟨(R u51 Z943 51),Z4770,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1643 96),Z5618,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6504,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z309,Z3635,Z309,Z309⟩,⟨Z1160,Z4935,Z1160,Z1160⟩,⟨Z1930,Z5777,Z1930,Z1930⟩,⟨(R u113 Z2726 113),Z6641,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,Z3862,Z488,Z488⟩,⟨(R u82 Z1347 82),Z5111,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6002,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,Z6974,Z2979,Z2979⟩⟩,⟨⟨(R u77 Z652 77),Z4344,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u77 Z1502 77),Z5261,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2241 u99 99),Z6208,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3175,Z7321,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3437,(R (R Z7740 u35 35) u99 99),(R u1 Z195 1)⟩,⟨(R u82 Z1018 82),Z4807,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5651,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),Z6541,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3677,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u119 Z1192 119),Z5000,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1960,Z5811,Z1960,Z1960⟩,⟨(R Z2782 u114 114),Z6706,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,⟨Z1395,Z5138,Z1395,Z1395⟩,⟨Z2141,Z6061,Z2141,Z2141⟩,⟨Z3029,Z7057,Z3029,Z3029⟩⟩,⟨⟨Z671,Z4568,Z671,Z671⟩,⟨(R u32 Z1532 32),Z5301,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),(R Z6272 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R (R Z7369 u35 35) u99 99),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z247,Z3517,(R (R Z7780 u35 35) u99 99),Z247⟩,⟨Z1083,Z4889,Z1083,Z1083⟩,⟨Z1832,Z5701,Z1832,Z1832⟩,⟨(R u112 Z2481 112),(R (R Z6572 u35 35) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z379,Z3733,Z379,Z379⟩,⟨(R u96 Z1235 96),Z5045,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2002 u35 35) u55 55),Z5859,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6778,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z548,Z4048,Z548,Z548⟩,⟨Z1412,Z5172,Z1412,Z1412⟩,⟨Z2176,Z6100,Z2176,Z2176⟩,⟨Z3077,Z7178,Z3077,Z3077⟩⟩,⟨⟨Z742,Z4688,Z742,Z742⟩,⟨(R u32 Z1573 32),Z5417,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2339 77),Z6420,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7590,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3341,(R (R Z7658 u35 35) u99 99),(R u1 Z90 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4754,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5588,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z6472 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z293,Z3591,Z7824,Z293⟩,⟨Z1131,Z4923,Z1131,Z1131⟩,⟨Z1899,Z5749,Z1899,Z1899⟩,⟨Z2646,(R Z6606 u116 116),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z452 65),Z3829,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1305 u81 81),Z5071,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2061 112),Z5954,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2942,Z6907,Z2942,Z2942⟩⟩,⟨⟨Z600,Z4188,Z600,Z600⟩,⟨Z1466,Z5235,Z1466,Z1466⟩,⟨(R Z2214 u35 35),Z6172,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3146,(R (R (R Z7259 u35 35) u99 99) u116 116),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z164,Z3397,(R Z7712 u116 116),Z164⟩,⟨(R Z957 u17 17),Z4774,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1647 96),Z5624,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),Z6514,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z320,Z3652,Z320,Z320⟩,⟨Z1177,Z4970,Z1177,Z1177⟩,⟨Z1942,Z5784,Z1942,Z1942⟩,⟨Z2750,Z6649,Z2750,Z2750⟩⟩,⟨⟨Z495,Z3869,Z495,Z495⟩,⟨(R u82 Z1351 82),Z5118,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2112,Z6012,Z2112,Z2112⟩,⟨Z2991,(R (R Z6992 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u77 Z657 77),Z4400,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u77 Z1508 77),Z5279,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2248 48),Z6222,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,(R (R Z7334 u35 35) u99 99),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3454,Z7752,(R u1 Z207 1)⟩,⟨(R Z1040 u116 116),Z4837,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨(R u48 Z2467 48),(R Z6548 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3684,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1203 32),Z5019,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1967,Z5834,Z1967,Z1967⟩,⟨(R u119 Z2816 119),Z6719,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨Z2151,(R (R Z6068 u35 35) u99 99),Z2151,Z2151⟩,⟨Z3038,(R (R Z7098 u35 35) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R Z695 u13 13),Z4596,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1546 96),Z5311,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6286,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3250,Z7390,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z261,Z3524,(R (R (R Z7785 u35 35) u99 99) u116 116),Z261⟩,⟨(R Z1094 u81 81),Z4904,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1843 u35 35),Z5708,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2485 112),(R (R (R Z6578 u35 35) u99 99) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z385,Z3758,Z385,Z385⟩,⟨(R u96 Z1242 96),Z5053,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2017 119),Z5864,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2865 u55 55),Z6829,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z559 u67 67),Z4068,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1420 32),Z5178,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2180,Z6126,Z2180,Z2180⟩,⟨(R Z3103 u116 116),(R (R Z7218 u35 35) u99 99),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z747 u13 13),Z4720,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1577 32),Z5455,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z6440,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7599 u35 35) u99 99) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36723 ok36723)
