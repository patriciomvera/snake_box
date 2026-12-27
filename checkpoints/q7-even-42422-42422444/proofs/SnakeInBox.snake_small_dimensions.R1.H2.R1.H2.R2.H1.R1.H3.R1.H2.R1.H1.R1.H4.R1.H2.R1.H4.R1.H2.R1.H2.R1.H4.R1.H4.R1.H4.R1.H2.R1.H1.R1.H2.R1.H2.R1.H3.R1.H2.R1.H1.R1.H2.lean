import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s24397 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 945830694041714696) (lf 1204363) (lf 1204363)) (node (lf 31339638464533) (lf 891795194289471510) (lf 31339638464533) (lf 31339638464533)) (lf 1745053) (lf 3482023)) (node (node (lf 82208726765350394861289480) (lf 1062926485121302540) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1126004372998013082) (lf 8707809043382299934746) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 139654084772014) (lf 878300893987373086)) (node (node (lf 10478020867438799912972) (lf 882783596853755918) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117661167575234) (lf 7305676356389798494246) (lf 117661167575234) (lf 117661167575234)) (lf 140204713140443) (lf 1144016570873266234)) (node (node (lf 59926672416805) (lf 909820588183601172) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929188018558074372242) (lf 909834881834975282) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3424553) (lf 1098986069003108385))) (node (node (node (lf 1122313) (lf 7231889363602151653384) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 84665751076890) (lf 101717107859607) (lf 101717107859607)) (lf 1925315) (lf 3391869)) (node (node (lf 5704458261) (lf 765688905285795852) (lf 5704458261) (lf 5704458261)) (node (lf 16980091061) (lf 1125991174495322148) (lf 16980091061) (lf 16980091061)) (lf 16577880275) (lf 878300894926897196)) (node (node (lf 104464276209806) (lf 9076689875064563744782) (lf 104464276209806) (lf 104464276209806)) (node (lf 181425459019851) (lf 9076680881059448520742) (lf 181425459019851) (lf 181425459019851)) (lf 139105067245757) (lf 1135024764781297750)) (node (node (lf 34637770743847) (lf 945863679390810132) (lf 34637770743847) (lf 34637770743847)) (node (lf 65426781003847) (lf 1098993765584617522) (lf 65426781003847) (lf 65426781003847)) (lf 3424565) (lf 639585915219591176))) (node (node (node (lf 13624270987) (lf 8707745983091911983112) (lf 13624270987) (lf 13624270987)) (node (lf 3825541145) (lf 9002758790178584969242) (lf 3825541145) (lf 3825541145)) (lf 136355549610152) (lf 954852740864573456)) (node (node (lf 118208171532435) (lf 765688905822715916) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325179) (lf 135247849472036) (lf 17114325179) (lf 17114325179)) (lf 8523800663) (lf 1135002774548742190)) (node (node (lf 95668787273890) (lf 882790193923571732) (lf 95668787273890) (lf 95668787273890)) (node (lf 15906480331) (lf 909820588183666730) (lf 15906480331) (lf 15906480331)) (lf 1056895) (lf 6641611587432091074604)) (node (node (lf 105015105872015) (lf 1062964968028782612) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973401673) (lf 9224281871739832057924) (lf 5973401673) (lf 5973401673)) (lf 3244363) (lf 945830694041583624))) (node (node (node (lf 918828892453707914) (lf 9076743914961557405704) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 67624193450027) (lf 1125984577425653786) (lf 67624193450027) (lf 67624193450027)) (lf 1639371844329504812) (lf 783715955829489692)) (node (node (lf 50029859676187) (lf 7748515293456293724172) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663171) (lf 1062960569982205988) (lf 1663171) (lf 1663171)) (lf 1117028513516011702) (lf 837769597188259894)) (node (node (lf 32438747504683) (lf 134148203511828) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465229) (lf 9076689890457726533674) (lf 5436465229) (lf 5436465229)) (lf 3424537) (lf 8043708259921224646714)) (node (node (lf 16174686383) (lf 909809593067274262) (lf 16174686383) (lf 16174686383)) (node (lf 14698569931) (lf 9224471024023693590598) (lf 14698569931) (lf 14698569931)) (lf 3359067) (lf 693629111821877256)))) (node (node (node (node (lf 1597587) (lf 1125974681820889096) (lf 1597587) (lf 1597587)) (node (lf 16376070325) (lf 7453367393773962166294) (lf 16376070325) (lf 16376070325)) (lf 1135026967093543068) (lf 3211639)) (node (node (lf 97316510998665) (lf 675616912335618060) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074925) (lf 9003074042152501477402) (lf 4094074925) (lf 4094074925)) (lf 1974385) (lf 918823944785068062)) (node (node (lf 12684861581) (lf 747675606019506190) (lf 12684861581) (lf 12684861581)) (node (lf 12101460473106039095304) (lf 891803990382493734) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9372081034555501134010) (lf 1080976071694614604)) (node (node (lf 103915460059277) (lf 1107978974740693012) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135158341) (lf 1107993268392067122) (lf 64327135158341) (lf 64327135158341)) (lf 3309867) (lf 5534653800828964536328))) (node (node (node (lf 110512261177481) (lf 9076563770976462258184) (lf 110512261177481) (lf 110512261177481)) (node (lf 135802505322647) (lf 945840589646364698) (lf 135802505322647) (lf 135802505322647)) (lf 133056612024482) (lf 3506557)) (node (node (lf 5704687637) (lf 909804095509135372) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 909820588183601188) (lf 1564735) (lf 1564735)) (lf 68727597867061) (lf 927836092177694764)) (node (node (lf 270361) (lf 765694402843820052) (lf 270361) (lf 270361)) (node (lf 8634058124478159274122) (lf 9002902911963730853926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549869) (lf 1135043456478969976)) (node (node (lf 97318524510375) (lf 1126007667169984532) (lf 97318524510375) (lf 97318524510375)) (node (lf 103366625961301253300994070) (lf 1108015258624950322) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3408193) (lf 6124958618387998687240))) (node (node (node (lf 1155085) (lf 7453376393276635529224) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 7305676349792728727578) (lf 12416639129) (lf 12416639129)) (lf 15906726059) (lf 810737553325326360)) (node (node (lf 963870386419859607) (lf 7748398199865981878284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 945863679390810148) (lf 12819226783) (lf 12819226783)) (lf 13798732086666477617206) (lf 918833290969448500)) (node (node (lf 26940786663461) (lf 1062934181702746132) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 1107978974740758570) (lf 13758931085) (lf 13758931085)) (lf 3285391) (lf 7600869300864496861228)) (node (node (lf 7010555477762724118670) (lf 1099008059235991572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385241) (lf 9003074065242245660740) (lf 5973385241) (lf 5973385241)) (lf 3391821) (lf 1125974681820758024))) (node (node (node (lf 43433863553039) (lf 9224470989938833129480) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924883483) (lf 8707745992987516633114) (lf 67623924883483) (lf 67623924883483)) (lf 1135039063399415980) (lf 900809546141335580)) (node (node (lf 1270064576834289691) (lf 9224254819355742208012) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 5167980613) (lf 1062964968028782628) (lf 5167980613) (lf 5167980613)) (lf 16712130805) (lf 963877534855512118)) (node (node (lf 8633913991695816810658) (lf 91262820859924) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5436448785) (lf 9002920928561263624234) (lf 5436448785) (lf 5436448785)) (lf 3326235) (lf 134148203487252)) (node (node (lf 11879653521) (lf 1125982378402283542) (lf 11879653521) (lf 11879653521)) (node (lf 14698504347) (lf 9076861044835752968266) (lf 14698504347) (lf 14698504347)) (lf 3408225) (lf 7231817306008113594376)))) (node (node (node (node (lf 303113) (lf 7305658325498614562824) (lf 303113) (lf 303113)) (node (lf 34638307680295) (lf 9002902903167637831702) (lf 34638307680295) (lf 34638307680295)) (lf 6376087583) (lf 3449251)) (node (node (lf 10403111059) (lf 6272586616372495335436) (lf 10403111059) (lf 10403111059)) (node (lf 8389107757) (lf 91262820859940) (lf 8389107757) (lf 8389107757)) (lf 1657395039200477232) (lf 810740302842593320)) (node (node (lf 86441664369572614550798358) (lf 1107963581577854990) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13490512009) (lf 1098969576328544294) (lf 13490512009) (lf 13490512009)) (lf 2072701) (lf 1135020366734786638)) (node (node (lf 846773498580123788) (lf 111055640870932) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916741) (lf 1098987168514752562) (lf 14295916741) (lf 14295916741)) (lf 3457327) (lf 630578717978099720))) (node (node (node (lf 109962438246537) (lf 909801896485994504) (lf 109962438246537) (lf 109962438246537)) (node (lf 1107989974287310998) (lf 1125984577425539098) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 196820500791334) (lf 3408255)) (node (node (lf 47832447049751) (lf 1107962482066227212) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 1107978974740693028) (lf 8523341883) (lf 8523341883)) (lf 136905641074869) (lf 1080958479508570156)) (node (node (lf 29140078370853) (lf 909809593067159572) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 9002920926362240368678) (lf 42336231399437) (lf 42336231399437)) (lf 2089087) (lf 6641602569237720039448)) (node (node (lf 11879702695) (lf 1098987168514752532) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 7748524331441874059332) (lf 118211661586583) (lf 118211661586583)) (lf 3547567) (lf 693629111150739464))) (node (node (node (lf 5167620109) (lf 9076689871766028861448) (lf 5167620109) (lf 5167620109)) (node (lf 16711622837) (lf 9002776804577094483994) (lf 16711622837) (lf 16711622837)) (lf 16846250187) (lf 918823944382414872)) (node (node (lf 84628054252200188107210772) (lf 891789696731332620) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 1126007667169984548) (lf 1564857) (lf 1564857)) (lf 140204444672183) (lf 963869287243235380)) (node (node (lf 97318121824393) (lf 91262015537172) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 8707746001783609655338) (lf 1695823) (lf 1695823)) (lf 3482023) (lf 8855247897879028072492)) (node (node (lf 3288703017) (lf 1126034055449444372) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 9224480030123436720196) (lf 1794139) (lf 1794139)) (lf 3162451) (lf 6272568599774962565128))) (node (node (node (lf 96217938927759) (lf 76968230027276) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015911211163) (lf 7453376403172240179226) (lf 105015911211163) (lf 105015911211163)) (lf 16175161551) (lf 954870333855924252)) (node (node (lf 8043492070650799079562) (lf 9224263826554996965388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 112163609419970) (lf 1099008059235991588) (lf 112163609419970) (lf 112163609419970)) (lf 2056315) (lf 918836589504331834)) (node (node (lf 1417261) (lf 945847186716147732) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9002956957358282653738) (lf 1728595) (lf 1728595)) (lf 3473693) (lf 1125984577425514522)) (node (node (lf 168229171789875) (lf 7305658333195195957270) (lf 168229171789875) (lf 168229171789875)) (node (lf 138003407790235) (lf 9224435001823744327762) (lf 138003407790235) (lf 138003407790235)) (lf 3539297) (lf 9076491713382424199176)))) (node (node (node (node (lf 565261) (lf 9002758780282980319240) (lf 565261) (lf 565261)) (node (lf 65424633258007) (lf 9076743922658138800150) (lf 65424633258007) (lf 65424633258007)) (lf 8523604047) (lf 3277179)) (node (node (lf 1946361877) (lf 7748326142271943819276) (lf 1946361877) (lf 1946361877)) (node (lf 12685107357) (lf 945847186716147748) (lf 12685107357) (lf 12685107357)) (lf 16577896691) (lf 981877088682983464)) (node (node (lf 105014032031887) (lf 7453250295785603809294) (lf 105014032031887) (lf 105014032031887)) (node (lf 50033081294923) (lf 7453367402570055188518) (lf 50033081294923) (lf 50033081294923)) (lf 14020102025499227553852) (lf 1117009266760155220)) (node (node (lf 1062952877965025420) (lf 135247849472020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 1062960569982206002) (lf 1761367) (lf 1761367)) (lf 3227955) (lf 7748263089678137262088))) (node (node (node (lf 11476770955) (lf 1125974681821003784) (lf 11476770955) (lf 11476770955)) (node (lf 3825655861) (lf 7305658335394219212826) (lf 3825655861) (lf 3825655861)) (lf 16711753897) (lf 774708755769425936)) (node (node (lf 100615985504407) (lf 7305658327697637818380) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341855) (lf 111055640870948) (lf 8523341855) (lf 8523341855)) (lf 1135041812513849524) (lf 837765199141748782)) (node (node (lf 30239724216359) (lf 84664811470868) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124497688531337228) (lf 9224317884044176670758) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 17114816759) (lf 6863008537417445982238)) (node (node (lf 11745452199) (lf 1062960569982205972) (lf 11745452199) (lf 11745452199)) (node (lf 118211594469526) (lf 9224263857341322543172) (lf 118211594469526) (lf 118211594469526)) (lf 3424585) (lf 74770146295816))) (node (node (node (lf 112711552868493) (lf 9076707886164538376200) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 909811792090644506) (lf 1531963) (lf 1531963)) (lf 68727060930637) (lf 1134996726496591896)) (node (node (lf 12349284502) (lf 1107962482066341900) (lf 12349284502) (lf 12349284502)) (node (lf 1515697) (lf 1098987168514752548) (lf 1515697) (lf 1515697)) (lf 135805995245751) (lf 1080962877555081268)) (node (node (lf 11342766217) (lf 108856349065236) (lf 11342766217) (lf 11342766217)) (node (lf 13893198023) (lf 7453376411968333201450) (lf 13893198023) (lf 13893198023)) (lf 3408145) (lf 9150503889449974857772)) (node (node (lf 7583703057) (lf 765694402843934742) (lf 7583703057) (lf 7583703057)) (node (lf 50033349713947) (lf 9076707920249398837318) (lf 50033349713947) (lf 50033349713947)) (lf 3293523) (lf 8707538817509052563464))) (node (node (node (lf 783713206245908618) (lf 882782497342128140) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 855787295844155546) (lf 9224263834251578359834) (lf 855787295844155546) (lf 855787295844155546)) (lf 17114685647) (lf 1134996726765027356)) (node (node (lf 15944730714125) (lf 9003074034455920082956) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839118407) (lf 1126034055449444388) (lf 5839118407) (lf 5839118407)) (lf 69827243499579) (lf 981886984287633466)) (node (node (lf 24741897609229) (lf 1125991174495322132) (lf 24741897609229) (lf 24741897609229)) (node (lf 185823505596499) (lf 9224434979833511772202) (lf 185823505596499) (lf 185823505596499)) (lf 3522847) (lf 91268122558502)) (node (node (lf 33538661834789) (lf 9224119716864478986262) (lf 33538661834789) (lf 33538661834789)) (lf 2072795) (lf 3342701) (lf 74770146426888))))) (node (node (node (node (node (lf 1335435) (lf 1062924286098178056) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 945838390623223830) (lf 64324987297813) (lf 64324987297813)) (lf 2072781) (lf 3506545)) (node (node (lf 82209907429036952849072140) (lf 1098955282677137420) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 9002956948562189631514) (lf 1548349) (lf 1548349)) (lf 131957100495022) (lf 819744752982736926)) (node (node (lf 103914386186381) (lf 891790796242714638) (lf 103914386186381) (lf 103914386186381)) (node (lf 117661570228418) (lf 8707628905994274553894) (lf 117661570228418) (lf 117661570228418)) (lf 140204713140411) (lf 954873083104755784)) (node (node (lf 59926403915789) (lf 945849385739436052) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 945863679390810162) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3162411) (lf 1098993765584617505))) (node (node (node (lf 40134926082057) (lf 7453250292487068925960) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669479) (lf 882790193923653658) (lf 135802102669479) (lf 135802102669479)) (lf 1925283) (lf 3416479)) (node (node (lf 3557007381) (lf 76969169682444) (lf 3557007381) (lf 3557007381)) (node (lf 12684992669) (lf 93461844148260) (lf 12684992669) (lf 12684992669)) (lf 16846315731) (lf 837764099630121004)) (node (node (lf 104464276177038) (lf 8707809036785230168078) (lf 104464276177038) (lf 104464276177038)) (node (lf 8043708269824413548682) (lf 9224254833649393369126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980599021) (lf 1135026963804553306)) (node (node (lf 25841409253391) (lf 1062957271447273492) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 1108000964973576242) (lf 47834326425623) (lf 47834326425623)) (lf 3359031) (lf 5534662808028219293704))) (node (node (node (lf 11476885643) (lf 9002893888271801679880) (lf 11476885643) (lf 11476885643)) (node (lf 8120639513) (lf 9076545766473557393434) (lf 8120639513) (lf 8120639513)) (lf 1941739) (lf 981874338628845584)) (node (node (lf 118209782210711) (lf 7231889365801174908940) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 137447141163044) (lf 12819292335) (lf 12819292335)) (lf 8523800631) (lf 819754099167117364)) (node (node (lf 100066833784994) (lf 891797393312530452) (lf 100066833784994) (lf 100066833784994)) (node (lf 13758980237) (lf 945849385739501610) (lf 13758980237) (lf 13758980237)) (lf 1056893) (lf 6862999537914772619308)) (node (node (lf 12819226791) (lf 1098993765584617492) (lf 12819226791) (lf 12819226791)) (node (lf 5973401625) (lf 8707809066472044118084) (lf 5973401625) (lf 5973401625)) (lf 3260747) (lf 1062924286098046984))) (node (node (node (lf 918828892453732493) (lf 9224317867551502254088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32439015923739) (lf 7305793443383040573466) (lf 32439015923739) (lf 32439015923739)) (lf 1639378441399271468) (lf 810737553593761820)) (node (node (lf 50031738724379) (lf 8707745985290935238668) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728707) (lf 1098989367538040868) (lf 1728707) (lf 1728707)) (lf 1144050111280234678) (lf 918834390481076278)) (node (node (lf 163830319906859) (lf 135247849357332) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465225) (lf 9224263843047671382058) (lf 5436465225) (lf 5436465225)) (lf 3244315) (lf 76974471151628)) (node (node (lf 11879686313) (lf 945838390623109142) (lf 11879686313) (lf 11879686313)) (node (lf 16846119123) (lf 9224480031222948347974) (lf 16846119123) (lf 16846119123)) (lf 3391835) (lf 6125012661583527231496)))) (node (node (node (node (lf 106663500726410) (lf 6272640657369000624136) (lf 106663500726410) (lf 106663500726410)) (node (lf 16376103093) (lf 7748515298953851863062) (lf 16376103093) (lf 16376103093)) (lf 6376087639) (lf 3252619)) (node (node (lf 96766755192972) (lf 6124994649384040972300) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094074909) (lf 9224434971037418749978) (lf 4094074909) (lf 4094074909)) (lf 1657395039200706640) (lf 981874339568369694)) (node (node (lf 1302559) (lf 765690004797423630) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039078920) (lf 909818389160411174) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 9372081034554964132026) (lf 1117004868713644108)) (node (node (lf 130303739125901) (lf 1125993373518610452) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 1126007667169984562) (lf 46734814781461) (lf 46734814781461)) (lf 3326251) (lf 630578717038575624))) (node (node (node (lf 110512261243017) (lf 9224137723566407106568) (lf 110512261243017) (lf 110512261243017)) (node (lf 135801968320663) (lf 1062934181702828058) (lf 135801968320663) (lf 135801968320663)) (lf 974919) (lf 3539325)) (node (node (lf 1237015) (lf 945832893064970252) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 945849385739436068) (lf 4228341815) (lf 4228341815)) (lf 68727329169461) (lf 954857689941966892)) (node (node (lf 270353) (lf 82466727706644) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 9076689888258703278118) (lf 1679437) (lf 1679437)) (lf 16980549821) (lf 1144052854756982908)) (node (node (lf 97318524510351) (lf 909835981346619412) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151126) (lf 1126029657402867762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473729) (lf 6272532570977943535624))) (node (node (node (lf 24740957921293) (lf 7748524298456525225992) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622839) (lf 7453250302382673575962) (lf 16711622839) (lf 16711622839)) (lf 2056427) (lf 878300893584719896)) (node (node (lf 963870386419851410) (lf 8707628891700623392780) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325151) (lf 1062957271447273508) (lf 17114325151) (lf 17114325151)) (lf 140204444672243) (lf 927840490224205876)) (node (node (lf 31338833174565) (lf 1098962979258581012) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 7305793452179133595690) (lf 130305886822541) (lf 130305886822541)) (lf 3318163) (lf 7822230229749414133804)) (node (node (lf 3288719405) (lf 1108015258624950292) (lf 3288719405) (lf 3288719405)) (node (lf 8120901705) (lf 9076861041537218084932) (lf 8120901705) (lf 8120901705)) (lf 3457357) (lf 5682272789415183171592))) (node (node (node (lf 43433863667727) (lf 639588115316588556) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399583387) (lf 9002893898167406329882) (lf 103916399583387) (lf 103916399583387)) (lf 1080994218401956012) (lf 918823944650850332)) (node (node (lf 102815008776339) (lf 7453376395475658784780) (lf 102815008776339) (lf 102815008776339)) (node (lf 5704884293) (lf 1098993765584617508) (lf 5704884293) (lf 5704884293)) (lf 16712130745) (lf 981884785264377910)) (node (node (lf 8633859947400709554314) (lf 882796790993436692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965257) (lf 9076707904856236048426) (lf 7583965257) (lf 7583965257)) (lf 3375389) (lf 134149076582420)) (node (node (lf 16174686377) (lf 6272640665065582018582) (lf 16174686377) (lf 16174686377)) (node (lf 16846119067) (lf 9224434997425697816650) (lf 16846119067) (lf 16846119067)) (lf 3440993) (lf 7305604282303086018568)))) (node (node (node (node (lf 565257) (lf 7453232278088559411208) (lf 565257) (lf 565257)) (node (lf 65425170161715) (lf 9076689879462610255894) (lf 65425170161715) (lf 65425170161715)) (lf 6376054863) (lf 3187075)) (node (node (lf 14161207443) (lf 693631311784656908) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 882796790993436708) (lf 8389107741) (lf 8389107741)) (lf 13577380161132188794928) (lf 837761900606865448)) (node (node (lf 86441664369572614550798350) (lf 7231871352502177021966) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13490495625) (lf 1107976775717503014) (lf 13490495625) (lf 13490495625)) (lf 68727732084845) (lf 963886881576763476)) (node (node (lf 1062952877965025450) (lf 115454224252948) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16443416787) (lf 1107994367903711282) (lf 16443416787) (lf 16443416787)) (lf 3522863) (lf 7231754255613330292744))) (node (node (node (lf 109962438312073) (lf 945830694041829384) (lf 109962438312073) (lf 109962438312073)) (node (lf 1107986675685179542) (lf 6272640667264605274138) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16712081609) (lf 3506559)) (node (node (lf 1252047979033067543) (lf 1125976880844144652) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 1125993373518610468) (lf 8523341879) (lf 8523341879)) (lf 1135043461982863572) (lf 1135001675037114412)) (node (node (lf 3557138469) (lf 945838390622994452) (lf 3557138469) (lf 3557138469)) (node (lf 59928551710733) (lf 9224281855247157641254) (lf 59928551710733) (lf 59928551710733)) (lf 115457138711704186634616894) (lf 7822194189957278826520)) (node (node (lf 11879702671) (lf 1107994367903711252) (lf 11879702671) (lf 11879702671)) (node (lf 135804116164759) (lf 8707755023276515573828) (lf 135804116164759) (lf 135804116164759)) (lf 3178821) (lf 74769206771720))) (node (node (node (lf 42334217805837) (lf 7748542312855034740744) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524441) (lf 9224137733462011756570) (lf 12416524441) (lf 12416524441)) (lf 16846250155) (lf 954852741401444376)) (node (node (lf 84628054252200188107194376) (lf 909804095509250060) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564849) (lf 909835981346619428) (lf 1564849) (lf 1564849)) (lf 136905775308983) (lf 963877534721294388)) (node (node (lf 11879653543) (lf 93461307228180) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 9002893906963499352106) (lf 43435743043599) (lf 43435743043599)) (lf 3514795) (lf 9150395803058917769260)) (node (node (lf 7583703085) (lf 693636808403271702) (lf 7583703085) (lf 7583703085)) (node (lf 67626341195859) (lf 7748542346939895201862) (lf 67626341195859) (lf 67626341195859)) (lf 3195219) (lf 7231799291609604079624))) (node (node (node (lf 113810124972175) (lf 747674506507747340) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001528610987) (lf 7748524308352129875994) (lf 138001528610987) (lf 138001528610987)) (lf 17114734799) (lf 981874339434151964)) (node (node (lf 8043618171440365453450) (lf 8707773006888699510796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 116561655931074) (lf 1108015258624950308) (lf 116561655931074) (lf 116561655931074)) (lf 69827377979483) (lf 927843788759089210)) (node (node (lf 26941055131685) (lf 1062940778772611092) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033618231379) (lf 9076743933653255077930) (lf 50033618231379) (lf 50033618231379)) (lf 3490077) (lf 1125984577896005658)) (node (node (lf 168229171806259) (lf 7748380190965030502422) (lf 168229171806259) (lf 168229171806259)) (lf 1126020317460381850) (lf 3424615) (lf 9224065665972369047560)))) (node (node (node (node (lf 303125) (lf 9076545756577952743432) (lf 303125) (lf 303125)) (node (lf 65425170161703) (lf 9224480004834669281302) (lf 65425170161703) (lf 65425170161703)) (lf 8523603999) (lf 3309947)) (node (node (lf 29139004497941) (lf 8707556834106585333772) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 1062940778772611108) (lf 16980091067) (lf 16980091067)) (lf 16846332147) (lf 1134999476013858856)) (node (node (lf 105014031999119) (lf 7453367389375915655182) (lf 105014031999119) (lf 105014031999119)) (node (lf 1486237360290627659) (lf 7748515307749944885286) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 14020102025498824900668) (lf 1135023665269669972)) (node (node (lf 1433647) (lf 137447141163028) (lf 1433647) (lf 1433647)) (node (lf 65426915254355) (lf 1098989367538040882) (lf 65426915254355) (lf 65426915254355)) (lf 3277107) (lf 8707493781512778776584))) (node (node (node (lf 13624254603) (lf 7305793433487435923464) (lf 13624254603) (lf 13624254603)) (node (lf 3825639465) (lf 7453232287984164061210) (lf 3825639465) (lf 3825639465)) (lf 16644964552) (lf 810737552788455440)) (node (node (lf 118208171548823) (lf 8707610877302113878028) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 115454224252964) (lf 12819325111) (lf 12819325111)) (lf 2023543) (lf 918829992434565166)) (node (node (lf 3154452519) (lf 747682203089190932) (lf 3154452519) (lf 3154452519)) (node (lf 13758980293) (lf 9003074048749571244070) (lf 13758980293) (lf 13758980293)) (lf 17114816703) (lf 9150422816960100646942)) (node (node (lf 105015105904783) (lf 1098989367538040852) (lf 105015105904783) (lf 105015105904783)) (node (lf 135254360342678) (lf 7748542345840383574084) (lf 135254360342678) (lf 135254360342678)) (lf 3490121) (lf 882780298318872584))) (node (node (node (lf 774704907479523466) (lf 9224281838754483224584) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638576115755) (lf 945840589646479386) (lf 34638576115755) (lf 34638576115755)) (lf 68727060930605) (lf 734173611149213724)) (node (node (lf 12349284488) (lf 1125976880844259340) (lf 12349284488) (lf 12349284488)) (node (lf 104466222612656) (lf 1107994367903711268) (lf 104466222612656) (lf 104466222612656)) (lf 140204310192311) (lf 1116991674574110772)) (node (node (lf 12416524425) (lf 111055640756244) (lf 12416524425) (lf 12416524425)) (node (lf 113813078204559) (lf 7748524317148222898218) (lf 113813078204559) (lf 113813078204559)) (lf 3457297) (lf 8043618181331607306286)) (node (node (lf 11879702701) (lf 82466727821334) (lf 11879702701) (lf 11879702701)) (node (lf 67626072694811) (lf 9224281872839343685702) (lf 67626072694811) (lf 67626072694811)) (lf 3342675) (lf 9002686722688942260232))) (node (node (node (lf 927828394321764490) (lf 891789696731086860) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1126004373065261226) (lf 7748542322750639390746) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 15772278959) (lf 1144003926019784732)) (node (node (lf 85835946946058649289785356) (lf 9224434963340837355532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762757857351) (lf 1126035154961088548) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 13946306041455445753914) (lf 981891933633462330)) (node (node (lf 59926403964965) (lf 93461844148244) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410819158163) (lf 9224471008630530801706) (lf 120410819158163) (lf 120410819158163)) (lf 3178789) (lf 1125993373518610465)) (node (node (lf 29140480991253) (lf 7231889371298733047830) (lf 29140480991253) (lf 29140480991253)) (lf 1794205) (lf 3285391) (lf 882780298319003656))))) (node (node (node (node (node (lf 1597579) (lf 1098953083654012936) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593222676) (lf 1107967979624480790) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1679517) (lf 3178869)) (node (node (lf 82209907429036952849055752) (lf 1107962482066096140) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 9076743924857162055706) (lf 4094124085) (lf 4094124085)) (lf 139654084542638) (lf 837759151492251678)) (node (node (lf 10537361549) (lf 9076473702282449567758) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 9076563787469136674854) (lf 1646665) (lf 1646665)) (lf 139105067229403) (lf 954875282128011340)) (node (node (lf 90673421238059478307602444) (lf 1062942977795899412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8929206034056095482002) (lf 1062957271447273522) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3244331) (lf 5239505895649074839560))) (node (node (node (lf 92919001391241) (lf 8707628889501600137224) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015642742935) (lf 891797393312612378) (lf 105015642742935) (lf 105015642742935)) (lf 1990851) (lf 3441021)) (node (node (lf 5704491029) (lf 882782497342259212) (lf 5704491029) (lf 5704491029)) (node (lf 16980091053) (lf 882798990016725028) (lf 16980091053) (lf 16980091053)) (lf 2007157) (lf 900814494413422636)) (node (node (lf 270367) (lf 82465788182548) (lf 270367) (lf 270367)) (node (lf 8634004080183119200394) (lf 7453376409769309945894) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139105067180221) (lf 1144034163059310682)) (node (node (lf 11142112670088899674126) (lf 1098986069003108372) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 65426781003799) (lf 1126015363751493682) (lf 65426781003799) (lf 65426781003799)) (lf 3350935) (lf 5682236760618164142088))) (node (node (node (lf 13624369291) (lf 9076680864566774104072) (lf 13624369291) (lf 13624369291)) (node (lf 12416639157) (lf 9224119719063502241818) (lf 12416639157) (lf 12416639157)) (lf 16846266603) (lf 734172511369134104)) (node (node (lf 963857191877664914) (lf 7305676342096147333132) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292319) (lf 891820483057057828) (lf 12819292319) (lf 12819292319)) (lf 69826975031351) (lf 837768497676632116)) (node (node (lf 100067236438178) (lf 909811792090447892) (lf 100067236438178) (lf 100067236438178)) (node (lf 130305886871693) (lf 1062942977795964970) (lf 130305886871693) (lf 130305886871693)) (lf 1056889) (lf 7379508371979579588652)) (node (node (lf 11745419407) (lf 1108000964973576212) (lf 11745419407) (lf 11745419407)) (node (lf 5973385289) (lf 9002956971651933814852) (lf 5973385289) (lf 5973385289)) (lf 3293515) (lf 1098953083653881864))) (node (node (node (lf 1171471) (lf 9003074032256896827400) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 7453367395972985421850) (lf 67623924949035) (lf 67623924949035)) (lf 139104396091565) (lf 819744752848519196)) (node (node (lf 50031738740763) (lf 9002893890470824935436) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1107996566926999588) (lf 1613893) (lf 1613893)) (lf 113643749955258445950812216) (lf 954863187500105782)) (node (node (lf 163831125213227) (lf 137447141048340) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436448841) (lf 7748542331546732412970) (lf 5436448841) (lf 5436448841)) (lf 3277083) (lf 107756703195156)) (node (node (lf 11879686289) (lf 1062931982679572502) (lf 11879686289) (lf 11879686289)) (node (lf 14698569883) (lf 9076743951245441122378) (lf 14698569883) (lf 14698569883)) (lf 3318163) (lf 6272586614173472079880)))) (node (node (node (node (lf 106505) (lf 747672308289945608) (lf 106505) (lf 106505)) (node (lf 1499191) (lf 9002893895968383074326) (lf 1499191) (lf 1499191)) (lf 6376087631) (lf 3408249)) (node (node (lf 96766755192968) (lf 693631310845132812) (lf 96766755192968) (lf 96766755192968)) (node (lf 8389107765) (lf 9224470999834437779482) (lf 8389107765) (lf 8389107765)) (lf 1657395039200706608) (lf 1134996726899245086)) (node (node (lf 17044242358287) (lf 882783596853886990) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490512069) (lf 945847186716246054) (lf 13490512069) (lf 13490512069)) (lf 9298289549712696230074) (lf 1135019267223158860)) (node (node (lf 130304007577741) (lf 107756703334420) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135158293) (lf 945864778902454322) (lf 64327135158293) (lf 64327135158293)) (lf 3457325) (lf 6124949611188743929864))) (node (node (node (lf 92369178460297) (lf 882780298319118344) (lf 92369178460297) (lf 92369178460297)) (node (lf 855785096552431766) (lf 1098962979258662938) (lf 855785096552431766) (lf 855785096552431766)) (lf 974887) (lf 3359103)) (node (node (lf 30238650343447) (lf 1062926485121433612) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 1062942977795899428) (lf 4228341807) (lf 4228341807)) (lf 1675407238955171892) (lf 963864889196724268)) (node (node (lf 1368227) (lf 882787994900283412) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 9224263840848648126502) (lf 44535388921925) (lf 44535388921925)) (lf 16980484285) (lf 6641602564839673528336)) (node (node (lf 11879702699) (lf 945864778902454292) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 1126034055449444402) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3506497) (lf 7231763262812585050120))) (node (node (node (lf 42333143965709) (lf 8707754990291166740488) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622761) (lf 7748398207562563272730) (lf 12416622761) (lf 12416622761)) (lf 1925323) (lf 837759151089598488)) (node (node (lf 1253401) (lf 9224137725765430362124) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 1098986069003108388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136905775538391) (lf 954862087988478004)) (node (node (lf 22542605918217) (lf 1107970178647539732) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480269) (lf 7453367404769078444074) (lf 15906480269) (lf 15906480269)) (lf 3350935) (lf 7896017206044386557996)) (node (node (lf 3288719401) (lf 1126029657402867732) (lf 3288719401) (lf 3288719401)) (node (lf 8120901657) (lf 9076897070334237114436) (lf 8120901657) (lf 8120901657)) (lf 3359055) (lf 675614713312362504))) (node (node (node (lf 1216014783430770703) (lf 8707502790911056789516) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001394393259) (lf 9076680874462378754074) (lf 138001394393259) (lf 138001394393259)) (lf 1135037413930401964) (lf 927831143905607708)) (node (node (lf 120407194820755) (lf 8707754992490189996044) (lf 120407194820755) (lf 120407194820755)) (node (lf 1459212463857270853) (lf 1108000964973576228) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16712114361) (lf 981891933365026870)) (node (node (lf 8633913990596238000266) (lf 891803990382395412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436416017) (lf 9224281857446180896810) (lf 5436416017) (lf 5436416017)) (lf 3391773) (lf 82465788272662)) (node (node (lf 16174686353) (lf 747680004871340054) (lf 16174686353) (lf 16174686353)) (node (lf 120410684874907) (lf 9003074072938827055186) (lf 120410684874907) (lf 120410684874907)) (lf 3490145) (lf 7453178234893030866952)))) (node (node (node (node (lf 172045) (lf 7748380183268449107976) (lf 172045) (lf 172045)) (node (lf 30239992635415) (lf 9076707893861119770646) (lf 30239992635415) (lf 30239992635415)) (lf 8523604055) (lf 3219847)) (node (node (lf 14161240211) (lf 7305604284502109274124) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 891803990382395428) (lf 12685107381) (lf 12685107381)) (lf 1974509) (lf 918826693899681832)) (node (node (lf 86441664369572614550765582) (lf 7305658328797149446158) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 110514207752328) (lf 1125991174495420454) (lf 110514207752328) (lf 110514207752328)) (lf 14020102025499227619436) (lf 981901277938794580)) (node (node (lf 1062946280693907596) (lf 129749620244500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134704470319301) (lf 1126008766681628722) (lf 134704470319301) (lf 134704470319301)) (lf 3162419) (lf 7305541231908302716936))) (node (node (node (lf 9597722763) (lf 1098953083654127624) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220062870) (lf 747682203894595610) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16712081577) (lf 3539327)) (node (node (lf 1252047979033116695) (lf 747674507313201164) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 107756703334436) (lf 4228243487) (lf 4228243487)) (lf 1135043461982863540) (lf 1144008874291871788)) (node (node (lf 1315079681447624741) (lf 1098960780235292692) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59928551661581) (lf 9002956955159259398182) (lf 59928551661581) (lf 59928551661581)) (lf 14093889002893577273406) (lf 6641602571436743295004)) (node (node (lf 105015105904807) (lf 1126008766681628692) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804116066455) (lf 9002902928456405270596) (lf 135804116066455) (lf 135804116066455)) (lf 3227973) (lf 747672307484491784))) (node (node (node (lf 112709673787531) (lf 8707773004689676255240) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622825) (lf 882790193923768346) (lf 16711622825) (lf 16711622825)) (lf 15772246187) (lf 954870333587488792)) (node (node (lf 101715094462601) (lf 1062926485121548300) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548473) (lf 945864778902454308) (lf 1548473) (lf 1548473)) (lf 140204310421719) (lf 981883685752750132)) (node (node (lf 101716168335497) (lf 3355738132) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322848423588720623630) (lf 9076680883258471776298) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 3547567) (lf 9297969755648862617644)) (node (node (lf 3288670225) (lf 7231817313704694988822) (lf 3288670225) (lf 3288670225)) (node (lf 67626341195851) (lf 8707773038774536716358) (lf 67626341195851) (lf 67626341195851)) (lf 3227987) (lf 7305586267904576503816))) (node (node (node (lf 113811198713999) (lf 765688905285664780) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001528610971) (lf 9002902905366661087258) (lf 138001528610971) (lf 138001528610971)) (lf 17114734767) (lf 1080953531236483100)) (node (node (lf 8043618172539877081226) (lf 9224281840953506480140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561924366530) (lf 1126029657402867748) (lf 116561924366530) (lf 116561924366530)) (lf 69827377979451) (lf 954865386523361338)) (node (node (lf 59926672416811) (lf 1098969576328445972) (lf 59926672416811) (lf 59926672416811)) (node (lf 185823237144659) (lf 9224317886243199926314) (lf 185823237144659) (lf 185823237144659)) (lf 3522845) (lf 108860308766756)) (node (node (lf 1482805) (lf 8707610882799672016918) (lf 1482805) (lf 1482805)) (lf 1794261) (lf 3178861) (lf 747672307484622856)))) (node (node (node (node (lf 565269) (lf 9224119709167897591816) (lf 565269) (lf 565269)) (node (lf 65424633159703) (lf 747682203089272858) (lf 65424633159703) (lf 65424633159703)) (lf 12987084340326780502048) (lf 3342715)) (node (node (lf 46731190542357) (lf 9224065668171392303116) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 1098969576328445988) (lf 12685058221) (lf 12685058221)) (lf 16443662547) (lf 783720904101576748)) (node (node (lf 87421510402190) (lf 9076680867865308987406) (lf 87421510402190) (lf 87421510402190)) (node (lf 181424653697099) (lf 8707745999584586399782) (lf 181424653697099) (lf 181424653697099)) (lf 139105067245805) (lf 981902377450422358)) (node (node (lf 26941189349415) (lf 891820483057057812) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232641470535) (lf 1126010965704917042) (lf 52232641470535) (lf 52232641470535)) (lf 3309875) (lf 9076428662987640897544))) (node (node (node (lf 10403045515) (lf 7453367386077380771848) (lf 10403045515) (lf 10403045515)) (node (lf 3825639449) (lf 7748380193164053757978) (lf 3825639449) (lf 3825639449)) (lf 16644964520) (lf 837759150552727568)) (node (node (lf 118209782161559) (lf 9002758782482003574796) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325103) (lf 129749620244516) (lf 12819325103) (lf 12819325103)) (lf 69827109511255) (lf 954858789453594670)) (node (node (lf 3691323431) (lf 765696601867108372) (lf 3691323431) (lf 3691323431)) (node (lf 130305886871749) (lf 882798990016790570) (lf 130305886871749) (lf 130305886871749)) (lf 17114783935) (lf 9371783745845017919518)) (node (node (lf 12819226795) (lf 1107996566926999572) (lf 12819226795) (lf 12819226795)) (node (lf 1108003719927611542) (lf 9002920942854914785348) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162443) (lf 891787497707831304))) (node (node (node (lf 918820095555379338) (lf 8707809033486695284744) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 67624193450035) (lf 1062934181702942746) (lf 67624193450035) (lf 67624193450035)) (lf 68726792233005) (lf 756694358065217564)) (node (node (lf 1269787) (lf 7305793435686459179020) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1126008766681628708) (lf 1614019) (lf 1614019)) (lf 1144050661371822294) (lf 1135006073083625524)) (node (node (lf 828759099802173576) (lf 115454224138260) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893197967) (lf 8707755008982864412714) (lf 13893197967) (lf 13893197967)) (lf 3211543) (lf 7896161326730020814902)) (node (node (lf 11879702697) (lf 882787994900398102) (lf 11879702697) (lf 11879702697)) (node (lf 67626072629275) (lf 9076743949046417866822) (lf 67626072629275) (lf 67626072629275)) (lf 3359063) (lf 9076473698983914684424))) (node (node (node (lf 927837190414786698) (lf 909804095509004300) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1126004373065261210) (lf 9002920919765170602010) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 17114456239) (lf 774708756708950046)) (node (node (lf 10478020867438799962132) (lf 78067741655054) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393167559) (lf 765703199473877030) (lf 118211393167559) (lf 118211393167559)) (lf 1702428837122097210) (lf 1080966176089964602)) (node (node (lf 59926403964941) (lf 882798990016725012) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 9224480015829785559082) (lf 133605361377491) (lf 133605361377491)) (lf 3260709) (lf 137447141163041)) (node (node (lf 64324987412517) (lf 7305676347593705472022) (lf 64324987412517) (lf 64324987412517)) (lf 1745101) (lf 3408241) (lf 891787497707962376))))) (node (node (node (node (node (lf 1335443) (lf 1107960283042971656) (lf 1335443) (lf 1335443)) (node (lf 12617973941) (lf 7305793441184017317910) (lf 12617973941) (lf 12617973941)) (lf 2072733) (lf 3309941)) (node (node (lf 79724190736521) (lf 1125976880844013580) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 9224317877447106904090) (lf 4094124061) (lf 4094124061)) (lf 139653681889454) (lf 878304192522305566)) (node (node (lf 12684861595) (lf 693632410356760590) (lf 12684861595) (lf 12684861595)) (node (lf 99135164195684672269221896) (lf 882796790993535014) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9372081034555501134042) (lf 981896879892283468)) (node (node (lf 97318390292621) (lf 1098971775351734292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1098986069003108402) (lf 1744981) (lf 1744981)) (lf 3260715) (lf 630578715964833800))) (node (node (node (lf 110511187435657) (lf 9002776794681489833992) (lf 110511187435657) (lf 110511187435657)) (node (lf 135802505322663) (lf 909811792090529818) (lf 135802505322663) (lf 135802505322663)) (lf 1990819) (lf 3473789)) (node (node (lf 46732801187861) (lf 891789696731217932) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 891806189405683748) (lf 16980091037) (lf 16980091037)) (lf 68727597867093) (lf 918828892922937388)) (node (node (lf 270365) (lf 747680004065902612) (lf 270365) (lf 270365)) (node (lf 8634058123378647646346) (lf 7748524314949199642662) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980598973) (lf 1144034165206794330)) (node (node (lf 11142112670088899641358) (lf 1107993268392067092) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 65426780905495) (lf 1099008059235991602) (lf 65426780905495) (lf 65426780905495)) (lf 3375425) (lf 639585916293333000))) (node (node (node (lf 13624500363) (lf 9224254817156718952456) (lf 13624500363) (lf 13624500363)) (node (lf 12416639145) (lf 7231889373497756303386) (lf 12416639145) (lf 12416639145)) (lf 15906726091) (lf 774708756306296856)) (node (node (lf 963870386017198226) (lf 7453250294686092181516) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325175) (lf 909834881834975268) (lf 17114325175) (lf 17114325175)) (lf 7986667575) (lf 900818892459933748)) (node (node (lf 1384489) (lf 945840589646282772) (lf 1384489) (lf 1384489)) (node (lf 15906480325) (lf 1098971775351799850) (lf 15906480325) (lf 15906480325)) (lf 1056881) (lf 7527082324569524437036)) (node (node (lf 12819226767) (lf 1126015363751493652) (lf 12819226767) (lf 12819226767)) (node (lf 8120901717) (lf 9224317900536851087428) (lf 8120901717) (lf 8120901717)) (lf 3342667) (lf 1107960283042840584))) (node (node (node (lf 25840603766799) (lf 9076897037348888281096) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949019) (lf 7748515301152875118618) (lf 67623924949019) (lf 67623924949019)) (lf 1135039063399416012) (lf 837759151358033948)) (node (node (lf 1270064576834273307) (lf 9076680866765797359628) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 46734412161093) (lf 1126010965704917028) (lf 46734412161093) (lf 46734412161093)) (lf 13872528070710125068344) (lf 963870386754863158)) (node (node (lf 163831125229611) (lf 765703198936973332) (lf 163831125229611) (lf 163831125229611)) (node (lf 7583965261) (lf 8707773023381373927466) (lf 7583965261) (lf 7583965261)) (lf 3293467) (lf 115454224113684)) (node (node (lf 16174686381) (lf 1107967979624366102) (lf 16174686381) (lf 16174686381)) (node (lf 16846119115) (lf 9224317903835385970762) (lf 16846119115) (lf 16846119115)) (lf 3375457) (lf 693629112761401352)))) (node (node (node (node (lf 172041) (lf 7231871349203642138632) (lf 172041) (lf 172041)) (node (lf 31339772796967) (lf 9076680872263355498518) (lf 31339772796967) (lf 31339772796967)) (lf 8523604059) (lf 3424633)) (node (node (lf 96766755176584) (lf 6125012663782550487052) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094009373) (lf 765703198936973348) (lf 4094009373) (lf 4094009373)) (lf 13577380161132188794928) (lf 774711505823563816)) (node (node (lf 52228882915351) (lf 891790796242845710) (lf 52228882915351) (lf 52228882915351)) (node (lf 110514274869385) (lf 1062940778772709414) (lf 110514274869385) (lf 110514274869385)) (lf 9372076526007534436538) (lf 1144026466477916236)) (node (node (lf 130304812884109) (lf 108856349179924) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135043605) (lf 1062958370958917682) (lf 64327135043605) (lf 64327135043605)) (lf 3359023) (lf 6272523563778688778248))) (node (node (node (lf 109961364504713) (lf 891787497708077064) (lf 109961364504713) (lf 109961364504713)) (node (lf 1107989974287311014) (lf 1107970178647621658) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 581671) (lf 3383707)) (node (node (lf 47830836387863) (lf 1098955282677268492) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 1098971775351734308) (lf 4228341791) (lf 4228341791)) (lf 139104933028083) (lf 981879287706239020)) (node (node (lf 1400995) (lf 891795194289242132) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 7748542329347709157414) (lf 59928551710789) (lf 59928551710789)) (lf 1139548161054703804) (lf 8043618164838932889616)) (node (node (lf 97318524477583) (lf 1062958370958917652) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116164807) (lf 7453376426261984362564) (lf 135804116164807) (lf 135804116164807)) (lf 3522881) (lf 675614712372822024))) (node (node (node (lf 3020136461) (lf 9002902895471056437256) (lf 3020136461) (lf 3020136461)) (node (lf 12416622745) (lf 8707628899397204787226) (lf 12416622745) (lf 12416622745)) (lf 1925291) (lf 878304192119652376)) (node (node (lf 13745439023113) (lf 882782497342373900) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 1107993268392067108) (lf 1564861) (lf 1564861)) (lf 140204444672215) (lf 954870335466537012)) (node (node (lf 10920724719606218129416) (lf 1125984577425457172) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1062962225558880396) (lf 7748515309948968140842) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3449251) (lf 8043591158634331406380)) (node (node (lf 7583703087) (lf 1108019656671526932) (lf 7583703087) (lf 7583703087)) (node (lf 103972048106303450790821912) (lf 9224471022924181962820) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3539279) (lf 6124994647185017716744))) (node (node (node (lf 96216999387275) (lf 693631310173995020) (lf 96216999387275) (lf 96216999387275)) (node (lf 138001394393243) (lf 9224254827052323602458) (lf 138001394393243) (lf 138001394393243)) (lf 17114734827) (lf 954852741669879836)) (node (node (lf 6862900449933387776138) (lf 9002902897670079692812) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747322053) (lf 1126015363751493668) (lf 117111747322053) (lf 117111747322053)) (lf 136905708437688) (lf 1135007172595253302)) (node (node (lf 8633913991695749628042) (lf 909818389160312852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 8707809052178392956970) (lf 7583965201) (lf 7583965201)) (lf 3440925) (lf 84671052791834)) (node (node (lf 168228903354419) (lf 7231871356900223533078) (lf 168228903354419) (lf 168228903354419)) (node (lf 138003407855771) (lf 9076861049233799479378) (lf 138003407855771) (lf 138003407855771)) (lf 3514795) (lf 7748326140072920563720)))) (node (node (node (node (lf 303117) (lf 8707610875103090622472) (lf 303117) (lf 303117)) (node (lf 65424633258023) (lf 9002956946363166375958) (lf 65424633258023) (lf 65424633258023)) (lf 6376054815) (lf 3244411)) (node (node (lf 115459056910483) (lf 7453178237092054122508) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685107373) (lf 909818389160312868) (lf 12685107373) (lf 12685107373)) (lf 16175177905) (lf 954855490918711336)) (node (node (lf 87421577519247) (lf 7453232281387094294542) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663051) (lf 7305793449980110340134) (lf 1663051) (lf 1663051)) (lf 14020102025499227619388) (lf 1080980469741125716)) (node (node (lf 1062952877763674252) (lf 134148203626516) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443416773) (lf 945866977925742642) (lf 16443416773) (lf 16443416773)) (lf 3195187) (lf 7453115184498247565320))) (node (node (node (lf 10403029131) (lf 1107960283043086344) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 7231871359099246788634) (lf 1515577) (lf 1515577)) (lf 16174882985) (lf 734172510832263184)) (node (node (lf 100615582834835) (lf 7231871351402665394188) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341871) (lf 108856349179940) (lf 8523341871) (lf 8523341871)) (lf 1117027414004367540) (lf 810743601377476654)) (node (node (lf 1368103) (lf 1107967979624251412) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 9076743931454231822374) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 14093889002893308837950) (lf 6641602572536254922782)) (node (node (lf 96218744414351) (lf 945866977925742612) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360342726) (lf 9076689904751377694788) (lf 135254360342726) (lf 135254360342726)) (lf 3211591) (lf 765686706262409224))) (node (node (node (lf 95118293082253) (lf 9002920909869565952008) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622809) (lf 891797393312727066) (lf 16711622809) (lf 16711622809)) (lf 1941613) (lf 981874339165716504)) (node (node (lf 10268885128) (lf 1098955282677383180) (lf 10268885128) (lf 10268885128)) (node (lf 1548465) (lf 1062958370958917668) (lf 1548465) (lf 1548465)) (lf 140204310421687) (lf 981891933230809140)) (node (node (lf 12416524455) (lf 107756703219732) (lf 12416524455) (lf 12416524455)) (node (lf 12322848423588720590862) (lf 9224254835848416624682) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3293455) (lf 9371756731943835041836)) (node (node (lf 7583703081) (lf 747680004066017302) (lf 7583703081) (lf 7583703081)) (node (lf 67626072694859) (lf 9002920943954426413126) (lf 67626072694859) (lf 67626072694859)) (lf 3277139) (lf 7748308125674411048968))) (node (node (node (lf 113811198828687) (lf 76969169551372) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001260044443) (lf 9076689881661633511450) (lf 138001260044443) (lf 138001260044443)) (lf 16174932143) (lf 1116982328255512604)) (node (node (lf 1286173) (lf 8707809035685718540300) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 1108019656671526948) (lf 47834058006599) (lf 47834058006599)) (lf 68727731871803) (lf 963872585778118714)) (node (node (lf 33538124898341) (lf 1107976775717404692) (lf 33538124898341) (lf 33538124898341)) (node (lf 185823505580115) (lf 9003074050948594499626) (lf 185823505580115) (lf 185823505580115)) (lf 3359007) (lf 91262820859937)) (node (node (lf 64325255864371) (lf 9076545764274534137878) (lf 64325255864371) (lf 64325255864371)) (lf 1794253) (lf 3244397) (lf 765686706262540296)))) (node (node (node (node (lf 565285) (lf 765686706799460360) (lf 565285) (lf 565285)) (node (lf 93694038668630720082395158) (lf 765696601867190298) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990891) (lf 3375485)) (node (node (lf 3556974613) (lf 747674506507878412) (lf 3556974613) (lf 3556974613)) (node (lf 12685058205) (lf 1107976775717404708) (lf 12685058205) (lf 12685058205)) (lf 16846348531) (lf 810742501865848876)) (node (node (lf 104464276209814) (lf 9002902898769591320590) (lf 104464276209814) (lf 104464276209814)) (node (lf 181425459003467) (lf 9002893904764476096550) (lf 181425459003467) (lf 181425459003467)) (lf 16980599029) (lf 981902379597906006)) (node (node (lf 26941189349391) (lf 909834881834975252) (lf 26941189349391) (lf 26941189349391)) (node (lf 65427317907539) (lf 1062964968028782642) (lf 65427317907539) (lf 65427317907539)) (lf 3326259) (lf 9224002615577585745928))) (node (node (node (lf 11476787339) (lf 7748515291257270468616) (lf 11476787339) (lf 11476787339)) (node (lf 8120639541) (lf 8707610884998695272474) (lf 8120639541) (lf 8120639541)) (lf 16107765928) (lf 918823943845543952)) (node (node (lf 100615985488019) (lf 9076545758776975998988) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325087) (lf 134148203626532) (lf 12819325087) (lf 12819325087)) (lf 8121147479) (lf 981880387217866798)) (node (node (lf 819750800968704162) (lf 84665750994964) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 112713566560397) (lf 891806189405749290) (lf 112713566560397) (lf 112713566560397)) (lf 140204511772862) (lf 6641602578033813061672)) (node (node (lf 11745452175) (lf 1126010965704917012) (lf 11745452175) (lf 11745452175)) (node (lf 5973401685) (lf 9076707919149887209540) (lf 5973401685) (lf 5973401685)) (lf 3195211) (lf 909801896485748744))) (node (node (node (lf 918828891648401546) (lf 9002956938666584981512) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638576050203) (lf 1098962979258777626) (lf 34638576050203) (lf 34638576050203)) (lf 1639378441600868396) (lf 774708756574732316)) (node (node (lf 32437673631771) (lf 7453367388276404027404) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630403) (lf 945866977925742628) (lf 1630403) (lf 1630403)) (lf 1144050661371822262) (lf 1144013272338382900)) (node (node (lf 1400875) (lf 129749620129812) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 9002902914162754109482) (lf 13893165199) (lf 13893165199)) (lf 3408153) (lf 8043744286519220420662)) (node (node (lf 11879702673) (lf 891795194289356822) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844702937114) (lf 9224317901636362715206) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178841) (lf 9224047651573859532808))) (node (node (node (lf 927837191354310794) (lf 945832893064839180) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1126003273486385306) (lf 9224281848650087874586) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 139654084772046) (lf 810737553727979550)) (node (node (lf 10478020867438799962124) (lf 747675606019375118) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 113263121064130) (lf 7231889380094826070054) (lf 113263121064130) (lf 113263121064130)) (lf 1702429936633724986) (lf 1135009371618508858)) (node (node (lf 26941055082509) (lf 891806189405683732) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 891820483057057842) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3309861) (lf 945863679390810145)) (node (node (lf 64324987412501) (lf 7453250300183650320406) (lf 64324987412501) (lf 64324987412501)) (lf 2072789) (lf 3457393) (lf 909801896485879816))))))
set_option maxRecDepth 524288 in
private def p24397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112c287850d0a76335629082da99a709d416d460d8c1a188428b45e98bd21652668c34905e9333e3e6801313b933361d083a513bd332e1318ab6826b04b40a08147026a007c00d899d193a31e44d84cc9841a0512663c605064233161cc8cc386a2181a660c3d905fe0c041a88399197f0c8461b8604997b098c30484c7197118be1ec862e996b07140a04ca786be0bfa2f5c5850b8217ac0b1831d08c2066c65a4c99871a07fc6404c958336058a304c3d90c0a098c2ea8c070b0a08340b3819b028916fe182835105fd132624d851f0a19117e2df85bd0b86171c30485f50bae1534264837902c614c41e8819b08bd320e1318cb8987b00dc61e4c7985ba31b2319c5530c6531de0be833308c530961a8831c8c5f30e430240a1815202842aec1ef0aba02ca311c2df190d184e1ec8263064218460f9860b8b3e171a302c3d906f118065fc83208bf70f4428740fb824e03ea299c2b10a6517de2a18c768be7049c64c4205851608122f8c127192917be0938c2481a70f24069430786ca0c1a2f2c543194d16ee2a28c788927151c24945b1824e320a273c54509cd03fe09380fe81fb049c07e4101824e040229ac5410a690206095808089cb1514272408582560212246c5470919122e2a3848a81a304a406845178a86145a28dc5430a3514562a185148a33150c28c448f8a8e123a2c9c5b10b2515d62d885748b4b17bc2dd459f8b4a167a2b4c5a50ad1159e2f285668b9718042e545918c0216422c6c6010b1910c630884308b7318442dc45e38c46178a2e4c6230b91178631785e08acb17ec2b245eb8c1617da1e7c613079d17a63098604886317cc218441d8be210722f3c5eb0839177e2f4841c8b5b179c20e43cf8bbe0f3a166c5ad059916ae2d582cc99770b745f94111824a0442089c1250225327e1468c9e810704ac04142f185ba0bc2192c2e1064905a6097816885eb0b7417a438185c60e021bfc2e306fd075e2a381d686030b7c18042ff85be0bfa1c1c2e307050e16171838486530b841944141825a0502191c2e106450c9e1708326828704b40a1413f825a04fa0b6c12f02d905be097816e82d704bc0b5456d85ba15b22c0c6110b0132e60f9859b02c932de288850c996b12241a884828b5f0b342d885ae988707cc0b3859b9886166a659c35f0c0d142e01a808700bd117e225850b0a22117c24484808b1f18bc2c74c9b841a07ca61ac12f007e326a2e2c4ff186a1712658c03f00fd32be0fe81348aaf17942ab46198bf61862656c3dd0641090627f8c1b06f1034e093809d0482034a655c1e5011532a60f6808c8923151c2484ca785261462652c0bd1947092406c455b8886121a08ac2e706ca0ce2035c12506c201ac20e855b02290c1e1e282e7060d3286093828701c603f264fc5430956146a64ec1fd0406263a64dc1b702dd020e0ec836f010531fe01b8c7e9933320c649851a992f0b7c18782f0992b0a4c28d80fd192718a42b9c5ef0ae5324624c84288af30b7c21445558aaa15e2647c267180d323613481649917049c069855f01f931de149851718ee1392644c047001518560948614990f024463545618c2215822d1c62f0b45124e0e78492990b01040054c838526040263cc4a918f1156e2bb85e68aa315442ad45778c5e15da30ac0d30abe0402304c6150c1132061ba8c0503dd31d61eb8c748adb0c4c1784205824e08122afc56d0c46157a2ffc5510bfd31fe04a800a98fb00ec0054c7b808a002a63cc28d0a3531de30686218c46188263ac265180d31ce04a803d001531c61eb8376862b002c62482dd062914ce2a084f9083a14cc31685e698df0a6415d82da98db126c2144c6b806e002a601c2dd07ea0fdc17a460f893e30aa2d4c5a905990bce16e82f282bb04b40ae45ed885a269a2d3c26503e50ace15985a68abb300c2ae454f8a9e183a07dcc5101f5154e2a985ed083931a61ee85488b4f08e426282cd184e169c316c62f0c59319e30a855c828b04b40a24c6595de0f645734c6386ee31860748c5f8baa158e305856298bb099c4604c5b8072002a62cc26716791686222846c840b0404102856f0c22168262bc96318ab127c2144c53888a10a2628c573059a154c2d64c4f85ba30aa626c53b0901312e15d827898930b7c0054c4786f2305660a855c988b1594621c5fb0b0d3106195831c987f0c745fdcbfb02c930f616e800a98770ddc61cc31f186f17042ea4c358bca186a619c455085130961498c249863113c2144c2f88a610a2616c2dd085130ae2258428985314e427145378a82106429b4c278a8214da612c543059a04042d48c238c4615b2610c5470922307e16685ff0c0216aa2a4c0e90aca152460ec5c30641306e2ea86178c16185a181c0050605177631785dc8b9b18bc2e6460785be0c0a2ecc3770a971764256854b0c0d160e2c185f58c2617d22c5c1a302cd15362a6858a98330c845fd8166982f0ec40654c158c2a174a2e0c60b0b81304e170833f05e9304607c80e6981f085c1d08c06981b07c4605cc0506ed30262f285d88baf17ec2eb4c0786f207cc602c5d90bca1672601c6150b2d300610b81f28af7184c2bd4bff83fa07c25fec5fb0b352fee2c48bf98bca17125fbc32f063d16ce30985b297eb00d4043807c97e700d400545b78c2a16da2c2c60b0b09075e1b581d70921) (q (ReplayFast.packedGroup 6 0x16cc56a4bc5897632f45e2842b1996129400f8011107e346c68c4bc5997a10ac5e28ccb803e2ec25e2c44b025a0b7c636801f178932f621585b3196f006c4d64c4186560bc2508c1650b3607c23bac4a3000e08d617a83f7070508ce11a82d104650bbe21682ee8bf300744aa45eb80262002177c5eb05de341a2f5c42d05de34040358a9907df0c3450842ef803e10b403585eb0eea0bbc2158b1685df128c0bd844b05de17e42a68165085609645848cb704c628e41f784030a190bbe25182e3089610a4003817b097631042158cb706560c7c23083d109120e0c1778395087e10ec681815b82b613ba65bc56d1a053106251844b02f6171c2a6816508560964584826314720fbc65b832b19f91dd6215842d164d17ae03585eb0eea16245fc842d19e60c3417f835118820bc23bac17b02ca09643ba4a1187220bca3bac4a308960b7c21483e3000e14341ff83828bd710b42dfcb1b0b670c346824153872a0bd209ac157028101ae675813502a61dd4035842b003a04b44ac82df003a158c1c4845f12c1158e1ba85d50ba217042d9831d0b7e0bb2231cc3906f1117e2258c6c80d704d40358a1100d604d467581530eea18bc511844b025a12ec16f8c6d159a158c452817d08be0d4417f8311001a1fea22fc44b0bd617541ba831d187e16f42e382590bea15342318163094e066c664845e8eeb01ac09a832f0eea28462158ac48443055c11081428eeb33ac09a806b065e0ccc45281530976158c51186091569158e1b889570ac6003c68c87fa862b07d40f74153862a0e84035813519d6054c666877507b2332c18f85c317fa131c0f98ab68eeb2b1400c8a25114e00dc0488d17158a004c3fe81590282050c0e1822105b6334c08183eb01e5054e6758315073201ac09a860706020d4418884c702a6184c25fcab500261fe20a9c3990c0e0d4418e85c70a9a0c0418883a5097e054c667877514461d6600987e0869f004c3e6415388ae0c5c0af804902fa0d3c0b1819b0282054c21c81950eb11dd618083110ac62294009878a8ac704b4311431599d604d403583a1065e2b141cc83010c0e0d441d289dd066622941888ab5062a288c2638612862b04b401b809106290e7e1908c3706ed0e6e16982d90362054c118813e80d733ac508806b026a05f465e842b025a34844538ab70c123374512406b99d604d4508817d197a0b7409683a107360e941cf8ccd0eea229c6438ab7144a0f64131806b063e170c2638bfd03e501ae1ec832b05ea0e1c1bb85d50bb6158c2c285c10b3e01ac1904cbd861a33b417f8399197928466878a1119d604d4096842b089631e455b8ad90c12289466e88a7066617ac2ea8375071a256266ec2dd190e277c66e89589a432b6468fc44b18f1343e508830d05fe32f61a882f105e60cac6874a1199d604d40968399074233b42258c79156e2b641cc8ced199a0e8416e812d098e32f4512809118d6229c19985eb0b3207bc0ff8958826b04d42158a1119f5345e0d88d1582a60502508cceb026a284425d8d1702f6007c00880171a2a0b7c0968371089617ac63685d506ea346468f4d1799d604d45088d169a3f210c1c687ba9a3b04140784d1b82b20c440a0814305fe11dc11084ef0881345e197833306e212ec0088d151a2e346618883bb0601345e008801b065e1eea68ac12d1a2a345c0ac8311028602f40194d1785be04b43c98c870fd218244164d1585be181c180835106221e4c64387e9197f0f6465f4d13986e0c82508c3a1142233ee00f8cf69423007c5084cf7803626722abc5570b1128461cc8301062215f600d80110f7504d667581350afa112c5084cdf8432339a508ccfb085605ec00d801119ee0c4c3de457d825a112c63c817b0bd616642ea8017073233b41d083a5098e28440968d190afa32f41bb8011070e20bc2bfc31305e504d6675817b0666344c1958333097610ac09a85891812337c1ba457d85ba345209ac44b19f605ec0b1819b028205141238135015608c429d8481086e33da09ac145041a04b463c82dd026a15fc2be8c0917fa181468b4cfb82f633ea689c12d089631e41cc8ced074a0e8419584c71a26066c0b185890b0e30245fe8a111a320bd41c383769a330b741ec8d149a27112c1cc8ced0656344c1a88483028210dc1784d13898e0e941d08d1306420f640968c7905ba04d42be8bfd1a2f284468acd15190e295c6738a749a2b234467388ee9a2716f42bd8134942328046738a109a230c3417f4d0f863a0e1c2e185d706e9343663380b499d710b46754d0b842e310a684c351021601fa67ec50d07fe0bd2676c30d060133ae6758cfd19da341e2158a9499db33b4683817b089633da683cd0719db10ac6764d07862610ac681c011102133f66758cfd1a063404682c2f307fa0bc2681c30d1a032a4c67fc01d12a133f667a817b089633ee1868cf699f307f44ba4cf785e60bc41c3832b06ea17ac2ea4cf5803e33ce00d896a99d70e846758cf1952a33be00d896c99db007c58b4ceb87320c04188830d19cb3394674c01f0022203a673c1fd03dd33963fa8013152518ce3198534996f05942318259196d338e6048bf919c30f6418f83770656337e1c382f480d7098c0f980e902ce084c0354cd799a6335a66ec2191931336e0a2814102323366123823099a709bc6694cd78936) (ReplayFast.packedGroup 6 0x18762cf861c9ccb20ec00e87bc9cc7004400f883a9cc3006c4d54e5f803626da72ec01b00221efa72dc00f12493966007895a9ca7021c7294e57871e2fb272ac3a3197d394e6b48e099c1200c2728c0d90059393e00f8e4d80362682724c0011c91392e1c4838b136139260438bf500f60b26164811e9203006c480405f80b6101402f4e47801e1e9a177c19702b205040a184d305dd0c061d883009c8b0e6470f4e4383ce07b402f4e41853a064a71fc0f701cd04fe0ab813e9c7b0f6461d4e3b8a2613f271ccc0506e9248621789209c6f089c0e1814499b3051466c81409c6b05640a1422384460b6a719c5390a0d088e1118e3182aa050a17ec1df01190bbe17e82ee9b3700e46cd4e2f8372369a0c6c18f031a0b6a2f4c53109bd12b62f484ac9c5b0f641318c0c9c570f6418f4e29982a02ca713c1b91b4138961fa83fd064d388e1ec8320922310b44884e2186a2065a70bce170c0d092e01c8c291b36092c6c54e1f86220c0270ec01f1c3935860fe8d609c3b007447e4e1b841a0e646144e1983e613fc106853109c5385e23e84e29b3706246cd4e158746323a709c1fd1c23099c1ed8c0c9bc70d64192c3251b2f0fdc19442b3830e06b40b541d98a820aca095c12b03b1347601b8d1c8a67103c29945f39b2e05121e1c2930be508f611e83c29b0f0a446c345f18a8617c2619c12f1865111e2238de284870f341214d7b888635ea05cc249017136666cc8dae9853127c6144d8b893e362a703c4551c0d377e01f8dde9c1f0b2c29f4e0d8596048a705c25701b130ce1708c329c13094c06c4e07808e0c9a6acc2df1ab1381624a843c9b37114c6cd4e0383620512700c22b028912460ed81c8839f073c2484dff876a0c02265c4cb085137f62218c908a9707f42a583749bf700ec1934df7892a10ea60fc5390a1d0dbe2218495090107660ec836f183e37da6fcc35d1ba137de0ec848e9beb111c01d8345064d37ce274843a9adf06e40a04c3189d210f2306c12f1861106e20d8d6e89cf18342734df1889e32426f7c093006705640a18ca3006537b61fb84c89bd737ac4b0838b159937ae1c4838d12ad37a61888cc09bcf06dc0a04de583ca023a6f1c33d064d37860bd81649bbf113c0df816e9bbb08ac6d74ddb853a081a036c06d02cd31866e183db18c13766222849b0a3a14326ebc17d06662fea0ddc12f032a1a9a0d5c1bb03560b6a6eac25902d9374e1c583769ba311341944c1b86ee306c27e4d4788a606fc6a34dcf874a301a6e6c1fb03e1372e27484b49b9303fc697856e9b8f0a4c28b4dc5849a09140a14dc387b60de20cbc31105fd06560ca82d7032d37060ee81e1087936fe0ec836f092136f617182df076d139619685e68487090c2724dbb87b60dda26dc04106b60c92242c6070906121422584da9b73114462a4db7889a0d741924225844a05126dac3a306e916f6165812088c30c742de84608497092c16d42c7858e14fa6d9c2f507ea0c9a4f6c9ed012228d21cfc3d7073d36c6227816a8ad315a42e34daf838a05126d6c56311a536ae1eb8d9e9b3300fc0db844f1b3230d26d4c3a1197d369e0b7829702d536960d481eb0281368e227816c9b4305640a04d9f864230dc1bc4d9d88a606e46a34d9b84da05b26cbc1411b2e05ba6ccc1411b2f05ac15d82471b21365616280c30245364e01c81989b23078c14b82da9b1f0bf426e4d8d837205126c5c53909b9134e2698d029b13024c1d984a107010f0e04d83c301a1361e029845d1b0b03fc6498518817302e406c44db858e136c29f4d8384ae036a6c0c1ed011d35fe1da86069afb06e42244d7b892a120a6bcc3f707fa0e0a6bbc06100ba0794046446b892a11aa6bac1570503088c0a1427f84ca09a449f420b84fe0b3c140420984160b541044d73860a0bea6b8c33f0ad9316e0978c5a9adf0ae429a4d6d893e30ba6b5c17d187d35a6043802e810703fc04185510ae1326e0cd8c9a9acf30241bb4d5786420d446ab86069acb185c2c2816508ba13f26b1c26902cd358610a81ee9abf114c6a34d5d84ca310a2fac3dd04d230622dec5f50b79356e1ec837697f72fec18f4c8f87b6323a2abc04100fd0fb602283ed064d01b62ab806c9ab304b42144c2f825e30ba6abc39906f135562cf8bfe9aa7110c2144d5187420de26a7c12d18a91126224818b007205aa6a6c0bf023d352e30085889a930f5c1bc4d47808609dc0b74d4585ca007c6834c0b981607ba6a1c351063535061eb84629a7f099465c4d3d8592048269dc02b04a6036a69cc1df011d34de0cd8cc89a17098c6854d358c4216a263fc19b041a310a639c2e318fd31361718c72919f047c03f45b58896070c626456386660cbc46742ed85da16d42e0831d06a2158c3034d33871225d2698c013103134be2a784e69a5b0e643034d2b962e00744b64d29801e25b2176c2ed060a0c042b1c3990ac5349e19582f49937326c0a24d2584c6310a691cac51a4300744ac4d1b8336059a683cd070026343e00789569a0f1fec00e87b299fb0564019457d802220ea220c01f0af90bbe23b844080d701ac67e82ee9a07092c2774cfd85c6112c0968cbd894610a25e2c21903e501ae177806b178a01ac65e8ac908562b542f5ccfd0bd60c040ac8143194a00ca67ec3110bd533ae0a08cdd82b217aa65ec06b0856))) (q (ReplayFast.packedGroup 6 0x3dce4a18091125d3dc600e89649edf00744da4b7d88562df27b6c6210a353dae0ff89508b23164408044c7898e130466e81f29ed3126427484b29ecf10b45c94f6589323c5e5fe86191e2e07c27b1c0b11b853c5e78b84fc9ec33d3c00f89589b9f08646e74f5f892a119a7aec44d19213d6e1ec8b6c9eb305646f34bdb87b62f6a7abc42d085e26ca7aac42b12ed3d3e1b88f4e9ea714742334f51885a28727a7c0331d153c860cd8d62887f125421f4cdd8c3a13fa019c01d006510ee1a2846c8067007c7a7801f087600cc6f98a988877007c21d842d00662a645558f2104c6337463f443b806610ec4e24033803a007c0198f4f887638e2763c013100d38e62168962806700740194cdf874a0e2471c8cde985f126c617403380663b1a242ce25097100ce6f9801d090a007c055801300653d3624d8c52890b00742424f4b9812326a7a4c9d701222872658c9e5012228aa242ccb1003e1212658ccb11d8f007c4a84cb19e923b1c7868cb09e93007c7344f478a0e143416082789e8b147425c4cc5819e02ca603c3d904c6184c6628c068877007421d4ed589323b527a0c10d01d13cfe2cf8cc6993716742c48c9a904b2094786881688773d0400380090852007c79f8d450622387c24a843a9e870cc4176403392a200cc3d94f41803e118c221895e9e7f118c4af4f3d87ae099460c4f3b8712384a79cc54d198d2cce1ec8b329e6f07fc7084e4183ca390279ac2690b153ca611580969e4f085410c8b369dab13a479583ff0969385e4e280951299320e0bd8c829be700042f94463803e118a075c35f196a03ac21b82fe88c7007424284629a8716140b88e6e8877133421d4a33803a249a4f5c9eb012228ca2f5c3a51c722f12231c5eb0012001c231801d12aa256c734832f1de62fdc4b085c30aca2ff400c8d4304ce117c4b24d4387b23b546a144639e5217ac004800705ca0074798832f1e6a25544a882ed0712254c793896507ae37cc231820d043237ac4b18399028a126470b4f2780d63c9a79ac01d1e5200042f989509e672a7c24c8a9c9e6300744ad45f38372113c2f94f2f93d202445184f2d84ce07ca795c4e9096d37ce1eb82651a85363e0048007192211c423c84991be613a46c74f29803a3ca4242c31709093ca600e85eb1e52256c7348cc100260c443d94f29803a17ac4ad8955065e085421689630012001c30782e512ca0f5c6a1826512a6113c6488deb05d9350e0f98c070b3a0e645fc8d430c0d3c9e225860f0852126c57b4f15893213a426e4def88a605ba2f5cf151bde17ac54c4f25832e0c440ac814108ee10fa78acf15003a37bc7904f2380261f02790cecb14513c5606e801d1bde004c21687c11c3e3c544e24f1f87ba0c7a019c311006537be00e82e51a0e387c18883af1bde258c21689509e3b0d7c0cb4f0f84ca2912242c0011e36256a075c35f038a12146d740c1818203aa064c0c91c023c3c69e4f1b889a378a78bc5111e2d3c661318267156532f62288cbc9e2f07d425c4f15876a0ebc04b4f13925e024c4d64f1183fe2b62787cd7f019201dc7004f0d84c60f6430483990c0e0d443098d3718313b560738ed503e1326e1318c9a819308ac1da80c91bfd32c600f895a81830d7c0df8cb3018232c2064c1431a760322785c01d12a5365e00787fc81d703ac6cb4f09803625c2783c17b02c53c161d78cb29e070e3c4c14569863e15a40744f019d2e07ca64ac1711929331e1ec85db0b8e331a1f8cc930bc9088e1f88326836b06a40da82229dff006c5124efd810e0172177c2ef1c3d16462c8857081d7377c0df835f01d632c277dc2c303913be60868c629def099c5b14d9780020d7c6ef81bf1de201fa26dc4db06b6365a5fbc3d917ed3bd61c683769de70cbc61c4ef1857e047a777c01b12593bb600d899e9dd73bac04a809313a53bae514809113c53ba6195850a9dcf27740488a229dcb27840488a269dc724b404989a09dc3249c04989709dbf10bc4f54edd8c0a0be41904d0983363422686cd0d03e53b6e1d186049db3098c7378ed78b362ffa76ac23904093b4e56f8095144d3b4613281669d9f26dc04a89449d9b2494049895c9d9702544ae4ec9938202544a44931928a02444984ec7803e254a61cc3d91872356e1c48d5a9d8b10bc54b4ec3803e00644544ec184b2377a755c0191d553afe0ac8cb49d7b07fc0f84ebb84c63ae60be81649d6f006c43b4eb58036264a759ceaf11493ac600b801b10f13abe00b801512ad3ab61018ba68bc3178428c4eab803a21c2754c8a100322a92753cea5003200544d14ea591c600744404e9d87163a72751c38b07122722750c1fb11053a7e0fe81fb130d178630f85e107bd3a761c489869d3706e47004e999446006c4a04e9781d2159c2ce4e4d9c9a2b2274ac01f15753a4e1068dae9d2310bc4a84e8f803a007c4ae4e8d8036263273ece7d13493a2e00f85f899ff007c67f4e89803e00744b04e87885e2a62742c3f106513a0e0fd89849937326c0b34e819932085c5674e7f96ae29bc1318b8a9cfb006c5664e7b885e27ba73cc21503e53436686859698c3099c6304de184c62ffc2cd8de09cef021c0164e75810e016a739c92b012224fa738c17b1cdf098c0b24e6782b2399a736c2631cd7056463fc14318fe0502734c925012224e2733c22b0285) (q (ReplayFast.packedGroup 6 0x2a9a0dbc453036d07860f0838919be17ac56e825908a630d448741e19eb2247a072c0e9015608cc072801f003a0bac18182e5074a0864647842d03c22a5c6038a8e83c30b7c06e80ab12f2126c228842909b604740f0890885cb00744bb801f042a0bfc00f801905c90c0e16f801d003e30bc4b183a50432323c4b242eb815608cc1b883bd15b60e9410c86e90dce323c22f89b483c30434341414386a235ea092c59f1e59039607481430712039400f801d0026078409285eb04c610b44b3412587120bac18185db0b3e04940f9826313110c0e1c48d5b06ea391442c42ff95ca301c55842eb92ee08544c4826303e61674604830285cb22c4113c03b1e3507861c48963074a08642f5837504b2174c63380b5021a10b46ef890881cb050c1c480e9015608cc00f837101560ef456d83a5043217ac1ba875d0ba6319c05a80e507ea1d7a0a1c0e9003a273c2168974824b085454f410f825e3222074c2ff01d2043c09682eb0026050c1ec82e5024a39920a1c2df08bd04960ac8141028630c46ba820d044e078466a812485d7043c096813701d2127c17f8c570032007c00982eb05be314c00582ef100a3bcc3cd803910490bae175812d093e111462980051aea2b646ad85db0b3e1ff40ac8141114e050c0cd820d044e34940f9818d1baa2a9a175cad71de62b62174c1fd1c59043e07482ff003e0074009810f062a0ba46f487f485d3127c10a82e907b20854092851d05be35b41754315862a08544b64315893e0f64092851d135e0ba61978bf71c7a170c1c38bfd062a3caa092cf691b960e1c0fa8c0a821f004c00f80e905fe043c09283d905d2356c2ea85c1064238843fa42eb980e2ab2092c21505be004c00f80191ada04946ad85d30bb6319c2cf81f304c622843fb8e1f06220e6405a80b3021a03346b4890a824b085400f8c07155d043e00f8a95042a007c00c80e905fe2b647798d5b0bb6167c0f9825904c63ddc5538d6d000a05b4453818b15ad03a617f8c57024a0b7c074812d1e1a007c00c800b021e10c4175410f824a0b7c0748c57025a0bfc0058019003e3c3408782eb956600e4459410f85fe0494009801d0976043c66083110f8903a609282ff003e007400983cf01d210c417584310c0a0e6470f87c885d717542e083d905d510c61ec847e879f0bfc092801f07b212ec6ad85d50b82043c175c01306420d440cb8808821f356c2ed859f04ce39e408740e9803a27441ec8267079e0bac71585c30aca2ff42eb80e91ec607ca1e7cbe1191e085454e42e99bd22062092c2ff07b212ec00f84fb026e2b74133810f0bd22b62087c3d904ce0e246ad8c3918362f847088c630ba20ba42a184a9191e049408780ad079e10c427244fb87b200743d489b508ff13ec1c3847e8f532b646ad85db0b3e1ea40f9826716591ea610a8a9488ff099c7c442ff85fe11fc48b87a89653004c3ff491785be204c48b49198346349248bc01f05be004c48b8a9712320e1c1c48ae30a3e3da248cc263042a07cc2ce8c0906ea0e6470f87fe922f35b45544813825a183a3d4c2ff08fe007c569447f88fe11441708c5500063c6a26dc00309b511fe055837108fe13a41dc8d8a89ab0064453447f8a721144170849f18aa30cc001812d1f160e24228801f152a2a9c10a826303e61674604837707a20c9c201850685ff11fc17f801d137d0c960978df085ff0b8422682ff1922000c6f18f6e85ff11347b78359032e0bfc192838909a90c961ac844d064a0c0c2ed87a904c6004c415430386b20ddc1ba83d107320c0c6e847a98b3e07cc10a8013103913560098868864b011c192447f84ce0f6c23f84d50bd31ea427dc4e90932099c1ed8dbb1c2217542ed81f50c2e167c6e581f30a2208342f484fa8f530e1c7c444d589aa1ea4409838b071226ea409c2671b763be42ea85db0b0a167c0f9820d1b5e05146c68d1b12311ea63d483891662085464783991c3e004c42b47a984ce36ec77c85db0b3e07cc10a891706be065c26cc013102513565eb83891c2207fc4d5447f84ce0f6c06e847f05c2113464884991866082c37c83f51f1111fe2268b2906b21ea417fcd5905fe181c26c84d5028610dc23f47a986b2065c2268f830f520e2469682151a6134b61ac8d2d191d1ea61338dbb1df2176c2cf81f3042a004c3d44b299652392c1338dbb1df2176c2cf81f3041a36bc4878f3b123d2ca61338b29042a07cc2ce8c091c9636ea7c5c01f15b12ca654a8f3b16513be613383db1df13e2624c8f2b1ed207d42888f8783e2187630e84fc9f0b04b4642c2e119093586096800a97c30f6c1338dbb0bb6167c0f980b118c52cb65968add1ac22f827c1c04109b5372e24c8dca8b4314742d04f6188562d227a7c42b16d5379e2158ab09b230e845584c57803a3d3c2258f610856007c7a78009000e315a0dbc1b7186a379c0b5827302ae3642111c45104453a162288e849eb33d644274f81885a2f627bfc9f9012229127a7c01d1e9e007c4b24f4f9d16007400f8f4f1efe2564217844f1e1609947c04f7f803a007c7a78f7f04ca25642178f81803a007c4a88c7f98fe05646a24f7f9efe3c2e00f8f0a9eff3d3c00f801d12b210bc2158963000225447178d8d1efb345c7bdcd75044e0b6a7bcca250122277a0e0c227038205127bbc443089e2d727bac42b1311) (ReplayFast.packedGroup 6 0x2ac278827b01e6047c5bc86eb015a1a2a5bcc4f1025a13dc54f89cf029a1a4a1efc40d06c20f7a5b3c12f09e213dc13d86668ccb10041fe8665112f000c097805d1c820182332c6651d491c2e003886b041119961cb820882530ff409486a70802014432f454f880204a41ff83fd0d4e108c001806107ea389410484b11a360e4c26d86650d66116435886af084e108c197831911c21aa41eb854e8ccb3b0c46f454f91d211cc283412982520822176c2ed09cf10bc4534243825e086c0bc8b6706622d4210dcacb06622b8209ec4f104f504a621183ff07fa11b4001840100c20fd4712838703ea001c2528393112e04a41418295099203cc09e821b0e1a1c8c37f805301c6226a10dc12f0a3618a42b98d2d00a61c1c3788a9f09ee084e0bc8b78827b19cc33c866709ee273400a88fa8253225c25884a508460ffc1fe846d080204b41038237049a093c122813d0cf219dc32e86450cca150c148851b03a204a4312862b0b5e153c121821b04262c3a09ec207048a093444b83930962129421183ff07fa11b4001840100c20fd4712838703ea0a3c09e851b0c5215cc69680530e0e139c385413d825a1c3434d86ef00a604f445d48978962346c25283ff07fa000c2008061025e34bc1478d310e1a1ca40298897052a081c1688237049e09e432c80dd079a372244bc3f507fe1c8c1fe870d0726100421180031c4a001c26480f30dfe2994071832f112d34c61fe83ff080234bc147839309621294211800300c20fd4712800708ba1c1c38584e7052a132407986f1153e13dc07181831139139e097820705a208dc1278651079a139c27884f704f61bc2697c67908ba19aa696c12f11e623dc46a88cb1c5a03fa68dc427072e0bd420184b29a33001c2144c1f81e20a6413d482387620e020aac15102aa0b6a402c8350ff220140ff87b28fdb1fb442a88230ffe215c6f08830906b307c41a82030f71307e0fe81fb0f891eae24f844b183d1e1668c87ab00721e1268cc035007e1e3a1c0c38107ea0e12686c529097133f624e83950469311e1718c46950f2a1c1328a5a80db068c0364cdf9bce2a9a66ac3531b5533361c48c3a99872a3c660c42f154d02de71a8cfd016e328a65ec0411bf10c3e02c8de486030c3c1804c25865630922f4c2dd0bd132262228d4e98f712843064c4f8946313a632c3591a21318e1eb831e98c30ebc6764c53892a11a2623c4a318a530d60208db6986734dc2d34c31837236c2617c12f089e30b260dc3af1985302e1e88d9e980f0cac5fd41639a96058a413c49f104d2f866048bf91aad2f7e29783f910d52f6e0f4808e966b09a41328a2096670b3c1034b31858a031c08e4a71966229c45ed8bd29663242c5ef83dd14e5242e1ec83d714f1193e1708c7a87bf0c642ef85e307bd0d5e17b83568c9b1934327800a8f070c641ef478185460642343c6850d0e002a3bfcd2f0c491d9e151890a8ecb1d943bf8767071e1e0a3b2cb310eca0e343c04b3187120e2c3b4429f853e081a597c3870afd21ae1c9886a892717fc2494225871a3cda0dec1c30449030601f80c1001503960de80e494cb2994596cb2d07b20f6c5e04b2d978e0f745dd4a6594de299c1eb8a64963f113c6d28480953f28f45188a2907ae289a51ecc6507ba0f6c56f4a3b999a0e8c56d49cf939e2ce451e83dd165d273e4e783db07ae28ea4e7cb331489262662380b4923f245c58d8b1f071a25aa48bc9171a6625c248bc38f07162cd2485c1e500ae066231ac11f00f1164e2c9863483db07b4045486b893a0e0a415c49507fe119a413c44b1c6520961c586aa8f530afc13d475f841609ec15f80f08ebb0a5410346e7825a2a3c341c01b12cd17ae1c48f02882b065c3fb41d9882a0762095c547025506de01f81b68bd304b464845d185c232f227dc2e11b7113967448e7c8787150c1e144db80323aba25bc12d18e511fe2278e2e856700e41594223808a088a218c0451d090c0e2168ada83c30b7c5f941ad8346310a087c2e1021d03960d682da819b03941d181e10032007c0098303019a10c21e7c3531ca9033618180cc862b10ac5724303862a004c00f801903c203941d18c57060610ac40343158026007c00c81e101ca0e8c18a83cf086310c43ff86090fed10c63ff878b1db617542e08bf71afa200a1e7c315019b007c00c81e101ca0e8c0ac81411c6a066c1068d6f019a3b6c6928aa8819b174c2ed8c670b3e02d405981f3019a098c01688a1010e0434485431598ae03941d181e10032007c1818f8505c204b46dc8013003e03941d18315021a318440443158026007c3d343039f0a0b840968e3500160834023803b114221ac131810d1a190bfe215881a85d710ac54f42e584c607c42cc85851cdd078607280e9885e33fa072c0ab18ae0dc407480e5025a006400f801303c20b7c0058d19100e0b943c5803b06060bfa172c0390f150786009801d003e03940748adb074a08646478add03c2126c17582e50f790bae71387fc83c3078456c82eb154d07861d28219191e078408680b518ce174c725837486070e9410c8c8f05be04b41818f0d08be216a181c3a50432323c22f882a85ff08641d282ff071232642f582630f6d0bfe4138f0d10ad0b960558159028238d416182311b8a13b425b83870bd6007c17242eb8712098c2f542e584c6)))) (q (q (ReplayFast.packedGroup 6 0xfdc0948099048602c437a871501c613dc10342438006001c14f804f07ee04a40798051084e35e409786670ce613dc1038243069a0d0c54f82ab1eb62dd2155c26302f62eaa121c12f0555081e0018007053e013c1fb812901e601442a7834d113902c60288291009e0fdc213824f01320824259825104860ab410382cf075213dc27a868b0e4a0abc06f853f01fe133c268856b0e3a1bac2bb8417016204421d4c427049e026410484b304a2090c1568207059e0144148829f009e0fdc09486f90d0a13cc20880e10e0203fc29f856b0976133c26885dd0dee1b841b980b1077e0eaa183ca4b07ae2932156c243009e0fdc127809904120c1c27b84f5055a1c92183c29f009e0fdc094824f0132082437c84f30e020ab67b48e0e850f04bc0c08c5c848701441488003000e0a7c02783f7025203cc2138d79049e026410484b304a21294068812f1b8e187c31485dd0ae603fc080809d040e0b3c12186f90cae037c06d868b02420a1c155c1f511990a1e0018e748487001c096800301c6038432686871c1602ec05586f708160dcc1df83a9085e2ce2028c04f07ee0a7c10484a5049e0344359865f0d5e0a4c121805102521a8c07184f701fe09766498dc68253001c001812f0251090e127804f084e026410484b304a2108c107c75d1bd901460038003025e01443518129852a1d7a028c6af0cbe001c001825901c613dc07980171461013e14f80d1009e197c028812882c32e141988b9882530344127804f0d660a7c32f829302521a8c04c86ab0d4e108c236800300c2102417a8427041212cc12884a502c213c42848dc70c4a18a42dc857301fe040406f865b013a19f422c86470d62382c06d80bb086611cc01086ad0d4a1aa417b830682c30a4c332816103ea03741f480ff0ae618a428b82651b5907d60c088db04c622720c0c26904ca224a0b0c12f0e522332027c12908460344127846d00060a7c030809908120bd402786790e1a1bfc029816103da0fa41f381810e1609a439441ed825e06940bd88c3065e231a0d2c8a5065e22a20c0c12f053a22320b0c6650cb60fac328404f8252108c068824f08da000c14f8061048619ac37881610302013c332418182c204a412186f1053e19ac0fa8099049e0824252800301a20184211846d08120f4420d82910a86109c2598007025e116c3848181049a060c0be863f15462acc0f68267143e13a407781190a7d0606378870b112e1bc4385825d0cd6049c0038003025e1b9c45088c10302099c14e80ff01de15cc70782cd09a2083c37141618252090c378829f0cd607d404c824f0412129400180d100c2108c236840907a2106c1488427096613c41f58dc70c3e18a42c78573055a116c384841501fe040406f82870d1202e42de86e300ca10d423a82ab0d2a1aec0e8816103491056097824d030605f431f86e71b0210bc0108aa708e61052156c65101be1a242de80650cb6093431f80710d7605840e582ad0349196e09788d504c6232a121c42301a2093c2368003053e018404c840905ea07d4097845d0cb60f8c1f383eb0486226c46a88cb04c6293a32dc209094a11740fa8099049e0a7c00180d100c2108c236840907a204a420d853105ea1c3c32d866700a6235466e81f08cb704bc332824307d2194413382691689106e14884270846142420d810b0cb6117428d86290ae61c3c47d867b0e02014c33248fb88ba0a4427a866700a603fc46a8e9703e11c3e10988fb00a6199a32dc12f0de21c3c27a82130e16060c0be8ab2842704bc332821315e9106e003800301de106c33586f10e1e1a2427a80df0a9d106e148845d0a36187c314862d0ae629c433d865b0cce13d420d4a7180a6199408080a50de904a614a824f0132109c0948208949f04b432888d5117623cc47b842f03e23cfc476429f884e093c04c82090966094414f489782f609944514729825e230c460832f04ce231c1f4889084bb04bc130825d11811c2e09788b302f62332028c0510d4d199609788fb11aa09944654651825e0a74515464581c614541c485b087e31c6c37a8ca109ee0fc230ac42f14e116c60978a871499153e0978a8b146205ec5294515825e038c5468a5104ca297a258ca7d15060f5c546424f84120fe42018099080e0a8406885290a3e093c103429d853a060c0bc8a4e853b226c0bd8890849f000c0308423064e0bd42138007070604bc168824f04f603cc14e86af0cae1c543838673013a014c43e8881079b0cbc43c429d85ea299400f8a9e850f1c1404e8650849b012c02686a681a304bc104824d0806101c29480d0849b0a7404c8427025312cc1288206815b108c09780ad03290266211812f07fa0ffc04c80490252065414e80ad88ce079c0c84099850e0fd4385840107fe0ff421180031c4a1994104846d08ce12942588ddb053a0b4411b824d049e091404c86730cf2191433b8b67079a1dfc28a4099894a153c2d88729013202b22d8c4a501320f0a2a7c007000604bc32b86590526146c314857301fe037407182790c990a1e20083fd025e115c2a780d1912e0652056c127084e108c0978545079a02b438687230d36034427885070a1a09e406e83df08e61c42068c723000e04b4001812f04f603cc37f8a9f139e0a1c0a68614815b001c001812f052616c430a856f0ae6158431480d10bca) (q (ReplayFast.packedGroup 6 0x13c0a4814b0402083c36e80a70e35083e093804f025a150c149851b0c3e189c31585dd0bfe16bc154820f03f6084436686c3013a192465282490172328c21786d1045e19fc0558417077e12ec1d6420f884e12e45d38495091a1b640538716840305340278007084e12e421186630cde07ec41a8ba70afe2e1c1c58ba11af23d7a094c04f084e12e4058812d000604bc3b489c9132e1dac0288149029605343e281290cc619e4337813103f2327c32f862b0b5e0aa40d0825b0cc2199c24881db052e06441a68efc8253013c21384b9029a1f142bf89a5029605243b5899713921da409781290dba1c6c09881f90d66080407e856f0ae6158416680d3055208440d0825b0cb21bbc36086ff0492076c14b818d0321080609780dd04c61bfc14b827918960af437781390d8104a600c83c281a30c446ff4051825e1a6c32e805107860374131804902f21a4c347829704f20b4c0c840b1809e0344348869b0cba02c434b80a70956093a058c04f01a21a4434d828d0cba04b400184231c4a0ff41fa86950d3202c428d86290ae604a40fd8b1116160e5c1c98b07161a0cc41ec80fe8253013c0688691016204b4094805081630fd41fe8007025a000c101820f03fa084c51a80b10485073614b80f281a3013c06881cd04061b74331829107ea0a3c36a80dd002a038c10086c485231294027812d0d9a129c04e86db0c92382c6c1825709de15fc6c4891e851f013c36e8427000e04b4001842307fa0fd436a828f05220fd41fe804f0cc6001c001812f052e02b4024820101e2081c3d4428f825a000c211806108da1a7c0bc88ba840f013c36486dd052613c41378d870bca1a7c31480ad0ae6012407f41cd81a2013c2138007025a000c21181cd051e0ff41fa829d03f62c4451a8b0f096a03cc078846d08ce0a5c15f81e7040d0a760278427000e04b400184230dba198c36a82930a3618a42b980ff009205e434f80ad052e0a4628686c501e613dc522428f809e109c003812d09722cec5208b1103f61b3410f8d79068e247a10fc04f084e12e409682f508120f9448f41cd81a2013c213812d025e03740e681fb04c6198c36280f90416080425c86cd167622f41a68cd108120f8c48f4201825e082c213812d0006108c1fe83f50a0e0b0413c829700c211b445d41cd809e109c0968003084604bc3bc8b11161e1ddc25c84b5072638941fe83f5161a2c2c236846707b2079c33987230daa0a2c07c82010136146c45a86570c3e18ac02e8e0b1b06095c2d180ab010e063415485af043e07343758efb0d7d0346027812d01a2083c1278129825225a2127c427025a12e44ba4129841e04a4096800308460e1c71283fd08da05c44ba896f072625c473783d91ace1622107c12d12e604b4211824f08da25a40b8804f04c607f410786c500920262068c04f084e001c0968003084604bc06882130486065412780ad052e0a3c1fa850d01e6291451a826503fa1b12147c4a5009e04b417a8409127625a44b583e503fa245c366424f894a013c2138007025a0ff46bc8347123e25a40fe86cc8487013c0968423048605e434f86b303fa12ac58786ab07fa11b2121c12d10e5084e0968973009204b4001834d00c205c44b4820f809e07f436e8663052604042b986290bca099476b816481a3000c211812901a20d34030818f041e390c233420f809e109c003812d000625d449d84b9096a0fd407880f3057e081e27682da825304b44b940d1809e109c003812d0006108c4ba893b09720ff41fa846d016303cc04cc2970159014634d85f10cb9013e04c8427049e08242598251009e108c107804f07ee0a7c09780b1040e084c06884f70ce60144133826901f225ea028c04f07ee0264103821301a213dc38a829f0ce602c40018007025203cc02884271af20824252812f0b6205fc22b83470be20e2c5238179144505fe024812f05210346109829f009e0fdc02881290162081c068817f0092000c00380f3084e35e409786f90cce012c31e8243051e0d04148c651053a05f450f428f825e2a7c0bc830684871be4003800308460f741ed80f901c21a1c2de8073065226da109c29f009e0fdc02881290162081c068817f0006001c07984271af2108c121828f0df2199c02580f901c218f434385bd042601cc0bc8329153d0a3e0288003000e0a7c02783f7025203cc0588243025e0a3c00b8ab282ff000c00380f30cf61c9438080e309ee090a068c207053e013c1fb812901a213d427986f881a3014410382910a8602c40018007053e013c1fb812901e6109c6bc824f0132082425280d10a2e187c315862d048605fc37c866701f2084c0be8179153e0d0457a4213825e262a0bfc049084e12cc211812f05620a3c373877b156605fc0c182ab0b5e084c0a58469086a1a62155c2b1081e14d2147c17904c62b0a121c12f0485081e0588003000e0a7c02783f7025203cc028824f025e19e437f872301c6081c39584f90487294c0bc8a30840f093c04c871b009e0fdc3918003000e0a7c09480f3084e35e437f867901c616c41b98721041212cc12884cf166614fa058c003000e0a7c02783f7025203cc02884271af2093c04c8209096602c433c871b0dfe1c8c14780e301fe16c4103856b07a60dcc27c85770e421cac26783bb0a7e383c05582a902221a32058c29f009e) (ReplayFast.packedGroup 6 0x12d428d83f504aa189c040850d0a0e0b0416d81dd09261982040c3f50846000c7128007027603cc09e80b080e3013c3318427000e000c21183f907fe100c1c183270ce619bc17a825f00e2093c295813b01e6299405881fb07162e7a038c3ff08060bd400383f90ce6108c0018327084e0e0c296813b01e6007c5324051809e109c003812d0006108c097805107f20ffc2018383064e0bd403686630cde1974335867304be04c411d865f054a04ec0798667139e0a140a48071040219d42a3812b010218dc2ff81e50b56064c294876484030a9409784650297079c0c9408186ce123a038c25b040101b61ff840305ea013c003842707f20e0c001812f02961b3436a806d05a60b5c16c80810a3e148c03882790a0603c436f8261013a192406c80b901761b0c36884e3098a0dcc5f7426193463a8c4e0407187f2013c36a83ff0d9a100c17a8007000603cc36280e300e102061fc804f0daa0ffc366840305ea001c2118003064e109c1c1813b01e61b1453280e30101052e1fc825f02960a6c09d414b800e097c1fc800301e6052a12fc51f0a46093e12781fb1d59093e4ca81fd1391052e1ff840305ea108c00183f9064e109c0038383029614a4103824304fe084c37a86f9096225041c489468487266c0fe89d0842709fc37c83dd07b626da103c1fb0406029c5cd8bad14be0f7438a414b816207ec0538bab14ba04a613486f4816325244dc89cd07ba09fc37c406d87fe100c17a804f000e108c00183f9064e109c1c186cd0daa01b407986c501c601c45328081950e19141c58529129101c628f8523151229a41c7894880db013c1ff86cd000e109c1fc83830806000c097829b0276147c291819300c21a7c0bc888111f20e3447b4051809e001c0018423025e02c40948e2507fa0fd4038825900a21b7433186910d921b5414981270292052c0a68207041604ec06e80f1052e042c23680610d3e05e447980ff063215c403686cb0aa2020443680730c75081e02786dd0a86109c21184f10a0e1464313862b0bfe16bc0d086b708ea123436c409984f20374103405180e204a41fa83fd0846000c71280b100a205240a58131013211b4359865f0d4e1abc09382130d5e1acc2138423025e1ad428384f304162eac06e81fb03fa17c2109c28d0a86084c358847508e61a7435481a3034210341b083190b5e173c1aa4213851a0d9c2468c210bfa0684310869d0a3611f40fe86a906322e6204cc003025e0a5c056805d03ca064c2118f5e80a3109c211812f0d3619741468051013203ec14b813b09e2141c28c82c10c5209e42b980dd01fd04ee0038003025e1d7a07dc003084611b403088d4813301240bc80990d1d01c609483f50162013c21380070006108c28680f300e21a4434d865d0d261a6407184f714c201460fd81fd00a101c6001800707ea03cc21184270a1a0ff40278149029601c4236806101f604c4359865f0d461abc12f80e309ee07ec53040fb8d8a1a7c0bc866480e3052c0a483f5009e084c03886dd0cc61b14149824f04b6090a038c21307fa0fd40a4814b01f6000c00380f304be1bfc33386f90de20a3413081fd127e199c003800301c21a1c090807102761ae2038c003084604bc038805d1ebe0652130c1270a86001c001851b078617c43158049009a03842d7863d0d0e068465580710d71097e001800707ea03cc21184270a1a0a14121826304ca253a121c003000e03cc21184270a1a08041218543049e19cc27b85190efa34d2127c543024e16a43108c230bca09a407e42438cf21c8c09380e319421dbc628421387fa0fd40a4814b01f6000c00380f30846109c2868e25009e084c36e86790dfe1c8c0fd820301c62964530851507ae0e4c52d421382960524001800707ea03cc1fe804f0a8604f4093829304261b1436a80e309ee1794530862b04b616ba109c54302960524096812f03f6080c28d861f0c4e18ac2e685ff0b5e068410086f90de21ae42488065091a1bf423b86f3081a0d8418c83548403097c1308a60827b000c00383f501e6108c712804f0cc6199c33981fb040613dc5ce8a61175a0f641c98ba481f7108c213850d009e0aa416780ad009203ec09e85430402198c3338673051a07ec10184f70efa34d428d42018a86013c09382930b521884611851b0bca03fc10182690d8904f6001800701e6013c36e86790dfe1c8c14581fb024e038c3b78c5101fd03ee001800701e6108c213850d009e04f436e86790dfe1c8c14580e301f61dcc132876e827b000c00380f3009e150c2f786630cce19cc14684f70a3218ac2d7877d04c61dc2094c0b1009e108c094801b04021c6c33786970d9a05240a5813103fa1aac4ca813d07e21c541fb8f5e827b049c1498543025e0a5c09c80dd01fa15cc31482cd0bca0aa409e4139825e312c13c86e5057a04e435e4201803604a40278007084e04bc1008995041e26341c4899307060f941f1820b133609fc37f84ab0d89083e1a382f48403006c094804f084e12e40588003084604bc0fe86dd0cc61a442a18293094e05240a5814d0db6080436184d31a06134436886df077e083c06e82630d8a312c105850707ee300c14b846d00c23a9a107c127009e03f464585730c920b3405c82b90cfd08060a581490422005c2f741298162013c09482010d22197405386968403))) (q (q (ReplayFast.packedGroup 6 0x304c1038327170e2eb41f083e9174204ac1c581288323013c213842308020fec25c8dfb173505860ae820300a2115c02784270006108c097816109720e5c2428b411702234c0bd83350375058602884570006108c0978b471736235c0bd8e2503760bd419a8b8682bb013c213815d0972014422b812f12f6265c0bd816109561aac0ca8cd10321081e0018423068608061f3832682c3013c21384b9132e115c003812f0e361acc0ca8cd1131a0e244c98d7907061c341f0832f132105760ae81610323007c4c64161872e265a0aec3fd094a0044402801f0ada26320a4c05d022b07940c9405182920fd420083ff07fa108c0018e25070e014402b812f009e109c003811508ce11b40f3815d03f607f474f8981096a0e5c1c9897d13060584056804903220f641eb893d131603cc2768cd2832319cc1e1872282c3001c001812f052e063c0798875127a0cc471e415d82920ffc0288057009e04bc4bd8203168e04bc373842d1b962d220a4c05100ae04bc08a813d1d3e2d1c101897a827b013c2138d0c822b04bc7418b4480af013c08a86cd084e001c097813d00ae12e4294851f080614ac4c28bdf05ea2dbc1c58b50827b013c08a86cd084e001c097813d070608d41f183e504161b140a4838f127a262c133897a829304bc59e8b5704ce291a09ec04f022a1b340978131041e2dbc1c68984826317ac5a7838d12f904560278003084604bc1fe83ff08020fd4364866300da026434f846d00c2014c465406d8daa198c36e8427000e000c211812f0d8a143407980e309ee294a02bc427000e04bc5bb805716e235e40408383080201b2040c12f168e013c1f183e504162dec52882670d8901b60278663084e001c001842307fe0fd423686d501321b1428680f30a29015e0978b77009e109c001842300ae38941fe83ff08020fd45b4846d0cc61b541eb80990a1a2dea02bc04f025e1b341078e9d16a501460278427000e000c211812f00a203dc200840507f6101c25c82f507060c9c036846708da079c0b887810092015c08280810d9a1b5408a8131027a0e2c4dd83d9129504f65de83d914d504c65d082e5150504560288405009e03dc20083fb080e109c25c842300da11b40b8812f08ce079c3c0804900ae041404086c90c760da417a812d000e0e0c366891f0dba129c36d84350d2205240a680850ab2172408a84330d8d02062118003064e109c003838305ea020410181fd132626344c8893f07b20e2438a40818846000c1938427000e0e0c07d812b01022e840fd89c281030f64040412b929607ec52f40fb937607ec5cd40818e461c543838643051a146c1b486270b960ce41c58997129639bc13180718b12159c073406d80a2109c200804f080e12e41278051080a0fec2138401000e0e0c17a804f080e12e4366806d04c23a8c72b406d97862f241c689a280a3013c001812f00a201c4036808101f604c4366816103c606540c98cd105aa0a5c0ae812b07ee1b2402e813d00521924363809d05ce268a0b0c04f010204c43668007084e01c403684b901f61b74028869f02f205846bc819117da23e44e4838b19a22f220c8c6cd094e1b6c21c82f304c20e3c1c68bc282c3000c17a806111c623e41c78880826303ec038806d009e020436e82930006108c71283fd07ea1b2436a812b01321a7c030817902e623cc18c86cb026215c42b985ff0c5217941eb84f311ee1b7c1c888e308e60cb424786d88263006c080412b8daa1b7421380070006108c362850d01e6038c27b8a8a81f70204038806d084603ec1fe83f508da04ac04cc427084604bc14b813b0a0e0b0404c412b809e0204038806d01f60fd436a86dd05261b1407184f70a3218a42b9801b01f903ee038806d009e02040288427084612e410786cd025604c407d8f5f009e109c0038d7907ee0d040584131809e1b3436e842300920d34233813d086a04c2095c04f01021b34038806d0dba014421184690d3e04ac21a81790263192436d809d094e0f0a07dc12f03c603ea095c04f0102014469d86c704a6036c012863b06da0084366807100da1b74149842308d21a7c21a817902e61b6c04284a71eda156207dc297032102c636a8427000e000c21186c50a1a03cc3228a64810301c40368051009e109c0038003084604bc04080b108ce11a41fe83f7069a0d040f1819109720a5c098850d01e6081a058c007009e01c403680510006108c097812b049e38941fe83f5072e03ec03081e303260a5c26480f3003602c207dc0fb03f6268c4dc888102f20cc40dd413d84a6000c030805d03c600940ae4131884e001c0018423025e119c23483fd1af20fdc1a6834103c6064414b850d01e6090c13f82130dfe1bd437c84ab096103ee46a817902c206ea040c07100da01440278427086a12d424a824e80e301440278663010201c433c8435086e19dc33483cb047e16ec254877e8103013c3318051084e001c0018423025e01c433c808108ce11a41fe8d7907ee0d041a681e3097219bc339819109560a5c28680f30cce12c427b826317590206027866300e219e4146867500a2000c211812b1c4a0ff41fa866b010219cc1b382d705aa05742b6848b0bfa188428c851b09ee07f43338161052e03ea095c4270972093a040c6750cd60d9c027866300e219e41468051084e108c12784a50972) (ReplayFast.packedGroup 6 0x13c09680b900961b0c11b82570db6129c1e385f7153a085c55f415d92be05f4438404b80a2013c06c80db0176009c368863b06e6012c455414d809e001c366842709721b74028812f041605341c18409027604c416a834702ba259457c838d15dd057602786630d9a01440ae8649013a2584289895e82bb15fc06d414d80a2300c1f281308203013c07d86cd084e12e402886c50202300c09883e307ca052659a8128826337ac5648aeb071e2572094c12f15863c645184101809e1b1433186dd00a2109c003800308461b54079850d01c613dc51840fb80a2013c21380070006108c1fa840101321b140c880f30a1a098c1328a308133013c200866307fa0fd436e842301f6115c04c846c81f7013c200866307fa1b24028800301621a7c030845d00a622b2058c003025e065414b81488103109c0038003084603cc2868a9e80a3013c2138007025a000c211812f00a2115c09480fb020202040bd869f032a02c41fa83fd0802389436a86c900ba07940c982970d8a03cc286826304ca29fc522832f14de0bc41c8830d0c2902c6097805108ae03ec0278101010205ec34f819500921b742138007025a12e43668cd102621b241fb8d79080a01641a1891f0cc618ec14980b1052e064c16981db03ce09e435b86d901ba068c0414131825e014422b80fb009e0404040817b0d3e065466886cd00921b74094812d0656116436c81e703260a0c15182970cc61b14131826501fe15bc2b985b90c52371c25386db086a10cc34886c705ce0f141b2830b029a087c51b410181f6014422b804f0006108c097840307f20ffc08a86c9064e0bd40ca869f030607b2040c12f0dce03ec0288457009e109c00386dd01021b246bc83fd09721b3408084a702621b6c1a482f308720654348869f029a060c2bf878e8203006c4c34081809e03ec36e805108ae109c097845908ba1b6434f81e703260a8c14b806d07ea300c25c86cd02023a7417386c708661b6c253808116e104065a9851302620f8c5ab40fb820203ec09481fb009e109c0978e9f09720e5c095c01f12f9040608080fb025207ec0288457025e100c08a823f10e9040607d812903f6000c211812f0202100c1fc83271301040607d812903f6013c2138003084604bc0958e25020104ae0978980820312e474f40fb825207ec0fe804f084e03ec20183fd097204044dd833b09c9040609481fb084e001c07d8d790806013c1fe84b903fa10144e183f700a205ec0fc8457025e04041a481950d66197c35783d907ae097407e410183fa139207dc05102f604a40fd81fd08ae013c2138101022a03ec0ae82f509722694197820707a22fec131826502560fac121420780a204a40fe842708ae045402784b905ea07ec4d2832f000e10241c18707020a270c1ec812a82bb03ec0288457020204542138003084604bc1fa840100c201740f28193052e143400f8003000e10041fa80f3062e04a40fd815d072e0e4c4d4821312810576001800708020fd40798317025207ec0fe815d07222744109812a82bb2f3c11a8a6a81f7014422b8101022a04a40fd81fd084e000c211812f02ba0fd42008e2500c201740f28193052e143407d8003000e10041fa80f3084638941c98945042626fa0aec05108ae040408a812903fa013c21382f509721392080c05102f604a40fd81fd08ae013c213812f032a06ec10386b308b21ac4080815d05ea12e44418335134905760978457032a100432f8423000638940dd887d049a18e46c0856d02b90406097805108ae06540bd81bb025207ec10386b308b21ac40fc81fd009e08fc197825307ea1004357865f0632040435485730c52371c27984730d69094e21382f509722392103c0510006108c1fc83ff064e0bd40ae823f0799057643e8335133d04a602884570006108c097815d040e04a420183f907fe101c08a8327032a2d044c8817b02c1081e0ae805108ae013c213812f040e100c1fe825f09721b340bd869f032a0d0c1a48b8113220e3c5cd420782ba014422b804f0006108c097820707f204541938195168205ec34f4207809e1b240ae805108ae109c09786dd08b2117436c869f03ce06540c982a3052e06441fa8c0309721b3400d8991131a265c10383e10a260e245d2415d80a2115c027812f02ba096c12f86c904a60ccc34f88c108ba045436e425f809e109c003812f1af2100c1fe8b4309721b345a3838d12f5096e0ae805108ae013c211812f02f61a7c129832b07ee100c202819104b20a5c61f819306a2076c0f3848284a704bc22b8195009e109c3648115065e1b7422c86d903ce064c151829703220fd460184b90d9a26345c3838d0a262e0c1f18b8a83231b1433186dd084e001c00184230daa03cc28680e309ee29820aec05108ae04bc0c8815d047e23040bd81bb0ac60bd41cb88d7049f080c43b423f88ae060c19981ba82bb06440288457022a057211ac3dd04690456001812f080e018402e82a502290646201815d803605720b0c6ab014e197a094c15d0406014422b804f084e001c097812907fa35e425c8ba1168e2e6c0bd833b06862e1c0ca882482530574101805108ae013c21380070006108c09781610322017403081e503260a5c09484b9072612141fa8b97168214340798b9d14b20f6c11ac2690df104a61018003084604bc5a38b9b1c4a)) (q (ReplayFast.packedGroup 6 0x22b410d8397013101b6211802307fe0ff4027805708da000c20080611c4a0fd40288427025e0204041806d15522ab455783330a2606ec559845b0a0e1054384406d81060204211802307fe0ff4027805708da012c028806d157a026657881ff12bd01b602780570846000c0118e2507fa012c028817d0d4e0ccc0364083804602041cb84da8103108c01183ff07fa013c02b846d000610040308e25070e0144096889f115222b402c88a5034a0204457839305da22aa040c0510006008c1fe8401009e015c030812f1142108c1ff846d115a389402c81a5037605d4451812d113e096402581ff03ee17bc0d0821118850166001802307fa1004027805700c201441cb8108809f008c1ff83f500a2109c211812f0a1a013c02c8081010608d41ee8aa31e321be2041c00700460fd443584230006389404c4081800e008c1fa804f10d6109c21183ff0a1a012c0288ac312ca07fc57c4059800e008c1fa804f10d6000c20080f3009601445108a2d03fe24e202bc423004610041ff83fd07ea012c213812f01620a5c09d845708ce02b4278850700920b0413c80dd00ae11cc02c866d0cf219ac18c840d051a178202cc05700460ffc1fe804b051603fc2b885730b9618a42f2870d0e220c641b0833680af008c20083ff07ea012c3918673051a3612027c4230006008c712840107fe0fd40288427000e04bc079850d01021be40a481291546099c50f402380a2109c0038003084604bc011840307f2101c17a83270706013c098871500ae1aac15280590a4604540ca4059800e000c07040578046100c02882f5000e101c21383f90706013c09887050cde000c0b8805300c20422027c427000e008c1fc83830846000c201832705ea101c028812f0a3e04f42958115027606540798a9f0ce61c1c35786f900a607b432882870e1d008e0258051009e109c09784b90172008c4b080590106058402b813119a2083c0ca40578096013c00380b9084e12e4028802312c201640538057025e0e0c1f283e304160524333408380b2008c0278007084e12e4028842302e2020c578846d041e35e409840838096013c00380b9084e12e4028802312c20164053805702fa34bc4578d7919a204c202cc04b009e02e421384b900a2008c4b080a30cdd008e02780b9084e12e40258051029a04040248cd102621c6c337828d0272102407d8343010205fc06e80ff0ae2163402c813b052e1aac011871708b6074c0c24023884e013c25c8051029a02e40808cd10262012c38d84a90e3204e407d84090686020402c813b05aa0a5c355828d0cde01240bf80dd01fe15bc2c0843508661a5c381823b03a2053c010802301b6194a02cc04b00a2053402780b9084e12e40808cd102621c6c146866f009205fc06e80ff0ae618a409c80fb08120d0c040834d02ba12a438c81270a86015c21184f10a0e09bc28c80590e2e10d434b823b01061aac0ba82cd08ea068435e4083825e052a02cc049025e116c3558059032619040ed808303461af20bfc051029a02e4025813901f6040420483430102013c21384b919a204c438d84a90e32108c0978a9f0a0e0b0413c82d5104e13ba09cc04f017201440a68427097204046688131009619bc02b81390dea06440bf81ff04c624e20c8c051029a013c21384b90202334409881390dea0fdc382805700960fac1f48191033a07fc1328964833b2ae455e832f156906460258051029a013c05c84270972040466881310e360a34337804901ba03fc2b9862902721bd402b84570bca09940bfc0a312a904e6001814d020202e41fb8061009e0574028842709723344098804b0e3612a438c866f024e0a342a1804900ae108c09782970162119c21a8697047604e406e83eb01fe09ec2b982a9057a0b340ce86bc82bb012c028812d1ed62a420a6c057009601442138007025e0e0c1f283e30416052437f84ab0de90406027842709720144211810107ee300c0988f5f02b9040602b804f0172040421384b9081205340ae834709b5057608080570096014409781950d5605740be81ff157905360258051025e12ac0988679068e029c0ca815d0d6503ee39184ab0e2902e6213804f0972012c028840505ea02e455a8acd03fe255a05cc427000e0fec1c1840505ea013c25c805101f604c43828715066202e4084c101115d02e6211800307f610141938051084e04bc084810501710406025805110e207fc45140fb8846000c1fd8405064e109c02784b90133012c028806d95722b8c0ff895a80af109c02784b9009601440978aa3155e07fc4a9404b80a2013c0018423025e03ec025805700da10141fd84010d920bd41938aa5065e2aa2036c0fb0096015c02786dd00a2109c097806d09721b3455789530a260e340808ab315561dd4552406d81f6012c02783f5013201b2080c0fb009601440278427025e0e1c1c784b9155d03ee028804f084e001c001842308060fe41ff840705ea0c9c36a83830d9a04c428f852b01c32a7c09d80f2809701440278427000e03ec25c86cd009610141fd82f5070604c205ccf47153d012e02780fb0d9a109c25c8051020205340258c0307c604c2025c0fb02020534278804f000e198c366842709721b740288003025e1b541c1840902620d1c1a482f3032a1a7c0ae809d0c92012c078867f01c205fc446404b80a2) (ReplayFast.packedGroup 6 0xa760b88c0681070004041429380020cec60183228523003c3fa428f84ce144c1ee8f86851b0f5c5f0828b8b121674143cc331da10a1650f806b144d0096012852e8507004400b879084ff09fc5d283dd172d09fe1ec83db173904560bd811484f30d441004261802e237212fc0110fa50976722837884b7344c77a42539992169a128c01b134d093e2168ace849b003c3fd424b802220fa121c2bf00f108fe68787fa847b32644ab41df865638f2015c02b02d9076e1628d4c805307d401488c104ce233202fc1db03be017a11dc22b0195018e15b8062846f0b743074235815628ea10fc44310550876107824a8437024c411421385c23d72108c0091a3106a60d48b1e841f113c159415782ae13b421e407f800206fc03f42078772138a100c001038a01fa003c011001e176c2cf85d50b0a0024003800103f225542158d1712c6183c4b28201041a3dec2d3847f12a508066c6814512a6066c76841f9801e10bc0fbc01112a107b6217842d16c1079e217815c83cb006c00e8eb2835b08540d641d783222e4464e8ab683ab148409e41d38a4a14220e8c807001e258a09dc17f0276093c45141cf885e23b20ddc06b100506965c983a31745068600f8bb680a7014c0d08b2b07462cda0d0c3a5074e2c9a036c217043a01b20cec9e7003e283a0c9ca19042e280a0c8c19103f607f44d841919e222562046c08d0322126c28e84b304a2376a0c8c4450a3a314a0c2c4ad03e1060644a88ef11a223b44628de1114d05fe09d81ff03fa21c20bac4a1070901c6646826900e1059e51989ee82c309cc16d415d99fe053e6798a92829b00d4043863480fb1474234407b80f60b2403e414b85c612846a94149829224d4506838b142d05260a48933071e282a0a4c38d071224b202bc42f00ad04f61378508827722bc75088d6811b126c7a24075811a01d40f481408273099c1ee83210b8615945fe80e7014607c204cc03b013104be1ec8bf918123b72094c10d18d1049e2158858823f0aec16280ee822b09945084113845630a2088c2e118f9040625182e3185503fe07f801d0032004c3c340ff81fe1eec006887881ff0054007879281fb007479140e3950a2a040358a7a81bf10ac5b9403182b200c205bc3af0701026e04d828b047a157c07e406f8afe0ff464b4055867e30d2026c45118f100c60a082dd062615b405b80311ac201bc02a804c81b30d2c2b6407580ea0bf2069c33d1869029e19d8222813b0b2c08f408b83d6091c16d40858a72112c240406988a20802031cc270b26069a026c1df011500ae13e820b057a05aa014c89103022272013c39105e900961fc8025054a0a843a782a50542009c3a2802b0ea20dac03182a70e6a0a6c3a182d505060b5c20183ff0e8e1d2c17383c500521d5c23e8741039e180c2b985a519420c2c04e802101b5009615282a1004e1d14015875100c60a9c39a829b0e860a0c3a483f90e9e0ffc3a583c506d6049c071840d0aa61074301857503ae36fc65080ff0e7e1cb404e8049004a2f6a015c063054a0a840138745054e1cd4093829b0e860b540158753079602143ab847508e61d043a4836307fe01343a683f90e9e103406f841d0e6e15d4650809d01760362026c36305ee104c2f385ad0b721734184810100420194034804c80e72ee41328b4a809b32a4396402986ca049c07184f907be103c0538749083a01942ba8555005203fc39b804d00e61cb2042c2a505360a843a182b1004e1d1401587530796018c1538735024e100c1fc87470e9e0d9427c840f0c6500ae15282a10d3e1a84015875701a610a42388749022214ac042411188320a9414d82a10e860ac41538735097614dc1fc863108061d3c2f1874701c613e43c140d3854a0a84350869f00561d5c0138745054e1cd4093829b0e8612bc04284bb099a1d3420183f907821d1c3a783650a65021616a84ee80c70a84152869f0d42151c2a085450ea21d5c3a9802b859e149c29f846f099500a61578112804f0a9c15282a10e6a0a6c3a182d505060b5c201852707fe0fe43a3874f01c604542b78571184615842a8802702221cd43a587310052023c046803500c100a6010802901a61cfa013c7350e8e009c3a1874f01c61d2c09380630e5a01341b4802b0e6221bc44387630792177c1e983d510fe21f422683ec8057036c010802b010a075439f4027813a036c69d8021004e1cfc396804d06d20754042411581fe03f4026809d0e5a044601380da81bf1d0c06f8545024e0a0c3a583c70bbe1074611855501fa02743a182af01be0b5408880ab01b1029e1b285df184603fc024804d01161cb204ec0a70e6202743a540a7814e026c399410984ae13ba080c41306ad03ee07d80e116ba060c46240fb95ae229c0be8aa681c305ec0bc88ec81732ff42eb861903e20ddc25584fc8163010c2f940ad9806111a04cc44d01070cfc6d94077807e046c08b807702de369c13e408189fe059c298819b0ab501b650083a11405016610c82151035015e4ce89ad125e263c066894280a727c44fb83a113e501462178bdc809f0f641318568809710bc509402396620482001c0030846014401183fd07fe1004712804f00ae0184236804b00da1c343598053115a01640d2404b8846008c1ff83fd009e015c236800308020184712804b00a219ac32f8d2f157a))))) (q (q (q (ReplayFast.packedGroup 6 0x4474987a4882700c4213440380621074201814b08290f2601880110f950efe1c1801b127d0de607182370509032614280e3009a0e34700821b03360324177823706f20efc1e48413002200c4700819b0fe63cf41a98ddd0f49104e53c818312163b442c48587181202e46388a75070e3d921e4c01100621fba1dfc23706f2004401887e686f30324700819b146228a45128a2106f23cf2177c0e3009a00c417743a780221faa1c1c0e3009a24e400780310fc10a16071804d06220a141df8031002210ac3f543118b66038a177c93d001e1f92142ca2f002200c43f8425d88960f92071ce99003e038a096c3a319a9038e026812d01c6097400f842b14d906be0d78d1484bb10cc071422b84da0a7a071c0e30456007c531422b809a007c792841281c7038c5118a25009a08ac0dc8da11a8908ae517838d06e210fc515832f050a2a7c18f85c30bae09746a240e381c63a64026801f0259086e1d98382825b08ac3ac40e381c604b41e4842b082d038e09680e3003e299a071c12d074e0134071812d08460c44534821b05de0e163f4800f1281086e24e83850436275452a8219089e291c16c817b19710c46026831108250e1624e83848847007c09640e3825a0e9c09680e3003e10ac53140e3825a01340808a670846038c52685f30072005c44c44238622004c3f7412d944628bc09683bf0846013221fc04d06223512096ca29145e04b41df4433885628ba1bec5c5064104b6026812d1456118c435837d1a8904b6171812c8847288c1778d44809b013450e801b1275106e25083c285970b741ef404d8596013420d842f071a08dc2118433121629e400887eb06ab15fc1aa856c88670134217842300de10a6008801b0f61109e00887f28847289403787e1001e24e220dc04d059610bc20d8a2914e601bc20ec0110fdd106e6308a25082f006c4a144158036253c4a5893f127a0aac4a44403872a3da420182f4882700443f443b589320e146bf83b508f23c52208c1fb03dd013674c801f0759000e001804c8297000c0a542138006084a207c00318d508de00182368183000c060440d8006193a0f0c00303c1102e0018c848813000c62a4407800617421ffc00309f50fe60018dfc87e3000c5f943ed8006354a1f4c00318e50f9e0018c4c87cb000c61643e3800630f21f0c0030c450f7e0018c9087ab000c64343d3800631221e6c0031975002e001800a8797000c21443ad9446007449c43a9885e2892165c3ad14860b2c1e587e300de0ea21e5c3ad002228721e4c01b12990f0e00182dd1aa50eb61e182cb085a0eb403780110fe10f1e0018d1e878b000c627415b887e056c6fb43c3885a28ba1e0c2c706dd0efe2158a24877705c415143ad885e29da1d5c00308bd0ea62158a3885970b2c51783a7803e29b2165c2cb003e3d421c9c38701190e460018f4c86230564188843e871f340c702438d944e006c4a24385800615e21c1c0931b120fd40ba4381894230ba1bfc4a1016d0df600181971c3e36841be847b0af108ae0018da10456289416f819705de11ec648422b82b235bc50f8e350456274c65a8907144236840cd820d1886096459a8a310f560f44001810109f628a451383a306a6367a1bcc3531bba241a088c003022100be704802e82a302240a8802c86e7085c10a8a1486db35542ed436b9b2a0da670684dc86cf26f421589aa86cb007c5904363983e03d21b0c42f03ad0d5e0bc8d3e869b098c7874349885e2dfa1a3c17b02f223521a1c42f03050c262178ab6818b006c4cd402380460312096c12d06110be61eb842f0f9e0d0c3d18daf1b3208343e88c750b4e0be4300859c868710bc3e7812d07ae0d4c1cf8321070e170c30c8d450fa60b7417a83430c1a354c3e887d904ca38ec78b87da86870d0c3ec834b068d0d0e1a687cf06921f441a187d506a610ac3ee84a1093e12643eb87df0fb60f5c13280b918390d0e1a187d7094612743ef87db05561f321a1c425084e107c1a187df18aa01ac3ee434d885a0d321aac32b070e0c7c1a7cc3718e10d363ee84a1093e12643eb87df0fb60f5c28983070f5d0a3e0fe828e869317cc01c83478f9a005c3c443439a8a1f4c1a0cced1a220e641a88daa81af036c06b824906690ce671f8d76866f099c0f843358126305a196c03b01590ca66018e068203000c0804323812a0fdc1fe837e85a726bc4da85131361060e0c18b3f1dee29220c1c2d3030609a45ca42d394ae099453c40f981f201c20c1c26704c62d8a03dc07b11ee05e4574407b82fa060c455404180820f8419183431af2025403d408f8722334203dc07b011e34e416988ce8633000c636430d8006311a185c1ad16990c2624e8d52860f0e340ff85d885fb383410342f7803e0d3a176c379182a3312173c015002e00343d942e5885a2472120c3db04d2370c12085d50a62161479084868307060c0bd88c885b339fc16c826904ca295216ccc59148d06b613281ac859b254400b8872844f0d641138c65032e03fa165c42d146d0b260be817b11490afe1868ca6857b0f5c13284c704ca0f5c63a84c304810ae661a83f719790ade55c8a2715be03344f042b39a2e0b6a158c21712310abe1d180b4855b000c30742ab83fa0452154c0470be50a960c480391b450a8e6bd8c250543110c235429f82aa050202dc05b00ba) (q (ReplayFast.packedGroup 6 0x41c0794041804602840118041016a0afc78e8300816b10b420f804100460afc78e81688083008c15f8f1d016a10b40118f1d057e107c0208b210026206a020c023057e107c0b380231e3a0afc020841f058e04041a684d916310d360118f1d057e0d7c1f38219069a2f14621859d0b32066c5fc8d7b0926004c40e87e3091e205a249ca3716462c7419ac3dd1aca3c7a163c0231e3a0afc16341ff866a07ec0ff448f865e3c7a20fc0eb00450106011835b1f06065c20f804086172e041858bc087df39643ff402387de008a245cad1003222ca238c01110790fb600f8b8087a70f4c1c24023844e008c1f68f31158d0fb6011822708ed0ebe25083ca870b3b0c46f8017158d0b9678582e487070e0c3dc801112a90e0e00d848a86eb21cc00687b485cf0e0c173801100361e1a0ffc1ff15390cd667c89508047040401143238646007c00e892484a3094400f801d12c50c8e77789dc85cb0c44552425f9526005c45b40b784be333a011c023075e387c0118c6109420ebc17282c9016e0c8c60d8492864735141c242e59a8a0b92163cd450645009e2208d068047009c1d88e1f0045048670e89011219008e013802307da0b1c09041e589b607942468878858f009c1d88e1e8243009c01182df004e024c005831701fe0f8401c804d0242339416482c706460ac4567801110890c8e410801115490b1e00f8013100e0ac43fb4121862e009c07f83e1009a0b7c049800b00720ec46a282d9058e181c0908351066a0b94106837485cb0c8c568402788e201bc013849d091e244400f82e4893b3c94238448f9212007c4894471804e0c6a1f6c3ed0f4e007c3d643ed8022004c486431b86361e9c00d87a08637004400788fc86032e24009883685933514163c82d001e26320b4c80d00262c1a05ac0b51a8a211205ac00f0026269a013c0b5004e276c00d892a804f05a4013801b08e105a60b489d70b660c5c1b882df13ba333c00e80191d9a222462d83e913b2093e736804c82d30fbc008801f13de3c943e9411d9d8e2b3a05ac3ef016a0474127801b0bd9047605a801d003e38e206dc26701b502d605a811d160e2ad40088f251059047600f801315223c943fc40b585be0c040ae8169016a12741f6811d043209461288ace823b0c5c1638ad1154a2b2c13285a71972167408e82c8858f0c5c00d82c707d2013416c810d1e020f744d442c7802e0bbc47188e902f634fa05ac169062e02d45678bd116aa2f3400b826517fe239c2ce811d87d2159c02683dd1e8102d60b480b507d20c6a05ac219062e0134105811d05b204345e287390b2e0b1c6818c670e7a1cec25e80b486373c9407f430182ba3c946a240db87ba3c0206bc9e7091e2792013c42d13cd008e04983b10602009c01180d70636036a251c2db03620a7a090c1bd0241124e1ee8cad04ce170c5fe86191c3112461a88cac891f01ac4ec44198832018a03dc15f00f50bbe1778ea8883b1074775448d803e3aaa03ec44500f90dfe13383758c2232b205bc4a1012a02da0b4cdf3037236341bf82c706de05a2191c011108d094e65685f50b86066c5fe8252804f0ec4191802681830aac4b940a185be030204fc0a119020dd404f8e288917003c3fc448585ea100402e448387b2098c69286131a123c02240c47d0b6626b223ec9ad0066268223dc01b131d11e6008884c88ef007c776447380120eaa238c42d126d11be01e843e88db14e41b7446b975e0f3447544659af632541504463802e3ada22fc42f1ecd117600f801711c1116e1a58d76886710bc008801b08b60b7421684330b660ab4428443385ba01bc219445b8036007c21689a7055a0b7c4ce44598036007c217899c888f10bc59f440385ba100a21fc2dd00150f4e01b83d288670ab44d944318f8e221406c89ca884f26c44d983f9135d077e2b681df0afd105e01c83d2882b2fe471143c9885a2efa1dfc18705b5077e1c381de87530b7c18c4003880e000c1d4822706f310bc56a4359885e2d6a001c42f07520d640018223067e0efc1bc8358875310bc1ac800304460cfc00f822719ed0e9e00f8b4a80070e9c001822707510e9e1ac83a708a20c121d3c42f07910d662178359082a319419e4359882a0e9c20b8431082a0d64211c0191589107662b8ee6882f000c20a82271449105621782270827006c00b887a8807024400543c98006007c1138a6287372b1406689de800710bc001842d07350efe1138ac487370b84113839a874f089c453439b855a2b6a1c1c2e70f16003c438437998ae044219ec8a7002a256218dc2d102410c4600d897c80d30b8472483f0808f10ac5c44003885e089c00f80170036000c43d899d067e011c034418186ee317c07340038036007c0018451060a2672001c011002e007c06e88dd0f2a000c2b6833d03010c1619f8c031bf50be62168bb685df007c00b88c2859f00fc0df8db0850b0c14620831a846310ac70b40e380723582064c093079901361bc80c901c601341c6803104620efc14285b31b320b3c1d3841d05de109c66a83a300220be2177c0110f490b3e5188a2913a628940968906850b038c1428381019108c602682851d3603220b4c44f03720e6c6c6813504620b3c15d816f1b2605a2064c0e3009a0e3414280c907060de41778311077e100c1e480310826105c1d18cd518ea) (ReplayFast.packedGroup 6 0xe1c17a832b1e3e27fc6ee8b6a82e736bc27a80dd1e522df2062c04d09fa36bc10682c707ae03141d184d31a92042c2e985d5040216dc2e08351050a0bea062c09109d9018e04081db09ea031403180dd1b5e3ca4215801b1331018e6d7820d00ca04dc13181f30b32161430b824107b6323c6468d6309fe0e841ce817300c509066d7820d0002120c641830b17d6121472e40c59b5e083412080c5055e0f5c17683a31b5609e426942ed803639ca157c991001e00c441842419b5e08341208265055e0f5c65c81338266072a157cdaf041a169c2cb85b718ce167460482af003624c2157cdaf041a0e8c1578db502160e1c10082f306a235ca13cc10b04f1090600d801100621f220e5c1f1181a16741c38bf9092502ce6028410813f0244026408183b613d46d7820d0a52027c55b8aa715a60f5c040409f89ea076c6d7820d0a52027c0598aa309f6364464740b381ba2cd40ed83db1b5e083427a8f2909e612741208ac0813f36bc10681c505da013404881370832169c2ce8c090166027c1a582f5070e31c46da8ee4813f072c1d18c75013e256a0e5c04d0122222400a8e688167019405981ca8833255400780310ff102ce00082650b4e165c2ce859918ce2fe420c83a3055e31d4059810b12b6033c25c807888333b9465883d71aca0c7a0e5c1cb1572228c28c83331579072e13285a71972310c2ce85990992072c5fc8c090c2e0f5c19084ff1aa21062294c00115862b9c5598add0906259479783a3013d076e27a80ed838a36bc65e835d0aae03b40ed44cf82e22fc464d8bf905450ad6097859c834f10ac473417784d20f6c032813719363c0465c83570ace0ad40bb817301ce16440d3430b84c607cc2cc858504c60c2c47a84f711e109066d483a106a2181431784cf0481148e0408ab6848318241208443157913ce2798ad28a4310ac5aa451f84ca39aa28ec42b1745146e5598c1915cd146656189db15720e8c6a04145828a045c0a0405d87ee01720a2c14519b20b140a0c03d00f22f6c0a04517954e145600d897e8a1b006c4da408184ca169c2ce859917f2161430b8321063e0d446b2808115ad141e00d89c68a072fe464d44fd8036262a27dcab3154636bc6ee820d1c2a276227cc42b002220a227bc12f193513d60e28da105ce136601a84d8893b120c01a860907421272279cab915ce2b941d08c8e89df006c4c144ed803624a2272c42b17c9138e0438e5085db2aa41eb89531b5e08340e28da10fee0bb44ec8ddd1bcd0bb61d182ec89b710ac0e844d980160b7401344d387462622268c0f518de03c206bc0d713c1133e6b285d4899b2b6c0358ad687270e4c56c44cb871a2b7a264caa9115205f457040f9914e03ec07c44c792a6003c3fb44c395a6256c068800f0ffd12f66cb8958895712ac404429f98b6043c761402f862600ba148ce5b0f9909ce1488950836b00e46cd81b51bde09cc14f4187830e05aa25dc00d115112e604387fe896b02946dd44b3954a315c55544b187e203fa1d9c3b31c0234f411d44af88562b3a0bac3b302e912161a58035010e1212256c26307b23062255c00f12c912a62158aec894f000405644a587e2229a24ec963002a22c2249cd27063d123e008881a82f305e450840418b66010220fc06b134d0fb611580fe853b11a414e846680830c5c02084408793004400f883e876b2004007895c80f705ec03d83cd12450e362d983170046034407ec0fd00462b24011824b01a3008c1d483b5172e0f241d483b5157203441c682df081e0f4e00b88d28793315c0378b80876b01bc1d483b50792387c0cb839906a20f4c2fc8433003a36ac4cd43d3956a10cc6d58b8a8793008c74a8b82876b01bc1da83a90792315c7928b0687930b7c068804d081e0ea47928a91002e22d21dac3a900463c9458643a980de0344020838d00460ed400f83a8876b2b1c01983d287530104776436d84ca3ae2163c01b130101060378040847b103c02640418082034402682df004600cc207848c808301041da836d047a079416382df07aa103c1d4895713ba387c0cb8215073232646c78acc87530b1c70f819707320d446d58391803626a211ec36d085a0942020c36d07520b7c1568e1f0732008c09b804108660b7c567821700d62b2c1c8823d15990ea61b68433026e008c16f8aa50082114c70f83a908120e645668e8112ad0db6792836d076a006416f80230066103c00e8872876b0344026436d9e4a053a185c17902c90c061eb8be085630fac3d540d180de034418083ed1571034618080d10562008c019848e85630ac4068841f06020c2c16f8d6d1782124c10a8e45191d0c2e18083c90563127418540d186020ac41b683b5085a2b9418080dd0046034415b43b585620c04563436d85620c2e1808f25152d0ac600f849d0866107c18080dd17820b6470f83990562370c1b68bbc85630c0424e82b11e3a246a158cb4d08660c2c1588a09076a2efa24ec01f06023c9458c448f85be123a249c0d11411123e62d8384883f01bc01183011776007c56f430180de0c021d8c03507ee0fec77e4301860237a40118e8e869b00744ae41939e4e064c4f943019bd20b1e0118e4c845700e42f9416984e606e41154041963610cc564402380820ec4659802282cf007c00c889e8083008c7828040820f0f741348dd6816b))) (q (ReplayFast.packedGroup 6 0x5060688026816b005c0088796808f0fac66980b4807b011c0db803c824b005c076c0110f29037e00b80110f31035e00d80110f8100f6023803d0012035c06f8b8d055a147206fc0d701be2b5400f8011176200c442540df807a011c00482ad01ae037c01e80d70286011c00482ad1b5e083407681c5024a050413181f30b3a2fe427283bb197105060a1804700120ab400d8230824b006c0a08c83024905060a08e168287011c00482ad09510506767806b1d91035e06b81c51b420e0a06bc03d008e035c28b8cb5028e36bc1068009055a11cc0768c570002050c0a0804d04c6320c24181f317aa2ebc5eb8595002e15ec4758caf00220d2c0b8850b10910506076847300120ab46d7820d028605041208284828700045698ad909063de44ac82351931035e02380d700120ab46f380e180363dd206bc04700120ab407681c501ae03840a0804d09ee08020a0c009055a07140488cd9092a16d2070cdaf041a002415680ed01c2013427b81ba81c332d400482ad01da071462b809119b216d421b801b1a0a267c20f89a281af011c00482ad08e636bc10680ed028a038406b804c81c300040c740d78122035c1d1842b15ee32644b1408198ae33da03dc01b009f00443de403d808e00f40278abb171a147411b801f1705013e01e8047009e2aac5ad80df046e0202027cf85007a03845e9804f00f6332a070c04f038a011c01e80e1046e007c6d0824a81c3013c01e801b01c104962158bee81c310ac4e2407b9b5e08340e2806508de01341318c9b19722fe40b882a300f5013e02381c5007a2b54254823719d62b2201ec03d009e03840e28da1059103861e680310505013e0e2804f007a011c55b842b08da2b02027c03d1f0a011c070804f167e2adc5c7806b024a042e00f8b7e809f03840278aa3021604d600f8b3c821708dc7b0404f996a042c09a804f003e2e12027c237009d04d665a806b024a05641644125879a08dc00b88d88217042c24f825d02b212fa085cabd00d62b02070cab9003e2e041e683d2809f10ac5d4403d9f0a0504027803d009a07146d7820d01c2049416c8daf041a07140854125954e042e0a1861281c32b4c00b801f08d5022e1ec808d070e38f41bb832b0baa350c2d0403d808e013c01e81c5026a32d46d78445093e07040428539011500f66d781c5026a32d401e812503d1013e0a08f8503d601346d7820d02160bb40278ddd01c227f411d80cd16950bb6023804d1b5e083408581d301c20b661d3823b879a005c46240e184c6120c65c803501c1042e5698b5919062f52027c3d9154e2b5c13186091bae0e6445383cd07362b1411d832f0216013a0f5c1411f0a011c0e28cb5026a0b6404281eb19a60ac216cc28503a6090600d824112fd0a167308ad284f32ecc0358bb6848326bc03589b283a71334553417780d62b6a0a0cf85008e05dc0a0827903a609040e2846c8483013427b81c50481074e0238141088a0a1424f81c1038a36bc65a80850a7204d4045c4970116334c0e942af84de334c7bd8e30850b00f40238141038a36bc65a8125026a07a603c81e909a211141b784951b421404234830f08cd09e6023814102ee3e140e2846d038a08060088da1024d04f6292813c828305dc7c28047038a112c0a0849f1b420f940134141838a0504026820109ee09066d084f8840305040268daf041a3d3c0ddcc8308562fa20a0c1c5024a36840e284d9028106be00f847082ef3e140a28176831f120c18a4125838a04920a2cdaf041a071409a8047089606bc1b78d7b092a368429c853b06a20b6c2928469031e0514026831502f3184c6f3417782ee011c65a81c508562ac424f8ddd010a14e421a83b909b905de0e280471f0a368401381c51b420b741e682ad02ee003445488b100d622b20bbc7ff0376201a092c11719b502fe6ba82da808f36640234081803e2d3a023c0eb008e13d404080bf171a36bc794851c817f13d4023808103b601346d7820d017e2dd45b280db84ce036c0f940bf89ea011c04081db009a04940bb8c9b17f236bc04b80bf04020d446568e5e82ef02040ed8047009a04946d7820d038a2f9c1318c83099e32e2092c04709ea2bbc55d8aab15be36bc10685a701b7036c2ce810b17f212441004081808e020475a8daf041a071427a80470102076c28384ef01ba09942d3859d17f2397c65c817102f6006c1518ec8810313d406e804712ba2bbc55d8aab038a36bc0768265041a3b4c0f9859d001e005465c8bf9100222ac0b88bf5184a142a023c0eb008d01ce0928cc680c733dc56240479b32076c27a8c5700c602040238b7f18ae2d2c5d78bb907ae01cc4ce81fb142207c40bc81710b3a23745fc857d018b3ba418f404789ea315c18884f518ae031406e8b2d07e6082c16c81c51b5e1d6c106817701ba315c794804682ef13dc5e0801b02ed031627a8c571b5e01340488e8d041a3bb41c88c7507460c8a040c06303b613d462b8001158e2ad42598ac515a236bc106848318ea0e8c20e40638102018c28a81db00c6020406284f482e700440b940c59cc2031423d4173806220ba062cdaf041a002428685a704ca0f5c63a85991972072c30b817b03f607f427f84c1084d018e04081db00c603140188011103d031627a80c51b5e08340b983db191e099c1d083a303e616745fc8c0906ee) (q (ReplayFast.packedGroup 6 0x17cc01c879706a63634215820d0f3a0dfc11b879e80e70d4c6564041808202040398109024a2adc56e851f154d0496020807309790426039804112b2005411588a680e708040a38073008204941138109006e17cc01184cb09860c042c4859d050e131a084c041044e01340848023099616cc11a8f0d00271fdc0098aa4824b010404084aa821308ac039c147004601040848227099601cc09281c5001a0c0414588a080e7089c03981c4824b1ffc14687f68213010404088b3001a2022039c38d062e3634058820d00e60132020c041021211ea085c2dd18b5042608581250a3e04240208514824b010403d410b8102010428641098456010420940fd88fa315c4ce40ed889a020a071c61d17fd023622a83048117005c4784041844e034402085b30591010600f8227075216cc0204081811602041008ab681170204045810b010205cc045c08b010216cc18b81688117020411380d1002220c2040c0e301fa049404080ed02122b4c0a8808b144a02341c3844b092a345c0ab8f5319ae0cac1e88c3a82a30f1c225815f15ae074c29c8151144a063471b8d750565063624d81d482a32b142818bf681db020407e80ed02132b541e28d2281db03f404080e3024a03b4512810902a22b1424a85b5031a127c29c8085027a02fe0d880be831b35140c2c159071e38d20a8c0310ffa09841204109810203f4071812515b22b4c0af8ad703a608dc5628389065e33341e888270f56144412c8191030903b656c8ad302be098c1ec80ed02122b147a58d5a8213112c16e8c8915b6373c4ef81bd092a088468b82db0a4a0a72076cad915a62b5c0e98ef3046e2b12040c12501fa038c076807b0102093c04a8cb6810301ec018808081db03b408480fd078e040466540ed821203b409280fd01c60544026818d006212dc665418d81fa01ea0a8c2631cd606ec23c830d0022212a084c0e3024a03f40848151031a39ac12c81b7011a0fd46ec41b79c6a08346d0819b1a4a013473582590062007c1588278831b049407e8e6082a30424076812501fa038c0db815104de013203ec4950b6a055c0c6807c82a3126c045825d0495042607680e3024a03f411f803102b238d46d0820d03363494026840f084a04240a8838f0a7204f47bd4151803e2ed45d98ce70b363c1a084cda11b8205440848e671c1508fe07680fd047e09be1f18e6284c300dc1a5845b08020bd211fc0e301fa04940db80ed009a398c0dd847906960bd41c3823e82ab14e471b813d02aa0a04251413d888a04f2125c01f176609e46418e1b0c1108fe1ec8f4b06ed08ee13784a281db03f411f80fd002e00c4076412588a203f411d812502022b5462b8ac50106092a092c2e108a20c6417084510476353c07180fd024a020c13084071995098662b8bb503fa004441d81591c6a3684106819b03de16642c28f07071e2eca092c0fd047e03f40188124847703f411d8111114e108c125c8a7006200343fe4241801a229a11dc0fd04760444018823f803e098211dc0fd1cc604962288305024906ee6f08011109d03f607e82270752008c01981bb046316cc11f41bb844e16cc011803307520106020847081fb008c1188227075203f40718231037608ea11ec331065e22b211dc22707520b7c07f82351e1a08f211acd45158d06ee11882270752004402081ba8463008c0a38231071a089c265801110a508c60718147044e08d411884c2846b3c3402683e305cd08c602081471cb9038e0718231046a2dfc00f8ab6846b038c1188173156d08c607182018b6607aa09ac135154507ae113816981a20b22071c0e302d207ac6f98aa683d7008c0f58df3096507ae0378df3098d038e0b480e3154e051c26340e38382348c0e082dd12b2005407188a6838316cc11381c0838b12ec3ff416982d207140f585148257006c09541eb875207a600d80110f6d07160b482270a2905a60b4822702d216cc0b481c18752009a0ddc01f107905a60b4807a836f00444244169837205a46f780390825051e11380d081b7038401e84f50126025406d81c1028e07140dd81b708c506ee01e8095038a024c07081c1114606de0a68382828f012406d8017028d063e7458ab4828f228c075c01512a9036e070803d01b60b8c40940db81c200f40e0814709ea025404981c51b3236bc0ed814b041a013407580db058e0d5c641801111e6053442a40eb8382005c00d8887029a03aa0a3c0e1038200f40e281db1bba051c27a8095009a036c4b284ab029a005445940db9b5e083406d41479b5e08346ee81db1b3207140e0803d06e22b9c554826503e616642c2814700020254769895b0c6a052c737800f097213220a3c1db007a0b8c0a383f10709051e0ed8d99155200f425083cd078613240b24145803600443e340e181c2040401e414388f62ada070cebf01c20e0a075c0110f9103866cc80eb007a008c0708515028503860a180e101d7051c0758daf041a07140a18317007a008c1e0801b028a013464189ae828f03ac6d7820d038a050c18b83c1028a0134641801b0856272a0a1c1431b3203ac18b803d004636bc1068145009a3c640f9859d0b322fe466f818f0856051a0c7cafb066a2bca0a3cadd07ba148a0a2c3e70079050e0e283c11b5d03ae07581db007a008c00d836681d7076c01e8023062a2b4a01ec0eb0079) (ReplayFast.packedGroup 6 0xa44868031063600a601d803700fa01cc0148049008201146a280750a3e01d4020803b009200dc014807d00e6011424584b7009a3c6463f4075808200ec0248037005201f40398f0b008b2b445638aa506a60994129804d07d20112039c029014e010401d844d00fa00a401b8049075a01cc25082111e32009c088814480e73c6401384af1cd63c2a014c037007601d46a2807d00522bbc28f8aaa805300ec01b807d005201d400e8d45008238d46d0820d033601cc733808112ca33546ae83a313b102065738d5d155101ce00e895b06a610ac5588f3d15f500a603e80751a8a00ec01b804900e600a428f8aee805300ec02480751a8a01f40398019006e315c2068111005239aa03ec0370092010401d82a91b1a02c4115820d009a0e14245835306fd01d601d8037009201045688ac900ea2b1c1a98cd508560f5c1d18acf0642277470085c71d36066c2a68ed1154901d601d8049006e2b441548aa504ca39ac0134037820200da022ce6b01fd00de01d8049006e0d345644037808200ec0248045089601d462b8d45003a006471a8da11a2e070c05280ad093e14e403e80811cce3dec157850f0a120f44153812301de00dc1c288af047a3332056c04902a20102052ce35041a010401d81591ade013406680a51cce0adc4ec83530c2502964ad835302f101d6020803b00920114563835300ea01346ce8aa5095e009c7358e6704b227743d583a31815020629c849f089613a4040407d8a72127c24a836f027a16d405f407586a610ac5678075154a12b41e7819b1c02277203ac1b91d3636841e78cce808b01d41a682e118ae01f40228d6080fb315c18b82e11a8a007414f80731cda24e203ac3ff095d01ce259811105dd0126018804880cf0ccc6b5404985ce02d4033804905ba00ec020807500fa024c1ea804d07660c542158afb1562140c039407d85ce01241f480750076019c05a8041009a3c641f78353095604a4148407584560b9a033c3c50093012401d83b4809302b4173804905ba010401d80b5045601f41ea804d07e6082c54f8f1901ae0d4c71185490ec2170c03a856517fa175c39780e703e607c41bb8067014a08e428d80b90409035e05a803b07dd01f601d80ad016a0b9c115804100fa003c06b835301be27a43b689d91b560f5c1328f3d06420df40cf85c30b8e2ff42a681f303e2059414481d881bf0e8c66a84aa81af00ec4ad40b581320b9a056c041007608dc26d407d90121ffc09687cc807700ec05681208077006c00f803b015a263201dc0410076035c03e80ad08ee0b8c1b880b5096e013406f83530036007c4d4812707ba099c62d8549021a3b8a06fc0df024f39b417240df836a054205ac0ad03c901f606b801f0076010403e80ad016a11745e3822b0a3e2d3a05ac01f003602d41a989a919aa0f5c1d183210b862ff409f822b1c6a08342d385211cce27ea05ac01f17820e14115851f169901f609380410076035c056813f1afa007c03e815501be013405a8e6d169d02d606f804d003e13dc6be80df016a01320aac13f1afa007c5a680df049d01f6093803b015a04fc03e8184824f010401d80d7015a11dc09f81511c9e007c1a9801b02aa13dc0268539093e112c4d1817b1b4235d40cd81270bf6058a0aac22b05c902d61a98cbf079e0e6405a4151885609420a2ce6b05dd04fe00f8eb081af00ec06b80ad055204fc71a8da1041a066c6ae82e4827f007c1c840d785c211446a7801b003e010409f80d70856269a06bc2230036005c19f80d6827f0aa4228801f008202b409f811102a211cc0a28df50a0a10ec215817114da2d5476c8bcc828b10ac5368b55179637845e6413f802e007c0d3412784ea08ea06fc49f02a9035e2158884815b00c401d40a7812a1032046c043080500ee18d8383088200ec035c08f05cd00ee220806b08ae023416e80110036005c01d804105ce0f54053842b055a10c2035c2e7011a0b7401d804107aa01ac053c0110036035c3e4812d0f5d01ae01d8d9d046e004400d87c30f6e01ac0a2408d807602340568e5c811b00ec020808d014e3974008801b0082113406f85e90856051206fc8350f861edc08a87c8814f00440538237024d023600880170086113c0dc847f186205bc13881b9085604fc046820f01be216209fc44f03321e740d48e0309ae0f92056c0450159044e1a5821f05e9037e7bd813f05b502d608989fa810306347be84de80770e0c214831b0022006c0408041007607a405a80df0882054c3df832b06a6140c18e40df8022006c3df84f701ad02d605a82630022006c3e28bff0b3a2fe43df807302021f2205ac2630022007c05a80df02ae0f240d78843056a2ffa0abc26305ba0d2c17a838702ae32240b4885f10a6218c5ff860b00e505a60b483531c5a0e7c0fe886882d3216c709885682af055c215886082af10ac42c82e910cd037e0ab87ed09ee217205ac0df09ee02d20abc4571bc239c43f6885f0b120d4c20a403b83d200ec22082e7072e304a01dc2630022006c00f87c51bc22ffc2ce856702ae03fc420803b068a37d41e8833882af004400b8157065a0b9a0abc44d0f36219401d833f17fe0c9c2ce8d7707a2159c71f415185c211341e5412583fa0cda084c4a107c9020600b8011021202041f6410982be1e142f9408180820aa40268011002e)))) (q (q (ReplayFast.packedGroup 6 0xb7c0dd86d703f6015a0ddc2e305be0b8430a41b383660b8c01e81bb039202240ee8e5083770b8c21282df058614f410341b38376002400281b3038e0ec416d81bd820607340ab41bb85c60b7416f82e1009a04d40668263037610cc217839b15a906ee170804d05c60b741f9820b0df628f400f8b2c819b0b8402682e305ba0b7c0c280cd06b206e610582e105c60fcc16f83d906861bea09ac2dd00b604d20dbc005084205bc6d3816b05760efa0d8c1b1036b09241238e7683630aec63782db052e055a0d7c005035d06a6171803d035106be16182c500f106a616e815c834f078c27141a3874a068a017cde1005d068e10c855c833f031447f4199886600da014c1db0051065e131826716d903364ff8b41169a03345b2413b827609f20c8c021001e0dd20c7c7b5002a1e320b0c26d02c106366cc8028830b10cc00180851551056e08b83b11a3902fe189815a810b10bc009c01309e202140c280bf02ea10cc01b8317059e06fc0c58d5f114e0134198830d15aa30e41c98e3c817f10cc05f4185886605ea042c453086600dc27880a1059e06fc0c28171031a05d4197842d15b614e4042848709120d44230418d886600dc05080be802710cc01b84f102e60afc18b80d10025061601b80a115ad05ee050803682f330046e7859d19c63de20bacac508662ee207bc01f01ed05ce553843316c505a601189f10856052c4fb4121824202644454121802a249a071c3dd04ce038a073c01b0599016e0738011005e089c06880e7086620e4011883302420d041644035810e00d41ee826900b5039e017816902e600dc16f8c5701cd05ce011834c82d308c478e803682c700dc01182bf159100be017801f02c5059e1f8890282c700bc2178d2081ef00dc00c84a481cf0fc4246402f885e00bc23d8036818b006c01b402f805e0c24062842f19ed0316062842f00aa02e2062c42f196e3984038c433003601ec05889b480b7016c07b80e700e215940b885c30189054e14c81568277071c1214123997a0dec09f402f805e036c075c01b1ead00be094802f0866058c064c4a104b900be1a480eb01920e0c043802e81d7052c09d834919fa054c04a832b009a048c00b80ea8247228c46988db068e048a09dc3e702ce057c1058209032a228c09d81f5068e1d0a0b3c0170611058e2178ac480d30d74034415987b6159c60484b501cd05460a8844f024d055e01a8e7482ab008c0a581ec815b144c0564151885a10bc5db4145885e23c209fc33b05e904f61ad8293081504c61c5812d869e318a094c44d024f0b8c1d740ad815a0db207ac0f507f603ba091c26907ba2fea090c0d1106104761138bba821b00644624109885e3e0207fc21513cd03862178ad681bf10b449040db826e10b40228ada808f0b5402340b785ee02da06bc16704bd02e6209833c816b00f454c402780ca009a024c0db0051010607080288067008c019403d807a00a201bc03700522424217803711fa243c090803700de391a01bc041004e012456a82270995009e0248029004e00dc0ae40a5802a227a01bca9500de09ca013c049004e029401b8d23089602d201bcadd01722b4c226842d006e0b2c56d40b98172348a05ac2cb06050296052844f044e0b7c01380d1016a10b41ef811c816b029422780270596089c068842d03a1029616f80270756012405282270985029611380a5009a037c03782e501ae02d206fc4ab098e035e79c8f34814b089c06882e7044e03441c184ab098e0f840d68290804f012405280271a4602fe11b8302814b16cc01380030281009e02480a5004e2b6456e83d7017e2b141c48019114e3334638839f06560cbc2ea835115ae161423282a103162a9a05fc0a50092009c56e80b9897a02c61eb8354804f029402080b1026202d41cf8351032e009a05acf7115a102c6052806f068212aa056c58318ed029602480a5156e089c55c40a58092029401b8ad3015a2b1a01bc227006d02b61d48b28814b012405285b315a50296113804901320cf2024c04100523a1c014842f009202941e3815c814b10bc0148aa1014a0d4c1eb83210b86175c0568a931ba62542056caa106a6254400a839f113e029e1c38cd0814b00a42178049008a084c54b406784d60a92024c42f005205740148045046e0104014804900ce10bc5498a9918ae0444014816680cf012403380818ada0ff42bf4067805210bc04c889f001a1fd2024c02900ce10bc0248aa1152e0f5c1a9825b12a100e601c80758696062c17a840100c1019e02080291d0d01262178a9c808300a4171804100ce01d41d58023072a2a54171837115ba01241928d89154e00ec0d68ab680eb01041e280748093008c024407580ce008c56e8ad900522a54020837100ea2a9c0d1842d15b6106c56b8ab7035a0994768803b0b0e024c0ba861907a238ea03ac075094230bc020407580ea019e033844d008200a4040406780520104033844f01030424022407d82960112033c041005201f402284a104ba0114762842f06a612841e18a8f15362a841328067011e227a03ec42f00522a4203ac02300520122020c041085e00a468040738296008c022804986062a52022c42f05d501060118d228077278c01189de806f2b1462b811109a900c6008801b00461ef2014c0290076063c0148031070500a60148e1d0076) (q (ReplayFast.packedGroup 6 0xffc5214067813e00a202ac027002610bc05b8055005a019c051858900e1028e05b8bf9181233840ae407184c60f6421780b71cde04cc0ae4067802610bc05b8027003625a202ac055016e004c217802701da33d202ac027002602dc21780e6804f004c2178c57016e009c7a48a9112a200dc549826300aa034c65e889f15360f4475d8c451821018e00a888e804f004c21780b7005a315c7a48a9112a22a4c13183d9039607fc1e38027014602a40c0402783e2072c2ce815915cd004e62b80630186019c0098027016e0184063895900e226aa063c01b15a60f6401b8263001205e40e58adb03ae0ab41fc8add15ae003c08387fd006a229a061c067002602dc0308c57004e098c5928b1712da0f640e581fb1529019e05b8cf10026009c05b80610052024c03380fd12b201ec6b880b880cf315c031800302be129c00d803715ba01541ed80f8804f00a40488026802700a40488013004f3bfc7b9401398ae018c00980bf0a2a115404180b880270a14013800907b2019c0388037156e256455380131bbe2b7412c822502f22b641928ada80cf02dc54a8b091602019c48a8ec10395009e0138e61016e006c038896c816f00a4049803c8053030c0668029016e030c06340b7940e034405b40e58092275a06ec42f124d010620d8040819b030c066802913be034414840cd818616cc06540c3809210bc4eb801b124d00a606680c30052048206ac04913e9033606180cd006e04f421789de819b10bc11380cb803624ba061c0c3019a031e62b80c70066032a066c0c3044e281a065c01d1e25031e50180231401030e215842f018601244f9812913ed030e62b8e7b06e200f205fc2b9006d02f64b8801b016902ee00e8b1a815f2c3462b8b06813b005404dc01912d502260b18ad4810f02fc40d40858322063a03ccb1508560ab458940779522006c036406b872a15fc035406d809225a2033c96d03f62c22030c05b1611017e00482ac80bb006c54a4005800a316a02bca9d0097006c4ba402d805a2a5a023c00507a900b600d896e80570fc4002c1a9005600b402580051bbe083c0b081b101aa015c0234005837e0012025c04b02690016043800508422fd403b80788097012c016808700560b8c00482df000a0b841d8815b009a0184105805d0372065c30a86fa80bb017c02e4061859e377c0c4813a80bf0b8c16e82df085e332a02ec2e305be0de2025c04b005a00ac004815a809700ac025805f04520834170804d005a0014030821d030a098c65c817100b9018604380bd018639dc03c81dd076206c43d5405f809600b4043802b000a30a402b80d5017601e40e3805f07620b6c293882680af39dc6b484250a7210e426f404b805a021c01582e3007a0b7c02380d500ae01841db804b05c6045c170804d05ba019c0368e0f07e6299438f87270dda1314128406d85c60b7416f84f1086602140ba8acf1592098c1ec8c0e80cf0b7c00f80da80c30b8c00482df076e032a023c08705c600f40048e771b7a031c0238057835e08ba025c2df05c20422023c00901aa091c063402d806e0b7416f84588057109401582d105aa011c025819909d6019c02b82450492091c036802d00c2137404d808908ea10f204dc2e305ba0b841f983f501ba041476a81490ce21b3c389809b0ca902260cc8009000a1084044816f089205ac13e876701e102260cc8009000a0d8c13d815280cf10bc033406d884a0daa033c02b008e13ac025842500c20da402b8249048a0b7c0308ed503ae1b4c34080af0c95018616f82e30771015e27582e3084a0b7c028404b85c6109416f804b036a01461dc84e08097095412b8e76808f10b416f804b05c600f411982df077a10bc5c98adb042a019c374402b85c600f416f802b0466011c02b842d00c2014416f82e1085e2e4c5f18bd9042a0f5c1d886ec80af0b8c0158047007a08cc16f83bd006e015c374842d00cf0b7c171806100a20b7416f83a30341018616f804a80af0b8c16f82e100ae018410b8373042a064c509890519aa286a030c2df08bd015e17182dd05be01b402b82150339015e17182df034a2812023c02b05c206642198047009a01840a6819b00ae033409a82631886342c07f4061808e06640438425000a10840e3853b00f23bc41d8850e808f06640438005008e04640e38078808f0184004800505ae011a030c19900ba069c16d405d8a1610140ab402b85c600f421282df000a00ac04e8061006e021c03c8119045a081c29c80870012001402e4061813a00ac00480050866018404380790232017602e81bd010e0174004800505b6083c13d810501e5018604e82e3007a00240028061045a041408f40618866027401582e30012109416f800508420bf4033806105b6022402e818706c50176002810500b901860048005020603bc078829707ee0182033c2e3084a0b7c17e809d0012001403380f4813b00ac04e819901c90276171842505be0014043814d00f206bc04e820681cb00ac17082e307e60394105815382a606ec37d415385be0d0a072c42505be0b8c0028421036e05bc6d3827d00cf0b04103402b8366015c0cc802b00ce039202bc005084206ac0c4815302d900ae015818901c900ae002842102da00ac14a829b05be00dc17082e307e6013402b827f0dae10bc6e581d680af0b8417183f305ba) (ReplayFast.packedGroup 6 0x3c02a802d006e2a4c1678d47010604c400940398072227a02cc9510087001c02a802d0022006c02c804302ba1ed40468077124e067c1d1835319aa367c00983d104ee017c202856c80b3004402b8055009a0224009800700aa0134016812f0b3a049402c4089800e01540168011003e10ac044801b003e08dc4b540899036077c5904059901a077c0ae400780b2057c0448007003e05ec02c40898b66016602c800f1a5501b6011806d19e1020e02a802d065e227c03fc18b153501b603f82e300da035a03fc42b00fe0e044bb407f870201ea005c043001501ee00d80448003000407b40798002059a03bc00108dd01d600084b080db000462d4069800210fa032c001081d00ae000802a80170004005405f800203ca02cc8b9002a25b202ac001021d014e0008110809f01ec25e403599f6348a019c1ad00b5001600080048053019401b402780020f32009c97900362a82007c0010215002600081e0800f097c000841715fd0006013804f0b6600d4024802900020dc400980ab0012015c00380530066326400780588067001c0198049006a3d52003c05f000d00ce00980350092009c02785b3102225b4067800709e200040148b2b0066068a013c081009d00262398007809e16cc01a8049001234a40048055000e009a004c009009e00d40248013015600dc3fa83131ca6019e052895080ab002401a8049154100260348013000201b41d18055009e00d4024802900ea002402b80671606009c28980070a962cbc40540678052004c00083a3009e00d402480270bb6167c00d8bff002e09644398ddf00ce067c66a802c804f004c00083a3009e00d402480768013004c000806d0746013c01a8049004e002403bcdb51a920e1c09f802c801300d40278049001200b419d83288013176c2cf80010026002401a8325074601240148cd507ae067c6ef82591b9a373c4bb40278026000403683a300aa013c01a804900520dc42158b050426009c0168967041a02cc6a44075809e044c01a80718092039a036c049009e16cc01a8cee80ab013c2d98035009233bc0248017006a0154016806d003621ca036c099009d0156000802900d20af402a4069809200d400d897880ab004c00083a3009e00d4024802906e20f5c13280b11a9231d40e58007041a07f440c8027103501460a38ce4809f000462b8049029e00d601a804f085e00a40008c5706e2255c07e81470881013e21780350036000462b8ac5028e093201ac5b3085e013c02887fd062602fc01a404f8036013a028c00f009f16cc217895900a20e1c2bf85b3009d014600085b3085e014402a859d181231c44d58063813202e202ac013085e10b44d980510052085400481ef0b4e075c192897e806b10bc2d982850b6600d4178832b05e60e1c000812d085e01464ac8433136900d62d98013015610bc00d84bd0172394c01b4033805200240fd81d707562b72014c029006600d402d85b3088d00d60248a91006a0044406403580922a440148afd006616cc0308009002e22d46b8802d00f2004c000802900922bf401985b300c20e8c6a480b1000e2032019c0290002315c1b88b3d00b600f405740298002315c014842f006607ac5bf4033805210bc2d98142805337cc03b4001806a00cc000802308be00cc02880350002016c0198023088d00060008029006a00cc0118cc1006600d40118001089e049c06d4001806a10bc0004051801231ea000c01b005200cc011897f006a10cc4da80951286000467d80b900d601d403382d31362038c4d54029806a004c10a8033012a008c0288029002e01544a1887b190626bc67d80d900f5015600d802980a200d401980230052348a028c42f006b0124028895100aa00cc0288095001e1fd401a8101154100d601b8a1d002602ac01a802d00d2029201ac03702720d4400a889f006a2fd40df8a8e80ab01440248a9080a3012401980e7011e0572025c02319dd00ce0258abb00a200cc025ceb500360144240403380aa012c0198ad4809700f402585bf164d015600980ab1d96025a028c42f00a1012e0258ac880a302d401e8f088097006c014801b085e0222014c02301b6008c04a80370246013400480c9094218342178ad301722b7425e8035154d009e2d98013015612642748050802700a40498013004e012c02a8bb1071a0472025c04b002600a4049801f157600cc1bc4055885e012e0138013016e00a404980bb1dc1009e2d980130052024c0138379004e004c01480930169009e00980b7004e006c7704027802616cc00d842f1e25004e00985b3002605041138013816e018c0ae80710036018c05b8071004e0004009897300ea039a009c07100c601b402a80b700fe00b4013844f002600242158977055a0b2c4bc828f009501fe013806300e202dc03380e6804f01c40318027016e1a0a038c06300aa009c62b80b7017e00b40388aff12ce077c007880a80e3018c05b80bf005a01c402a801318ae00a404880090002254401b8a930146113c0df8ddf0b3a0f2c6d382591d7a015c79983c71b5209f41a8811b00fd01c603180b71521019e22a808280c710bc0094055802610bc01380b713d602dc014809118ae28dc05b8029012224ec033844f0106018a013c01318ae02dc0148091085e009c02a8a37127627b40fd8067094e28fc08a8f7f0856))) (q (q (ReplayFast.packedGroup 5 0x1d5200cc0230006017c005810c8007017c01182e30032000c01d800111b9000e00c8015000610cc02d803300be008c035817f022a051200cc01700070054001802305c610bc00c4003802a016c019805f004601ac001826509ce05f41b08a108007005401d802315ba000c0648030807710bc00a4033802a008401180e1002e005402f80210046073a00ac05f006601240118015152900ce02f8070806300840058023154e2b5c0bb8ad2802b227c00a8e90804300c40248021004600cc58b814b05f100ce011804500630124039842f009210ac0108443024e0d92010c041007600c4019802100d610ac0a58086807710bc019c041001600ec0aa802300d600cc020805903ae0c3400582e30086060c13280650115010e01d81f10b3216142c5802305c6006c03c80608077008c6784031806600c40208033085e10ac2218127091d00ce020802300fa2a54011841b01b5001e0248007008600cc0058023025207b2019c03b000e010c025806700660182033c02305c600dc61a800100c20cfc562404b885e010e003804301ce02fa021c053000f001c0118043152a010c003804a8087010c003803b00ce01b4019c43300460b8c00d8079006626d2036c067000e008c01b802b009d019e0038061804602e2021c0070016008c28b4007800e010c003842f00161a0a003c42f03f200b400380570202004c13280610b3a16645fc85851da205940cd81710546019c00d80c080cf1fd401b8a9b005602b444f406183fe07c201dc061001600ec0248ede80c300ec2178061009203940fd816901aa040408a89f880c300ec02480dc8077008c1b880cb0075017e01382e3005601d2003c06b000e012403581e680b3002c011805580c22cfa022c2e30001010e0058023198500e6011806b136100a600d89ae80170014217842d00460b8c0058adb094230bc00cc0011589002e002800b00460b8c00c8c7b01bd006601f801f00d200140118150801700142178023006a0e040028029004603aa003c023006900160c680070026002c1e38019006e33a400280d68033002c0038013078e339401580d6801f02c40164007801a003c005800700aa00b42278019000a02c406b401999ca0b2c17f400d804200440068ce5006e009c44f400b8016003e03680bc8017002c0218057089e00dc50e8ddf059e09640078a93000e0154016801900fe019a00cc2dd07b2011409784090c3638ec009400f80aa00b461c80190105002e00782dd0015003e01c809b001d00e600a800f8086015c0038055005a0164007801d116e0b7401c88bb085622fc02f82ad0025017e1eb8513060e22d2007c0590086) (ReplayFast.packedGroup 4 0xf4008800f00a90046008847b006a00dc01f80688023001409b800c801f000401e800d80060704006800f002226ac0318cfa801f000400181c1001e26b4008c01b0019003e003800d0866000c0e0850d0382000c01a81c10006003a006c001000607040038ad501b6003456282dd055a2b7405f8ad3001f02c4027400d80060704690400b806e02841af8d111549001e005800700a1002e00380031a55001e003800312da01bc0fb87b4800f000c2d9805c800710bc024800d009210bc00380850002012421780070f6a205400e880f05ba000c1568013013200b4013819f06a6029c1cf40078002012421780bd009203a40248003085e001c4b582dd055a25444bc80e71ae2003a003c0c5085e0124040809d005610bc439801d010222da001c049085610bc03d89768003005421780230016000400180191696005c04788c480030054001801f00460b8c02d8011085a001c030801b00021ef40298047009a00bc01c821b176d007e0018021004600a421780158092005467a80028033007c00140158092000c005868300920404009806b00ae000c00a8019055625a200cc049004225ca00ac01b000700dc0058023002a000c6608015085e008402f80230016005407d800302e610cc019819500322d2c0358b5f12fe144c10180250412)) (q (ReplayFast.packedGroup 1 0x341004001802600040018015006e254c15c800907162aa47a188a08003000400a8aaa8007000c008800b002b04ac00185b30021004e00180118002) (ReplayFast.packedGroup 0 0x3c001805b0001000e02480068003004c0008005026e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24397 : (runProg 6 (evenMask 217) (s24397,get4 s24397 0) p24397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h82 h89 h110 h114 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24397 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6799 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1321,(R Z7344 u89 89),Z1321,Z1321⟩,(R u112 (R u110 Z2387 110) 112),Z3830⟩,⟨⟨Z374,(R Z6912 u74 74),Z374,Z374⟩,⟨(R Z1518 u89 89),Z7469,(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R u119 (R Z2835 u115 115) 119),Z4204⟩,⟨⟨(R Z697 u46 46),(R Z7043 u74 74),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7569,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3134,Z4550⟩,⟨⟨Z1108,(R Z7230 u74 74),Z1108,Z1108⟩,⟨Z2133,(R Z7689 u89 89),Z2133,Z2133⟩,Z3510,Z6557⟩⟩,⟨⟨⟨Z141,Z6819,Z141,Z141⟩,⟨Z1394,(R (R Z7400 u82 82) u89 89),Z1394,Z1394⟩,(R u113 Z2516 113),Z3874⟩,⟨⟨(R u2 Z474 2),(R Z6947 u82 82),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1558 96),(R Z7500 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2933 113),Z4320⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7143,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7595,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3191,Z4686⟩,⟨⟨Z1159,(R Z7250 u74 74),Z1159,Z1159⟩,⟨Z2203,(R Z7715 u89 89),Z2203,Z2203⟩,Z3566,(R Z6731 u74 74)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1430 32),Z7420,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u116 (R Z2679 u115 115) 116),Z4022⟩,⟨⟨Z551,(R Z6971 u89 89),Z551,Z551⟩,⟨(R u96 Z1602 96),(R (R Z7520 u82 82) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u51 Z3016 51),Z4414⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7192 u74 74),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u110 Z1958 110),(R Z7635 u89 89),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u48 (R u32 Z3274 32) 48),Z5418⟩,⟨⟨Z1191,(R Z7273 u74 74),Z1191,Z1191⟩,⟨(R u48 Z2247 48),Z7747,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3665,(R Z6757 u74 74)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6867,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1481,(R Z7443 u89 89),Z1481,Z1481⟩,(R (R Z2757 u50 50) u53 53),Z4134⟩,⟨⟨Z622,Z6994,Z622,Z622⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7541 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3049 u115 115),Z4470⟩,⟨⟨Z1044,(R (R Z7212 u74 74) u82 82),Z1044,Z1044⟩,⟨(R u48 Z2032 48),Z7658,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3434,Z5727⟩,⟨⟨(R u96 Z1236 96),(R Z7312 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u110 Z2326 110),Z7795,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3733,(R Z6779 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6805 u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z7354,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u110 Z2399 110),Z3852⟩,⟨⟨Z391,(R Z6918 u82 82),Z391,Z391⟩,⟨(R u32 Z1530 32),Z7480,(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2840,Z4218⟩,⟨⟨(R u110 Z717 110),(R Z7082 u82 82),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1843 u52 52),(R Z7579 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3153,Z4606⟩,⟨⟨Z1129,(R Z7236 u74 74),Z1129,Z1129⟩,⟨Z2144,(R Z7695 u89 89),Z2144,Z2144⟩,Z3524,Z6715⟩⟩,⟨⟨⟨Z186,Z6827,Z186,Z186⟩,⟨Z1405,(R Z7404 u82 82),Z1405,Z1405⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3878⟩,⟨⟨(R u2 Z479 2),(R Z6951 u82 82),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1572,(R Z7504 u82 82),Z1572,Z1572⟩,Z2959,Z4338⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7176 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1923,Z7602,Z1923,Z1923⟩,(R u110 Z3201 110),Z4722⟩,⟨⟨Z1175,(R Z7256 u74 74),Z1175,Z1175⟩,⟨Z2211,(R Z7725 u89 89),Z2211,Z2211⟩,Z3615,Z6735⟩⟩,⟨⟨⟨Z247,Z6848,Z247,Z247⟩,⟨(R u96 Z1445 96),Z7425,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2714 113),Z4070⟩,⟨⟨(R Z563 u67 67),Z6975,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1606 96),(R Z7524 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z3022 u57 57),Z4434⟩,⟨⟨Z990,(R Z7197 u74 74),Z990,Z990⟩,⟨(R u110 Z1968 110),(R Z7641 u89 89),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3324,Z5435⟩,⟨⟨Z1195,(R Z7284 u74 74),Z1195,Z1195⟩,⟨(R u48 Z2255 48),Z7760,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3672,(R Z6763 u74 74)⟩⟩,⟨⟨⟨Z310,Z6882,Z310,Z310⟩,⟨Z1486,Z7448,Z1486,Z1486⟩,(R Z2782 u114 114),Z4150⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7000,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u2 Z1725 2),(R Z7547 u82 82),(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R u116 Z3080 116),Z4492⟩,⟨⟨Z1090,(R (R Z7216 u74 74) u89 89),Z1090,Z1090⟩,⟨(R u48 Z2045 48),Z7664,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3449,(R Z6221 u74 74)⟩,⟨⟨(R u96 Z1244 96),(R Z7319 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u110 Z2330 110),Z7810,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3759,Z6783⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z6809,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1371,Z7367,Z1371,Z1371⟩,(R u48 Z2405 48),Z3861⟩,⟨⟨(R u65 Z443 65),Z6934,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1534 32),(R (R Z7490 u82 82) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2865 u52 52) u55 55),Z4262⟩,⟨⟨Z747,(R Z7093 u82 82),Z747,Z747⟩,⟨(R u116 Z1854 116),(R Z7585 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3158,Z4642⟩,⟨⟨(R Z1142 u82 82),(R (R Z7240 u74 74) u89 89),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R u110 Z2167 110),(R Z7702 u89 89),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3540,(R Z6720 u89 89)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6831 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1409 u89 89),(R Z7410 u82 82),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R (R (R u51 Z2600 51) u52 52) u55 55),Z3882⟩,⟨⟨Z531,(R Z6957 u82 82),Z531,Z531⟩,⟨(R u32 Z1576 32),(R Z7510 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2988,Z4354⟩,⟨⟨Z894,(R Z7180 u74 74),Z894,Z894⟩,⟨Z1931,Z7609,Z1931,Z1931⟩,Z3211,Z4953⟩,⟨⟨(R u119 Z1181 119),(R Z7262 u74 74),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2230,Z7734,Z2230,Z2230⟩,Z3620,(R Z6749 u74 74)⟩⟩,⟨⟨⟨(R u2 Z265 2),Z6854,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1452 96),Z7431,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2724 113),Z4086⟩,⟨⟨Z588,(R Z6983 u89 89),Z588,Z588⟩,⟨(R u96 Z1644 96),(R Z7530 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3032,Z4446⟩,⟨⟨Z1021,(R (R Z7202 u74 74) u82 82),Z1021,Z1021⟩,⟨Z1977,Z7647,Z1977,Z1977⟩,Z3335,Z5439⟩,⟨⟨(R u32 Z1212 32),(R Z7291 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2295,Z7768,Z2295,Z2295⟩,Z3697,Z6767⟩⟩,⟨⟨⟨Z334,(R (R Z6903 u74 74) u82 82),Z334,Z334⟩,⟨Z1506,Z7453,Z1506,Z1506⟩,(R u119 Z2816 119),Z4164⟩,⟨⟨Z666,Z7008,Z666,Z666⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7558 u82 82),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3105,Z4518⟩,⟨⟨Z1095,(R Z7220 u74 74),Z1095,Z1095⟩,⟨Z2083,Z7670,Z2083,Z2083⟩,Z3455,Z6345⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7323,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2341,Z7826,Z2341,Z2341⟩,Z3764,Z6791⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z6815,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1376,Z7381,Z1376,Z1376⟩,(R u48 Z2409 48),Z3870⟩,⟨⟨(R u2 Z470 2),Z6939,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1548 96),(R Z7494 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2921 113),Z4294⟩,⟨⟨Z764,Z7110,Z764,Z764⟩,⟨Z1873,Z7589,Z1873,Z1873⟩,(R Z3182 u46 46),Z4662⟩,⟨⟨(R Z1147 u82 82),(R (R Z7246 u74 74) u89 89),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2189,(R Z7707 u89 89),Z2189,Z2189⟩,Z3557,Z6724⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6838 u89 89),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1414 32),Z7414,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u116 Z2674 116),Z3990⟩,⟨⟨Z544,Z6962,Z544,Z544⟩,⟨(R u32 Z1582 32),(R (R Z7514 u82 82) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2997 u114 114),Z4378⟩,⟨⟨Z941,(R (R Z7188 u74 74) u82 82),Z941,Z941⟩,⟨(R Z1950 u46 46),Z7617,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u119 Z3248 119),Z5247⟩,⟨⟨(R u119 Z1187 119),(R Z7267 u74 74),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7740,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3654,(R (R Z6753 u74 74) u89 89)⟩⟩,⟨⟨⟨Z289,Z6861,Z289,Z289⟩,⟨Z1466,(R Z7436 u89 89),Z1466,Z1466⟩,Z2748,Z4114⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6990 u89 89),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1652 96),(R Z7536 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3041,Z4454⟩,⟨⟨(R u116 Z1025 116),(R (R Z7206 u74 74) u82 82),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u119 Z2015 119),Z7652,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3393,Z5478⟩,⟨⟨(R u32 Z1221 32),(R Z7308 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2313,Z7774,Z2313,Z2313⟩,Z3704,Z6774⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6907 u74 74),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1513 u89 89),Z7460,(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R u119 Z2827 119),Z4182⟩,⟨⟨Z676,Z7028,Z676,Z676⟩,⟨(R u51 Z1782 51),(R Z7565 u82 82),(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z3121,Z4534⟩,⟨⟨Z1101,(R Z7226 u74 74),Z1101,Z1101⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7681,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3467,(R Z6407 u89 89)⟩,⟨⟨Z1312,Z7331,Z1312,Z1312⟩,(R u112 (R u110 Z2377 110) 112),Z3817,(R (R Z6795 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6801 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,(R Z7346 u89 89),Z1327,Z1327⟩,(R u112 (R u110 Z2388 110) 112),Z3831⟩,⟨⟨Z377,(R Z6914 u74 74),Z377,Z377⟩,⟨Z1519,Z7471,Z1519,Z1519⟩,(R u119 (R Z2836 u115 115) 119),Z4206⟩,⟨⟨Z705,(R Z7044 u74 74),Z705,Z705⟩,⟨(R (R Z1817 u67 67) u115 115),Z7573,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3135,Z4562⟩,⟨⟨Z1114,(R Z7231 u74 74),Z1114,Z1114⟩,⟨Z2134,(R Z7690 u89 89),Z2134,Z2134⟩,Z3517,Z6641⟩⟩,⟨⟨⟨Z161,Z6821,Z161,Z161⟩,⟨Z1395,(R Z7401 u82 82),Z1395,Z1395⟩,(R u113 Z2517 113),Z3875⟩,⟨⟨(R u2 Z476 2),(R (R Z6948 u82 82) u89 89),(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1559 96),(R (R Z7501 u82 82) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2936 113),Z4326⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7153,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1919,Z7596,Z1919,Z1919⟩,(R u110 Z3192 110),Z4702⟩,⟨⟨Z1160,(R Z7252 u74 74),Z1160,Z1160⟩,⟨Z2204,(R Z7716 u89 89),Z2204,Z2204⟩,Z3572,Z6732⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6845,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1432 32),Z7421,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u119 (R u113 Z2708 113) 119),Z4030⟩,⟨⟨Z557,Z6972,Z557,Z557⟩,⟨(R u96 Z1603 96),(R (R Z7521 u82 82) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u51 Z3017 51),Z4422⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7193 u74 74),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u110 Z1959 110),(R Z7636 u89 89),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u48 (R u32 Z3280 32) 48),Z5432⟩,⟨⟨(R u119 Z1192 119),(R Z7275 u74 74),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2249 48),Z7749,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3666,(R Z6759 u74 74)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6868,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1483,Z7444,Z1483,Z1483⟩,(R (R Z2759 u50 50) u53 53),Z4138⟩,⟨⟨Z628,Z6996,Z628,Z628⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7543 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3051 u115 115),Z4478⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7213 u74 74) u82 82),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2035 48),Z7659,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3445,(R Z6035 u74 74)⟩,⟨⟨(R u96 Z1238 96),(R Z7313 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u110 Z2327 110),Z7796,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3735,Z6780⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6806,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z7355,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u48 Z2402 48),Z3854⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6919,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1531 32),Z7482,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2861 u52 52) u55 55),Z4234⟩,⟨⟨Z724,(R Z7083 u82 82),Z724,Z724⟩,⟨(R Z1844 u52 52),(R Z7580 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3155,Z4610⟩,⟨⟨Z1131,(R Z7237 u74 74),Z1131,Z1131⟩,⟨Z2145,(R Z7696 u89 89),Z2145,Z2145⟩,Z3525,(R Z6717 u82 82)⟩⟩,⟨⟨⟨Z187,Z6828,Z187,Z187⟩,⟨Z1406,(R Z7406 u82 82),Z1406,Z1406⟩,(R u51 (R u49 Z2589 49) 51),Z3879⟩,⟨⟨Z512,(R Z6952 u82 82),Z512,Z512⟩,⟨(R u32 Z1573 32),(R Z7505 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2965,Z4342⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7177 u74 74) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,Z7603,Z1924,Z1924⟩,(R u110 Z3203 110),Z4730⟩,⟨⟨Z1177,(R Z7257 u74 74),Z1177,Z1177⟩,⟨Z2212,(R Z7726 u89 89),Z2212,Z2212⟩,Z3617,Z6736⟩⟩,⟨⟨⟨Z261,Z6849,Z261,Z261⟩,⟨(R u96 Z1446 96),Z7426,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u119 (R u113 Z2718 113) 119),Z4072⟩,⟨⟨(R Z564 u67 67),Z6977,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1608 96),(R Z7526 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3026,Z4438⟩,⟨⟨Z991,(R Z7199 u74 74),Z991,Z991⟩,⟨Z1969,Z7643,Z1969,Z1969⟩,Z3326,Z5436⟩,⟨⟨(R u32 Z1203 32),(R Z7285 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2259 48),Z7761,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3675,Z6764⟩⟩,⟨⟨⟨Z320,(R Z6887 u82 82),Z320,Z320⟩,⟨Z1500,Z7450,Z1500,Z1500⟩,(R Z2783 u114 114),Z4154⟩,⟨⟨Z656,Z7001,Z656,Z656⟩,⟨(R u2 Z1730 2),(R Z7549 u82 82),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R u116 Z3087 116),Z4494⟩,⟨⟨Z1091,(R Z7217 u74 74),Z1091,Z1091⟩,⟨(R u48 Z2047 48),Z7665,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3451,(R Z6223 u74 74)⟩,⟨⟨(R u96 Z1245 96),Z7320,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u110 Z2331 110),Z7811,(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3760,Z6784⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z6810,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1373,Z7368,Z1373,Z1373⟩,(R u48 Z2406 48),Z3866⟩,⟨⟨(R u65 Z447 65),(R Z6935 u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1535 32),(R Z7491 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2866 u52 52),Z4270⟩,⟨⟨Z748,Z7097,Z748,Z748⟩,⟨(R u116 Z1860 116),(R Z7586 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3163,Z4652⟩,⟨⟨(R Z1143 u82 82),(R (R Z7241 u74 74) u89 89),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u110 Z2168 110),(R Z7703 u89 89),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3543,Z6721⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6832 u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1410 u89 89),Z7411,(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u116 Z2671 116),Z3885⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6958 u82 82),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z7511 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2993 u114 114),Z4362⟩,⟨⟨(R u2 Z900 2),(R Z7181 u74 74),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1934,Z7611,Z1934,Z1934⟩,Z3234,Z4959⟩,⟨⟨(R u119 Z1184 119),(R Z7263 u74 74),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2231,Z7736,Z2231,Z2231⟩,Z3632,(R (R Z6750 u74 74) u82 82)⟩⟩,⟨⟨⟨Z267,Z6856,Z267,Z267⟩,⟨(R u96 Z1456 96),Z7433,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2725 113),Z4094⟩,⟨⟨Z591,(R Z6984 u89 89),Z591,Z591⟩,⟨(R u96 Z1645 96),(R Z7531 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3035,Z4448⟩,⟨⟨(R u116 Z1022 116),(R (R Z7203 u74 74) u82 82),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1990,Z7649,Z1990,Z1990⟩,Z3337,Z5440⟩,⟨⟨(R u32 Z1216 32),(R Z7293 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2307,Z7769,Z2307,Z2307⟩,Z3699,Z6769⟩⟩,⟨⟨⟨Z335,(R Z6904 u74 74),Z335,Z335⟩,⟨Z1507,Z7454,Z1507,Z1507⟩,(R u119 Z2821 119),Z4170⟩,⟨⟨Z669,Z7011,Z669,Z669⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7559 u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3108,Z4522⟩,⟨⟨Z1096,(R Z7222 u74 74),Z1096,Z1096⟩,⟨Z2084,Z7671,Z2084,Z2084⟩,Z3456,Z6347⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7325,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R Z2347 u111 111),Z3787,Z6792⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z6816,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1378,Z7397,Z1378,Z1378⟩,(R u48 Z2411 48),Z3871⟩,⟨⟨Z471,Z6941,Z471,Z471⟩,⟨(R u96 Z1549 96),(R Z7496 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2924 113),Z4306⟩,⟨⟨Z767,Z7129,Z767,Z767⟩,⟨(R (R Z1892 u33 33) u53 53),Z7590,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z3184 u46 46),Z4666⟩,⟨⟨Z1148,(R (R Z7247 u74 74) u89 89),Z1148,Z1148⟩,⟨Z2192,(R Z7709 u89 89),Z2192,Z2192⟩,Z3559,Z6726⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6839,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1424 32),Z7415,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3998⟩,⟨⟨Z545,Z6966,Z545,Z545⟩,⟨(R u96 Z1599 96),(R (R Z7515 u82 82) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2999,Z4386⟩,⟨⟨(R u51 Z943 51),(R Z7189 u74 74),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u110 Z1955 110),Z7624,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u119 Z3252 119),Z5265⟩,⟨⟨Z1188,(R Z7269 u74 74),Z1188,Z1188⟩,⟨(R (R Z2238 u108 108) u111 111),Z7741,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3658,(R Z6754 u74 74)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6862,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1477,(R Z7437 u89 89),Z1477,Z1477⟩,Z2749,Z4122⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6991 u89 89),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7537 u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3044,Z4458⟩,⟨⟨(R u116 Z1035 116),(R (R Z7207 u74 74) u82 82),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2016,Z7653,Z2016,Z2016⟩,Z3395,Z5537⟩,⟨⟨(R u96 Z1229 96),(R (R Z7309 u82 82) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2314,Z7775,Z2314,Z2314⟩,Z3706,Z6776⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6908 u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1514 u89 89),Z7461,(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u119 Z2829 119),Z4186⟩,⟨⟨Z692,Z7030,Z692,Z692⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7566 u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z3128 u57 57),Z4536⟩,⟨⟨Z1102,(R (R Z7227 u74 74) u89 89),Z1102,Z1102⟩,⟨Z2116,Z7686,Z2116,Z2116⟩,Z3488,Z6489⟩,⟨⟨Z1315,Z7333,Z1315,Z1315⟩,(R u112 (R u110 Z2378 110) 112),Z3823,(R Z6796 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z6803 u82 82),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1333,(R Z7351 u89 89),Z1333,Z1333⟩,(R u112 (R u110 Z2389 110) 112),Z3842⟩,⟨⟨Z379,(R Z6915 u74 74),Z379,Z379⟩,⟨(R u32 Z1520 32),Z7472,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 (R Z2838 u115 115) 119),Z4210⟩,⟨⟨(R u110 Z706 110),Z7066,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1818,Z7576,Z1818,Z1818⟩,Z3137,Z4594⟩,⟨⟨Z1121,(R Z7233 u74 74),Z1121,Z1121⟩,⟨Z2135,(R Z7692 u89 89),Z2135,Z2135⟩,Z3521,Z6713⟩⟩,⟨⟨⟨Z184,Z6824,Z184,Z184⟩,⟨Z1403,(R Z7402 u82 82),Z1403,Z1403⟩,(R u113 Z2518 113),Z3876⟩,⟨⟨(R u2 Z477 2),(R Z6949 u82 82),(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1560 96),(R Z7502 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2946,Z4330⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7174 u74 74) u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1920,Z7597,Z1920,Z1920⟩,Z3193,Z4706⟩,⟨⟨(R Z1172 u55 55),(R Z7254 u74 74),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2205,(R Z7717 u89 89),Z2205,Z2205⟩,Z3613,Z6733⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6846,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1440 96),Z7422,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2712 113),Z4050⟩,⟨⟨(R Z560 u67 67),Z6973,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1604 96),(R Z7522 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3018,Z4426⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7194 u74 74),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1960,(R Z7638 u89 89),Z1960,Z1960⟩,(R u48 (R u32 Z3283 32) 48),Z5433⟩,⟨⟨(R u119 Z1193 119),(R Z7276 u74 74),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2253 48),Z7751,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3668,(R Z6761 u74 74)⟩⟩,⟨⟨⟨Z300,Z6875,Z300,Z300⟩,⟨Z1484,Z7445,Z1484,Z1484⟩,Z2775,Z4142⟩,⟨⟨Z634,Z6998,Z634,Z634⟩,⟨Z1712,(R Z7544 u82 82),Z1712,Z1712⟩,Z3075,Z4486⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7214 u74 74) u82 82),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2041 48),Z7660,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3446,(R Z6193 u74 74)⟩,⟨⟨(R u96 Z1241 96),(R Z7315 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u110 Z2328 110),Z7801,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3756,Z6781⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6807 u89 89),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1360,Z7359,Z1360,Z1360⟩,(R u48 Z2403 48),Z3859⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z6932 u82 82),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1532 32),Z7487,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2862 u52 52) u55 55),Z4246⟩,⟨⟨Z735,(R Z7085 u82 82),Z735,Z735⟩,⟨(R u116 Z1847 116),(R Z7581 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3156,Z4614⟩,⟨⟨Z1137,(R (R Z7238 u74 74) u89 89),Z1137,Z1137⟩,⟨Z2146,(R Z7698 u89 89),Z2146,Z2146⟩,Z3531,Z6718⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6829 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1407 u89 89),(R Z7408 u82 82),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u51 (R u49 Z2590 49) 51),Z3880⟩,⟨⟨Z518,(R Z6954 u82 82),Z518,Z518⟩,⟨(R u32 Z1574 32),(R Z7507 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2971 u50 50) u57 57),Z4346⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7178 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1925,Z7604,Z1925,Z1925⟩,(R u110 Z3204 110),Z4800⟩,⟨⟨(R u119 Z1178 119),(R Z7258 u74 74),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2214,(R Z7731 u89 89),Z2214,Z2214⟩,Z3618,Z6738⟩⟩,⟨⟨⟨Z262,Z6851,Z262,Z262⟩,⟨(R u96 Z1450 96),Z7427,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u119 (R u113 Z2719 113) 119),Z4078⟩,⟨⟨Z565,Z6981,Z565,Z565⟩,⟨(R u32 Z1642 32),(R Z7528 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3028,Z4442⟩,⟨⟨Z992,(R Z7200 u74 74),Z992,Z992⟩,⟨(R u110 Z1970 110),Z7644,(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3328,Z5437⟩,⟨⟨(R u32 Z1206 32),(R Z7286 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2261 48),Z7766,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3680,(R Z6765 u82 82)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6896,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1501,Z7451,Z1501,Z1501⟩,(R Z2785 u114 114),Z4158⟩,⟨⟨Z657,Z7004,Z657,Z657⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7550 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u116 Z3093 116),Z4496⟩,⟨⟨Z1093,(R Z7218 u74 74),Z1093,Z1093⟩,⟨(R u48 Z2048 48),Z7666,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3452,(R Z6237 u82 82)⟩,⟨⟨(R u96 Z1247 96),(R Z7321 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2339,Z7824,Z2339,Z2339⟩,Z3762,Z6785⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z6811,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1374,Z7375,Z1374,Z1374⟩,(R u48 Z2407 48),Z3868⟩,⟨⟨(R u65 Z450 65),Z6937,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),(R Z7492 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u119 (R u116 Z2867 116) 119),Z4278⟩,⟨⟨Z749,Z7098,Z749,Z749⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7587 u89 89),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z3179 u46 46),Z4654⟩,⟨⟨(R Z1144 u82 82),(R (R Z7243 u74 74) u89 89),(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨Z2170,(R Z7704 u89 89),Z2170,Z2170⟩,Z3553,Z6722⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6836 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1412 u89 89),(R Z7412 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u116 Z2672 116),Z3886⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6960 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7512 u82 82) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2994 u114 114),Z4366⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7185 u74 74),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1943,Z7615,Z1943,Z1943⟩,(R Z3235 u55 55),Z5089⟩,⟨⟨Z1185,(R Z7264 u74 74),Z1185,Z1185⟩,⟨Z2235,Z7738,Z2235,Z2235⟩,Z3635,(R Z6751 u74 74)⟩⟩,⟨⟨⟨Z277,Z6858,Z277,Z277⟩,⟨(R u96 Z1457 96),(R Z7434 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2726 113),Z4096⟩,⟨⟨Z599,(R Z6987 u89 89),Z599,Z599⟩,⟨(R u96 Z1648 96),(R Z7532 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3037,Z4450⟩,⟨⟨Z1023,(R (R (R Z7204 u74 74) u82 82) u89 89),Z1023,Z1023⟩,⟨(R Z2001 u55 55),Z7650,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3339,Z5441⟩,⟨⟨(R u32 Z1218 32),Z7297,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2309,Z7771,Z2309,Z2309⟩,Z3701,Z6770⟩⟩,⟨⟨⟨Z336,(R Z6905 u74 74),Z336,Z336⟩,⟨Z1508,Z7458,Z1508,Z1508⟩,(R u119 Z2822 119),Z4174⟩,⟨⟨Z670,Z7015,Z670,Z670⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7560 u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3109,Z4526⟩,⟨⟨Z1099,(R Z7224 u74 74),Z1099,Z1099⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7672,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3458,(R Z6367 u82 82)⟩,⟨⟨Z1307,Z7327,Z1307,Z1307⟩,(R u112 (R u110 Z2375 110) 112),Z3810,(R Z6793 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z6817,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1380,(R Z7398 u82 82),Z1380,Z1380⟩,(R u48 (R Z2471 u46 46) 48),Z3872⟩,⟨⟨Z472,Z6945,Z472,Z472⟩,⟨(R u96 Z1556 96),(R Z7498 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2927 113),Z4314⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7135,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7592,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3189,Z4674⟩,⟨⟨Z1149,(R Z7248 u74 74),Z1149,Z1149⟩,⟨Z2200,(R Z7711 u89 89),Z2200,Z2200⟩,Z3560,Z6729⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6840,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1425 32),Z7416,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4006⟩,⟨⟨Z548,Z6968,Z548,Z548⟩,⟨(R u96 Z1600 96),(R (R Z7517 u82 82) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3005,Z4394⟩,⟨⟨(R u51 Z945 51),(R Z7190 u74 74),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1956,(R Z7633 u89 89),Z1956,Z1956⟩,(R u119 Z3255 119),Z5267⟩,⟨⟨(R u119 Z1189 119),(R Z7270 u74 74),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z2241 u111 111),Z7745,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3661,(R Z6755 u74 74)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6864,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1479,(R Z7439 u89 89),Z1479,Z1479⟩,Z2754,Z4126⟩,⟨⟨Z618,Z6992,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7538 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3046 u115 115),Z4462⟩,⟨⟨(R Z1036 u82 82),(R (R Z7208 u74 74) u82 82),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u119 Z2019 119),Z7655,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3424,Z5687⟩,⟨⟨(R u96 Z1232 96),(R Z7310 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2315,Z7780,Z2315,Z2315⟩,Z3716,Z6777⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6909 u74 74),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1515 u89 89),Z7465,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u119 Z2833 119),Z4194⟩,⟨⟨(R Z694 u46 46),(R (R Z7039 u74 74) u82 82),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1796,(R Z7567 u89 89),Z1796,Z1796⟩,(R (R Z3130 u53 53) u57 57),Z4538⟩,⟨⟨Z1105,(R Z7228 u74 74),Z1105,Z1105⟩,⟨Z2121,Z7687,Z2121,Z2121⟩,Z3493,(R Z6529 u89 89)⟩,⟨⟨Z1316,Z7334,Z1316,Z1316⟩,(R u112 (R u110 Z2385 110) 112),Z3827,(R Z6797 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z6804 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z7353,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u112 (R u110 Z2390 110) 112),Z3848⟩,⟨⟨Z380,(R Z6916 u74 74),Z380,Z380⟩,⟨(R u32 Z1522 32),Z7473,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u119 (R Z2839 u115 115) 119),Z4212⟩,⟨⟨(R u110 Z707 110),(R Z7068 u82 82),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1840,(R Z7578 u89 89),Z1840,Z1840⟩,Z3152,Z4602⟩,⟨⟨Z1124,(R Z7235 u74 74),Z1124,Z1124⟩,⟨Z2136,(R Z7694 u89 89),Z2136,Z2136⟩,Z3522,(R Z6714 u74 74)⟩⟩,⟨⟨⟨Z185,Z6826,Z185,Z185⟩,⟨Z1404,(R Z7403 u82 82),Z1404,Z1404⟩,(R u113 Z2519 113),Z3877⟩,⟨⟨Z478,(R Z6950 u82 82),Z478,Z478⟩,⟨(R u96 Z1561 96),(R Z7503 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2958,Z4334⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7175 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1922,Z7598,Z1922,Z1922⟩,(R u110 Z3194 110),Z4708⟩,⟨⟨(R Z1173 u55 55),(R Z7255 u74 74),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2209,(R Z7724 u89 89),Z2209,Z2209⟩,Z3614,(R Z6734 u82 82)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1444 96),Z7424,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2713 113),Z4062⟩,⟨⟨(R Z562 u67 67),Z6974,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1605 96),(R Z7523 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u51 Z3019 51),Z4430⟩,⟨⟨Z989,(R Z7195 u74 74),Z989,Z989⟩,⟨(R u110 Z1967 110),(R Z7640 u89 89),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u48 (R u32 Z3284 32) 48),Z5434⟩,⟨⟨(R u119 Z1194 119),(R Z7277 u74 74),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2254 48),Z7753,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3670,(R Z6762 u74 74)⟩⟩,⟨⟨⟨Z308,Z6881,Z308,Z308⟩,⟨Z1485,Z7446,Z1485,Z1485⟩,(R Z2781 u114 114),Z4146⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6999,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1723,(R Z7545 u82 82),Z1723,Z1723⟩,(R Z3078 u52 52),Z4490⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7215 u74 74),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2044 48),Z7662,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3447,(R Z6205 u74 74)⟩,⟨⟨(R u96 Z1242 96),(R Z7318 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u110 Z2329 110),Z7802,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3758,(R Z6782 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z6808,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1362,Z7360,Z1362,Z1362⟩,(R u48 Z2404 48),Z3860⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6933,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1533 32),(R Z7489 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2864 u55 55),Z4254⟩,⟨⟨Z737,(R Z7086 u82 82),Z737,Z737⟩,⟨Z1848,(R Z7583 u89 89),Z1848,Z1848⟩,Z3157,Z4618⟩,⟨⟨Z1141,(R (R Z7239 u74 74) u89 89),Z1141,Z1141⟩,⟨Z2156,(R Z7700 u89 89),Z2156,Z2156⟩,Z3536,Z6719⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6830 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1408 u89 89),(R Z7409 u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u51 (R u49 Z2591 49) 51),Z3881⟩,⟨⟨Z519,(R Z6956 u82 82),Z519,Z519⟩,⟨(R u32 Z1575 32),(R Z7509 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2973,Z4350⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7179 u74 74),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1930,Z7605,Z1930,Z1930⟩,(R Z3206 u128 128),Z4854⟩,⟨⟨Z1180,(R Z7260 u74 74),Z1180,Z1180⟩,⟨Z2229,Z7733,Z2229,Z2229⟩,Z3619,(R Z6748 u74 74)⟩⟩,⟨⟨⟨(R u2 Z264 2),Z6853,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u96 Z1451 96),Z7429,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u119 (R u113 Z2720 113) 119),Z4080⟩,⟨⟨Z567,(R Z6982 u89 89),Z567,Z567⟩,⟨(R u96 Z1643 96),(R Z7529 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3031,Z4444⟩,⟨⟨(R Z1015 u52 52),(R Z7201 u74 74),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1973 u104 104),Z7645,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3333,Z5438⟩,⟨⟨(R u32 Z1210 32),(R Z7290 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2266,Z7767,Z2266,Z2266⟩,Z3688,Z6766⟩⟩,⟨⟨⟨Z329,(R Z6902 u74 74),Z329,Z329⟩,⟨Z1502,Z7452,Z1502,Z1502⟩,(R u119 Z2815 119),Z4162⟩,⟨⟨Z665,Z7006,Z665,Z665⟩,⟨Z1749,(R Z7551 u82 82),Z1749,Z1749⟩,(R (R Z3101 u108 108) u128 128),Z4506⟩,⟨⟨Z1094,(R Z7219 u74 74),Z1094,Z1094⟩,⟨(R u48 Z2050 48),Z7668,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3454,(R Z6307 u89 89)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7322,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2340,Z7825,Z2340,Z2340⟩,Z3763,Z6786⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z6813,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1375,Z7380,Z1375,Z1375⟩,(R u48 Z2408 48),Z3869⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6938,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1547 96),(R Z7493 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u119 Z2870 119),Z4286⟩,⟨⟨Z761,Z7099,Z761,Z761⟩,⟨Z1871,Z7588,Z1871,Z1871⟩,(R Z3181 u46 46),Z4658⟩,⟨⟨(R Z1146 u82 82),(R (R Z7245 u74 74) u89 89),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R u110 Z2179 110),(R Z7705 u89 89),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3555,Z6723⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6837 u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1413,Z7413,Z1413,Z1413⟩,(R u116 Z2673 116),Z3978⟩,⟨⟨Z541,Z6961,Z541,Z541⟩,⟨(R u32 Z1581 32),(R (R Z7513 u82 82) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2996 u114 114),Z4370⟩,⟨⟨Z936,(R Z7186 u74 74),Z936,Z936⟩,⟨(R Z1948 u46 46),Z7616,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z3236 u55 55),Z5209⟩,⟨⟨Z1186,(R Z7265 u74 74),Z1186,Z1186⟩,⟨(R (R Z2236 u108 108) u111 111),Z7739,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3644,(R Z6752 u74 74)⟩⟩,⟨⟨⟨Z287,Z6860,Z287,Z287⟩,⟨(R u96 Z1458 96),(R Z7435 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2734,Z4102⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z6989 u89 89),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1649 96),(R Z7534 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3038,Z4452⟩,⟨⟨(R u116 Z1024 116),(R (R Z7205 u74 74) u82 82),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z2002 u55 55),Z7651,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3388,Z5442⟩,⟨⟨(R u32 Z1219 32),(R Z7307 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2312,Z7773,Z2312,Z2312⟩,Z3703,Z6772⟩⟩,⟨⟨⟨Z346,(R (R Z6906 u74 74) u89 89),Z346,Z346⟩,⟨Z1512,Z7459,Z1512,Z1512⟩,(R u119 Z2823 119),Z4178⟩,⟨⟨Z671,Z7017,Z671,Z671⟩,⟨Z1770,(R Z7564 u82 82),Z1770,Z1770⟩,Z3115,Z4530⟩,⟨⟨Z1100,(R Z7225 u74 74),Z1100,Z1100⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7679,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3460,(R Z6405 u89 89)⟩,⟨⟨Z1311,Z7330,Z1311,Z1311⟩,(R u112 (R u110 Z2376 110) 112),Z3813,(R Z6794 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6818 u89 89),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1381,(R Z7399 u82 82),Z1381,Z1381⟩,(R u113 Z2515 113),Z3873⟩,⟨⟨(R u2 Z473 2),(R Z6946 u82 82),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1557 96),(R Z7499 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2930 113),Z4318⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7142,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7594,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u110 Z3190 110),Z4676⟩,⟨⟨Z1151,(R Z7249 u74 74),Z1151,Z1151⟩,⟨Z2201,(R Z7713 u89 89),Z2201,Z2201⟩,Z3561,Z6730⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6841,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1426 32),Z7418,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4014⟩,⟨⟨Z550,Z6969,Z550,Z550⟩,⟨(R u96 Z1601 96),(R (R Z7519 u82 82) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u51 Z3007 51),Z4402⟩,⟨⟨(R Z984 u115 115),(R (R Z7191 u74 74) u89 89),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1957,(R Z7634 u89 89),Z1957,Z1957⟩,(R (R Z3260 u111 111) u128 128),Z5314⟩,⟨⟨(R u119 Z1190 119),(R Z7271 u74 74),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2243 48),Z7746,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3663,(R Z6756 u74 74)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6866,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1480,(R Z7441 u89 89),Z1480,Z1480⟩,(R (R Z2756 u50 50) u53 53),Z4130⟩,⟨⟨Z621,Z6993,Z621,Z621⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7539 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3047 u115 115),Z4466⟩,⟨⟨Z1042,(R (R Z7210 u74 74) u82 82),Z1042,Z1042⟩,⟨(R u119 Z2022 119),Z7657,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3433,Z5693⟩,⟨⟨(R u96 Z1235 96),(R Z7311 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2319 u46 46),Z7781,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3725,Z6778⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6910 u74 74),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1517 u89 89),Z7467,(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R u119 (R Z2834 u115 115) 119),Z4202⟩,⟨⟨(R Z695 u46 46),(R Z7040 u74 74),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7568,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z3131 u53 53) u57 57),Z4546⟩,⟨⟨Z1107,(R Z7229 u74 74),Z1107,Z1107⟩,⟨Z2131,(R Z7688 u89 89),Z2131,Z2131⟩,Z3495,Z6541⟩,⟨⟨Z1317,Z7335,Z1317,Z1317⟩,(R u112 (R u110 Z2386 110) 112),Z3829,(R Z6798 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24397 ok24397)
