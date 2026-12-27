import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37153 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3293515) (lf 115462009143366) (lf 1204359)) (node (lf 11879686285) (lf 8855355975473992138780) (lf 11879686285) (lf 11879686285)) (node (lf 59928820162635) (lf 9298140911126400680014) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 9076536751577721241612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87420906365063) (lf 3342715) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 8855274917277769089064) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 1157559254048997388) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 9224434964440348983310) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454280) (lf 9150512881256066826256) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622825) (lf 9298239972726016966702) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1157533966891794468) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663513274) (lf 1126029657402867732) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 3557105701) (lf 6715425574329711493144) (lf 3557105701) (lf 3557105701)) (node (lf 17114325151) (lf 9150485882748046737466) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 1157559260491448428) (lf 17114587355) (lf 17114587355)) (node (lf 3211543) (lf 97867541135396) (lf 3211543) (lf 3211543)))) (node (node (node (lf 891803995215036551) (lf 3359067) (lf 134155988795496) (lf 891803995215036551)) (node (lf 11142112670088899641358) (lf 7895963155152276619294) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854109071898132620) (lf 8855419057754612645974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751531) (lf 8707773006888699510796) (lf 8523751531) (lf 8523751531))) (node (node (lf 26939175854093) (lf 878300893987373086) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460787) (lf 9150548923247225389096) (lf 134702859460787) (lf 134702859460787)) (node (lf 12544200349672429731860) (lf 1157562552718147598) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204444672231) (lf 747687700647411732) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 102815008776339) (lf 8855139800492854706200) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528610995) (lf 7896161325630509187124) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139083) (lf 1157560355305472038) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131196) (lf 891810587452260374) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338443943) (lf 9150404799263056248856) (lf 127005338443943) (lf 127005338443943)) (node (lf 2105529) (lf 9150566947541339553850) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 9126969352) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 9002902910864219226148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261243017) (lf 3211625) (lf 9076861044835752968266) (lf 110512261243017)) (node (lf 7583703057) (lf 9298077834343338311710) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728646) (lf 9372063014101892137072) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7584194609) (lf 1107963581577723918) (lf 7584194609) (lf 7584194609))) (node (node (lf 7674638256168252833928) (lf 1144021519950659638) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161687) (lf 8855419034664868462636) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 141304022384660) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 945853783786012692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736230924) (lf 9371657641756916432920) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 7896044233139708969014) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 17248632906) (lf 1810525) (lf 1810525)) (node (lf 1153061709118423230) (lf 1044946171204288534) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 57728185999399) (lf 9298059816646293913624) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 8855401035659521736776) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 7305712368694143107080) (lf 16577781927) (lf 16577781927)) (node (lf 3440941) (lf 115459861659686) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112711552966797) (lf 3211639) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171806259) (lf 7600842277067709333544) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 1157552656710696968) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 7748371179367729233934) (lf 16846315699) (lf 16846315699))) (node (node (lf 47832447000599) (lf 1144052856904466556) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 7600977388355065577518) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 1157516374034399258) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827377979451) (lf 1062958370958917652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122608365592731) (lf 7379472332187444281368) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 7896161326730020814902) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1157562556476244038) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 129752707727386) (lf 3416479) (lf 3416479))) (node (node (lf 6789194545579406164104) (lf 8855419023669752184856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 8855419052257054507084) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 76967290503180) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 115460666966066) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 106505) (lf 3490125) (lf 137452242026566) (lf 106505)) (node (lf 15906218149) (lf 9298113862040845713436) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 9372026966613175435342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 8707610877302113878028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198713999) (lf 3441021) (lf 113811198713999) (lf 113811198713999)) (node (lf 29140480991253) (lf 7896107275837910876200) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361377491) (lf 1157509776159227918) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513849524) (lf 108856348950548) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 50031738724379) (lf 9372026932528314974224) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 9372080992216517935150) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 1157559255659610148) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 801730896981164054) (lf 2072701) (lf 2072701))) (node (node (lf 98967590600869) (lf 7896017195049270280216) (lf 98967590600869) (lf 98967590600869)) (node (lf 466993) (lf 7896134307331279798330) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 1157562559563251828) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 9224173767756588924964) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 135255768875116) (lf 4899086345)) (node (lf 12819226791) (lf 9371729702649489375262) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 9150666042126304673878) (lf 5436465227) (lf 5436465227)) (node (lf 8523751471) (lf 9224416948942327840780) (lf 8523751471) (lf 8523751471))) (node (node (lf 82208726765350394861289480) (lf 981891932693938220) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 846777897163571364) (lf 9150566937645734903848) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134704738771155) (lf 141298250317844) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805995245751) (lf 909817289648668692) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 837756402579759250) (lf 6641539518842936737816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856947) (lf 9298113875234985246772) (lf 16845856947) (lf 16845856947)) (node (lf 138003676356811) (lf 17248436274) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 1125997771565187094) (lf 2089087) (lf 2089087))) (node (node (lf 100617059360903) (lf 7600896311467144855576) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 1044909887320129544) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 8707773020082839044132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900812294652502150) (lf 3244399) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16174686383) (lf 9150512888952648220702) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378695822) (lf 141300532297761) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011597586608) (lf 747675606019391502) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 115460667555987) (lf 1144026468625399884) (lf 115460667555987) (lf 115460667555987)) (node (lf 135802102669491) (lf 9372062976718496792620) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 141299189956630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 1125997771565187092) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990895282853224602) (lf 6862945483724127797272) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107373) (lf 8855337975369133785142) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 17248911468) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 1108000964973576214) (lf 1056893) (lf 1056893))) (node (node (lf 89464347826477860678565896) (lf 7822347312344609701912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486466157489772093634) (lf 8855419050058031251528) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 111059801817096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 135251071254566) (lf 3195187) (lf 3195187)))) (node (node (node (lf 918828892453732493) (lf 3375481) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816485367955) (lf 9150368779262130241576) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027432137) (lf 1157503178955145228) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 9076545759876487626766) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033067543) (lf 8855148803294062952464) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639449) (lf 7896134300734210031662) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 1157536165243994138) (lf 5973401685) (lf 5973401685)) (node (lf 69827243630683) (lf 945866977925742612) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 8191210140627843104910) (lf 6715398552731947221016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 9150548930943806783542) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1157559258209747018) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034107016) (lf 9372062965723380514840) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 9298239989218691383372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621465768) (lf 9395404812) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522881) (lf 135251876560946) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 303117) (lf 3227987) (lf 134153975529546) (lf 303117)) (node (lf 97318390243469) (lf 9371927859933582409756) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629963) (lf 9371909876321398472788) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788191944845393964) (lf 111060070252556) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987297813) (lf 9371864816135868874792) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056162730178) (lf 17248141326) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511223) (lf 134148203397140) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1270064576834273307) (lf 5829873772398985314328) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 94905178124558541550665754) (lf 8855256909476329340980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978123) (lf 1157522971909570598) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 1044925280483049494) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 9371756720948718764056) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 9298086856935755857978) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 8707493781512778776584) (lf 761937) (lf 761937)) (node (lf 3195163) (lf 127554355527716) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 9224281872839343685702) (lf 40133852274697)) (node (lf 855780697969049742) (lf 7527091324072197799966) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302214671) (lf 9372062999808240975958) (lf 5302214671) (lf 5302214671)) (node (lf 8523472943) (lf 693632409685622798) (lf 8523472943) (lf 8523472943))) (node (node (lf 79724190736521) (lf 954870335466537012) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319574692) (lf 9372026945722454507560) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134154915848402) (lf 1318932) (lf 134154915848402) (lf 134154915848402)) (node (lf 135805189939383) (lf 909818389160312852) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 981886983952621714) (lf 7526983234382605828120) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548349) (lf 9150566944242804670516) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 1157552659529269298) (lf 138003407855771) (lf 138003407855771)) (node (lf 8523800671) (lf 15570108438) (lf 8523800671) (lf 8523800671))) (node (node (lf 1035927981531660455) (lf 9371783742546483036184) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 47834058006599) (lf 8855355999663247949896) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 9126985736) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 9076743930354720194596) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5167521805) (lf 3342703) (lf 5167521805) (lf 5167521805)) (node (lf 11879653521) (lf 9298140884738121613342) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1157503178686709768) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 6125012664882062114830) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556974613) (lf 1117009268907638868) (lf 3556974613) (lf 3556974613)) (node (lf 135801968418983) (lf 7600878309163263246382) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 141301337702422) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 15570108436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 17044242358287) (lf 7822176175558769311768) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058205) (lf 8855355989767643299894) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 17249026170) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 7748371185964799000602) (lf 2105597) (lf 2105597))) (node (node (lf 128104447402149) (lf 9150512885654113337368) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 9372062992111659581512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361844068098120) (lf 134149546344456) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391797) (lf 8707773021182350671910) (lf 3391797) (lf 3391797)))) (node (node (node (lf 25840603766799) (lf 3473785) (lf 25840603766799) (lf 25840603766799)) (node (lf 133603213631667) (lf 7379517376979811090472) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399313) (lf 1157516373094875148) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 108861181181966) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 84628054252200188107210772) (lf 7896026197850478526480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 9298086850338686091310) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 1157559254988521498) (lf 5973385289) (lf 5973385289)) (node (lf 13946306041455445885018) (lf 1107996566926999572) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 9298140897932261146678) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 1157554860700041298) (lf 8523604059) (lf 8523604059)) (node (lf 3260687) (lf 91270471270436) (lf 3260687) (lf 3260687))) (node (node (lf 1425580) (lf 7822230220953321111580) (lf 1425580) (lf 1425580)) (node (lf 1486246157188956235) (lf 9372081008709192351820) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 893035) (lf 1107962482066096140) (lf 893035) (lf 893035)) (node (lf 3260743) (lf 9002902918560800620594) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 13355786375) (lf 3391829) (lf 129756465823826) (lf 13355786375)) (node (lf 1433647) (lf 9372080982320913285148) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 9372026969911710318676) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554573168812) (lf 134149814779916) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 927837191354318991) (lf 878297595049787416) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93091568025198314593222676) (lf 9298086847040151207976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 1157552657113350158) (lf 1744981) (lf 1744981)) (node (lf 1684415537923153974) (lf 891797393312530452) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120407194837147) (lf 6715317487938654404632) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393267) (lf 8043618184630142189620) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072629275) (lf 1157540564095877158) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 11140382742) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 161631833489447) (lf 7600878297068635340824) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548449) (lf 9150548933142830039098) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 78074452492296) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 137449960325156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92919001325703) (lf 3260771) (lf 9224317901636362715206) (lf 92919001325703)) (node (lf 3288702993) (lf 9371765731446508404766) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 9372026973210245202010) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386739964330030) (lf 891790796242714638) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 114908697043081) (lf 1135014320561684532) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 8043699245025388494892) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 141302814277652) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 1125991174495322132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85835946946058649289785356) (lf 8043492068447412797464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 9298239976024551850036) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 1157562555134066738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578693311) (lf 16778215446) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1384489) (lf 7896107267041817853976) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9150512912042392404040) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 90169080578056) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 7453286337776762372134) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 9372026940224896368670) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 9127862280) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 6125057700878335901710) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801187861) (lf 1144034165206794330) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287311026) (lf 7600959373956556062766) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804653068487) (lf 141303619682326) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 16778215444) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52231030431767) (lf 9150341748868272947224) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091037) (lf 8855364996966898057270) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 1157554859894734918) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 97866870046746) (lf 3252619) (lf 3252619))) (node (node (lf 97318121808009) (lf 9298113859841822457880) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532535098593320968) (lf 9298113888429124780108) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136905372803303) (lf 9076689871766028861448) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 9076743931454231822374) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1215997190170869775) (lf 3195259) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1089973376620331187) (lf 9150404808059149271080) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1522266157846528083) (lf 1157533965281181708) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 135249460641806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165808427144) (lf 9150485859658302554128) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622761) (lf 8855401021365870575662) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 1157522971775352868) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 1099005860212703252) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319065) (lf 8855220865286147522584) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 9298276005921082507318) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 1157554862176436328) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 8707610890496253411364) (lf 3440913) (lf 3440913))) (node (node (lf 11068316686594672459788) (lf 9371765730346996776988) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113263389532354) (lf 9298122896727891165262) (lf 113263389532354) (lf 113263389532354)) (node (lf 876619) (lf 6125057699778824273932) (lf 876619) (lf 876619)) (node (lf 3539273) (lf 9003056040948131495986) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1597575) (lf 3342667) (lf 127556637229126) (lf 1597575)) (node (lf 15906250925) (lf 9298077833243826683932) (lf 15906250925) (lf 15906250925)) (node (lf 59929625469003) (lf 9371927887421373104206) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 91268860657676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864371) (lf 9150422822457658785832) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211795902611) (lf 1157560353560641548) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 84664140349460) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269787) (lf 9371873810140984098832) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9372026949020989390894) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 1157536165915082788) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663316666) (lf 1126035154961088532) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1315079681447624741) (lf 7379508360984463310872) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9371806279240076607646) (lf 8043699252721969889338) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 1157560360003092588) (lf 14967070879) (lf 14967070879)) (node (lf 3227927) (lf 7305712384087305895972) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3318163) (lf 135255500439656) (lf 1122313)) (node (lf 11879702695) (lf 7379481342685233922078) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464460) (lf 9150566962934502342742) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584178255) (lf 9224281840953506480140) (lf 7584178255) (lf 7584178255))) (node (node (lf 26939175854089) (lf 981891931754414110) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 9298122875837170237480) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 17247158292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 801730896981164052) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407194820755) (lf 6198817661073102192664) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325083) (lf 8043735278220454035508) (lf 12819325083) (lf 12819325083)) (node (lf 121510733373595) (lf 1157562554328760358) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 909824986230177814) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100616656707719) (lf 9297978751853001097240) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105521) (lf 9298140900131284402234) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 891787497707831304) (lf 1810641) (lf 1810641)) (node (lf 3408159) (lf 9076689887159191650340) (lf 3408159) (lf 3408159)))) (node (node (node (lf 756688309946753158) (lf 3178861) (lf 9224434997425697816650) (lf 756688309946753158)) (node (lf 11879702701) (lf 9371864810638310735902) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 9372081028500401651824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 1125977980355641358) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013756563) (lf 981891933633462330) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 9298140892434703007788) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 141297579147286) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295481) (lf 1044932977064558612) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386186381) (lf 6420223625954293252120) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107757) (lf 8043618185729653817398) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 17248698450) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 1098989367538040854) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 57727112241161) (lf 9371846792941266337816) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023109831) (lf 9150548940839411433544) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 7453286321284087955464) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 127554489745446) (lf 3506477) (lf 3506477)))) (node (node (node (lf 94568470151309) (lf 3252619) (lf 94568470151309) (lf 94568470151309)) (node (lf 102816619602099) (lf 7895990182247599030312) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 1157554855733985288) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 9076536752677232869390) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 6198817656675055681552) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 8043699246124900122670) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101254) (lf 1157522971104264218) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732002907) (lf 1098987168514752532) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 855771900802187406) (lf 7600833261072361553944) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1157540566511796298) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 134150754304026) (lf 3449251) (lf 3449251))) (node (node (lf 8560118009301034123428) (lf 9298140881439586730008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 9298140910026889052236) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 738667307118788620) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440961) (lf 127555295051826) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 172041) (lf 3293521) (lf 115462277578826) (lf 172041)) (node (lf 12684992653) (lf 8855401011470265925660) (lf 12684992653) (lf 12684992653)) (node (lf 12249124504285802504204) (lf 9298276019115222040654) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13429788193594314408012) (lf 9224119711366920847372) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 8043681228427855724584) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953375891) (lf 1157515273717448718) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982617780) (lf 115454224023572) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738740763) (lf 9298275985030361579536) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 7527091336166825705524) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564270233) (lf 1157560355171254308) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 11006148630) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11544101029) (lf 8043591147639215128600) (lf 11544101029) (lf 11544101029)) (node (lf 96718788214909369626001440) (lf 8043708259921224646714) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 1157562559697469558) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 108862657576996) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899151881) (lf 3473761) (lf 137454792163436) (lf 4899151881)) (node (lf 11745419407) (lf 6715425577628246376478) (lf 11745419407) (lf 11745419407)) (node (lf 5302214727) (lf 9298239994716249522262) (lf 5302214727) (lf 5302214727)) (node (lf 7583948847) (lf 9076861010750892507148) (lf 7583948847) (lf 7583948847))) (node (node (lf 82209907429036952849072140) (lf 981891932828155950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857885867424759972) (lf 9371927866530652176424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206611) (lf 91270269943828) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310323415) (lf 1107975676205760532) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 981871590655615122) (lf 6715326495137909162008) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001260109979) (lf 9371900851529957670964) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245001371) (lf 1157533967831318578) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523833463) (lf 13288128534) (lf 8523833463) (lf 8523833463))) (node (node (lf 127005875364007) (lf 7896044216647034552344) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 9372026955618059157562) (lf 1663171) (lf 1663171)) (node (lf 2105553) (lf 1062924286098046984) (lf 2105553) (lf 2105553)) (node (lf 3162407) (lf 9002920925262728740900) (lf 3162407) (lf 3162407)))) (node (node (node (lf 900812294652559497) (lf 3260783) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686313) (lf 9371873817837565493278) (lf 11879686313) (lf 11879686313)) (node (lf 999912930287337614) (lf 141303753916449) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011597390000) (lf 801718802353143822) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1946361877) (lf 963883583041880142) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669479) (lf 9372080991117006307372) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 2105366) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 13288128532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414157133615939724) (lf 7379454317788934766616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 9150485880549023481910) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 17248977012) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 1126035154961088534) (lf 1056889) (lf 1056889))) (node (node (lf 97318121824421) (lf 7896134288639582126104) (lf 97318121824421) (lf 97318121824421)) (node (lf 7896134315035445444742) (lf 9150666034429723279432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 115457848393736) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 137450094542886) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112161730035853) (lf 3408249) (lf 112161730035853) (lf 112161730035853)) (node (lf 133603213615283) (lf 9297942731852075089960) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948557) (lf 141296639574028) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 97866064740366) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033116695) (lf 7895963147455695224848) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639541) (lf 8043708253324154880046) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 1157540563290570778) (lf 5973401673) (lf 5973401673)) (node (lf 69827243630651) (lf 1044946171204288532) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 999903581619609742) (lf 6862972505321892069400) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341871) (lf 9298122883533751631926) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1157560357721391178) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7748524308352129875994) (lf 3383707) (lf 3383707))) (node (node (lf 12550791341) (lf 9372080980121890029592) (lf 12550791341) (lf 12550791341)) (node (lf 1044953874766045320) (lf 9372026965513663807564) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1080992019110232232) (lf 891789696731086860) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3547567) (lf 137450899849266) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 303125) (lf 3277139) (lf 135253487173706) (lf 303125)) (node (lf 103915460010125) (lf 9298239962830412316700) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 8855419056655101018196) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 115458116829196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206245908614) (lf 3506559) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93089501971846011145191444) (lf 7896134297435675148328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 1157533965415399438) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 135247849242644) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1270064576834289691) (lf 6198808653873847435288) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 11585104751533025091610) (lf 9150404814656219037748) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694859) (lf 17248337958) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 1062939679260966934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 30239724216359) (lf 6863008534118911098904) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105535) (lf 9371873833230728282170) (lf 2105535) (lf 2105535)) (node (lf 1056861) (lf 9076428662987640897544) (lf 1056861) (lf 1056861)) (node (lf 3244315) (lf 129753378816036) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 8707809067571555745862) (lf 40134926082057)) (node (lf 3288719405) (lf 7600878300367170224158) (lf 3288719405) (lf 3288719405)) (node (lf 5302181903) (lf 9372081014206750490710) (lf 5302181903) (lf 5302181903)) (node (lf 1648386740367212622) (lf 738668406630416398) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 97316511015049) (lf 963877534721294388) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 9372062974519473537064) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184283858) (lf 2105364) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372063017957968363734) (lf 945847186716147732) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1286173) (lf 7600770210677578252312) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 9298140896832749518900) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 1157554858552557618) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 15838576662) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1035923583082487942) (lf 7527172385566955733016) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179225630408775) (lf 9371864833728054919240) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892547) (lf 1044909887320145928) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 9224434976534976888868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 9371927861033094037534) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 141296371138568) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 6567734522651896659982) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704458261) (lf 981902379597906006) (lf 5704458261) (lf 5704458261)) (node (lf 135802505322663) (lf 7896026214343152943150) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 127554154201110) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238745) (lf 15838576660) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52228882915343) (lf 7895963151853741735960) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 9150503894947532996662) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1157536168196784198) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 9224110711864247484442) (lf 2105593) (lf 2105593))) (node (node (lf 97318121824393) (lf 9298086838244058185752) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 9372081006510169096264) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 135249057988616) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424565) (lf 9002920926362240368678) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602945163411) (lf 7600878305864728363048) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948497) (lf 1157522970164740108) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 111060204470286) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 84628054252200188107210760) (lf 9150404794865009737744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 9371873826633658515502) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 1157560354500165658) (lf 8120901717) (lf 8120901717)) (node (lf 13946297033705294348346) (lf 1126010965704917012) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 270353) (lf 7822203197156533583896) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 9150666024534118629430) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 1157559258746617938) (lf 6376087583) (lf 6376087583)) (node (lf 3293455) (lf 7305658340891777351716) (lf 3293455) (lf 3293455))) (node (node (lf 1523884) (lf 8043591149838238384156) (lf 1523884) (lf 1523884)) (node (lf 1486246157188972619) (lf 8043744299713359953998) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255283307) (lf 1125976880844013580) (lf 8255283307) (lf 8255283307)) (node (lf 3293511) (lf 9076689894855773044786) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 11208351879) (lf 3424597) (lf 134154512400466) (lf 11208351879)) (node (lf 3288719399) (lf 6715371534432717832222) (lf 3288719399) (lf 3288719399)) (node (lf 1062970472298815690) (lf 9298276022413756923988) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131957301805228) (lf 135249326424076) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 927837191354310790) (lf 878300893584719896) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101716973740197) (lf 9371873823335123632168) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610195) (lf 1157554856136638478) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684412239320891446) (lf 1044919782924828692) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102814874558611) (lf 6862891440528599253016) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107355) (lf 9297996781644673400884) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357961242) (lf 1157552658723962918) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 909818389160312854) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 161631833538599) (lf 7822239225953552613400) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105533) (lf 9298122885732774887482) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 9224011622776840503304) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 9076843028238220197958) (lf 110512261111943)) (node (lf 7583703085) (lf 9371783745845017919518) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 9372063002007264231514) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 909805195020632078) (lf 1974385) (lf 1974385))) (node (node (lf 6493974569610265067656) (lf 1144021519816441908) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 30239992635415) (lf 9371864818334892130348) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907539) (lf 141303082745876) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957162926262) (lf 11945787412) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85837127537679366701088780) (lf 8855148807692109463576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094074925) (lf 9372026952319524274228) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029609626) (lf 17248600134) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310257855) (lf 945864778902454294) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 22542605918217) (lf 8043681219631762702360) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486189767) (lf 9298086864632337252424) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 9224173768856100552742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293082253) (lf 3178869) (lf 95118293082253) (lf 95118293082253)) (node (lf 1378133375436881971) (lf 9298275992726942973982) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436416017) (lf 17248092168) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 90169483231246) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 1117024662070427760) (lf 5704687637) (lf 5704687637)) (node (lf 1107986675685277862) (lf 8855337970971087274030) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798002144061571270) (lf 141303753916438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 909835981346619412) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798358) (lf 9297915701458217795608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 9150512902146787754038) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 1157559257941311558) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 111061009776666) (lf 3285391) (lf 3285391))) (node (node (lf 101716168319113) (lf 8043744270026546003992) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 9371900864724097204300) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 8707773004689676255240) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506491) (lf 9224434977634488516646) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1216014782356914191) (lf 3219847) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1089971177462849682) (lf 9371765736944066543656) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 185823237144659) (lf 1157536164304470028) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 137448483930126) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118757994471560) (lf 9371864802941729341456) (lf 118757994471560) (lf 118757994471560)) (node (lf 12416622745) (lf 9150548926545760272430) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 11007172644) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 1108013059601661972) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319057) (lf 9150368770466037219352) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 9372062982216054931510) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1157559260223012968) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 9002758795676143108132) (lf 3457297) (lf 3457297))) (node (node (lf 11068532865974057410572) (lf 8043618171436002656284) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119860459299010) (lf 9371909873022863589454) (lf 119860459299010) (lf 119860459299010)) (node (lf 8255266891) (lf 6567779557548658819084) (lf 8255266891) (lf 8255266891)) (node (lf 3195211) (lf 9076843017243103920178) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 1597587) (lf 3391821) (lf 134153707094086) (lf 1597587)) (node (lf 12684992677) (lf 9371864809538799108124) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 9150666037728258162766) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 7453232280287582666764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834773) (lf 9371783751342576058408) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361361107) (lf 141296773791758) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863540) (lf 97859890495508) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 32437673631771) (lf 9150666003643397701648) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1157552658589745188) (lf 16711885013) (lf 16711885013)) (node (lf 1135045111048782010) (lf 10334978070) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 99517413531813) (lf 7600869289869380583448) (lf 99517413531813) (lf 99517413531813)) (node (lf 516145) (lf 9298077849736501100602) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 1157562559026380908) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 7453286336677250744356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1677860873) (lf 3375457) (lf 137454523727976) (lf 1677860873)) (node (lf 11879702671) (lf 7600842271570151194654) (lf 11879702671) (lf 11879702671)) (node (lf 1062970472298815628) (lf 9298140915524447191126) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7584178223) (lf 8707908114877520871436) (lf 7584178223) (lf 7584178223))) (node (node (lf 44531361898505) (lf 963877533915988008) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 9371909852132142661672) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 141297579147284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672183) (lf 11006148628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120409073901723) (lf 6346391613663047041048) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 8855392017465150701620) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066955) (lf 11945787425) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513899808129212) (lf 945853783786012694) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875314855) (lf 9371765728147973521432) (lf 127005875314855) (lf 127005875314855)) (node (lf 2105505) (lf 9371927876426256826426) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 909801896485748744) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 9224263839749136498724) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900803498022609030) (lf 3244397) (lf 9224480033421971603530) (lf 900803498022609030)) (node (lf 11879702697) (lf 7896134291938117009438) (lf 11879702697) (lf 11879702697)) (node (lf 936862535504150670) (lf 9372081032898448162936) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057856689) (lf 693632409685639182) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 981894683016511560) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 9372026947921477763116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907479) (lf 141298250317846) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445950812216) (lf 1062947375842476052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230797) (lf 6641584554839210524696) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 8855274924974350483510) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 15570313320) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 1107996566926999574) (lf 2105473) (lf 2105473))) (node (node (lf 57727112224777) (lf 7600977376260437671960) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393151111) (lf 9298122893429356281928) (lf 118211393151111) (lf 118211393151111)) (node (lf 1108013067185733798) (lf 7748434226463977652232) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457327) (lf 129753513033766) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112160656195725) (lf 3277175) (lf 112160656195725) (lf 112160656195725)) (node (lf 100617462112403) (lf 8043564134837543878696) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948559) (lf 1157559253780561928) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 9224110705267177717774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1252030385236410391) (lf 7379409277394614468624) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655833) (lf 9298077843139431333934) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951430) (lf 17248239642) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732002875) (lf 1107994367903711252) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 999887088878043278) (lf 7895981166252251250712) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228309023) (lf 8043744286519220420662) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 1157552661139882058) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 135250265948186) (lf 3482023) (lf 3482023))) (node (node (lf 8560118005452542083208) (lf 9298239960631389061144) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874766045382) (lf 9371927886321861476428) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835670185) (lf 747674506507747340) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473729) (lf 129754318340146) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 303113) (lf 3162451) (lf 127556905664586) (lf 303113)) (node (lf 15906349229) (lf 8855419025868775440412) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323595) (lf 9372062995410194464846) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788193594314407980) (lf 97865930522636) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 9298059825442386935848) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605092909203) (lf 1157516373229092878) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 127550328324116) (lf 2023543) (lf 2023543))) (node (node (lf 1270046982769180699) (lf 9372062961325334003728) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67623924949019) (lf 7896026217641687826484) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 1125990077601628196) (lf 16711884953) (lf 16711884953)) (node (lf 68727732019293) (lf 891802890870751254) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12080971941) (lf 9150395792063801491480) (lf 12080971941) (lf 12080971941)) (node (lf 1564861) (lf 8855364999165921312826) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 6567671468958578475016) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 111061680865316) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899282953) (lf 3490145) (lf 137455463252086) (lf 4899282953)) (node (lf 12819226767) (lf 7822230222052832739358) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 9372026971011221946454) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523702351) (lf 9224434963340837355532) (lf 8523702351) (lf 8523702351))) (node (node (lf 82209907429036952849072136) (lf 878301994975412276) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520925874) (lf 9150666016837537234984) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120960776315090) (lf 141298384551956) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310323383) (lf 11140382740) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 981886983952629915) (lf 6862900447727854010392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 9371909858729212428340) (lf 16845856923) (lf 16845856923)) (node (lf 138003407855819) (lf 1157536166854606898) (lf 138003407855819) (lf 138003407855819)) (node (lf 8523833439) (lf 13556596758) (lf 8523833439) (lf 8523833439))) (node (node (lf 127005338427527) (lf 9150422813661565763608) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 9372062984415078187066) (lf 1728707) (lf 1728707)) (node (lf 9445732885817342951584) (lf 1107960283042840584) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 9076707901557701165092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 7896161313535881281566) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 141304022384673) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 9529638926) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 29139004497941) (lf 981897981551394894) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 6715425586424339398702) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 141300532297750) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 13556596756) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224588) (lf 7527028270378879615000) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091067) (lf 9371846809433940754486) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 16509837430) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 90170288537626) (lf 1056881) (lf 1056881))) (node (node (lf 101716168335525) (lf 8043708241229526974488) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 9298239987019668127816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 127552476479496) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 8560181054193896308774) (lf 3309875) (lf 3309875)))) (node (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133602810945683) (lf 9371729708147047514152) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027432081) (lf 141296639590412) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 9076599803072016171022) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 8855220860888101011472) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 8855364992568851546158) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 1157552657918656538) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 1062960569982205972) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270367) (lf 7379481339386699038744) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 9371909859828724056118) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1157562556744679498) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 9076689881661633511450) (lf 3211535) (lf 3211535))) (node (node (lf 12483674284) (lf 9371657643955939688476) (lf 12483674284) (lf 12483674284)) (node (lf 1663051) (lf 9298276018015710412876) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 909804095509004300) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211591) (lf 7748524321546269409330) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 9597689991) (lf 3293523) (lf 137452510462026) (lf 9597689991)) (node (lf 130303739076749) (lf 9372026939125384740892) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9298140914424935563348) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 127552744914956) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927828394321764486) (lf 878288798956634136) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93091568025198314593337380) (lf 8855364989270316662824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929206032956583854226) (lf 1157536164438687758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69826975031351) (lf 137447140933652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421711769747) (lf 6420169582758764707864) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104750433446281242) (lf 9297978767246163886132) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 50033349713947) (lf 1157533967026012198) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 1107975676205760534) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1324087980348211239) (lf 7379517368183718068248) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548473) (lf 8043744288718243676218) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 639585915219591176) (lf 729169) (lf 729169)) (node (lf 3277083) (lf 134151425392676) (lf 3277083) (lf 3277083)))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 9002956972751445442630) (lf 92918464454791)) (node (lf 3288719377) (lf 7896026205547059920926) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 9150666044325327929434) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367212590) (lf 801718802353127438) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 114908697059465) (lf 981891933230809140) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 134155184308437) (lf 141300532297748) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372063017957968363702) (lf 1062940778772611092) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15944730714125) (lf 7822131139562495524888) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 9371927873127721943092) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 1157559256599134258) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889951) (lf 16375513110) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1035927981128999046) (lf 7600959361861928157208) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167279687) (lf 8043708267617806041160) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990851) (lf 1062924286098063368) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 97867675353126) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 9150666011339979096094) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 141296371154952) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 84671925010446) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 1080983770423492698) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530086) (lf 9150404811357684154414) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135804653068499) (lf 141302814277654) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812229816) (lf 16375513108) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696838159) (lf 8043537104443686584344) (lf 34636696838159) (lf 34636696838159)) (node (lf 12684992669) (lf 9371864823832450269238) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1157540566243360838) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 6567788572444494970906) (lf 2105585) (lf 2105585))) (node (node (lf 101716168335497) (lf 9371873814539030609944) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 9298086866831360507980) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551554600) (lf 137448081276936) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473719) (lf 9076707902657212792870) (lf 3473719) (lf 3473719)))) (node (node (node (lf 43433863553039) (lf 3539321) (lf 43433863553039) (lf 43433863553039)) (node (lf 133603213598867) (lf 7896026211044618059816) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728595) (lf 10805673996) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 115458251046926) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107194376) (lf 9371765723749927010320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 9371900848231422787630) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 1157562553523453978) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 1126015363751493652) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1319071) (lf 7895990173451506008088) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 9298239977124063477814) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 1157560358258262098) (lf 6376054863) (lf 6376054863)) (node (lf 3375377) (lf 7453232293481722200100) (lf 3375377) (lf 3375377))) (node (node (lf 1523886) (lf 9297969746852769595420) (lf 1523886) (lf 1523886)) (node (lf 120410416455883) (lf 8855401038958056620110) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 9395421196) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 9076707909254282559538) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 13355835527) (lf 3359063) (lf 135254024044626) (lf 13355835527)) (node (lf 3154436111) (lf 6862945487022662680606) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989769868) (lf 9372062998708729348180) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138554371571884) (lf 137448349712396) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1187857) (lf 900827138058944536) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 8043744278822639026216) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045651) (lf 1157559254183215118) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537855774774) (lf 1107970178647539732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120407060603027) (lf 7379400274593406222360) (lf 120407060603027) (lf 120407060603027)) (node (lf 16845873339) (lf 9298059832039456702516) (lf 16845873339) (lf 16845873339)) (node (lf 121510733439179) (lf 1157554857747251238) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 945847186716147734) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 100617059377319) (lf 7896026202248525037592) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 9371909862027747311674) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 74768267247624) (lf 1827025) (lf 1827025)) (node (lf 3440925) (lf 7748524313849688014884) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110511187435657) (lf 3342691) (lf 9224434995226674561094) (lf 110511187435657)) (node (lf 3288670225) (lf 7600959365160463040542) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 9372081016405773746266) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194665) (lf 945833992576466958) (lf 7584194665) (lf 7584194665))) (node (node (lf 7674638256168252850316) (lf 963877534855512118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 7896134299634698403884) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 141303619682324) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372058511608756486326) (lf 891810587452260372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663781805736280084) (lf 9150296712871999160344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 9372062981116543303732) (lf 4094074909) (lf 4094074909)) (node (lf 9224362949183415074970) (lf 13556596769) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118619870) (lf 1098987168514752534) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 57727112241189) (lf 8855337958876459368472) (lf 57727112241189) (lf 57727112241189)) (node (lf 113812943986823) (lf 9371873840927309676616) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 91268592222216) (lf 15638257831) (lf 15638257831)) (node (lf 3506473) (lf 108862791794726) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112710479126669) (lf 3277173) (lf 112710479126669) (lf 112710479126669)) (node (lf 168228903354419) (lf 9372080983420424912926) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965201) (lf 1157533965012746248) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 7305649321597894688782) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650343447) (lf 1135039060579942512) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287311014) (lf 9150485876150976970798) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 141304022384662) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827377979499) (lf 945864778902454292) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 86441664369572614550798350) (lf 9371702677753190219800) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 9298086854736732602422) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 1107994370789785670) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 115459056353306) (lf 3318163) (lf 3318163))) (node (node (lf 128104447385737) (lf 9150548914451132366872) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 8855401037858544992332) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 9224281838754483224584) (lf 128108608430249) (lf 128108608430249)) (node (lf 3350935) (lf 108863597101106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1216014783430656015) (lf 3244411) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1089973376486105234) (lf 7379535391378320605224) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 185823505580115) (lf 1157552656979132428) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 8707773007988211138574) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118759605141657) (lf 7896134284241535614992) (lf 118759605141657) (lf 118759605141657)) (node (lf 16711622837) (lf 9371909855430677545006) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 11006910500) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 1126027458379579412) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9372080996614564446262) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 1157560359734657128) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 9076545771971115532324) (lf 3490065) (lf 3490065))) (node (node (lf 90673421238059478307602444) (lf 9371783744745506291740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119860593516738) (lf 8855419053356566134862) (lf 119860593516738) (lf 119860593516738)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 9224480020227832070194) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 13020315782) (lf 3457357) (lf 135253218738246) (lf 13020315782)) (node (lf 11611185293) (lf 9371873816738053865500) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493458444) (lf 9298239990318203011150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722466349) (lf 7748380185467472363532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299827) (lf 7600959370658021179432) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410819158163) (lf 141296773808142) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004367540) (lf 180244) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 50029859676187) (lf 9298239956233342550032) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064487963) (lf 9372062977818008420398) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368537) (lf 1157554857613033508) (lf 14564368537) (lf 14564368537)) (node (lf 1144052310303523002) (lf 747687700647411734) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 98967590600869) (lf 7822230218754297856024) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056829) (lf 9371864826031473524794) (lf 1056829) (lf 1056829)) (node (lf 17114587351) (lf 1157560360539963508) (lf 17114587351) (lf 17114587351)) (node (lf 3293463) (lf 9076599815166644076580) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 134156257230956) (lf 2751602697)) (node (lf 97318524477583) (lf 8855220868584682405918) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 8523751503) (lf 9076842996352382992396) (lf 8523751503) (lf 8523751503))) (node (node (lf 44531361882121) (lf 981891932425502760) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460773) (lf 8855419032465845207080) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262711230484) (lf 90170758299668) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775308983) (lf 891802890870751252) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073868947) (lf 6420178589958019465240) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824091) (lf 9150539922645040398388) (lf 12550824091) (lf 12550824091)) (node (lf 138003676356819) (lf 11946434610) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872510601273245884) (lf 1107983372787269654) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 127004935774343) (lf 7379535382582227583000) (lf 127004935774343) (lf 127004935774343)) (node (lf 9445588753034933305504) (lf 9150666026733141884986) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 945830694041583624) (lf 1777873) (lf 1777873)) (node (lf 3522847) (lf 7748542328248197529636) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812294115631238) (lf 3211631) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879702673) (lf 8855364983772758523934) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728590) (lf 2105377) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011597586640) (lf 738668406630432782) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161436819) (lf 981896882039767116) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 9298276000423524368428) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 141298384551958) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 1107983372787269652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 846764701413228684) (lf 6715371531134182948888) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107381) (lf 9297996782744185028662) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 17248878696) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 1126010965704917014) (lf 1056895) (lf 1056895))) (node (node (lf 89464347826477860678582280) (lf 9371864807339775852568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007486173319) (lf 9371909869724328706120) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 134151559610406) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112161729937549) (lf 3309943) (lf 112161729937549) (lf 112161729937549)) (node (lf 133602945179827) (lf 8855220874082240544808) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448465) (lf 1157560353292206088) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 1252047977422454807) (lf 7895918111459421437968) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639543) (lf 9371864819434403758126) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1157533966220705818) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 1126008766681628692) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999903581619609754) (lf 6641611576436974796824) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341879) (lf 8855401025763917086774) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1157554860163170378) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 137449289236506) (lf 3514795) (lf 3514795))) (node (node (lf 8560118009301034123400) (lf 9372026936926361485336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 972891882211819656) (lf 9150666036628746534988) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117024664621465800) (lf 801717702841499660) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506497) (lf 134152364916786) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 172045) (lf 3195219) (lf 129755928952906) (lf 172045)) (node (lf 15906218125) (lf 9298140883638609985564) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 9372081009808703979598) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148749316948012) (lf 108861046964236) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 64325524299813) (lf 9371846801737359360040) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605361344659) (lf 1157522970298957838) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827109511255) (lf 129749620015124) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1270064574955225115) (lf 9372080975723843518480) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 11584834534455804051482) (lf 8043600170231632674868) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 1157562554194542628) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 909817289648668694) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12081004709) (lf 9297969744653746339864) (lf 12081004709) (lf 12081004709)) (node (lf 1564857) (lf 9150512904345811009594) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 76974940848136) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 115459727441956) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 7748542346939895201862) (lf 22541666230281)) (node (lf 105015105872015) (lf 7896017198347805163550) (lf 105015105872015) (lf 105015105872015)) (node (lf 6375989323) (lf 9298276023513268551766) (lf 6375989323) (lf 6375989323)) (node (lf 8523702319) (lf 78066802130958) (lf 8523702319) (lf 8523702319))) (node (node (lf 82209907429036952849055752) (lf 927848737702264884) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098979476296319140) (lf 9298239969427482083368) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269854716114) (lf 141299189956628) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 891803990382395412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981886983818403986) (lf 7379409281792660979736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227824150620029082) (lf 8855419039062914973748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1157540564901183538) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523833407) (lf 14093533206) (lf 8523833407) (lf 8523833407))) (node (node (lf 819750800968704134) (lf 9297996766251510611992) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 2900074) (lf 1125974681820758024) (lf 2900074) (lf 2900074)) (node (lf 3227943) (lf 9224281854147646013476) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1946296333) (lf 3309935) (lf 1946296333) (lf 1946296333)) (node (lf 16174686381) (lf 8043744273325080887326) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 1157502079175065608) (lf 5436465225) (lf 5436465225)) (node (lf 9445818463007429755056) (lf 1107963581577740302) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46731190542357) (lf 981901280086278228) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322675) (lf 7600869301964008489006) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804250415315) (lf 141300800765974) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 14093533204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 7600815246673852039192) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 7896125297933001785398) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 17248993398) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 7305649328194964455450) (lf 2105599) (lf 2105599))) (node (node (lf 92919941079177) (lf 8855364980474223640600) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 9372026963314640552008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 129751499767816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 8560199068592405823526) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9297969753449839362088) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948553) (lf 1157509776025010188) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 9224173755661961019406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 9371729694952907980816) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 9150512897748741242926) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 1157554856941944858) (lf 5973401625) (lf 5973401625)) (node (lf 67627146502203) (lf 1098989367538040852) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 270365) (lf 7527055291976643887128) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 8855419040162426601526) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 1157552661676752978) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 9224263834251578359834) (lf 3244303) (lf 3244303))) (node (node (lf 12483674284) (lf 9371702679952213475356) (lf 12483674284) (lf 12483674284)) (node (lf 1486246156383649867) (lf 9372062994310682837068) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117024664621220008) (lf 945832893064839180) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227975) (lf 8560181060790966075442) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 11208302727) (lf 3342675) (lf 127557442535506) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 9372062967922403770396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 9298239993616737894484) (lf 130306155323533) (lf 130306155323533)) (node (lf 138554573168844) (lf 129751768203276) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 927837190414786694) (lf 878294296514854936) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593337364) (lf 9150512894450206359592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929206034056095482002) (lf 1157540562485264398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537923154006) (lf 10334978068) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102815008792731) (lf 6641530511643681980440) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107379) (lf 9371765743541136310324) (lf 12685107379) (lf 12685107379)) (node (lf 67626072694811) (lf 1157536166049300518) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245789) (lf 1125990074983677974) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 161631296618535) (lf 7527091320773662916632) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548465) (lf 8855401027962940342330) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 6051171642093026263048) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293467) (lf 135250937036836) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110510650499207) (lf 3228003) (lf 9076743949046417866822) (lf 110510650499207)) (node (lf 7583703087) (lf 9150404802561591132190) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9298239996915272777818) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043382935598) (lf 9529622542) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 97316510998665) (lf 1116999922052169780) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 9371765739143089799212) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 141301337702420) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 1098969576328445972) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 51129237020685) (lf 7895918115857467949080) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124061) (lf 9150666023434607001652) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 1157560356110778418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578889919) (lf 16509747222) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035927981531652230) (lf 7822320290746845429784) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167328839) (lf 8855365006862502707272) (lf 179226167328839) (lf 179226167328839)) (node (lf 16242229442) (lf 84671522357256) (lf 16242229442) (lf 16242229442)) (node (lf 3408169) (lf 7305712385186817523750) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 9127075848) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 9224065669270903930894) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557007381) (lf 1135026965952036954) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 9371765740242601426990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 141303082745878) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 16509747220) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52228882882575) (lf 8855193843688383250456) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091053) (lf 7896134305132256542774) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 1157552660871446598) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 91269800181786) (lf 3219847) (lf 3219847))) (node (node (lf 128104447402121) (lf 7896161310237346398232) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 9371873843126332932172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361843598065704) (lf 8560181037701221892104) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359035) (lf 9224281855247157641254) (lf 3359035) (lf 3359035)))) (node (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 837769598330101906) (lf 8855256902879259574312) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 50033618231379) (lf 17248124940) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 129751902421006) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 119309428007049) (lf 7600959357463881646096) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622839) (lf 8043744282121173909550) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1157516374705487908) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 1062977062656868372) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319069) (lf 8043564126041450856472) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 9372026953419035902006) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1157562557281550418) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 7748380198661611896868) (lf 3408145) (lf 3408145))) (node (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 9150548944137946316878) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1007723) (lf 84671790792716) (lf 1007723) (lf 1007723)) (node (lf 3457353) (lf 9076743938051301589042) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 13356032135) (lf 3490135) (lf 137453047332946) (lf 13356032135)) (node (lf 4228243471) (lf 7379454321087469649950) (lf 4228243471) (lf 4228243471)) (node (lf 1062963875027697804) (lf 9372081013107238862932) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135039063399170220) (lf 7748524300655548481548) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 9346855575561) (lf 981891931351760920) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995749) (lf 8855401018067335692328) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135158293) (lf 1157560353694859278) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538391) (lf 1125984577425457172) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120409073885339) (lf 7600761203478323494936) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325107) (lf 9371864822732938641460) (lf 12819325107) (lf 12819325107)) (node (lf 138003542139091) (lf 1157559255793827878) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 11945787414) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 96218610196615) (lf 8043600154838469885976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515681) (lf 8855419042361449857082) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 693629111150739464) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 8707755005684329529380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261177481) (lf 3178857) (lf 9224471024023693590598) (lf 110512261177481)) (node (lf 7583703081) (lf 9150485867354883948574) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 9298276037806919712880) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194641) (lf 1044913185855012878) (lf 7584194641) (lf 7584194641))) (node (node (lf 7674638256168252850312) (lf 981891933365026870) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258007) (lf 9371873825534146887724) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 141303753916436) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 909824986230177812) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 9297870665461944008728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 9372080995515052818484) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956382669815962) (lf 13557047370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 1107994367903711254) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128487) (lf 9150485864056349065240) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023060679) (lf 8043744296414825070664) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 97865662087176) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 111061815083046) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552868493) (lf 3309941) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171789875) (lf 7379481348182792060968) (lf 168229171789875) (lf 168229171789875)) (node (lf 101553901283135817486237712) (lf 1157540562082611208) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16846315731) (lf 7453223274187839537166) (lf 16846315731) (lf 16846315731))) (node (node (lf 47830836387863) (lf 1144046259834699888) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220161190) (lf 9371846805035894243374) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568621101266) (lf 1157515274522755098) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979483) (lf 1044943972181000212) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 105014032031887) (lf 6420241640352802766872) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 9371873831031705026614) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1157560357452955718) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 127553684439066) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160329) (lf 9371909843336049639448) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 9298122895628379537484) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 78074720927756) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 111062620389426) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1216014783430770703) (lf 3277179) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1089973376620322962) (lf 7600896320263237877800) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 185823505596499) (lf 1157554856002420748) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641074869) (lf 9224281842053018107918) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320454280) (lf 8855364976076177129488) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416524441) (lf 9150666020136072118318) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 17248321572) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513306) (lf 1108015258624950292) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 29140078370853) (lf 9371729699350954491928) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 8855337977568157040698) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 1157562558757945448) (lf 14967070927) (lf 14967070927)) (node (lf 3522833) (lf 9224119724561060380708) (lf 3522833) (lf 3522833))) (node (node (lf 11879686309) (lf 7822338307344378200092) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 9150566958536455831630) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 7305649320498383061004) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260747) (lf 111063962566726) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p37153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c0dc83b3032e42ee3f988230f6542c63aa87530b9a173c5b94acd959a0eda854c5cd0b9e30a2848c4bf21130edc23f8acd8fda1ff643d880e8c5f218c3fe40578ea21d3c02b87030dfe194c32c86611a520c143178acd212242943e5875b1072427c6a44acd9b0e0af4844462f83220e4c1d082d7060a1d543a8839b0c3241340f582ab1a9633fc3a790bd05162c5c566862f18f5427e2f885aea123360c2f89091197d422669a8d81181717c463d425b895e2d8a02bcc0b00ae16942cf825b0a6e0eac2db86611a51412e33085b698171d443a785b10e020ca402b85a50b3e096c29b850f181634bc69a87550ea232bc24f847d10261d6c41c85af0be234cc30b8415209541363aa87512175302e12d80570a1e16c43a887530d0a0e6c69783a1195e0aa4605821903e2081c8254c0b8b621d443a98683093211f440787570f5a41340cb81b90315015e2d2859f04b614dc28787510e9e42c42d88701060a015c3118d42967318c43148b588c4716c412b87530ea20e841cd8b3908fe11f425b84990d06302c13087c90f961d5c3ad87ad107242cc64e86230b7206640dc90a920e5188e0c887550e9e0e841c982d71b0e12fc6ad843d218a1a3c5bb8b5f0c4616ba605c7530e9e0ad415e86b71b0d2ce62d887530ea220543ae87cd04be0a043428d4a959312dc23f4ac78cd619a4486c25f216a11f2312c8231029015e2d2859f0a6e095c1cd83931a86199c28781910eaa1d4c3a8874f07460e8456387cb0f9a1d6c3ae8839102a11f42d785f11672302c6208c450c4618943378c0d160e2cf41fa81eb04620224155861717de4224564890d00ae31fa605cb390cce1d443a783a1073619b433482ad167d2ce62f886670eaa1d441d0839b0c4218b4605866d0cd20ab459c4c0b8eaa1d4c3a88c0507ea427a563c393060a16942cf85370a1e06443aa87530ea21d3c1d1825f212e432486890d3187e31143148627160a302c0f5823101120fd430c8ac712162fb402b860718fe422468350d38cda433a866d0cd0b5d434633790cf8b5e11f4866c8392197213440950c985021d543a987510e9e17c486590cd0c4a433c8648b06a19f199c3a8874f0b521694336866b095e307a866c7550ea61d443a78c410cd6310a865c5f10cce1d543a885a90b4a188431790cb0cda19ac2578c16a1970a043aa87530ea22bfc864c1eb0c32431e0c78d06a177082430c50b184b642ec32986590dfa42c46a150c58eaa1d4c3a78b7b16e6189c5ad50b1a162352a861c62716ad43062d788350eae07d43d690c0a16342f40c8825707260e8416b850f21621d6c3d881f5218308640cd50b18ea61d443e5881304ba42c423e50bf8b5e1eb443d8834a17b0af46a750bb84b616942cf853721730eac2db50b788fe098485ac81510461f32859c21d0335096e1d6865f04b616da851c87b0f9142560de8198a11f10ac6af4d03857a31ee2d7908f04c12c563a9874f07420e4c16a86b484b71d443a7865f0e020ca412d8d28890f121c003425b8cbe14b43a8874f0e020ca42878c7b0bfa0c1468190a3212a096c32f852d0ea21d3c38083290a1e31ec1828b151a0542c6336866f16f12c561408305031a06e40cc8b118f5a1d5c3e482609617035465e425b8cbe14b43a8874f0e020ca412d850f18f617f42d285ab03220c1468190a308420e6c1d08393055a425416a87550ea22c2c58886031629425615d852d0a1e333c6368405212942be3aa87530b5616a42dd83e70bdd42b62d485a5096942a6156818c84b7143c63d85fd060a340c85183ad0ea61d4434186850902121c14090a904b542ae0cd8ae1a0a61f2212dc3050b56167c1d283a30726062c0f5800704b6007400a81670882030404c425b8b56167c22390ab15c20af412d50ab8ea61d3c35b82b504b7096c3e487570f5a066c10e8c90a1530a040dc8185215207c2641c25d0f921d5c3d6819895c317f42d285ab084235ac64f8c83086208742028ae0a1530c1410c81970f5a1d5c3e4825ea14f0aec66d50a38b56169420d90889a0717c484c8d032136428c6c390a5857a0982851cd6903221d542d5859f07460e842df85b90882356c0f190731af610ac31e8a94a14320e42d74d038b5e20e43ad87cb2122425c6544c7b8eaa1d448508d670c3208241078d03002231ea3d4c8770f5142863aa87510bf20fc41ff909f8c2e3522844c5a5074a0e6c1039088a13b425c84dd08f0b5d42663a9875107420e6c1548684a12f0a2c12f50958bea0fc2849d0550ff9424614685af04be423e41c908d909a1f2a845c0b1002a025a844c14900d5421e34a8b06a10b1a54841c693181942063a9875105461a1283fd07107e541f62d7842b107641e41f9507b875a16da83cc823100141de68181bd1ac90fc683883f0a0eb007400350739a1206f46bd4aad8eaa1d4c3a78ab3155a18a45345071a0be1ff2837c3b720db41843fd506b8ea61d3c26b86b296031d543a886070c122c02834c2c30331419e00a8006a0cb16bc1db9063906a418643d87eca0bf1d6482ec8370b5d2b3e3a98751159e2bbc3358af0a0b7300c3148bfca0b3137435950578c0e182461b505590c620da829c87b0f59414621583b6966f1d543a985cf0b9a2cda827c7530ea21d3c35b82630d0941361038caf2097003c63950498b5616a4823c3b907c9) (ReplayFast.packedGroup 6 0x152409c84ed070d24463b4883091170034004800b013a01bc894817502d6167c3c08583025d2026037817502d6163c2c485830b3e16642b5817310122514489895d12aa254c19e81390e8e15243cc879b02c61dac3b089511042209c885851b0db61bb436f894912b60d3433dc67b0e452026037817502d6163c2c685890b06167c2ce859b225205cc04e8781025e000400280c30f86455c4e187e7100f1d1c3c847e7833a0b523e1c5e507d2441436b4791932a260c14989a68f0305d4327824b06920e9a327c0631bc50d760ba806f00460d741c7816b0b3603ea2f1d0a30f0115063b1886c870f165c3cd8887104d0d760ba80f882c7150c1ae410d8052009401380a3014a05cc037800b001a040c0a8912302c60e3c1ca839f22520e1c488892305f20bcc1808929125624f43a58293021a1e443ab878101ce0524250c5410aba158c49c893506bb15b4250429386ba0a4a1c3c39f004644da160c74b05321f443b087e110d60e2c16086c482c7448c0a881030052009401380a3014a002c004800d004644ac0b18911124624bc0bb8809071a0e441c983870292158c2b38569126a24c449f8ea5030a24941a1854b22da24ec23785e30c9e17f43e144a588d21122203c1770ace01840a5438790120e340a88025004600240058173014a028c08191232256058c4888177125205242a0855d0ac6159c2b48939126a24c449f83870e9219bc3f386e70e22222444587630eca206c40384a50a2a101a250c4e908ee165c2509171904e20b644388188fcf0d6c496810d06de0dd43c8892b12821d5c17187470f020e2c07387e709d215dc3b3c767105a165a8b7c37122de24b21c3c54b10120d6c0b18023001205cc052802500520544891912b070e0ccc496810d06de0dd41b8879112562504511875700ea1e0407384e90aee1a542cb8825104e1dac3b0888f100a1ccc20385f70a3243f28b7c35b06ee0dfc495894122bf1d1c149480982a20094011800d0012029405180270206448c8958163122205dc491915f06a205242b38569228a24c449f8925068620228b6c54b0c0e1f0a8b3c3bd00411f063a887530eaa24fc49e893b0a9a0d0c33484f30c0a129c0fe881b10de1f028a2c351049606148a2515f80460034004800b02e602940518027004a040c0a891232256058c49189111252457c8b3916b86aa45a60c78ea4a2cf05dc0a483a70ace15a41258931127e249419f8808a2cb139c27e85090a0624dc49e893505d619b42a691489013154430487c383fa102c3e1882f1011458e3ef91619122223a8afc00b001a1d143a787510ea6250449f893d067e19ac17582990fa21d843f0838b06c20d9c08680e50f22457643d8780a2b71d143a787510ea6250449f893d06d6456619f82eb229b19ac8a64163804600940819123225601bc0ba816302ca0df41c685990b1a052448a515792da01d44da514b8d221a544ee429386660b8c12c838b22960a4a8aac8870fa1454e4bf807513a945464b480751331453e0f3801f07d1247e4b380751309245648a8075123d453614c838b22971f4444387e0a2931d2c25388190ec2209c4358597098a1b12891c00b0012448c6f4479390c61e4a8a3c2eb2201451667f8cfb074d450e23a80c8a28308a40fa513f864219841668278a27b0c940fa513b86420b34330827ea263179436c4de3831e378a687c33d226134366868d0f074d1f4e0bc911b0b520e9a3cec14105321e7443787d2a27319642db513785fe287a89ac6530b6d44ce0c2834f055544c612c835d0b27164c149512f869e44b612583a6a25705e407c512982ea058a893c9a900ea25aa50fca1f195b142c07d4a1d943a0bfc496479f8f3e0e2c3b387e6995732ac65683a6a23b15943934a8d92b644745465125803e001a511ca23223a249a891c133013a002c006912180c6081c75247fd8ffa1e02754c00b1d51447e2e185b6a23b05e428580fea23705e407f511982ea0dcc0b1476d8eda21ec3fd51178b6617042df8021000d44563fe87ac902318bc408511380fe44463d7910f90c61dba886c3ab07f9442e25e84b90b2d442644887d68f0b0b0c3c25107865207d2882c5bf07a1440e3b787590f5e065a1e4c3a9079144063a48555071605043f090ff910e1e6a42bc38b10ae21643f250fd82261e543ad87ff07e51e1607287850eb61ec40cc50fb910e214a87cc81121ef218c43e50f5840e018a879c65d0b6d2076448881c8ebb11f440a86750eba217a878c27f0cba1984781484390ee210a877d0bf032d43b641a85ae8b271f443e987610ec61f843ce838b0b260502875c7b1162b21343c24a838eaa1d443a78c0f0c52301a540c59f074a0e4c091816694fb1d543a8874f16122c0c3018ae68ddf16942cf80c7018614e2375c51721211b962d583a50746017c05e46dd8ea21d3c36e86e50dd61bbc61e46e98eaa1d4c5418a7d0b922a02371c65b16291b763a8874f0dba2e943718bae8dbb1ba436e8ba2a1d30eb4873c0c7000d42ee85d83b2a1cb208c3f9475f8f6a11fc3af88168f571ea43d550e3800e00540f350e1884e41fa854c7550ea642a286fc3f320da0eca86ec75f0f69436e3da90d9876e435e3af87f4a1ab0544089807f0f22434e43d876ca19306e40de818b1a152c46588819aa1570af485590a4a17b1d543a985e70bd2)) (q (ReplayFast.packedGroup 6 0xfd4223467b80ea01cc511464f9952329c1d3444388d2428c2bf83f50885164e1bf837106ee201a2a4c93300e225c21b3c63d0c6d0d760718998827724ac0388968827307840f485bd036d04660868029004a009c05180a502e601bc0058009001a008c0ba835d02320b841c7912902d615ac2c185890b1a163c09c8117022a04ec4ae895512a625243a383610dda0d9c17b82f112b2251434783330a371ccc8b1838a86cf25743a38953128e1a54149894505fa0ae635b8ed682770e741c7817300de0be41798301100e246c09d82b902c2001a15cc59d0b360ea41f34161833e08c209dc173123e45441499126827301bc0ba838f02d6163c2c485830b3215ac1d0839502e604e4489895d12aa254c3a3854902c604ec4a887990f361dac3b08821104e165c88584ed0a36256436d86df0cf6256a09cc06f02ea0e3c0b5858f0b1a16242c1912905c205cc04e82f905e60c0448d813905e60c0435b891b05f20584090864f05720d9c8a5899d0d1e26821b3ceab040e37c215cc99113620a4c4d2416185f204bc0f5864e827305cc8a98915123e454419e83670f3e164a08cc35d02ea00a4012802700de1e041be81390232252c4a18075129e16342318165022a0ae208cc1390f020e041be837906e60e4c1c6835b06ba05d40148025014602940b9806f0016002400681610b1a059408a81190f0a270c4d3896d132a201c4dd87470dda15c40a2891d0b5a139c4c689bf0d220b9c48b8733111e1dac3ef886907161b1419a8667226625824c6c50509fe26dc0b189b8923b119431489bc8f8706140f4478588c60ae6851844882c304e43c0838d02ea0ae42cc816102910ae6012835d0f020df4006800b02e6028c1b9912706f245441c091530e8e0a4c48f802922ae008c1c88139072605d404e806f0012059408a8119057213f4284914b0d6e0cdc3c2806103d91e167008311830a07b215cd15322a2027403782b90622378c25284690d220cda252c6b7222e1ad42da865b000e0f0426e43379d5637c40c28066862316b40a2c1451bd10ae62f2913103ce1b5c33f86770b8206dc35e80030782125426e41398f020e041be837906e60e4c1ad835d02ea04340148025004e028c0b9800b001212944a5891312ba25244a389430e8e0cdc03a8139129e1e643cd858d08c61dac3b087d70fc20e2c17382b912b20c4428486ed0dc216b44aa855b12b512963c0838106fa0de41b9839307220e341ad835d02ea053c0868029004a028c0b9806f0016002401187c30f0a24742c684a502c924761c0837d06f20dcc1c9839106b643c23c2c91d1386269c4ca8747066e04e43cc879b0ed61d843eb87e107160b9c15c89bf06221b6c37686e11376270433e855b0e451296012809d001600243c284fd0a121adc4c680010186031468784a51be237bc6f384c3057e26723c2c463013a002c00480230b5a1e144d68001018626bc15685dd0bca379632886b48f0b0094013809d0016002401189ad0002030c4d782a9030a07440318de50f0a37c2878c173013a45448ab9153224e24543a3833702721e7c3cd87610fc20e2c1738de30bca07a40c280630a1244c41518de69bc7274403a897a8f871e041c0837d06f20dcc1c9839106ba05d40148025014605cc04e806f0016002400687c3100e16342318de302ca13f41dc84dd0b5a03144d64807900e270a6f1c17502ca053c2318de30a121adc4c680011a1e1122252c4a500c9343e1dd81b71a1d2636231809d00160024097898d2146110a4c6c3f51319428e1d483bd000d378e231809d0016002401185ad135a00044d785dd0bca06dc35b8d0f804a009c0058ead0f0a3b5a4d7c46307d20eec0db81e6935b04bc2ac898d80ca37a23e1c17322a2449c48a891f05c6343a3c0c35d02ea00a40128027014601bc0058009001a008c894816b0b3616742cf85890b1a163c3c08115022e1f0c1a883a7131a25744a78075128609243138956931b0d441d3912f123309140f646b78d6e16c435d491784fe43c432b86610dda1b8439189e28f8705cc3e18897128a25744a78949000e1d1c03a82931286251c0d482d505ba197413e47c3922e1d1c48d87c31385245e0b9891722ae1e4448c87e6922f05cc3e18917048a247c893829322a2246416c82d50b82068c4c5c6b30b6a001a48cc27d0b6a197400381a305b9245e1d381431bd11f0e2f2913107d21b5c32883a90b7e1af43e1801f04fa0b523c0c06f02ea05ac2c785890b06167c2cc856b06ba04340128027014a05cc00580090f02245c489895d12aa254c3a3854902c604ec4a887990f361dac3b08821104e165c88584ed0a36256436d86ed0dbe19fc4a4895b068e1c8a48bc00900161e04037817502d6167c897809d00c637a23cfc17322a624548a8813906ce0ae43cf488b8b7e1af2404c6590d651e06037817502d6163c2c485830ad60d740868029004a009c05180a502e6002c004800d0046202448d8781128a244c4ac895512a60cf46f14781804a0d74037817502d6163c011800d0012002c05280a3004e00a40868809123616242c1859f0ad644a40b9809d0f02222c0618919122d246e3a3874b13d124663f381f4922f193c8968331122e0d5c48d8293134a268448c89a306c2451a48dc91b135a264c4d889af05d60d9c88049179316245c4c4898d1bc7) (q (ReplayFast.packedGroup 6 0xd440bb85630b5a0534230833500cd05164d38177057226dc74b81450b5a0cc62328461137a26cc1988961066b06147524331866a45b215cc35102ee158c33f8149055a1b54061865d04fd079612281771306164c0f283a70e8a1d443a989c122b226fa0f2c593048a0d2c1ac89c10e9226b43c841a380460034004800b014a028c01280290232247c07c817702e6027403781e506a20ae40aa815700e60cc427385a10b5213f42848503034609141ae83a706fe0dc41bb86b70942102c4ce89df1356452c3c289db0f3e0cda205c37f06ee1adc48d80e30bca26944d0879f0d1e0cda0d1c07102e601bc33d889912ea25ec4b980e30e9604ec0b189770f82068a198c07302ae05540b9806f066232cc20544a19336038c4eb440b848a0d440bb83a706fe0dc41bb84a1123615ac3ac89d5135226644e8869105ce24c44e484f30f0a27342ae857d0b5a11a423789c5139e152c2cb882710521d843b1880510da1e0c205456b86a205dc12283a706fe0dc41bb84a112360d7423182e30ad617944ce89dd13be26ac4eb89db09e6452c3c245e581c6266c0b1899e8ad70d440bb85630292222c09844a18bca44c433f86770dae199c33e87590d1a274c4ea89a913921d24250433182ae01c40b9806f0cf622643ac897501c604ec48a897309d20cc43a287510ea625f44bd86690a9a0d6e2cb9171094d0cc623182e312ee058c3a4874b12fa25ec33e913085730d440bb817300de0cc4122896712560d6c2d484fd0a120e9c49b893d06fe1a4c15c435b92ce24ac1ad89330eb224dc447893d0d2615ac4958937127a1a4c122835102ee0e9c1bf82b886b724ec4b3892b048a0d440bb83a706b60dfc1b88941125a15e444a8917127a1a44498893509e61f843c289390aba20823c2c7470a861bb42cb87850e6524c61a881770ac63b5c0a48931094a15f40984931890612b248bc7470bca44c433f86d70cce19f449a868d127e128619c86e10a9a128244ac35102ee09141d3837f1282259c49589370d2a19dc15c47e188de24c23c2d161104919de12285e5226219dc36b81e703421af2198c17300de19ec198859b0b4213f42848503126e24f449a874b02c624e43c287c186a205dc08e81488663118c44a8759126e0cc43f0893d0e96245449a816312720b8c1c987c1228a249248ac35102ee158c0a4888b0347428c00381a30041222e06284ac8fc3118c3a991310cfe0b8c33e8935127224fc3a4816286631d6449b892b111e24f434983310ad71d3c35b8cbe866324ac3ac8937111e24f4349874b08c605dc171893902c624d42b185ad0b160ae2171c17712290796011800d0012002c05280a3004a00a408c891f01f204340b9806f03ca05540ab807312be15ac27385a909fa1424281896f06ba259c12281770fc226744ee89d705c61d2c3368293058226ac19889168fc3038c4d0899b0e960bac33681632292267c2a5879f132d0d764e5896706b915ae12289790ad6118c445875912ce05dc3f0899d13ba1d2c14989ab06960dc41d3874f0d6e277c3488cbe8fc3038c4d087e112e21d3c4d286b70d1e32fa4b8c177074e0dfc1b889a513261a3c28d899f122b157448a47e185d61d2c19883590716268c3f0866b0ec21f4414c456b848a05dc4b3899905c625fc2b589d10e960a4c4d4834b074e1d444b889d292ff0dfc1b889d522be26a24bcc9850eb225be4c480e31302259e1bb89ae9117118c12287530bca44c42b5895b0dae0fa4328837f06ee222a4afc07102e601bc33d896708c6257c27385a109fa1424281897512f625cc3a582eb0cda058c8a489770a9625bc1fa841d00c2110c0c7896b823a3d324afc46300e2055c0aa817300de223c4bd874b05d61d644ba80e3027625ac4af875112fa25c619f914c92bf05dc4af85ac92d715742b1897702c625ca4afc4ed05d61d2c2bf858b12ee25fc347851b12d625c4125825312be25e419d838b0fc21f8c3b087630f7e21b40fe87838c7a1b1a28dc2eb0e96146a3acc4630b0a0ee422441e58046003400580a5014600940148119123e03e40b9806f1252079410c824522de26bc49587590ad624f23acc91f02ee046401280a302e6002c006874b05d60a4c4c8892d00fe0d2c3b783a70eb21d443c1893f01ce0cfc33584ed058126be12289ad833a08c24c8c74b02ee0a4c496834b074e24ee3a78755128224c6313893a8ad705dc3a985e5074e07a41aa818e83cb24a40bb817300de19ec51181e509ce168427e85090a06459449b893d126a24fc3a582eb0cda058c1ac9149127205242a5811d088624c20f2c92922b6118c0bb895b126e0794447893d0e9615aa447c4630bca0faa250c7330e22223c448888283cb256c49b89291256079449e874b052624b4250898d8696118c0bb81490236428c1f341e588c617941f483bd077626bc0db824b031e07924b4c407126115ae2b584a10b5915ae175874b0ad615fc2c5893912821a3c1b5896912e224b428dc3330dda146a4b8c17706960dbc1d3496984a618a449d495b88c60ee41f340f982ee03e2493c46307420e743a5874d12b2255c2efc5df0c99247e0058009001a37a404e9120923b01d40398926922f0dc41d349158afe16b2489c503095d19ee33d8548904315f42d6480798ea31dc1d347df8cb20b623cfc57f08c61e023ccc57f0f03) (ReplayFast.packedGroup 6 0x13e433dc4431349177e3a8874f0ea62dec5be83a10736199c3358b17209a0aca2b5c10113490d762d583a50746017c060421b8eaa1d4430c81f706621d3c460875307460e841cd83930372086c32a86850b6e0a040c282a9018e09fc182833b0b7a16e41ae80131956060c3d5819886bb0e8c1d0839b072633dc685816306ba343219dcd05002632e210dc74f06761d543a8861907420e6c10d85418b262c5a1aec1990bee1eb43d887570eb621e443286f50d3a143c25b849684371d3c3a98b7b169a13dc3aa8b7708b21d4430b8619066217f45be874507460e4c335833f05d635ec36485e70b7a21ac4368d1f0ec21d8c44288550e26190c2aa821b048227e456b88f500c208c4041835c86771d543a886190e9e1d4c5bd8b7d11820e842a0856b0bba16dc3319133162e19ac3aa87510c320e8c1d0904d041e0d74640803b0676006c0f0456b8e9e23043aa87510c321504198875316f62df41d08d7b0cd62c5c89980c70ad515062d585a90caa16dc2ee85de86631d3c3a98b7b0eaa2ddc46087510b5616a42e385cb0b9229ec5a685410662195430c85df8a920f92198c5df0e9e1d4c5bd875116fa1d545bb85cb14f60e8430c9133162e19ac69a904d0e9e1d4c5bd875116fa2c5c33583308cef19ac2f2cd3506630cc468445df8a821d3c3aa8b770ea62dec2e48b4d0b9629ec2e388c10cc6031c13d856b8eaa1d441d183a10c3206140f4803b000d15063aa87510a8218643a7875516ee1d4c5bd85cb14f60e841cd856b0b270614159456b8e9e1d4c5bd875116fa2c5c3358d4a8ac7018420545418e9e1d545bb875316f617245a685cb14f6171c46087510b5616a430c83e50a92195c2a045498ea61d441d183a10b6e1a142e1818503c515062d485a5095a1d3c3a98b7b0eaa2ddc2e58a7b0ea20e841cd868b0a37061415444e7997e1b0465c44a1a1fe21aa221c5a9074a0e8407e435d8e9e23040038c810e9e102c1ae89f8881716941d2839b02990f460a689f886bb0d743a785a9074a0e841cd80c3055a03f465e8b17019a26921aeccf1026a32f219dcc9d0e9e16ac1d283a318ca02fc04f88f4866f0e6c1c98057065d0cc61448cbc82c7197c0b142e38cc20cac061827e858310ac6b042938cae42020f2c00918c5068e0938006830f42fc0cd41638ea21d3c37f853100ad05163da90d7076904ee15d8b1082330314003410d8eaa1d4430b40fb8e9e162c2d640f9849606140f040a589da1d2c17383630d260e2c36385410fc5028e1d483d0805311a41f340278b3e1122012c3930b3e05a2010c029004a009c05180a502e601bc005800d0046043408c891f01f20b841d080fb0042248c4a5807102aa055c0398943129e249c231813b12a20cc427385a109fa14244a9895901c6058c4a3895505e2251433691490a9625341fa841d00c2061c4b584428277118c44b83a102ee158c28185ad05c6162c2c2895512ba254c071894705ee0bc44ac89450d1e146c4a4835d02360a4a010c0fb05c205cc03782f905e60c0409d81a302aa055c0398145113a26544da8983137e038c3a589b90f22008408d8293136e13cc33682c1067e27042b481e48527158c0f2411b8236001a0f2c3950571051618082f305f20b840a281e505261d64250899d13122774279866d05820cec4b2833303d626aa149c30105e60be41708985133227444e4874b09e619b414982c113520cec0f5896283cb12dc07184a1133226044d084f30cda4524231874b0a9617943cc8996828b0c0417982f903ca0cdc3ac899d131227743a58293028a26aa19bc30105e60be44c2899913a21d2c149814513510796281856306020bcc17c83a102ee038c4cc89811342118c17185ad133e162c4d2868f0a3605144c941a386020bcc17c8173125224ac49e874b0526287417c814583d645a209dc2f301f601bc48e813b0a92051403880e312da1d644ba414581f624742a482f302760c0417c83a1072a0b840b9892f125224f43a58293143a051449a84f30cda0b0419d8925034613f449b8163229224e42a5811f12d1068e231895b05c624dc0b18938828b24742a485630a06263207dc17705fe0bd40d1814514e2038c544850101f5068e17f8177143d05160bb8cac81f3247c08c8029004a009c05180a502e601bc005800d0046051407c8923129601c40aa80731286253c0d18cb3112e079419b89510662168427e895301c6058c4a389550f82001c1aec1a922cd0cde1a8846302ee158c28185ad0b0a254c071894706ee0e9c121818b1d49068e4a281a30e8a1d443a98a8d22b225620d1c9451296118c0f281a312a20cc4273859b09fa14244a9895902c60bac33689552292152c3c0894c866b197416a433192a2118c171895b12aa058c4a941a39296140c0d141e58e962564231874d12ae09242ef41a39296118c0bb85630b5a16144a980e3128e0ddc8b583a7048645a20a2c91f02ee04640868029004a028c0528173013a01bc0058009001a008c07c81a3113a24bc038815502ae01cc4b689b5048a07941a88cb3074e05141bf837106ee139c2d089c3134e265407189b909f613fc4db89bf0d221e144dd87c1000e00861e2819f00410ae60bb8148828b0d441228177074e0dfc1b883771386269c4ca80e3137216140a289bf0d220ae44db84f30f0a26ec19882e28573)))) (q (q (ReplayFast.packedGroup 6 0x16f40e885e8814b208408687530e9e2fbc3a88bf10eaa0e841c982810cd602946c082930d0a34cc2d886510bd2360c0e885ff911e3472052c7530e9e1d445f8828110421d545f585ab074a0e8c1d083930bfe21e414986850b62194432a85e903ba074406082d711f6054c0b982410b5e0a043a887530d1612643a7875517d62fc43028abb067e2fbc41c875b1026214c12c8b8703d629f4052847b1a85214e24c8d3710a634ba43cc74f0ea22fc43a98bef05d60cfc3358281104205f43a28897052a1f443b0886b0d9213dc5d9818d0bba21e244bc8210ea61d3c5f7875117e219ac43c889584ae0e841c985bd0b72347c6c3888f85ae222e15e815290f31d4c3a78bef0ea22fc43358c8110421d542f481dd00123192429c69308f520ce3e5825e904331f40078cb8900b20cc2d747f78b5e424c1f747e198fa004468247ab805e1e123cfc7530e9e2fbc3a88bf107420e6c333866b05662c7a3ccc79b110e1e2a3c8cae700ea2f5a3c2c101138d1e0e33382b28f03006c05f475987420e6c159406d826607dc302805300da31fa3abc7550ea635ec68481dd0bdd19ee3aa87510b8618646c182c31a39150636483d910e221643fb44c5806a001a1e8c01b000d07ee1d183a121c5054e2d485a503f6054c25a433b8eaa1d4c0c285ee843716ac2d2842482b307740c541538e9e1d545bb875316f605645a685c909ee11643a88b7d0e8a16a41d283a10cce054c55b823b0c0a190c42a876310da1d5c364415386761d4c3a8875502b2179c2d886850b7a17bc333821b0e9e0e8c1d0839b01f2061401182170cf601343a7875516ee1d4c5bd8159169a172427b84590e8a0bbc364886d0ec6054c0b8877913f2016c47a8241015d054e026874f0eaa2ddc3a98b7b02b22d342e484f70ea22df43a283d102a6180c47a805f16a90cee333874f0eaa2ddc3a98b7b02b22d342e484f704361d445be85ab0b4a35e43028603156e2d54212804d00be018447a89f902a60bb41758a7b162e061419d41fb8ea21d3c5be875316f62d8c334875516ee05645a685c9043616ac2d283a1073613145aa8425009a1d642b58d810c0a2adc02f806111ea27e40fd82ed05d6150453d47598b4a16ac10d874f0ea22df43aa8b7702b22d342628b55084a01343a98b7b0b9216a41d283a11af2181455b805f00c223d44fc81fb0eaf0bbc3cf456b8eaa1d4c3a886830b62179a262c6031a91096e103806682b3056401185a90e9e1d545bb875116fa096c5aa860304360e941d08cbb02022694204c0ef19ad096e10d8d4902b2008c10d874f0eaa2ddc3a88b7d0b5616a42d286050f322adc1ae88f5084a0fac02680610b8e27e40fd8b6304b61e040a9425b82b2008c3a7875316f616a41d283a109f215aa0a9c7510e9e2df41a285550eaa2ddc22e824102e61d4c5bd8745074a054a0fdc7510e9e2df41a285550eaa2ddc22e824102e61d4c5bd8745074a19a427981538d9221ac43687610ec61e6c3bc8829027e02ac2cb810302a601bc0128a3882b316ac2d4825b0b8e0fac3a7875516ee1d4c5bd825b0b9629ec2e3821b0ea22df43a287590f06010401f89a511ea05c427c845d02b22d542a8860303f6013405787770ef21dec3b087630eca20143c6882b081203cc2cb842f16be41245b686b7098a360a0fdc74f0eaa2ddc3a88b7d0c06086c63f805503f505663a7875516ee1d4c5bd825b0b9629ec01f88f5008226943c18759043616ac2d28159084907ee20589f882b31d3c3aa8b7708ba1d4c5bd84f902e21d445be804d015e1ddc3bc877b0ec21d8c3b2879b0f7e1e343f2882b01e605644fc8061156e18141a181fa82b31d443a78b7d0e8a167c1d283930aaa0d142cb813f0716056408181671471096e10d874f0ea62dec3aa8b770ea22df42d585a90b4a0e941d087850c0a180c55b8b550f321e44212804d00be018447a89f902e609042aa834504b61ddc3b0879b027e05043ab84f90f3f03f44d247998e9e1d4c5bd85a9074a0e8417787830ad51e463a7875316f62d8c279875116fa19a43aa8b770f0a180c5aa8605156e086c3a283a307361b2443687630ef21e44630835d18ca23d4120868b0d06096c2d88217030a17a23c8c74f0ea62dec5b184f30ea22df433487450d9221b43b187790eaa2ddc3c2860316aa181455b821b0b5616943ac842504b7013402f88f502e6096a3c2c21b1a911e0e17682ef14f601044d247818cce12d23acc23f048229ec01f88f48eaf040c10d874f0ea62dec3aa8b770ea22df43a285ab0b5216941d2839b096a052433389f90d920f4409a886d0c0a180c3b18ab716aa1de4212805f11ea19f6120825b88ba02ba10dc74f0ea62dec2d485a50436096c27984ad16c5177e28c8d628713090422e864286630cfc389425b84361d543a886170c321d3c2d283a50736096c19889f900c20532198c3310bfa1d3c3a98b7b0eaa2ddc3a88b7d0e8a16a41d283a10aaa0d1438983d1110a0e2417682ef0ec229ec4d288530202190c02084591699096e3a7875316f61d445be85a90b4a199c334825a87a30d142aa86c90e2621ac443888484371d543a886170c320cc42fe874f0ea62dec5bb8b7d0e8a16941d2839b043629ec176823f0bbe19f4364886b10da1d843b1888510aa190c2c8845d0e2623d41a2805f07a119f63a7875316f6) (ReplayFast.packedGroup 6 0x303a052c7550e9e029214bc3a307420e6c1c980170fa507f63aa87530bde1d3c62089e715622f3c2e7803318c1067e69b90a71a4102963018609158900e601c82970cce01b402681fd0b8e02943a9874f17de1d545f587450b56167c1d183a10fa2110c4e3817109f21b2443687630ef20c543c088fb0482117405780ab004601bc0f0801f033e11243c8431583fa1d543a983a1072617a42de85b905ba0e6c1d080a5052e1d4c0fe87510eaa17a42d8868505521d3c5f58a91047e2fbc2e3866700721d143e88443138e13e4364886d0ec61f8c0b8800117e20c543028abb0b4a0e940a9827f03d60c9c573814906c628141a2838a8fa31d3c3a888c9000e0a5c3a985a90b4a1f4432b80c7104312b434147d1852e02943d5c39b07421e7e154823a8f3b0e841c982d88f0b0cbc0fa4039814a1d3c464875317de0e841cd82ed05d60b9c5488b1f02a600e4003826505510a5e14b80a50e9e1d445f8875317de16a42d283a107360acc22184af163e271c5ed84098cd62c2a14bc40904ae02943a7875117e20e6c0fe85c70ea62fbc3a285a5074a0e8433180c708860acc4e38b1f04fa13e41778327052e05240668a048f0316ac1d283a3074200d43c081e0852f19ac19f82970d921f44443886a80731d4c3a78bef0b520e8417789c70072446a204c74f0ea22fc4052875317de0e841cd82ab0cee2c7a18ac10d014a341c0098cba852b1d543a985bd03ae17a2036c0a5021a1d543a78beb0ea22fc41cd83a3042e2aec14a88fb00da102c50242998576054a14ac74f074623242d583a5018202f400a80070e9e102c502810d0eaa2fac3a88bf107360e8c05282171576181463f8d07074232ec09a8cef01860a6469941fd8ea61d3c5f7875517d60a5454885cb197207f446480070886271c66a831501de005463043158e9e1d445f880a5062a1d4c5f7875517d60a5454885cb03fa2324003840919da0c9c5c383390886271c27c825705da1d142cf83a5072605ac521879f06be1b24187910910d1102605287530e9e2fbc3aa8beb052a2a442e58d050b3e0e941c981030f0a346c0dd8c61002a10223c2c7530e9e2fbc3aa8beb052a2a442e58ced0b3e0e941c9801b081333540b38c9902a2290a0fec1fd062b1d4c3a78bef0eaa2fac14a8a910b9634c40528d0507420e6c65c829985520a620fec7530e9e2fbc3aa8beb052a2a442e580a5021a07f41cd83a3042e16942cf83a50726030c2218cb9029233b466a8167138e01940778a430812318214ac0a5021a07f41cd83a3042e1d3c3a98bef0eaa2fac2cf83a507420e4c0f481e3002e0a545d985c9062a33b42218cd502ce011452184098162054464c4315814a1d4c3a78bef0eaa2fac0fe83a3074207a40f18017052a2ecc2e48d050736232400380c319720aa4698829985122c7a14ac10d07360e8c05282170e9e2324003804d00461e7c3a98bef0ea22fc43aa8beb0e8a16941d283a1072600fc02088fb00ca271c0b9824108ba02bc27c82ef0eea1de43b587630fae21b4362868d0292040c061811b023a0aa416c8b8717ca2c7c0a9833904b21b9c18a41fd814a04343a7875317de1d445f8875517d60e8c1d08abb0c0a35e42e485cb17662a440f4803f11f601b45028067081502960fe818b040e029212dd0630b5d07f6052804d02fa1d3c3a98bef0ea22fc43aa8beb0e8a096c5d984f708b217240fe8abb030a2c7c335833f05d61b2443587610fa20a5411d8d7b112a179a11dc7530ea216a42d286850d16195425641fd847618141a181fd0c8643ec3df425b8e9e0a6401f825b11f50a66086874f0ea62fbc3a88bf10eaa2fac2d483a5074210243358b1f030a0a62204c0a5009a05f43a9874f17de1d445f885a9074a0e8412d88fb081228140358555068a061458f82eb0f3a03343c2479d82de1e72204c3a5014a04343a7875117e21d545f585a90742016c14ccabb0c0a318c0808cbb0812271a12dc09d04b602960be810d0ea61d3c5f7875117e21d545f585a90b4a0e941d0839b014a17242e58bb31522087c47d882102e61eac0c28b1f067e053450282990202271c066863d19750a6617580230082271c27c80cd01ea0a648aa878a90e316ac2d483a3074200ec8a74853803e079a3d5c74f0ea62fbc3aa8beb014a17245d985cb1522087c47d810d0ea22fc42d283a507362aec3028c7f00a61eaa410c74f0ea62fbc3aa8beb014a17245d985cb1522087c47d810d0ea22fc42d283a5073619ac58f8185157601b43d5421f8b560e941d1803f018102963a785a5074a0e6c10f80a50f570534502421f8f561d3c3a98bef0ea22fc42d485a5043e19a425a8bda8f771d443a78d331a221c2c69c87010f6f0cb402b421f90421d543a9874f17de2a4417685ef0eb605f410f47ab90421d6c3a7817d0ea62fbc3aa85a5074a0e6c333814d140a029454885ef05da087e3a7875117e20e6c2d283a5029a28141a2855502de16a41d087bb11f6087c01187aa843f1d543a78beb08ba08fc3a88bf10e8a0e8c1c981c90f6e1ee43b08763110a1de43f18713015a0e2c037821f046229f23ddc7550e9e2fac11f875317de1d142d583a507460304011803d0392271c3dd84f90eca21c436440a58e9e029458f8821021a1d445f8875517d616ac1d283a3030a077455d80c100da23ea3adc7550ea6)) (q (ReplayFast.packedGroup 6 0x1d4c3aa8c410b52167c66d84df0fa10d0e32a868284671d443a7875518862b141a1845b14b20a6404087531882110c4f382ef09f205c446f87450b5616a41d0839307d62f3c49985c3079a0d940ce8b0306d208cc1c587e30ec621b4362868d05b10d963a8874f0eaa310c1a1845b14b20a6404087531882110c4f382ef09f205c43a28153036e03741b287d7121208e4018838b01e61f8c3c6c86f0f191f5e2d583a50746022405f445b81021d3c3aa88df08b6001c250c59f074a0e4c061816688b70e841c9845b05b202043a7875511be001c3a787550726167c1d2816702061a343a98c410886279c17784f902e201343a88c430e8a04540628a1502aa15541a28667027e1284362445b85321d3c3aa844313ce1d4c22d85c10d6a194432d81558ea21d3c3aa8c430ea631042d485a507420e6c15684af02a9116e0a980810e9e1d5446f845b000d1dde50a8555019a05043cc80f08af71f8c1c5445b8e9e1d4c3aa8c410b52167c1d2839308b61a4c61684df018a059a22dc74f0eaa110c4f385a90b3e0c3c0628cdb09be116a187c59f074a0e4c0b341158b4a0e941cd811502910a66040874f0eaa110c4f388df0b3e0e941d0839b0726332c00387d7053215ec18782ac8af71d543a987510e9e16a42cf83a107260a4c2bd82d50d06054c0708c2d0906137447d84de85331d543a987510e9e2cec3bb87510e9e1d546218753188219ac2d283a507360a623ebc74f0eaa110c4f38ccb0102237c003875118861d4c62085a5074a0e6c2048b3b0cd61f5c14cccbd05320334061814914291f5e2218ccb0e9e1d544f3808111be001c20487530ea21dde342857b8eaa1d3c2d4859f07420e4c328865505ba137c49f445b81c230b2204c7550e9e167c1d283a107360e4c154830f84ca030c0a9816701ba296211ac0dd02a5055660c8409167502a68268cd681031d3c3aa844313ce237c0548155003a020c0428c09010233342158ccf03e2017c1fc40818e9e1d54054844313ce05540408a59010a30242bd808316060da400e80150036250c2e3806f0ea6310417784f902e201343a88c430e8a16941d283a107360e4c4a080dd0d1a054c36382d510d221ac3b587610f421e6c0ae8103029228542aa810502822eac0668263167505563a787530eaa310417784f90e8a16ac2cf83a507460e841c980bf0032005c01b803502d6225c2f78a5919aa32644a080dd02aa0544346815319da1b1c16a88690ed61f5c12b87510e9e1d54621832717560ce418740a98e9e1d541d18393121202a449e8023002a006400b803b179e116c3bb85c7046a08c458142358e9e1d542cf8393074a05ac52c87531882110c4f382ef09f205c40268745046a01c40578c870ef225043b1868d10da1b1a3bbc7550e9e24f400b83a31212008c054803b179e116c1d081e302fa1d3c3aa844313ce05c402687511886081c5628343047207e405787bf110e1dda49ec0a90e9e1d54484844313ce114c49e8bcf006225246288c5d0eaa1d3c2d5859f089210cc604494980021d543a788df0ea6006c0fd8c55128216e42f3493d8e9e1d5422189e7121202a4229893b8b5216ac1f347b987460e4c0b0445380021d543a787530b3e0e941d183a10726007400f816b03ce29642dd893d0bce30b485180df181201cc64340a98e9e1d5448480010886279c0b8804d156200bc11e894903fa1ee43b18779015e02a4229806f1812428c49d47b9847a00bc3a787530eaa310417784f902e21d142d585a90f1a1ee443680f312960fa42e381c70d8e06443468940929700043aa874f0b3e0e941c990a3003a3024628816b00e629624a4c74f0eaa2424558823d0886279c017875318820bbc27c8171009a1d142d585a9002a006400b804b129602bc3bc87630f1a21b44a480f292971d3c3aa85ab0b3e114c2248c08929325041f2868d0b8e1b1a4a2c17101ea02bc3c6886f0ef1250e2d585a907460e840f383e903f925063aa874f0b52167c1d0839309c60b7449fcc2d01c2054a49ec7550e9e16ac1d283a3078a00641e08c09017e2f3c484803100e6314249dc74f0eaa16ac1d183a5017e24242d4845b07ce2f3a1c3c387027d24e62608c2c926f355c2158d64926b2b7c57983b115f905061a28140866319ac198493398b634ec1ea8d46853334d468f83a107260a6466c48999a3e33641d0839305ba361c161815285330b5414c48978eaa1d3c44b85c91131225e3aa874f112e2f3a3bdc7550ea218623b2c7650ef524c62d4859f074a0e841c9911b002a05aa497c42b181924b644887a0925703d43cc8140924f1a743e4886190f62182492c30d18f5247e0e7818c923b1d4c3a8874f0ca21acc35a8685096e0ad4140891b88f642d412e491799ae34cc1d0839305b2360c48ac2bf02a521e62d4859f09be21e40cf48fb8ea61d3c2df86b491eb0e841c982d491930e8c1cd8065042d21e63aa87530e9e21e23c0c59f0b52136c3a78781178e23066ac8d71097e360a3c0c7550ea21d3c5e98603179d02963aa87510e9e02943c08c428bff34cc6c183a1072617fa44ec0c1121122662e78ab0912f172c547489593d21a4c4ef488f8ea21d3c3a98c450eaa310c2d585a907d62f4c2e4803118c121e63c8860318821f463498c2c8f231d4c3a8874f188a1a4c61947818c0e2b2a18acb090c56) (q (ReplayFast.packedGroup 6 0x19ac3468b3b0cca137c133893e84cb21c4003406d8e9e1d541d1839307360e8407887d313ce16ac1d28081018224240a080a7187214bc46f85a90b3e001c0fe806d005e2ac443884530bba13741328c2d01be2962036c74f0eaa16ac1d183a50102030448485a9189e252c02a802900d907f63a7875507460e4c1cd83a10fa6279c2d583a50102030448485a90b3e2f3c0fe803108a6317c26e893918b904ce2d4859f09be13742df83cc814f05043a7875511be16a42cf83a50726029c2b785730ada302452c8c2d02d6023421e811909b9029e2878141014e030c09942658b3e0e4c1d2816b0eaa1d4c3a785a91262007400d89e709ba1acc4a041338b3e0e4c1d28141026604ac0b587550e9e237c1fe808d000d029e0a081030eaa1d3c46f83fb04ca02043aa874f0b520e941d080fd18d6029c4f3426581021d543a785ab0b5216941d283a1073603f44f380cd16760aa4826842484730e841c982d50b820b620a0c0f101021d543a8874f0b3e0e941d0839302ce29640a08c39020e15cc637844313ce03740a980a7019a2cec11c8cf50e061bfc13187de84731d443a7875518860e6c1c986db0dce2eac131832e814f1d3c3a9875518820bbc27c875118860d142aa816f01021d142d583a5074604f43cd87610f16209c07a85970046029c44e41418e9e1d542d483a507420a643a787550282099460c80cf194905063a7875511be050411c433184ca0a6607e89e6847308e400342658e9e1d541c9859f01e20e940b38a5911be16a406f80dd185a054c24084df0d6207e20a0c74f0eaa0e4c2cf80f1074a059c52c810517560e6c0a0832f0a5a03220a0c7550e9e16a41d283a104de054c07e814084731d3c3aa83930b3e0e940b38a5901e20544040823918d204d464242398eaa1d3c46f83a307420e6c1c98015003a006c3e989e71286037c06e8941185a054c2dc81f98d5216da0aacc690022322a0a0c0dd13cd03c63a8874f0eaa310c1a285550ea631043a283a1073603c43b08885028205542fe83310e261e0c59d415b811a00920aac1550102086a0aac14101021d543a783a3073600e40868217158a029402c8c7e82831d543a7875118861d4c620834501e21d8444285550e8a05042fe87130cd2306433390ac828302042d585a5084a05540a080f10ec216a42d2803902b608e40fc84ad018a328c09a8cc28473020463641f98eaa1d3c46f8055121200dc003415b8ea21d3c3aa8c430ea6310460c866909e6056c40c8555094d056e3aa874f019e07e20aac0f10ec222143a8874f0eaa310c1a2855501021d4c62087450b5616940aa8c190cd21c4c2fe8425007202946a5868b030a056a119c0a5007105563a787551946056c0aa8b3b019a07e622189e682b71d543a787531882225c2f78cd482ab05040be80f10ec222143df87510e9e1d5462183450aaa020446f87450b5616a42d283a507420e6c1c98185039e07745628155002a056c33382930e221c4c36d85fd014a01b4210800703e207cc197812701fa0ff4044804482b71d543a788df0b5216941d0839b055a12bc06381fa82ab1d443a7875518860d1404085ab074a0e8c05e890900a608e40fc414181e21d840a086670eaa1d3c0ad90ad183105063aa874f01e21d842d588850f361d4462183450aaa1d142d487130bfa0504119815507d508ce3a78755074a0e842d4810113ce033459d85ab074602040608909179e07f4119818500a62b120a0c74f0eaa16ac1d183a5010203044848751188615540b785a50281056e3a787550b560e8c1d2808101822424442879b0ea2310c1a2855502de1d4c62087450b4a19a438985fd02b605060a08055046b1094036415b8eaa1d3c2d483a50742033c0ad42338e9e1d542d583a3074a020406089090b520e84627803102b704044f341558e9e1d542d583a3074a0204060890901e21d844428751188615543a98c410e8a16a42d283e70b7617a4636805300aa2b140368185084a2cec2fe833081e31d3c3aa816f01021d4c62087450b5616a42d283a507461e2c435844313ce13e417780f301e2008c06780c1183224240188bcf07d612d433385c70d9102063a8874f0eaa310c3a98c41009a110c4f3817109f20bbc1198b3b02aa1ddc0aa874f0eaa116c52c80810886279c0b888df0b4a0e941cd81490206046c11a80071756220c08e835f0ed630e43d0857302b508d63a8874f0eaa310c3a98c4104662cec335833f0102237c3a2811b000e2eac08e8c390a8e1b9c38841558ea21d3c3aa8c430ea631041198b3b0cd6116c52c80810886279c17784f9009a237c3a283a10726037c06e8c2d02a608d416c868d0d521b1443587610f360a6450a8265000e03143428154853305c42aa80cd028109962d283a50736052211ac7550e9e110c4f3845b14b2037c61682990102237c2d4859f10d2439c26f42338e9e1d5404088df0886279c119829910d208d41498007018e0994204836502a508d6119874f0eaa116c52c80810886279c46f892b000e099411a8cd8925708cc3a7875501021d4462188df0ea631042d485a50cd2306487384ae89cf139c65e48698ea61d3c2e082d10cba1ad23f1d0e7095908ce11983a107360aa43ebc20703151f460b8892a84670a641d0839b05520ab43ad81cf030a199c11943698ea61d3c6f243658e9e) (ReplayFast.packedGroup 6 0xe843b5804d046a008c22c85c70cce1d443a78753188a013c3a2817105de13e4364886d10de1de42b5867d121d15ae3a8874f0ea6311427c82ef046a008c0b8866708b2171c3a286c910e620bc3c780f30a820f843aa83a50b52167c1c980b1007e05ac2f48a5d0b72037c2718c328a830e6c1d08459046a1d543a985ef03ba1d442f385b10d0a0aa42b5874f11c216a42d287e28477014c2fe8217159508d63a8874f0ea616a422c88e10b4a150411a85bb0bba08ec32b8683095a120c003423b847611643a8874f11c216a42cf83a107360e4c15481d105aa0da426f87698caa16da2eec4590a8216ec3a78751074a0e842d4810113d623843a985a50bba195c3f186828a8324ec2a045dd8bba194435945dd8ea21d3c1d083930ed115063a8874f0ea60e941d085a9020227ac22c87550b3e0e8c1c985ef0bce16e42dd85bd03c20a4c16b8b7d08b7138c22d445988b20e6c2d283a50a8205243a8874f0ea623842d48007018a04540618a5d0bba194441044598cce1d443a78753188a013c3a2844313d60bbc3c880230f3e11645e9479f8f2200643cd478399aa13046b745418f061d443a78753188a150402780190f362f4c2e48d468f3716ac3ccc5a907c91e0e3a787510f0615023c8c74f0ea21e0e22189eb0ef71d443a783a50b5616a41d183eb111e2f4c4878933003a02fa2a0c74f0ea21d4c622804f074a16ac2d483a10a8204041f589eb17a6172465c8c6101de33522a0c74f0ea2150459f8a190ea63114470804f0b5616a42d280230ef60bbc27c8d470b92172c5e98ab507ca00fc040890f009a090422e8945019e307c256800707420e6c063851b00c51dee3a8874f0eef0e942d483a10ed703f44f54541850208ea22cc4590b9213dc2a0476985b21d823b1c65521311d8622d8b7c8e2319442dc85b68c8716ac2cf84468bbb1d443a78753188a16a42cf83a10726137c16c8c3302a61a4c0718cda81971d543a880cb007102960618006810302043aa87510bba00e430f80a51a9117762d585a50ef61092251c32704fd116e3a8874f0f22116c61944098ca2247424c8682861f34dc85b8d7484cb16ec1f542358eaa1d4c2ee408184ca0ea42d585a5061e0a4c104840911ea054c04085ff000e128c11a45dd8b7617a22b6c7530e9e2252251c0c510f11026132830f04120a4c1d485c3081200e400380c50946151e32885b68947013c3a8874f0b52167c1d283a10726137c48b80fd05b2180c0a98791186627ac22dc0e119b51026104821a861f0e6c1d483a1061e170c2db86570f3d0c3e1d483a107261eac32b80c3064e16dc13f85bf05b909961d487530ea20e6c1c98141061e0cbc32b868504d2001a0fcc5a507360e940a5804f0ea61d3c13281f91af10c3e1d4804f00ae194c18785b70eaa1d442e185bb0c321022187c65300ae0ea42db85c30b76346c2e3804f00ae194c3a9830f0b4a0e6c1d2814b07521d3c1d183a10726170c2a48c71195604d40fc44099a3618f468e430f87520c3c02b8653223e3382187cc6f07260e6c0a0832f0526128a0a0c5a507360e940a587510e9e116c20481f3061e03c467a85470412050450c8a110dce27f2078c0f1142227f408589ec8a8f31bc251c01119bd05061d4845b081205040fa81f3009e1d3c2d585a5074a0e8c1cd83930842085c198802504621d6c078848719dd03c60788a3b020e2e92243c63d19d905062d2839b074a052c02787550ea21d3c01c83fb0c2e128c1328603090e0502251c04f0ea21d3c50c8a1113fa1b9c3018d84890f30f40848bae88b71d443a786530e0110262d2859f0a7219541d487530ea21022229cc7d19da04d465c4409890e1a0a1b2c6ef000d0cc61d4843d07f90a660858cf484cf1da43d3426599de31fc09a8cba83fb172c17688570c8507e650b85cb13dd04f602787530e9e2eb42e58a8481e304240828a528103194447d406d9a3635f415e8d30809f1d543a785a5074a0e6c040804f029a2852027c0810e9e1d542d583a507460e841cd839301e201b406087d31212279c027803900aa313c0778c6a8197187c0528c7e809f16ac040804f0b4a1072053c239035d01b63a78755004601b460c844313ce1d446218555068a04f43a98c4109f20bbc06580a6828333a42028c6e814f05bc053413d8eaa1d3c2d4859f074a0e841c9810302ce29640838331187101b602787510e9e1d5462183450aaa1d4c62087450b5216942cf83a507420e4c33484f300da040c0b38a59020e30e429d85370db611d438888890ec6206c25180cf053101b63a787530eaa31043a88c43068a15542d483a5074204f2027c7510e9e1d5462183450aaa1d4c62085a9074a0e840a08103009e008c0368c19027b0a64279816f05de033c053c0f50f3204f2036c1410eaa1d3c0538c390a5e16a42d284ac809f05043aa874f014e30e429980f111be0e8c1d0839b07261f4c4f3804f0dde2a0452c80dd01be054c61682d9047207e2027c7550e9e050407880a7187214bc46f804f03fa001a027c7550e9e16ac1d183a501020304484806d009e313a036c7550e9e0504081806d0ea631041d1839307360e8407887d313ce0bbc27c85ab074a02040608909014e30e429785330ea2310c1a2855502de237c3a285a90b3e03bc017813d15621e6c3b0886b04ca171c36486c70cce))))) (q (q (q (ReplayFast.packedGroup 6 0x32f40778cd8838f102c09b8a1882c319643804137805e1d443a785a90b4a12d460f8cb3019e1dda079c145033102be003801507d1010611581f4807b16fc09b4037806e00f4057804107c2015601787510e9e0e942d485a507420e6c159810102c212d459f89eb038e32f2020c0af006e00bc3a8874f0ea6311402785a90b4a0e8c1d0839b056603cc59f85cb156a07a40f1804100aa12d44f581c781aa307a057c0370ea21d3c3a98c45009e2f4c2e480af01e700bc6bd8d050ea21d3c1d0839b052d02be3a9803d0eaa02ba029cc9d19321b0464f403782fa00f401787510e9e1d4c622804f0eaa0e942d583a3006e243c05f805317a617243ab81c7015f16ec2f34053805e1d443a78753188a013c1f0803f038e2ad42e58d7a806f00f401787510e9e1d4c622804f074a16a42d2839b01e602bc0a68a19006e0f8425a81c7183e35ec65e8c8101b2172c0298b3f156a06145654037874a03cc04e80370b520e8407e8044815f008c027845d048205cc01e83af0ea21d3c3a98c45009a02bc3bf87eb0ff207245e985c909ee0f5a0e4c03d005e0f846a581c78ea21d3c3a98c45005e16a42d284b5183e32cc1d0839b093e19b46a18d47167e1b041568d4f0cc616fc83540f3838e03cc65941378cb641aa079c7510e9e01340188bd3074a0e842d4810113d600dc01785a501e604da018c74f0ea20e941d085a9020227ac3a98c450062013a0e3c74f0ea20e941d085a9020227ac01785a50736053404f8137862a286204fcc6b18a6027c642403d8ea21d3c09b8a190b560e8c1d2803d017e071c487403189f2117412081730b9200c405783d90efe1fac3fc41c78e9e1d441d283a10b5204044f5802f0b5616941f384b517a6307c01880cf18a504de01b87510e9e238400387510e9e04dc5e985ab07460e9401e80bf121e00bc3a8874f074a16a42d2859f07420e6c080814913d6031408e8031095e137461e8c5f183e11dc6194137806e00f40798c85026e32d2079c02f0ea21d3c47083a50b5216941d0839b020205244f58007018a030c48982ad183e035459f403d8ea21d3c3a98c45009e16ac2d4803d0b8e17241f28bd280ab00bc3a8874f0ea631141d0839b09ce32f41598ca910d22cfc1458cae807b08d411f83890e9e1d4401e890f02e6008c02a882f0efa02b409b8d3a80ab1d3c3a8823505de08fc0118753188a1ef402a819103ae2ad417681c6807b08d411f8023005e1d443a78753188a0e942d583a3017a00fc01e804d156a27ac176817109f203cc22c8c1f08b62b2c02d8a19019e115c07a833d0f1e2cfc41787590f7a05f40e4445b8e9e1d445f8804f0eaa07dc303861f1a91116601790ac81e71d443a78753188a13e4026802f0b52169402f805d159628641a080f308af033c2a787d08713008c01787510e9e1d4c622804f074a16ac2d485a5074616542c8845d08ae243c5f880bd007e00f402f805d009a2ad44f58acb14320bb41a087d1062b033c07942ef8f3608d214bccb905660a4459f423f809e1d443a7823f04822ad401f890e846b08d464c8d57026f1d443a785ab0b3e10cc09b42358ea61d542f781d700ab16ac2cf83a3072601520b0c02f0ea21d3c3a98c450b5216941d0839b056612d459f866d183d055e6c08d07052232ea09bc449181d03ce25a8c1e806f167c1c98037002e00642d583a300ab112411880f2806f1d443a7803717a60e942d585a90b3e0e8c1d08393017e243c02a801f01fe05ac4f58a5d0062314403882311611015602a85ab074600dc3aa87530b3e0e4c2f7844902c203ce3a8874f181e055c02740558e9e1d4401b893317a500de01b874f0ea2303c00087510e9e013c3a985a90b3e0e8c1c9862b161208c414b81a9002e007c4f58b7d094a116a017c7510e9e1d4c622804f0e8a199c22c85c7046a110c4f5817105de13e4364886d10de1de402a804d01e600d4487824108ba02bc018802f17a62ad401b8c0f0f72055a01bc5ab0b3e0ef422440358eaa1d4c1d285ab074602fc01b80350bdd03ce02a804d0ea21d3c3a98c450cce08d422189eb05de11642e3874509f21b24436886f0ef205c4027806f01e6243c0418085062903ce120845d015501563a8874f0ea631143338235088627ac17784590b8e1d1427c86c910da21bc3bc8171009e0e942d485a50736053450c823b121e090422e838901e601bc00e80ab015a01540188bf100522f4a079c74f0ea208d411d890f088627ac09b80f282af18ac5844137826e027c64280ef190d04de63580ef18d903ce3a78751046a08ec4878389009e11741cd85a5074a053450c8753188a199c22189eb05de11642e3874509f21b24439882f0f1e21b4437882902e2167c1c98c51189e314c07981370b2e05ac0ab8a5c8713013c12087450ea21d3c3a98c450cce08d422189eb05de11642e384f90d9221b4437845d0ef205c41d285ab0b3e0e8c1c980230032005c00a80ad02d611241188a5d181e01dc584423b874a16ac1d180c1002a02f211ac4590b8e199c3a8874f0ea631143aa8745074a16a42d2859f07420e6c1c98235052a15041f0856b029a286422189eb05de13e4364886d10de1de442a823b043e17a42dc84e305ba1d8211dc16f0046171c02787510e9e1d141d1839b121e010c120845d0712077411d80ae8ad71d443a783a50b52) (ReplayFast.packedGroup 6 0x2e02054ccd507460e84027813d0c7a02a40f1495d9a720aec66e488387360e4c19787f31a46344467085f712491fce0a984b703ea08642d987550ea2066c3d988230fe60edc1da84270856189c1e98b4516ea1b846bf8d6d0fa6443424581fa90af0c3409d41fd929a1d543a885a90b3e0e841c982d712b207f426d819f11f6054c5b58b6710ae1cac31386290cfa348a42bc39307420b5c0a98d8b1a4234dc6ba895d02a61d543a987510b56167c10c8b390c5207d42208b7516e60c1436f88568eff3464670872b097e145c61341fd92b20e4c1d082d70b5616a42cf81fd018a138c0cf888302a611044ad872b0efe35b24aec6e11621256e1c983a105ae067c0a987511b16348469b8d6b0856252c3708b5c83fb07f410c839307420b5c4ad819f0b621d4c3a883a307420e6c1c981530e56348c69c819b0f6a1eb43ee887b107a1f2412e82810d0a362484f828b1b0a4134686495b833e0d124acc39307420b5c6b08d5f1a2a21c469549578fde1f8e2fb872b08a3218c4248638868b362c6908d3719e60c3458841fd87260e8416b85b30b6216ac2d4859f07460e6c0f881f5065e0314271819f1106125c2208125023e026404d823b002a081c02f81e103fa16ac2cf844102a61d548628b390d1e1f8a0fec1530eaa1d4c3a8874516d62d5c5698b6916ce28d44fb8b4f14ea11441b5823702da0d1430181fc926323ec4988d5e91f7247447d494d8b56167c1d18393191a08c4224894c92ab20a435b49538b66143c28983fd1929252e3aa894a929b07d41828c8f047225324a8cc0d15de253e3148c048ed71d543a7876b15d125363aa8c870576252e5888b3902a5252643c8ca0928b08640c3494384322c424a0c23909ba1ada49fc7530e9e013c61885c9178d24f65ab893b8d222fda49cc7550ea630a43488b66926b16a42d284af074a0e8407e859f09b6357c6ba8cbf19b6361c24f84c1149a2d8406e89d692633554495c4c3199921563d088550c5223b248ec4bf098e3342476c75511d924562d983d0921f16cc83a47e395a2423c6b5419f8fc6331c0cf82bf1a2124263d087550ea615ac37086e9174e173c5bf456b8eaa1d4c3a8856a91c31d543a881930c522abc36f8aa6912f23843d086df0e56225c3bc48fb9aea130466d48f5a1ca0eda476ca9f21522f02470c8e10f421cac44bcd7519b613046af47a18ea61d3c02788970f4217345e848e18eaa21b43958d5f1aea11fc407887b0fda0edc1da862721522a7a46fc6f521f211fa44ec8550eaa1d3c44a8891084e0ec449a862715b5225666384c11a3122460cd87b30f6a208c3ee87f310a20ecc31b85c90b9a2ab242ac7550ea62152442c88f110a2bfa447c5cb0b9a2b72445c7510e9e29b453586df14c9222657f8a67110b173c56d48838b6616c4297849690f30e4c1d082d7191a327c64788718e56222a437c7771af921b63a9874f009e30c42e58aa490d7362c6b087550b52167c2718cdd098e0afc5b34857958e188a42acafb14c6172c57c484784721ada40cc5bf0b621d4c3a785a90b3e1adc40c827e90530ad463d481b896e419240cc0c709b91fe6866847e8fa71d543a987d321622d242e58b4a8ebf362c69c8d77057a12fc3af819a8fc7067c15e82c319911f7e6c590ab1a7101b668d806d162234c23e9c7550ea629dc53c85c914e11f4685f81988f7f2d9c53a85cb16d11ef66b58d530e9e16a42cf8ccf09c6131c57e47a7952a2a5c2e48a868f431d4c3a7889715651e7e15d8c7a8f231cac31c477f85821dfc69c478f8b66001a3bfcd610b52167c2718cdd098e0afc5ab41c78ea61d3c0e3477d8eaa1d4c5778aed0b922b623bdc4c719a91de63a88aa321522f123bbccd51a621cac48a47758b3e16a427187550e9e362c6b082c119ba131c3b5cbfb0c522fd20e3c1c70ed61a443478ad28ed71d3c3a981c702a61a4c57e47618ff618e43abc87b108d1b261d0839305ae01b40a9467da1b6066a33cc5c9154118ae15e8d2e8c0f30943708c268bbb16c42cac3a1072615ca2c8c83d0b5d15ce16e827e8ad730fc55785cf179915062d980af8b5616a405744a59a3a360c15e8d3288ef1d440a98b430dbe2d1a22ec6ed0dce00ba22dc40b180611663708c0088af10ac6ac440b8ea21d3c5c58b930dbe2e421ecc75100722e1436f8b8287af189c4768073144d0e262d5859f0b8611021acc6310c56013a19ec7550e9e292c523862914490cee2e48bfe862b2f8c5f0860515710bbe2d7906307650a5e56c8bbd0c522eda0adc3a502b5090633c85b6847f093405e4235a0f2213a0e4c5810e85071e56a908715f505361ac8724826f11a42ac85ac822b11c405e410182ee0532056c65d018e125a02ac4fd0b0a118c2d6404d873a0e3c2e18230806f0a2c1488ebc8063140407e402f8e9e1d440e3803700de1d443a788e1009e0e942d2839b005e008c00a80b1000e243c09b8173048211740568a190eea052408d8115023a22440818baf14ba30f43d0835f0ae60572017c7510e9e00bc2d485a5096a307c1d283a1020227ac0188a19019e32ca018c02f07420e6c3a787510b52169425a8c1f0ea631140e4866d167e0ab41d2810113d6015401b804d11c216ac0a480c3000e00743bd83e717a60cec0188acb121e017422d41c98e9e1d441d283a10b5204044f5802f18ca)) (q (ReplayFast.packedGroup 6 0x11663a8874f178e2efc36f8bc481f3167c2d28539010616e43a9874f074a16a41d0800101fa137435b82b504de07d410c80f9221a109c04484590b2a348c44a80fe8b2b42ec0cd445987a6011449940ff8ea21d3c303845d173a1b7c5cd40f98b52167c26e85a50a7216ac22080f91aee33746b684c1058217e483240f981f222540cd87b50fba214407f81fd8856358c2608cce81ff1b743a886390816117422c40f98eaa1d3c303845d173a2e5c3138b8881071d3c2d4859f0b2a136c04180c30dde03fc07c821907420e4c04182dd09421bbc06185a90b3e165426d85b10ea61d446a888fb03fa4434213892b19e635d449a85170d0a09a4303492b92ae0eda44cc863109107f6041859511f61bbc06185a90b3e136c2d5844103fa35ac6798d750856177628a8bf283fb020c2cf859511f6354437785a909b61d3c0fe860708ba1cac5ce41fd8b2a020c13481fc81f30e841c9808305ba128437780c30b52167c2ca84db0b621d4c3a8874f03ea09a4342893503fa03e46b042338e56145c2618c2683fb16a42d285b10ea21d4c34284af0b3e136c3a78d5111f61cac0178899182219bc596414b8586130c5b2408381060c9c2ee40838b52167c2ca84db0e9e169429c808301ff35846af80f99aaa339c39585171256309a041c59f0b4a165429c80f90b66020c88680cb811e001a041c59501f235442cf85a50a7216a426d87550ea20e942d5839b088203fc2ee81eb0c32032c3c780830292018a065c74f074a16ac2d2839b02961084119872b08562afc50380cb00b200e207fcd6b1aea10ac28988fb17e503e62ca81f5060a0c9c07c8d611abe355467385f70e56145c0fe40f98b2a07d4193859f0b4a14e40f885a909b616cc6a8897301fe056c39580070b621d3c1d08393002a0b7447d827b038e054c07c877f83262a920adc74f0efd03fe88683a50b520e841c98cf31aea145c3c7801502b60b7447d8cdb01fe293c5b280dd13b525ce2d4859f09b616ac1d083930882258416e88fb038e0d643b549618eaa1d3c6b58d750856144c4b0496792ce0b046b6496f8b9a2aa24b5cd190dd633824b3cd8b1aee33d46b68515212116562d985b10b4a167c06389670926125c4b58595064e25bc29d49718bee1cac0fe496f8eaa17142d987530b5216941d183a10f1e005404783f9005217bc0f08293096925b60a9862716cd16562d880c70b2925ae063878f0b62031c0f885c507420e4c00a82dd04f603e485749698e561bd24b3c5a90b3e138a119cd6b1ace1cac119496399da35944afc5fb0a320fca4a6c0a90b56167c1d1839319423234649894d0b7208c42248c9903ea0c9c64489630a1e257c18285f70b7232643aa87530e9e1adc15a85af106a20dc43d88630fda1eb443e819b03321bd41ac8629076625962e78c0492c716cc3aa874f07fa3254215851912c3416c575495f896e07d418285f70eaa1d4c28785af106a20dc43d88630fda1eb443e83b7076a1bd41ac862715fe173c0cb46078ea21d3c3038b94929b02a44a68ca092bb17dc395830503f9253664f8c930b661d3c2d5859f07460e4c118844903ea17dc3958305129a0ff464a842b18060c9c28c8c88929b143c0fec6f520be21f2054c94d03fa02a409d4941860a31ea442c5f70b5d220e2fb90649067145c3fc47f39a460e8c1d081b903c6065c82687b51b0a1f743ddc5f10b211d8e3aa8753179230d42e78aa682771d4c3a785a90b3e2502054c5b90b6602a468a8d571a5604ec062823903f615043e982bb199904ee6b08d2b1a2a0e6c1c9832f19ce07d4186821902763332054c5b90b6616c43aa87530ea21d3c05480c503f6150411c86b7096e1ba43f985f70f76346c68887a11106221418287630ad622240f586191a3a1c2c2d78d1f10721a144268281106522263aa875311111d8e68886270c7a0edc68e87ed209a21ec3b18cf70f92425c68f48858b6607ec2a08d1b0f4234443a883a1073604f448482590dc218f468e904d0ec60aac58e8b3714dd220e2fb84b706b241923ddc0c50a8216cc0fd85b10eaa1d444428d310f42220c4ae896103d61864699863d0ad61eec4af8d3492c31d543a981f112c222224aec1f312c22422442c0c50a8216cc0fd87550ea20aec66a87a11106257444281eb0c32335c31e856b0e1633644afc18b0ec522163aa875312be14bc442888a92bf16ac2cf8441199e10ac3be495d8b6607ec2a082bb19aa07cc484863d19ae41341078cc5002231b2441c7550b56167c1ac88e1032618a4297844115291fce25b87d31a3634c43f98305162209841ac8847a1b21f3a374cd231afe25743e940a98ea61d3c054884689070c3467640a987360e4c19785b90b621d4c3a8874f074a16942cf83a307421ac40b388830152348c68d8d1119c20c3409e848b09060524655868301e2347c15686e881530e4c2cf83a502ce0e6c19781f30eaa1d444ae80a91a62257c4b08963175204f436f848b173d258e2d987550ea211743708c37091607ec2a0856a92c318f4699904d041e33e40088c7292bf34c467181f30eaa1d443a783a307420e6c027863d1a66185c826840703c603c43d0848b0a8102a62d887530ea20e841cd82bb19aa330c18680a9027a122c2418ca30d060ab466c86e9851a2c6c36f8b18827b16cc3a981fb0a821ba448485cd0b96) (q (ReplayFast.packedGroup 6 0xeec411887b218a1e1c3e4868f01d2034412e414188ee11740a041498b7e0e4c1d082d70b76067c0a981491a461cac690414987260e8416b819f02a6167c2d484df0ea605246bf8d8b1aee3374261893916d218a42e587f314e905260a987550e5634dc6ba8d6b0a2605045b783050c522c420a0c75102a611dc3708b7081e3020c2df874f0b52167c06186ef018e137c0788ca11912327c6438233192d03c62df80c30dde031c09e833101e104f62cf85a909be1d3c6918ce11a42331c1198d1881e30e6c1d285a50186052425086ef0b7e16ec3a7813d028235fc6be80f119d905062df86ef018e16c41d0839305ba09e42cf85a909be055c0a08d8b19ba052c6bb41418b6216fc1d0839305ba09e40f9839b074a16940618149094216ec3a784e70c7a07e43ac814119de360c078c72b01e105060f980c3000216fc10781410c0f1cac6a741f9a09a081c0c28d830e5607e2273c7550ea2013c61b86e1173d055e2df80c70b621d4c3a885a90b4a208406380c30eb241342a0413d8b7e031c2cf85a909be1bbc06185bb0e9e04f46bf8d7d19da33541198d6e827b16ec2df80c30dde031c2d887510ea609a434285a90b4a12bc1d283a101fa04f40ab854109ce18f46a444e78eaa1d4c61a8c1313c22cbc06a84e68a8319ec2d485a5095e1d543a885410c7a013c39586df197e35d46c3849f182d055e3aa87510b56169430b820f083904f62dd85bf0b3e16a426f83a107260b743aa83a3031e078c303813d0c7a013c5b78aa718421a54864413d8eaa1d4430c85b10ea61a140ab813d161d181e303867b99ea35dc28a8d6c8c0f1d543a886190a8218f4027872b0dbe4324557454199de145c6b8433b8eaa1d4402786df180d04f63aa87510c3216fc33d8cd6810716c43a8874f010603e6380832d00ae344a054c5f12141020e2d987510b56167c054894d010616e407c8327018607d40fd8541067635846ab87a1027a24243708627020e1104048885102610cee6a880a9129a020c07c85b90676351a22cc50f08fd0cee19388190d6216e406185410b6607ec0fa87510b56167c3d0813d12121b843138107088202443038130820f2a642e68bba81f302a44a680830b7216cc2d887530ea20e942cf839301f2031c0fd8541020e358468a8d57067611642878851060a20f424081670d061f8241ec3a50b3e0e4c0b3883c90a315042d981fb1aae1e8468a87550ea204f448486e10c4e18f46ac8617209a0fd468081bd153120f628785b1060a413c3f0c0991ab622746ac44598b72355c06385410b6602b488686b110a2032c3a9845886771e846738d610ea616ac2d2859f0a7611046a985190ec6189c19d8bb4820f041c6a8423b876e18dc44c87ee820f02a44a680f9018e020c2dc85b10ea61d441d285a50b3e0e4c083850f0a7608ec25b86b1090220640b38683060a02643f08d79113a35ea3f0c7530b621d4434185410b6607ec3f088911a3d1f863a985b10ea21a0c18285f70fc208640f58d49113a16bc41a887b0f5a065c0c590728fc3221441a887b0fda215204cc7550ea2185c30c820f07ea07ac04c423b8a1e031c2dc87530e9e0e942cf83930d6e0ad40b386071a3608ec10c819b0f6a1f7441e88e103e61f8484f8d7891c316e42d887550ea20c1482781eb1af6186444e8d788477143c2dc85b10eaa1d440f881f5060a413c6bd889d1af2185c10783f50133026c11d8098913b17dc385909f0de643dc41b46078c0e344a448cd1d0c7a1c2c2b546078b7215042d981fb0e9e1d4c35b82b50bee25143d0874f0ea61adc15a85f70b7216c40fa904f0c0e222431388908c0f1e841ac86290ad622741fa8607052d22760868d4911171c2c6a54855876e0ed42138606820f020c07c85b3015a12dc08385f7221a109c83247e1a09a083c3f048518f4223843e9410781f2031c04185b3015a12dc2dc854103f6220c49b87a10c4e1d8c36f856a81f3020c2dc85b30eaa1d442d2859f0a7203e46b08d151aae355467385f70a2e041c0fd85410ec618f46ac8619209a083c680801118f1041e3a9874f0b52167c26e86b7056a09bc86040f98b3e169429c80830b7216cc07c81fb020e348c6bb885109823372428c5b91afe15042d4859f09ba1e843a9874f0d6e23b415a88018c52189c33e41078b52167c26e81068ef318f45fe44599116223c44441fd8f421f4c31488e10ec6346428b8ce0820f16e42a085b303f61d4c3a786b7056a07f488683fb084e041c0fa80ff043222543c18595027a242422e85c912dd041e3a787530d6e0ad42dc85b104c6413c22c88950bee1e0c4a285f70726167c1d28167073607c444884070ea61d3c08388010c5200bc3d08c3b0ef22cd2400c7550ea61d4461b8763165e30d43bcc66b1af5041e08387a119da145c6b741078eaa1d4431486df0ad6295c509810719d911663a787530d6e0ad42dc87550ea2116410c81eb0c3219f468d8d1d0c7a23b222cc7550e9e21546768d6f0a2e2bdc6138629184107f61c9859f074a059c2d5844108b222542fb8779043207f40cd87b50fba21443d98823100217dc3a9859512c618dc2e485cd152d1de62d5859f0882181c14b893706b2227214bc7550e9e0a5a22cc5ab0b3e110422c88fb126e1de43d090a90dbe2a7247dc7510e9e2fe45fd86df17e5181e04d80151265) (ReplayFast.packedGroup 6 0x136c2de85a50fca1f8429a48158866355a3f0c5b30b3e16ac041806f08920fe43f0808300de1b941d285ab0b520e841f480fd00851fce3aa87530ea21d3c5c48bf517f62fdc5fc8a930b961b846bf47e58b3e16ac041806f08921d4c3a7910d01fe11dc6c58617927a2fea0d1c0990b8224c414c839b07260cbc2d4859f0132170426d85ab010601bc22485b30eaa1d4430b81ab035a07ac30c877908ee068c1fe47e19aa203e443747798ea61d3c5fd8bf716ae18143488d828c2f0a641cd8393065e16a42cf80990b82136c2d5808300de11242d981f10ed611dc1fc83fd0dca04943b184a180ea01dc47342998b52167c04c85c109b616ac041806f089216c41c4861703ea06ac13f80c30dde1284886847712622e24522867905322fca30bc3890b52167c04c85c109b616ac041806f089216f43aa87510b4a0c9c29c910d08ee04ec30b81eb0c321f843c0815b118207e43bc47e18cf218146c246178b52167c26d87510e9e1dac5798af115d61b7c0ad413b8b3e169429c85a909b61d543a782190ed6056c0fc905a8133185c04c813a8d631d4c35847d580de0e4c1d182310b3e16ac22487550ea6346c3bf82970f42188c3d3c62912c9188e3aa87530f4d185e041806f07260e8c118859f0b56112404c83a105ae16a426d87530ea21d3c2d281f5060a185c4ac87c5046e056c219821d038e2bcc5778af11a6e35d436f8aeb158e188c29a4617810601bc1c983a3046207d404c832d0c2e0cdc3bf47c580de0e4c1d182310b3e16ac22485a909b62564219876a8f7f1d543a987be820f24243a98751020e1b8453f85cb171d056e6b0815b1b1508de11b8d208c0b1d543a88bf517f2181455e47819aae35f425f8d6e8cf71d4c33d4617813216c43a8874f0dfe0cb428783371a2a185c690477f886634523b1c7550e9e2ba4374caf90c4e2bf204cc59f0b52137404180990b3e16ac03784490b4a0e241c983a3046207d41938539221a11dc2d887530e9e1adc82786e904c61d8c5758acf03f236223b1c763043a34523b1c21d11291d662cf85a50a721d543a98aed15de2bac53081f90b9635fa374c59f0b5601bc22484770ed51ac6444888f14d2172452f40998132357c041806f0b5616942cf83a307260e246c58449046207d41938539221a258233dc7631552172454546798ea21d3c2d2859f17f62fe447d86e10a720c9c5c442379a2a12fc68c40f98ea603e411b4617a12234622efc5cb1af115b6395870b005d11de21884331aa504f62cf85a50a7201bc1c983a304620e8416e813d043a071a1c4c5b10ea21d3c1b1c3290e010d761618cd10dd6330a19fcd1505863332162c1550e9e0b143bf896a85cb23c40388a34858b1d4c0aa869112d6064c5504099810601bc1d18393046202620adc4bf1aed055669182c319b902661d0839305ba026207cc75311da42a433c40998b3e169488381f5064e14e42d484db0106071c10e8d1502b6348a041c5b10ea21d3c04185c301f21bfc2878099192605542968c95044317e483e415581f21d3c2d887510e020ca404c8c8f0106170464f85c319261bfc28783050ea6325c25f847f102a208c3e6825f05021a14642828d19390266041801b045603e43a785b10ea21c0419686ff074a167c1c980990a5a0e240b3809a8133020c3a785b10ea203e438083290b820e841c982d90132020c2e08d4e8133020c115801b035e170c2e0874f0b621d4407c8701065a1bfc0f8859f0b4a14dc2d484db0b7a1d543a983a50b560e8c0e38099209a073c10383e90182025c1fa893302aa1e0431489390d1e2f2a0aac755007218a45d8409981061d3c2d8875101f21c0419686ff0b3e169429b85bd074a0e8c1d0839303d2059c041822b03e2006c3a785b10ea203e437f870107460e6c04980990162085a07cc0830b66055400d80f9000d055604185c10b7a1d543a8815481f3000411080830b82170c2de81910b6616c43a98751074a16ac2d4859f07420e6c1c9822b03e207d41978127018a048407e84db0472026c04981af08820fec02f835d043e073c1548685126a071c6a887770e5624fc0a980f9123a0afc6664221810617042de87550ea208840aacca11932327c395804f0c7a326c30c904d041e0552110c221018e2454041423791da2f0c2e58a888443020c2d885a50b3e08843778539064e07d40d5827e8443020c2e085c30b52167c26d874f0b5608846508c930892327c64b89530e5612fc6134221810608ac00d878f03ea020c2e085c30b52167c26d8257032216c43a9875104de09a42508685088624d40e380f90c521cac49c891d1ac103e63a78745005e013c0a9856d046e0d8c0b882e504421f1442c87e50faa0e2c162833f01c22cb2041c5b10ea21d3c07c808281e30e4c1d082d7033e1ba43e9886e8107020c078890f192108ce39581530f42346c1618cd483f307e42ef8cea83f3145c2898ce882971d4c3a7804f1876172c55540f1810616fc1d0839301e20b5c4a4814b02ae10f40fc848b033e054c8628d4f0d1e430c49c41f98b7e0e4c1d082d70b7616c43a987510b5216940cf8153095a1a0c86286071afe362c3608d8882af16942cf853b018a14d20a5c331029316fc1c983a105ae16ec1cd8149018a0cbc0cf81f502a608640a08d231b1634e46608cdd0fe6066c37487b30f5a)))) (q (q (ReplayFast.packedGroup 6 0x35f40fa83e9065a35fc11c877687d316f42e1859f0b56020c0378449102a0e9401287a681f334c404c808300de1ba4062823919aa33b415f8151146501d609e85c30b3e16ac041806f0892170404c8075043203e46af843302920f4c3b183b3018a1fbc66d8cf310c605443b7807e81f304f403a81ad0356170c2cf85ab010601bc22480990b660fa43d081490fa611dc34a83fd01f2122c00343e9827a170c2d585bd0f31029e263863d19ad01d61dd813d0b8616f42d585a900ea0fa400b80a6877704f42e1859f0b56020c03784490b8216f404c80c70ec60eec6be8d5f086605221ddc389027a170c2cf85ab010601bc22485bd0f36355c40a8d7f0bee1cac3bc8219035618e40a9884f21ca0eea3bcc0830b8616f440a859f0b5601bc224874f074a07d4193802519da1de4525479b827a026406387630b86167c2e085a90f4201d40d587d30d2a138c07c4075874a020c03785b3013204f42e1859f0b5611240a48477103200941fc875503e21ac4372807500ee23a447285cd11c51d8e2e185bd0b6616ac2d483e90907005c003413d810601bc1d18393046204f2036c48300d9188e3b1867c877f28dc03988f287771d4c3a79085076d068e51f807311f105263aa86230292173c2e58bb682931d543a98c050b9a2ee209ec099010601bc2d987550ea61d3c1d281f103460efc2dd85bf1a4235f410e86b1077605242188d6b07f22064372802507ae04f21dfc1a3010601bc2d5859f077e1e6c69085b908921dfc0a48d1a8f370efc0d181f50132020c03785b30eaa1d4c3a8874f0b56167c0b1879b066e112440c847715e605245788aed0faa16e42f78d5f1b1635ac1e986210dbe437a3eac08308ee02640b187530e9e17146ab8d7f1aca188436f83f30ff621ec3f687ad076e42cc25b82b50d6d1e6e04c816301060efc0d181f50eaa1d4c193879b0b7217bc6af8d8b07a610cc2fb82ee8f37167c2d5808300de11241d280250f361ac440a87a799da0cf43bcc15119a90efe0d181f5010601bc2d5859f0ef2345469085b908921dfc3ea83d307661fb443d87fb106a1f840fa808300de0e9419387a6834702640d187e50b7620f40e38821077e058c3588d1a907b1a341d0839305b920862dd81c7077e1ac41198d7e8fcb068c346808300de1d3c2d5859f07420e4c3f284490efe2bcc3ac872b05ae0e2469148198a5e0ff23f2c1a30d1a0e841c982dd0b3e16ac041806f089202640b185b30b621d4c3a8874f038e1d6423b843307fa3584240872b0d0600bc5838af50cd2356a3accad10ea61d3c579869115dd068e0fa80830eaa1d4c0d185bb0bde0f4c3ac87791a2a1dfc1d987ed10f61fec41a87e18f6e0cb44428d228f6f16c43a8874f07360e4c19786ff0a92143c68b85f907e51d8e3478b5a8eb3068c2dd859f0b56020c037844903ea0e9419380250ef21dfc3b143c78b56169482682070849068e34681f5010601bc1d287590ef20d640d183c7065a1e9e012876399c20cf40a88cc683470eec3b181a28ef3087404147598d1a17122a4c0990b6215063a8874f053314b437f4297909a21920a5c84d10fd05263aa875314c22bbc2e58aec827b013c58385cb14d90266041806f0132170c1c983a3046216ec2d985ab0b4a0e840f881f50532052c0f181e7209a081c00c8007084a0fe409e80c9065a049c0a4413d82960e8404c85bb0b860e8c14c85b3052e12dc041806f072608c40f881e3040e16c42a485a5209a16ac21283f903ea0c142df8389064e04f46be8d8b1b0e360c2a0889c8297020c03780990b860e4c1d1823103ea052c3ac832d066e344a3acc0990b7e0e4c2e183a102960b5c14c808300de0e8c11881f5060a0a5c25b85bb078e071c6908d37033e2c421e3c7530e9e0d6410e8d1b1a42348c395804f181a172c54d414b8532020c03780990b860e4c1d1823103ea16fc2dd85a50b3e0e241938539221a0f1c10e8759086235946b68d6b0e5607e40a543c79a36348468c8d171a46144c395814a8533020c03780990b860e4c1d1823103e216ec1d285ab07420eec1e3877903c6079c10380bd05311de6041806f0132170c1c983a304620a5c25b85bf0b760e843b1821d0d6235f40e382b505ae066c1c487b51afe1f742fb85908ec70e841c98d1b1a421e8434a872b0fa6348c88382d68dd30e942cf839302d512862998056852f02642df85a90b3e137c14b808300de02642e18393074608c43aa874f06b21ba214bc08300de02642e18393074608c42df85a90b3e0a5c25084df0ed51286041806f07460e942d585c3072608c40f885bb0742078c10380bd03ce00641dd82998886011214bc08300de02642e18393074608c40fa85bf0b761d3c0d1876b077e0a5c68d8d7d043a2bcc39587b71afd0a5e14b87550ea612843d041a3810601bc2e18393074608c42df85bb0e9e0e841dd83c301f2346c6be821d038e2bf416b872b071235fa04cc59f010601bc04c874f0b621d440d18701065a169437f85370b8216a426d83a5004a24c414c44a18c461e9c3be42998b66167c2d5808300de11241fc85c10b7a1d543a885a9053206ac0d081eb0c321de440a83e501f10a66041806f03e21d8c37284a1148a01c447e41a38132170449881a2820f24243d08627020d068e04c81a303ea06b40d081ab03e60a642d4859f0b82) (ReplayFast.packedGroup 6 0x16a426d896703f2231446683b111a5009e2d4859f09b606443a883a307420e4c013803505ae042408181f5043208c4037819f1262054c0cd8b4116d61ecc1b086e10672208c18987870fb2221c3d1813b1abe3124666873102ba03aa09dc191033e0e4c1d082d70b52167c26d89310eaa0692084c19107260e8416b85a90b3e136c2d2839b00ae14e44ac81f5043201b40f9813b1a72259c67a8d8b0fbe056c3af83fb057a042420389f68277167c2d280570a7206441c983a105ae1d543a986dd01fe05040d38cf31aea34dc186851717422e7c2e590ee806b00942db87530e9e16942cf80750cae00d429c82c5027500d603a80270b52167c26d819107460e841c980c303ea08c40fd82dd126200d42cf8191004e07d41c983a30462030c0fd85a909b602bc11988971af9115e06181310116001a162c191004e01d40fa82190b3e169429c845707fa109c1628d8b02b601c2162c02700ea167c2d285390b52136c16244578b3e169429c85a909b6259c162c93101fd009e2d4859f09b606443aa83a10726009c16b8337065a25641358219033e24c40d2c96d034909ae0c88337065a16a42cf84db12b20e4c1d082d7060a09ac1628359038e34dc0cf894a858b06444ac85a90b3e136c13589310ed509ae0c8839307420b5c2d4859f09b61d54213819f126206940fec1530c522d9a013c0250b6e1d4c3a785a50b3e01d419386570a72009c09dcd5f1aae35846738d551ab61cac36085171875009e2cf85a500ea0c9c29c80250b6e09d42d5802702760ff40f880cb089104ee3aa8751004e186403a8327004a16dc135827104ea195c182819107460e4c4b3813b03f2086411881fb031217dc2d78835106e21ec43187ad10fa065c379907720e61c2c46084571105009e2cf85a500ea0c9c29c80250b6e09c413a81910b5607ac162887b0fda04ec1fe8427004e0ecc1db81fb07a61e040ad81fd0d610b162cf85a500ea14e42d484db032216ac41a813b07fa109c01381fb110a362c6bf815b038e0b143df413b8b3e169429c85a909b616ac220896712c2071c1ac813a8917211c13043d7a0c21f221ddc0250ea61d3c2d4859f07420e4c16a84dd0d750e26196870286c7348468a87510e9e16a42cf84db1a3208dc1db87ed10f61f24407847f08f6143c1b1825f060a11743818d2286c712643a9875105021a2c68f86c106bb19bc617433d8ea21d3c19684a10e05069e25f862a834b067c498867c834306e40cb4183804a42f209ec28b030501b66bf806d1a6103e641187728133131c1db40838cba416203ac7510e9e19841b140718cfa0d740aa403b8a2e11fa01acd8b1afe05543df4025813216cc01283a10b8601d41d185bb03ce00640f18007018a16fc07c819f0726020c037823103ea413418283371a3a302c6884025806a01d40d081a7013216cc0fa8119010600d403a81a701f216cc2d887510e9e0e6c1c9832f0dfe152423b80070b3e16ac041806f006a112403a81a50342170404c848b004a1daa01ac0f90132020c03785b30b56167c1d18393089208c40fa803508ee1dfc40c8336806b020c0378393074608c40fa859f0b56112404c85b3074a00ec03880c510320cb409e816b006904f62dc808300de0e4c1d1823100ea06e43a8874f0ec634846b58d8b15e62bc40cb85f70dbe1ed41f987dd100500d61c980f9074216e416b808300de0e8c11887590eaa1d4c3a7803507760e243488b38806b020c03785b3006a001a038c39301f20e8401d85b905ae020c03783a3046207d42cf85ab08920cdc68a8d210f6e06b4837403b810601bc1c983a3046207d40f8859f0b56112407c8075013216cc2d887550ea61d443a783a50742078c0f383d7209a081c0c280bd0d0a01c419b80c51032001c01d821d15e62bc4576877d027901c60378393074608c43aa8d1b1a3a347c19e863d159e01c447f46e5946a01cc47843d7810601bc37440f980ea02642d980c701f2069c0034025874a01bc012833d035a33cc0a88cda81f3026406380750b660e8c1d080f90b76079c172c019000d03e62cf85ab010601bc2248393074608c42d983a503e207d4193802505ca03e423b83f90dca020c0378393074608c43aa874f0ede01cc1eb88ee8edf1d543a783d7145103e6172808300de0e4c1d1823103e2167c2d5844900ea06e43aa874f15e62bb407c876f0b72348431090ee8edf020c0378393074608c404c80c700ea16cc1d081e303ce0a4c0c28acf000e35ec01d877c81f30b94041806f07260e8c11880f885cb0d641d2808300de0e4c1d1823103ea0c9c01281f10b3e16ac2248099018e01d42d987550ea60e8417287630b72078c0f38207017a001c1c4803b0ede087468d476f8ede01c447b85c911fd1dbe52385c914791d8e10e8d2085cb0e4c1d0868d05ba0b921ddca4b00e2240a1c4ca4900e22402172c08300de0e4c1d1823103e216cc2cf85ab08920e242d281f5064e1a341dd853b07f21b941d280250b52138c0d687530e9e0b9449d8bfa8777026406385b30b6216a42cf823989c6125a0d6c7530e9e06b48418152835b1a3c34a8b5a827b1f5468d40f98b3e16ac041806f08920e841c9868d05ba1d6203ac08300de16ac2cf813d0b7a170c2e08449077601d46be881501f208e40d6878e87d30cb43804239827a16f41dd80750b82)) (q (ReplayFast.packedGroup 6 0x16a42cf808280a71d443a7823900a601b432f829880db01b46a8405384720eac1b183fd0a1e177c0298d7d1ade3264219909080a708e41d583630bbe01b430b845b0b52167c26d80250eaa1d4c0868433192e327c25f86230c4e30a489a8052821b08e41d5836307fa143c30b859f0b52136c0868d7512624222086c5ab0b520f94086461780da009c35d8d228bbf177c03680270c2e102c35dc23907560d8c1fe850f0b52167c26d8027004a1d543a9874f1a36348411b8d1908fe204c42688390b6e194c68f86c10b5e30a43108c308c2f102c69143638bbe167c2d58449084e102c1b14605804a42e21b1c5df004e346c1b18d108bbf08e41d580250212009c03680751a4608e42d5859f0bbe112422dcca10866116a2efc3ab004a08ac19c81f504de0f4211cc06d004e00942d5859f088206b411c85df075a102c23b82930c09043605387550ea60524086819d0ed61df4347894e8c0b362c6b685f910360e841c982d9014d177e11c802700da06b42d5859f08821d443a785a909b6102c23b845b0bbe0cb4381850f0f3a029c6b585f920fd177e0368027035a08e420584770bbe35d46b58cf30bf2145483f45df80da16ac2cf8441004e06b411c840b08ee116c3a787510b4a14dc38183050b52136c05382b50bba12fc6978d630bf231ea2eec7550ea61d445fb876b17ea06740f58a930c0a18642ef445b8b52167c26d87550ea6362c6bf815b014e2fdc3b58bf50b96067454943b18b56167c2208d6d0582116a11cc02700da06b42d5859f088216a403a8d8b1ada0ec41608663018e08e413f84e319ba1dd42638ae90ae706743f943b180da01d46c58027035a16ac2cf84410b52136c1d8847702b61dac22d80a7033a0c9c3f9445b8b3e169429b85a909b635b46bb815b0bba33d21d8c5a90b3e136c2d584410456441c6b6815b05821daa19dc3ad0527197c2db41ad8b56167c22087510e9e16a41d083931a42345c69185f9085601d416b80a709b6197c37f850f20fd029e0d687530e9e185a036c5ab0b3e0e6c1c986db052601b405383b108b60cbc0fa822b0892167c2d484e30b560f9419d4407875a009424785b68677101c19d84331921101e6be8cd50e56131c311433b8c0e04363a9874f009e30342e48bbc814f009c2d585a907460e8468d8d210e56013c31e8d1d209a078c1f287a080db167c2d484e3004e16ac2cf84410ae601b42058477080e17dc1d0839305b221bc0d68d6b20e20fcc1f7833b07fe043405344078bee1d3c5fd872b080e35aa036c027052616ac2cf84410ae60eb436d83a50b5216941cd83930cc6031c11c84e3092e14ec1e8816b0252040423b806d0c5619e4053877b1af9029e31e80a71b0519e610781f288ef11dc2158c948c571d443a78bf917121b845fd45738ea61d3c2d585a91a36348468b872b0856013c60685c907ca2ef222dc3ad0b56167c40c840b0891101e47d83b70a1e0fa21d8c13b052508e60638663075a16a42d2859f064e14ec11c429392620a4c20383b10b52167c26d85ab08b603fc0fa850f045611242b986238e9e16ac2d48bfb086632641f2893e88b70eac2d4859f09b616ac182840b08920ff4287845b0ae71cac6ba8c9f0a9310cc844445b8bee1d3c5fd843311be325a205c0250f3a0ce2203c5a90b3e136c01383a30742346c69082370e5602bc436904d03c50ec62d4859f09b61b6c01385ab0b4a110429a82c512620ec21f4d06d07e50ec62d5859f088223ec23b8359085632546b5822b0e561ef2162c5a50b3e1b6c29a85a909b608dc68b842b11f50a4e0128337075616dc14983370b52167c26d86db0b56195c1d881f50456112449886db058a014c2198678876300942d585a50b3e0c9c1388539221a112419cc22b003606da19bc5a90b3e136c2d58441126216942cf86db0a6a1d3c47d80ff08560c9c6b581f90e56309a149c5a90b3e136c01383a30742346c69082370e560b1443686c103c60a4c68f42c58db61d4c3a8874f0b4a167c6178c310dc21b7c5cc8c2304d70c9c29c423382a6362c66e886b098e20020fdc1530eaa1d4c2d5859f088235b459c82c10c45069e19e8056804f06440128027034e1b8c1dd416180ae0cb43a8874f02c1058e205845d02c5069e01380250ea61d3c2d4859f0cba1acc83d84dc80db013c3aa875100d906963858d7a82c71d443a7845a815f013c364863d0bfd01b65c686e1180d009e013806d018a0eb40c880250b56167c0b185b70cc6069440c844903f602bc07841a583220e4c1d08027004a0eb42db866305ae19540b187530b56167c22081a51ada34e46c58d7f1b120b0415e86c116b506962d5859f088206440138163004a0eb42db866312b219546a7819107260e8416b87530e9e1cac3648153057a34d469686c1125d01b60d283370322015c1c983a105ae009c1d680250eaa1d4c2db865503ea086403681a70bee34e46c58d89057a1b040a9862116e5069e0c885af106a21ec3d6819f03350696013813b875a0094084c6630b6d00d6395804e804f06443a8874f0b5616a401385b507ca042401a81a502760fa44ac41a58b5216ac1f28191021209ac0fa413b843204ea01ac0570069042600285b507420e4c03a8035064e15ca01ac5a50b3e0eac29a874f006a357c6b0872b03f2236201ac5a50b3e0eac29a85ab0882) (q (ReplayFast.packedGroup 6 0x12dc21380a28e7b14541e683cf084e12dc399c3f310221b5a398c0131da11c9e24f828d12351c961e9842707991c8e32987170e091c863608713a1da218434d46e38cc20cac36ec0c304f9036e312847a81a7036c06985e384ba178c07446d98ca61a1a36bc51508fd1b5621683b68d931a7423f87290a1e1c1a363c939009d1b1617987e68d771d2c363413f82de04fa326c7470e6505ce3a586c4815705cc05540f582e203d2325c7490e251926417881e8c8f20bc3d2462b8fba1f3a311c7dd0f11117e411845e8c2f208c3cb45df90461e1a2eec84d10b916be42687948b2f218c422459390f621022b9c87710b5152643b883e89b720ec2d744a19062165a24bc82b0b2d12564138596892720942cb445f9016117a0aec16d02b907263a781c8829b1d440a6423f82f608fa08ac17b022902b61d680ac806305e401844918ea24472245c2f9226511de1ac8a82818305ec06040bb82f602ea05fc17b017d02f60bd80bc828f05dc0a343f987560fe20b5c17502d5059e0ba816688b71d5432644578eaa192a225c7550c9111163aa864688170eb42494407875a12421e7c3a9079d0f2e1d483ca879b0ea41e643fd875a12521fdc3ad092d03f60bc80fc87ef0eac1fb43e787560fea1ddc7510e4d0ec63a986d8874b1d3c3a1438b8ea61b5a1b4c7530da905960ba816482d305d40b443638e9e1d021a2c74f0e7d0cfe3a7873c867b1d4439243378ea21c8a187c7510e410b160128368858315743e042958716165c48887e884d7004c76042398a2a0fca11bc2bd038d08ce1c587eb0fd107f60de87d083f702c403341c78b5e20d441c887b109a1eb43e58199035b060412e4183897e08e2084c5af20aa2122036c44b0b3a1112013c06d004e032e0128106804f01b41d680250526009a047c5f90be2359a041c3ad000d01c62fc83ee805317dc3c84027804e032c03683ad004a00a40848958805301b41d685ab0b3e0e8c1cd8393010601c40148449046220643c240298b52167c271806d010601c401483ad10320e6c1c9832f03ea08640cf839307420b5c0a990c5068a1a3c0538627127100a61c98071010601b41d6839b005214bc19781f5011e101c0034029810601b41d683fb00e2009c01287550ea616a41cd839303060cbc06285e720ce00a20c1c07107260e8416b819f028234e41198d2282c708640fa415b814e0d640e3413b855a063a041c0710b56167c22085a909c60e4c1d082d712b6067c053815308561cac6b64071827601b601287530e9e16a42cf807100da009c065808282ab31ec69740838b52167c26d807100ea16ac1d0839305ae020c6958d5f1a2a0af402b8153067a110405390c50c4e1a3c49c40f3893e2c82041c08300e201d41c983a105ae16a42cf84db0eaa24c40cf815316ce03cc28784a11a423464313909081e701d43a8874f0e060c1419680571a22188463d408380e201d436d8027004a1d543a981ad0bce17a41e981b91262067c0794071804e032c0418027019601c46b08d5f0e56357c1d0839305ba0cfc0a9407182aa020c03841558196009a038c02700e2032e01287550ea616ac2d485e7052a0f9a038c071004e032c4a487c5086608dc10e8182819701c41c983a30462167c2d584490b4a032c1d583fd04d607d2065c07107260e8c118859f0b5611242d484db066e056c23b876a80e300940b183ab00e2006c19c8041081609bc00340718b52167c26d875507420e4c03882d70196348c69c8d8b02b60af40a9880116cd032e038839307420b5c2d4859f09b61d440cf893102a62dac39586e10dbe0c3a038c1630756167c01380250eaa1d4c2d283a107360e4c03883fd0a721bbc19381f305ba17a42db82770cae164a038c1630b52167c26d8427019607ec0ad8d231b161d541d0839305ba05540fe807081970eac19380c3019607d20fdc5f7126241920b1c5ab0b3e11040fd8041021a102c1d2859f0726058a0fdc5a50b3e14d42d5844107420e4c16082d7058a348c69c8d8b057a07ea162c39307420b5c1628363085635ac4388d2c86c716a42cf84db126223ea160c5a50b3e14d42d584410b52136c19b815b1ada0ec416083270ed6232c22b4027804e34ea0b1c32702cd0436115801b0135014e2fb843320c9009e0298025004e041e32d907a804f014c01287530e9e16a42cf802700db196482c40278b52167c26e80270b3e16ac086844900a61d4c3a786b700da35fc3c18c9908661774315406d80a6009c3a78753004a1acc2da859f0b560434224816307fa143c0368d7719ba3284260854880db014c3a9874f0b3e16ac22486b7056a01b42d485f706c631ec18281f5033a0f9408343638bee0d8c2198c8e82c71d3c3a986b70b3e16ac224806d0b4a14d423b83bb060a058c6bb8cdd098215cc3b542398a264222013c59f0b560434224805300da009c1d183931a46344468c8231191a17dc21981f5060a08e425b90890a1e144c8868d1684731d4c3a78954821b014c036802507360e4c11c810d0456006c19c81f5060a0cbc22d84270775116e1d583fd024a026a1ddc2b5077635dc69c8cdd0982122a1ddc2b50bee31ec1b1cd2f19920a6626090648473014c03680250ea61d3c2d585a90b3e0e6c1c98441021a08ac00d81f501360cbc09084dd131504360298083877601b601287530e9e) (ReplayFast.packedGroup 6 0x1d443a783a10726347402b85b700ea058419686530cbe22146998d83094a0b5c38181f31b0235c410c90b116f21f4c287819509161ecc58986250cde11f222ac5f1070f087487743438cb2137a1a0c5ab0b3e08ac22342e7802e073c024413f875216da099c8f10ca619646c086c11b05032e01283a30742032a08bc0591aa2009c1d480250b6e194c32c8d4b0d82353a065c3cd0032214a02cc8f10eaa1d4c3a885ab0b4a167c36d85c9009e23fc2f980590dbe1c2c065811708362f8429a813307e20d0c6b441338eaa16ac2d288f10836167c5f08535009e00943a9874f090a12043598bdd0d1e0fc46b5411791e21d543a985ab0b4a106c5f340cb91fe016438585c9009e1b7c36d87550ea6032c61a85a50b3e14d43a9875511b600942db86551a95032e02c85c9009e1b7c36d80250eaa16942cf839b0726032c081853b11aa139c19785b70cba181a065c5c900b223fc2f9804f019615e402788651a81032e47f805919ca311c27b84550e1a1d1424a80cb21fe1b6c2e488ff009e016436f870d0e1e045c38585a50b3e14d402780250eaa1d4c3a8874f1a82352c20286550d0604fc24086b314161a3c6a741178eaa283409f84051a81032e47f80590e1a13dc3a284550ece173c304870b0b92013c36f86db07a61d542d485a50b3e032c08b85351a9e1a3c26f8c20822f01642e4804f0dbe1d542d4859f07420e4c1d680c5022e047c6a786910d1e2dbc61082dd224a138a08bc8ff00b21c2c2e4804f0dbe1b8436d87550ea61d442738d4f0d1e2e5c24484810d06352a065c8730db616942cf868d02e60b9c1758117019614d208bc75507420e6c33d84e715822dbc59782630a35016647f85f30b92013c36d83d3004a1d543a987510e9e1d142d2859f072615ac61f88dd09ee240c29a8c3708ba15c40fc88051752040c421860b0c1a11542a281f712220164509811714ae04cc35986b70cba1b140f8405982de0d0402c838682671d142d585a90b3e05b41b68493125a0574037844709ba04cc23b88e3160124463aa87510b3e013c3a98c3f0b52353c34784df1855099e13384a09207172448885c707a6240c2b549118db61d543a8839b072603140638157065e243e61b845d1751240e01387510eaa23741d183a1120644940f34903804e1d443aa88dd004a16ac2cf8019079a419c22348ff91e235222e4c90307a6172431e80270bf623c401285ab0b3e225c223801d079e12dc87690a110c2432c34b8d83007a22546b846978e561a5a44bc02511fe225a1acc025084e23fc1ac47b58f6a1842484c5731009240e478863d1acd24060de819691ff238c1e648fd9a96350c24f8cb290e31d4c3a8874f16622ccc4388b34890316942cf84810a6923ee1968678904706e441148f98002009c1d485a50736046c15c48f7821200a2479c5a90b3e031c26f48f1a09a33fc0098cb28a83197c2a048ef805e19bc60e48ed82a201fa474c0a309124432473c43d10c5239687283b291c70e8c1c9801d003e08c2470c21d032d234e10781f09197031c1fd48c5807e02fa460c8890d39225e1ac87550ea61d3c4a848958a2611fa448c5130ff1223e34c8889852e4282443d09b04b9221619681f4910734d466c82bb1a3d087e012843d012e087c1e6487f9aea1cac6bb487d864e07d243dcd7f0e5635f243bc62109b521c63708ac690db43b42c985d685df10ac2fc82ee90d7073c42e48658dbe41fa1acc3590eaa1d4c3a78aff0c4e2c1a431c41507f1217600b81b28d631ac41ac814890b7005402348598aae14ea42ac24908ad214600f81b6909b140c27d83c88c1f18f43da860e9093197c29880c507f9211e1e985ea908b091c06048419b7a002c75643ef88560fba3f6c4bf076d1e8e66a8cd3074d093e0ee83e10fda062c1e6824f0f4520fe15e8198907b14c406287ac907706241cb839d055920e615f826082330eb408c483782ce026a41ac34f04860e9a418c1cf0315065615e8194905f0af412e482b880a3832413c4051c052096127845690470a040c64821a142423487690530f4b0af40cc81b90f49207e0ee818c90370a5c3d847a58f4a0632405c5bd10151e262618788902b12fc1da481388ca0f32405c1d103652006151827a8e83145482e84db0c5e18943a047f3854a06323f6c1dd07c217aa3f5c0c704fd1fa62dd83cc8fcf10ac04c47e58a1e1eb425b90508fc3004c76e47df8752001a3eec079004236e23edcdb900163a923ecc7070dfe0d341dd47d583ae01221b4c2f706d11f3e6eb800b1dbd1f2e063827c85bf004c76742db85be0e3c16d47c5857e31ea3e0c2c3057a392a3dec0131b29149e28f85270b591ede0098eb28f6b210c40247ad8cbe0fea3d3c42d11e91e96140825c8f47119422b479b88b21c0a3ccc013001a368a3cbc63d0ba91e567b1849f1d2d1cce28a87328f23004c7654775857e1dd23c7c49908f91e2616180ea8f0f004c756478584b641423bbc0190eed1e0e161819a8f030a5c36446478c8e1f6a3bfc00d1b311df612d83b48ef713fc1b447799ee21dde0068dbc8eeb0a2c12e47298e521c023b9c3d5076919ce360867281b7036c26d476f85e60b623b5c2a5039a06323b1c25d01aa11ea3afc46d017d1d662b987c68e970a040c4474986f205aa3a3c4bf09863c323a1c49f1d491d0636b83f30e7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6542db865905b2137c5a980a302e6067a02cd0ed0b261e5a02bc035004e0ea402b81951aa1015e01383a9004a015c89c815a80af01cc01383a9000e350402785f5006a00942d4859f07420e4c26f80a3084e015c16c80c300ea33d46bb80591b15015e0138073004a167c2d484df0146109c0478d41009e17d401a875100ae35dc6c584c30d222dac36386030fed015e0138073004a167c2d484df014605cc1d48123011e1d441d0839b00ea16dc0cf865300ae0cb415681f3040e353c3478b6b0cee2c32091c123004e0ea40398d4111e200942d585a90b4a167c1d083930842056c03a85b70cbe196426f82d9014605cc0cf80fd0b9e265c51880df169d015e0138073004a167c2d484df0146109c6a0804f0bea015c6708d1900b234820b9c073004a0d040db415b806a35420abc0b10089055619681f28247167c1c98167006a009c1d48073024635420a4c4c301b5048e00387510e9e048c0908702819b16ac2d288f10835023e2d585a511e2013c20d803880b3130c399404f91e2009401383a9006a361402782931ae1013e47880351b0a35043a8874f009e023c26d86250dae33bc196879a809f23c40278d830986335a027c03511e2361401383a9004a44e201ac8f11a9216ac2d288f1004e00d420d8755004a1d4c2f383e107460e842f486db1a82167c01c872b00b207840668d4f0b9e00f429a8d430a26081c02740cd8b561694478841b0db6167c06681570a76052429a40cd80b216ac2d288f1004e00d420d80390e5e1cb43aa80250ea6179c6a087510e8a0e8c1c985110a321b7c5f48bed0c5218fc3138ae517aa08c404883b900de29045ef816d02ba13b413340598b5616944788035083600e4395875b00b233fa01cc4a50071013e3aa8751009e2ae45618603158101660aa80350eb6009c1d0839b019a353c01e88691a8634a402c8d4b05560a2c43841578eaa00e418a83d917c207ac3148ae282ab009c6a085131a9e00f46a140cd804e1b6c1d4807302ae001a027c1f70eaa1d4482b8314806b009c027803d11e200d46c1872b0ae2009c1d48073000d00d6013804f007a353c6a3863d0069013e0278d4680b300943a987510811013e6a085fb004e0ea403988f10eaa1d442d483a100b2144c22e81f91ae218f40278cb70dbe2ea48508327211a34bc08d80fd1426097c06689e480b3169436d859f0a6a35042fd8027075201cc47887550ea201646b8863d000e013c2738c3710fe0c143858d73058a0ad4137815480b301642d286db0b3e14d46a085fb004e0ea403980250eaa1d4c3a8874511fe18f402784e7186a30dc395872d0e5e1c3c385870d21da428426d90cf0b26432c27980070baa23e4176847f141a05cc25b816f10e621d405187670466109c200823d08bd0526039811881970fcc2138ac90145029e25b90e1014501ce0138073004a1d543a9801f014e0cd41e283c10bce15e468d40a780e6007c00e8c8d0b560e8c00c80bf0b3e0e4c0b580250eaa1d4c1d082dd1a42029c1e283c10bce032c68d805902921e843e986910345029e039801f1a420e841c982dd003a32346a086430862029a039c0250eaa1d4c0c880730bd2179c013801d077a0f043dc83351a9e0e841c98191066a0b740ad4073804e06446a085ab0b52167c1d183a10726006400e911b02d602fc0f383c907a60ef41e0833505ba0efc0398c8718a2327c0e182c3143629d406f894680e70e841c98191066a0b742e587bf00e6070c63382c318a901ce5108a9300e623aa2e5c3a10726064416e85a9223623c42e586c519ae315466d85f503861a4c43646c58586038c0708c670386248a2e5c7550ea610c45ac8a730b962d6a1dfc3a10726064419a82dd0b3e05ac3a983a3073632643d18d7d014e0b0c0a986e50d1e0efa1e4cd4703220f2419a83c50af30e8c1d0801903ce15e21e4c3a30742064400c81e70b56007405f8d4107260b741e483c50d8a01640a487a10fa61fe42188c9e8ff3167c1c9816b0ea60b0c34881a3190d1b1647883a307420e6c1c98c991af21e8c6be85f5058612121e4c01d0b3e00942d5844707911ac615d825c8d37073c3eb4335804a1d4c3a783a107261adc19a86b2821304241b3467b84c21f2482990b2820b2e8c0828a0e8c13195c2db4607818604c22e9c5f521dd0f663a8803917c61b841ec43158eaa1d4418a45cf87460e841cd839311fe1014403408f91e2023a2e4cd3110d221ea2bcc025079a238c358457191e2031c48b456b803e06d22a2c8890d2d146e0f983e7060a143c37944f7829e086404d44a5809e180c01744958502126434541a5809e00bc31e81a4891310f40864485a17e42ca240c72b11bd0d6626187f8832703e403f41178a5e0f9a02cc02700b2045c6a84161803e0f3a08bc19302c217c423b811707a616ac2cf8359112e111c00e87550ea618f401285a50b3e417487688990b260d9c2e98219037222140d980570a6e338468c85151869064e0b085f10752045c1e980250b56167c31e8359112e111c00e83cf096e16dc32c905d21da35ac44c859310c20d9c2e9869b043206e40c981b31a2d11de1d48195804a0a4a0a4c5c7019605220b0c3d3004a058400f819507990b5e15f8712832b23c401285ab0b3e01d41a08447008234cc0db808f060a20a20b0c3a9022e0f4c47880250ea6) (ReplayFast.packedGroup 6 0x179c1f081b903c243bc10c821d03e23274103801d043d00be01287550ea603c42f481b9015600bc0278d510bee00d468f905d0b2e43dc8778629013d03c66a885f7006a02ac6bd863d100a417442190f7013d02ae0278d51004e17dc01a83a30726201442180ab03ee18441ff83e707f2143c21e889d0462033618281f48157013c01380351aa20e8c1c981f303e20c14118889d087a143c886409f8c1a182c0fb83ff0a35023e03a8d51011e34bc32a865b1a6a15b469b408f804e009401a808f087a01d400e88e9009e34640558d510bee1d541d0839305aa054c59c8186811f013c013803500ea0eac01287550ea60e8c1d0839b072608c40fa8305065e027c047865b1032001c85180190bce079c078408f87460e4c027823103ea0c1404740ab8576334204fc0c5011f346464b8cd101030aec33d404f806a009c03a8d51075623c401287510b5216941d183a107360e4c00f804f03e207d40db8271065e001c08d879d018a194415684af01fa020410b886b011e027c6978d73196e1c2c146819e813f00d403a804f03e207d4013801f004a06dc13883ab000e0e4c1cd832f018a04842448127010223c41d1821710d6023c3ad81b30f3a1aa41e783d30b520e8407e85a50ca212bc15681b91aa217dc0d18195013e0164698408f91e2079463f4081804e007c012804f036e01d401a81f504e20eac003879d07260e6c19785a9074203f42d280c50ca212bc34681f111e2081c47e8d4907420e6c1568d510102352a027c027003e00d41d5804f000d02063aa87530ea21d14385802f1652305c60d89d90e5e18f432082eb02e213e435d887504660a3c1438cf8809f16a42cf80cd08ea048c26f81230456009c00f88f1006a01d401285ab0b4a0e841cd8393079e013c0f58275065e23e409383e705b206d404080630849013e013801f004a0f3c051804f0246033423a822b1aa223c42fb803500ea1d4c3a885a50b3e0e841c981f301561994047850f0a720fd408e82d9036a020446481850d161264867408f811e0334091847500ea199401a81f3009e08ac3748d5111e21d441d1839b07ce056c2b181f9025a085c3ad84870a2e041452840ab805e11d403a8d510ea2169432b80c30dde110c139826d122603fc0a0869519e632fc28b8172809f048c066808f00ea3544385804f0cae1bbc13a88f31b0e02ac66c404f8246033423a808f0456009c00f8d5111e217dc01a80250b5216942cf83a10726013c29c8127023a07cc26f82d901460f3c0da83f507a606e404088c90eb608f2040c5ab07462312027c123019a11d41158027003e00d401285ab0b52167c1d183a107260f9c04081eb11f2137c16c83cf036a013c478821a847b0164437408180ea00d41f3808f019a048c23a866504561ba4013801f1aa223c43aa83a3073607cc2b1812d03f2085c040875b0dc21b7c5cf89fb0c7a114a0fcc2070f55048e04780750ca2048c0d1c88b1aa1048e03a86510246352a0cfcb29131e033c4fa4195874201d4328839b10d20ab465e8d510bee00d43a883e707fe05cc22e81950bca2ca44c78b1b019e23e44fa41958eb6063c6bd81f70c1d05ce60a8b3301aa278a0adc7550ea2243a091c02f00ea194443480cd08ea023c11587550ea216a42d283a107360ab4257809f195e048c24f8291182e33e431e875b0b91027e3aa87510b560e8c1d0839b0726048c146828b0c9e1d6c0c6818f1972073c103863d017e027c48341238b52169423a84af0ea2048a066c08f00ea35443a885a90b4a0e841cd80cd10d2194432d8d2f1ae61c2c65b82ad095e0a34091c8fd1651033603a8d510ea20e841cd8393019a35d432a8663018a0ab46c38d37197e0cbc679870b051a0c3458d40cd9aa21cac017870b1a8601d46a883a107360e4c32a8663091e031469a8cd905b20cbc15f8140811f08ac013801f006a01d46a883ab11e2001c374808f1ae2196c6c1872b0ae1023e03a8d5111e2023c32e86ef04ea360c4798cd70157130c07f408f88ea23c410c80751aa200d43a8874f0b5216941d0839b072634cc055830503d60cbc09381231976443421380cd011e097c3e487570052360c32882ad095e2ca436f8b2a819b23c41408289218d02ae4788d3300ea35440f980ab0246023c65d828d0199048e03a8d5111e232ec24f80cd819a3602047c8f11a6601d46a8890d011e03363288d830e56245a055cd51006a23c4287851707ce33bc2b1812c811f23c469984751aa216a42d283a10736117423e88170c56335c07e82ad095e09744c380dd1459021e478828d197501d6302803480e7189442f406f884e0eca02bc0a30a1e2b2201ac0351995013e4628062807b127c8674035804e0ea43a9875100ae00d40ad803d011e30ba01ec15b006a013c03a8057004e0ea43aa87530c06023c6144035806a354401e84c3019a350a01ec4b7006a009c03784b900e600f40668d8a80e735dc0918d7480df00d425b8173004e01cc01280a3009e01d425285771a82100c202840100ae1d4c3a887450b56167c3b3849711261d94326838506da0dac223806f0156021c3018b050112242a043c7550ea62954043890482e731346258123804a1d4c3a78808819b11dc013408f804a16a42cf8195068616da03ac0cd006a354402b8027075201cc01287530b52167c1d0839300ea)) (q (ReplayFast.packedGroup 6 0xd2270c4e50b361382288c2f3048a06740f343798b1e05aa0b4c0c70cc605a488c827e82d3198c0638379055605a42c183fa89f3145c23e426d8a0613ec1e7421384da063a108c211042600d2279c37b0b0e1abc1d244ed887a0fe21dcc3b91026116a273c24903c20ee40d344bb8b8244e225cc4c108f512be233857f089111162328444894b105410a8066893b06d41bb82f10049064e0c9884e85cf005c17382fb0319126e10381f285cf010c08a82e6892f0c3c1dd85990ab60e94383449587d60f3a247c55b06790e8e0f583a2891707cc0fa820503fe122611480348793081c1e4424f8b76077400c818b0412093a243c5b922710f260f881f3011e0f22210c565084111de12380890179117e1038209084911762cc8424868b160437d834488a70dfc1ba81f484cf0ddc133444386fe0daa211c7030e0e194c1dd4421815e0cf41a681f2883f0fe488683cd01460d062be83408813082430e43c9840e1f5c1de83c9031d0f660f981f10316063c1e2834707b10f261a383c888070cb4097440183e607c41ecc3710793091401a43c78ace04021e2c18f05f2062a1e0c1db031501ce23e80730ce50efe0ed818c877b081c3eb82f9031d069e00f81a6877311bc22d43a7839e062c1a7818c874707440c543a1803e028a1cdc20503e50e4e1a3818e8713108c2d1841e870b081487a8351031d0db62c5836286d7162c1d24369802e07540d743658b86214218ac51306290d860fa834903e10bb6176856902590d760eb885c868711cc12a80bd11a6115a1a0c4fd00a90cd621883f2862b0fcc408847e85db0cb4381870703e604b43298357077619e408042eb841a0b1618e81f280d3083c33c8069023f0d2c08f82b88563170c00f81f5036607c41b782af85e60a1a156c1f5050e07c2155c379052b16240b5428f87e61db403f428784960d2401a42838a321bd2138c1af04cf0dbc0fa423d83fe07c210dc01b043505e60bd8179002e073c021421f82f605d410dc22b012507ee260908883f3198c20541e58c32186c1a98565066d0786232824908b5069e2e183cc834b18740d1c619033f11ac22d419588de11120b9c58902c905c607583b70c461fd20adc4fb02a7161401c41418cc209f209ec3730b0604940b34137a0a641841da8693033104ce1518278824702c40fd8065023b0d5415c411b8182041612381f081ff1a9c1b440f389fe0e2a078c58706f61abc1a240af86ae185419e40ab8a1a140435b40a98a1a03f204fc52d07cd023e0f8837103e5021e2ac855f07f901d6869915d00fe1cfc0754025804a20d202bc0250a4d01560128136809f009402a4039804a16b201ac025074d00be1588395055d009e10181f0804b00d401785411a8600bc0128035075616dc32c8d4f004e00bc0128035075616dc3298d4a804f00e4694804f060a021c24f808f093a126c3a8802f0e9e1c0c2878027006a07d4471821903e601d401283ab0b6e1d4c3a2859f07460e4c2f880a921da4234865875708fe015c25b84bb02d208c4051809f084e0ccc14190d10cda18dc31c8a5b0c7e19041b0816d0529027e0178653007200943a9874f04ba0ad434a8693036a122c59e408f91e232ea043c751005e1d3c02783050e06143c013803503ea238c0f981f7004a069c478847d101a205c86587a90ae618ac0548d1d010e097433982b51af206d43ad81b9027a341a027c02f004a00d41d585b70ca600e42a088f10eaa1d3c2d485a507420e6c04786fd221a12bc156804f013e021c65d825f093e42345958b250c42428204fc7530e9e17c40548c7b211a1a5434988ef04bd013e01a802f0a8200941d585b70ca6009c3aa8753009e0ee42f3809f0be223f406d409f874200e41cd802f004a00d41d585b70ca60ab42d485a50a8212bc4788753010e32ec6bc849f02662c9a027c3a100720e6c0178025006a0eac2db8653055a16a42d28541095e23c402780a9010e03cc65d408f8ea200bc3a787030a1e009c0fa88e3004a023c05184b708fe205c865862b04be02a4043408f8ea200bc3a787030a1e07d410c842711fe17c487684db18f61d5c31286390d2a11fa03ac02f006a1d443a785330711013e3a98751211a432c12f847b0cda0d7201cc035005e0eac012904a805f00d403a83a30726013c013808f046207c42d2802f0cc6167c43e853907ce07d413a910d2146195c32e8755004a1d4c2f383ff03ee00e46a885f7034a183c43d408f805e00d401383ab087a00741b2910c807301d40178663009e354447885f707460e4c6b884db0c4a00e402b8230807323c46a885f700ea00bc3318d7120ba43dc32e8d830e5607d443e830519de145c37a402f809e354447885f700ea00bc6998d1d0072196c6b8808f21da136c82986252166015c64d408f91e20aec66b403991e2360c39585fe805f013c047802f004e027c1d18755004a1d4c2f383e1074217a40f081b91aa217dc1c990ed09b6414c3128057046221e40f888e1078e3484395803880af009c01a8025087a007402b910c813f023c23a8075005e1994694804f1aa223c42fb80350ea61d44057887b0c7a41742c884db0b2e43dc3158625013e1b8436f825f092a11f2017c0750ca234a40278d510bee00bc38580ab034a1b844418c7a8157013c68f8d51004e17dc01a80250eaa1d4c1d183a10bd2) (q (ReplayFast.packedGroup 6 0x444b249679bfa258e008896292cb004c6f44963801e3a924b0c28d026a27c20a3c14706960d540f9495b808a0124128875092b337d40078e8692af385c0078ed292ab38740078ed892a70aec3e6c7b30f9a1f2a25cc49f097125463588ae11239253e49c80c7127d25367a6894b80263a5a4a4c1130c2e1f324a3c5030a0e055a4a2c52d221923f647e910c82e3131c15f8170927f24d47c0493d9daa004c7ca493b898e03aa49cc2df1f1d21ce299910c8c9319244394937801a36fa49ac0131d7524ce2548406924b17cc492492b897e0af44958198926317cc26d492f80263c2a3a5c59121de18ac0dc874b04bd24b62f88ed2925720243d9491d837a2472494c1b705e606ca493c2bb01d62c548ae87f1101e201a491c0b10085018e0588062923b0aec0cc4917859606da48ac7f5102e201a489c5f10bee3eca488c2bf124d243e14488868f7f0a2c2f887be921b0c342f9909c910318ac440490b9d4e002c6dd49078fc23e72482c013001a36923a9c0b100021d4a481c00d0026369a480c32903e523fe28a90888ea7055c3a980468a17142c02148fd800223f2396c6370e5a2402248c4910e0923f605888f10b06025247cc00d00263682478c00111e123de26083b691e7130456684b891e302c4845809511df0df40b348eb89820ed2474ce5b11c7004c71b450ba25603f4285804691bf13ec25648dd8b32168426e42b980c6019c2b382b891b708040f94419883200e2465c3d3096e0582464c40f007210d41fc48838876103a3afc0630ebe01aa3c2c5f90f0920a620a882910c50d461a8834f11060e5c1a8834f017e018a37ec70b0be61bf20d8c2d10361173e28985ce905315fc41485a3089123161a78897868e07ca449c0c7005d222e1bb802485830b04035488986fe1ad2441c06b08da018a3d0c36f0069103e20787a089a710ec26982648fab005c3ea487f8d820b5a43dc34b057121e637c834d066d21de15f888682a74434320815290e300d41658870896b16642cd84b490eb005c0da487183aa06d2437cb0d1456037c4c048698b060592432c017023103860708a2f01ba2622071c2f501f9038607180e1125120d6205883507f5217e1be816a90a717c426d4851848e02fa41ac557096920b61fa8406905315fc034846708911d6606388288ceb1d6433a47fd8ffa03a2414c2d104f52066063827a90270ca433c48118aae157c1f3480d851620ba404d0e50c4a201e1db8459884e116488647f9865215a2043c52d013e021c88647eba22a11ea36ec01907c20f3a358c28b0d6112ce19386dc896312cc2d084b08fa70cb438347cb8f5209823dfc2bb110d1ee63dc85fb0be639f23dcce7f0bea3a023dac5130bf6433a3d5cc7b0f53066c0b1c30502c51b9e3738674858b082c16247a3861a145c85b47a1882600e23cec30d0a2e24323cdc34122191e36296809f0d5e104c3ec41098be204222a2c5f70a890d9617982dc819f13d4067428f8bf20a3a02cc5f100b10b9e0e782e684e308a4138411b8c9e046a158c2b106c908f6111823c8d4b16e43524665803619923c5c66311951db610483d88267195c0994607864e181a387c3750e1d0f1e1aa83c6876314141d843a18b860e8228dc58b0a35158e2dd856286f30e041bc41618b86058207fc4ff01fd07e606381f881530c0c054434586ea0d12057c565015d175e33187ea8ad3198c3e5414d8ad2053209bc1370bad1d9628784b707f51d6e104818e891306d40db81cd039612223aac0450ea70bfc07e475188ce02f23a7c3570ac20cf23a2c3a9223d1cfe15381888a7f10cc10e867c85bb0ddc16e453d8a7e166429e472f898e0ed2396c8990f5d1bde1a686f7066d1c8e10a818a8e1f1bec253c58106c5033e06780f581ea129c416878a8e1b178422d41ef841207ba37ec8050ae619d2377c5c10b6d0dae38287030cb20daa374c5f711ed1b9643b86368d8f196c26b83fa8d8b1cac34e46af882a0f9a354c17b02ee018a352c6cb0bd118d63ab86348d2b144c1f845a58be61692349c3bb0e091a3e35283a48af715ec07a40ad8cba031c13f86af01591a2e12182168cf7156439146778e863e5208ec55d0239125632384948cdb15f426e4665845606ca1e3c061078d0ec617e867f0761193e12680c08c9b10d4886428f886208741474647879e118c051464382a20392320c3e708c2443231fc6530e2a1c1231cc32703e518a615186570d11189e1d588188c4308b411280348c23030c13e82f104fd09962cd859d014609941e542af86de063c157818c8c1f10ac828906d12bd056e0fa8707045a0e92043c4610cbe021c32f87ad02b60ff2305c5f1100911f623e90f90de5108e329871506bf1c14380837f03910c4e1c6832508a6108a0aec35f0626191c0ae448189861202302c5f721dd17fe151818c8bcb17c430744818bee12022e7c70b0eb9172e26082bb0e4d17262fb90a082eb05ec0ba85ad803a10f404a45ab8d961a122d4c65b0b6d169638587b48af71e342bd459f8d9617b2025c01703aa012c17a81b488ef119c23b457983aa03dc025457185f20bc40da456d842a063a1c9c1db006a08141c981f2820304a42ae81008ac70f8400c83cc8a83010c0248471047d149e024804309fa11c401c43ef8bf20fba28dc3a90756119422044e58b6a1a0c343835305f2) (ReplayFast.packedGroup 6 0x119623288548deb1bd4425c14b109514e629c853c94ff197416885c10d7929f63fd8757005129ee7e08fc7093e3ab229cc5390ab20fe202dc24d00b6085a53cc205053e063a4bac09312ea025a40cc663103129de00d81ae94eb0c9c0f64a7384aa02f2157c2af04f929c632a83fc8e5f09743e490610e5d09261bb8249006929be2d883e707fa0fec2af815389f6054a536c3470551232612188c8904b20942f54443888621ca2a3c5bf0a8d0236046813085db0bb443947d38b821f4a255c65f09550e4e0ec839282f3005c0bc42138b62084a067c54f019d0d960d5836485270eac1494a6b8756412a24ec017093926164c28f048f1b197c3c642e7873a0b9a117c5c1045d13462df84d0933716ec4cd47598cb61d620abc01502ad1b762dd86dc90b702c442d4a69875641d2464c13106fa08c2441c8c90a56220a533c50f0261232644185231191299600d80070b661dba531c3ab000d298600f85c30939297e1d4907494bb0aec52dc2091417063c505818a8edf0ce43328041043e0dbc3b74a59875644e252bc6530e89208e00f8822948f1c5437f491785123b9210fc5c1003608ac10f8917148d17b61f085ec88df11bc4124a558756120a529c5bd0ac61b741f081d70b0a17b427f84de94a30eac527c5bd226921d62de81d710e90b961d482e4949b16ec09f4a478cca08ac11782ac93430eac24343d187560f42423c01d134116ae32885aa8c6f18dc4234a438e2a1872316c69d0c5a16423d2d0dd0f49211e83090530766211c0cb4a37897e25e615e8979122905e61d38179039e20c40ff8a3694833db40618ff2832710cc0c94a3f9aba3e8c0e8903a947b1afc2f64a3b831a063c0e68210845f0b4c11781b6946f09c401a4a358bda094c22b4a338ca242e2518ca0d0cf21abc2ad86f6941b083c50641d18b7a07424e0c6510d961a0a379d08d0296097c4e086f28ddf1944377482990521aba517c65d0b7242e2516c4c10a2610ac8444a2b800a16da514c42b0305289e28b9030944b12fc01d4a23898215b401d444388862212510c4c30c75287e2fb8fae943b1cac3784a138986284a50dc5f7029128662fc81488b93083418d81f2859f0b3c099456da1961722160c6af082a0854160856c942f094405f4a158b0e0cfa509c2c3095928462d887150c7e1c040d283910391269e4d381f2941f220437a48478372211a506c4150c391be610786790d5e105437c861c94170a040dc8c828f531ea48524a07884607d2502c20f082a186a4b4c5f712d1279e15f84c3123518ee2fb89e68c6f18ec31b49fd8bf21d024e5c715139618fa4fdc3df079527e638a868893ef0af4859407582a201d2256c5130d8a269423f40ef81de03a21cfc5f71fb50e6632884ac82771db41048399073e04ea089c151022527d62fc85f7208522462df8001103a0f34051910d07f2136402a481d886a10ec4fa8038814f000428980a6868316fc1a046a9842a1aa43b644cb903a132a053c0a7112127d6208852307cd27c6146879c93df17dc2fc8f4686c7161c1b142ed865a14cc176836a93c70aec15f8fd8895b1b2c4f186850ac212b21a8c351055127b671a80c31c6127ae74d80c31d8527a618688388fd71e0c26187ea93cf428435dc2970d89192632486ba893b05e424e49e58ca2278e365868693bf17d413949dd9d92030c74f49db840e063a4ecc5f113af164463d89d5a1ba1ea203fc15100fd1f2e15d87ca93a71b2c359474f8d0e1d3c34243f7881e00e429183f693a3082c0f649cf800a44d2435c0a90bd9202e2f88272893b0e9c43581cf106206d40c6824306ee15c401a41d1901607440c6849d031527362b8802486831ae43598341014509ce85f827293971bfc4e4c37507491eae2c890dd0f55271e2b2842487930f2410386a89047087c11582b084e70aec4438823033103ce17e80f2842700041398213040a12224e2c207077a063c134829f0c4207b24e1c30d1a05270638482810d1126fe2df9138937b0a347d047c78f8e15cc339407f843a01fa4ddc207134e126a4a1c8d3128619e220cc28d110d0d9e2f88366882f105c20c47978e4a1e5a396c5f10e5926e62fc8590895700e402b84ab080d26de46289b58ae20aa24a4c5330d5d09864a482608eab1d5402349b38bf226c6218907e935f17e426d48718a660f9a3e9c22310e1110e22185330fa521c61148870935b08740c947298e121ca20c9c5f1032526ae44185290a4223220c9c19306cd26a61bc812c934f07c44a1c3051285269631288669107443444183e689a313441ef83ce93471b0426182d68f3742fc4cf417582ea1e6a4d0c43d02ea107a4cfc2bb2165069e88681a707f11eae15d87aa86830dec1b641a787ea069c1a083a0933b0afc362499b87ba13441e7479b89da10f40d3879b074126661e3812c932f16842d3841b0245265675f80c71dd1264e225819504aa094c023416786e6059a4c8c1032285263e0098e86931b10b41f486d48e5b18f4396498b80263b324c4c1511cb5261e0078e10930b031479749838bea16424c0c47f12ff03ac085826092fb10b4399406f80de422a4bdc5f31de525e686e862b0f9524ee0a8893a80f7003c767405180a201ea4b9c0ed12e525de0098dee92eb16340b3497387a601224b7c00f1d4525b60078eba92d700440098de692cb)))) (q (q (ReplayFast.packedGroup 6 0x29b438042af8ce618fc39c82ae868b194c1a285b68bb3166c39a43458e2a186432986830bb21c3438287010d420d12386c32911ea194c38a8683068e0bf41548a430ca61c54341861908d61c340c54345868a284235bc9f91b9a06f46de45218afe148421a80388ceb19d412f43b18e1e0ec21f9c75905a217041f943e988560fa482843b19032198c3c581f90d6e1af42dc83b08d0315f427185a10a751846552888b0ff10b4e193887d0c2207ca165c2d3059600d214ec29d054200d2056c53110921b8c19582e30d021c0c1bd80ad15212aee10e8aba941f283c41c4ac9851619d484b46f58bee1bd2549c5bf148f0eac2d44a0987a60162501c65b07f5131639182c1098a12924ffc7871ee123be061865d064e06aa13bc32704ed192e00a80b112e917461ca820b15c9155600f85c3036514fe26382c30a7d0a5635f85d0812f0254477809681170eb41968885000e04c4045837d0529154674485511d25154e79a8f2f093e3a1a2a6c54d0c95154625f8e8a8a9f15442a9854d0a9e280a2a9c55113fe15545ec45518a9615442a98a088e6b1cd4565838a93f336e47c881c31ee12426129845a8b3b16742d384dc91eb194c4fc46b78bae1c3c35b47ff843a0422339c653148d16be21988f28ae320641f9c1110bad047635c86b506ea0d8a088ca93036e15c456940d7921219ca033c30d0a320fcc3ff85af211a044406b825e80cb019408e806689eb16c434340f589ea03d242fc5bf15911636429843311e9137e16187d082df0f3c26f83cc82db1634048885e821f05bc0b6810e94df17ec5374af98abe00e257bc5fb085a29ba044c467011106a60da818d036606a40c5422f803608ba3c2c4b70f091cbe15f872e870b0e1415c4af588da186a55ac2c315692bce063817695e32bc46d080091bd12bc6007800b1b1d2bbe6e5800b1d9d2bb6569818e95d7003c7654ae9853600923b0c5f90ec20cd62fc833490a3198442840a38b7e135c1fd840b0146191c2bf855704da00e241ac65b09ae20d23d0c3470f412b9e2bf846100712816122839d07220ab24e9c36f031e06341798286938b16e44e947c7851a1f1c4174851865206ae13e81ab04fd07864698a0503c2218a1ebc09907ae20e2044c08910a121b6360886c83570bc40fa81f304ce00920d4c1a9035627122b5c5c30ad52b56024804308e20f92097c12b15aa04ba572c1f303e20c8c18d8ae4880714cc2014ae5844600d2571c78b02a62152570c099098e1fc414b899c8c23030c13e861100492b7e33082e3111612ca56ec25315b70bcc01a470d84a61c323b6c0170ed92b662d384ff02c2112256bc57f088d2346197837103e122de27e8038869b0d3401a4801875a0eac2c0853482ef05dc40048b1869219be19280348cd719bc458866b11a119be3378669116d2b561b9816a820b11b40824ad3868e0dc401a49c586ee2712568c8730a660cb41b54acf847a00d4191848a902b096c40a4acd872e0e3411881ec9223244441c4acb873a116a564c4d901452b1e15e8f08958b3c8425f8f2495870a347524ac18cee3e3a55fc52107cd0a4655f828905223fe255fcef905163b0a132c57f04c92af62e183a10c8e15fc01c4abb8f062ae60a89112956f0aec55ac19b21d603aa53ec5f709091d8e3e4880f0ec518d62fb843114fa0fca0eac63d0c6a43b20e9c1d303aa00d2559c3e10032011a537c51320fd28ee2168314939b436c0cb42af868e00d20bbc177055d27160bb89cc849305dc124415382ee054a4d5c17714dd222e0bb888a8f4305dc3d0488382ee220a448c1771475105e0bb8416842705dc10941d182ee074240ec17710390fde0bb83f68fa705dc448478982ee27120d3c177034d1db60bb87d2895705dc255464f82ee26aa043c177010d103e0bb840e891305dc244421182ee08421c9c177072513960bb84e4891705dc245462182ee1db2293c1770a4d13de0bb8620855b05dc156440182ee1002143c177050d0f660bb83d8883f05dc20f42b182ee0ac2012c1770049015e0bb805680ab05dc02a404f82ee013a07dc17701f500e60bb8038806b05dc01a423f8f1213dc3c1410580be193a05ec0bd047e0412557c5c121e52a7e32f840692bf10ac4af417b89ae0e820bbc17b02ee2abc87a8a9e955f2abc63a43158bf60c52558c01f14c52abe0078cb0955b109c3134aab8412062a554c661154f0ca413f4aa58652175a0a2c145033508e621885f904712a8e881807c9543070c02c4a9f99f6004c6584a9d8b7e43ca54dc3ab20cd032e31290790002032a54cc65d04f52a5e12581e69003195c40042ff85fe00c254ac1cd0536063226fc58509bd15862c0878a836317040d8451f861e0eec28f856110a92a4e0da8245036d2a461d281c90b0e1e2a547c4fd208d2a3612880c08d1306143444a8b86ee0dc41c7838d05660aa432b827e95130d4c19b414186320502513ca891ed2289c8174a89951240e428c8f6a951314542898f6e80f3444403c410f8a2a043a543c2d505b217040d94a7388e629ca4f8c20703d907660ff81d903150abe32b82a3055d1e8617887a091170bc4480888b220d21be24f89f08deb00a439586f481c303844374a8395062a1654285150a2e4052542d01f0a32402a541cf671eba144c7ad4a81863e450242ac663018e0ff20a9c81102a5) (ReplayFast.packedGroup 6 0x10b40c146c982a22ad233bc4bf12290f3610e83cc8ceb130407545938b2609ea1a6c371069918b61058acc8c130d5c30a868a8a7f3a0481e842d2085129e17982f91031123627e84dc84a30e4412843db83a62172054c0a904f503be360888e805f00bc2d883db091a3e2c7c884a70b723e5c25f89150c46437429f80ef12cd14fe00084270866396c11f8f0a81df12fc08186eb076e3e643f890cb052e3c2c752853f05861e0c72d86c901de086433d8db88a471c94753448d891a3e3c0638f8089f310fc01c448d891a129e7c885bd1ee10f761ee8ea0891b00bc7c5848d094e0af40cd821907b6040c4fb8e5b03ea259c33d87da891b1234253cf970b723e42246cf0b0f620af414b87b321ca4374263862d01310f6e1ed8f8f018a3d321edc3db1e990fde15e87a887b73e442dc8f9701863e0401787470b7a16e41ed8f731d4e3c3415e85b108861f347d285df133a03a4430876287b716f41ed8f7087bb003c6fc43db805e1d1c4bc414d8952133c203407f821a0104213830507ad00be0178f910b763e3c00285b7091a1b743ed402f80fe00047c88f4d1e1616ec0618ea51f0200bc3f483db07ba13e47cb885f001e0fdc6fe402f81863e0475285bb08ea000421e8435087613e47cb8a591336129c7cc87d300723e5433b802f09623e4c291828d0e162c8c33a8b290dda0c140a689a9165513e626182bf0e4e3e544e78f99133a219c43085df08fb1d8c074407f800a01fc7ca8f910b76273c7cc851708fa109c21e8e5b094e3e5c3048f81061a1bd410c821d05623dc2253c0050e2111f62dd8001083d01fe03f84a70e8611f45618f8114d63c2c50d8f9888fb1d0c03f84a71f223e5c52c8f990bee145c27c90d108f913e61868a2f1f0101fe03f84a78b763e4203fc7431f2201fc7c0879d1f3229647cb89e71e1501fe5358f0b1d4a3e6427c880f21a6002c6dc83e10ac6129c213843d1ee201fc72d4725801e37fa0dac1b5036e06e410c87248f13004c75e425184a225d23b0c00d002236323acc0131d611ce6280815683ab17c40ea472582121c9402c4735802627aa222c60b110e152415a81b7036a08640dc879702110f3655c899e832b065422283cc86cf130c15f80ea846b10c411c823506cd1c3e0078e028e1b14544d946fb8016371a365c0111bbd1a8e0098f8a817f21ec2d180be8d43002c6cc4695857a340c4ea85908d1f004c76b446b857611aa33dc0010162192c1b980928c8b3b440078e1489130b2c244413d80263b62086d10d021a04f402045e7946a179a31fc8d103e514de28e8038894f075c43587d486f71b2c29b86b906f6129a2c9c11104fd04de1ea81c30b2604da08fc55d023d091e12182470571155e0fa82c509ed09b62ab826d0afd178613e89d31531022e298808a87d317e41f445d98a122b622c7c4310ec1162624f87c68b0f17ec34a45818bee28722bfc01f157902a617c80a8898b0eac2624277818609da29bc6511389128e06184a288c7118c547451b8ab22b9a286c55b10f10d762de835c89a3006426844e78ca6272a265c6b90b0e1ad2013c223004d124e273855488e70064531446b857e3f22073d06101ce0ed20cbc6bd0d6a23742ce858909fe00e2073d05322ba03a401981988057203c83084c10ee6002c00681970056039c7564197901e130483083b70866040c0cb444180023efc7c681d12019065e006800b0046450c7528e370f122bc2073c0011da20744752402b8016414c8ae906100020ed41db802d0056109c0cc819701ce0aec10c814f00ee026c4f6408f848e023c118441d8026259a20bc47315e90c8675d849f1fc100de1908ff1006e3e0a1c0c29d1f0d0d467f984c11fed0d3e15e82c315890d167a482bd1e490c86190828905163b8a190c9bd1d4d0abe78480131d090a860058dc0853b004c76342638996124a12ac37f06e21c02124c5871391080e38285810e0103ee2308ae701f619ca0e4c37100490496294910c8153092c3e1409581922a6a02ec6530e2a23d434182fd00ba0d3c1018035064a1c040fa837f0049017632987150d06290c30c846b068a0eac1d6805d012a163c1c0870d0e0a19ec01c86cd0391025638a86530e0219cc2ac8583024a14da02ec6530e2a1a0c30c8345000623d417e805d012a1c14380858106f61a3a04ac34706de098c1248add150d017647a86530e2a1a0c17e8a430c320d1402e8255015101761d483ab08d61c54329829d00ba1c0404a857f08810256001809b012a091c569405d88d60eac2ac841d075a000c002851b0b021bec04a853700ba04a214ec0030ce618fc28d834706ea026c04a8247006909561d683a909c213fc33686a30ce502a652187150c3211ac3298683055e02a412a89c10da6272c2ac803884ab0c8432987150d06290c30c846b068a0ea4150800303160a7412a432194861c5430c846b12110a8628483e4853b011c0248a730a1a105a12ac3450756290c38a861908d6194c34188f505fa09542ac83510839095638a86530d0623d417e8a6d0c7d02a61a28003000a1c5430c88f50ca61a0c15082e304fe0c84054829d04a6095415c804315e10abe1a285b314861c5430c846b0ca61a0c47a82fd0bb2191415785810bc21c04190829c8bb3166c2ec86bd0715178638a86190ca61a0c47a82fd0bc219140c582af0b02)) (q (ReplayFast.packedGroup 6 0x29ac0068dd11b7e373c3df8db0808b011c37c87910c9e064400c84d107be0384022819108aa017c1fc8427013a1be407b81e3043a2a8c03e81bd03021dc47f19023211a20ba22ac08f03e1078e73b8e7906be39aa07bc6f91202441c02f821907f2109c0098ed30e5a3b42070c3df0b4e16ec35186dc808f011c00886ec808f1e4407084750322040c0238847009a032453440478f2204940238521082203dc3658011096a385c0de845481ef158c21a80bd0ac610d41f086dd075616ec89a8ab303be29643bd85e6808f1e440c880190b4e0f7c05e84e3008b011402380f7140a078a271c3df00321b74280804489ab10f42cd88f108e512d60088e148553198415443f58022147a1c6c6ad04f10aa61948901220e090c118838d071e099c12a868b04f21c54159426989861e02070c99b01c20fd4134404d8b7e16c41948901220e0aa412184ed046201341c682670d1609e450382b287eb0fd412b800d129e11cc6e543f587ea25da255c72709ee44f2092c43b02490fd62df83f509da0fe4213826b002639d41e68e8687eb1054135901d20320d7e15e89d885530ca448091070c120d7a134c7e101c3266c3b180e1013e16c42df80fb029a14b488686410786101c408842507ea2bc20a6c52d0c9e1e3435783e70b36059a07dc5b10a5a03ec8868641078610ec25540fb899a24ca070c52d01c203ec1f384130552443421385b1032217140a684f904d10aa629680e101f60f9c2098641221a1abc02784b5081d013e2d884a90da6101c34184f5009e1c64154839d05f2115c2f744b5884e10fc134cfdd1e560f3473840fb81c214b40c8809f221a190413485c50b62053407d85990e2e12ac35586fe81f703ec21242698c8244342d885b904d2120421287050dfe16644e440e181c2400c7ee900512a23caa248c4d5096a101a070c52d0b6216e4070878d0d5e0f9c886858b02cf0e941c68375092103862dc852d0b6206444d5808707ce20b4449910d0c8200dc21f80570b4210940708407009e13fc2dc85b105d6211430a861303e217bc27b81df15e10386886843f020612640a9850702b60c141928167074a038437f8f211e7a1c24564405788c2138c02b49ab8a5a443432084490b3612d42c2805693370eac89a82930b6e296453589ab206a40dc7f6828b057a221c2f890331462266a4d5ca6b020603242398902935300346e24977802225da4cdc0111c3d18d610e86348f030b0c3c187810f6125e62fc88b68f0316c4865878092b743944a942ef87aa0bba3d3c5f90f4d1f9610e80288f4f10ac26d907f21ca1f9216cc66506720bcc16c416f82de16142d3844685b3099c16c45eb88621ba2222c01f088911963d384da86bb10c453741d783ae0d741f0856308ca17aa484c42d00a641fc25b850f140517b60eb85ec84fb1984515827c91eb096c3f348e5885629ba465c513019514ee32d85a10b3614ec0a648b788560a62448c65d023a09fa3c7d0cb0f1e1bca13ec27d155118de3ab8636911f00340098d9e911706e451e4859857a10621e7c859079d21ee36e8859896e2252416c0c705b51f8e3f187ae84fb09f4002904a84fb1984194888b04f91aee35d87f08f7b197416885928ea3081427b46b3886608744e643b18f160ec42eb41c9839e005c41881c9035d1a8e27f85e68ce712d442c4605803e0742136c65b04d9139e10e860489030f9c32089c688c3118457c43fd857a0aec7a242ab85560de61bc86b286c71ad41b186b887e715f445b43198f7a365a17fc58b067d09d632d83fd02a6280a0abc0c50ea6216c0ab85a10b360bfc2838123105a23c20e5c6a31d950446168865d02220004553411185a219742e083f31b96044413f80052271044616885c10396044454c42698ce6162c27341cb818636dc6d88275060a00140e58dd50a2e16dc2e084811ba5072e134913f063223e46dc81cb0319123e10481f2822b12dc2138314817702ec08a87510f390d5e1ab848f07cd21e61cb823090db0c3412f44f9886e13e2360cf451e821b047a1405780ae2a7a1a9c5b109ea0d4c341486b8cc6031c0d5479d80320f2a1a9c35306790fd600c843d08760fd420a841107be0f3c2d884070a0e256a349c38d06ea1a4a253c21d215511a623483e4850f198c1434401818a1e72143c1ab094e0c5c18f82870801211638282490dfd20de17e877a8d171a2c0fa40c1812e03044228391106d217e2dd91348a430fe429083e690bb1cac7f548498b760cea40dc4ed0ab20cc23fcc853086623923aec49f051a1d723f4c379032d09b62e086c709ae09b4205479d8a5e26aa35bcdb1001a3c2a0e2c6b713f21e740e28fc28d431a8471b47d59b62002c74346c989861b223e9c27f068e09ea29bc5250a6d1046208840d00711f1e0078e0c8d3b0b0c3c1881b0d391f0e0078ed680f701ec70947a98f5200440048db88f531bb46fe479d837627e20e5c1cb039a00d2153c1cb039a224415380348a2321b4465872087270bcc288824506ee0e4c0f14797863e00d23b1c0c7010d1d1e25f86d48e8717c44fa40cf81ea033c06a89f2804b0894116802515a607ca393c03509ee0054059c0b312e91c96111831700691bd639581d484db007c13646ed801a363a28fc0131bd50dee32d83fb0b720dea279c66104fe13cc3814141818e147c1a981408307) (q (ReplayFast.packedGroup 6 0x22144a64403a0ce36a214ec46f09ea0a7400984cf09e600142438403002600142438ed712b61f9a201c0130022378474982bd1286100c74744f39d9e197c5268eca899f0a7427a851f099e13044a990e520a1133e28f829d002600442378005090e13d401784f30026133c76b451f853a13d428f81c7857617e40e3451f8026004427a846f000a00bc28f84f3929a13cc6f0429d88de253c27a846f000a121c14e898f0bde174c2cf45ef931e0a742378005090e13d428f859f929a030c23a8fe7064228647f4451f802617e42cf429d88de001424384f5139e263c28f84c10ba62534061832d110a08643c0829c8ba713042d3c51507d1147e4c7846f000a217c4e7848709ea01342d3894d14820cb428f88848b4f004c0008ee50bf208fa2cfcecb001a0e1c6d0423f89861b5c399880f084e4574829823e8a3f130c28f458f80263bba2abc0131329147e10c878088df147c026808b005e297c4c582df00263b2c2fc88b71d0d059e0b3846f0d49147e026851f05be0eb483388f88a3f253427a851f0a0f0034009804d0a0e297c6e345318be2376a12dc4bf09823cda0f1c01310a23aea026c8e3005e078c4a6825b12ca14c400985570b1e23ec2cf81bd0099167e0098e8d1dee0aec2fa84848b1f004c775888511f606f410c8eed0be243ba2abc0c313d63afc44288fb037a08642e98ec48a63259401781e3129a096c009800509e73b34743888511f6121c10c8ed31dae1e0c86e898284b713cc009802f03c625340c88ecd04b6143c11044f380263b2c17288f8865738e41728d9485c7053c533408b811620f212dc32d110a23240aa42558e2a194c196888504061c041d286530e2a09520a0c25b0e8d02b641e8531015a1b8c171832b09e60bc4159871b0281147e28a82208a3700144df4071886201c20f1c1e311c5102e26b86c7106a102c2d38ad710990fde86e862b07ed141e1728eca83c7004c27a81e31d0e0f3621883cc89eb00bc4c541e3926a18440f144cf897e133c36b41e391c6078c16f44e382a205c20f1c02f03c6262a26ac2e51b7d133e40b862b101e414c41f8181105d101e380855b0775100e2fa81c6870f00641f085bb0e790d7e2df823b80321d020f1c5150472087421885f90ff641e42c787570dc9059e2dc859e829b080401a40b7816e0ae2096c0b9088d01362fc8386808b2034131402f808a013404380c5005e05347a6402f809a04b40438045052600bc2e3852d0002024432f819103c617142678407128e1f6a0a6c04d0a5a44342138ae3008a396c7c083cd1e1504b6022896680c30f54550404d809a3e3c022c061010e0114062894a81230a4c32f80f701f60532030c2df009b059c026887110e614cc11d832d110a05540488061025908ee0c88871082614cc4a4832d110a0c4c46d8230832721c4201806102a90136026894c82cf025402689651e990236061853310e60eac195808d0149039e15d84c10cf9013e299804f10e502562998871065a22140aa860915a20dfc381407d82ce1f62027c0c30cc20cac027858b0e0d013e171832b0e9204c2026c4750206011403e804d06be078c02780951e160aec2608db9122a039c311862b101e260204ac25708ea0252027c103009d048e2df884680ab0f7c02a407d824601341af80451cb628dc022807d1e2a1be44d08f11008e3c4a091c04d008a396c7c5821d1e1605444cf81230f66006407c87dc824708740a883cd156e109c261841f0b7e3e5a07bc5bf14b101360228f81008a3e3c02680f7008a040c1af866110a2064c7528f0b0df2441c2608f930432002c31e85f11b72048c11d44b589b6103e31290e5097e201a1afc04512cd0aa683387da809b01147c080f7008a040c02681e3009f3e2c26a87da809b0644027804d108d077e2dd884681ef011472d80451f020aa407b8661008a1be442881931e163e4c0a881de8553011472d80451f0201147c780451f1629ac88385bf1e1608643648f9683bf10cc4d6405d893201745604193805e28aa07bc04503220aa44b78dfa809f148c022c96503be078c0c9825701ee14b404380450cbe28ac027819100020ebc2e284cf080e251c47c404f8a5a4434357865f0b4e1684027835f0d261e321afc52d221a1abc2cd85a70b4216e402783a50f19078e0f183f9221a14a420741e3887e13e42078abe83bf064c07b852d221a109c0098e87079a38da07bc0f705bd064e0c980f7010e2144135419381ee253a0adcdb31b6a06f45044123884e038207bc9650df20b1402283ab020603dc0ad801311f2064c7698ed701620ae424381f71da217941ff8abf024506b68338da082b7040c4b280f70df2004c47c8ed31d76441c0ad80e104323b44213872c82b70ca42ab8a6b0b72198405880e103be10fc42d815b07c6146c03240f792ca1be402283ab01ee004c71b8ed303263b5c24380471da1064e33b892b057a18ac0d640f792ca1be402283ab131e13040098e371da63aec0a88a6b0652441c10c87811dae121c0c98ed081c30eac47e9066813b0f5c085817080fb13040a88926808f10cc3ff404582061e4409280470c9e1be40228847003a13b421e84d500fa16fc49b800d1b9e0d7c6e9407d9202017c04b4045808e011403e86f90efe087400680131b5206f487785f11b5501f602280470df21e441d585bb226a) (ReplayFast.packedGroup 6 0x6dc7c081b706ae11d41aa800d08e636fa0dbc59306ae06dc26786091cb239943278e468c1318247cc4677857a29f231ac51114c518267b88f0b043a267c15d87af16222264549830d1f2e3d345568028899f164c0db84cf018a182473d85f70c6a1644315864f1c5e3914339c28910d9193e2fb87aa8c6b17dc1d48e491ca20c343e285a91cd1182626780c50b2606dc09e89ff043a253442b85ee899f0d5c267831994c6006418c44cf8c1217dc1ab863514c614bc3638019001a133c11b8dd28c6b18241ab863514c6006435b463594c60064267888f043a215a304c357036e11cc110459386ae164c7c0847506aa2ac22c9c5931e160d5c0db85d90b26170c55880c51e9a0c342e98a471f2d174e2fb87c48b2706dc1ab85d9156203142fb894d061a170c85c909d0caa24f2259c2c314f9119e80989e920290d5e0288f8d00a2262a0dbc1b708390b7670880111f1906de02880910c0e05dc0268f8c82ef1d647ba405185ba014457883a902ee0064052417787da01441ab8635036e031c0bb82dd15e225542cf81f912b2093c2fd84b714c2119c28c89b086af107416ec6090b3601441f681b70c1201442cd87d50d42198c2c988410c6a0d5c103828f0ba612cc2518a7505360b72147c1510a320a3a31ac61100a1164e3048051018e166c33185c3003e164c30dca950c330b3414f460980a2006406387de88cf3d5c7b18f5f1eca0b0c39041f98f1619cc0fc41e383c63c62032c46700c911ee323847a855f0abc009828d1ef50abe750828b1d6d01460288ebb0026003c7c083c91c19014630489590c1210742f58a610b3e0abc04580508c2b1f0c70d46138e1e3ab2304c3c90bd6006408c82af129a18244ff804d1cb60f347854609855e181e32f87448bdf263c785405180a217e413940519c063d5c2fc843102a241743fb910f00a105ce0b988690f5917b67b880111c0517ae2cd85e187922bc2010cdbf00423ed410e807980f21e0a157c3a9055e16a62df85a88bb304f47cc45d39b6e002c74b459b91f21f6a26acdbd0012380a20ec41d12c637a224ac9371f0108861108f98855f0abc72684d5055e166c5308e67092a09cc735459f9bbe003c71b459b855e1a822b2c5fb138513561578e5b055e238a18cc319001a002c71942af89aa3c7c26a82af0aca167c5308f190b363cda2cfc4d512b1166e15e89ba8acb1f5426ac2af09aa1594530859b1fd63fa400c81191eb2146431a459b803204647dd8f550a3226ca2b4c96d1c19159626a853b9b7e002c75d44d5855e135429d82bb141609cc2fa8209205514ee2fd82728a3f147c6c9800f1b59147e004800b1be1135615784d506ae29847e544f59baa002470e44d5855e135427a8a611f9113d600c82bf04c204645308f5689ab13546e9800b1dad135615f826109ea36f426a8db689eb002c7568e9709ab007c08c42af89aa0abc78580131d2a004c749800d0026367400c8119129a0c3428c897089ab13d428f84d51f123e1c218821d0fc61e0a26ac4d50a3f17e43cd44f589ea141e7c084d588ea00341aa84d489eb141c2fc851109ea3e62288c01f1ee1141e00984cf1db217ec27ac119129a0544186851909e710c487e44cf803e1dda130c151061a098225ec68f1f2d098628c8260892b0fb42fd87b914ba39ba0dbc0c7036d12460c68a97031d06de0bb81b6890b17d42fd902a83c708740f1447d8e120fec287858088170af478a43579baa002c76c429f847a00d414f83170ad10406193860714f204020dbc0c70b7e198c20541b3803e170c0db81b3056a06e4288426d84da031400f85c309ae191c0b0849d06ae14ec1f543578b86007c26b864702f6111c56b835688f712542cd844688df08f400f85c3075208242db83b90c32186c2b286f707360cda1cbc1b9155506d600f81b486af196c24840af815e0d5a128c24504a1091e1cb8246872719742f040678bf6019a1aac17d129d06760ce839285a708a4392429d8b361762132c57d04c9028e32d80a2815b030c05641078b72041a0ebc5bd03ad0a1e2e087bc850b031c143408d875a1da202dc35500b5013e046804e809b05f40264269857e249211fc5bb0bd908860068dd483c73cdc2f58f3882bb128c169837710f903960058ed081a301340178f8d009a3a9411080d103c6013428d8f97057a3c2c069c4c301a503460268f0b03c6088412b804d01923a9408182bb009a1b6c06984c1097a148c2fc88fb1f3e214c63d88870bbe0a1406880e5090a0572069c0d3123611ec06887fc84430134785804d0442078c1348001009a17e428d829d098608fc39984311cb50a760268f968443013478581e3044201342e98269929a030c7c04221809a3e2a0f1c04d1f1d071e3f89061162a11f2026c04d053a1cc2026c02f00263b340098e87009a247486e89b881170314045404d809a253c0f1404d931e01340e384f4809b263c27a8221053a01342608269129a221410c8735037a10ac4e64269931e013426085a709e901361108013009a25340618eba809b13d44c7804d037a11bc11080130f22146c76b404d931e13d41108005053a0134267894d13d6030c19688851fde086428d8ffb0fd609a424f91351ff1133e00085f9047e004c76f851b1df511be2619069222a1b5a110c4f50a0e0a7439881bd0bf2088487785150432))))) (q (q (q (ReplayFast.packedGroup 6 0x25c12786211fbe0e240ec844b1e3e3f947f182c3105618f45a841198042007408c80c10a7503ee2c890dd058641a444587128147141c03cc079014603ec79b80970295030610380b10709025e060809682970aec52d814b101641020a5c14b0e8609ca0a5c2bb1376147c15d8021134e081404584ab077e0a0412e862b137103ee03c84bc814701e401088231f91025e010801d087a211c27683311036025a03cc079014603ec12787d481f717bc051c07901f6028c0ad82bf1092052a0adc0fb057e056c4a1841c82b70afc42480210e86340c2c887d1060a43740dc8783043207b42cd85bb0ac60f8421c88248147008403c80a31046047e127884081c33f1c20c8eac814701e407d80a30042208c424811e816b17e47e840a3857e221c03c85bb00420ea44118769055d01e60518079016a03844108021003a27bc423843d09da0cc440d80c1012f14942008097079211b421240e1816a01e405180e1018227bc34a40e1816a01e401080a3003a07144f78913108e10f4276833110361494200809708da14dc21284cd01c20f2c006815a838b01e405a82371e1502d603c82bd016a250c4d38209083905962fc8a1e816b01e415e80a302ca09cc010801d0e86269c423843d09da0cc440d84010a4a025c16c80b508bd059605181651226004c496416580f2008414182bd004200741d485910fa243740dc81c50f06086420e8007016203140ea850a80f3008414180791e3103ae4a0848e80f303ac31080788183008400e843d0c4e030208fc5f905fd01e60108823057e028c0b2807905d2047a17fc5f71fad0ba62fb8fca80f300847df843d0c4e01e216cc021003a10f431384ed09a6041404b42838b860b62075c0a301d60084411826d8be20e7a0b2c02104da208c2fc81650c423dc20b2c2bf02c909b61f680a30e8603aa0eac38f12e903ae05180ea82cb243c75640eb81d6008208fc2af110d03ae15f8941104607d47e58fc31f8a086437a40a3823e03ac0518f2d009a05943108f0a82cb3ccc2fa869481d70af44d383f7009a028c0b280eb04123e32075c7bb014601347d489bb01d505962fc8694823f00844118f190042208c051865f1f863efc2fc82bf20ba26e463d85970c560c140f981f503ee086408b8fc50412108c7b887751f8d045e31e81d50e52183207dc1df004103061fc833110c610342928537018213344fd40a3804210f44a240918e560a0a03cc021108e008400e843d0662206c1fc80fb0a4a025c2368537099a12a41e583df0a120304431835280a302c420e40218146008403c8051018e21ac5718473023e2bc4103845521e900860288a930122008408b8e531c8a01e4728826d0c9e395a048c0211cd6008403c8091061a17dc0b28e4f1a0639220b2c30d0ba6193c7344091804239ec01080510122167a097c72b1221045e02880a30a5e045c06286270c820f2421d812f0ace188421240218042014454980a302ca3d9406284730792147a0b2c16500f20ba478c86771e3d0ba60b2872b0bee0144549807905b600841748fb51eb208743c186270f5e109c22842e98e56014454980a308d612cc3108051152609b47ab8fc5022e10043138421011a0bfc5be870b1f8d0596010805104da028c7b380c508e60f2427a402180a22a4c010408183e207cc1b8887911a1008603c82db04da014405182e901023fa478f8fb510ba054410e8abb0d3a008421384b7003244341fc83cb0a4a0152040c30d02ca3f240408f3682cb0c342fb872b02ca129c78c4165861a040c0a8846b141e143c886843b05fe059451c42e99f9640b479c8feb058626ec4aa426d80a2028c048852d013e44343268621052610941e1855f153d01e602880a30b86181c03c82b1034e18140468219084e11bc0dbc17b0dd2408c084902882f74094084902a82c329843ea40798cb6135c2df80a3003e07440bd81610682191c530829d07d5014602880791ce5052e0a5827281d7296c13985f11c42003c7764079814601e4028824f1b92002c7664079875216a403c8051202501e6051807901d6014480690151d9a087437a900f0d52261a0a5ca5b0e8501e6308807881df17c4710407981d6028c0288fdf00f23cb2050c7bb201d01e64fb87b1211a1ecc2ef821d057a34f469f8839060a0974199808b09363d6c70881510616003c03c80090c862ad405084ef05d215ea075c0eb00a20ea4077814b0b523f520a5c0a300a209b480940ef81d601441d480ef137e3f52077c0a300a203bc26b901281d701440758fbf0146170c00f8a950c3215c2077c5c3093a0c62075c1b700a2052c0758f1b1f9e3ee47e98fd70e560afc07740eb8d1a028c0288a61063212dc0758f470d82151218cc01f0b8611ec1d040eb803e0144075414b836e014432a83191e363ee47eb872b0bee0afc87690a10f8a18ec443886102960c3425b82810d323d6c35f80c508fa1a1218cc6550e8903ae07581191eb503ae7ef81510d1a0afc075915d0f92119a0dbc60700a23efa077c5f701dd028e0db80c706ae028c18c456190d6182457140a38cfa06dc06385611f2e028c00c859a8ac30d5c2b0867d1e1600bc2598f988ac306dc1ab867d018e18d219fca150ac20cfa33ec357036e031c006801314c600646d04609860a143c4b845938562107c10c84270dd1133e0098ef2836f) (ReplayFast.packedGroup 6 0x1647c780d91f0101667c680591f15038e01785611f4901667c78f711f02031c53180591e9a3c2c72d8433043a21ac57183050a1e4352070c13721d901667c880151b72070c1ea80150f5243bc02c821911a63e4a06cc663080242e206bc4c301f501161f68257008a23e2048c09101ae3aec1e487c681af24fc048c0a7008a0244796862104e617c48074091814e05f40228090818300440098dec814f01147c68045131502867d882bd0c750116060804501b2029c00c83c90142038a053c6210909028605085bf0752001c05381028143038431080d704e6028479940e38042407c2fd80e2820709cc79c40e1a05a3b640708f3881c709cc79740d981820364071841d09a200641d4800702063e4436e83e10ac613643aa87530259040e0d987310dba158c25b842701eb0c5409e40e38182038c06c80210182011407a81911f1e3b3c0ad890e81eb428484680f51f22408c7688289105d03d685090cb0b761b741f0887b096e40b407d8f3881b3030402280f501c606cc26d90ed20a616fc00c83a9000e03644658f9881eb011406081b301c643b482980d91e163a940708f9681c717ec2ec40e1857a034a06cc91d131d030602280c1079218844ab85f5079209cc4ac40d79c2e032e4ef8df48183006401083a901a2001a050c4050b0d01c627b81f4808b01c402285bf00423f041d491391f9602847e186dd022a158a050cead0b7e0ea489c8fcb00423f0400c80131ee218847e280a11f8e29ec14685ce814316fc1d491391f9600847e08651135e18f430586250a9222541e784b707a60a541a0404580e201147ab80c10b6216ec2fc8fc31f9200847e080a101963f2c4ff862107923f14413858681970554442832d04aa07dc10c8fc50c16210c08b40c180e20302050cead1f8e29ec05040c19f9200847e083a90f0e3dc43108fc50bea3c6485084c3057e432c0708895226a3f2a038c0d7008a29844a6807101d6134453085c300320ea42fc80cb1f2212ec0608f99032a3e4c75289af036a18f422285130f6a189407180d901aa225449089e1096e15742bf40cb8bf203ac39883a9097603d400c83a9000e144c2e180cb135d03d62e18ed901820a24222902a80e3035c08c8a610b860ea40388f0b1f2e3e4426182bf0bf221fc7ca84ad226a3e62038c5f90506008c2c8905d0026188c3178ed71c6e3a1c0a484c3057e1c4c0748ed100e2268c2a586c301e903ae36e88750d4e08fa06bca61036503062e4876d0561028614680d680eb0044702404580ea01147ef407580ea01141d480a10b7e44e480a85b70ca240444378ecc814303040228075202603ac7c69013057a296c11d80a081d70af40269015061a1e8c85284b70f921b748299095201903060228091008a262a048cfbf14c23e3203ac0450042402a022c04500423f842fc80750c423f9428a83f1079220aa03ac0450bf200847f085151a4a349c00c8f8100ea3ed40268feb070e3f8c0de89af20ba1d042c387b514de189487b85bf089a152c213842f0dae3fa425b84e9012216041e5876706120f4c446832100b2153203ac5f9004204fc7f04045808a030403a801914c218842fc80eb13fa16fc1d7851509b64284867907f07e209cc30b8625211a10bc214854b021e11fc27481031a0620bc182828103e607d41df87508207353413140eb8bf214547e283f10792209a022c0c100ea05bc41180190bf21d042df89ff0a2a006401083af219e417426d907f07e2152c3c98625084e1134087847f096e13a42ba83cb07a6040c02280eb1f2e340c186805d1f31040e850908d1a8a3e448118013101a0d6a075c4e9008a3e4c67e8f970942016468181c1037e0c2c1838232808b13a48769053100a1524850908d002606f448e85d50e9a01141ad40c1818218840d940c180ea06cc1278021202e406431e8a611f8200644c985f9020609cc74380c10712384c2028135028e280203ac07503a629840e280eb1cd608e47da41d381d6071403a8fe51cd6093c7f18235043a29847da41c581d600847f0414b801e382a075c075038a074c0ea80eb0b7e0ea489c814b0bf61aa44aa414b80ea07140e981d506be03ae2fc814b04a239e415e80ea84a308e40a5423b8c561e9211cc23b100608e211dd0dd072e23820eac1d300ea14543868e770bea0fc420283c91bbd074e0e2807500423f040108e7503a640742df8021075244e454289b283a7008415e89bb00f50716530807482b7278c1a28f1c827f170c11d41198042294a03ac02100ea2a1408c815b038a3e6472d8f71027e3c2a0e2c1b3038a0d7c2fd813c838b26cc7338e790aca39ea0d9c021127104fe15d8260823301d40108a850232008480f8e751fc217ec1868f2f02a213ca03ac0750cb216fc09f416f8bf20e1a0adc9b31cd5052e3868e66823300642e189fc80eb008403a86dd0ac600642dd83e102dd01d600c81190042052c026807502b63f8203ac07502b714542fc874120fe170c2188e6680eb00847e0901d1cea405c797901b0bf2170c0d982bf21da086403a411980420464026814b9f1e1c3472d41198bf2006408c87410a2a170c4d98e668233008452b87b71eed00861d485a9004101e616581d30ad50086010801d21d201e2051c01d044e09442aa4097858618ea03cc0791fd20084051807910460b6c08c8fb50a76)) (q (ReplayFast.packedGroup 6 0x3c2a033c2c30986041401d403f822a01540738051129a05947c689ff003a170c11580a30cca0ce439e8929059a00d44ba831708e200fc4e88a8c80a3019c21e83310a72160c02885ac822b039c02a80c305ca166a082c9a50d890286115887c8117030c5314055805a028402a405d845607c402083250036022c04f810512e9015602a859b01ce02440178f71012200642e189b71f02069c21382b1043203fc7528f9102123e4c37c805d14ae009c6fe814709623e544b08f4c81ff08fc36e8a5101fe21d2070c01f0b86124c12983b880ab015401680a180423e2a02acf8101ce166c048805501423e640708f8f1d4a396c437830d1ee23e5410e8b11057a3e5c087c5bf1465038602a8f990142039c2cd80190122170c158841f0432109c7c7830d0a2e396c86a8f0a81430154073859b012210f488681231046143c7cc8f711f2e0c34852888112d1015602a8f4c80cf007421e833104ca14e202acf810b36039c7cc8055012217dc033841d11061344070406780ce02840f080268143069c21382b104323e440848f9280ab024421e84ed02ea0cc4091850f0a5601543ce8f81096e15b423f80a11eed009e2e482b1034e009c1148477103a00d41ef857881cf00b47c540e19ee2275c15d840a80ff157429a406783ae158c11f829d103900b60738007018e2144016806701ce001c063807f01f625347cc895f0c1e1fec25b905301c20ec415a810f2166396a087c5f912123962070c0e7005a019c003807f01f625347cc860f0bf20384087828f02dd043e0f18e4681c33c1c2638f7c80b317bc26384bc805b039c00380c710a2019c073800704ae0ebc03f8059005a3ebc0e98f751e1e02640838fac805b019c07380070cc62b8c435815d0a1e0c140708a2f01ce001c435830515c6143c033802c81c3399478b8f7f1ea610cc10e90d480ff031c1d684830b35019e07383ad000e031c833859a805b3e5c72d8f71022a212c4b4400781ce0eb4003808b1f023d3403f8f8d085600b40008f0b083a166c0338e5b079a138c0e08f7080cf0b1405884ab05720e3c107864b132e086411587551ee20f4c15d8594805b039c0038f8100fe1e9c7c6400781ce3e047cc80e11f1a10ac00380c51d4a019c4a6400781c23e347c08f990bee043c00389091cb5001e21585f7075a419c0038db90f52006c7858f710576250c7c989310fa2439401683b2821f10ac0a940e19f023e642fb80e1018a3c2c4a6830d025e3e5c32d8a2b0b821e7c7b840e19f023e642fb83ad14c607a472d81fb03aa09d47a6850f061a03847c98107021d0386219889d1f2a1c447c88853008e43947b8801701c107ee219815283d30eb483383d11e161eac3bc41bf898e163203fc08b1e9a0eb4296802f221a3c2c7b88427037e3e5c03f84e31cb50756062852f04e9071e00d804104561dbc0f88361080216f4197838f072209c41b981e9042e0716058821a838728bc02c41b3858a1db40fa832507b5023e357820f082a234c047806882e30f9c886864108ba112208bc20103e1039e07381b31f1e3e0478584c101863d342d38f8d022e396c21988f70fde1fc488790cb11da00ec10c91071f31045e7c081171f320ca401780411ee1045e7c08171022d06ce0738f8f1f0206cc7c6885103863e620d9c0e71f023e3c4288f991e16130408b817100a6396a08bc4c10bee3e047b881171f2e23bc4198f4c822f0b0c2078867022d05c610f822b021a3e5c43e84270dd63d3204cc4c705861aec04c4097898e025a096c65702b9039e07380051f1e05c47cc812d1f1a10ac2fc8f0b098223dc39990e51e9a254c0d98f71057e070625d8f96825b05c47cc8f8f000a06fc017812d1f2e3dc478582bf00fe06cc72d81c51e9905c67c781c71f1e001478584c1122a43740e08f9702e2396c2d7899f1ee21bbc56041c1898207020e3cf8d038728b478541358dbe1e3a085c2bf1275039e0858f0b01ce3e3c0e18f8d0bf204d20e1ce5b086613041db87f521ba267c7b885c10fe2423458a90890a1e0ebc8868641089216142c580531f3219640c986bd1e9a0ad44bf40e79e16042c7c784c102e23e3421585f9145a1ccc7cc8f4d110a087c10c80e71ee105c62608915043e437431587cb1ee1042e78581c302e23e5c7c6842b021505c67d88fa70bf223d2085c1fb02e20f5c0858305038e25320e9c42b0866397a0e3c1fb05c605c20e1cf0b038600bc0c981c7098224543118f971ee23d341b3807f1311071e7d88f771ea201fc73081c58866138a0e1cf0b1f1e04b47cb8f990383267420788668327064c04a411b886e046a0dfc02f09763dc20d9cea5038e23dc828842710e63e32097c4c7025d0656186811282df23d473141539e163e047cc8ae11f2d04fe0a983fa826f005c1434135916e3c2a096cf8f097e3e5a08cc4c112f9045e25f86c4822b10cc3f2410388661fb202ccf8d0206016206cc0d90cf1043e0f0841c8207040c2fb85f11efe3de437c83dc820700bc2fb8f9881b31054357820f0a1a187202ccf8d1f163dc406c80590206136c3128f4d007613047854103805e3e62070c3b307aa36e206ccf711f023e4406c859121ba23bc7d1887d04321e0c78640d9818603644778a9b1b7203847cb40d9818618e443e82430462099c545827680b301647c780d91f0a03ee331815c81b3) (q (ReplayFast.packedGroup 6 0x13e168865d0b822a045158891153209fc17e82d3055a06c201fc027003e00fc00988f9097a3b6400b843301161bac4a6403f803e009c0278013075e107425e810300ca418449690ec803f004c765802705be00fc1d4801f00a202942e180130106253405ec9fd1d99020e00f85c300263b5c2c98ed8804f009c016805991d2004c75d802711f2016405e898b083a21944a68083085a004c76c85fb0a320c3487e81511d0d020e21680130182020c25e40bd80b2009c05e82df131610b4537813c817b009c47c805912ca02f4060c5c1036502f64c582df0bf2050425e4079885a23fa02cc8f9004e01e405e8017013a0eac00983af083a20a44a68ed91da6014c48680590dde24f205ec017002614b404e8293221a1704743894d097a109c2714079804e01e44b283af1052021c16f801300aa3a1a053c5f10bee38b2041c4e31d0d0196357841510c614a4032844880f30eac0098011004e020c25d80a721da41842198079076e096c74384e32039029e0138013075e1074414892c810f17c42fb902a8107021c041409d818a298a043c653010d025621684650eca41fa043c193088617045154083812a1be4438841310e614cc162832d06260eec1b54079875e3c147ae8df7098220a42c68f60809717c402a4027803a009c3c840458caa04fc5384039857e2882013c039004e39aa01cc0390106009c24a4039808a009c0108039012226a401380450072009c048800d06ba370a01cc01f0b8600e47f182b1083e078410c842702123f9201cc0e1003e170c3b08fe30562107c2c982190452088c213843508763fa408484d100f23f9401c820d08221c7c30f4045808a3fac013c04b004e23e4041c02101d6294a013c083008a027400885c3003e107c21382b10432029c05e85f703c2021c013909d061a37da05ec5c3003e107c21382b1043200841d481b71c2e1db424185d10191029e0bd81e11c3902762e1801f083e109c158821902121cc2041c00d0105021e00f85c30752387470c86ef0b26386a041c0830f5207846e740838b86007c20f8427056208640848dcc80fb17dc2fc8ddc8097029c47c4045808a01f4041804501660ac410c85c3000a44d4000841f084e10d424a80ff00963f940848fe28107011403e8045156202ca022c01d01061e440228087014e2412043c2b1043200142e191350042000420f8427086a021c48180ff0096405c0849018810f170c000841f086a109c00284bb056208a409283a5043244d42cd80ff02d60bb402580c1010e0a2c05e809d1cf239dc2f88876817b3cc40848f32813b05444768771221e2c5482e83670be240a2043d0210212409a025c0d9017a012a041c0831f162ac404340838106007c531809c81833d7c0848f6080970ac41118229024a170c175803500960f7c2088520815317c46e7409d8106021e053859a8107166c00b8a630022005c7658e711ffe383c14482c5090616cc4da806d086222ba02bc0a301060314003802d045e08ac20e864b11f1001e05180210396028c0418475000e0d54051808300ae03144a684bd0bde01641f4842b013901f63c48f8280bb00346d7405780ae017403e822b11a6030203ec0a300ae0174010808680bb028c08a852d0d5e107202bc0a30042017402b807d0106021c05480a280fb017402b80a3010603144a6802108ea021c3a185910c56155c145886d208a21dc7a340578cce015a02ec05d00ae163c7d54057814600840a3865f0a5a027c8868641087e015c2d0807c80bb020c05180210272017404380a9818a08ac0f8836100820c940548904810f001c7cd405d81461954010852d010e027c528910d0c8210fc02b85a10952109454f846302ae0172041c0a30036020a09cc1391316051e0e380a28273028c01080071f1502ce0488494815319ec0548216814708ac0519107110a032405941218bf214c2059c0a30456441c53240a98036089c05940a3927202a400d81210b8608ac19c89290272030c13782cd014607b401a820b083904e609085c3108e02442cd412790ba3fa2090c1210bb2072c093802d145a263a093c98b00590486054801b022a030c073822b150207d40f8897506c209bc126803506d223e208ac0a9083a08ac1b081f103ea006c1008115065e0e3c133827106e6071409c4115845607c40fa8121024e086c02f83e6820b00440098df281f33cb45148f3681532994050c22b0036028407c85b10b7a01040f88361063e25d41268035058e0da405481ae81f308ac00d83390cca24a416682ac81c70f543be40558982428414c90cb08b100a625f8696803b015400e8611005a007401080551f4a00a472e81051ee604547a780e3051e3c32071c021005a3dcc7cd80f901c63e8a082c01d004200b402a80c7075a120c48540f98042095c0e18f9a8053007402a80c7075a0aa200ecf8f00aa007401480d110a100a6073801d00aa01447b8401d803a045407383a900aa3c2c7a68f9900ce2a7425e401d803a0454073805500523dc400f85c307da25342fc8e5b08621ccc25b83a10c8e111c2c58f0b14fe130c7cb40518cc21d12014c01d022a039c02a8f8d0a223e647a689ff0562069c10c8427007e3c2c02888ed097a03e4427802880a3170c2c98e62807f0ea4557401d822a039c00e805102ca253401f8f8d1f321d042df8f971426) (ReplayFast.packedGroup 6 0x960ec807b004a01c61028070804b00940c7407b83b61fca039c3c90322009c03d80d301ee255c03d80d300e62bc41278ed1028207dc2f283ff07f213b421387ff1c6d034e1e4802700f6027e1d780ea80f70f2403d812480a7027c296865f06761904240870500a62a7c37f86ab049101ee09b80ff00f6009c0398ebb01a63a1a03dc10701fe009c5788569028207dc09d81010bfa051c03d410181fe17f40c8810100f504ee039815107fe0fe41f384270a1e04ec76c41518b4a25520a0c1d903e207cc1e08aec827724c42f9870b113a439482e880521da1eac18283b3076e165c87b857320a607d40f984eb0de208640fb8577033643bc30682bd056e09642e684c90c9219c207fc0ff00e6009c76d814102763b820a0c073004e3af42fa82731d1103fe0398ecd01fe041e310895681ff02ac03980f58bea09cc26d90791bc210141f740e18bea25ea039c3c901c2009c0c880f500e603de10481f103e6041c112833103be14340d2407381fe03d4039824f15e101ce0078e1701c20504055815101c203d40a080ab051a01cc0138191020e07dc07b415187fe0f9c287803d0c021d72039c49f0662048c2878e1b00e63852083c1f103e60dc41188245107503de146849f020e03dc0a88e250b1238aa0a8c5f10bca106415e8e26828303d4010807a81eb049409b800f01ea009c70685cb1be904fe19688730a6622142408171045a0daa083c141014e433c2c890a10bca18ac2ee8e2d0dce097a07ac0f501ff003c70c40f58c4203fc09f80e1020e051c07a800f014e216470d4147820e197c296809f0c8212040298845153d050671286fd1c5103fe07f813f801e384a07fc62101ea03840c88101001e03fa080c52d013e1904029865f0a5a0a4c54f84810dfe1aac2e240ff814e1eac6fa40f5804e1f1a075caf101220492070c3c9130e0f2409b80e10bf20a3444382bb12b103861e480ab8ad2009e01380ab0652123a05dc245046102ae013832914f202ac099910706ee040456d85fe8157009c3308a790652038405d80ab074a125c10140ab804e02ac13e40bb86fe441a055c3290cc229e4480910701c203d4574838c81470a8c2d589e50b720904002839280630a8c32b80310bfe063c2ed874e806302ac15186570bfe00c40c74027804e028c151881f13b62bc2051c027014602ae15186570eb6076409f818f040a1d3c01a8141063e0b3c1c540a3804e0a8c32b875b0322063c0c6803189220c043a740278c42178401381d9027e028c0a3821914f20f2401a84f7063e099c22981f30156021c03d90ef01d606e400c850b0a8200c405d40eb810e136c31280ff0a1e03ac09240ab83e6051c53c84f70cba06ac13c8001030a150405580fc81470f242f0802701461d0c54180a3004e136c312807b219e11fc3ca85530982130c09281370c2a00642df8741007a3b32051c1d9064e028c53c887d03e60df457483bf0069051e53c81f103ea07fc3cb40858582131404284a50e46085452f8417142d040e7658ed7020638da0a0c5a10a0a0cf4314413f85360efa013c66302ba009a09cc00f1b55009e0108141018e214401380c7075a04fc8338af3018e198c7b38e551ec600fc7ad886b15c61884182850f113a3d82013c13900420494013813915e604da013c611027e031c1d690670cc6009c76c8e37007e3b344358ae30c420c14287889d1da5009e06383ad027e419c09c8027001e051a013c66707da07e425b8955004e167a0a3ce110ec6384470e886b15c60a14182850f113a2aac70b41418272049209fcaf10273198c09c832714f20ef425189f102020ddc01a41398322276c435820703e2231414d831f09ee091c11841379c32003c76a412595d6383a08ac1dd02ce0562088c8951fbd04060ff8919031503ee07d81e481ff44341f3864108be166422440fb88b6067c2d18a89081101fe1c1813102521cec03f40f389821aca042c0f30582298c4318085094903e6108818a80e322c403840f58cb20c9439b80e081e7218c25284af0d5d03ae12d847e81c3101c38340d38576034a012c02503e1034e3e684c11011030612b815a815b170c0da40a5952a0a7a051c0c30201025615f80d281170fd42914083802a248a03cc2e7003d01660be805880af015c00f4007800e007a032c0a3003d014e2af842480a30c6c316404f885a41fa01fc5fb0129007e00e801f11d1009e2fd804e803f009c00f803f018e0eb4009800d09063672027c519131900fe00f8027007e031c09b88f8807f12f401f801f0042009c263804f07da10b436a806d0fe22c54028833f01f6131c010802702d225340a8893b1496291415a86910d02206452488550cfe20da028c02100da131c01380c7075a02b489d8173129a2a440a8893b1496291415a8691103229240798a4f106d013e01f84c700a2014c027805100a6009c807881305b9014e01f8027003e1d8c263802100a640ac414810480a306fc01fc027003e031c01083ad001a120c6e3401f85be238c0138051007e007c0098065131617e4743842d04ae130408c831513ba04dc1104065801a009c32e85c1022228ac09b405180ca00fc00f80510982262c21680f480cb007c01f802715be253412d80791315014607c8f38809f014c80a403f804e095c01f835514aa240a01fc8e9004e00fc02785c114d5)))) (q (q (ReplayFast.packedGroup 6 0x13e00285b5011209fc2d9811d001200741d5894d009e20544c58e7902323cda011c09d010a000c00285b5004609ec15a82f505e60bdc021805b03e2017e10c805e813f22d4453817f1151017e0048186809f002404483ad07520eac5418e752016013c800405b811200741708395075a16d4107805f00b61d3c18784b10a9e0b7c00483ad09620eac29e8a83116a227c46b88cf21a2033a00fc01f006902761d6807d13fd023e17a82f30105023617d82f9010502162da815c80fb16cc04f4071801243b2029c00909b5007e10080b68037014c733801f152a006c40c85d703921a8200dc0531cce186c00f4011857e178a004c5f9002201f40428009011a3dd41e480708013006c0038209079208f403e808500220f1404780cb0011023e11e80cd03dd021600d80690022023400d80231ee2021426a408d8022021e006806080df0dc405d4061802a0072004c00900c101a6310800680c317dc711401b80d2021c037808d00360184003808701020e5411e80110046081c24d875f017e0ae2046c01100462bc200dc061000e021c0348081071e0044011822b00360f24442810d023625d2030c0610022003400a8069005e244a045c1d100c901f6006801080eb1dac15380f880e30024702406980d217e403880110fae01d2034c07100d202ac11e85f90e8600440e680cb093601d600480ee80e301a40088007001a029a034c7430bf2013400a8ea9002301a40388011011601d42f98fd7002a01f203ac08b002202bc0348fd1002a00740388074811701c4057801100d217ec2fa8fdb002a007403ac013014101a6008800700d20824418807480d300440388742802f0f24003401180220f240344011802e0044045862113fd005e045801100e2023c2f9808c802300440388065002e02a403cc1cf02f2063403c82f1045629da00bc23d041207c40f983a3002e0d340e68189054a03ea00bc20903461022008c0a5011601c400880af04da02a40e78017074e05e404e8079008209c419740af8116188400840a5811601c44358285063e00440528aab04d9022e00a8068802301c4003801d0116004413640a181c23bb42fd8f0080d3001c04580710bee17c400e8013020a01a4780408b80e201f60b285f90bee133a03ac07100f9001e032801f043e022c003407180ea01c4057801e80e301d404081cd155601c403a83bd010101c603a8071002e17c4050407180ea01c404081cd071e02d40ba822b027e06bc178810d12ea0efc08d40b580ea02d40544081847a034a03ac071010201d40304081802a00ba03ac0710c421be42f6407180ea01c404040d38196122a038c07500e202d406981cd15560482069c07500e202d411e80cb01a607bc09040d3847a0336114839b0069032e18e866e816b05e41e4807880e301d405a823d045601040f8820900e204841b487a1077d02d603a8081802a18840554075810217e403a80af02ed01d600e80590bf2007c055801d102601d2057c065043e184400340ab8be202d2053cf790bea3dd2050c1391b21027e24e8064811f38240078eb4811b052c75c408b818e0282044c0150103013400e405d8026013402e407b8792381c0078eb280e7005425e406f90e214cc439832d110a05540b6899880b301bc3c3817d00ca008402b808b02fa019402c8021045e08ac02b879910ca192a008c01100d3234c50684150d5e218c2ad8069011e02c4044406f82fa001c3c3406381b2239c047871d141901862f88fc4802300442fb8e0a80a700544744047802a2532013c34b00c5009687687d120c2414c0dc819b10b608641e9806e802b0f2431080811da6020400a802500e6027c1d5854715e2093c0a08ed1125a3b5c0fb8591057a179486e90b307fe13b471b40258102009c75d40158102027c0398027002a3aec7698ecb1dae28dc15e8ecf011a014c2008ed9124a3a5a00ac0811da601cc030811501023b2c7688015004a011c71b4015813e01cc0408061022a3b4431e8ecb125a009c75d8141040a07dc03d86511db2179430590a1008e41741ff88431c6e22641fc860d002a13dc2138ecf019a04d431940618102027c1d580730e223b4c7658da100c23b42040c00f010202ac70d82bd13ae17c470b4081813e020408780728103049404f808100a602ac053868d001e02ba053c61512ae020404f83ab090e003c0398e1500c2011c6c780251bbd0206092800f013e02ac04080a7015f384c51b8e1a814f02ac040809f00e602342008e1d1bee386c186812f1be902060078125013e01cc1d587111c2a02ac040809f00e6029c32880af07fe0fe41f384270a1e387470b8e132142042486782190932033437940af813e0eac0398711015602bc0fb81f103e60864182874a8103027c1d580730e22009c0c881d501ea034c0fb81410196020207ac09f00e60eac38883ff07f2109c70a809f00e60eac3888e1700c21ffc6c780151bbd034e1d58711015f255c2f28644802b19440a0807b03b2005410280af09ee00d406981f506e603d407e809b08d2012421f84610d1103d61fc83e70a3a13e2069c6510d9a12a434140cb83e218fc11280d2813f18840658ecd0792009c04f8957019603d45758dea81eb03dc06580f481ef009c0658eba81d70ddc44440cb8792032c4c340d3872a079c39f40cb8c42255c00780cb0155) (ReplayFast.packedGroup 6 0x131c04f8dca80f7019400081d1202d01e60328a6115dd00be2e0802e80e700b47b8806d8792184a023c18f031a092c0e680d2802f17bc00080151e32074479880171e5a011c02c82ef1b61016634d8078808f3cac018801701221f5201ec3d9040a2b3a01ac28900bd00be1028488805b00c402c40179d0e005c78c8015125d005e00b898508ea019401685c1093a1f52016c017130a11d403281611e6e3cac00b80931309005e0168e871e32003c00b8df4805b00d40188015005a0d54784402d802a00bc7858e871e7200b43394035932200c6018898f003a005401880351e3100c601a8031007a0054063807a807b031c0188f8f04ae0d52018c031008e00d44ff4031807a195c01a80050c4201b401885b680db17fc002904b220e0ca4099819d01460d92023c01501862534036804700ce01ca036c015003a013409e4047802a001400e804d01862a74023813d14461e4201ec03d002a0294036803d002a030c0008e971da23a9404481bd1db2288c04184e71d963b5c71b85bf108e02f2036c03d0186029c74b80891db2145c054806d1dad02a6053803d01123b640618e97000228bc2dc8ecd145a27f476540a7807a0054052c013003900f601a8fc71d5a030c7ab80c714f600f402a8517098613047e58fc90a363ef201ac0c70002019411e8a95042629e401a831f059a08a4138831104f102861e4807915e101d611780748013002406b409f8012038a04ec0090f55024e00484b4811f002443b408d80122302042c00903f9020e00484de80ff002431b407d80120a62037c0090f3d01b6004835880d700244d1403d801200f202fc009110d016e00482d680ab002406d405180124282027c00920b9010e0048c7a806f002402a402d8012426a013c0090b21009600481488007419c1e480030139008e0168f72803f002411b40038bde008c012805101120e3c2da85b306c60024011802500a2009c00e801f000616d415a82f105ea0bcc024804f006e0f8c28184fd0d0e017c0fe8290806f0094011802700a2000c17a82f300920f4c02180b9056a00dc1d485b307ca17a402d84b7028a08641a1405b80460bd41798025004e014402782f1006e017c00e83ad00b6130416f405b83022292027c5b50b660aaa01bc023004a01440138089003a0e5400f80030b6a16cc02782b505e20bd41798043009202e4035805b06f200da035c00907520f8c0fe9002806f007c013804f05ea000c1798043017201241788051072a0eb41d483e500b60e6401b805f9166228406f889a80b70ea41f283ad01e223741f983ad0752237c1cc8337006e22e445a88bb0cd61b7c81f404f80a20eb42da83a90b661fa4027405180060ea418083030da21b3c56a404f873a0e3c1d680030b6a0ea42d986b90996237426e850109f6149c27282f9006e22b445080dd1135009e1d685b5075216cc013808f0d72132c26e848d0e71009e18083030105009600f83ad00fa0ea427082db004a014401283ad00fa007c16d8f2f00120eb41d484e1004e3c8478682bd117a221c1448550804f12fc03588bd009a2b1a012cf37075a01f400f82db07521384011802500be3fcc7d182bb009a22f402d808d122e22b2012c3ad2039008e004801f075a01f41d4802709c20b6c02780231e6e01b481b8ff705760092036c3a9200e007c02fc4c1117a0aec1c04023803e0eb4013802300fa0b6c1d484e100a2017c795806b875612fc45e82bd1e4628a4794405f8012013c00f83ad004e0ea479d8345004901461d683a9058622f426384c3120d013e00f83ad004e008c03e82db0752138400e8051117a01ac027805f098e130c7f6405f875a0ea41d58e4b1e46017c792406b801208dc02dc3ad00b640741d484c1200d016e1d683a907563cfc7278f4b1e922bdc7a24051875a0ea41d5805100b60af41fe82bb01823cfc7278a3b1e95016e1d683a90756016c16187c1068a3c8c02fcf2103063ca202dc3ad07520eac7fb8ff31ffa39b457b8ff480a30eb41d4834f009e0aec79b404f875a0ea41a88f26804f00740288027003e0eb403e80030b6a0ea42d9804d009e02c4845809302be0b541b68196809f009c027804d00a2009c1d685b5075216cc3f4805b00be045c01a405f875a00142da83ab0b66050c094812b069201ac2ac8535100215f435e405b875a16d41d485b30fd201340288027000a0eac191807e80a3022400f8027129a16d42d983a907560eb429e804f03ea0d8419783750d6a1af427f84dd0b0a2a1445588d90c622332013c01f075a01f400180270112017c028805b03e61154037850a80b70eb400285b5075216cc12181eb006a0ddc1be837f00b5009e27b820b004e07ca02fc3ab075a14f42d9894d043216d41d480850486083c0f5820b006a0ddc1bf806d0d7a167446e8457067a106c02f88c311ae233446a88d9118e1b84301853e810b07cc31f8347003a0eac1d6894d010a1ecc30b80130bde23a476c8a83032a3aea042c01d129a0eac1d6853d00be068404f405f875a0eac542405b81d61af409884ff0cd9008e026802d07523e2a00fc09d0046007c15a805f009f07d41b081f106de053200fc023010a16d4002827f0fa60c7c00f4023813a02141d6800307520eac1c78023011a0bec17e82f905e2022489480490a7a0f4c0278a271146227c45f80dd1e55)) (q (ReplayFast.packedGroup 6 0x5400e804d1da23b2c76a8ecd1dae1e1401740258046007c01080071d963b3421580991d0d008e0038015003a013476c401f803e00041d68017000e005400e804d1da23b6476a8ebb00561c44435850f12ba3b5a00fc001075a005c0038015003a3b4476a8711003e3b5a000c007004200540e58007002a007401183ad002e01347688ed9004e3b3400080251c6d009e0038015003a013476c80171da2013c87b80271d762b8c435850f060a25a45178ed6804f001c00a801d00a242343588e86800310ac038821d000216c403f4023810e001a00dc0271c7d005e0038015003a013476c85eb002e001c00a801d0006001c0de808509ce006c71a82bb1c5d005e0038015003a00340de8031075e00b400b802309ce0172018c007002a007401888f8806700dc6ce4031800e005400e804d000600c471c8e431c7a38bc47284c100a6202471d4031800e005400e81bd009a00c477a8ee701e63a52018c007002a00740de84e68007001c00a80030839001e00389ff0792001c3094001800200fa017c00106f500b60008a5e8057000402240278002100a012c0010359008e00082e4802f0004195401180022242007c0011531002e00081aa800700040014009800204a2003c0a1000d0016374816312e1000600880730002009c23a80650b8600c406480a5039a00f2000c009002e002c007802708ea00140088fcd00ca05f40008023147e025476f4023801e002c002802708ea00447e680650b8212743e7400b8022003c01384751f7a019400590070b821274011400b801e009c00590090012005c261806b011e016c012900505021afc24c86d8801700ac013800908ea01940178059001e005c01c8dd900163b92015c011001e3ef2011c6fb1d95004601a8009002e0aec0028011010a3b42008c035002a3a92007c00f0066008a007c027002e1304002800f01560044015802d204212e4768402d802e009c260809e8023009c6e88055093e3682007c02708ea01940048017001e127448f81cf0b820a04008803712f2404a007c009004e005c03e84c100a6189423f856f00aa150c87288eb09e2113c2ef8667001e00b43b98c5718b2374c1ad82bf01120354074400f804e005c02990e511d6003c1ea802c801f009c23a8065002e01f426080530c4a11fc2b780550a86439447584f1089e199c62b8c5906b601a46e7800f0b1a363c03a8d98805b009c23a8065000a00240168dcd093a247c0e785c105020044811402d800a0392011c0231f7e005c01b80268047005c4bc8026800b01040218787005a0ebc02180410046005c01384c1001211d401886211f8a00142dc83c905b611ac27080471f7e0e244138b4e808f005c01680270082010c310804b1f8900160218041004e00b41d780230c423f1400b84c10b8e0014220880910a500160208027005a005c0218475000a10ac51688f31f9644d453d402d8082010c7de802d023e3dc2021c043006a00cc00480170576005401881991d4a3b2c0dd85bb133e368471b8847012100ce00480170576010c0cd819900a606e410c8017004e130400482bb000243942ef83b511ee19d407483d3084e053c03b80ed0066026c0248d988087414c03840358012005c15d8015006a0072020c02708ea0004045400980be0104013803100863f742dd80571f02011c7da8017149a00346df86dd0ac60f8404884350012179c34f8fe880bf00c402b8f81008e010c7ee800d1b7e0244031896a8087014c00b8027098200c402b8f81008e3ed402680431fd5010602080311fc5015e02380150145011e020802708ea00c4000806503a23f8a020c041004e11d400b80311f6a019402c802f0c4236fc7f48fe500a6130c87287731fba170c05680a5056a0bcc0468081024d010600b80270082130423a801501a200c47f58053008718944048110808300c47ee8015006202cc0188fdd002a005c018801d037a01c404190531fd2048c4708e6a804f01e40208027002a00841aa80e68083009c00a80790042039c0138017057600d4013804d002e01040378ed88083009c00a8079018a2532013c079005a01ec049806d00be02a4018805700160164053803100ae005c6e982bf004e0224021862305020c14186810b008e01046cd40a78062029a054c05f00f200b403d806d018a02a4055c03100b2015a008c0170002131c3978973002102a60058db6814f00bc02b40a5800206a202fc07900be031474b405f80da00040188079005a01ec02b81d1012602a40538efd0062015c00b80a5057e017a053c079005a01ec049806d015200c402b8017014e0afc76c805f808e0a0402f40a9806201e4016807b00da015c0498017061a04bc05280a78062015c3108059005e3bfc6d6885307aa0bbc87287f907663bc472084270219029600081d1005e3bea036c079005a008403680e6812701e4016807b0126028e0188fb4812700c402b8059006214ea03dc021006201ec75e8fb71f0600c402c82a080f70314010801701263abc74c8ea70c4200bc7708ee504d2023c03d8ee6812700847de802101ce016437d407b8502011a037c30d00dd01e603d80790f6e00c41358017057600d4767407b80f63e3a044c08f002d01ee03c80151f8101e60328079005f000411e802f031e225c11e85c1091101e603c900100ca016480e807b002e) (q (ReplayFast.packedGroup 4 0x60098007003e000400a898b003900060008ebb000e027474340018042005c0038015003a013400780011dfa3bec027805100e243dc8659053001a36a40018e9b10fa08643c18e8c8007145c5128969000a3b7c18284270032107c2d8800a8003001c00a801d0042003c000800d0012000c02890cb0022077c00d8e9d1d06025c74c401b807615440338a231dc9004600d80111b2a36b42598d9c80373a7471884b31d050046038906100a2432c01d84b70dba040a001c007009a01c4829800d1e0636bc74a82c32166000c7214009800e005400e804d001e01c4829812d0c7221f4193821900221e0c0048e948023003c76b400984860864003802100e2414c02882972196013c87b800103221ba43c1842707f244341e3850f001216041be823103be3a242a88e91005219a423c400f8cba002c18288ef0756008400b8007002a0074026800f1dfa3a6c28b804f001a1e4c74681130035003e003865d00160c5c18f88ef0756008400a801d009a1c44038800d20a60044159800f056a42cc71b81df0e4e00cc6d140118b720b243678010803f007c01188e500430004767401f80023b3c0038023002e007c0108015039500860038015003a008c02890cb10f623e200fc04f0c5e144c19a8edf005a38fa000c025003e00040108017000e) (ReplayFast.packedGroup 0 0x8061000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37153 : (runProg 6 (evenMask 217) (s37153,get4 s37153 0) p37153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h55 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37153 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R (R Z7734 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u85 Z1124 85),Z5161,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1927,Z5830,Z1927,Z1927⟩,⟨Z2742,Z6957,Z2742,Z2742⟩⟩,⟨⟨Z331,Z3872,Z331,Z331⟩,⟨Z1307,Z5369,Z1307,Z1307⟩,⟨Z2110,Z6092,Z2110,Z2110⟩,⟨Z2991,Z7166,Z2991,Z2991⟩⟩,⟨⟨(R Z617 u74 74),Z4880,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z5582,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z6368,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3153 u117 117),(R Z7286 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u2 Z897 2),Z4979,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1608 96),Z5714,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),Z6680,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3424,(R (R Z7512 u34 34) u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3733,(R (R Z7756 u34 34) u98 98),(R Z139 u75 75)⟩,⟨(R Z1169 u21 21),Z5202,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1974,Z5853,Z1974,Z1974⟩,⟨(R u55 Z2789 55),Z7011,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z356,Z4204,Z356,Z356⟩,⟨Z1340,Z5405,Z1340,Z1340⟩,⟨(R Z2158 u34 34),Z6168,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3030,(R Z7202 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z656,Z4917,Z656,Z656⟩,⟨Z1505,Z5632,Z1505,Z1505⟩,⟨Z2329,Z6444,Z2329,Z2329⟩,⟨Z3206,(R Z7344 u75 75),Z3206,Z3206⟩⟩,⟨⟨Z969,Z4999,Z969,Z969⟩,⟨(R u96 Z1654 96),Z5744,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,Z7536,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z187,Z3794,Z7810,Z187⟩,⟨(R u32 Z1221 32),Z5283,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u119 119),Z5870,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2844 55),(R Z7051 u74 74),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z405,Z4512,Z405,Z405⟩,⟨Z1379,Z5499,Z1379,Z1379⟩,⟨Z2204,(R Z6232 u74 74),Z2204,Z2204⟩,⟨Z3054,(R Z7241 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z697,Z4936,Z697,Z697⟩,⟨(R u32 Z1533 32),Z5657,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,(R (R Z6540 u34 34) u98 98),Z2348,Z2348⟩,⟨(R Z3261 u119 119),(R Z7371 u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z998,Z5019,Z998,Z998⟩,⟨Z1800,Z5775,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6830,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3530,(R (R Z7590 u34 34) u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z293,Z3852,Z293,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5332,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6008,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),Z7088,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z522,Z4732,Z522,Z522⟩,⟨Z1413,Z5551,Z1413,Z1413⟩,⟨(R Z2239 u75 75),Z6300,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3109,(R Z7260 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z766,Z4956,Z766,Z766⟩,⟨(R u32 Z1576 32),Z5687,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6600,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3331,(R (R Z7448 u34 34) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z1036,Z5047,Z1036,Z1036⟩,⟨Z1854,Z5807,Z1854,Z1854⟩,⟨Z2672,(R (R Z6901 u74 74) u75 75),Z2672,Z2672⟩,⟨Z3615,(R (R Z7690 u34 34) u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3677,(R (R Z7740 u34 34) u98 98),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u85 Z1128 85),Z5176,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1948,Z5834,Z1948,Z1948⟩,⟨Z2754,Z6966,Z2754,Z2754⟩⟩,⟨⟨Z336,Z3876,Z336,Z336⟩,⟨Z1315,Z5376,Z1315,Z1315⟩,⟨Z2121,Z6112,Z2121,Z2121⟩,⟨(R Z2997 u114 114),(R (R Z7179 u74 74) u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z628,Z4900,Z628,Z628⟩,⟨Z1476,Z5586,Z1476,Z1476⟩,⟨(R u112 Z2285 112),Z6392,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z7309 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4985,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5726,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),Z6708,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3430,Z7521,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3760,(R (R Z7761 u34 34) u98 98),(R u2 Z154 2)⟩,⟨(R u85 Z1185 85),Z5234,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 Z1980 55),Z5857,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2796 55),Z7026,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z374,Z4352,Z374,Z374⟩,⟨(R Z1354 u74 74),Z5409,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2165,(R Z6180 u74 74),Z2165,Z2165⟩,⟨Z3041,(R Z7207 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R Z665 u69 69),Z4924,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1510 85),Z5636,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2335,(R (R Z6496 u34 34) u98 98),Z2335,Z2335⟩,⟨Z3211,(R Z7352 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z979,Z5004,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),(R Z6758 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,Z7541,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3821,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1236 96),Z5289,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2028 u119 119),Z5918,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2888 u119 119),(R Z7055 u75 75),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4620,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1390,Z5507,Z1390,Z1390⟩,⟨Z2212,(R Z6252 u75 75),Z2212,Z2212⟩,⟨Z3078,(R Z7247 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R Z720 u74 74),Z4941,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1547 96),Z5668,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R (R Z6552 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7381 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1015,Z5029,Z1015,Z1015⟩,⟨Z1812,Z5779,Z1812,Z1812⟩,⟨Z2645,(R (R Z6840 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3555,(R (R Z7595 u34 34) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3858,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1286,Z5337,Z1286,Z1286⟩,⟨(R u112 Z2067 112),Z6032,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z7105,Z2958,Z2958⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4780,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5560,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z6320,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3119,(R Z7265 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z774,Z4967,Z774,Z774⟩,⟨(R u32 Z1580 32),Z5695,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6620,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7453,Z3339,Z3339⟩⟩,⟨⟨Z1041,Z5055,Z1041,Z1041⟩,⟨Z1869,Z5812,Z1869,Z1869⟩,⟨(R Z2676 u114 114),(R (R (R Z6907 u34 34) u74 74) u98 98),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3619,(R (R Z7695 u34 34) u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3701,(R (R Z7745 u34 34) u98 98),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1133,Z5186,Z1133,Z1133⟩,⟨Z1958,Z5842,Z1958,Z1958⟩,⟨(R Z2759 u50 50),(R (R Z6993 u34 34) u98 98),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨Z1327,Z5389,Z1327,Z1327⟩,⟨Z2130,(R (R Z6132 u34 34) u98 98),Z2130,Z2130⟩,⟨Z3006,(R (R Z7185 u74 74) u75 75),Z3006,Z3006⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4904,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1489,Z5594,Z1489,Z1489⟩,⟨Z2303,Z6408,Z2303,Z2303⟩,⟨Z3181,(R Z7314 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z936,Z4990,Z936,Z936⟩,⟨(R u96 Z1645 96),Z5730,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),Z6726,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3443,(R (R Z7525 u34 34) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z159,Z3764,Z7775,Z159⟩,⟨(R Z1199 u119 119),Z5249,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1993 55),Z5861,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2807 55),(R Z7038 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z380,Z4444,Z380,Z380⟩,⟨(R Z1358 u74 74),Z5414,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R (R Z6194 u34 34) u74 74) u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3045,(R Z7219 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R Z670 u69 69),Z4928,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1519,Z5644,Z1519,Z1519⟩,⟨Z2340,Z6512,Z2340,Z2340⟩,⟨(R u55 Z3228 55),(R (R (R Z7356 u34 34) u75 75) u98 98),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z984 u81 81),Z5011,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1770,Z5757,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R (R Z6769 u34 34) u75 75) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z7550,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3825,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u96 Z1244 96),Z5305,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z5960,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z7069,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u2 Z473 2),Z4664,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1401,Z5524,Z1401,Z1401⟩,⟨Z2223,(R Z6268 u75 75),Z2223,Z2223⟩,⟨Z3088,(R (R (R Z7251 u34 34) u74 74) u98 98),Z3088,Z3088⟩⟩,⟨⟨Z735,Z4945,Z735,Z735⟩,⟨(R u96 Z1557 96),Z5676,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R (R Z6568 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7404,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1019,Z5033,Z1019,Z1019⟩,⟨Z1817,Z5787,Z1817,Z1817⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6845 u34 34) u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3564,Z7607,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z308,Z3862,Z308,Z308⟩,⟨Z1293,Z5353,Z1293,Z1293⟩,⟨(R u112 Z2074 112),Z6052,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7128 u34 34) u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z588,Z4843,Z588,Z588⟩,⟨(R u96 Z1440 96),Z5564,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z6340,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3126 u57 57),(R Z7270 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5700,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z6636,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3386,(R (R Z7491 u34 34) u98 98),Z3386,Z3386⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5120,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5816,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z6915 u74 74),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3647,Z7702,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3708,(R (R Z7749 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1148,Z5192,Z1148,Z1148⟩,⟨Z1970,Z5849,Z1970,Z1970⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6998 u34 34) u98 98),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R Z350 u69 69),Z4068,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1333,Z5395,Z1333,Z1333⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7193 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z648,Z4909,Z648,Z648⟩,⟨Z1499,Z5603,Z1499,Z1499⟩,⟨Z2315,Z6424,Z2315,Z2315⟩,⟨Z3191,(R (R (R Z7322 u34 34) u75 75) u98 98),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4994,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5740,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R (R Z6738 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,(R (R Z7530 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z175,Z3771,Z7781,Z175⟩,⟨(R u32 Z1215 32),Z5257,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z5865,Z2010,Z2010⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7044 u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z392,Z4464,Z392,Z392⟩,⟨Z1363,Z5476,Z1363,Z1363⟩,⟨Z2193,(R Z6212 u74 74),Z2193,Z2193⟩,⟨Z3049,(R Z7226 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z692,Z4932,Z692,Z692⟩,⟨(R u32 Z1523 32),Z5648,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,Z6532,Z2344,Z2344⟩,⟨Z3253,(R (R (R Z7361 u34 34) u75 75) u98 98),Z3253,Z3253⟩⟩,⟨⟨Z989,Z5015,Z989,Z989⟩,⟨Z1796,Z5765,Z1796,Z1796⟩,⟨(R u113 Z2603 113),(R (R Z6796 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3510,Z7580,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1255,Z5309,Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R (R Z5991 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),Z7082,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z478,Z4708,Z478,Z478⟩,⟨(R Z1409 u75 75),Z5543,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2232,(R Z6284 u75 75),Z2232,Z2232⟩,⟨Z3104,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3104,Z3104⟩⟩,⟨⟨Z743,Z4949,Z743,Z743⟩,⟨(R u96 Z1561 96),Z5683,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),Z6584,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,(R (R Z7434 u34 34) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z1027,Z5040,Z1027,Z1027⟩,⟨(R Z1844 u34 34),Z5800,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2659,Z6854,Z2659,Z2659⟩,⟨Z3591,Z7616,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3867,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1302 u81 81),Z5360,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6068,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,(R (R Z7135 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4865,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1450 96),Z5573,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),Z6360,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,(R Z7280 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4975,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5705,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6656,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,Z7496,Z3394,Z3394⟩⟩,⟨⟨(R Z1116 u21 21),Z5137,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5826,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6946,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3660,Z7720,Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R (R Z7735 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u85 Z1125 85),Z5163,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1932,Z5831,Z1932,Z1932⟩,⟨Z2748,(R (R Z6961 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨Z1311,Z5370,Z1311,Z1311⟩,⟨Z2113,Z6096,Z2113,Z2113⟩,⟨(R Z2993 u114 114),(R (R Z7173 u74 74) u75 75),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z618,Z4882,Z618,Z618⟩,⟨(R u96 Z1458 96),Z5583,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z6372,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3155 u117 117),(R Z7292 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4981,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1624,Z5720,Z1624,Z1624⟩,⟨(R u112 Z2431 112),Z6684,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3425,Z7513,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R Z7757 u34 34) u98 98),Z141⟩,⟨(R u85 Z1175 85),Z5225,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1975 u98 98),Z5854,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u55 Z2790 55),Z7015,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z359,Z4236,Z359,Z359⟩,⟨Z1342,Z5406,Z1342,Z1342⟩,⟨Z2159,(R (R Z6172 u74 74) u75 75),Z2159,Z2159⟩,⟨Z3031,(R Z7204 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z657,Z4921,Z657,Z657⟩,⟨(R u85 Z1506 85),Z5633,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2330,Z6448,Z2330,Z2330⟩,⟨Z3207,(R Z7345 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z970,Z5000,Z970,Z970⟩,⟨(R u96 Z1656 96),Z5745,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),(R Z6755 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3462,Z7537,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3810,Z7811,(R Z188 u66 66)⟩,⟨(R u96 Z1229 96),Z5284,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z5871,Z2025,Z2025⟩,⟨Z2866,(R Z7052 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z449 65),Z4536,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨Z2205,(R Z6236 u75 75),Z2205,Z2205⟩,⟨Z3061,(R Z7242 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z705,Z4938,Z705,Z705⟩,⟨(R u32 Z1534 32),Z5658,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R (R Z6544 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),(R Z7374 u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z999,Z5020,Z999,Z999⟩,⟨Z1808,Z5776,Z1808,Z1808⟩,⟨(R u113 Z2617 113),Z6831,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3533,(R (R Z7591 u34 34) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3854,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1281,Z5334,Z1281,Z1281⟩,⟨(R u112 Z2061 112),Z6012,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),Z7093,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4768,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5554,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u75 75),Z6308,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3113,(R Z7262 u74 74),Z3113,Z3113⟩⟩,⟨⟨(R Z771 u75 75),Z4958,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1577 32),Z5692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z6604,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,(R (R Z7450 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z1037,Z5049,Z1037,Z1037⟩,⟨Z1864,Z5809,Z1864,Z1864⟩,⟨Z2673,(R Z6903 u74 74),Z2673,Z2673⟩,⟨Z3616,(R (R Z7691 u34 34) u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3694,(R (R Z7741 u34 34) u98 98),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u85 Z1129 85),Z5179,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1950 u34 34),Z5835,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2755 u50 50),Z6970,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨Z2122,Z6116,Z2122,Z2122⟩,⟨(R Z2998 u114 114),(R (R Z7181 u74 74) u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z634,Z4901,Z634,Z634⟩,⟨Z1478,Z5589,Z1478,Z1478⟩,⟨(R u112 Z2286 112),Z6396,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,(R (R (R Z7310 u34 34) u75 75) u98 98),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4986,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z5727,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),Z6712,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,(R (R Z7522 u34 34) u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3761,(R (R Z7762 u34 34) u98 98),(R u2 Z156 2)⟩,⟨(R u85 Z1186 85),Z5235,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 Z1989 55),Z5858,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2797 55),Z7029,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z377,Z4404,Z377,Z377⟩,⟨Z1355,Z5411,Z1355,Z1355⟩,⟨Z2168,(R Z6182 u74 74),Z2168,Z2168⟩,⟨Z3042,(R Z7213 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R Z666 u69 69),Z4925,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1511,Z5637,Z1511,Z1511⟩,⟨Z2336,Z6500,Z2336,Z2336⟩,⟨(R u55 Z3222 55),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z980,Z5006,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5749,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2484 112),(R Z6759 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3498,Z7543,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3822,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1238 96),Z5291,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2029 u119 119),Z5946,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2890 u119 119),(R Z7057 u75 75),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u2 Z470 2),Z4628,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1395,Z5508,Z1395,Z1395⟩,⟨Z2214,(R (R (R Z6256 u34 34) u75 75) u98 98),Z2214,Z2214⟩,⟨Z3080,(R (R (R Z7248 u34 34) u74 74) u98 98),Z3080,Z3080⟩⟩,⟨⟨Z721,Z4942,Z721,Z721⟩,⟨(R u96 Z1548 96),Z5669,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R (R Z6560 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7397 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1016,Z5030,Z1016,Z1016⟩,⟨Z1813,Z5783,Z1813,Z1813⟩,⟨Z2646,(R (R Z6841 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3559,(R (R Z7596 u34 34) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3859,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1287,Z5338,Z1287,Z1287⟩,⟨(R u112 Z2070 112),(R Z6036 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R (R Z7118 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4793,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5561,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z6324,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3120,(R Z7266 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R Z775 u75 75),Z4968,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1581 32),Z5696,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6624,Z2401,Z2401⟩,⟨Z3341,Z7454,Z3341,Z3341⟩⟩,⟨⟨(R u85 Z1070 85),Z5056,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1870 u98 98),Z5813,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2677 u114 114),(R Z6908 u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3620,(R (R Z7696 u34 34) u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3703,(R (R Z7746 u34 34) u98 98),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1138,Z5188,Z1138,Z1138⟩,⟨Z1959,Z5843,Z1959,Z1959⟩,⟨Z2774,(R (R Z6994 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨(R Z347 u69 69),Z3885,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1328,Z5391,Z1328,Z1328⟩,⟨Z2133,Z6136,Z2133,Z2133⟩,⟨Z3009,(R (R Z7186 u74 74) u75 75),Z3009,Z3009⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4905,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1490 u21 21),Z5595,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2312,(R (R Z6412 u34 34) u98 98),Z2312,Z2312⟩,⟨Z3184,(R Z7315 u75 75),Z3184,Z3184⟩⟩,⟨⟨Z941,Z4991,Z941,Z941⟩,⟨(R u96 Z1647 96),Z5731,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2463 48),Z6729,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3445,(R (R Z7526 u34 34) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3765,Z7777,Z161⟩,⟨(R u32 Z1203 32),Z5250,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1996 55),Z5862,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7039 u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z385,Z4448,Z385,Z385⟩,⟨(R Z1359 u74 74),Z5416,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R (R Z6196 u34 34) u74 74) u98 98),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3046,(R Z7220 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z671,Z4929,Z671,Z671⟩,⟨(R u32 Z1520 32),Z5645,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,Z6516,Z2341,Z2341⟩,⟨Z3234,(R (R (R Z7357 u34 34) u75 75) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R Z985 u81 81),Z5012,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5760,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R Z6773 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7560,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z261,Z3827,Z261,Z261⟩,⟨(R u96 Z1245 96),Z5306,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z5964 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z7071,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u2 Z474 2),Z4676,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1404,Z5526,Z1404,Z1404⟩,⟨Z2226,(R Z6270 u75 75),Z2226,Z2226⟩,⟨Z3092,(R (R (R Z7252 u34 34) u74 74) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z739,Z4946,Z739,Z739⟩,⟨(R u96 Z1558 96),Z5677,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),Z6572,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7410,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1021,Z5034,Z1021,Z1021⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6846 u34 34) u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3566,Z7609,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z309,Z3863,Z309,Z309⟩,⟨Z1296,Z5355,Z1296,Z1296⟩,⟨(R u112 Z2076 112),Z6060,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7129 u34 34) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z4846,Z590,Z590⟩,⟨(R u96 Z1444 96),Z5565,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z6344,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3130 u57 57),(R Z7271 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4972,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5702,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z6644,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3388,Z7492,Z3388,Z3388⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5122,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5823,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2686 49),(R Z6916 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3649,Z7703,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3710,(R (R Z7751 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u55 Z1155 55),Z5196,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z1971 u98 98),Z5850,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6999 u34 34) u98 98),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R Z352 u69 69),Z4072,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1335,Z5396,Z1335,Z1335⟩,⟨Z2139,Z6152,Z2139,Z2139⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7196 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z650,Z4910,Z650,Z650⟩,⟨(R u85 Z1500 85),Z5606,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2318,Z6428,Z2318,Z2318⟩,⟨Z3193,(R Z7324 u75 75),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4995,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5741,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6747,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,Z7531,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z177,Z3773,Z7785,Z177⟩,⟨(R u32 Z1216 32),Z5267,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z5867,Z2014,Z2014⟩,⟨Z2840,(R Z7045 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z400,Z4468,Z400,Z400⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨Z2201,(R Z6216 u74 74),Z2201,Z2201⟩,⟨Z3050,(R (R (R Z7238 u34 34) u74 74) u98 98),Z3050,Z3050⟩⟩,⟨⟨Z693,Z4933,Z693,Z693⟩,⟨(R u32 Z1530 32),Z5649,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2345,(R (R Z6536 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3256,(R Z7363 u75 75),Z3256,Z3256⟩⟩,⟨⟨Z992,Z5016,Z992,Z992⟩,⟨Z1797,Z5766,Z1797,Z1797⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,Z7587,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z287,Z3842,Z287,Z287⟩,⟨(R (R Z1275 u9 9) u17 17),Z5310,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2048 48),(R (R Z5992 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),(R (R Z7085 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u2 Z479 2),Z4712,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R Z1410 u75 75),Z5547,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2236,(R Z6288 u75 75),Z2236,Z2236⟩,⟨Z3105,(R Z7257 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z747,Z4950,Z747,Z747⟩,⟨Z1572,Z5684,Z1572,Z1572⟩,⟨(R u112 Z2377 112),Z6592,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R (R Z7445 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z1029,Z5042,Z1029,Z1029⟩,⟨Z1850,Z5801,Z1850,Z1850⟩,⟨Z2663,Z6858,Z2663,Z2663⟩,⟨Z3595,Z7626,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3868,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1304 u81 81),Z5362,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6072,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R (R Z7136 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4875,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5574,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R (R Z6362 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,(R Z7281 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4976,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5706,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6664,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,Z7498,Z3395,Z3395⟩⟩,⟨⟨(R Z1119 u21 21),Z5143,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5827,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u49 Z2698 49),Z6948,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3663,Z7721,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3672,(R (R Z7738 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u85 Z1126 85),Z5164,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1934,Z5832,Z1934,Z1934⟩,⟨Z2749,Z6963,Z2749,Z2749⟩⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,⟨Z1313,Z5372,Z1313,Z1313⟩,⟨Z2115,(R Z6104 u74 74),Z2115,Z2115⟩,⟨(R Z2994 u114 114),(R (R Z7177 u74 74) u75 75),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z621,Z4898,Z621,Z621⟩,⟨Z1466,Z5584,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z6380,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u117 117),(R (R (R Z7297 u34 34) u75 75) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z920,Z4983,Z920,Z920⟩,⟨(R u32 Z1629 32),Z5723,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z6688,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,Z7514,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3758,(R (R Z7758 u34 34) u98 98),(R u2 Z152 2)⟩,⟨(R u85 Z1177 85),Z5227,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1976 u98 98),Z5855,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u55 Z2791 55),Z7022,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z360,Z4292,Z360,Z360⟩,⟨Z1348,Z5407,Z1348,Z1348⟩,⟨(R Z2161 u34 34),(R Z6176 u74 74),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3032,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z660,Z4922,Z660,Z660⟩,⟨(R u85 Z1507 85),Z5634,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2332,(R (R Z6493 u34 34) u98 98),Z2332,Z2332⟩,⟨Z3208,(R Z7346 u75 75),Z3208,Z3208⟩⟩,⟨⟨Z971,Z5001,Z971,Z971⟩,⟨(R u96 Z1657 96),Z5746,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R Z6756 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,Z7538,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3813,Z7817,(R Z189 u66 66)⟩,⟨(R u96 Z1232 96),Z5286,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u119 119),Z5872,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2879,(R Z7053 u75 75),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z450 65),Z4572,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨Z2208,(R Z6240 u75 75),Z2208,Z2208⟩,⟨Z3075,(R Z7243 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z706,Z4939,Z706,Z706⟩,⟨(R u32 Z1535 32),Z5659,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R (R Z6547 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R Z7375 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z1005,Z5021,Z1005,Z1005⟩,⟨Z1809,Z5777,Z1809,Z1809⟩,⟨(R Z2626 u119 119),Z6832,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3540,(R (R Z7592 u34 34) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3855,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1283,Z5335,Z1283,Z1283⟩,⟨(R u112 Z2064 112),Z6020,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2942,Z7094,Z2942,Z2942⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4774,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5557,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u75 75),(R (R Z6312 u34 34) u98 98),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3114,(R Z7263 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R Z772 u75 75),Z4960,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1578 32),Z5693,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z6608,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,(R (R Z7451 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z1039,Z5052,Z1039,Z1039⟩,⟨(R Z1865 u98 98),Z5810,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2674,(R Z6904 u74 74),Z2674,Z2674⟩,⟨Z3617,(R (R Z7692 u34 34) u98 98),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3697,(R (R Z7742 u34 34) u98 98),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u85 Z1130 85),Z5183,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1953,Z5836,Z1953,Z1953⟩,⟨(R Z2756 u50 50),(R (R Z6982 u34 34) u98 98),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨Z1317,Z5380,Z1317,Z1317⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨Z2999,(R (R Z7182 u74 74) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4902,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1485,Z5592,Z1485,Z1485⟩,⟨(R u112 Z2287 112),Z6398,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3166,(R Z7311 u75 75),Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4988,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5728,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z6720,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,(R (R Z7523 u34 34) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3762,(R (R Z7768 u34 34) u98 98),(R u2 Z157 2)⟩,⟨(R u85 Z1188 85),Z5240,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R u55 Z2801 55),Z7030,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z378,Z4424,Z378,Z378⟩,⟨(R Z1356 u74 74),Z5412,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6184 u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3043,(R (R (R Z7217 u34 34) u74 74) u98 98),Z3043,Z3043⟩⟩,⟨⟨(R Z668 u69 69),Z4926,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1512 85),Z5642,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2338,Z6504,Z2338,Z2338⟩,⟨(R u55 Z3225 55),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z981,Z5009,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2487 112),(R Z6762 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,Z7544,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5292,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z5950,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2891 u119 119),(R (R (R Z7058 u34 34) u75 75) u98 98),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z471,Z4632,Z471,Z471⟩,⟨Z1397,Z5509,Z1397,Z1397⟩,⟨Z2217,(R Z6260 u75 75),Z2217,Z2217⟩,⟨Z3081,(R (R (R Z7249 u34 34) u74 74) u98 98),Z3081,Z3081⟩⟩,⟨⟨(R Z723 u74 74),Z4943,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1549 96),Z5671,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R (R Z6563 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7401 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1017,Z5031,Z1017,Z1017⟩,⟨Z1814,Z5784,Z1814,Z1814⟩,⟨Z2647,(R (R Z6842 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3560,Z7599,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3860,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1290,Z5339,Z1290,Z1290⟩,⟨(R u112 Z2071 112),(R Z6040 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z7126,Z2962,Z2962⟩⟩,⟨⟨Z565,Z4822,Z565,Z565⟩,⟨(R u32 Z1431 32),Z5562,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z6328,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7267 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4969,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5697,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6628,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z7459,Z3384,Z3384⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5072,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1871,Z5814,Z1871,Z1871⟩,⟨(R Z2678 u114 114),(R Z6909 u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3644,Z7698,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3704,(R (R Z7747 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z1140,Z5189,Z1140,Z1140⟩,⟨Z1960,Z5845,Z1960,Z1960⟩,⟨Z2780,(R (R Z6995 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R Z348 u69 69),Z4056,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1329,Z5393,Z1329,Z1329⟩,⟨Z2134,Z6140,Z2134,Z2134⟩,⟨Z3018,(R (R Z7187 u74 74) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z645,Z4907,Z645,Z645⟩,⟨(R Z1491 u21 21),Z5596,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2313,Z6416,Z2313,Z2313⟩,⟨Z3189,(R Z7318 u75 75),Z3189,Z3189⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4992,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5738,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),(R Z6731 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3446,(R (R Z7528 u34 34) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z173,Z3767,Z7779,Z173⟩,⟨(R u32 Z1209 32),Z5252,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z5863,Z2004,Z2004⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z7042 u74 74),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z386,Z4452,Z386,Z386⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6200 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3047,(R Z7222 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z676,Z4930,Z676,Z676⟩,⟨(R u32 Z1521 32),Z5646,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2342,Z6524,Z2342,Z2342⟩,⟨Z3249,(R (R (R Z7359 u34 34) u75 75) u98 98),Z3249,Z3249⟩⟩,⟨⟨(R Z986 u81 81),Z5013,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5763,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2518 113),(R Z6774 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R (R Z7578 u34 34) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z262,Z3828,Z262,Z262⟩,⟨(R u96 Z1247 96),Z5307,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z5968 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),(R (R Z7072 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,Z4696,Z475,Z475⟩,⟨(R Z1407 u75 75),Z5529,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2227,(R Z6272 u75 75),Z2227,Z2227⟩,⟨Z3101,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z741,Z4947,Z741,Z741⟩,⟨(R u96 Z1559 96),Z5679,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z6576,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7412,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1023,Z5035,Z1023,Z1023⟩,⟨Z1828,Z5794,Z1828,Z1828⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6847 u34 34) u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3577,Z7610,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z310,Z3864,Z310,Z310⟩,⟨Z1299,Z5357,Z1299,Z1299⟩,⟨Z2083,(R (R Z6062 u34 34) u98 98),Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7130 u34 34) u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z591,Z4848,Z591,Z591⟩,⟨(R u96 Z1445 96),Z5571,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z6348,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),(R Z7277 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4973,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5703,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),Z6648,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3392,Z7493,Z3392,Z3392⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5125,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z5824,Z1899,Z1899⟩,⟨(R u49 Z2687 49),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3651,Z7710,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z7752 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u55 Z1167 55),Z5197,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z1972 u98 98),Z5851,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7000 u34 34) u98 98),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,⟨Z1337,Z5403,Z1337,Z1337⟩,⟨Z2142,Z6160,Z2142,Z2142⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7200 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z651,Z4911,Z651,Z651⟩,⟨(R u85 Z1501 85),Z5615,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2326,Z6432,Z2326,Z2326⟩,⟨Z3201,(R Z7325 u75 75),Z3201,Z3201⟩⟩,⟨⟨Z967,Z4996,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5742,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R (R Z6748 u74 74) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z185,Z3774,Z7790,Z185⟩,⟨(R u32 Z1218 32),Z5269,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z5868,Z2016,Z2016⟩,⟨(R u55 Z2841 55),(R Z7046 u74 74),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z403,Z4492,Z403,Z403⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨Z2202,(R Z6224 u74 74),Z2202,Z2202⟩,⟨Z3051,(R Z7239 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z694,Z4934,Z694,Z694⟩,⟨(R u32 Z1531 32),Z5651,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2346,(R (R Z6537 u34 34) u98 98),Z2346,Z2346⟩,⟨(R Z3258 u119 119),(R Z7367 u75 75),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z993,Z5017,Z993,Z993⟩,⟨Z1798,Z5767,Z1798,Z1798⟩,⟨(R u113 Z2605 113),(R (R Z6808 u34 34) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3514,(R (R Z7588 u34 34) u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z288,Z3847,Z288,Z288⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5312,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z5996,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2934 113),Z7086,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z518,Z4716,Z518,Z518⟩,⟨(R Z1411 u75 75),Z5548,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2237 u75 75),(R Z6292 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3107,(R Z7258 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z748,Z4951,Z748,Z748⟩,⟨(R u32 Z1573 32),Z5685,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6594,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,(R (R Z7446 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z1031,Z5044,Z1031,Z1031⟩,⟨Z1852,Z5803,Z1852,Z1852⟩,⟨Z2664,Z6862,Z2664,Z2664⟩,⟨Z3613,(R (R Z7688 u34 34) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3869,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1305 u81 81),Z5363,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6080,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z7147,Z2985,Z2985⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4877,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1452 96),Z5576,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R (R Z6363 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,(R Z7282 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z883,Z4977,Z883,Z883⟩,⟨(R u96 Z1606 96),Z5707,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z6668,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,Z7499,Z3397,Z3397⟩⟩,⟨⟨Z1121,Z5147,Z1121,Z1121⟩,⟨(R (R Z1923 u69 69) u117 117),Z5828,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2734,(R (R Z6949 u34 34) u98 98),Z2734,Z2734⟩,⟨Z3665,Z7732,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3675,(R (R Z7739 u34 34) u98 98),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u85 Z1127 85),Z5171,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1946 u34 34),Z5833,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2750,Z6964,Z2750,Z2750⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨Z1314,Z5374,Z1314,Z1314⟩,⟨Z2116,(R Z6108 u75 75),Z2116,Z2116⟩,⟨(R Z2996 u114 114),(R (R (R (R Z7178 u34 34) u74 74) u75 75) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z622,Z4899,Z622,Z622⟩,⟨Z1472,Z5585,Z1472,Z1472⟩,⟨(R u112 Z2281 112),Z6384,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u117 117),(R Z7307 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4984,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1635 32),Z5724,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2433 112),Z6704,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3428,Z7520,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3759,(R (R Z7760 u34 34) u98 98),(R u2 Z153 2)⟩,⟨Z1180,Z5231,Z1180,Z1180⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R u55 Z2795 55),Z7025,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z366,Z4296,Z366,Z366⟩,⟨Z1351,Z5408,Z1351,Z1351⟩,⟨(R Z2162 u34 34),(R Z6178 u74 74),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3035,(R Z7206 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z663,Z4923,Z663,Z663⟩,⟨(R u85 Z1509 85),Z5635,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2333,(R (R Z6495 u34 34) u98 98),Z2333,Z2333⟩,⟨Z3210,(R Z7351 u75 75),Z3210,Z3210⟩⟩,⟨⟨Z972,Z5002,Z972,Z972⟩,⟨(R u96 Z1658 96),Z5747,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),(R Z6757 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3467,Z7539,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3820,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1235 96),Z5288,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2027 u119 119),(R (R Z5914 u34 34) u98 98),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2887 u119 119),(R Z7054 u75 75),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R u65 Z452 65),Z4604,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5506,Z1388,Z1388⟩,⟨Z2209,(R Z6244 u75 75),Z2209,Z2209⟩,⟨Z3077,(R Z7246 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z718 u74 74),Z4940,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1546 96),Z5661,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R (R Z6548 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7376 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1014,Z5028,Z1014,Z1014⟩,⟨Z1810,Z5778,Z1810,Z1810⟩,⟨Z2628,(R (R Z6839 u34 34) u98 98),Z2628,Z2628⟩,⟨Z3553,(R (R Z7594 u34 34) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3856,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1284,Z5336,Z1284,Z1284⟩,⟨(R u112 Z2065 112),Z6024,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R (R Z7097 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4778,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5558,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨Z3115,(R Z7264 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R Z773 u75 75),Z4966,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1579 32),Z5694,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z6612,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,(R (R Z7452 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z1040,Z5053,Z1040,Z1040⟩,⟨(R Z1866 u98 98),Z5811,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2675 u114 114),(R Z6906 u74 74),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3618,(R (R Z7694 u34 34) u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3699,(R (R Z7743 u34 34) u98 98),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u85 Z1131 85),Z5185,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1954,Z5837,Z1954,Z1954⟩,⟨(R Z2757 u50 50),(R (R Z6992 u34 34) u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨Z1325,Z5381,Z1325,Z1325⟩,⟨Z2128,Z6128,Z2128,Z2128⟩,⟨Z3005,(R (R Z7183 u74 74) u75 75),Z3005,Z3005⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4903,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1487 u21 21),Z5593,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2295,Z6400,Z2295,Z2295⟩,⟨Z3167,(R Z7312 u75 75),Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4989,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5729,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R (R Z6721 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,(R (R Z7524 u34 34) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z158,Z3763,Z7769,Z158⟩,⟨Z1191,Z5241,Z1191,Z1191⟩,⟨(R u55 Z1991 55),Z5860,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u55 Z2802 55),(R (R Z7037 u74 74) u75 75),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z379,Z4440,Z379,Z379⟩,⟨(R Z1357 u74 74),Z5413,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2185 u74 74),(R Z6192 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3044,(R Z7218 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z669 u69 69),Z4927,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1515,Z5643,Z1515,Z1515⟩,⟨Z2339,Z6508,Z2339,Z2339⟩,⟨(R u55 Z3226 55),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z983 u81 81),Z5010,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6763 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3501,Z7545,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3824,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1242 96),Z5298,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z5956,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2892,(R Z7066 u75 75),Z2892,Z2892⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨Z1399,Z5513,Z1399,Z1399⟩,⟨Z2218,(R Z6264 u75 75),Z2218,Z2218⟩,⟨Z3087,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3087,Z3087⟩⟩,⟨⟨Z724,Z4944,Z724,Z724⟩,⟨(R u96 Z1556 96),Z5674,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R (R Z6564 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7402,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1018,Z5032,Z1018,Z1018⟩,⟨Z1815,Z5785,Z1815,Z1815⟩,⟨Z2648,(R (R Z6843 u34 34) u98 98),Z2648,Z2648⟩,⟨Z3561,Z7606,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1292,Z5350,Z1292,Z1292⟩,⟨(R u112 Z2073 112),Z6044,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z7127,Z2965,Z2965⟩⟩,⟨⟨Z567,Z4825,Z567,Z567⟩,⟨(R u32 Z1432 32),Z5563,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6332,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3125,(R Z7269 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4970,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5698,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z6632,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z7460,Z3385,Z3385⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5087,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5815,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),(R Z6910 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3645,Z7699,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3706,(R (R Z7748 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1147,Z5191,Z1147,Z1147⟩,⟨Z1966,Z5848,Z1966,Z1966⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6996 u34 34) u98 98),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R Z349 u69 69),Z4060,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1330,Z5394,Z1330,Z1330⟩,⟨Z2135,Z6144,Z2135,Z2135⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7192 u34 34) u74 74) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z647,Z4908,Z647,Z647⟩,⟨(R u85 Z1497 85),Z5597,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2314,Z6420,Z2314,Z2314⟩,⟨Z3190,(R Z7319 u75 75),Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4993,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5739,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6734,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3447,(R (R Z7529 u34 34) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z174,Z3769,Z7780,Z174⟩,⟨(R u32 Z1210 32),Z5255,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z5864,Z2007,Z2007⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z391,Z4460,Z391,Z391⟩,⟨Z1362,Z5453,Z1362,Z1362⟩,⟨Z2189,(R Z6208 u74 74),Z2189,Z2189⟩,⟨Z3048,(R Z7224 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z689,Z4931,Z689,Z689⟩,⟨(R u32 Z1522 32),Z5647,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,Z6528,Z2343,Z2343⟩,⟨Z3250,(R (R (R Z7360 u34 34) u75 75) u98 98),Z3250,Z3250⟩⟩,⟨⟨(R Z988 u81 81),Z5014,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5764,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R Z6783 u34 34) u98 98),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3509,Z7579,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z263,Z3829,Z263,Z263⟩,⟨Z1254,Z5308,Z1254,Z1254⟩,⟨(R u48 Z2044 48),(R (R Z5989 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2928 113),Z7081,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u2 Z476 2),Z4704,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1408,Z5531,Z1408,Z1408⟩,⟨Z2229,(R Z6276 u75 75),Z2229,Z2229⟩,⟨Z3103,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3103,Z3103⟩⟩,⟨⟨Z742,Z4948,Z742,Z742⟩,⟨(R u96 Z1560 96),Z5681,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z6580,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,(R (R Z7413 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z1025,Z5036,Z1025,Z1025⟩,⟨Z1843,Z5795,Z1843,Z1843⟩,⟨(R (R Z2652 u50 50) u51 51),Z6850,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3589,Z7611,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z320,Z3866,Z320,Z320⟩,⟨(R Z1301 u81 81),Z5359,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2084,(R (R Z6064 u34 34) u98 98),Z2084,Z2084⟩,⟨Z2976,(R (R Z7132 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z611,Z4860,Z611,Z611⟩,⟨(R u96 Z1446 96),Z5572,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z6352,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,(R Z7278 u74 74),Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4974,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5704,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z6652,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,Z7494,Z3393,Z3393⟩⟩,⟨⟨Z1095,Z5132,Z1095,Z1095⟩,⟨(R Z1919 u69 69),Z5825,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6936 u34 34) u98 98),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3656,Z7716,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3722,(R (R Z7753 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R u55 Z1168 55),Z5198,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z1973 u98 98),Z5852,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2786 u114 114),Z7002,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z354,Z4104,Z354,Z354⟩,⟨Z1338,Z5404,Z1338,Z1338⟩,⟨Z2146,Z6164,Z2146,Z2146⟩,⟨Z3028,(R Z7201 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z654,Z4913,Z654,Z654⟩,⟨(R u85 Z1503 85),Z5624,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2327,Z6440,Z2327,Z2327⟩,⟨Z3204,(R (R (R Z7343 u34 34) u75 75) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z968,Z4997,Z968,Z968⟩,⟨(R u96 Z1653 96),Z5743,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z6749 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,Z7534,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z186,Z3793,Z7795,Z186⟩,⟨(R u32 Z1219 32),Z5274,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z5869,Z2018,Z2018⟩,⟨(R u55 Z2843 55),(R Z7047 u74 74),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z404,Z4496,Z404,Z404⟩,⟨Z1376,Z5487,Z1376,Z1376⟩,⟨Z2203,(R Z6228 u74 74),Z2203,Z2203⟩,⟨Z3052,(R Z7240 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨(R u32 Z1532 32),Z5652,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2347,(R (R Z6539 u34 34) u98 98),Z2347,Z2347⟩,⟨Z3260,(R Z7368 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z996,Z5018,Z996,Z996⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R (R Z6829 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R (R Z7589 u34 34) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z289,Z3848,Z289,Z289⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5330,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2053,Z6004,Z2053,Z2053⟩,⟨(R u113 Z2936 113),Z7087,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z519,Z4720,Z519,Z519⟩,⟨(R Z1412 u75 75),Z5550,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2238 u75 75),Z6296,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3108,(R Z7259 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z764,Z4952,Z764,Z764⟩,⟨(R u32 Z1575 32),Z5686,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6596,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3328,(R (R Z7447 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z1035,Z5046,Z1035,Z1035⟩,⟨Z1853,Z5805,Z1853,Z1853⟩,⟨Z2671,(R (R Z6891 u34 34) u98 98),Z2671,Z2671⟩,⟨Z3614,(R (R Z7689 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3870,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1306 u81 81),Z5365,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6084,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z7151,Z2988,Z2988⟩⟩,⟨⟨(R Z616 u75 75),Z4879,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1456 96),Z5581,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R (R Z6364 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3152 u117 117),(R Z7285 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z894,Z4978,Z894,Z894⟩,⟨(R u96 Z1607 96),Z5713,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z6672,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3399,Z7500,Z3399,Z3399⟩⟩,⟨⟨(R u85 Z1122 85),Z5158,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,Z5829,Z1924,Z1924⟩,⟨Z2736,Z6950,Z2736,Z2736⟩,⟨Z3666,(R (R Z7733 u34 34) u98 98),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37153 ok37153)
