import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40249 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3162443) (lf 909804095509250060) (lf 1204363)) (node (lf 58827026571307) (lf 1117012565295038554) (lf 1107975676205776932) (lf 58827026571307)) (node (lf 1679437) (lf 8855364989270316662824) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 84671052693530) (lf 16980517069) (lf 16980517069))) (node (node (lf 96217938927759) (lf 3187075) (lf 882783596854001678) (lf 96217938927759)) (node (lf 33538661834789) (lf 7822131139562495524888) (lf 107756703334442) (lf 33538661834789)) (node (lf 16174948497) (lf 9298113871936450363438) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863540) (lf 945863682545041476) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84626873552489231146975240) (lf 963859940924637212) (lf 1071938082556952596) (lf 84626873552489231146975240)) (node (lf 11584834534455803985946) (lf 6862945485923151052828) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973385241) (lf 9371909862027747311674) (lf 5973385241) (lf 5973385241)) (node (lf 1711438235534327868) (lf 738665108095549448) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 86441664369572614550798350) (lf 819754099167117364) (lf 1071964470836232214) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 7527046288075924013086) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 88520081588236) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 8781596009781667708936) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 9002677718788222386190) (lf 40133852274697)) (node (lf 11611185293) (lf 7822104113566684741648) (lf 8560172045895129923620) (lf 11611185293)) (node (lf 114912724033677) (lf 7527082324569524437036) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 90163309215777) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849055752) (lf 734170311808974864) (lf 8781596013080202592270) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 6862999526919656341528) (lf 1107996566926999594) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9371783757939645825076) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 1157555961688080488) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064576834289691) (lf 963859941058854942) (lf 9076897043945958047764) (lf 1270064576834289691)) (node (lf 12685107373) (lf 9371720694350722990108) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278219) (lf 9298239987019668127816) (lf 51133398278219) (lf 51133398278219)) (node (lf 17114783935) (lf 8559982879317617229832) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319065) (lf 954863187500105782) (lf 1108016358136594454) (lf 1319065)) (node (lf 117111747322053) (lf 7896044219945569435678) (lf 117111747322053) (lf 117111747322053)) (node (lf 778273) (lf 88520215805966) (lf 778273) (lf 778273)) (node (lf 3326245) (lf 9002650696090946486284) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624270987) (lf 3539297) (lf 693632411296284686) (lf 13624270987)) (node (lf 130854635831471) (lf 8043492064049366286352) (lf 115454224187430) (lf 130854635831471)) (node (lf 16040730831) (lf 8043681230626878980140) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 115459526115366) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004497941) (lf 1116982327450206224) (lf 1098959680723664916) (lf 29139004497941)) (node (lf 135252682408119) (lf 7896107267041817853976) (lf 1071972167417741362) (lf 135252682408119)) (node (lf 119311307415701) (lf 7896044233139708969014) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554793) (lf 8559919828922833928200) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618172539877081226) (lf 981877088682983464) (lf 945846087204503574) (lf 8043618172539877081226)) (node (lf 8523341879) (lf 9297996768450533867548) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 9372063014101892137072) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 882780298319020040) (lf 3252619) (lf 3252619))) (node (node (lf 3691323431) (lf 918844286085726280) (lf 1098962979258679322) (lf 3691323431)) (node (lf 12101532535098593321028) (lf 8855419026968287068190) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105565) (lf 725164212334313492) (lf 2105565) (lf 2105565)) (node (lf 3457327) (lf 882782497342144524) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112711552868493) (lf 3539313) (lf 78068681326606) (lf 112711552868493)) (node (lf 11879702697) (lf 7896107262643771342864) (lf 1098986069003108390) (lf 11879702697)) (node (lf 5436465169) (lf 7822239238048180518958) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 130852689133610) (lf 2007157) (lf 2007157))) (node (node (lf 810733705035423890) (lf 981874339165716504) (lf 9002749779680795328532) (lf 810733705035423890)) (node (lf 12416639145) (lf 9372026936926361485336) (lf 9076870048736472842308) (lf 12416639145)) (node (lf 12618104422856315822102) (lf 9372026953419035902006) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17114833083) (lf 9002650693891923230728) (lf 17114833083) (lf 17114833083))) (node (node (lf 121508719730837) (lf 1116987276527599660) (lf 111055640805398) (lf 121508719730837)) (node (lf 516153) (lf 9298113862040845713436) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 88519813185544) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 909801896485994504) (lf 3522833) (lf 3522833))) (node (node (lf 89464347826477860678582280) (lf 981897979403911246) (lf 9002893898167406329882) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 7896026211044618059816) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098120) (lf 2818842646) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440961) (lf 76969169698828) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 122889) (lf 3391821) (lf 1107962482066341900) (lf 122889)) (node (lf 1342130966160048171) (lf 1135039058432458864) (lf 1044925280483098660) (lf 1342130966160048171)) (node (lf 12249052440094493458444) (lf 9298113868637915480104) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16913400012) (lf 882794047985975322) (lf 16913400012) (lf 16913400012))) (node (node (lf 783713206245908618) (lf 3416479) (lf 1098956382189010958) (lf 783713206245908618)) (node (lf 64324987412501) (lf 6715371531134182948888) (lf 130849266090026) (lf 64324987412501)) (node (lf 1522266157846528083) (lf 9150666020136072118318) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 1107993268392067105) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 1134996726765027356) (lf 945837291111596052) (lf 101715094446217)) (node (lf 1548349) (lf 7895963154052764991516) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 9371927876426256826426) (lf 14564384981) (lf 14564384981)) (node (lf 16980549821) (lf 882780298318888968) (lf 16980549821) (lf 16980549821))) (node (node (lf 855771900802187406) (lf 927840490224205876) (lf 1044946171204288534) (lf 855771900802187406)) (node (lf 1515681) (lf 7822203200455068467230) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 1157540562351046668) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 9003056017858387312648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110511187435657) (lf 3424599) (lf 78068144324622) (lf 110511187435657)) (node (lf 26941189349415) (lf 6198808649475800924176) (lf 8781559996377811468324) (lf 26941189349415)) (node (lf 13758931085) (lf 7379517379178834346028) (lf 13758931085) (lf 13758931085)) (node (lf 140203773255855) (lf 1071946882073083940) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97316510998665) (lf 774708755769425936) (lf 9003083042754686468110) (lf 97316510998665)) (node (lf 9002857885867424645268) (lf 7896017195049270280216) (lf 1108000964973576234) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 7896125296833490157620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310192311) (lf 1108019656671526945) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407060603027) (lf 1134996726899245086) (lf 84665750994966) (lf 120407060603027)) (node (lf 12685058205) (lf 7822230220953321111580) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 9298113888429124780108) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388959) (lf 738665108229881864) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29140078370853) (lf 1116992774085738550) (lf 7231862351899992031258) (lf 29140078370853)) (node (lf 14228717765) (lf 9297996769550045495326) (lf 14228717765) (lf 14228717765)) (node (lf 729169) (lf 88520215904270) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 6051198665889813790732) (lf 3457321) (lf 3457321)))) (node (node (node (lf 24740957921293) (lf 3260771) (lf 8781343811501069385742) (lf 24740957921293)) (node (lf 1450033) (lf 7600815242275805528080) (lf 135247849406502) (lf 1450033)) (node (lf 16040714443) (lf 8043699245025388494892) (lf 16040714443) (lf 16040714443)) (node (lf 132507191877809) (lf 130852689133606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243022086335823893) (lf 734173610880778264) (lf 693635709294297108) (lf 1243022086335823893)) (node (lf 1515577) (lf 9371846792941266337816) (lf 1099005860212703282) (lf 1515577)) (node (lf 134705007206549) (lf 8043681236124437119030) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775325369) (lf 5460875831733246869512) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129237069845) (lf 1144006675268616232) (lf 1107975676205760534) (lf 51129237069845)) (node (lf 12819325111) (lf 7896107269240841109532) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 88521021857818) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 1071931485487153160) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663461) (lf 981894680869027912) (lf 1044919782924959770) (lf 26940786663461)) (node (lf 14027399365) (lf 9372026940224896368670) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 882786895388745748) (lf 1777825) (lf 1777825)) (node (lf 3277107) (lf 1098955282677153804) (lf 3277107) (lf 3277107)))) (node (node (node (lf 918828891648401546) (lf 3162487) (lf 1044913185855160334) (lf 918828891648401546)) (node (lf 11879686289) (lf 9372026932528314974224) (lf 1071967769371164710) (lf 11879686289)) (node (lf 7583965257) (lf 9371765740242601426990) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 141300398063666) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519273109) (lf 1144003925751349272) (lf 882786895388786708) (lf 954862087519273109)) (node (lf 12416622745) (lf 6641539521041959993372) (lf 8781695125257353756746) (lf 12416622745)) (node (lf 14967038163) (lf 7822320309438543102010) (lf 14967038163) (lf 14967038163)) (node (lf 17114751195) (lf 6051198663690790535176) (lf 17114751195) (lf 17114751195))) (node (node (lf 8117414157133615939724) (lf 819750800632234030) (lf 134148203560982) (lf 8117414157133615939724)) (node (lf 499761) (lf 8855419025868775440412) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 1157540562082611208) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 1098953083654127624) (lf 3326229) (lf 3326229))) (node (node (lf 101716168319113) (lf 1144027565989544014) (lf 8781695098869074690074) (lf 101716168319113)) (node (lf 1663051) (lf 7600959370658021179432) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 107762944606230) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 1044912086343532556) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 319503) (lf 3359055) (lf 9076707888363561631756) (lf 319503)) (node (lf 26941055131685) (lf 1144052854756982908) (lf 909817289648783396) (lf 26941055131685)) (node (lf 114912724082829) (lf 9298122875837170237480) (lf 114912724082829) (lf 114912724082829)) (node (lf 16913105068) (lf 1044923634571608090) (lf 16913105068) (lf 16913105068))) (node (node (lf 927837191354310794) (lf 3539325) (lf 8560172033800502018062) (lf 927837191354310794)) (node (lf 93089501971846011145191444) (lf 9371702677753190219800) (lf 945863679390810154) (lf 93089501971846011145191444)) (node (lf 120410953392339) (lf 6863008549512073887796) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1157555959674814538) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878685320454280) (lf 783715955963707422) (lf 8781532965983954173972) (lf 972878685320454280)) (node (lf 8389107771) (lf 6715389547731715719196) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 8855365006862502707272) (lf 14564368585) (lf 14564368585)) (node (lf 16980353213) (lf 1071931485487022088) (lf 16980353213) (lf 16980353213))) (node (node (lf 999903581619609742) (lf 1080962877555081268) (lf 1044950569250865174) (lf 999903581619609742)) (node (lf 2105505) (lf 7896017198347805163550) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 725160913396727822) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 5682236762817187397644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 109961364504713) (lf 3490139) (lf 945833992576483342) (lf 109961364504713)) (node (lf 61026049810471) (lf 7600761199080276983824) (lf 9002956954059747770404) (lf 61026049810471)) (node (lf 52232104534031) (lf 9371765739143089799212) (lf 52232104534031) (lf 52232104534031)) (node (lf 1144046262788145326) (lf 10804871206) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7674638256168252850316) (lf 837759150552727568) (lf 81366410772500) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 7896026202248525037592) (lf 945863679390810162) (lf 30239992635415)) (node (lf 119311307530389) (lf 9371900851529957670964) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050111280234678) (lf 630578716099051528) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120407194820755) (lf 810740302842593320) (lf 1071941381091704854) (lf 120407194820755)) (node (lf 16980091037) (lf 9371765730346996776988) (lf 16980091037) (lf 16980091037)) (node (lf 14832853195) (lf 8043744303011894837332) (lf 14832853195) (lf 14832853195)) (node (lf 1056893) (lf 7453223270889304653832) (lf 1056893) (lf 1056893))) (node (node (lf 160532187676709) (lf 918836589504331834) (lf 9076536759274302636058) (lf 160532187676709)) (node (lf 1687752) (lf 7896107270340352737310) (lf 1687752) (lf 1687752)) (node (lf 106390194915959185433296928) (lf 945844441963970574) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1207006483456327693) (lf 3309929) (lf 738668407033200654) (lf 1207006483456327693)) (node (lf 7583703087) (lf 8043555114444149587984) (lf 127550328553510) (lf 7583703087)) (node (lf 14966972559) (lf 9298113870836938735660) (lf 14966972559) (lf 14966972559)) (node (lf 132506789224625) (lf 141303753916454) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516071190675) (lf 810737553325326360) (lf 738671705299648532) (lf 99516071190675)) (node (lf 8120639543) (lf 7896134288639582126104) (lf 8560199085085080240196) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 9150512902146787754038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136904835801273) (lf 639585916427550728) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127537679366701088780) (lf 837764099630121004) (lf 111055640772630) (lf 85837127537679366701088780)) (node (lf 12819292335) (lf 7822338307344378200092) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1157502079175065608) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 882780298319052808) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 1144024267454660680) (lf 945840589646479386) (lf 57727649128487)) (node (lf 15638077641) (lf 7527055300772736909352) (lf 15638077641) (lf 15638077641)) (node (lf 2900074) (lf 1098959680723755028) (lf 2900074) (lf 2900074)) (node (lf 3359031) (lf 693631311784656908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2080514063) (lf 3309943) (lf 78068681359374) (lf 2080514063)) (node (lf 16174686353) (lf 7526974227183351070744) (lf 1071972167417741350) (lf 16174686353)) (node (lf 14027448521) (lf 9371783754641110941742) (lf 14027448521) (lf 14027448521)) (node (lf 1675407238955171892) (lf 130849266090017) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 1071938082556919828) (lf 3691192343)) (node (lf 16711622809) (lf 7526983236581629083676) (lf 9003083080138081812562) (lf 16711622809)) (node (lf 1108007568621101266) (lf 7896125300132025040954) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139654890143930) (lf 7231790284410349322248) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 34636696870935) (lf 927837191689322542) (lf 115454224252950) (lf 34636696870935)) (node (lf 1056817) (lf 9298239962830412316700) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 1157555955245629448) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 8781532959386884407304) (lf 3473689) (lf 3473689))) (node (node (lf 128105521160329) (lf 1117009266760155220) (lf 90162772361252) (lf 128105521160329)) (node (lf 1486246157188972619) (lf 8855337967672552390696) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136355549880520) (lf 134151224066070) (lf 136355549880520) (lf 136355549880520)) (node (lf 3260741) (lf 76969169731596) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 2751602697) (lf 3195219) (lf 5682263785514463297550) (lf 2751602697)) (node (lf 11068316686594672459788) (lf 6420151563962208682000) (lf 1098968476816916516) (lf 11068316686594672459788)) (node (lf 14832738507) (lf 9372026945722454507560) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 1107974029354909722) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82208726765350394861289480) (lf 3441023) (lf 7748542316153569624078) (lf 82208726765350394861289480)) (node (lf 103915996881045) (lf 7822194189957278826520) (lf 1107993268392067114) (lf 103915996881045)) (node (lf 1089988771796639890) (lf 7379535397975390371892) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684415537855774774) (lf 1157555960211685458) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029859676187) (lf 900809546275553310) (lf 9002956945263654748180) (lf 50029859676187)) (node (lf 4094009373) (lf 7822194192156302082076) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 9150539933640156676168) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002892771967038) (lf 693629112224530440) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 270361) (lf 837769597188259894) (lf 1071984262045827094) (lf 270361)) (node (lf 1459212463857270853) (lf 8043600158137004769310) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 693632416597884942) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 639588116256112652) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597722763) (lf 3440993) (lf 1107963581577740302) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 6346391609265000529936) (lf 9076897052742051069988) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 8043618180232095678508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 107762944606246) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14161191059) (lf 954852740864573456) (lf 909808493555531796) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 8043618169236979400728) (lf 1044946171204288562) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 9372026952319524274228) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943288) (lf 630578717441228808) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043492070650799079562) (lf 918826693899681832) (lf 90162772344854) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 7822257242551085383708) (lf 4228341791) (lf 4228341791)) (node (lf 14967070875) (lf 9372026969911710318676) (lf 14967070875) (lf 14967070875)) (node (lf 2105597) (lf 9002749773083725561864) (lf 2105597) (lf 2105597))) (node (node (lf 98967322140834) (lf 981886984287633466) (lf 909811792090546202) (lf 98967322140834)) (node (lf 44535120437257) (lf 8043708244528061857822) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105567) (lf 1098966829294845966) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 693631310174011404) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112710479093899) (lf 3441009) (lf 7748371179367729233934) (lf 112710479093899)) (node (lf 3288670225) (lf 9371765723749927010320) (lf 909834881834975270) (lf 3288670225)) (node (lf 1712209) (lf 9371927868729675431980) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 141300398063658) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 918823944382414872) (lf 7453223277486374420500) (lf 99516339658901)) (node (lf 3825541145) (lf 9298113859841822457880) (lf 8781596042767016542276) (lf 3825541145)) (node (lf 1761367) (lf 8043744286519220420662) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 7453124191697502322696) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86322065875085) (lf 954857689941966892) (lf 134148203528214) (lf 86322065875085)) (node (lf 17114325167) (lf 8855364982673246896156) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 725164211529007112) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 1071931485487185928) (lf 3408145) (lf 3408145))) (node (node (lf 57728185999397) (lf 1117004868713644108) (lf 1107970178647736346) (lf 57728185999397)) (node (lf 15638012041) (lf 8043591156435308150824) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642313) (lf 88521021014038) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 738667308058443788) (lf 3522875) (lf 3522875)))) (node (node (node (lf 43433863553039) (lf 3449251) (lf 1044913185855193102) (lf 43433863553039)) (node (lf 168229171789875) (lf 6420178589958019465240) (lf 1108013059601661990) (lf 168229171789875)) (node (lf 16174948557) (lf 7822347324439237607470) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 141303619682354) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 900809546141335580) (lf 882786895388819476) (lf 47832447049751)) (node (lf 34638576115755) (lf 8855148809891132719132) (lf 9076897093423981297774) (lf 34638576115755)) (node (lf 8120901719) (lf 7896161328929044070458) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 8781316786604770230280) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 1080959579020197934) (lf 135247849472022) (lf 52231030431771)) (node (lf 1564849) (lf 7895963155152276619294) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 1157506477490077708) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 8781559980984648679432) (lf 3244315) (lf 3244315))) (node (node (lf 1044936279962452104) (lf 1080981569252753494) (lf 945846087204519972) (lf 1044936279962452104)) (node (lf 119860593524939) (lf 7822338313941447966760) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117024664621220008) (lf 141303753916438) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3424585) (lf 1071933684510441484) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1335435) (lf 3244363) (lf 945832893065084940) (lf 1335435)) (node (lf 58827831877675) (lf 1135026963804553306) (lf 90163309264932) (lf 58827831877675)) (node (lf 44535388921925) (lf 9298086847040151207976) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517037) (lf 88521021145114) (lf 16980517037) (lf 16980517037))) (node (node (lf 113810124972175) (lf 3219847) (lf 909805195020877838) (lf 113810124972175)) (node (lf 64325524299827) (lf 7895918115857467949080) (lf 111055640870954) (lf 64325524299827)) (node (lf 8855378520966094717072) (lf 9371900848231422787630) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1117027414004367540) (lf 1157555959272161348) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84628054252200188107210772) (lf 981874339434151964) (lf 1098959680723828756) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 7379454319987958022172) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 8855419042361449857082) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 74769341005832) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86441664369572614550765582) (lf 837768497676632116) (lf 1098986069003108374) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 8043555122140730982430) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 88520081621004) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 9002956938666584981512) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 693632409685639182) (lf 40134926016521)) (node (lf 12684992653) (lf 7895891089861657165840) (lf 8781532974780047196196) (lf 12684992653)) (node (lf 14027432077) (lf 7822230229749414133804) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735759) (lf 90168610930724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79724190736521) (lf 734172510832263184) (lf 9002956941965119864846) (lf 79724190736521)) (node (lf 1098981675520925844) (lf 7379508360984463310872) (lf 1044950569250865194) (lf 1098981675520925844)) (node (lf 46734814781461) (lf 7896107282434980642868) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 1157560359734657128) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 981874339568369694) (lf 738675003700232214) (lf 102815008792731)) (node (lf 12685107357) (lf 7822203199355556839452) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 9372026963314640552008) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114718431) (lf 8781343808202534502408) (lf 17114718431) (lf 17114718431))) (node (node (lf 1319057) (lf 963870386754863158) (lf 1108019656671526934) (lf 1319057)) (node (lf 116561924391109) (lf 8043618172535514284062) (lf 116561924391109) (lf 116561924391109)) (node (lf 761945) (lf 141296773939214) (lf 761945) (lf 761945)) (node (lf 3162407) (lf 9076437672385918910476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624369291) (lf 3162467) (lf 7231817309306648477710) (lf 13624369291)) (node (lf 130853696299150) (lf 6420223621556246741008) (lf 127550328487974) (lf 130853696299150)) (node (lf 14027448463) (lf 9371846803936382615596) (lf 14027448463) (lf 14027448463)) (node (lf 16175194289) (lf 127550328455201) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190542357) (lf 1134996725959720976) (lf 1107966880112623636) (lf 46731190542357)) (node (lf 16510288055) (lf 8043681219631762702360) (lf 1098993765584617522) (lf 16510288055)) (node (lf 134704738771093) (lf 8043618185729653817398) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775554777) (lf 8781280757807751200776) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 1044925280483049494) (lf 1286173)) (node (lf 4228243487) (lf 9371783744745506291740) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 9372081028500401651824) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 909801896485896200) (lf 3285391) (lf 3285391))) (node (node (lf 3691372583) (lf 927851485340483656) (lf 1107970178647638042) (lf 3691372583)) (node (lf 12101460473106039078920) (lf 9150566932148176764958) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810593) (lf 738678859507204116) (lf 1810593) (lf 1810593)) (node (lf 3162419) (lf 909804095509020684) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112711552966797) (lf 3178869) (lf 882783596853903374) (lf 112711552966797)) (node (lf 11879702673) (lf 8855337954478412857360) (lf 1107993268392067110) (lf 11879702673)) (node (lf 5436448841) (lf 7896026214343152943150) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 141303216980010) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848893111279762) (lf 1080953530968047640) (lf 9076536755975767752724) (lf 954848893111279762)) (node (lf 12416639129) (lf 6198817663272125448220) (lf 8781596046065551425610) (lf 12416639129)) (node (lf 14564384979) (lf 9298276005921082507318) (lf 14564384979) (lf 14564384979)) (node (lf 16980533467) (lf 9076437670186895654920) (lf 16980533467) (lf 16980533467))) (node (node (lf 121508719730829) (lf 1135001675037114412) (lf 115454224187414) (lf 121508719730829)) (node (lf 516145) (lf 9371900838335818137628) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 882794046778015752) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 945830694041829384) (lf 3178773) (lf 3178773))) (node (node (lf 89464347826477860678565896) (lf 1080977171206242382) (lf 9076680874462378754074) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 9371765736944066543656) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098088) (lf 10804871190) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473729) (lf 882782497342275596) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 188425) (lf 3440973) (lf 8781532961585907662860) (lf 188425)) (node (lf 1342130966965354539) (lf 1144046257687216240) (lf 1071946878649974820) (lf 1342130966965354539)) (node (lf 12249052440094493409292) (lf 9371900844932887904296) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16913399980) (lf 909815645750247450) (lf 16913399980) (lf 16913399980))) (node (node (lf 927828394321764490) (lf 3441021) (lf 1107963581577969678) (lf 927828394321764490)) (node (lf 64325255864357) (lf 6862945483724127797272) (lf 134148203626538) (lf 64325255864357)) (node (lf 185823237144659) (lf 9298239972726016966702) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 1157560357318737988) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119307280490633) (lf 1144003926019784732) (lf 1044916484390141972) (lf 119307280490633)) (node (lf 4094124085) (lf 8043537106642709839900) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 9372026955618059157562) (lf 14564384969) (lf 14564384969)) (node (lf 2072797) (lf 909801896485765128) (lf 2072797) (lf 2072797))) (node (node (lf 999887088878043278) (lf 954862087988478004) (lf 1071967769371164694) (lf 999887088878043278)) (node (lf 2105529) (lf 8043564129339985739806) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1157555955514064908) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 9076842994153359736840) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261177481) (lf 3539287) (lf 78068681195534) (lf 110512261177481)) (node (lf 26941189349391) (lf 6420169578360718196752) (lf 9002920925262728740900) (lf 26941189349391)) (node (lf 14832738445) (lf 7527091331768779194412) (lf 14832738445) (lf 14832738445)) (node (lf 139654084813006) (lf 1157555957124677668) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 114908697043081) (lf 783715955024183312) (lf 9076870019049658892302) (lf 114908697043081)) (node (lf 1499191) (lf 9371756720948718764056) (lf 1071984262045827114) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 9371864822732938641460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822294) (lf 1108019657409740916) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102814874558603) (lf 1144003926154002462) (lf 909811792090447894) (lf 102814874558603)) (node (lf 16980091061) (lf 8043591149838238384156) (lf 16980091061) (lf 16980091061)) (node (lf 12765570287955624935450) (lf 8855392031758801862734) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 9445881518900173848766) (lf 738665108498317320) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1315079681447624741) (lf 1135007172595253302) (lf 7748371185964799000602) (lf 1315079681447624741)) (node (lf 14228750533) (lf 9371783745845017919518) (lf 14228750533) (lf 14228750533)) (node (lf 1056857) (lf 78073983025166) (lf 1056857) (lf 1056857)) (node (lf 3506473) (lf 666609713215078412) (lf 3506473) (lf 3506473)))) (node (node (node (lf 42333143965709) (lf 3309923) (lf 9002704740385986658318) (lf 42333143965709)) (node (lf 3288719405) (lf 7895963147455695224848) (lf 107756703334438) (lf 3288719405)) (node (lf 13893197967) (lf 9371864818334892130348) (lf 13893197967) (lf 13893197967)) (node (lf 16175145169) (lf 141303216980006) (lf 16175145169) (lf 16175145169))) (node (node (lf 1243039680132481045) (lf 756694357796782104) (lf 693635709831168020) (lf 1243039680132481045)) (node (lf 3825655861) (lf 7822338305145354944536) (lf 1108016358136594482) (lf 3825655861)) (node (lf 134704470204565) (lf 9371846809433940754486) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238745) (lf 639585915353808904) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025421) (lf 783720904101576748) (lf 2818883606) (lf 33537051025421)) (node (lf 12819325103) (lf 8043681221830785957916) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 141303619682337) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 1098953083654029320) (lf 3449251) (lf 3449251))) (node (node (lf 31338833174565) (lf 1080973872671359048) (lf 1098962979258712090) (lf 31338833174565)) (node (lf 14564270277) (lf 7822194198753371848744) (lf 14564270277) (lf 14564270277)) (node (lf 2105553) (lf 945837291111456788) (lf 2105553) (lf 2105553)) (node (lf 3309875) (lf 1107962482066112524) (lf 3309875) (lf 3309875)))) (node (node (node (lf 918828892453707914) (lf 3211639) (lf 1071934784022036494) (lf 918828892453707914)) (node (lf 16174686381) (lf 5829873772398985314328) (lf 1098989367538040870) (lf 16174686381)) (node (lf 5436416017) (lf 7600896323561772761134) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768852) (lf 141300800766002) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 2080579607) (lf 734173611149213724) (lf 909808493555662868) (lf 2080579607)) (node (lf 16711622837) (lf 6715326497336932417564) (lf 9076870052035007725642) (lf 16711622837)) (node (lf 135804653068499) (lf 7896107285733515526202) (lf 135804653068499) (lf 135804653068499)) (node (lf 17114554555) (lf 666607514191822856) (lf 17114554555) (lf 17114554555))) (node (node (lf 8117414157133615890572) (lf 837765199141748782) (lf 135247849406486) (lf 8117414157133615890572)) (node (lf 466993) (lf 9150566931048665137180) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 1044909887320236040) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 1107960283043086344) (lf 3375385) (lf 3375385))) (node (node (lf 128105521160357) (lf 963886879429279828) (lf 9003056027753991962650) (lf 128105521160357)) (node (lf 50033081294923) (lf 7822320299542938452008) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 111061479538710) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 1071933684510408716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 319511) (lf 3408207) (lf 8781596011980690964492) (lf 319511)) (node (lf 33538124898341) (lf 5756068777307456864272) (lf 945846087204618276) (lf 33538124898341)) (node (lf 121509793849541) (lf 9371909852132142661672) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 1071945232335880218) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3359103) (lf 8781532962685419290638) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 6641602569237720039448) (lf 1044942872669356074) (lf 93091568025198314593222676)) (node (lf 118211795902611) (lf 7379517383576880857140) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537923154006) (lf 1157559258209747018) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7969822190145161560200) (lf 810737553727979550) (lf 9002920916466635718676) (lf 7969822190145161560200)) (node (lf 4094074925) (lf 6862963500321660567580) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 7896161336625625464904) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 1098953083653898248) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1116991674574110772) (lf 1071972167417741334) (lf 1318945)) (node (lf 9445588753034933305504) (lf 8043591150937750011934) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 88520215674894) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 6051171644292049518604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 109962438246537) (lf 3318163) (lf 1044913185855029262) (lf 109962438246537)) (node (lf 61027123585067) (lf 7822122127965194256400) (lf 9076743930354720194596) (lf 61027123585067)) (node (lf 61028197556239) (lf 7379535393577343860780) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654017433774) (lf 8657387558) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7674638256168252850312) (lf 900809545336029200) (lf 81366679207956) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 8043600154838469885976) (lf 1071964470836232242) (lf 65424633258023)) (node (lf 121510330785989) (lf 8043744285419708792884) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 5682227753418909384712) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 819747502097350696) (lf 1098962979258581014) (lf 120409073901723)) (node (lf 1564735) (lf 7379535384781250838556) (lf 1564735) (lf 1564735)) (node (lf 14832853147) (lf 8855401042256591503444) (lf 14832853147) (lf 14832853147)) (node (lf 1056889) (lf 7748371176069194350600) (lf 1056889) (lf 1056889))) (node (node (lf 99517413531813) (lf 927843788759089210) (lf 84665214222362) (lf 99517413531813)) (node (lf 1753288) (lf 8043681222930297585694) (lf 1753288) (lf 1753288)) (node (lf 1827037) (lf 1157540562485264398) (lf 1827037) (lf 1827037)) (node (lf 3260715) (lf 8781316788803793485836) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1207006484530069517) (lf 3285391) (lf 738668407570071566) (lf 1207006484530069517)) (node (lf 3288703017) (lf 7379481334988652527632) (lf 130849266090022) (lf 3288703017)) (node (lf 16040714383) (lf 9371900847131911159852) (lf 16040714383) (lf 16040714383)) (node (lf 9445818464106941382832) (lf 10804936746) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117108257235091) (lf 819744752580083736) (lf 738671705568083988) (lf 117108257235091)) (node (lf 3825639465) (lf 8855364980474223640600) (lf 8781560013969997512772) (lf 3825639465)) (node (lf 9002984002601856041108) (lf 8855392018564662329398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812360920) (lf 639585916695986184) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280084) (lf 900814494413422636) (lf 115454224154646) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 8043699236229295472668) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 725157614459142152) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 909801896485928968) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241161) (lf 954875282128011340) (lf 1044919782925025306) (lf 57727112241161)) (node (lf 14027399305) (lf 7600842277067709333544) (lf 14027399305) (lf 14027399305)) (node (lf 1990819) (lf 1098966829697499156) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 7231817308207136849932) (lf 3359035) (lf 3359035)))) (node (node (node (lf 3154255887) (lf 3375481) (lf 882783596853936142) (lf 3154255887)) (node (lf 8855234388183685070992) (lf 7822122132363240767512) (lf 1098993765584617510) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 7600959373956556062766) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 130850541649970) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 47832447000599) (lf 810737553593761820) (lf 1098959680723795988) (lf 47832447000599)) (node (lf 9150418326558640242840) (lf 7600770212876601507868) (lf 9076897078030818508882) (lf 9150418326558640242840)) (node (lf 1777753) (lf 8043699252721969889338) (lf 1777753) (lf 1777753)) (node (lf 139654889947322) (lf 7453151213295266594824) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 52228882915351) (lf 954858789453594670) (lf 127550328553494) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 9372026939125384740892) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1098966828892192776) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 9002893888271801679880) (lf 3490073) (lf 3490073))) (node (node (lf 828759099802157192) (lf 1135023665269669972) (lf 90163309232164) (lf 828759099802157192)) (node (lf 120410416455883) (lf 9298059825442386935848) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880488) (lf 141303619682326) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293509) (lf 909804095509184524) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 4899151881) (lf 3227987) (lf 666610812726706190) (lf 4899151881)) (node (lf 11879686309) (lf 7379382255796850196496) (lf 1107975676205875236) (lf 11879686309)) (node (lf 121509793849485) (lf 9372062974519473537064) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 1157560354500165658) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907356971112272592904) (lf 3473791) (lf 8781559984283183562766) (lf 82209907356971112272592904)) (node (lf 134702859460757) (lf 7895981166252251250712) (lf 945866977925742634) (lf 134702859460757)) (node (lf 1089990970819895442) (lf 7822257255745224917044) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672243) (lf 1098993765584617505) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50031738724379) (lf 918823944785068062) (lf 8781695095570539806740) (lf 50031738724379)) (node (lf 8389107757) (lf 7895981168451274506268) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 9298113886230101524552) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 693629112761401352) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270353) (lf 900819991971561526) (lf 1099005860212703254) (lf 270353)) (node (lf 178125984563269) (lf 7379535385880762466334) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 1157509776159227918) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 7231763265011608305676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10403029131) (lf 3473761) (lf 6051225688587089690638) (lf 10403029131)) (node (lf 131403519221903) (lf 6862900443329807499280) (lf 3355787302) (lf 131403519221903)) (node (lf 12322920488879407095822) (lf 9371783753541599313964) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279995991730552880) (lf 141300398063654) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 963859940119330832) (lf 945837291111366676) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 9371783742546483036184) (lf 1071967769371164722) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 7379535399074901999670) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950812216) (lf 630578717978099720) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618172539944263826) (lf 927833893154439208) (lf 90163309215766) (lf 8043618172539944263826)) (node (lf 8523341883) (lf 8043618171436002656284) (lf 8523341883) (lf 8523341883)) (node (lf 14698569931) (lf 9298239994716249522262) (lf 14698569931) (lf 14698569931)) (node (lf 2105593) (lf 9076536749378697986056) (lf 2105593) (lf 2105593))) (node (node (lf 98967590576290) (lf 1080966176089964602) (lf 945840589646381082) (lf 98967590576290)) (node (lf 48933166948361) (lf 7896161313535881281566) (lf 48933166948361) (lf 48933166948361)) (node (lf 1826977) (lf 1098956383061966862) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 76968364261388) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552835723) (lf 3457393) (lf 8560027918612425900046) (lf 112711552835723)) (node (lf 7583703081) (lf 8043618164838932889616) (lf 945863679390810150) (lf 7583703081)) (node (lf 5436465229) (lf 9372026947921477763116) (lf 5436465229) (lf 5436465229)) (node (lf 2023667) (lf 141300800765994) (lf 2023667) (lf 2023667))) (node (node (lf 117108525703317) (lf 927831143637172248) (lf 7748371182666264117268) (lf 117108525703317)) (node (lf 8120639529) (lf 9371900836136794882072) (lf 9002956971651933814852) (lf 8120639529)) (node (lf 65427317907539) (lf 9371909859828724056118) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854496202495295672) (lf 7748272096877392019464) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230805) (lf 963864889196724268) (lf 135247849373718) (lf 121506572230805)) (node (lf 17114325151) (lf 7896161312436369653788) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 738665108095639560) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 1098953083654062088) (lf 3440913) (lf 3440913))) (node (node (lf 57727112224777) (lf 1135019267223158860) (lf 7748515301152875118618) (lf 57727112224777)) (node (lf 128107132035269) (lf 9371756729744811786280) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 90170758299670) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 8781388846397831544844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43433863667727) (lf 3473785) (lf 1071934784022069262) (lf 43433863667727)) (node (lf 168229171806259) (lf 6641539518842936737816) (lf 1099009158747635750) (lf 168229171806259)) (node (lf 14027432081) (lf 8043735274921919152174) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 135247849472033) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5838921751) (lf 918823944650850332) (lf 909808493555695636) (lf 5838921751)) (node (lf 34638576050203) (lf 9150296715071022415900) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401625) (lf 8043735281518988918842) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534524508) (lf 9002677715489687502856) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 86440483642843358226989070) (lf 1116988376039227438) (lf 909834881834975254) (lf 86440483642843358226989070)) (node (lf 1564833) (lf 8043537107742221467678) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 88520081457164) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 9002920909869565952008) (lf 3293467) (lf 3293467))) (node (node (lf 1044936280432255112) (lf 1117010366271782998) (lf 1044925280483065892) (lf 1044936280432255112)) (node (lf 113263389532298) (lf 7896125290236420390952) (lf 113263389532298) (lf 113263389532298)) (node (lf 7449960523) (lf 738678859909857306) (lf 7449960523) (lf 7449960523)) (node (lf 3457353) (lf 1098955282677317644) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1335443) (lf 3293515) (lf 1044912086343630860) (lf 1335443)) (node (lf 58827831894059) (lf 1144034163059310682) (lf 882795691481841700) (lf 58827831894059)) (node (lf 42336231399437) (lf 7896161319033439420456) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174915757) (lf 88521021210650) (lf 16174915757) (lf 16174915757))) (node (node (lf 113811198713999) (lf 3375485) (lf 945833992576712718) (lf 113811198713999)) (node (lf 29140480991253) (lf 8043492068447412797464) (lf 115454224252970) (lf 29140480991253)) (node (lf 1728595) (lf 9150548926545760272430) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 1098986069003108385) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107210760) (lf 1080953531236483100) (lf 882786895388885012) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 7600815248872875294748) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 9150566947541339553850) (lf 5973286937) (lf 5973286937)) (node (lf 2072821) (lf 74769609441288) (lf 2072821) (lf 2072821))) (node (node (lf 105014032031887) (lf 900818892459933748) (lf 1107993268392067094) (lf 105014032031887)) (node (lf 2105533) (lf 6862972508620426952734) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 882794047046451212) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 9076743914961557405704) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 738668406630432782) (lf 40134926082057)) (node (lf 846773498580074636) (lf 9297843639466133225488) (lf 9002893903664964468772) (lf 846773498580074636)) (node (lf 14832738501) (lf 7896017206044386557996) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735727) (lf 909817295487451172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015053) (lf 734173610343907344) (lf 9076743918260092289038) (lf 97316511015053)) (node (lf 1098979476296204436) (lf 7527082313574408159256) (lf 1071972167417741354) (lf 1098979476296204436)) (node (lf 64327135158293) (lf 9371846808334429126708) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 1157559260625666158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120407194837147) (lf 1080953531370700830) (lf 84664945688598) (lf 120407194837147)) (node (lf 16980091067) (lf 8043564128240474112028) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 7896161338824648720460) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114718399) (lf 9002704737087451774984) (lf 17114718399) (lf 17114718399))) (node (node (lf 1351843) (lf 981884785264377910) (lf 738675003834531866) (lf 1351843)) (node (lf 116561924391109) (lf 8855274911780210950174) (lf 116561924391109) (lf 116561924391109)) (node (lf 761937) (lf 88520215838734) (lf 761937) (lf 761937)) (node (lf 3211559) (lf 666609712141336588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 909811796654784651) (lf 3195235) (lf 7748326143371455447054) (lf 909811796654784651)) (node (lf 1071961176731410574) (lf 6862945479326081286160) (lf 130849266024486) (lf 1071961176731410574)) (node (lf 131405666967695) (lf 7822338316140471222316) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 141302814277670) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801155093) (lf 1144003925214478352) (lf 6051225691885624573972) (lf 46732801155093)) (node (lf 135252682408119) (lf 8855337958876459368472) (lf 1108000964973576242) (lf 135252682408119)) (node (lf 134705007206597) (lf 7822320307239519846454) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 9002641686692668473352) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 1116985077504344104) (lf 1071946878649925654) (lf 15944730714125)) (node (lf 8523341871) (lf 7600959364060951412764) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 88519813898248) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 945830694041731080) (lf 3318163) (lf 3318163))) (node (node (lf 1324087980348211239) (lf 954873083104755784) (lf 84665751126042) (lf 1324087980348211239)) (node (lf 12101532535098593320968) (lf 9298140884738121613342) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1777873) (lf 88520618459156) (lf 1777873) (lf 1777873)) (node (lf 3195187) (lf 945832893064855564) (lf 3195187) (lf 3195187)))) (node (node (node (lf 774704907479523466) (lf 3277173) (lf 909805195020779534) (lf 774704907479523466)) (node (lf 16174686383) (lf 8855391997673941401616) (lf 945866977925742630) (lf 16174686383)) (node (lf 7583965261) (lf 9150404811357684154414) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 141303619682346) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087250813074) (lf 1116982327987077144) (lf 81366679339028) (lf 954862087250813074)) (node (lf 16711622839) (lf 6346391615862070296604) (lf 9002956974950468698186) (lf 16711622839)) (node (lf 135804250415315) (lf 9372062982216054931510) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980533435) (lf 666607513118081032) (lf 16980533435) (lf 16980533435))) (node (node (lf 8117288054694580748428) (lf 1144008874291871788) (lf 127550328487958) (lf 8117288054694580748428)) (node (lf 1056831) (lf 8043744272225569259548) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 909815644542287880) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 1044909887320375304) (lf 3277077) (lf 3277077))) (node (node (lf 97318121808009) (lf 1117005968225271886) (lf 8781596019677272358938) (lf 97318121808009)) (node (lf 128107668906121) (lf 7379535391378320605224) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551554600) (lf 17247322134) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506497) (lf 909804095509151756) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 319497) (lf 3457357) (lf 8560199054298754662412) (lf 319497)) (node (lf 1342130966965370923) (lf 1135043456478969976) (lf 1098968476816850980) (lf 1342130966965370923)) (node (lf 114912724082885) (lf 8043744278822639026216) (lf 114912724082885) (lf 114912724082885)) (node (lf 16107798700) (lf 945844442769276954) (lf 16107798700) (lf 16107798700))) (node (node (lf 927837190414786698) (lf 3473789) (lf 7453367389375915655182) (lf 927837190414786698)) (node (lf 33538661720085) (lf 7822176175558769311768) (lf 135247849472042) (lf 33538661720085)) (node (lf 185823505580115) (lf 9372026949020989390894) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 1044946175029739594) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972865490711117960) (lf 756694358199435294) (lf 1071938082557018132) (lf 972865490711117960)) (node (lf 4094124077) (lf 9297915703657241051164) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 7822338331533634011208) (lf 16711885015) (lf 16711885015)) (node (lf 2072765) (lf 945830694041600008) (lf 2072765) (lf 2072765))) (node (node (lf 999903581619609754) (lf 963869287243235380) (lf 1098989367538040854) (lf 999903581619609754)) (node (lf 1450145) (lf 6715425577628246376478) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1098966829160628236) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 9003083039456151584776) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261243017) (lf 3359067) (lf 882783596853772302) (lf 110512261243017)) (node (lf 34637770743847) (lf 6862891436130552741904) (lf 9076707901557701165092) (lf 34637770743847)) (node (lf 8117504253868195217548) (lf 7822239236948668891180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084812974) (lf 1107975676205760545) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 6493974569610265067656) (lf 810737552788455440) (lf 693635708220522516) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 6863008534118911098904) (lf 1099009158747635754) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 9150539922645040398388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144050661371822262) (lf 5239505895649074839560) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407060603019) (lf 774711505823563816) (lf 945840589646282774) (lf 120407060603019)) (node (lf 12684992669) (lf 6863008536317934354460) (lf 12684992669) (lf 12684992669)) (node (lf 14832853203) (lf 9298239990318203011150) (lf 14832853203) (lf 14832853203)) (node (lf 2105473) (lf 738665109035188232) (lf 2105473) (lf 2105473))) (node (node (lf 160531650773029) (lf 1144014371850010678) (lf 8781388854094412939290) (lf 160531650773029)) (node (lf 14430101705) (lf 7600959365160463040542) (lf 14430101705) (lf 14430101705)) (node (lf 1056849) (lf 882794047180668942) (lf 1056849) (lf 1056849)) (node (lf 3522857) (lf 666609713483513868) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42334217707533) (lf 3342691) (lf 9076491716680959082510) (lf 42334217707533)) (node (lf 3288719401) (lf 9297915697060171284496) (lf 111055640870950) (lf 3288719401)) (node (lf 131405532717199) (lf 7896161321232462676012) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175145137) (lf 134151224066086) (lf 16175145137) (lf 16175145137))) (node (node (lf 1243039680132513813) (lf 774708756306296856) (lf 8781343814799604269076) (lf 1243039680132513813)) (node (lf 3825655849) (lf 9371864807339775852568) (lf 1108019656671526962) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 9371864823832450269238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641238713) (lf 5682236760618164142088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069837) (lf 810742501865848876) (lf 3355754518) (lf 51129237069837)) (node (lf 12819325087) (lf 8855337961075482624028) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 134151224172660) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1107960283042988040) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 1117002669690388552) (lf 1107970178647670810) (lf 22542605918217)) (node (lf 15638012101) (lf 7895981175048344272936) (lf 15638012101) (lf 15638012101)) (node (lf 1712289) (lf 1157540562887917588) (lf 1712289) (lf 1712289)) (node (lf 3326259) (lf 693631310979350540) (lf 3326259) (lf 3326259)))) (node (node (node (lf 918828892453732493) (lf 3252619) (lf 1098956382188912654) (lf 918828892453732493)) (node (lf 11879653521) (lf 6346382606463792283672) (lf 1107996566926999590) (lf 11879653521)) (node (lf 7583965201) (lf 8043618181331607306286) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768820) (lf 141301337702450) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 30238650343447) (lf 756694358065217564) (lf 945837291111497748) (lf 30238650343447)) (node (lf 12416524441) (lf 6862900449926877265948) (lf 9076897073632771997770) (lf 12416524441)) (node (lf 16577650899) (lf 8043681238323460374586) (lf 16577650899) (lf 16577650899)) (node (lf 16309248187) (lf 666607514460258312) (lf 16309248187) (lf 16309248187))) (node (node (lf 1302559) (lf 900815593925050414) (lf 107756703334422) (lf 1302559)) (node (lf 1056825) (lf 9298140883638609985564) (lf 1056825) (lf 1056825)) (node (lf 9298154428528259072156) (lf 1157552656710696968) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408153) (lf 7453367386077380771848) (lf 3408153) (lf 3408153))) (node (node (lf 128104447385737) (lf 981901277938794580) (lf 9003083049351756234778) (lf 128104447385737)) (node (lf 1486246156383649867) (lf 7896107275837910876200) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132506789159081) (lf 115459526115350) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195205) (lf 1098955282677284876) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1122313) (lf 3457359) (lf 9076897039547911536652) (lf 1122313)) (node (lf 24741897609229) (lf 5829855753602429288464) (lf 1044925280483164196) (lf 24741897609229)) (node (lf 13758980293) (lf 9371927866530652176424) (lf 13758980293) (lf 13758980293)) (node (lf 62129856929839) (lf 1098966830100152346) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9346855575561) (lf 3383707) (lf 9002893891570336563214) (lf 9346855575561)) (node (lf 101716973625493) (lf 6715389545532692463640) (lf 1071964470836232234) (lf 101716973625493)) (node (lf 120410819158163) (lf 7896026217641687826484) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684415537923153974) (lf 1157560357721391178) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 819744752982736926) (lf 8560235087493820203028) (lf 1269787)) (node (lf 4094074909) (lf 7379472334386467536924) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 8043735289215570313288) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893308969022) (lf 1107960283042856968) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 270367) (lf 1135006073083625524) (lf 1098993765584617494) (lf 270367)) (node (lf 1613893) (lf 6863008537417445982238) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 141296773808142) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 639588115450806284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 109962438312073) (lf 3375457) (lf 1071934784021905422) (lf 109962438312073)) (node (lf 61026049810447) (lf 8043483056850111528976) (lf 8781695104366632828964) (lf 61026049810447)) (node (lf 61029271330831) (lf 7527109346167288709164) (lf 61029271330831) (lf 61029271330831)) (node (lf 1974385) (lf 17247322150) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 918823943845543952) (lf 81367216078868) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 9371765728147973521432) (lf 1098986069003108402) (lf 65424633258007)) (node (lf 134705007206611) (lf 9371909858729212428340) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 6051162634893771505672) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073868947) (lf 837761900606865448) (lf 1107970178647539734) (lf 120409073868947)) (node (lf 4228341815) (lf 7527109337371195686940) (lf 4228341815) (lf 4228341815)) (node (lf 14967070931) (lf 9150548947436481200212) (lf 14967070931) (lf 14967070931)) (node (lf 1056881) (lf 8560027915313891016712) (lf 1056881) (lf 1056881))) (node (node (lf 810742502202319010) (lf 954865386523361338) (lf 84665751093274) (lf 810742502202319010)) (node (lf 1753294) (lf 8855337962174994251806) (lf 1753294) (lf 1753294)) (node (lf 1827033) (lf 1071945231530573838) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 9002677717688710758412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95117487743115) (lf 3375473) (lf 7231862345302922264590) (lf 95117487743115)) (node (lf 3288702993) (lf 7822203192758487072784) (lf 134148203626534) (lf 3288702993)) (node (lf 131406606491791) (lf 8043744281021662281772) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577896691) (lf 17247387690) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 837759151089598488) (lf 738671706104954900) (lf 99516339626131)) (node (lf 3825639449) (lf 7896161310237346398232) (lf 9002920942854914785348) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 9150539923744552026166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854497302812360888) (lf 639585917232857096) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280076) (lf 918828892922937388) (lf 127550328455190) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 9298077833243826683932) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1157506477221642248) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 945830694041763848) (lf 3326221) (lf 3326221))) (node (node (lf 26940786647049) (lf 981896879892283468) (lf 1071941381091901466) (lf 26940786647049)) (node (lf 15638143177) (lf 7379508369780556333096) (lf 15638143177) (lf 15638143177)) (node (lf 1982626) (lf 1098959681596850196) (lf 1982626) (lf 1982626)) (node (lf 3391803) (lf 7748326142271943819276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 25840603766799) (lf 3408249) (lf 909805195020812302) (lf 25840603766799)) (node (lf 32439284441139) (lf 8043483061248158040088) (lf 1108000964973576230) (lf 32439284441139)) (node (lf 14027448465) (lf 7822320302841473335342) (lf 14027448465) (lf 14027448465)) (node (lf 134706483601589) (lf 141303216980018) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691241495) (lf 819744752848519196) (lf 1107966880112754708) (lf 3691241495)) (node (lf 1531963) (lf 7895918118056491204636) (lf 9003083092232709718120) (lf 1531963)) (node (lf 5973401685) (lf 9371864826031473524794) (lf 5973401685) (lf 5973401685)) (node (lf 138554707230906) (lf 7748299118475156291592) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 34636696870927) (lf 963865988708352046) (lf 130849266090006) (lf 34636696870927)) (node (lf 1564861) (lf 6715371534432717832222) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 1157559253780561928) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 7748542312855034740744) (lf 3522841) (lf 3522841))) (node (node (lf 1044936280432255140) (lf 1144030864524427348) (lf 882795691481808932) (lf 1044936280432255140)) (node (lf 113813212455051) (lf 9371846801737359360040) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957033337000) (lf 135247849332758) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342661) (lf 945832893065019404) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 4899282953) (lf 3277139) (lf 666610813532012558) (lf 4899282953)) (node (lf 11879686285) (lf 7526956208386795044880) (lf 7453367401470543560740) (lf 11879686285)) (node (lf 13758980237) (lf 6862999537914772619308) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324271) (lf 90170758316068) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 9076707889463073259534) (lf 82209907429036952849072140)) (node (lf 134702322458773) (lf 7600842268271616311320) (lf 1044946171204288554) (lf 134702322458773)) (node (lf 1089990970954113170) (lf 7896044232040197341236) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775538359) (lf 1157559258746617938) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50031738740763) (lf 927831144039825438) (lf 9003056024455457079316) (lf 50031738740763)) (node (lf 8389107741) (lf 8043555121041219354652) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 8855401035659521736776) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114783983) (lf 7231817306008113594376) (lf 17114783983) (lf 17114783983))) (node (node (lf 1319071) (lf 918834390481076278) (lf 1108013059601661974) (lf 1319071)) (node (lf 178126521434181) (lf 7527109338470707314718) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 738678859104550926) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 7453124193896525578252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624254603) (lf 3490145) (lf 693632410490978318) (lf 13624254603)) (node (lf 131404458745999) (lf 7379409277394614468624) (lf 107756703268902) (lf 131404458745999)) (node (lf 14027448523) (lf 7822320301741961707564) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161131920359472) (lf 111061479538726) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 115459056894099) (lf 981874338628845584) (lf 1044916484389912596) (lf 115459056894099)) (node (lf 12752191671) (lf 7600959361861928157208) (lf 1098989367538040882) (lf 12752191671)) (node (lf 134704470319253) (lf 7527109351664846848054) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445145505848) (lf 7453115184498247565320) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618172539944263818) (lf 954855490918711336) (lf 882795691481792534) (lf 8043618172539944263818)) (node (lf 4228309039) (lf 8855274910680699322396) (lf 4228309039) (lf 4228309039)) (node (lf 14698569883) (lf 9372026971011221946454) (lf 14698569883) (lf 14698569883)) (node (lf 2105585) (lf 74769609572360) (lf 2105585) (lf 2105585))) (node (node (lf 30239724216359) (lf 1135009371618508858) (lf 1044919782924927002) (lf 30239724216359)) (node (lf 57729259970569) (lf 8043735266125826129950) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 88520618328084) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 76968632696844) (lf 3506477) (lf 3506477)))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 8781388847497343172622) (lf 95118293082253)) (node (lf 7583703057) (lf 7600959357463881646096) (lf 1044942872669356070) (lf 7583703057)) (node (lf 5436465225) (lf 7822230230848925761582) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 141301337702442) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136316053) (lf 954852741401444376) (lf 8560027921910960783380) (lf 117110136316053)) (node (lf 8120639513) (lf 8855401009271242670104) (lf 9076743947946906239044) (lf 8120639513)) (node (lf 65426781003799) (lf 9371927874227233570870) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114833139) (lf 8559928836122088685576) (lf 17114833139) (lf 17114833139))) (node (node (lf 121506572230797) (lf 981879287706239020) (lf 3355787286) (lf 121506572230797)) (node (lf 9371806279240076607646) (lf 8043735265026314502172) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353243) (lf 74769341095944) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 1107960283043020808) (lf 3457297) (lf 3457297))) (node (node (lf 57727649128457) (lf 1144026466477916236) (lf 8560172040397571784730) (lf 57727649128457)) (node (lf 128107668906181) (lf 6863008542915004121128) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 10804838422) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 9002749775282748817420) (lf 3375425) (lf 3375425)))) (node (node (node (lf 87420906365067) (lf 3506553) (lf 1098956382188945422) (lf 87420906365067)) (node (lf 1482805) (lf 6862900447727854010392) (lf 1108016358136594470) (lf 1482805)) (node (lf 16174948553) (lf 8855392014166615818286) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 141303753916466) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 927831143905607708) (lf 945837291111530516) (lf 1253401)) (node (lf 32439015923739) (lf 9297870667660967264284) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 9371900854828492554298) (lf 5973385289) (lf 5973385289)) (node (lf 1711438235534524476) (lf 9076464691784659927048) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 86441664234464075638292494) (lf 1135002774548742190) (lf 945863679390810134) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 6420241643651337650206) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 141296639590412) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 9076707886164538376200) (lf 3326235) (lf 3326235))) (node (node (lf 8560118009301034107016) (lf 1135024764781297750) (lf 1071946878649942052) (lf 8560118009301034107016)) (node (lf 119860459298954) (lf 8043699242826365239336) (lf 119860459298954) (lf 119860459298954)) (node (lf 7449960491) (lf 84664945745946) (lf 7449960491) (lf 7449960491)) (node (lf 3490121) (lf 1107962482066276364) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 10872832138) (lf 3342667) (lf 1098955282677383180) (lf 10872832138)) (node (lf 1342104577880981547) (lf 1117024659922944112) (lf 945846087204552740) (lf 1342104577880981547)) (node (lf 51132458688525) (lf 8043735271623384268840) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980222125) (lf 141297579343898) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198828687) (lf 3391869) (lf 1071934784022134798) (lf 113811198828687)) (node (lf 64324987412517) (lf 6420223625954293252120) (lf 127550328553514) (lf 64324987412517)) (node (lf 50033618231379) (lf 9371909855430677545006) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 1157559257807093828) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107194376) (lf 1116982328255512604) (lf 909808493555761172) (lf 84628054252200188107194376)) (node (lf 104466222637210) (lf 7822176177757792567324) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 9298140900131284402234) (lf 8120901657) (lf 8120901657)) (node (lf 16980549853) (lf 74770146312200) (lf 16980549853) (lf 16980549853))) (node (node (lf 122606218076303) (lf 918833290969448500) (lf 945866977925742614) (lf 122606218076303)) (node (lf 1515697) (lf 7379481342685233922078) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 945844441829752844) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 8781695088973470040072) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001391241) (lf 3359063) (lf 78067875889166) (lf 92919001391241)) (node (lf 1433647) (lf 5829873768000938803216) (lf 7748542328248197529636) (lf 1433647)) (node (lf 121509793800333) (lf 9371756731943835041836) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191861423) (lf 945846087204503585) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114910844559503) (lf 756694357259911184) (lf 8781695092272004923406) (lf 114910844559503)) (node (lf 1098981675319459988) (lf 7822230218754297856024) (lf 1098993765584617514) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 7822338320538517733428) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 1157560360137310318) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102814874558611) (lf 1116982328389730334) (lf 84665214124054) (lf 102814874558611)) (node (lf 12685058221) (lf 6862999529118679597084) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 8043735291414593568844) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114587327) (lf 9076491713382424199176) (lf 17114587327) (lf 17114587327))) (node (node (lf 1351717) (lf 1080963977066709046) (lf 738675004102967322) (lf 1351717)) (node (lf 13691846853) (lf 9150422816960100646942) (lf 13691846853) (lf 13691846853)) (node (lf 761889) (lf 141296773971982) (lf 761889) (lf 761889)) (node (lf 3424553) (lf 5682263784414951669772) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1155085) (lf 3228003) (lf 8559982882616152113166) (lf 1155085)) (node (lf 130854635823246) (lf 7379454313390888255504) (lf 134148203560998) (lf 130854635823246)) (node (lf 14966972619) (lf 7896125292435443646508) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074417) (lf 130849265991713) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 734172511369134104) (lf 693635709025861652) (lf 46732801187861)) (node (lf 16510337207) (lf 9298059816646293913624) (lf 1071984262045827122) (lf 16510337207)) (node (lf 121510330671253) (lf 7896107283534492270646) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 9076428662987640897544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537051025429) (lf 1134999476013858856) (lf 1098968476816801814) (lf 33537051025429)) (node (lf 8523341855) (lf 7822320292945868685340) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 88520082333708) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 1044909887320277000) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 963880282359513160) (lf 945840589646413850) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 9371927861033094037534) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 141297176592404) (lf 2105561) (lf 2105561)) (node (lf 3227955) (lf 1044912086343401484) (lf 3227955) (lf 3227955)))) (node (node (node (lf 918820095555379338) (lf 3309941) (lf 945833992576614414) (lf 918820095555379338)) (node (lf 11879686313) (lf 9298239956233342550032) (lf 1044946171204288550) (lf 11879686313)) (node (lf 5436448785) (lf 9297978763947629002798) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 141303753916458) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087519248530) (lf 1134996726496591896) (lf 81367216209940) (lf 954862087519248530)) (node (lf 12416622761) (lf 6420178592157042720796) (lf 9076743951245441122378) (lf 12416622761)) (node (lf 16577667287) (lf 9372080996614564446262) (lf 16577667287) (lf 16577667287)) (node (lf 16980336827) (lf 5682263782215928414216) (lf 16980336827) (lf 16980336827))) (node (node (lf 8117414157133615939732) (lf 810743601377476654) (lf 130849266024470) (lf 8117414157133615939732)) (node (lf 499769) (lf 8855401011470265925660) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 945844441561317384) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 1071931485487251464) (lf 3293461) (lf 3293461))) (node (node (lf 128104984289445) (lf 1135020366734786638) (lf 9002956948562189631514) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 8043618178033072422952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 10804936726) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522881) (lf 945832893064986636) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 188431) (lf 3490125) (lf 8781559983183671934988) (lf 188431)) (node (lf 1417261) (lf 1144050655733727352) (lf 882795691481907236) (lf 1417261)) (node (lf 14027432139) (lf 8855401018067335692328) (lf 14027432139) (lf 14027432139)) (node (lf 138554572898476) (lf 1157540563290570778) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 927837191354318991) (lf 3506557) (lf 7748515294555805351950) (lf 927837191354318991)) (node (lf 64324987297813) (lf 7895963151853741735960) (lf 909834881834975274) (lf 64324987297813)) (node (lf 185823505596499) (lf 9372062977818008420398) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 1157552661139882058) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454292) (lf 774708756708950046) (lf 1098959680723894292) (lf 972878685320454292)) (node (lf 4094124061) (lf 6641602571436743295004) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 7822347338732888768584) (lf 14564384921) (lf 14564384921)) (node (lf 16980549853) (lf 1044909887320145928) (lf 16980549853) (lf 16980549853))) (node (node (lf 8191210140627843104910) (lf 981883685752750132) (lf 1107996566926999574) (lf 8191210140627843104910)) (node (lf 2105521) (lf 7822230222052832739358) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 1157559254048997388) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 639588114377064460) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92369178460297) (lf 3391835) (lf 909805195020648462) (lf 92369178460297)) (node (lf 25841409253391) (lf 7379400270195359711248) (lf 8781596025174830497828) (lf 25841409253391)) (node (lf 1695823) (lf 8043600165833586163756) (lf 1695823) (lf 1695823)) (node (lf 131957436039342) (lf 2818883617) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7674566190327676371080) (lf 819744752043212816) (lf 738671705165316116) (lf 7674566190327676371080)) (node (lf 34638307680295) (lf 7822239225953552613400) (lf 909834881834975282) (lf 34638307680295)) (node (lf 102762974726248130400518164) (lf 9298113875234985246772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028513516011702) (lf 5460866824533992112136) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 120409073885339) (lf 783718705078321192) (lf 1044919782924828694) (lf 120409073885339)) (node (lf 16980091053) (lf 8043600157037493141532) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 9372026966613175435342) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 7231862342004387381256) (lf 1056895) (lf 1056895))) (node (node (lf 160532187643941) (lf 900822190994817082) (lf 9002749782979330211866) (lf 160532187643941)) (node (lf 14362984648) (lf 7822320294045380313118) (lf 14362984648) (lf 14362984648)) (node (lf 663585) (lf 909815644944941070) (lf 663585) (lf 663585)) (node (lf 3162411) (lf 666609714020384780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42334217805837) (lf 3211625) (lf 738668406764765198) (lf 42334217805837)) (node (lf 3288719377) (lf 6420241635954756255760) (lf 115454224252966) (lf 3288719377)) (node (lf 16040845519) (lf 8043735273822407524396) (lf 16040845519) (lf 16040845519)) (node (lf 16174948529) (lf 141303619682342) (lf 16174948529) (lf 16174948529))) (node (node (lf 86321931657363) (lf 783715955561054232) (lf 9002704743684521541652) (lf 86321931657363)) (node (lf 3825655833) (lf 7822347312344609701912) (lf 7748542345840383574084) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 7822347328837284118582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641107641) (lf 6051171642093026263048) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85835946946058649289785356) (lf 819749701120606252) (lf 107756703236118) (lf 85835946946058649289785356)) (node (lf 17114325179) (lf 9298059818845317169180) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 630578723279699976) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 74770146476040) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 1135017068199903304) (lf 882790193923768346) (lf 57727112241189)) (node (lf 13490495625) (lf 7379481348182792060968) (lf 13490495625) (lf 13490495625)) (node (lf 9445732885817342951584) (lf 1157555956050935828) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 693631311247785996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171471) (lf 3277175) (lf 1107963581577871374) (lf 1171471)) (node (lf 16174686377) (lf 6862891440528599253016) (lf 1044950569250865190) (lf 16174686377)) (node (lf 14027448525) (lf 8855274920576303972398) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 141302814277682) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47830836387863) (lf 774708756574732316) (lf 1044916484390043668) (lf 47830836387863)) (node (lf 16711622825) (lf 7379409283991684235292) (lf 8781695129655400267858) (lf 16711622825)) (node (lf 16577716439) (lf 9371846811632964010042) (lf 16577716439) (lf 16577716439)) (node (lf 139654890143962) (lf 666607514997129224) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 17044242358287) (lf 918829992434565166) (lf 111055640870934) (lf 17044242358287)) (node (lf 401441) (lf 9371927859933582409756) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 1071945231127920648) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 8560172030501967134728) (lf 3424537) (lf 3424537))) (node (node (lf 128104984289417) (lf 1080980469741125716) (lf 9076897047244492931098) (lf 128104984289417)) (node (lf 1486246157188956235) (lf 8043681228427855724584) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136904835670185) (lf 141303216979990) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227973) (lf 1107962482066243596) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1677860873) (lf 3162451) (lf 666610811652964366) (lf 1677860873)) (node (lf 11068316686594672508940) (lf 6346364587667236257808) (lf 1071946878650040356) (lf 11068316686594672508940)) (node (lf 112713566560397) (lf 9298239969427482083368) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 1157559254988521498) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361882121) (lf 3408255) (lf 9076680867865308987406) (lf 44531361882121)) (node (lf 134702591025301) (lf 7527046284777389129752) (lf 1098986069003108394) (lf 134702591025301)) (node (lf 133605092909203) (lf 9371765743541136310324) (lf 133605092909203) (lf 133605092909203)) (node (lf 1684412239320891446) (lf 1157552661676752978) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437673631771) (lf 837759151492251678) (lf 8781596016378737475604) (lf 32437673631771)) (node (lf 8389107765) (lf 7527046286976412385308) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 8855392028460266979400) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 693629111956094984) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270365) (lf 1144013272338382900) (lf 1108000964973576214) (lf 270365)) (node (lf 46734412161093) (lf 7379517371482252951582) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 725164211931660302) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 639588115719241740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900812294652559497) (lf 3408225) (lf 1098956382188781582) (lf 900812294652559497)) (node (lf 61026049777679) (lf 6198817656675055681552) (lf 9076843009546522525732) (lf 61026049777679)) (node (lf 12322848423588720623630) (lf 7896044227642150830124) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161132323209264) (lf 17247387686) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 882786895388655636) (lf 10403094675)) (node (lf 65424633159703) (lf 7896044216647034552344) (lf 945866977925742642) (lf 65424633159703)) (node (lf 121510330785941) (lf 9371927873127721943092) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393817) (lf 630578717172793352) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6862900449933387776138) (lf 900812295390167080) (lf 90162503909398) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 7600896313666168111132) (lf 4228341807) (lf 4228341807)) (node (lf 14967070923) (lf 9298239993616737894484) (lf 14967070923) (lf 14967070923)) (node (lf 2105599) (lf 8781388844198808289288) (lf 2105599) (lf 2105599))) (node (node (lf 94569275629730) (lf 963872585778118714) (lf 882790193923670042) (lf 94569275629730)) (node (lf 1646665) (lf 8043699237328807100446) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 1157555955648282638) (lf 1827025) (lf 1827025)) (node (lf 3326251) (lf 9076464693983683182604) (lf 3326251) (lf 3326251)))) (node (node (node (lf 95118293049483) (lf 3408241) (lf 7453223274187839537166) (lf 95118293049483)) (node (lf 7583703085) (lf 7822230214356251344912) (lf 135247849472038) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 9371909854331165917228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007283) (lf 107760797122602) (lf 2007283) (lf 2007283))) (node (node (lf 117110136283283) (lf 900809545872900120) (lf 7231862348601457147924) (lf 117110136283283)) (node (lf 8120639541) (lf 8855392002071987912728) (lf 9076707919149887209540) (lf 8120639541)) (node (lf 9003002018649834291348) (lf 9371900852629469298742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854497302812229816) (lf 7231763262812585050120) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736230924) (lf 927836092177694764) (lf 130849265991702) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 8043708243428550230044) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 88519813021704) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 1044909887320309768) (lf 3375377) (lf 3375377))) (node (node (lf 57727649128485) (lf 1080976071694614604) (lf 1098962979258777626) (lf 57727649128485)) (node (lf 14564270217) (lf 7527082322370501181480) (lf 14564270217) (lf 14564270217)) (node (lf 1908841) (lf 1157559254585868308) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 738667307521572876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 43432789811215) (lf 3424633) (lf 945833992576647182) (lf 43432789811215)) (node (lf 168228903354419) (lf 6198817661073102192664) (lf 1071984262045827110) (lf 168228903354419)) (node (lf 14027432137) (lf 8855337970971087274030) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 134148203626529) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838725143) (lf 837759151358033948) (lf 81367216242708) (lf 5838725143)) (node (lf 33539064487979) (lf 8043492070646436053020) (lf 9076870068527682142312) (lf 33539064487979)) (node (lf 5973401673) (lf 8043708259921224646714) (lf 5973401673) (lf 5973401673)) (node (lf 139654218858682) (lf 8559955857719852957704) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 52228882915343) (lf 981880387217866798) (lf 134148203626518) (lf 52228882915343)) (node (lf 1564857) (lf 6862945487022662680606) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 666609719321985036) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 8560199052099731406856) (lf 3162395) (lf 3162395))) (node (node (lf 1044931881915941000) (lf 981902377450422358) (lf 909817289648685092) (lf 1044931881915941000)) (node (lf 120410282221707) (lf 7600977385056530694184) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355079848104) (lf 135248588226582) (lf 136355079848104) (lf 136355079848104)) (node (lf 3408201) (lf 1044912086343565324) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 22541666230281) (lf 3293523) (lf 8781316789903305113614) (lf 22541666230281)) (node (lf 12684992677) (lf 7600743184681767469072) (lf 7748515306650433257508) (lf 12684992677)) (node (lf 14027432133) (lf 7379508371979579588652) (lf 14027432133) (lf 14027432133)) (node (lf 61030076637231) (lf 90170758348836) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 82209907429036952849072136) (lf 3539327) (lf 8560235084195285319694) (lf 82209907429036952849072136)) (node (lf 846777897163456660) (lf 6715425574329711493144) (lf 1098989367538040874) (lf 846777897163456660)) (node (lf 1744981) (lf 8043618184630142189620) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 1157560358258262098) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064576834273307) (lf 954852741804097566) (lf 9003083046053221351444) (lf 1270064576834273307)) (node (lf 12685107381) (lf 9297933718055750565916) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 9298122893429356281928) (lf 1794139) (lf 1794139)) (node (lf 17114783967) (lf 7748326140072920563720) (lf 17114783967) (lf 17114783967))) (node (node (lf 1319069) (lf 927841589735833654) (lf 1099009158747635734) (lf 1319069)) (node (lf 178126521466949) (lf 7600896314765679738910) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056863) (lf 738668412871671822) (lf 1056863) (lf 1056863)) (node (lf 3309861) (lf 8781289767206029213708) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403045515) (lf 3514795) (lf 693632410759413774) (lf 10403045515)) (node (lf 104465417232526) (lf 7526983229984559317008) (lf 111055640805414) (lf 104465417232526)) (node (lf 114912858300559) (lf 7896107278036934131756) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194345) (lf 141300800765990) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 1080953530431176720) (lf 1071938082556788756) (lf 1220629)) (node (lf 135252682408119) (lf 7822320290746845429784) (lf 1107996566926999602) (lf 135252682408119)) (node (lf 134704738771141) (lf 7822257256844736544822) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 7748263089678137262088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8043618171440365453450) (lf 963862690173468712) (lf 909817289648668694) (lf 8043618171440365453450)) (node (lf 4228309023) (lf 9150422815860589019164) (lf 4228309023) (lf 4228309023)) (node (lf 14698504347) (lf 9372026973210245202010) (lf 14698504347) (lf 14698504347)) (node (lf 3187075) (lf 74770146443272) (lf 3187075) (lf 3187075))) (node (node (lf 3154452519) (lf 1144016570873266234) (lf 1071941381091803162) (lf 3154452519)) (node (lf 57729796874249) (lf 8043744273325080887326) (lf 57729796874249) (lf 57729796874249)) (node (lf 1810641) (lf 141297176461332) (lf 1810641) (lf 1810641)) (node (lf 3522861) (lf 76969169567756) (lf 3522861) (lf 3522861)))) (node (node (node (lf 112710479126669) (lf 3506545) (lf 78068144455694) (lf 112710479126669)) (node (lf 11879702701) (lf 7822320286348798918672) (lf 1071964470836232230) (lf 11879702701)) (node (lf 7583965263) (lf 6863008546213539004462) (lf 7583965263) (lf 7583965263)) (node (lf 1990867) (lf 127554154201130) (lf 1990867) (lf 1990867))) (node (node (lf 117110136348821) (lf 963859940656201752) (lf 8781388850795878055956) (lf 117110136348821)) (node (lf 12416639157) (lf 9298239960631389061144) (lf 9003083072441500418116) (lf 12416639157)) (node (lf 65427317907479) (lf 9150666024534118629430) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114833115) (lf 8781289765007005958152) (lf 17114833115) (lf 17114833115))) (node (node (lf 121506572181645) (lf 1080958479508570156) (lf 107756703268886) (lf 121506572181645)) (node (lf 516157) (lf 8855392004271011168284) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 88519813152776) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 882780298319118344) (lf 3490065) (lf 3490065))) (node (node (lf 57728185999369) (lf 954876381639639118) (lf 8781532969282489057306) (lf 57728185999369)) (node (lf 119310502109321) (lf 7379517376979811090472) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 17247289366) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 76968632827916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113809185431691) (lf 3539321) (lf 1107963581577904142) (lf 113809185431691)) (node (lf 31339638579237) (lf 7600770210677578252312) (lf 1108019656671526950) (lf 31339638579237)) (node (lf 14027399313) (lf 9150539919346505515054) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863572) (lf 945863679390810145) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13745439023113) (lf 954852741669879836) (lf 1044916484390076436) (lf 13745439023113)) (node (lf 11584834534455804051482) (lf 9371657643955939688476) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901717) (lf 8043744288718243676218) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025498824769596) (lf 693629111150755848) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86441664369572614550798358) (lf 1144009973803499566) (lf 1044942872669356054) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 6862963501421172195358) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 725164211797442572) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 8560235080896750436360) (lf 3375389) (lf 3375389))) (node (node (lf 32438747504683) (lf 1144031964036055126) (lf 1098968476816818212) (lf 32438747504683)) (node (lf 119860593516682) (lf 9371864816135868874792) (lf 119860593516682) (lf 119860593516682)) (node (lf 7181262891) (lf 88521021112346) (lf 7181262891) (lf 7181262891)) (node (lf 3539273) (lf 882782497342373900) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p40249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf44d687390c16182420093d90baa1cdc39d8ce50e7a33842ec8ccb0bb62f8c2e585d70b8e0f9c0168ab50a0e0b740158a5903360054330873919ce1cb42e084db0cea133c64b80bf062e041c3b68749110e1bf226dc7370e76339428382dd0e7a3384236819b0cc2176c5f185d90e72339c396838b070a1a1c66b81b30a9e0a7c05f81070eda1dbc3b987490e961d3c411883910fa12bc25585b10d760e6c26d86990fd6220443453d98e7a1ce4304860b0e6e338439d8ce50bb2332c2ed8be30bae0e3c1c583a10d0e06cc1e781fca7af10a403353d5870a0e2c15153d387364f462e887eb279f220442153cd8b820e441c2816b016e05a29e5c557063a4f260a993c78f0e1d3c4478702a78b02ec00353c38cbe1ce439b86ef0a7a1d0a9e0c0bb277f00fc00353bd841e4c0a9ddc73d0e7218229dcc7370b26173a096c55f025a05a29dbc5eb0db54ed613381b303e52c7e9da8311061a2c7a9dacb1306362d029d9c3730d7a4ec69c587e0a75f4e240ab412b86fa16e40c741278256049c00353ad807601a29c2c5b1270a12ba094c5b126be224c41a40d58652067c06a812902cd4e8e0cf855f27454eae1a882bc975b2eb42a053a9870e0ddc11f4a7980f201dc53c53a78cae17529d2c03b000d4e8e2c385ce827b1444268413b827a000409d4c738b0e4e6c63953a18b7216ec1c9539f8cb60b029cec3a10ac210b29cdc5590ab60eaa54ec0b701c129fe53f807515394e663ef8372a6071744981820898e711c41e585ce975b197c24c4b87975a01e403b8b86975b2eb403a8c72a6ff4dfc1b95397836607f29cac1a503e54e4e15890f4a72300ec032538f8cb61aaa9c6c7511081306e397873318354e2e3a58876a71316c43c08889106d12a62a284a89b8f371c0a747b991121ee2254c57109510a4619a8290a70f067c2b4806302d112a627a84870b6212a49c2c8371112208a41ec74f107a16c2407c83f101d4e0e165869127030dcc9af937f8fba224e44a8892a6fb0fcc2a0429186160b2c13a837305221f3c44487dea6f7145c36c477990da1de29bcc5ef0db54dde1338327036608929bac1a10222171c1c953738cb617529b8c1b326df0c9c150536d864e099c1c9536b88ee39561d083e69b8f1e1c1b9874f0fc937166e28dc70725394e72a8e5307254da67188e3507254d9e1a483068f67214c3d9536587da4d8e98e820a822306840884189833a0d340c453619006206a9aec31d26b91f4e44a87d28e371cbc2bf871aa6bf1cbc38d535d8e62155c1b981570fbe4d6e4448780904f0dcc42d885d0fc5207e44a8826902322544084745903e19c43a28866a6970a740dd4845908a17426d3c231046e369a098c5b907220df4098818ca68b172c1c8838f00c202c23d1d3350f451ede217930a8e8f1d1c3db47438e861cf439b862b06fa1ce439b8385268a1d0c224837d0e721cdc2e085b9070a150432f934a900721b440147438e721cdc1c2837d0e864d1618386f2a63f1fac44087c299ab3a64752873b0e6e171c2e084cd1d0612842458cd50d16335a3d8c7b1035a1d043cd4e7d8942317a3d0c7470f4131fe2fe930e98d310041cf4743a6b61d0c2e093450a3e1cec39b85c7071e0e2c1be8241263e195c32d84cd1cfa0afc7368e751cf239547348231094231a4641868d18fd4d6e2e085b9268a15049a7c73d0e724d3a39fc73f0f2e06c29acc7b10e82206c24647afa66a1eba9abc4a126ab12349a9c39f267b4c5c40b530781ae001a3bbc145023e03343bb876391021d8a74fc145023d3a5e26c848e9b6709e49a3848c99a320cc40f48499092174262fc5d1091a2126424881d90a620723a1d3450b8216e42a0931f0cae196c37687431c1e3a7474f82b31d320df41c582bf071e334422582451b6608dc72e82fd18bd334674f82b306fa0e2c15f83b119a21ad474b83d9001a35a2668c73d0e761cdc6728cdf0c2e334270dc3cd0be11d0e2e085b90a82147c39e87390e86182420083f3082a3a1c671d307091e205c39f87eb0736333e1db83b08e8717042dc8541267a0df41c582bf1c36147c67187430fe2333c39e87390c12100420a8e8309420e7a667c51f0e7a1ce42e385c1071e0df41208c690c120fcc20a84cd1cb212846674ce38e761ce43e4881d04ee338c2464c698e761cdc2fe82310ba231a463288490d161d0c40e848e9c373a9c70d8e670bfa4d4617e932aa69f1054304534d87ee001a98fc7390e6e4c7a9a5c3070de14d26247827b268f207c41987caa68b1ce439b865f263f4c7c378533d85664cf29a1c2b326571744995827aa6834c943074ce38cce19a46714ccf999e318430d8cd2a67f0514066533d856237e299dc2b304f54ce642485d0a66f06c43e1933591021e5a999d32f26634cac2e8532f850e09e2980d30110054cb639d8739097a19fa995c8492653214c3e45327a60a082a992c4012635396e2fd85fd1cb54c8e3488c8ea6174c2c1f85321900a0fc298fc38506fa0c1a98ec7b5100b20cc402531ba6160fba98cc5fd25f54c2e98588029003200498bc8810fd54c5601c80a301194c4e01c8006a6231ec4105530f8ba24c0c106530d90da1ec2985c7412613211c2e8530789b20ed297dd2fb260b1744981c7b1260321b442347a591061e9297fcdef0462379297ec2310bfa083297dc2310419) (ReplayFast.packedGroup 6 0x211c3a488870e72350c2ab873b1a821cb42f98d7d0092316c0d98e4f1971211e39b873d032e015c39d8d410e5a172c2e385c107220e3c3b68875108e2b8428382dd020a040c00a80bf018602d469c8a690042348c6f283e71bbe135a6f2c3a12775377e33085d70d7d211e39b873d1bbe32e443a873b1a821ce42e3839107160df408787df01ba37cc69c84ff108e0b441e082c10caa19fa423c3910716171c08787df1be60df439b873b0e7a350439686bb0d120b041e088470cb24cb26efc7370e761cf46a0876d1b2a2b842e383910716043c39c87370e7a350c39d8d410cca09f402b8a0b1be61a1c9dd84cb01a604ac0034d9585ae065c28380c10205352e0cc855701824fe2685c1171a151ea642e87a890d306649f848478e6e1cec39e8d410b8e16e46fc84f127bd1dbe39d87390972196433f474386e604143f0863190f21dba249c0b7000d0b163f0837280af1cdc39e805715c2282c1c583850c62377c3a180071b2a211c151873d0e761ce439b85c70b720e2c1be82c5057a19fc1e080f31a7a124c43484f0908f1cf439d87390e6e32e46a587390e6e1cf46a1873b1a8219944234d4b8d020b1639e87370b8e16e41c5837d0caa196416284f11a95365639e87370b720e441c5837d016e06346ca4743807200ec3a18da29bbf18c439b873d00ae2b842dc839107160df403781911b2b2f2407682bd0781323639e87370c5918c66ef873d0e6e3794a018d952812323497f84530c6150266ef8de52806365439b873d071e0df4120940788a618aaa01c73d0e6e0e3c1be806f045e500a9d8d3b106e550161d084d6a803066408380a1278f1dbc43c875a9a9734f407983c08fbf1ce439b873d1a861cec6a086630cca34e406e8cb88fa308d472540cf912a1f4202bc38f07160e141be9375008e1cf439b8a0b00ae001c1c8838b0b8e043c05f87390e6e1cf46a1873b1a821cb406980d1019e34e465c868716e6153c33183171a9601669e393f880af0e441c585c7021e02fc39c87370e7a16e41be803903222f243ef8b7300b2015c30747df832a00ec02387390e6e1cf46a1873b1a821cb41c28557063a4fe43c087490fbe501462d940118320b6c1298373067e0ce41e093671a15500639b873d005a009c6918a6904aa5002a02c05b2775500e11f8c8ca8031cf439b846b032e1d642e3838b01420054010811115c1366e0cb81190aee4e240aa412b8e7a1cdc2e585c107220e3c1c2842d07ee010402183f51a7e02c40b4812b1a5e29a45b98bc900ee04646cd53ff90fa1dce41f8772a7fb094431e4e599cb23a0c1188e3aa7f7010400353bf816e4efa9fcc31d02ad4fae05c84989c9f19949f548479cf2393c1c5837d1be60af44235397871e0e2c9cb53f78f1620d29fac5b10ebb1dbc43c88388e9b1d343ae53f390aa1e2e44a878a8fd71fac41253f1820e21dc0ab53ed8f8a21ae441886aa7d3122c9a38276a7cf02d453441b9834a06e29efc68f1a7935b606f867e8bf31cf439d85f90e6e35045708c191a46177c0128d6ca7b30f841d35311873e4c069ec81ae908f0ac41e047618ea21d823a0c5d105ea211c3a0931099cf172c1c8838f005602d2672c2b3078133869e8839e9087210c2e84be38ba24c041f64b3187364f640d64a5981be0a7a43dc38b070a0a8243bc78111121db242dc74d10b5015602a800690d31cec39b86ac8ff721ec42e87fa8f5b1d443d647f783660aa23a7c03d000d136e021800687831cdc39d8ce50e7a1ce42e385c10b72182443483c109f213fc281850719b6335c6658ab50742133426780dd0d02195427843c190d21cf439c860909b61cdc39d8ce519ce1cb42e385c127ce1d3c33086630cca335c64b84cd01be0e541d08b311996155c18e83c10e92221c38043c18e6e1cf467084690fee0f023a7d3e7017e136c39b873b19ca1cf4670873919ce1cb42e58391071e21dc59881970aae0c749f2870306d60b6c16e8887111e2f8c55a87490e9e215c3c3863d02ae11a423680471996296401680b490ef4f9c05f873d0e72182430584db0e6e1cec6728ce10e5a4fa435f887510ee21f43a4874b0e9e221c42c877327da2ad40cc8107002a4f7c52c93ef84ba11b431e53ed8e721cdc673872d01b6036466b8c970a9e4fae18b8702a7d30b7416b8ab501b2325a9f3c8690e7a1ce4304860b0e6e17041c8838527ce4fa4598806302d54fa626d87370e76339439e8ce10e72339c39685c707220e2c2ab831d0e064f94443836b05b60b743a48be3156a215c089863d005a11a466553e78e6e1cec672873919ce171c2e086610cc6134466b53e5863a155c35f870327c721d49f0c889110d4f7e2e58391071e018405a53dd8e761cf42f953db8ba21cfc42153d98f3e1fce41987f290d31cdc4d688238cbe175226dc737135a136c41186590ba9208e39b873b19ca1ce4673873d19c2176c5f1838b0c164dc464b866509b64f0c72747eb90f2222a34cc7510ee9136e26d87370e7a338439d8ce50bb2332c2ed8be30e72339c39685c107220e2c1c2860b0c124dc464b8665062e1a641ca84290742335c27f854f0e06222c3a58825095e02fc063816b16611a6639b873b19ca1ce46738c970cca3a7439e8ce10bb2332c2ed8be30bae172c2e385c1099a3a1c1f38cd7094600b46eb80e901ca018c9e644db8e6e)) (q (ReplayFast.packedGroup 6 0x4ffc35f46a7911e17e641f878689bf19542ea4391879e00d2093c12716de2d0c08e8afe824f049c5d581191a110a4e22583fe812f1ce404b412d8ea21e52095c8270c79049e08d8117178d025e39b86f28127391475182b31cdd01f61e7803080af0e1402b85c107221cdc39e807d16e605a49e68a0b0e72001c093812d0de501f69dd87370e761cf46a0838f06fa0e141c5812b26ea2b8416e85070b960e4402b80b514d2024c39c8d43063a155c04b807d0cc6199469c8cb905264e7469185f90042354406b8049017e1fdc62d407d812e172c02b80930e6e1cec39e8d41071e0df41c2838b00fa04ac9ba8ae105ba141c1c880b514d2050c39c8d430e5a35d49f28d8f01fe008400f85d70092375c6918c1918b64e749cb80e8812f172c02b80930b8210b439b873b0e7a35041c7837d070a0e2c03e812b26ea2b8416e8507072202d453487391a860c742ab81970e5a171c2dc86610ede1c0c4438749106e21d435d868909e234f426e84df1b1235a404b85b082571cdc39e87391a86155c18e80150d4e34e40958ae10e76350428382dd0dfe198403e872d07160df438188870e9221d435d868905820f0415a82b71c6d1bfe39c87370e7a350c2ab831d002a1a9c69c829302562b8439d8d410a0e0b7406b80c1197202fc9ea40d7832e035a095c2930e721cdc39e8d43063a155c0cb872d0b8e0e4409542938126015c39e87370b96171c2e085b907220e2c1be8115031a2f2408c8d3f0a820a4c570810f097610b49dd46a781261ce439b873d1a860c742ab873b1a821cb42e385c10b720e441c5837d0cc613fc3e78115031a2f2408c8d3f0a82121437f888b0e96209425580bf01861a9a3e7c7370e761cf46a087391a86198c18e8557032e1cb42e38391071619d4570810f017e4f2233ac4ff032e0b7406180d7820e21dc0a9409381261cf439b86751a7e010c03e87cf0e7a1cdc50585c707220e2c1be80b70262043c5e48ae101da03bc1e08d3d01ae0b0233ac73d0e6e19d42dc85731a5e0df41c885770fbe2f2233ac51f0ce91e06112860a8ceb024c0218115028616e41c8837d07fe19d43c080b702721f7e22581908f03015c39e87370b8e0e441c5810f1af21e0457046758e7a1cdc50585c707220e2c1c280bf021e2b8406080c3197234e415186750ba91a9e0878ae0812701f439e87390e6e16e41c8838b06fa06345e480931a7e1a9c57080ed07824e7c37747818e6e1cec39e8d4105ba141c39c8d43063a155c0cb80570e5a172c1c8838f02a61e043a4876d106e041c2d88015012e4f9a353c7370e7a0df42dc8391031a2f2408c87391a860c742ab81970e5a171c095c38b0d4d024e39c87370e7a350c18e8557032e1cb42e383910716024c0958ae10d4f043c05f87df279104ae04987370e7a0df42dc807d072206345e487391a861cec6a085c701de03b469e83c1108e04ac69c849109e21a9c378412b85ba141c18e8557032e1cb41c5837d0cc6030c0a9878102560b02423c07d0e6e1cf41be85b9072206345e480ed01de1cec6a085070126147c39c8d43063a155c0cb82f5052634e433180c302a61e0c703874b26922094255409381260fdc9dd409381261f3e39b873d1416001a149c7370e7a0df42dc807d072206345e48a0b0b8e03bc0768d3d0782124427880d78d4e1752069c31d0aae1bfc9f186ba81271cdc39e837d0b7201f41c8818d179205cc39c8d43063a155c39d8d410e5a171c29d80bd017e024c69c80d701a632e4570866505ae141c07786ff1a7a221c278812b8e921a2443a86ba81271ce439b873d1a860c742ab819700ae1cec6a0872d0b960e441c7866309fe1bfc44387490eda20dc2d893bb07e634bc230845d14d2348c05a8ce70052005460c8ae105b6041a03ec7390e6e1cf46a18557108e1d2403e872d0e7635044438e4f19720c74381866110f501f639c873d0c121cf439b87391a861cec6a0831d108e1d2444385570e5a1c0c3318d390cc2393c65c807d00ae282c2e385c1074204ac98384d680fb211c3a488870e721cdc39e8d43063a155c39d8d410e5a01f46f98d3880fb1cdc39e807d012632e40608ae107220e2c05f85c7021d024e03e80bf108e1d2444387390e6e1cf46a1831d0aae1cb49ea86610e0501f66aa81a7108e1d243e787810e721cdc39e8d43063a155c0cb805714161cec6a085cb07220e3c1c2837d27f2054c08a82931972024c53480b11b7e035c003807d060e342c5e440938e7a1cdc04980491afa316a149c66505ae0a4a6bec1b30065355642387490f021ce439b873d1a86155c0cb80570e7635042e58391071e02d45348df91a724bfc33086651972377c9fc804918b606cc6be8d230bf203746aa4d7d8e6e1cf42e588470e924eec6fc8d390b8e35f472a4ddf8e7a1cdc6fc8d390f02171c2e080bf1bbe379426b52ff8e7a1cdc4238749110e1ce46a1831d0aae1cb43814ddf8e6e1cf41c8838b0b8e02fc0898ae1018232e42e5838f00ae02d45348d230bf2377c0d9804918b5355639b873d0b960e3c1c88057016a29a42e3838b022635540108ae09bf31cdc39e88870e72350c18e85570e7635043968df38cc61c0a6efc7370e7a172c1c7839100ae02d453487391a860c742ab81970b8e0e2c0ab8d51017e00840898ae09afb1cdc39e85cb071e0e4402b80b514d2) (q (ReplayFast.packedGroup 6 0x14d42e754478172126aa22c00b1e81510e32f849ca75f029403243998916206c40b8803262e0fb49d78398a8834d84246543f8272067c0ae85cea78b14a49e2543d856a507a3aac39b00a61d543fa543b8e8e0822a1cc3cf075150de1e483b0a86b0f341d85433839a06b2a18c23504111f2615987c8a85f1e4c1b9532da65a21c2a16d38b11311f5e3c987d6a857205441c5429879a0ecaa13c49f281950961d483a70a1215842e754238a1a1b5aa10c7af0411507e1438276a83b0edc24f83a8a83708bc104541984fa06eaa0bd3710e3150560518032a827334440285291bf212342009411893e0eaaa07c6b50cdd503699685d0a8174c2499c930d26524e1aa04c52926354fe618193f8a8070a2413b53fd88f602ca9fcc30507254fde28d80e4a7e31b742ea53ef8ad60cc40b553e98e4618aa9f3c87527cb4f8438153df90761f0a213c42707554f5613e8278a79f09f4341535da6ba0ec29e6c1db03594f2e72783f126cb13649b253c98a520ec41d9842f09b24f161f893611c9d4ef6668879ea777114c1d853b7850a4e329dac4a505124fa29d7c3b7275710bc1d8539f8cae1c1c37a539d89464c1a9cbc287271b4cdc13b538785fa4e0e13c820b04fa083c0dd537b8d6a4de6422886b0d2d4dd6250848aa6e320f444e536d8d26178438986350c554d9621783b4a6bb10bc1f6532d99a2122a991d36107dd4c1e9a9848aa5ff06949d3480187da20041cc4ea38a520bf41f8827b0f9a201a727c529091d371e31c8d9b90b620e269fc0290165316e26583aa96e70d049c147758a0a1dd2570c197275d29fe0cb8dc694f311ac69f40d38e62034a3aec1990eb901660cb8058912b1cc49f248898a96366a441c2e127551f3e28087ce8ceb154433a488194f229fa43cc19726b91f7e28087de8dff1ccc37f43c388c60f0a436c19915c121962a68b7290c71cc462d485d8e66393a429c73527f9213e0cb93f8892700ec249483f8e764eda419c2e726d920c617082bc8fd31cec9bc46bf8e661afa35ec7330d791ae639986b882ab065c0aa4153832e054a0a7c197029d05460cb815082af065c0ab47178e5e1c5a38cc72f0e311c5639787148133066c04c409b8336026a35dc7330d751bf639886fc8143066c050409d8336027231bc7350c6d18f639a863c820f066408341038332040a080c199020104160cc81048e071cc438146fb8e621bea380c7310e0118e639a86388fb31fa43ec47bf8fd21efa3c4c7e90f111ff641f88308fb720fc3fe4793907e1e4a3e6c7db0f991df63ed877c8ed31f6c3b447558fb61d523bdc8330ef51d9e4198766902b217440a480d90ba20323e0c85d0f811eee42e87ba905321e4414482590f220923fcc8790ff120be444882e9013222440447d591121f52416c8951059212e42988648ecb214c3b2475390da1d4a420c883109d20ee44088628ba3212c2e845b1908216c241cc83b0b6120de41c85b0906b20dc2d847e5906a16c21b9c7e506e51f8e3f1837282fb06540be417f832a05fa0c0c195030105ee0ca817a813f066c04f4183832a060a69ec4691a7934e639b8d389cdf1cec9bd4ce78346339a423c1a1108d21ee18b887a8f0f066c3c34b438a962d0a72ac73527dd38de17393b49c6b11dc9ce4e0785ce4dc205ac1a3016902be0d180ae815b068c05640b3834602ca0b3c19f02cd02c60d180b082cb067c0b24169833e05a20c8c19d032106360ce818c8ca71cf43294df98bfe0fba089c1a1022504360d0810c821f068408746db8e761b6a395c7370e551b6639d86d88daf1cec36b46d58e761b52369c73b0da506de0d281b6836b06940da41bb834a06ea0c5c19d0315063e0ce818e9a47068c6914bc983422f2206ac55f01a937ce19693868fc307841b987e10f4f21e43d34def84f61ecc10547e786e616c49c687e68fbb1f741b94de586e61fa43f347c984f608343d9c7b30f91377e00991409b7f00e405180689b1f114c1da424781460222121c24306f2091a6c4c797035935f628f930a83570a1c0d54d798d6a1a5a437c85310dd1f463e8822f046e398a3e8c7d11c691e5e2e893cf0f2d321e7258e75056237ba424c849091d3216158932a98c71cec39b8c85190e1a343458c62990f1cdc39d8c8507821a3c643409387160df415f80930781213642685d09aeb4ef43054d698bfe2f8a6aac5ff26c93546310861b00ad350e0278a349a8310a430447df832e030c16c81068eeb041c1e287df0ee934fe01082550092500269ec73504b6177431e4d398b121caa642cc6526463212697c10901c9348e24082710165342e23b855b0b9d18ee39a863a99cf11fc0584cb98e720bac33c86d682d7067c0b54c5b863a1c0260cc78b0ed52f261718846978f142c2c684710b9d2eae2f485eb00652dce1cb846308152dbe2d893f703050f0e27e839707852d0e0cb830f0236054a57fc60707552b8627d80ef020529a60cd804b0aaa055a443c197063201240ab487b8e62153c334870290ef196405c84bd09351d7616e85070b621d7408148478a1e043a413c73d0e76386a3ffc225085a183a3fbc417007a019a3efc7e90ffd1f3e061855110d11e5642f875f907e1d7a3c3c25d08da02723b7c03b27891d460cb831d00b3155c02c474b832e4f2a3a4c3cf074d1cb60d284928dff066416e85070206) (ReplayFast.packedGroup 6 0x1f34997437da8760fb202bc0570e7a1cdc1c7837d0482501c11f46158bfa0822307c44b29a5025e30e822480af025c02b873d0e721754304841d0f01172e250940c8b7333443f985b88b83128424445b989420e74a388488870b10145f141359286252430c892e812f1cdc39c80570de21bbc2e085b9070a150409980970e761ffc01d8615191a1cf42e581350c12182c030808908ae321c4b8838b92fe185c4bc43858e6e1ce402b86ef0a3e185472d838f07160e141be93c31c7e4da43079308826b04d49d2473b80ae1872307c73d0e724c3440183f11bf23544307461580ae323439c87371d22398c37886ef05ea147c30a8e2b0c3b06942ea46158bfe185430e820f0ddb1ec4105461d8e7a1ce49a04615991a071c7258d708c1f0824107860e8b8f4f8441a44979caa1e543c343c1a7a20e72098d3210f69025e02b8d410ba9024e998827680af04c404b8c8d1cb2196c39c873d0c12209c20a84970fa204c46a884010e760e2c1be82bf00ae186430e86ed012639ac71f8e8f05661ad466f40938fa21ce439e8609080204c424b8415104e015c6a8861d17c5015e1c5837d057e354402b8093078218542e386ed97c63a522e3c6b50ba24ce4422880510de210434984d907660edc2f381bd07da38fa24bc6570e721cf430480971d0e105474987d102623544200876e826304c404b838b06fa196c24b82bf1c7639a46728e8a8263025c3e8873d0e761ce42e385c107160df432b865f0cb60afc24b8e3b1cd23a2c2668e87056604c4632866318cd125e39c873d0c12209c20a865b0cbe195c3e884010c16125c74985fb191e399224bc38b06fa0afc3768e511c8a125c71f46ed841e1cec3768e6b1d2a3a3c15986b518c91bb62e385b90bf61bb42788c628ddb4c0c73344978bf61ad46448be28263334c30c8c60812f195c1ca873d0e72182439b85c70b820e141be849707d210740988cd50cbe133404b83f307ea1bcc18381150e5a05ac3768c8319022c8c63d854b299e15d43fe852a8ddb1bb474e84a31bad1bb625084a71b99025e32f8131092e195c3e8838506fa025c18386ed00860ffa04bc5c1072a171c2668c79012e14fc6388c6f18d531c663884a11cba39b417e8e0e98f31cf439b8c8318fa185c63c4c719cca39e417e8e1698df1cf439b8c6f18e1335639c873d0c12125c20e8cd50c1504c624b87d10ba6321c020844b01220ffc098800699ab0e3c1c28224990f0e3c1c5838506fa369c6d19368892f196c24b4c6f8c2e31ba3b7c5fb17c5125e1ca8c8d0e721cf430485cb0b8210b4305806100b6125c11085d30b8e16e41c7838b06fa13c41da83b329ae115c0fa83e7011200bc0c68493021d125e2e980070b9616e41be876f092e06341da808908ad1f4664687390e7a182430587d11d224d3c6438e75041e10041c5837d0cb63a9c15f8cd50cbe3a6266ace830e761ce466a849f0942128c7528dcf0d0e0a7413e8d8a99ab1214741839f0fe2207432b8cd49b174e347154d71a7ba3a82643cc8d190d1f4698a8c8d1b6e1ce439e86090c164d142e583e90b72115c2e0838f07160ec4a6b94d51b1610b41e78d7103f653443e880951485535639e87390c12172c2e3842929aa0f9a98ac3e9262a10bc646873d0e7218242008d691cc5535639c873d0c12100464683b7079e3a0c1cd94d51cc5536642288410bcd4c561d887390e7a18242e585b9071e0df4a6b931508520f3c05a808d011e00fc0c653158b96171c2e083e7262a10b2a6bc73d0e72182c30485cb0b820e3c1c593dd104e0f64216822103e5368e11a82311b4535d611893029a831cf439c8d410f01183e200860e8f031cf439c838f070a06943c04c8f8e7a1ce46ba4c899aa21cf439d87371912185c64754d58bfe4f423ffc73d0e72172c2e0838f070a1ffa725c1cf1c95534e01e841d07f5362610a8d88a9a335c475081d31c95533e18e8557111e1c02a66c6290e55532e17286d8a993066c41c88370e9a18c404f836b020d531e0b2816906520392a62c02d05da044aa61c00d2983004c78454bf8cbe14f405d849aa97b024404594bb84c602d2a5cc6b30d2d52de7a0800b229d1f2617e87c8a96b0edc1d954b39f9a00e481e54b1a7c24e62a57c4dd091552b61a68306a95745d40099252a95314f405d9442a94f0c1c37b54a5801e453aa51c31f060d528615a827aa93f14f437b549d831a0242a4dc32704be0e4aa4cc00d1e1b004c78654978762525628584f09c1b383c7068392a927195c33e86f4838b0acc0e25491894219c2a47c2b304ed523635a866ca917128487954898a2a043aa43c00d1ec5521623983b0a9074dfc38c548185ce07eaa3fc4d9075d51f629493090ba2200c66893caa8f74d947275413a82651e63da87cb270d51de87980b7238151d60f683d90be951ce2459471876e13641d9543ba876201aa37c3e107514eae9d583f0a8db1fcc1cf5055801e415298fd31f04f151ae32f849b0932138ca2454698b1e1caaa33c6f50de20d5469c546585ca1b5aa31c44128c30f441d8545f8f6609e2163c3cf07650b0e16383770585517617e933aa6a30ad49a8545b801a3cdaa2cc0132279515e0099146a8ab0f341d35453817212dc24d536d8d6a4db29aec3b726b951461598f06a89f0304083544d8bea17c417786d6a897073c76054498a5a)))) (q (q (ReplayFast.packedGroup 6 0x13c5168a3103fe189c51555719bfe10049ec800d1ab11f663ec8890aadf18fc316465d8cba13b424e556d84ba18e2ab5c6a702a9371e12e846d1b8d55a601e841d07f931c663880a0aacf07b40db46b78d6e2222ab2c22f06f9558e219823506f94ece16e8507276555860478d96aabf089c04455498d321d84aa4555d833a0eb42248b9b0bb23a3266fc58319bd4f9e9f386be82f305e4236825d0fce0dcc0a4814d0ebe1dcc3c3816f020505e612e8178aa7b097428382dd063a55740bcc17902ee05cc1b9875f0ee654f2aaec31d0aae11b412e850705ba1f9c2d8817502e21d843c381450eb9556e4dc819d1746067c1a3833f024e5554661554b8ee61d7c282954aaab317240ce82d905aa2dec5c9867b0fd155362e48389033a227c44887170d121b5c33086772a99555e2e483890d3e4e9c36b5547833a248c0cf833506762e64aaa8126a9f30b6412c801f06e653e43af9546aaab172435093a728c9554e2dd837b2aa31cacaa7c65b0de955363818bc4aa9700842359549820e551e0a280a0a9f3007c12c94f9020d551602380a0aa8719ec5ae42b98fba033c15c55418346067451d825d174954fe0ce819f174e046459f4b41833a067c5a04a7d8346067451d846d08c22e943118b9e94df06740cf81a114de046453e553d8f0e05140814bc39bca218431c4b6b96d6045c5e1553b822e155c5e24a85833a067c0d08a85022e29d2a12c74d0fc52ea607682cf285e060a5a0cb4117511f4611887c8882f105ca1287d0aa731584a9bd4db072554d62ad939eaa670ec41da9531876e1364a6a4e439c86438425192249c87128425290d69ad708540d64d5d9c8635ac0e78d5c9c8707340ed8e42aa5f158c19880db02d538b673d82871c5954b62c8818caa5700d4059552985d619ec36d44c584d202d225fc4bf098a0e4aa93c41507f954961d984710769548e193829eaa430cbc12f8224aa3f196c37b551d87fa11bc1ff551b8cae1c1437a53cd877a076c9e685e510821e62a8cc4730ca5545e08d8278aa2b1284a0755138bfa1742a21c3cb07513a4e237865f1c2e197ca218e9309355446251848caa1f1d943ce550d9cb2161c1fe47d786720c043eb8180aa170f342fa550984820222587c19f03422a4c0618b0eaa0f1c7431555058562364aa81c1a3034200c22e0c4a1267a1702a80c4dd269153fe0d1819d0896022aa7ec1cd16614cde99b8278a9f7355c0e68ddaa6c737e42ff9362a9f318c416254f78b060d1c0c054f5863a1c0aa79cd530016364aa78c00b1bd153be217808a9a83030c0608d40a8d711d4a3548518ece1fcc065801b0739179e1de86b5073a21442f354ed844206ea643c5590b0a321aa75c3d907611d562028754a9d300d4017850b08fe0e4aa73c25d08da18eaa72c2dd0a0e04149e3d3c7013d538e233854d106d5386170826103f5537e16e86baa9bb165c0c854db8a2214241d9421f843e086c15354d789425356245933da67a0e72a68c3550b1e1aa43954aff8886114457f839307960eca428c7f310a150ee020844b07f52bfe1d6943b074e15841d4468795fe1a1aa67c7690fe9533624f80e2a9970d6c2cb818ea93711d405a54718cca45daa35c263010a02c2a24c2650c1550fe1ac9314a8772f1c2c683a90a120e4aa12c3ab07fa0e9c28885870ab211c41c9540787620ed4980c58526014fe6202839aa7bb15a40b553d183760b9c0db53c3891a3544a0741e983d206e29d1c42907cd4de623e8652a69f06dc19381b8a68b11bc22b5341804e044a990c6ad0d62143436d53158b265332981c53b28854c062858d0a8d3b1a74a654ea788260f2c1c94ea586a63a862c881909d3b0d340c84e9984ce0c841534e9788e6189c13286529d2b16440c54e938a123a462c683929d1f1c743554e8b8a760ff2743c34d0b1604cc0c64e8380820ff273cd4650d3b1a742ea46a38d46519273ac50d0db139b6284849109e11fa617787e89cd70cd416593989cd3155c733d3e10e0139962ab804f1cc7055435387009cbb0b5c33286ba9cb706940034e59882a0fea728c2710169392e28d810e9c8b146c36d43dd87ba17da71fc429074d38ee31f8e2b06b218aa715c63f0c5d385e2ad85610935383e035806704d202ca6ebc63f0c19015e02b949a9b9f015ca124dcd80ae50fa6dbc05728d5369e02b94489b47015c9fc4d0b80ae342a5e3c057178d31ce02b8c729067015c9d145cf80ae20ca1c9c0570b9d0a9e02b8392854b0a9c1bf82a49b1723fc4f6811b136935c624f8c5e96db2db45e24b4182322d026a8ccd110cd3506980839c99cb129462f4cdf868e1c6266ac4a1260d334e2c183470fcd323e1448092991b224c38c4c8996a62edc08b8cf2970702ec29e813896ff2b945c1811b16fd321e2488540990701dc03a837c9903174c37781330de131f6051803098f71374a064c7982aa1e1c638c74d0f090fc666883f1085e3a5c1da4c6f89b21ede3db83b498d718ec3ca809e98cf0ac413b4b6d9a0e045c5b64c658d5a13c2631d335035d3186294848c964712841ce486fa65209da424c159016e039a413c4dd10911ffe11a930e8ffb2e845ca80f314f91f4601e841707f51ec601094008f030ad49bc476f8e8e083239ec83b10851cee32d84f08e730a3c0d74737900a37e21f6d33d09150df62ff837c871f) (ReplayFast.packedGroup 6 0x16ac0a381a314b6064c0cf85cd071a1e1c2eb8653029637941b38891187201246c6806d0c022d6c2ab87028297068455c85e11462141c39985ab028e068c52d819d174604ec0c9819f04aa093c61c8c6d029618143128b5b19e6049c2ab870308ce160c2e347878e66225435f8d0710fe180c6f282551871178602c85ab028e068c52d81a1157204ec2e483890326556ca8d8d4d0db6175c0958d03107e17a45f38037003e35ca02cc5ab028e068c52d81a1157206745d189b90276064c0cf836d059e0b7416a85e11462327caaa81270b061e1c33c867b16b633ec2ab850101861c0c02c888f0092012c41e8c39191211b43028d028f0f068455c82dd14620b3c2f089b90b9239e22d5c1a1157226e42e486610b560b3c16e85e11cf228c22d5c5c30cc2068455c89b90b9216ac05f80c319f6208c26845ab8346296c3c38c3904aa051c0d08ab90276064c5b685ab0b46141c4438a310bf2556c1b94b6d8b8619840d18a5b0f0e30e40d08ab9137204ec2e4819d033e29e46768b6d0aaa15446448cfb0742208c2664b6d8346296c0d08ab90f0e30e453c8ced009209543308147033a2e8c09d85c90326221c43487830bf2007c3188be702061fa40b88a310e660dca3c3c661028e068c52d81a1157206745d1813b0b920e241c1814b16b61cc42ab836706d6096412e8be71a0620fc3028a3119e6199428384670096327c0d982a9017e055c570878302e618c4081436782962d6c2ab81a314b606745d185bb0b9a0d9c681860519e6119c02587870e9a203404e840900de01d403b83e918da33dc31384568f0f068c52d814b16b60d9c681860519e6012c0a381a115720e241c1878514d2352c05f82a3193d0d9e2ab8731028e068c52d81a1157206745d189b9027617241c48193033e54f42368a310db6556c2eb8e5510be218442d875f1bca2db41678be70bc21fa4aaa8ced024e14142c188388297051c0d18a5b03422ae430186071a0633cc025855502961e140ab80bf06ce030464f436787120e0c151414b8346296c236825d0b7617343a6880d10b61e1c204863900de10cc1f4861308ae33da0a3c13b06ce0da418c814b062a051c18e8c39193e341c3018d0319f2068c52d846d03422ae42e480a128021d7c280850710be33ec518863d0bae54a267cc1a314b6068400b8ab882570974236812a9783067c0d18a35167604ec12a825d163a180c5b44bbb8a921bea5cac46d1b3639525b4c19d033e2da408b8bc096db007c16c80a102963792518c13b146234125b5c7e30f52078a5adc13b033a067c5b64b2d8b920e241c185c3017e030c06082a309a2326a518c19d033e2daa2f0c13b033a067c6618b9502322cb2201c2fd0566266209dc19d033e04ec2f08d7f0806196c37a8a310df255a4705951b0cba0dec1c18389071a383432d8e030bfe385430e8dfb1c0a0a841438bbb16b51d16143874509152eee0cf81a1093e12946a14403833a067c09d85e11afe068c201865f1776175400180669777100c32f819d033e04ec2f08d7f0dea28c424d849f0df2380cab48e0b0bfe546c70a85c90b86068421484d701c209f45adc843107619c2518c1a3033e000435bc0650c0e019a201c3890b92546c36b819d033e04ec70c85e11afe380cab48e0b0bfe0e0c1c6837b1c1a1adc6ec84dd1a1a100c70494112819100e0ce819f027617846bf95691c16546c70a8d490b92170c0d08395146213346928ad51a6a2eec67c8d3116b6100c283830f111134361bd8383033a067c09d8389071a38346ec8e1909ba546c2f08d7f1c2a10042148e0914624c1a35bc19d033e04ec2f08d7f2ad2172426c837b070606740cf813b07120e34706951b1c3217846bf8e031c2a170c70585ff1b8238242668a310d6e33a620093068d6f06740cf813b2a3638542f08d7f1c32380c2ff8dc11c1228c40d1806d2a621adc6748e112a060ef46ac4ce987121724a8d86d70b760dec2f8863f0c061cac37946b7833a067c09d951b1c2a28c41c485c90dae38642f08d491a1a2d1c6748baf1a323454201830f0d6d37060d1819f085238fc0368749076e0f341108d591c2237ec35a81db29b135d610a93da9a8703a46e04a518dea1bcc32d93148bc306740cf813b0bc2380a515c6292aa517862f0819d033e04ec6ff951b1c2a29447048a2b2a4d29465188a5108020e7c3f995131c2628ac22483fe945701045154a519d0628aa518c38907060e341bd849f0942129c7068dc10cbe511a515c0111b2d178e2fe8d748bc306740cf813b1c16380c2ff8a2b17c606740cf813b1c16380c2ff8dff2a3638540d1838d06f610bc518820f042a37ec5288e11108a4ce4420884b0bc23864a8f871d1c26090421995608bc3068c0d086b51a8618d42f085e3076e071c0e980371ab1350e30586f928325232528c42f071a0dec52882410c7e18ac30586dd0c39294621781a3033a023c7158d970866384a518c19d033e04ec21785ff260a068c0ce941b0412365c113808e945706740cf813b1c1637fc2028e092ae206740cf813b1c0617fc0d1884d0e8e28ac107941b0412365c1138231011e114c7094a2b833e17fc4268401034617341c6860d0ca628ac1f58a31009a350a518c1a3033e29440258b1c94571d1c0ce819f0276068c0088d97145608241138453011d28ae0d1819f009a)) (q (ReplayFast.packedGroup 6 0x4040f180bf034e0a341548b268433068c0d085e9006e355a0bcc1a3033e28b4580801f04b20b640ce8aed0aee0e242e486db0bae064c2e181a10eb61d7c3b086310ff2217c31e8b3d0bd200dc5998d450a0a0f1c2d88107072a151405f84d7167105ce1c485c900b2546c36d85d70276068c0ce819f0706068408e8a2714d62b8c16c8259003e05e457c85e90c7e00dc5778d6f1ae6141423581730f56078c0f081a70432027c3ad8631020e02fc14782a915d108660ce819f071a0dec0378237048a2b9a0b9c19f03460674513846b034229ac282817282f306740d0819f0276016408e8a6b0346289c00f825905b211b472a885f10c21d7c3d6809f0022078204cc13b00b2052c1c485c92a361b6c2eb80990fd205e40d1819d033e29bc5168aed167a2ccc12e846d1caa008442f875f00e2027a0bcc3890b920164a8d86db0bae04ec0d1819d033e068408e8a2714d62be4577846d1caa1414010817790be05ce3ed83c4829706740cf953f023a2bea04cc5c90712067c0a58099167d052e02c813b0b920e240ce819f023a2bec04cd51b107d016609d85c90712068c0cf805912062cec51a809904b209745858b69029628c441f85eb09be1b620a5c059013204ec0cf8b3b034628d412e8b6902960964585836b033a2bdc0d08a7506f6141c0b9810501da20c4597417380b202645e08b5b033e068c51a8255163a04ec59d825d16d218145a9855306d2399c3b6414d82de05dc9fa81048297067c0d18a3504b22c2c0d08a7507120e3400a8021169617b40fd41478a0e0b743a14099833e068c02c8a35033a2bdc038819f00b2068453a81a3146a005c2e48389028e0264518951b0dad02660cf81a300b228d404c819d15ee068453a838906f6539407682c1165d051e0cf81a300b228d404c809f0eae224c3af8b3b033a2bdc19c81a114ea04ec34481471462539407680ef02e62cbc5b287170d52049a0a3c147033e016459d819d15ee0ce4481819302f208641b9830b165605340a54219833e0164481813b033a1cbc2d541798342067c02c8a7512060b3c16a8b2f165655540a541478de6067c0ce805915ee068c51a817916ae051c03a8a2b1649051e02c819f02f22d5c5ad8147033a166459d83110e62026457b8339034229d40d18a351206064c5d48b2f2aaa28c416e87e306e61d343c9809f030600840778b4b075a2d920bcc19f00b22d6c0a3854f16ba067409d85531912166459d83110e62026457b8339034229d40d18a351206064c03b8ba9165e555451882dd0fc61d3440a809f013a00840238b4b1c6a0fa421b4147828e2d6a0a6c69b0ba9051e0cf805916760c443988099033a2bdc19c81a114ea240c09d85c90712064c3808885111e22444498de5059e0b7416a8b2f14622cacaaa81270b061c5c41e86890a02550c36b4099833e016459d819d15ee0ce40d08a75034628d4481813b0b92064c2d685a508ce11b46448b690c0a18045ad8b1f0e0222446f282d9059e0b745858b2f146217ac34e40598276068c0ce8059150a045c520814d02f2051c1b095471462141c10c8b5b2a76218c445888d0c621d3421a8107020a05140078098886b04ec02c8117033a068c5208a85029a05e40a38361043254ec5ad8863111e552c5d9888d10b60cdc5c583351732005400f8b7b29c2175c2f68e5516d1086609d8059150a045c0a68179028e551c5188507033a067c19d8127066e2e2c19a8b9905f6068c520830f0b76064c2e6821916d211b421a8b7f0c0e2edc02585550f0e217c3af880f107a0274204843100de0fa45dc862908ad1e1e0d1819d148211b41c6837b2ada17863098240886b11b402482170f7a1ee43af8857014218f400a801f0bae53845bd4219833a068c520819f0c02180c5db806d0096360a0bcc1a3033a04ec02c81171482067c39a873116d22f143008603176e01b40258d46829b068c0ce813b00b2045c52085bb033e0dec12a824f04ba2dfc5c58b690c0605343129550829b068c0ce813b00b2045c520825d16d2067c12a8b7f0c061bca0a3c19d0276016408b8923061e2a140c9819f028e166c2d184fb0a02141c2828bbf177a28c45d995572ab2049c6f2954c828f067409d8059022e248c5428147059e0b7416a8b9914622e4caaa86f302971724a8f8cb8828f068c0ce813b00b2045c520830f150a17240c9819f0b9a1f8c6f2939906e61eec406885b11224d6c3b9954b1766052ca7c8147029a1f9ca9d8555029215446448107177a180400a83a116d20f9c2eb812a829b04ec02c8117033a2ecc187859902f218e45b4814d0346067409d8059022e29041878a85033e180c3008b7f176e012410c88871a82102a0bcc19d0276016408b89230b76067c1bd8613086a2ee41d68bbf0af6049c395865b27e21bd20a3c19300b20c3c9cc814b1bca22443f1874d0346067409d81171482067c0a3809d0b3201240258b7f1912181c0a6c70116b5052e0d1819d0276016408b8a41061e067c233846d19122da43008e6916b50166a8d8058828f1f8c3f3874d029a027202cc1a11572178451885070e6601640a381a314b606745d189b90276064c0cf814b1a0654f40bc8d07068e16ae9f88126829706745d189b9027616ec0cf837b02960d1c1a1812718da18941b3d3730e55052e0d08ab90bc228c4283873300b2) (q (ReplayFast.packedGroup 6 0xbc472542c18a32531215dc1a526950aa623a80b0851b10543a442458c7e17ca10cc471074d085e25c83a883fb0de41c382bc836711b404e87952ad9064e28185d90d7905e612f823e82eb144c41f4173844206da0a6c30b05961f8a0a5c61b0c7504ee1a8823e824f0e1c1c0829e819f0d1427d80f30d2206f408282bb019e1daa04cc2dd0d7901662dd819d033e0dec09d80590296046c08e8173024e02642cc859d0ae62bcc0a68afd06221c04446885b2aa2067c0d1819d144e184c311956d15f105360ce819f027605cc09380590296047408d88eb27e102660ce819f027605cc093809900b2052c08d81a1023a29ac28381a3144e1ccc0c9837b02ea0d7c19b8ae70366053457e8701111e20f42308a5115e5053604c8733027601640a5811b023a06740d0819f14d6141c0ba835f02e6049c19b8ae7036607f43df82fb06c6068c5138193071a0dec0a6883910b605e4578821716fe180c57c85e11b8d085e026821682f305340ce819f0c0205e457c41b3833a067c47581b282f30e341bd85e10c7105d60ce819f027605cc093809900b2052c08d81a1023a29ac28388eb0e6605d40bc8b7f061a07f40d9c549036507f6448819d0326067c2d88701029a2bf20bcc19f03460674513819302f216c4233846d15e2181457c4179833a067c0fe4175813204ec02c814b023606740d0819f023a29ac16e81a3144e1ccc0c9817916fe05d40fec5490a8e2bf43038af082eb04ec0cf819d00b2052c08e811b02e6049c475817503674fc457e4179861a09546f24175813204ec02c814b023606740d0819f023a29ac16e85070346289c399819306221c046f2888f04ba095441e8af916fe119c3028af082e7026409d80590296046c0ce81a1033e047453582dd0a0e068c5138733032615d419d817315fa15241888701111e224441e8de508ce11b412a8af115f218145bf417382960cec02c8575013204ec08d819d0342067c08e8a6b05ba068c5138733032605cc2a38af10c02181c57c8b7f04ba0c340958de50bb2227c57787190e2e185c3458af3075a2bd20b9c13b00b2052c08d811d029a0cec2ba8099033a06840cf8a6b0a0e1ccc1c4819306f61f9444987170d121a341608aea82e3005c082414d833e068c0ce8a2708ce11b4578860115f1052ea8d80590276052c08c8a6f02ea04ec02c814d029604640cf8547166a151459c81a3145a05c459e809914de01c40b94175833e068c00b8a2c82e7068c0cf8a2d08da097416e85070b92170c04f875b0ebe18c442f81071caa02fc2ec84d707422cca0a6c1a3033e016409d814b023228b40b88b3d08da09742bb809914de0b742838733032616c43b08017029a027a0b8c19f00b204ec0a581190aee026453785070e66064c10c8171160205cc2d88839107a1d8434c880d111e06cc589817902ea2cd20d9c2190346067c5168a6f05ba141c1c48383071a180c5a0885d164e06cc15480bf020e005401081fd0bda2cca0bcc1a3033e28b42e485cd04aa0134050840b002a00841ca8b330bda0f9a0bac219033e18143008b1f0e022d020b9c0590276052c08c819f02e22c040d18a2d013229bc16e8733033a119c230846b166a2cdc59986050bda2c4c0ba8255024e0d1c0b941718276016404c8a6f05ba141c3998119033e068c516819314de15dc10c817908ce2cd43008b410c0a2c7c00f825902e61c040b8888b0c62041210cc19f0a92151c5a08601166905e600f8259029a16c43b0809e82e7068c0cf8a2d032616942338b350c0a180458f8b411bca2244380414b8346067451d814b051a119c2368b9d174a1804379414b833a05cc5bb81a31476026402c813b0b760dec0a5846708da29f45ce8ba50e561804aa7414b94de06740d18a3b003e09640cf8aed0a96245c16e85072a9222440a54173833a245c0d18a3b0276067c2e6838d02e6550412a824f16fe2e143028b9d08ce0a3410c86250ca505ce02c819d033e2bb42a581a31476026409d8a6f05ba141c399819302e6049c2ba817917360914146846708da11845ce8ba5173e18143008e9716fe2d045c283190e020d14a58428d827601640ce819f024e15d4576854b013229bc39985c90b760e241bd81a12a3e1bdc32f8b2d0eba0b0427887fc848b06740d18a3b0326175c2f6824482f3008423595490b6105ce02c819d033e2bb42a58917034628ec04c813b14de0b742838733032605cc0bc85d7043209165ca8ba4843316ec1bd863f06cd05e60ce819f15da068c51d81930b9a0e340bc8ba50ca605d43098a7d0c4a2e7c3f28b85102201e421d41798b760e240c9838d06f611b46e385b10c26552439580150cb618740fe4173833a04ec02c80990b760e241c6837b0a4e15cc2b88b9f174205cc0ba8ba52aba1cac352861d03e905d62e6838d0c46194a0b9c19d0ae22e842ce89170b760dec2eb81730c7a2e9431f872b0d4a17520b9c19d033e2bb42a5891710ae4f840a5c86327e22d0204cd51b0276016404c811b033a04645d389170b920e249b986d68133016409d85c90712068c0cf814b2a361b6c04c817314de28b40ba817908da11ac59e85e9166505e60d1819f145a2c0400f825902f2027a0bac1a3033e28b4580801f04b20b640ce8aed0712172436d85d703260e0c0b7817504322cf439a8e550256217c43087730f5a) (ReplayFast.packedGroup 6 0x537689980b72181533e85780b7224553162299028a96b44c405d91929d4f17fca3e420d85fa1d1c2fe92fd0419374e0d085c30706067c1c485c91ba613347534149894e0a2413c87cb0f861d9c3f9885110764cfc06580cd073a0e7c33781490a0a118c16e8105081220343b8420d8e8e083411a904e8edf0bf4995884d03861dbaa3dc011206951ce0089024a88f0004720880f24e151062518dc68ff7376c4079144878b1fec1e24bc188462f02636c28f094e101463654199dd636fc7d554118bfe21329fec5fb10994fc625390fca7bf11442218392a77b13bc22883b4a7672efc2e8535d8a7e55a29a5c00f20794d1e0079066a65b469405b90d0a647417c2299244a62b114ca9953058a524c12078cdc7050a1da43e680f0a60b17ec982530b85124342982d10319a251ec985521589de44b622783b4a20717ec2e850b98d4e10da856c53f07f9420e6689512a0eb17f457d40f1819603c413b503185fa417a810c1a10706067c1c48ea7854203a2751c01324753a4e0008a78974b003c8434411974a14dc29884109d1f004c8734e8380264932400c02b07610e661cc84d907660ed41db842f100139e61ec93c89cdb137415a932d1af139ae6688870974b0ffc5d283fc9cd308fc3174e678d6a13743c04a7986d629e26e3c8210fea2ee257dc4a315f6371a3edc39f0fb61232732c01323ed3946009923e95f70edc57d4e4b8b2e0632722c01324cd386600991fe9c2b0f5427383b294f350ec2258a789c23384485a4e13894a1232708c0b7225138368b880bb2251382e8b880b92169382605d917c9073203441c4e05a2c602e48594d4b9a96454a701d191017242f26ffc0bf01793416682884c9bf742cc05b91269b9b42c405b912496ef17fc5bb4d459a8a43b405d90c68f670bf467287b3265d371e25183c09b83461c05d912a9ae702649ff81049a9335cc05c8d489b3742e405c91869b1b42f405b912e9b0742e405b912a9aff004c93547d98fb20c026b9d0ad022a02ec6a44d59904a12aa6a6c529264631862508c6098db31b499f4d4b817242c26a4d0bb016e44b26a3c5950319351605c80b72375350e0e78d6a9a8312848bb4d35869a0632416c82d0e0133ce17e8cf29a6300bc67380349a0f128c6834d258a3e0ff234cc699112134661428fb49a2b07843d688609a1b0a1c1429102905b2214416852a9a0f12848814d058f4233e2681c53f07fd33ee007916c99f30a140d74cf785be0a7a679c7b5041533b6051806499cb0bf410547cf861e1f3a669d21503a647ca598c031005e0edc0e38b30997303d49a44c9faa1e032a64ad3bd0e71322614784a7019631b6a67839e98cf1be43774c3986ae06325f3c51f19c92f1628484ce978310ac1c94bbf8fe620149ae839a977b1fcc6688bb9a8e60e725dbc1cf039a3b72208c03d08220e4c5d9c43d07f52ea6135827100d12e9e83684a120cd2e962238410974701949fe806a97430f6401a4b9f85420ca40714b9d833e068c0324b9b8a12135a5ccc31f054128b62948a2c972b0ba407147bd832a1ef25c9c15f01c52e469a3848a81ab03540354b8d8bfa21325c5c2fd0f9a03ec13d4b85a10a12848444b7f825e2dea20dc349054d1046208841a96f70c8c0b34b7785fa4cca580cb01213617f483a4b7385fa09e2580c5fb16012db61ff951d1d212da62df85c509ad2d9638e86ee96b732545c680ef153d2d2e5a58b9101da2aa25abd02b20520bf48114b4b81f203cc53d4b4182be039a59ec1a116792cfe843828721512cf60cf80e09677098c0594b35966a40841429088967306bc437c86f0f392cde111821d054d2b9e573902e966b0a1c147901c9667420c2ff9070965f205c99a9317107606bc1ce85df0cdd2cb69ef86709657143c01a4b258a520bf46d94b1f8e3a1ab258ec52907dd2c4e17a932e961717fc51a4b018bfe41ea57ec013202d2be657c906a95f7296c1d94af9802640d257bc287210d2bd63cf81ae95e715642b083fc95df00347704aed801a3b6a575c5130da52b9e2ff902895c711241da4ab9850e523a542d353091129f628780e4946b17443f98a5b146929e6a0383fe94eb14ec7458e9307fd29be28b83b294d7004c8144a5b89b25032520ca41209d29461ec83b29483004c8124a3ba0da004c81b4a35a96a0e72518c28718cd1356009902e89a713542de84d2945b51041f74a2b90961e72431c4d905561acc3574857807a1f92427c7cb0a3e1fcc63483fc8837106c1c9483f802640c2407c44907620ed41fd930107fd1ff622494d28fd30fec1ff84010a3e4d523f2cc5f19c21f6e28f87da8fc7004c6c947db88020ff23dfc20f00d51ef63978cd28f7706645d447b98e5e2dca0a3c199028d04ae0cd812a8f57066c6e3478783324eca3bac03b1b991d862ff8ea28ebb06643ba414d866a0532067c2cd019d105e01e84168eb7066ca71474b861639aa3a1c3c91d4d1a962828a78843311bc10c41b384ba06ca0a5c25102951a8e20a950c8d3b0c6c732469b8e621d2a0bac2ef02e9026628380988bc311b4ab645b18aae53d20fcc4cb075107de0fc838703ed16b628394de8b570b8c08745a58b0a39b221dc65b1d1d10de2ab8862886b155c42743c785de20fa1b5c04129fd0da61ad94dc86cf145c3f4436385e239121b0c50d0d450d7e2408e5085f7))))) (q (q (q (ReplayFast.packedGroup 6 0x3514920820301e20004400800f26a217f42ff8d9b214229e49714d9b800a000439d92649a9717ec2ff92a49a8b03c46a2480181e256cc93a420381e256ccacf8d491c0a0bf4400934324ce080a400c0f11a95080e2ff8d9a81e3080c07888010026570c89c939720ea45129cbd56108a651ca3d1c1ad0f4607123fdc2e1057d1d861ad872a8b7317fc2fd9166840703c400987fb01e251dc15982030b721d849cb947b22c23a4caae547b8bfa1dba9cbd18b1d2651ea3b0c203000a338c2ea916105fa5734ace45b98566080c29487612a8645a414385b90f96523a101cdfb2a86537414395cd272e080c049547781e256cc8b595890ede499c2ff918ea5fb003477447fb81e256cc40080132272533c8a482fd28ba0acc3e38761261a44fc97e87fa98d331a4308532d806a00c413681f481e32004ad99533265a128c0789201056a13749da954323fd4cb6a9995b328ee4cb4924955b2a86491a996d533265a51dc17e95cd2af20ad43b0800f2af63a4caa1906caaf7550c9355579a8ee4cb417e95cd2b66550c93f5477a65a54cc40095b323e2480417e84dd29421f2c6689543091612848ff532daa662004ad9932d2b0e556caa19476aab71284ae4943caa9b31ec15a84dd2b35550e00293a6aa7b4ca42fe9338aa6754f4a99915715f617f48a5553daa665764a99915122622beaa99c8012a66338c0028dcd226e455c8a585fd05fa4ccc2ea865722b1338e000844907fe0fec28f840119c554ce8a88dcd1d4e452aa88c6ef0dea0d3c18354c5802241e29b2c7052a7a546a6c1c4a307f60ffc200851f1b054d2e382868499ab17f4a0547d18bfa1f42400ccd500262002573ce950316111c1da480190022b9c7498cd52af655fc2fe80132b5d335666a880115ce3a4caae9267800a175474985fd28f60004407844906f60e341ff823f0dd218ca66ad14b15ce20042fe957b22ad2b9e573801315f62b9c4008cd524ce4d44749957ea4cf2004749934a99ab2b9c40095b32b0e3a4ca05959095cf2bec57388012ab63a4ca05955c95cf2bec8a5940b1b9920064008ae72b66004c9334801900256cc57380130bfe3354ac6944125fe1f3492482b509ba09dc9ce84052ba9335692482b509ba393c41087cd04ee09f4a768fdf25fe101466a9246a6a7144c36c4d83a6a65442573c80126ca360cab095b708a600445734d83a6ca56cca62918f22c2360c00285d528ba5674402c7cd100953169b288010bf617fc8b392ff22d2128400894c52a654d964009151226317fc8a548278a52209a400d13100262002898c8012b6644c4933d26d00163d0c97f80d124d639b4933513195f62004ad99131022a02f49b282b509ba1d847278cd110361f2c4018277163a09f420294ed1fbd4d96294924905fa4d94ade927ea6cb0a7415d94ed041e56ec7f75131ab0e44c4aa1954ca263399c97f947690032bec40047618a520bf43b0936526912006ad985d119a25784abe95db2af221343e68747000256246e68dfb291e004413e958b037606e410785e3041244c4113845310020232abcd5792aad57866c1940b22c155f6af0800d2af957860068dccabbf147ca8d55dd8a820162aedce4f0a5231baaecc4492ac1575e3e693fcabab09f414494ed1ff540862e485c3099a4082ae9c2151ad61ebc67255d180163d2aae7c013248d573625095cba65e57263e68dc6ab8f09ec07a8120900b12846e343f1900a0fc2ae2c405042a4d8a5dcc4a11771570e14294410f421f3467c81c104ed57060a492e4ab7f39f481b55bda67a0edc9e455bb880a4d8aaadce932ab54cf6250933d18c156e62028d4cab6f56d48b385fb22c156d62fe85ff231556ce0029372993f327c0d755b1a4a6004484355af801e41aaad6d14b056a4922ad5c2b529c956a615882b524e9569e36095590d02158c267486f90de33e2ad2d08b18f6195c5c255a3800229e4ad14d418cae3502ad1c00f20e1568622583b4ab3f465c05c90c2ab3b195c8c6559b81261e0424f93ceab3303a46de5597802240e2acac00f20dd564e0079158ab23003c83f558f80264582ac6d0e5016e46caaa6d54d2379562e81180b7202d1f9600087e4ab1344d405b90c2a79f1acc9e75587a38602dc87a558580123d22736c4a11cd955deabb95838016003c76855818012409aabfc00f20bd55f6a05914aaaf70014000873aaaf3502c7825577a04e55d60048f02aae741ac0079156aa9b02dc877534b9b9a553405b934aaa9b003c80d53d5a7aa1a12aa1c0d12a8602dcaa65571a1ce02dc8da4b9189ba2e44a50556d830604b6096889eaac3128ca99555d802240a2aadd55b016e0044811555b8022405aaacc6c10d051cee224880f076a17542dd85c90e75555e77280b71dfd44c685f80b7226140be008902eaaab51043e694028ff700043fd554f80163d14068c1ed07b20344aa78ba081a307b40dc80d11741554e0068f54aaa313646c7554f85f617daaa6c00b1dd5552e22994eaaa93004c9365547889653aaaa1c00b1e2d550600580131e8554fe1aa82bcaa7b1bbca9dc34f0e5543c685f801321e154c60088db0aa53004c706551fa49e543e0089084aa1b0bac73a54ffa0ce003c8a954f9802220faa7ac013230d416600790589bff04546ff54e5a26a0ac48e154e3880250eaa70c7c31076503aa6fc5ff22b9) (ReplayFast.packedGroup 6 0x374c2e2864b28993866515866c9ba7374c200924707a2549427683a709b249046e1923c9ba7374c36383d1076211bc239923b034a47c49238287130e0a84193860c9ba70f44a4285f09b8748ec0d291f1050e12846e393070e8a1e8420092a49b074a5411b923c9aff12849f84d03845e08dc9444cb9853a06e25c8c44b0fa51eee19f87ba8f7315ec3dc47ab8e6a1eaa095c73502551d4639887508297117c0a547e5808642b23e9c0431a051df6117905c82df0ba4150412182de0834242877d02420bd417e87d3002649249218e6d001e491c3f29323076a0ec4a8d858529291f4e09082fd05ea004c007865b1c62417c9de9305248a4c8c6c7871d0762541c27386f70de211f42ae83928efb08343be8e45002649b491f84dd056a39b417e8d7f1722195c24f87d28efb003c3be4b8b8b6a15023bec65b0efa1874732477d802648fc17e90651c7a196c08a8d831afe1c143be92690e3a114c37886ef0c66501c11e8a798c22213e19083068f8f1c1437747798ab61842090c529109e04843bc87c7103609ec07d8e4e909f03dc65c416f841a05bc00993cb109e29e40079069209e39b497f906c909f4f2c53c955b001e41b482f8da10cae0bf4427880f15f7000c2ea4a79a7965652518c00b1e8d05be32d9373000629e40098a3102de29e4abf82fd001e213e427906a82df05bc9b94a3188921c74407863306f60e3411f484f8e0a1df6a8985fd19a2213499580fb0f9a4024245420d841a213c3be800f002628c457d82fd247e1f94991800b29d63cf257dc013001e528457d87cd0a5248fc8328b8d24d2552caa04a318026003c32b93a7000629e46d0905f101e41ac2fe954c8efb004c924877d24da17fc0058e791e991df6007800b20de551c7a6420d94621284427877d041a55245c882fd1ca108362508b8b09ba2e44983800f05fa1004a1d820c97171284009924917161004a1d95949b07128417e95ca974f48ac2ff920c946328c4007800b00263d2caa3906c9463004c518926a909f213c5d394770efb003c0098529091a371c40b877d0f9a4c5cae3839d05fa0edc1d88ae72791349616f82bc974f213c518933d076e004c00783b1279217fc573c5fb264528c6009800f001641b47a594eb07b2114c9e485fb24f5213e4278a310cb612145d38d7f15ce371ca20849f2ab2004c8fb829d21d52e9e2508dc70f9a394417e801304f247dcaa0827d03da06e2518c65b090a28c46e3849f0942511c6bf4a318f9a2b9c6bf8a31265e0bf491f4ae7801e1f3470a83951ca20bf400982791c7a4194aa0827d29d6569caac84c927bd218e25082870cde122c4318276909f4dcc0b7937314f2000ca3b8dc70efa1f34007820d05fa2e2c2008d252b8d0836009905e82df06940b7884f1c321284106484f8006069424283950892203c6c190211b85083608a8a7915ce06944278dc7002608348fe484f8486069490591f1206241420b7c11514f22b9c00181a5090a0e5442784a3094205bc6e9880e82df090c9db801324f62e9c0b7823512214ede12192ad248e41f4818c16f046e2442427cdc70f9a003c9db884f146240c253cc00314f14ede00795cf00262e2c20093b6a8ef127ca23c70517094f562c686b097170e7c9838b8b0fe9213e1438db3109e4cba9e5c04114f14edea1d906ca72f1c1430853538c7e17c29a8cfa5016e3ee206ac00101a935d62fe8d749b0f0a246c352e38bfe1dba952c1b124cf1be47495075800a4dcc8b5473f841e1cfa804c49f27a93a8e2ff940a8fb712843ed4e93841e1842708c10b0725366e95f94d320111f4e38286850cfe09f435982770d2f4fb434b43018fa60c025d2c5090d5d2e1632a86c10cfd2bee15a95008e77121439d48278e0a18223fec00b1e7d1f962fd88268e771ff4078873b15f6568c941473b8ffa2bec39d80f10fca17f45d247e581e21ff439d8afb174a366c74980f1001e00142ea95a50fca137c5c24d9baa2633446cd84dd2b664afa5d2d2bb1d262e9206ad569083a088406a94ec9b8309b4059473b800a03c457d87fd00021cec7414d9b89161284aa192bc95f71ff40788ea30ffa03c42ff947d15f535162948821100e4f2a57dc5ff15f6004cab84ce3802241c2400c00d1da91ff607887fd10024574671916e9a830de469c4ce3800a17548ba85fd1a821f92400c7fd01e220041f495b715f520064009174961f17fc2fd928890034c1470847fd81e21ff4ab0844922de537c57d47fd81e245747088ce31d4e45ba0a4c63f0be903c6400801301e205248b141e98d0207a49a94203802241da0a4c801040603c4ad981491b3617fc2fe87fd161d0526400820301e256cc6a28d9b0bfe17f491794b525fe0bf40a44d459002080c07880011b8235147499531101d370610180f12b66366e8cb82b3191e550c8ca4801840603c4ad98d9b050a490440095a9276e09dc10782150f961f347f38b8d288e49942ff800b177e3d1400784011b7e419a3fec203050a03c41ca87fd1a89361e253940e961f52d417e954302911ff60d380bf0002203c3fe838d0b860e0c1c485c91b0e089414f84cf042a2c3c6114d458bfe3704aa18d449b3703c440091f901e256cc93a95a90406366caa7926e9b374bfc9398289094e5384a01414982924bc26a2c2fd0bfe5702400c0f122a5080e101801301e2)) (q (ReplayFast.packedGroup 6 0x4d2a3b1d23b08021cfc065924109b20ee400280030ed248f40fc83a921ca127c245881710421d8c3e680cd04f2050c17a813f2366046ca49898e8ed348ec1dc81a523e21da40d7879d265209e417a951a8ed3100439f80cb248213649ce90e51c62071c3b48f3d006a00cc085847b0f7e0e4a3b4c1c7077238c40d291f103b6490c2fb85f507621b2c23c8e9081970ee491d81a523e2174c002849b10ee127c25c90e5247a0a141cf93110fea071c3b480cb01fa00d479e81db004a490c4c2867b0bed1cfe71884770a160e4c2c785d30dde12ce38283b88963417c209c00f22950eee727936116390ee6718923b034a47c42e980050006491c5d983b90776136428584b1247a12cc920873f07564c0440e84a521ca2cbc99787cb0f9a3344209923f1c9e46cc674856707262f1c2c786010c564ff49224ce98dde1bd42c78303072615a4071816f01cd104e9808413178e0ffa597c2f51c620eec1dc84b1247a1cfc1d593010a162ecc2e98b2f0ace0e4c644c58f0ded2cbe71883bb077212c491e873f07564c044194b138ba61bd240ece3107760ee4258923d0e7e0eac980923b0966490426c9247034a47c42e9848b0e8a208437c87cd103a4cba39fc4b3248212c491e83bb09b20ee424f83a109161cfc40b44b3896248f41dd83b9247606948f89247050e38c42e9800500062c4c1d08491096612ec1fe8bc7054a48fc4c4898f07d6261a589c3ab2602126a258c3b90776142c26c83b71766491c71881a50ba60014a6b92410962127c253849b21ca161498083930abe157407180e705d20a841938610896306948f8923b248e0ee41db83bb09b2535c9208287073a1fd43f887a10f9a212c0d8867109624cbc1dd849110c71be4419c5d3103b0bd437a44b18df2083c1dd83b91c62174c002849b260218421ddc3b9076e06948f8924724760a1c1dd923d0962490425094d5073a1fd43f887cd103a212c431866e8963069441982a5176638c42e98005093212742588da6906706948f883bb247a0ee41db8bb3248e48ec1438e310ba600144c68833093e14441ce87f50fe21f3440e884b0cde1acc4319241093a15641c98589132e1aac345924890c706948f8923b050e174c43182770d1e4922419d23b034a47c414385d3000a12644c584a124810eee91d81a523e2491c14385d3000a0eec24c924110660a9487284a5131520ce1dd8b13000a0ee45d98b2f01ce039428c883307692cbe1dd8b13111200142e984992482069464482a105be0bac59786af229613749244c8987722ecc71885d3000a0ca4195831f01c614641c98c698b121bc2589c0050ba61264920923b034a47c49238287191231a44c78b1305420cac18f86f4962748ec2e982df05d62c4c4d24c69890e31a2644d23b034a47c492382870ba6262c64482a105be0bac58989a0991300140018329063e04fc6c591b298d348ec0d291f1248e0a1c0028003131a2cbc1508329063e240409f89b7023646ca597d23b0ba60b7c17589a316271abcad64889884a0eaa1ddc3b9247606948f89247050e001400183a107764e6c263856509662bcc1529241247e263c294873f23661f0c589813e87770ee47188bb30a220e4c1dc83a12476491c2e9873f0f860eec15595ad0e3e1ac239fc49f034a47c4923923b050e4cd441d81b124ce19c21ddd23b034a507c8f843b9876631a45d9923b034a47c492382871c62174c00283b10b1a373c91e83b913161284253924121ca126c271883301cd0ee639f8f3d247606948f89247050e31a44c28e3117660ec42c68dcf247a0eec1dc8e33000614241c985650ac61584579855911e626544c3923f131e0c742028fdf1112383c033808312251cfe5d98e310e7e48f41d98dcf0f7f16341d847658c7e18aa39fc3b3247606948f89247050e31a4674898b072a136428487652482133424585630ac2205c39f86108ecb48ec0d291f1248e0a1c6348ce913162cbc9218bb3000612444c78765006200d40e381af26221e74200884b07fa19bc91f86b3080a0fac2f88fdf1312028c31f858d08ad1d9691d81a523e2491c143898b0a120e542e98005000603f46e190e509ae032c2b28e1715e632243b2923f0f3a10140d887bf1fbd370e2848bb3247606948f89247050e38c425b839309d60b0cad6898099d348ec0d291f1248e0a1c6348985176638c42e98005093e12842538397248243944c384990936039470b85851c2131a65979243176606949238e31000a0a946e982a106ea0c9c19583b3076216346e7923d1b8631a406e82bd19d212846db924099d348ec26c89a12b5a13b43088ce92481370e0d28e3117660ecc1d8858d1b9e48f426c8b2f2486374c1508381248e4e542fb850d0dae13b46e192409ba70b9c17585f698d306948f882a5165e490c923923b050e001401a81c71c0e07c40d782a10f3e0ca419587f301c6127c6344b2f87622ecc9238e31247606948f883b309b216346e99241165e48f41d49539074d374e2eb9247247613b416195ad24921ad427186d313512cbe14384a1165e122a5d9cdd3248e0ec45d9923f034a47c491d828708de11cc306820f27b617ec22092449767000c2078bb29ba711dc001847107f648fc23e8dd32486491c3068609041e1be40d291f124760a1c9ed81b10bf61e74922884b2a0e52349244dd387a2) (q (ReplayFast.packedGroup 6 0x37840098e2e8cb312d432c4e6d85c60442732c3430301106e16f841a96b70bf4a2f8ce496971c14a8d86f10b1215642a04a2b96962d6a39cc739145619ba728c3db0be9391606e810e9c67545c2464e318b0e4d12708cdc324b6498425290e89b87370ca4590ec9b87129c25192729a8f02246a3808c9b17199444a47e986161fa2692c4810ca533a62b58168976715a40b447e985a61f723b4c0d902cd1a4e13880b08cb3196424d44b38a2e1b4a1dcc6570d0a19fc28b82eb0db10a5e22793e881f711bc239860881970a5ca9283b9019603ec2ac849109662f121dcc29704330864a1b42979c62032c07d81d70ed2032c07d85591c6254da0ebc5590a1216141c940fb8196147c718829701f613642c283b92482123c40b933503ae0e4c2ae87e883af032c28f80fb09b20ee4920848f102e4cd40eb8693034a47c45d981af038e33a25d9c0cb0a3e03ec26c83b92482123c40b933503ae1a4c71881a523e211f45d94cf788fa1832674c64b0be92ece0d881af041e071c30693010be90ee62e98e3101f6075c14b80cb0772369c2c2864b0e0a182c342860926022f040ecd3770be9075e06581d7248214b40eb924117661e749948693247609dc0ec95ac976738c414b80cb01f616141c981a523e2490c34981af038e076c79e83d30066207623a83b08e7f19fc195829e83b313b407d41d7819603ec2c284d9052e1a4c28f83b92476174c242848f10421f3413b82ab03ae19fc27886df0d59075e349923b0196147c07d84d9091e20843e6827704f20cd440b933519a206948f892430b0a0a5c1dc8e2f1c6638c45d9855d0cf20e4c39f82f10db21a2434f8997036206bc18681d703b220743ee923f1126440c38a4bb385ea03ec14b83b90ba61a1417586d90d3e1bc240ec1a523e2076c79e83d3087a0ec23f4c693019606948f8855b176503ee14b86930196147c718923b034a47c42e98005093249043f4952507660e4c685855d1d264e340d8879f19a2123c07d914a8fd31da4065473f8d26032c1dc85d3000a1a14072898b11a2157487284a3018648f447983ab066210a40b542978772174c0d2873f0cfe0a5c341832b053e0b7c3f4924119d21abc40e4ce98fd249042e983b90e7e1a0c14b81a50cfe0cac14f82e705d243942da85bd1c62142ca7483a91ba63cf491e9243077a128c4e247e98ba600143f442978ba6001414b87e989c6126214bc73f0b6a16f434980cb0a3e38c40d291f124820a5c26c850f0a16123c40b9335035e071c2fb94e92486076c79e4297a4820ee400285d30fd20a5c39f881d0feb1aaca9f86ae8e7f0ee42e980050a1a1b0c24c873e8fd34fdc34143ef880a0fba3b4c58707691cfe40e92408d2706948f8923b050a439413e83b90ba64d2c259c0cb0a3e0ee47188003093e156426584bd098648f4920935508021c1430484b3247e10147ef869307261504240815900cd1a4e065923b0a721fd48d944b38fd214dc3b440cb8772174c06584b304fa1a4a259c73f247606948f885d309661bd417a8e93266d2ece74981b090c7174c349c7050d01033623e860881971cfc1dc923b01960edc06683ab247a1a4c13e86791766276c1cd8863263d2ece34982eb077219e439f80cd075648f4065851700060ff491f8e31034a10147ef86110c120874a9185e908fa4de436c921507262c760af856c8d27174c06683b909661a12066c0030e7e0ff491f83b90cc248ec0d291f1093e19dc33d80cd13aa276c4c388630a920a1413f82811362439426584bd247a490498385290e0646cc445888f0c6217e40a988fb01b6048c46c886d123503361dc867b0cee127c0658517076e000c39f83fd247e38c406690e50992132c25e923d248210147ef94d50c22182426c821d0bd211f49bc912d0725033624f80030e7e0ff491f83b91c6248ec0d291f10ba60014142898f132a0fac43189890d26490429482790f961f0c3b39335019a1a740d84693893a12d45e340cb80061cfc1fe923f077238c491d81a523e2174c00283b30a1a1a4c920849b10ee032c25a86770cf64394142898f0c120fac4c4858d0ed311cc1c946938766136435983b92476174c3b49249163a122c24f87050d0a1bbc37a827d0e260bd434993ed04f12c763b492490766136435983b90ba6206443586930e261f1a3b4c3b907661a7c2e987c68e7f174c002873f093a49043b4881c937b17dc2f8826f272920ce1a982be8ed30ee42e987c709662c743b485d3000a1cfc24e9241077238c40d289fd1406121c4f98833137a1c7ca9283930d86130c34086af063e33da597d51d27720ffa52cc6810cfe1abc19482df14b12c7637c85d30dea1be42e986ef069e174c37780050e7e127492083b9103a1c7c58e86811a4a1aba58ec7690e7e0ee471886c32a4a0e4a40ed14b2476492416195ad09ba268a3b4c5610ad200142e9873f093a4904444923d0ed227b425185671406240c1dc923b0cc21a6c3fac12122951da620c923f034a1cfc2b08889247a174c1dc85670cfe1a14175827d0ad248ec002849d24821004330852923664e7c18182f5053e09e405f87cb0fe60e7c24389010d3627f239fc5d3000a1cfc2b08e170ace174c1dc867f0b7a16cc37787638d3e13c239fc4d908020ee491d81a523e2174c39f80cb24821d8c13e828521ca07e491e9307093e) (ReplayFast.packedGroup 6 0x14fc09c4017802e05ee1fa8d92802f1ce400b86610b9217342e18495008e36746de84d702f628841b5842c9443067c0d08ca716a20304565417b8cc2005c39c84951b3a36f42e485c309ae05ec0cf804b14422ca23bbc36b1bd51ce600b8de9033e068424f84a72b3112566bd80171bd200e402d40178346067c39c8d93002e35ec01c93d6802f1ce46c98a7b093e005c6f68ae91b7a28cc52b80590a3e12545938dd918321dda593c19d033e2cc252bc7391b26005c52b8dec94f729ec39c8d9294f72e3c00b8ded15d236f40ce819f0342379c1448a57164e030c53d8b3d15412c9e0cf8b271833379c6f18d6f05fa376252bca5707060dec0018d61060d2e3e00b8ded0e72364c519898b14ae06745c7819f1652326c59ec1171bb202ec598c03f026d295e1c1837b27820c1a519cae91b7a28861448de68e7306840d18738802f068c0d080170e73002403e8d5682f7068c0cf81a114ae28cc0608a20802f379c2e18ae90cc2172424284d11b7a12941c481a3033a06841448b8f14ae2a9c598817b1bb6005c65687390db6007ca378d5682f72ba46de84a50b8619842e4848509a206841448aa71662068c52b819d171e06e41d48367002e32b20b8c7f700e1005e28382dd051212940b888210f9a500c13c8017066a041460c817a82e3141c16e848b091a15c40be878f0c6205c2574c19f07060dec0d080e9167a2a7424f84bb000237646f68de715d206ec1078da5091a147c6b24da58346067440d930d07ea364c0448de3044e0bf41034ae99bce06840cf80e9097637b454e8dd9093e376c1438da5035e06740cf879f0f3a3344994848d1c6609e408e8ae89b4b068c0d081c7005e53ec6ee4d9d8b92067c2e181a101d2133405c8b3c9b23004c71c4bcf850e2ce23d7c7af150e002c6ee4a87801a1eba396c19d033e1cb2521cbcf14860084543473788021cda02dc1a3033e2e7402d80669afb08549934d5f87060dec29d8059060e357c6b04d6f807e35826b3c2b32805357e1c1837b00860c1a437c28510dd354e0cf81a10976038a5d8c415074d2e5e1c4819f0706068413e82a3299a36ca598c19d033e2ca45c78119022e36ca30ec65b0c391f8e3f18cc701de2e5a3f1c0f301da2ec2396c03f0271131e2ff820880e3357c1fa84c717a601c459887e3098e083c6b38da51b5e359c6d88da90bfe36843968d911ade10bca828d531bdd35be1da84d92a0a4ed497f8db89acf068c0ce8d6388a6022a3f1c1a3033a0e341bd82411b6a00fc04445bb8b760e0c2e1837b0fc52cc66af83f5166201c601f80709ac306740cf8b829abf0dec26385bb0706170c18380590a822f4e32f861c96630e341bd86130482068c0ce808900e1131e1c1838d044a131c5b28b30971317f4a184b658346067c00080669663131c1c68383044a068c0cf8067000600ec2ea87758b76170c32f85410ee904c609882088fdf07cc2fa44c780a60e341c1822508521fbc2638d628fdf014c1c1838d044a10a4a7847e3860e5772263c1a3034200c40178389071a0f640fa43f58022003c6ee40738cb62d92038cd9300263682029c395033a067c1c185cd0b860dec02d842d00a601c41f983f500b201cc1fbc139060d01ce39d8073017637b40058d6680e701641c1837b060d01c602981a3033a01c4000808b29e600240088d5e80e3170c2e6839500b610b41c68383044a06941bd800709b60fdc6b2405380a6016c1c1838d25fe0892029c05b0b8617341ca842d0802131c2e485c3072a135c107819d06f62cc4a8183b707361fbc3a9836b02f22f4c25387e31b023684029807100e62e223f1c36b00221f8a5e9ce4d002236e2598c38907060e341bd8dc500220dac6c844c7871a0e0c1128b31053a131c59e4b319662131e39d80b9098d2cc60d181a1167a381c017405b8442016a3d7cd5f0026355a263ce41002637b202dc05b0802107430284c68eeb17242dd819d070617341bd80590eea0c1a02dc5c30b9a0e541f4842d00b61814110820f08020dec3d78bd302f218bc2178b311c3a387cab28d9c9663083c1c48383071a0dec59881f31ade4da46b094fd077a0edc2fa8e5e9adf17fc6aa8d5385ea35f402c4bd38b8617341ca83e9085a016c0d1819d011610042e685c3072a0fa4216822100b6114c3d7c1a3033a0e341bd82410112083c1c4838d17a62cc40f987ae97a7387c71495631b391ebe2dd85cd07d2115c1c6837b04820e241c187af1cc235849b48da5086608dc0e68bd28f5f17fc6a995631ade3924a1987af2835354e6da8d531b4208c4a1094329663083c59844c7841e389459884c69acb0c1c02c4b318346068459844c79aca38941c4838d03e638f4a7e83b7077a17d474644c18982131c1c953618ad605aa99ec26703f54cde2c684f0a63f144c9fb4e458a2a3912988c26d01694a96284856307254a262bf872f04ba185c9c0410f85d20364087526d87d6151c417c8350a5720bc29552678b2a0ed20bbc5dd02ee34f2896d103000e23340ff88cea207235400350ad865a0892818c47b085940861348224a01324640034e9b922e001a742c263047d39fe19183069767017c5d942a985520eba6e8d3e30d7d372e23d860c8d2712043494dc99b9239fc6e584a71d3537266e88dc9094a3a126e8c4a109463742748c519076538be1ba82bc9bc3)))) (q (q (ReplayFast.packedGroup 6 0x150c598869b13e6230c504846d0e6a1bbc5cb876313f92e5e2b8848709ea356441b4b6d860e54d2598c0050b66000c08a811b02320c1c0c68e9a90a716fc2de85b31206242447688a311e224142368bbb111a1d3442d86391a7a214c309861b11f2175c47e83e708ae0054037809e81bb06942b0856301ba011c59883270cb31824135822481bb156432c85650ac615840018af30b7a16cc0d280dd0c22182433084c90cf6548c193826b06ee0ba416f822500ce2db44818909118e241c47a8bbb11164e2c2d686890d1e13c44804b6d8cc216fc2d985430ba60014001819716ca2db44ed8a03141a1ccc283939f060e045409c8b9d0ddd2db63308543063a1c0c44785f902aa0454183939e96cb001400188e111ce0c74381888f0bf2055408a811b060e440a06ec1a5054a037405f85590cb22d942b285630ac2000c57986110c120c9c9b78e0704d60ddc16482eb05be08940338b6d178e2f045cb88e6978f2e5c5064bc1832e16fc2d985d3000a000c3998507172e276c50186ef0dea0c1c08a8139173b2e045c789e6972f42e421a4b6d8b7e16cc2a185d3000a000c481890911f6231c476890711ea1cc40cc850716da222c380831111ee0c1c08a81390dde2e0447e8b8f8106188c22b4b818ae62df622d926c96db141c2df85bd0b664e2c31881070206005401280f311f224041f384f10bae1a2435e46598ba600140d294530cb20a925b2c5bf0b66069425f801705492cf62948b37a172054a598c563165f15843084127834a049a594cb4302a6254408a8af1869a528a574d0c121e60ac48874ae58ba600140d285bd0b6a536c4ac8af10a1a142c28784e712c20ec44a988cd05862ba44a78ae50b8600c413681f506ee0b9c0c88d2f129a1a0c4878667018a03b48604af1a9b6510c2e981a512b60ecc28b83d70a3225840fb88cd125a2bfc59486af129e2bc434780f30bb6461478a93cd22912ca61d9851705be2c9e2e982c3057a0d543554aff834a07dc49688cd12c225642e98005129a1a0c0728667018a293c87081db22392bc628c88cd0a2e25844ad85d30d5e253c34780f323392ba62288443033e536ca21895908a64f2c153850d0a1e139c4a98961119a0b0c4a78ae50b8600c463e826d010610b4329890f12aa257c07683970bb245fa572c1a503ee24b42ef802515973d1c7c582b31ec92a5e16d85db0d792a1eab4845694f7046c06b4a7587020e1c1514a71876a54942c3819e94db08540d84a578ad60cc40b34a4f947e3cb479c82891dd128fe51f8f69051e3bba51fc287050a3bea51ccf891e6a0a1c7b24a3388de0f6c1d34a278b1a0e9c237839294431c3c3424055834a559c0f680d100aa203a50ec3a7142f10841c9480f87b200ca403c47108fa541a2f3c9c10ba913060e985e6802f005c26047f7802e4a923d7c017165d1dde00b8b6c83af005c0eb441b802e106a3bac0172a6d1d0e00b8bc08e73005c9ef4411802e1042396c01714e9173e00b880e8b9b005c59b44bf802e12fa20bc017082d172600b8afe843f005c10f45c3802e53a229dc0172601125600b8e9887eb005c3a14057802e015a1c9c0171b9d0e3600b8db68713005c6d34383802e368a1b5c0171a150a9e00b8bc68437005c63941a3802e4ee20d0c0170b9d067e00b8392833b005c153417b89b235e20b8c415075503ae3978341058902e603084c480fb086c13781b680e317eca04405ba60614ec00083fe802f068400b81a300fa1eba029c8af037a22aa00bc3830b86173400b842d0712016c01d80010eea014c05c85d4802f005c0b8817b06d605c400b81a3033e0684038806d033a361407585c9071a012c0278a16871b068c0cf81a10b9229b40268a12833b05c40d1819f00da06746c24171802e003c1c687e502e20dac6cb4171871a005c0b880411abe0fd46d84171871a3a2c0b8836b1b6105c61c68017024205c21fac1211b510e361fa80710346067c036838d002d0fd624a840507e9125600b80710b9203ac0cec19d092917260cf81a114e2068c0d08a97009228722ddc20f272d06760d1819d033e16ec5788049147d16ee0d1819d033e013c0268a26892b068c0ce819f17022b940258a3887eb005c0098e3c871b004c6c043899b22005a1c1c017001e005c009836b1b410dee10a87b282f7003c6d6417186d636a202cc77b1d3d005e02c8401002e00045b28d7b02e237a4202873b1bd63a2c6f64171834606846ee807d150d005e0b880171be201642008071272d05c66f380171be205c46bd80590346067c1c1837b092a37649d383070b9222c402588f680b305ec02c877682e3068c0cf87f7007a016c6f44059802e37c41f4807100b24e9c05cc0031739016602c80b91b260fa40388de3034606741c6837b1bba08fc1178a4f19062df202cc0b91bce378c0d1819d02e2016428f8df926c6201c17e87471bb2131c01f955e82e3068c0ce838306f60bd41838d55007e53ba05ccd7b1bc6005c6f8821525fe376a00bc0171af602e401c817a8173068c0cf805b173a05c46f440178e7237ac1c4801704fa067c0d08de707ea37642dd85c90172354c13c80e31bd21f2c24f840528d90fd61c4801707ea364c6f38661016e1cb45938d6f0a3e0bd45cb8dec8e730fd41b58d928b930bf46f143898cc20e0c00b8389054512560ce819f0086) (q (ReplayFast.packedGroup 6 0x16cc2e9800500062ea4297849f15e615842ac8c7303520a1492a91b5249a1a0425f813f0272184430485ff24960bd4190834d04d6082c0ce87b50dde1b343f98653073a188c6674c7380e6150c2e9899511e60c74381888f0bf205540238215129a19645e0c3210de914be05f80730ba6001434291c124aa0a144c5852f1c2e1094708452f80e6174c34283ab0ada14bc7084ba98c8e02fc03985bd0b66174c08a8ba9050a0bf44798983028a29e4342898b1fda1d0c213856d0a5a384253cc5d30ac21564377834f14f12ea605f80730ba6000c92a86850d0212d45798559249e49342948903131e030417d88e08c8f01cc323870f17262cbc92a84c921cd2e4e2e980050d0a039c8794b2f85fa1c3c001849f15e61584308820f10a643cc87584b50bfe43b4672852926b1214e2ac800315e61c3c2df85b30992005c25b926124e649ac2948903140657143a8470f80e6001442986110e82439c07390e700e616fc2d9854300062bcc2ac924d002e12dc2ff924b249e353429484051206280c4c783150e1d1d0603982fd050e1d044c1804701b9191e2e986470ffa2124429865906422cbc2ac86f496630a1c4c14b2f8cc201cc00280e7075615b486390e721d214bc1438dc31315214e33080730ba600142b08e17084a039c70890e7050e262a424c073109208544a689630cd22cbc4ac484980e600147d586110ac2039a3fec04700e616f42d9800500061d0c0358609044609ac3a091b521ce21240708559027204fc1a6819d02121de63fe914c8e8301cc2a18287132a23cc18e870fa172055a323c5bd0b66000c323874300d6083c111870f17521822387c0730ba60014001870f21e6431c3428af30ab243ac09f85ff0e811c3e03985bf0b66001400180e101ce132400b849f15e6156493091c124d604e409f85ff069a0bd4105819d0f6a04243f98f4b003a0e72323c0730ba60014001870f21e6431c34285610ab2191a387c073000a000c07384c90ac215648e086478c220eb609f80dd86421962039c5bd0b66174c0d2827d01ba0eb438787790cc219fc1758b311726156ca9a86ef05ea0c7c1a7829f060e067405f811510a601cc323860b0e861064321864d04de25745e08feb1fc254f413c4bc1839e401480685ff190a3f1a4aec9470d3623b2323c70f075a182c4298b930ef254d418f85d30e1e037433f82eb0ab61bbc1a7819d060e0bd459883ad04fa09c49c88ff10832190c13c8ff32bae3fe2039c853172616f42d981a500e61d0c7eb407380e6214c5c985bd0b6606943a18fd880e7214c5c9855b0ef254d418f870f0ba61bbc1a780dd0cfe0bac0ce82f5075a09f42de85b3034a09e43e680730e862e347ed407380e61b64323860a90a7037459881a50ba61c3c3bc867f05d62e4ca9a831f053e156c377834f033a0c1c17a895d075a09f42d98bc1042a214c8f9841923ee09e42ff933090a7045405f8852978302fc2e98bc10cfd306600991389783032c08a88538ba61bbc330860b0c8609c4132826f26ca1a8442980490d36230a594c6a70b6125761d6870f12c62cc4477831d1726156c4ae85d301ba1de433f82eb0cc2150c0028003034a54d437785b1063e0d3c447829f060e17e405f8b2902712e760088182972f277448d896f29ee01bc03a80b111692cc638783ad16611de638783ad0ef22cc62b486109373073c9f3477981ba22243bc8b31034a0374152800501c60ba4150831f06120e041ba870f075a16f42d985d300062e4c70b855b140604fc4ae89ed13721d0c39880bf0b66150c5cb88bd0092221c2fc888f0e062e7408b818d12452e767e984a11fa92e5e0cb80bf0b7e16cc2a180b5004e0af40c68941134a248c1298335059a045c5cac3730bf2054a5c9c3ad0e1e18423bccb310e1e0eb43bc890296db01d44784b31834a0374152800501c60ba4150831f0e1e174c28f86f4963b27cc4da90b916851c3e06e8005034a0cac2b5870f054a2e54150485391da23d40de88f0901723fc1cb88fa805b00b49ca476392b2013c4e944af8092012c4aa43ad895e1c3c1d644af864e037400281a5054a4dbc1c382e9172608921d6c32701ba174c0d2867f05d60a7c257851f075a2c7432c43ad864e16f42d981a5075a1d0c11243ad81ba1d8c0d283270ba619fc175829f017e12bc302880b075a16cc2de8742875b099c12f8269032e19842a1875113e6282446189470e6a11b45cb89fd10a60eb44e780330bea008c2ee8ec090a725f44618a09000618bc4f3808d00f2186c7cf480b8c0a15a4257851f0cc20c9c2de85b3034a1d0c212841926ee4084112824904be214a257c80b095e15a42ad8902895f069419385d301ba19fc175829f017e19843b18543000a000c1d5865902be019c07188ff11f618245b684af11f1202e0d283270ba6037433f82eb053e02fc33087630a860014001814301c62cc450189f30ab64e6c4ed865900ce18245b689cf095f13f41cb8865095e20944054b6d8b7e16f401485e907cd19660d2865896631d443b1c327034a011c9bb9021044a0de41248387024e097c13582a1017e198438786090ad2156c212841910a61d8c501869b022a2db23b1c327008e4ddc0d29021044a0de4124825f04d60e1c15086610e1e18242b4855b084a1064429819701ba049c00285d31c2e19fc05f85bd0b66) (ReplayFast.packedGroup 6 0x273c01385d70bd6230c506868108d6140c2928285051e031c4f9856113b6019c02590068a4b0b5c46183150a86149435f887526b629a444389db0c0a258a292c73311860c542a18003050e199c4f98af30ac215644ed80671406012c7d7900115c212dc29290028d7314bc385811b01ba09bc18a80730a8600140d280e111ce0b5406086b9272a07d400a85d70bd6283428380d7020e21a431f8773042a21f44b186bf0c0a1d0443c870e8d7314bc08d870b11ce030416a800500e6038406e85d306fe0b8417789ab141a1a0428386b9221e43cc15882b31b2a4ffc35d46b98a0e030416a83150a860694143866721ce27cc2b08611041e19642f18047221a21a431f801503ed046e06e826f0a5e1c2c03985d3000a069408d85d703ea0ddc1bf82ef05da1a0407086ed0efe199433489f10ac2184435c8bc68eff06943a8869b221e011c10a811505fa089418389508ddb150c14780c1018e23742b085590c222d9435cc0470cb1046e06e826f0e1601cc2e98005034a046c0fa82ef05da1a0407085278a4e0a1414792c88a4f4474143910a82371cc406e826f0a5e0c5438580730a86174c2f585ed0d021ae44e6811b086e222c446888f0c6220342fc852713b215844f88605018e258410a81568a4f17e418a81970b7e150c231883d0dda10240aa88650a4e27c42ac8a008ddb011c02588c12622005401388e505aa513a08dc52f062a03740e385bf0a8616a427b84fd0a0a27ec4f888e503ae15841768a0113b24e5400a8027118210dc025888d111e1d3440685f9014210240aa82550bfe046c37646b9862a150c001885d0cca1a7444785030a0e13fc2fc88d7138a0bb42b093951382009c03388b3009629a414290068a5f0374039854311e614bc38589090d72175c2f585ed120e23e4281869c8d730374297870b0efe158403988f312120c5c35c826f0a86174c0028003034a07d40fb837705920b8417782ed002a184447a89070d02038446386590e02199428380670146222c11f8b35271618c44788e5d020a08bc15a92548eff2424137807311e616f42a185d3034a1a1447f83c710f6241c44582d709fe18c434e85d703ea07dc1768015118e1c4606281068d7309bc03988f30a8606941bf81f50bae17ac2f6890711f2140c34e871112111a7616b885d0cca3742297c0dd0b7a16cc2e981a50e160eb6304860b0ab61d0c1338bc10449037638580dc845b119431e40dd80e60eb429785610ab229e406e899511e624c418e81970392072c0e7869d00e6265439885430ba61bbc380834f111a224442d8de5045a259c12086130c4a18dc4c8469d80e623cc1bc83810c8f0c1c08a869c81bb29e429785590ac2000c57983ad0a8603740e481cb039e18442df85b30a86174c00280030642196402380670dde09a41a7819d060e182408a8139163a0a141438281165e05543a8877f0f06276c50188112716191c32987610d121b1c35c8a0c8c8f184c312862312fa191c4f34b2f8c1216fc2d98543121223ec4818701110a222c408938b165e194c30986250c4623c447e8647845e191a597c63f0ec21a2436386b9120d2c7630485bf0a862c7448488fb12061cc418b870127c22cbc31f824111e208c41168e7127312cbe32992b90c460fac47e4b1d8c12065c18a81550bf24d6c447843713b6280c58e863f0c464ae41f589e6963b09044be8231045a39cc9cc40dd8ba6251c476831701ba184419086ef0e020d3c44783070bf204540aa40dd808e085406e892c94f314bc415c5591625191e2b985ab88b60fac21c452f875a01cc2a1800501ce14bc2d5864713e623fc49e898b039e06a4143910b12b220ac58e89ed0ab6182431f88798bc64432429c33310f120ae18e83210ffa045459b47fda6ce0c1c4d0834b037a25ca323c5ab0a5e01cc00280e70ba6191c4449105094244243c4c52d0935191e2d5852f00e6174c34283ad0b7a150c143899511e624c418e8663132607044c0836128ca1a844c68689132e13d42bd828700264e3410a84e102ae1e2441545ab8a5e01cc00280e7051e265463988f28a5f0eb4039852f0b5624c447680c7127916ae039800501ce07240e581cf0c8e16ac4ca80c713e516ae0cb80730b7a150c398831d0e062234448885b1bca0ccc11688530ffa0a14157898b1302030c2d588d08ffb174c34292c90ffa0904424944890a7259c06389729093097c12047fd8c2618fc31b8991018e27ba323c1cf039a072c0e48073000a039c2e9868511e6242447f81a9062e0a1451f873110f623bc73b92c9112251bc6f292b5066608b425188f12586097c1208e170c7e1822297c073000a039c1d680730ba61a1400990c0875b01cc2978931128e23b41d6893d018e19a45c943ad80e614bc4988947062e23b42df85b30a86000c57985610ab224e44a083ad0e06223c2fc8647050a495492684bf096a492c92784050a520552323c54300e614bc4988947062e0eb4381888f0bf215644a088ed12ba2cbc5a1885321cd0eb62ac8561000a000c147870f050e1ff48da83ad109114be03986470a5e0a3c4ca88f3190615645d4898f022a046c53c8982990702fc0398c739316198c061899305f623425d4c5d30ab21bd42b0807311e629e434ec073130e265418e854306061a7421b894d111e19642fc804702a914be32380730b7e))) (q (ReplayFast.packedGroup 6 0x4e40398b8f022623f448488fb07d615cc18b882c822701cc01685630ac2047c2a1831502aa1e142fc880d111e10dc4ed89e707d6116c2044073805a15942b18559023e150c5018903062e398a016c70b034a01cc2e98685005a044ca2b91fe82270584089815b02ba10ac2b6415b80e6001408980e7034a00b40b085d30d0a05742138175023e056c28f8163136a088c298828b2426484490785ff1cf90a2e14482fd2189088e08f81a5005a058403980050226039c2e9868502ba109c0ba89f3062e150c47f8047022a398a0b1c00302c20574089855b00d601cc00280e702c6069401685d30d0a109c0ba811f13e619944f885bd064218241e3893d0a661ff20b1c11f005a069498591f282c3174c002878882bb01cc002811301ce0b042e98685023e00b42de81a502ba156c9cd817513e623fc4e987630e620c5c33281970096196430489f111720dd41bf8321078e0d7c36d89b5127a00542eb863f05a621244b98337049a2daa0aec15b00e6001408980e70ba61a1408f802d0a8606942b6840102ba05844f988ff062e1064212816321b62cf486c4163823e00b40d282892426484490785ff0731058601681a505150576501866913d9044e2e980730d0a047c01681a50ad20eac0ae920f244a0a2408990d682bb174c002855f093615a41d580730d0a00b40d2822302c205d44e9840502ba0b047ee415d8abe174c0b1815d2a210b0608f802d034a3ea41448fd882c315a4089c11302c20e22111c0030abe15a41fe85d300e61a1408f802d034a484491582890c12184486c826b022642b20adc5d300e61a1408f802d000a0694901920d0512434c08980e702c215a41c4411f823e00b403985d3000a06942b3855d0ac615ac1d5849b1316039c3838174823f00b403985d3000a069408f86851316088c2b4855f0756126c0ba815b02c25442111c073023e262c2e98685005a00140d280e70446047c039800501ce262c2e98685005a069424d856d051710940ba4223a73614b40bace43243e48c425390da823f156458980730aca23cc2b08559023d057e3538152822701cc0028b4082130044840402d80e616fc2d98005000600b4065811302be2bcc2b085630aca156416080bf0992005c25b80e1096a0a1c9419281250a1824308826b02ea14a48e2813f02720e0c29282ed0212019c7078f4f0106073449d83eb127105d6308860904d60a2c14380cb1206280c4ea8665080a28047f8817505e2088c4a08e530392214a25ac6110c1209ac05f80cb0ba61bd437783210a4a0d3c1d6819d060e042408a8f5b039a2572160c15f0ab215942b1856100062bcc0168113019601cc2e980050c12184413582c1050a0a1c68690fb0d0212d487e86470cb2011c3768529219204fc1c182ef0d9a25740e790fe8ddb240c3a88a028c8f0c849cf42c182be158c2b0802d0c2215642e990f70dea0c840af85590ba6158c0168113051e4a2c03986f50dde0d3c34085610c22182413585650196067417782f10d9a1bb494381cf11d9057e016811302be0b04686928b051e43da160c0730ba628820afc073000a057a089c073000a0b04089815f81ce057c0b085690ad60e2632c8610822701cc16085d3071228840894389858216fc2de85d3000a191c1c4849a8c8f01cc160898b111214be6bf9291094a43e2160c0730ac2158c2b2855911e62c4c08fc2c10c21044e2e9800502264a9c70b852f0936159408f452f8b7e16f41c4411f80e623cc2e985630ab2047c308411380e6174c08985610ac615942ac861111e6047e16086f4822701cc4c5888901bb341c94b402d80e6150c2e980050006069401681430aca15a42af856b0d0a0eac24d83fd0c121844135820f215a011c0af805d02ba03744c5898f0226047c29784a3222614a4867452fa5aa14a48f0411fa5864b948f385ff16b5044e016856900e6150c0a185650abe15ac2e986850c22083c0d2860904d642b4023815f00ba057406e8987115a119c1d580050936262c70889950b7a198c4c983c7126207240e681cf01421d6440488650816261425084a70bd2445206ec00307fa174c002849b0756037414782872212441488390cb0a5212844f640dd80060ff42e980050936044c08f80dd25860a1488c40dd8a52037208fd0cf050a475a089d113050a4af206eca0313da275445e83170e06119c446880d0812102c2ff84a3221e433c67282fd0f6a1dec08f402d805a14bc38580dd0ac2156430881130583174c19086ef069e191a089c70b10560376297870b00e600b44ca80dd0b7a174c0d286851112262c08982670582089408d837506fe07d43878609130e0f1c2f6863f132626141208663072e259c930823125bd1c3e2ad8b128d73140416e866311290b06039898b0ba61a144ca85bd0b66011c3a18609075a0f1c160411380e600b44c585d30a5e1c2c342899501ba16f4305894d02260f1c10a82c191a2264c06186630ea1046e0d282670235044e039802d01ba001407382c1130a16f41768113004e22b423580151316174c297870b0d0a265418e85430c1625341e382150422264c050866327ca1d62292c1a502370c84112402d8e160374016811a875b0bb4001806b00ce099c0139394823716f42d985d3034a0eb2016c52f0e16037403985d300060694137811b0d720bb4016939503ea) (q (ReplayFast.packedGroup 6 0x11d422c82f109722362066c02d1292068c2c984410e55027e36285d305de0bac1f3809f127615fc2bc8573129224fc4a086df0b4a1a1204fc6cf005a0f9c2b7819f0b42167c2cc866105d60b94164809f130226242bf8573132e263c37586df1306265419a83110e0622441d88de508fe0964456409f86ee0b2417882e505d60bbc33086cd0d8a1e141f381d50d9e00b42b7819f06fe214c066857f013d03364e28005133e09d440689b301c20c1c097812313c215dc48e409f8d9a1e1417282ef07ce1b3c016856f033e0b2417882eb0cc2075442989c50b3a166c00181a506fe0e1c2b983b108fe11dc44480cd07f6096405f9401020e011c3b882250e9a027c037843100f24ea44ae8f3090a70694012801f0816214c2bf8573111211fc44a89d1139209d437589ae911322bc46288bd04ea1bac4584853938611fc45b470783a60acc91b440b99a607340ed925083ab16842cf8599000a000c0d288d311a2232c46d857f0ae623a447086eb0dbe440c4738275066a0c2c4e2870319a622440ea8de487cf1e1436286cd0d9e00140d282ef05d60b94178837f070e214c20588d311a2232c45088db08c212e446c8707119a08940318429084603841f3880d0f7b008c46b470785e2102c42988db1142118425c88d905d61e1436686cf0ba61c1c342936b07611c1e17782f10816232c17588d10352214c46d88a108c212e446c82e511a61e1436286cd0d9e00141bf867701ca237438387bd101b29e44e247bd8046235c23b88888f1343440e990dc8e0f00b40d2816b118e058c0248fa889730bc417788cb05d6234417288d30cc21c14450825903360694164837f070e239c39883170aa612e44668225008e1c0c44688910e9a379404e833d00de4ea446744b988023a4a205c8530f0a1b343678661034a0bbc17582f105920dfc1c383b1097224c449d88a708c21c1c112892d062609543c48939009a1ef433b840a8f7b24c4016800501ca24f40b58501018a15344768d7715c11e260168477033e0f9c1d083b5127a14ec2c8858f0a02250448689490a8a1ef2383c2ef097224ec42988a708c20ec43c286cd0d9e1c1c50189388e0f011c17782eb12621e1436686cf0cc21c14205c4010c12102c4a344b989720ec442987850d9a1b3c33082eb05ca0dfc1c38377003e22bc45688b70f12011c50188b508b61c1c33b88c30c12102e18b855308fa1c0c1f3888d072a20342054a0388ee4e8a3c4c8ad0ba6069411288a90352334c13a88b1060e1f4c3c488b51c6a4d2a3c4c401272d12e61d888530f0a1b1436686cf000a0bac17880cd01ca12f426583e70b6e525ca9240cd8f0a1b1436686cf05de0bac17282c906fe033433b84b9126624c449e8a79018a3bba25cc1a5138a12e453c8a691342031477b81cf1dd112e64e2802d130222b44c48a031316118412c8f4d1dd6140415a80c3020a23cc3b8816b0e9a5512066c5d30d0a288425c878908ee033253cc1a514d20acc5008f3a94d3069479482851dd5288601684cf005a174c1da943703ae1f3e3e7819e938b06944e24a0d8042229a501c1a5130224c456582b3039e3cea500c28505663bf24edc1cf1dd527164e28f2c93ab007c01288b28ef724c44c288f3131600943bd49c59e7e073c7b249c1822e44a24aec92f0352252a429c7850d9a1b3c1c3885308f6222405a490385620acc8614895926600944cd4889a7460ec2429c853076121f649980f3127d21e643c89a301da248243cc0ef01e6245243ac1cd1dc9217606280c111fd214e3c286cd0d9e00b42e9847f033e0f9c1da83ab0b0a163c415c6770ddd1e1636782ef05e21e1433b882a905b02149d4482b805a00d4017847f033e1ff62e987fd0ba60ed42c385930ddd1ff62c287cf8b1e1bba3c4c02d033e0ef426747858ba60bac9a5477f919606f4467477b91a21f3c4c14741929e017447a470f9296017447847078ba64d2a376c30f06320c5460e46a7980a15345fd45b385f2160c2d9464784de00b40d2850f05da067c32281f48b670bf4096c17f025a1c5a2b6c73504b61f722b5c57d0b0627fa2b4c66705ae1aea2b3c1a501b20a7a2b2c5650b1a004c1ccc399076515960098399076115762e983b50b0a163c2ae82430c56099411f834b0ded15761da858f085618cc2b2908b21560ec4118855c8acb0ed42c78633085608bc4b8843325960ec42aec3990586150e1588968896f174c00284b68a6752fc0c644c984c208fa25bc5110a16126225ac02d07660ec42c68441033d119e2ff842b8196004c8b5442788ee0ec2204c42907550f1e2e980050932161424d43bd8ba6001427483b50b0e12721ccd16b0bfe0e648ad81a5229200b40018011001a40e478a873907a60f641da819f233a1644045884301464cd46a18fca8733456c1eb800d1e290e260d280150042007c4c289310bde07da160c4670aa6027438093e10eb10a2e2438e810951088e0d28015039a07dc4984163818e031446341618ba6069415282e90e7d057623b84790be1056e0d290d1002642ba085c0050216038a08fc1a521a2435c77490dd077a074c49b4113928625142ec893680e7099c9ca402d805a15842b1811300e61842089c02d0ac620aa039c003005a2bcc2b285630ac2156408f85bf0b66150c2e980050642182432c86ef008e019c1a78307022a) (ReplayFast.packedGroup 6 0x235c30d802311c6120445048d9804a27544b684810c36272a444c8db004a270a42ac0cb034a1e142fe840b000611fc046885510fb233c00f88aa90ab08d43f0d04f266641b23c2d27703b647f2203c8d3112a007c23f88ae85731dfc0de8025003e25b423f88aa81d716dc111809f034a0b941c383770a460ae41208707080e1b1c3958785037a03aa203c1a50a4628e44e2859d039e0ac4795823112d10ae600282f105ca0ae40d2809f05d6293c07285c50ba6101c369871d0d61101e2e285b7013e00b400182ef06ee1b1c322875f289a39449d4847f099a022ca54818c85731f8442a80eb8446027c172838706ee03ac203897f0572090242ac5c50b6e027c1bb869f0da6518c3954811934e125c45747e1834a027c29185c50b6e088c1bb8227037a1e1434f86d30ebe1caa3c2c2e501d626b23afc6450c5d148e2918f3e880f26b40e8c1a5138a148c158859c81d7027c0d28a4f017e088c17282f105920e1c1bb84071472271429181cf03a2356c79c8f2b050603ac38386410c5503ae30982410462233c4b482b101d618c408045239e960a1c79444078e5e027c0d2822305ca0bc4164838706ee175c15c82410e0e101c4b8899f11b60cf412681bd03323cfc7a582830fc1101e31086170c9625e215cc6450c55088e04f802d034a0bbc17582e505e20e1c1bb893105721e1446c86d3044624ec29185b7080e518c2e182410e5624bc4a486210e0f3cdc4088f668a470bbc111893b0f0a027c46c86d305720bc4465819905d624c41728933005a000c0d282c9070e067c2b787070bd2250c39a845f0ebe24fc43e84fb019a0414348876b0c6225243c588370b12165c1ff8941121a2224291833f02fd1d7e4a1893b119624cc0d2858f0b222524315890d0c2e03b48ba915705660332383c56f119624cc0d28035126e293c3838505017e163c2c88107129224343af876b068203b4a95878b00de060a111c8d90f0a0bac1778931013e0b9417888550445236615c82eb05de24c404f82e505e2143428b80350e0d21562e2847108e617d4369478585720bac177893105e2232c04f81a505ca0b241bf83870d921e14111847508e211cc2378459005e229c49b89430c1a293c282825d044a02fc02394008f0b1b24177802d05e21e1442a803508fe067c38f86c9005a1e1417882ef10aa00d423f819f05ca174c27786b09113463489f828722dd21563c286c905720bac1778931013e00b417282f10e0e20ac429c4ef033d20ae23f83b090230a1c7c6478585de1b2415c82eb1262027c01682e505e20e1c1bb802f0e0e1a7c3c2875f0b22067c406c47d07611d7e453802f1276232c4998003121a022c076871380ee3b2a383c8cb034a21f421ccf011e0e0a1c78942b985de0bc4465819905d624c41728933013e0b241bf838706ee1c4c383893b08721a243af847f08ee11f445389391286097439a87850d3e24fc43e84fb101a24d413a833506160ae2406c3070dd604545c089408f0b250c453893b000606944a4862b0c2e0904497808d00f22cfc82e475f91961c1c1d8443985de0bc446587130d8a027c36983d10bea24dc2408a0c880f175c49d85b708b2232c0cc8933034a0ddc49f887d0af213ec066869112921cac30986450c5e250ca2693a90e6a11fc23b806f114e24e412e94e710aa217c408875f107a10e4203809c8e271b1417582ef12620bc4172809f04460ed4362809f0e261b4c17782f105ca0bac4988223127600b40cf856f119624cc1c383770b22163c486894901da0cfc3c289370bd2250c3158617234245d415991568f0b243400a8003076e00842fa88a71a4601bc048818304821e4c309889d19bd1c4e17882e505de027c17589310d8a088c016819f0d9f13bc1da4223805a067c2e981a327aa088a362c50d14dd088e4658933005a06940cf81a30b2a16344a48879127e075634880cda2f2452414391a2813f00b42e9800505de0b9417886cf0d8a027c066871303aa24cc46582230e0e067c2c385950b1a250424e8879127e1a448cb8487105624f2383c47508e21b364538451804224da111c2ef05e2075446580cd013e1e1436286cf005a0b94228819f08b211d411184710a0a24da228c8cb126616542c68879127e1a4478a422383aa0bbc45382eb12620bc4465809f034a0b241bf838708e611bc4a1825d0c1a089430480470cee5004062893c83ab033404f87850d8a1b3436782eb05ca0bc416483870446114422c847508e211cc0ea89d50e0e16723aec9d5138a0694457899b134e096428285dd1e6a06a4142894f2802011c1124707938a06942cf899b134e17743ae85a1850a3cd22cfc2b505623d32228c02d033e16542c6845111a6232446f80f90b311146016819f0b1a165443c85990b3a007c4578451016516760d2859d1e1d16660d285991596167678081cf1e0516660d2840b07ce44dc25cc1db22a90f9e0e68706844700b40d2898111a20f9c0cf85950b1a28ac4c6869122b645241118f1487cf11d4238847313aa26141f38990819b027c3c286c50d9e0bbc17282f106ee033425c802d033e068c47489ad0b2a24ac1c38377089e114412080b312fe23140de8075003e3b4225cc37705ca0bbc36786cd0d8a1e1404f80cd0b6e11d4238847303aa275425a872b13a2282c4d683e78bba2b2a0eac09f08de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101c2fa81e303a222b44c883e70bba26121f3c2591e8e23640de89668573069446888e311ae177451c41e393aa1ef4450414b8446027c2e98005034a0bbc17582e505e21b2428685170a261b4498f8035075212642cc808108160f9c07f8101856a4e4a040c59f1389014e111802d01d60ae4029814b01022714080819f0d92167c2ce410180a6027c2da89ae8103052c02982b901d6088c04f802d0ba6069417782eb05ca0bc41bf8387005e00d428b84b3033e1a242b786170c6a194c30987290c661ac49d4808109d601bc05182250c76040446d89e912ae2474397831304a61eea080c2c902021b1c0cc80ed03c51b1e47488cd11921cbc1a0871b0626094c0ca937e820301bc016819f0ade06941648101119a2b840d4913a8203066408081e39256243c397834103c50406016833f03061e3c3c98631113a040438d80bf018a13444fa463b91a226244cb891306821c6c076956c8c2f0e1c1bb863b0d8e090430b88d1131226444b3861b037a455c07680f3122616444c646178c7609040d2877d0f4e185c0de80cb046a4184143906c8c2f25e430b89708f4f06943d380cb23e6413c2fe82750ffd1e9e0de871312f2185e30b871f12fd1df61c491fd242e0ac48a2438983c2073c97a8287258d07860f0927a8297014c15c80eb0446027c01681a505de0bac17282f1070e0ddc4698981133e06640a58523005e00d428b84b3033e0e244d3863b048225a430d927b23fa0786143925282970bc417288d30332267c175898100a60ae40758223013e00b40d282ef05920dfc1c3837703c200bc01a85170966067c1c489a70c7609044b4814b039e1b1c30d877d24151b1e1c383770c7609042e98003139202442cb86b08c771ca431543898d12267c0d282c906fe0e1c32986130e5218cc4d693a901021cbc0518915044a0d1c4a781e38e360c4c129937e83c3014c15c822300261672029c2b901d6088c04f8005034a0bbc17582e505e20b241c385d70d8e014c0f083890bd200d405a870711a626044cd8a4f0a0a02fc070810702861dc43a087a90352094c0f1438983c21b4436382b9013e18ec1c487078e0e514478a4389870e03ac02982f105ca0bac04f822305721b44363863b016600b40cf85d705920dfc469899f134e052c04083888c770f64a26414b834a26044d3896904b6052c42f88610bf21eb40f181a9129e089403080470e82267418a80c10aaa055a0f0c5d70572088c04f81a505de0bac17282f105920e1c1bb88891302267c29180350bd2269c12d845f03c21e9c42c863b0296184c120896891131b1c15c82ef05e22e8444449e192e2278c30c89e8931f0014001912c819f00b400284cd01ca384446e89f512e6033c4f5488991123cfa029c6c70572027c0d282ef05d60b94178802f00a63cfc29189811113167c781405381d600b4368819f0006014c045859107691c1e2cf82b71ed5014e11182e52752014c172822327521c4c17882ef0efe00bc075802d0da2067c2eb82b9013e069417582c906fe0e1c23087070bd222244c0896900f23b8476782871da9222612c81a5131e06f4527896d017e141408394010ee2011c3d4822512ba078a383c7130c5e1c1c4bc81bd134d1c4e4cf81bd12e11c1e0d28713130225a430d87068e2706944c781bd0e0e185c4bf858f0b2e21e438989108eff1dfc46942b981d6088c04f802d05de0b941788889033e0ae44f088d311b6228401188d7135e17a44718a6927521dfc5064a6980060e1c1bb808d011609042cb862a941b4ea4317887d0c3601e483549e181d600b4444819f0572088c04f82e505e2007c4ea88af116e26bc2f488bf076a163c2c889c90c56231445293a90c2e03b443e81bd22ad26be36786d2911314341da43e7834a102c46988dd07ce384215cc38701d6005405982b90ba60dfc1bb83890b2e29a21c4c63500060e1c1bb809127d2090215cc5b5070e03ac00a80b300de0e24111809f000a000c0d282ef05ca0bc41bf837713c21b4c20582b90d1222245708025112a272c13a8653141a26bc319861313a20c1c04083410e360454579900895c301bc002800306fe0e1c1bb88d311c609d43298a0d2206184c4748ae1060e0d0438d88c9022a2bce44e879329ed2b862e98a69830e162ca5349e1870e03ac00a80b313c228862f483b0941b000c1c383770b2e0244501c625048127864e483b4871300540758223013e00b417582e505e20e1c4688389004a22b44c280b30a2e067c15c85d713c217a44c849e18ade26244688981070e0ddc31a825b08be27244c680f313c2259c31781bd0c36455a4f0c06f0482020430989130c760cfc9f981829393000c1c383770b1e1644315824101210ae628b93bd0da503ae11182eb05e203ac15c88d107120094456847f130903ae1d882f105d60bbc20380eb11a20b944c085c508b2088c04f838706ee11fc23e88ad132209644c7824111b218ac2eb86d30d3e2634079859c931f22b44c4800312ce02340de80791da123661c3837727520904037861318d5101e017847f00690ae615c840728c6171404f88070da5101e15c82f105de088c2e2809f10aa101c36948558c8a17d2203c855080e275242ac8d700462284203c4812a0d0ae617882e505de088c203809f034a0e1c1bb82410572518420582750f0a215444488d9119e) (ReplayFast.packedGroup 6 0x32fc5568463072e031425445a78e5e0cec64687e88a8b1cbc2d38719113a227c6f2824b0b5e15142a3854d180d15165fe854517f116be397883d0f4e118c5fb8e9717a1169e19d834117b904a62bd872f0d4e1c6444e81290caa2f645eb854708c620f2094c1990b4e16bc54f8aa5154e0e5c094465584a615ec3538719113e1cbc6f2830d1542009432a46a786760d0464846558af61cbc38c8899113e18c46f28105061a03cc64845758e5e1a9c1298655196632a45548c9d0aea151c231819906760c343f346a78e5e2f845fd86a7151e30341a0846303321c4232ac31304a606a432a8cc119b22ac419d8575033226ba32ac72f0682195467f8cf1156e15d42a3846303321f9a32ac275241e486490984a109163544335463b8e5e18ec6638ca31a262b046758bed0332031412981a9052118ee397857b0c76324c64c8bd515460d0418682530332520a31dc63b17ca2f7c5f58b1717dd18ee189825303521bb431d8cc50caa2afa376ccc9158619560cc87b88c7715ec24392331c4e1a4465d833b135d03a658d8b110c7603a458a86550dda065c41b8a9b179a315461b802514f520de397857b1632118c54a883715322f2c3188b21804a041a58dcc31184e316462b8c4b1876310c6298275090e0e5c9584b1196222c566148c3d183e30fc6198b1718812c463978b11153631345e68c4718aa30940cc80250a9a118c2ba93f504352c46397857b1632118c58a80bf16222a56231872f072e15340948a95185e066425441298af61cbc1a086911d1204a258ad361008e2c5258ccc45189230ac61a8c21162f121c348827525892c562bd872f08c620e4588cc2d1532313c1a086910332151c094483988c63724432854d107103a65888b17162a03a4590863b16362c641a084631b921cbc2bd8691025119e6175867905411c5e1a3871682ab2ca40aa4a178a76161450b4c9b8a16321628693529907163c60e4c7388f2067a638c657269531ae0088ed2983b195c3e34c05887a50da39ec73d281d221e12a8886978f11c423f808a94670ecc1d88a3316d52f061e683d91ea12ea61d9933707612e960e381b896870b1c5a183b0967711d459d4ba1883a184214cc29903392e7e0368611275a295a5c9cd231b9602ca3eac039275d0a4e02082928ab313b424e8499076a54942c385590ee91d2e14292c309464ad217fc30b04ea1d2c3ea82fe90c338440e681748fd70b3c079810289571c0c3f584aa892b0d2c24a44119a722184273803d0821106e18f841a96f3161c237819e96eb145c36b4b6b8b1a0e4a2b0ca5128de1d24a7585090ac21634519819e96cb1284a6b8287073a371c3f887cd109609dc347866e96bb144c5d2481b85125384a4748039036200c9d54b5b86ea0e0411f4b53a85250d41e68b438b1a1ba25a0c14102720c8c9ee4b3b810a2cea59fc287042a4e3259ec6b529b118561188614966f0b7c15f8b2f86ea0a82374c3a7075211bc00b45318a621ba40cf847d0c552c765cf80e496270e041c382a095c31cf43374a93a98e038a53bc50f01c529a61da9525034528ae1ad8e4a8abf295c0b3855f0de51b262bd86c888cb15ec2324887910e01246384a0d8e3a18b24eac12303111ca633387289393020c1b449af8e5e0c2ca4149a59a7a008c2ee8d1491b30bb40f946bd8aea0d043468717285a1af20aac557063a05520a8c0c30aa20542444c021059e141408248618b0e115a3ffc903020242c23fcc6092a4218323f1ce1b2a160bbca1194288f7b2bec2e7437188d6141401082d5018250021b6d4c906da0dc43d6d3c7020d1ea62f0885f0ee6040c08380210fc51e9e2bf845d10791df61f986108b8f065c2ab85c7086d17b613785ed26f11d7627e839727091d6e2f48e6e878b17641e281928e530b5c35f471b8cee1b6a388c575282d1b462ff8ce08d931a2c38b46c78cee1b5a32ac6551526030c6114655818e030454c463b8c7619545a8854516a519562a3854d16b918ee2a885550a96349a2b4c0ed059e041227fc4ff0ad118e60ca846100ee16045b7461785e2146c08843c38eb61fe41e145ef8ac211dc0cf40b988f602e22cfc51b05e21b5a232c6910e2d0f861f08465151e03e4544446581da03bc5f043e196f229dc0798b7486cf119431c42238d3e508a10dc2d50e210756287819e83a317bc1b386d90caa1a120a5c31f06960672067ce592a4e086c5d8409f88ea4c42029c2eb05ca0bc404f822300a6052c2db85b50b2a164c2c680cf07c2174c35881d110f2232407c88de83a306940e8859f003e234447481d511bd167e0d288c51176075445641d1802a00b41c381d088730a1c4c643e1802a00b41c388d3003e22bc0e8c7390165033e0a585b5013e0b9402985930ba6163435886d3000a161c24e82f10b2a088c01682ef05d60744017803507c220b42f484cd0c5a033c46989a5135a268c4b489a7134221e430c84872325033e2e986b1034a033c0de877f12ce25fc4ba887903a907460d281d10e0e148c5158f0283a30694469898110f210e20a5c053005a0bbc17282f10296234c1f3889503a10f9e28b8471033d074617582e50296260417888d300a6088c04f802d000a069417782c906fe0e1c01a8a4f263e067c22c847508e617d43ae414b80a6088c04f802d05de0bac178814b033e116423a847108e6)) (q (ReplayFast.packedGroup 6 0xa6c304840f0db21bc41dc85391432195c63887050cfe0bac14d8609081e543436c85bd0b6a1bc460e83b90a72109c1938525044a0ea414e8a1500b610d229ccc1d0e0a195c3788c71053619fc175853f07060ea410e8a148a6b04bc6f94427883a22049f58540881f1c143048c7105360c9c32b867f0d86103c21385350e86025a29acc710cae1c1433f82eb05361824361840f084e0c9c0ce87210de20c1460e85350b0a1622207c40f0832067c29b871f1839109e14d83790cae1c1433f86c30c12109c212841f033e1c7c3788c1d0a72213a336c66d0f0a1e22522c4f51069109e14d821d0cae1c1430485d5005a10b42378426946701d4853416d82da136443c80f911a51bee44c882909c1153e2a786fa906b1cc42a7883494330de44274a158b7a1714216458985d6195c0ce841b069e307435886d90b7a2e2a2adc6f50de216242a085bd0b7e156c36c86090e3a276e135865291030c9c110829e906b20d4412d3e10df51b4e1ac80568bf3156c2c2819e85374e5c382860b0cae19fc2fc8c1d0ab60a6c36585e916f20ec2326c881143e285403d8a1885374e5c2fc8c1d0ab631c438286570de20c7c14d84850c1611e433f82eb2a86168c51989da8bf34e5c382860b08f2195c33f8c710c9a156c2c4819f0d96143436185f90c460ed2326d3970e0a182c23c82eb0cae546c18f834f033a193432186d326ca1b0c280429ba72e1c1430584790cae19fc63882eb0baa00b414d8c1d2a360d3c18f819d0c9a190c369819f0d864d92369c5b50da50a6e32b85d5005a0a6c26c954309324e5c382860b08f219fc63882eb104a1bc418f85a3146616a41da4a338a7204bc0cf851b01c5276e23c83070b5229ec447c34b0c65209626c8657272e1c1430584790cfe16243b4ca6f033d17e66a086528b53156c2c3937c895715e422e87310b8d10d605e934c85374e5c382860b08f2195c33f8c7105d60a6c21a855b0956067c2c486f1063e168a255c7050cae19fc638866109e6146c28685a9065217544f584ab11be030c48045a998e2195c382867f05360bac2d1d2ff053d10d61758657183a546c1a7831f033a049c2ea429ba72e1c1430584790cae19fc63882eb0536276c2798435183a546c1a7819d0c9a1b4c280c19f095b00b42ea443593b613cc638829b017e4e5c382860b08f2195c33f855b033e161421a89eb0ba910d623c84f30ab6067c29b85850b1614e45bc85a90b46195c33084fd0a0228cc37d888b111a223c412874d0bf212b41ca842d008e10d4522876917662a6c5418ad1144601dc12a809c948b24042ea4a3385d6347c4fe93730eb5276e638829b017e28cc05f93970e0a182c23c86570cfe1984522855b033e14344ed4a7b8ca60de41834a4598e20a6c05f87050c16195c33f82eb0cc23074a8d834f033a190c395869f13b528ce9cb87050c1611e432b867f18e20bac2da8a33183a1c9c369864d033928ce38286570cc216144edc5d5095727ac4fe895b0636153c2554673804a19cc7b781cf1e81026604c850727fe040a4d7c287165a4cba41ec4151cb21a8c41e412982520a241438fa890f70f9c1d945cf8082173a429c7f319a22ee241ec3ab074e11c400b46e985d2391221ec3cf1c7d035601e81a501aa001a0ecc0390146351a075c657005a0ea42168c710e0a171423784790cfe03ac30581d90db10fd6223843d002e1ba41fa83aa906f0f3451947b9811630e404647a786ae3a823c2c1cd03b643ba391c7232182460c25191948e471c8c85d84a722f91d768a3913b051242ba391c4a5094242da388c71118a20c4c657471186360c5c611421b84361a6443d469b8cd2031c34d454d8a9a1c442a7855116a91c462a68b510aae34a22a6c54d0aa615545b046ed832a06646e48a808dcb19dc2b184cc8da71c7c39186d9070e194a362c285051e45da33cc32b0cf103a607486d300a600b436286d903461a7c1da46e38a1a0eca369c0e90dc629bc2e986d30dc61ac40fe802d033e485432946e38da600b428688528dbb0304061898a8dab09bc0fa46d380a639d43ad83b28d4f240c85a421b8a02086a339cf2f2442074c8fa466d9dee276c774465588c615343ae463b8e5e520a2d7c4fd0a0a2a322d3c67715d50bc628d82f10db115ee0e681cf1ead15d62a287851e9115160e681cf1f0d14be41d866c8967004c81644a9801a3cca1d1d2f52236129497742e59ee23be42538f8c85232f9454580211489037629780dd254d03a69b980e88517442488784a1220906d686d9119050e4422094cfdd1a32401a074c0e90daa19cc2ea40e98df21acc1c3837f05920bc417582ef05ca194c30086030c2617540da867309661b4c279850d0a261b941d186dd0cbe1b8c074812909520a2c6508bdb194a32ac65b8c97196232d4186833504a6118c2a383970ae2121c74087e6851715141488ccb199a337466b8ab50516336a2a2cbff182a302c5fa8c1315220a2e2318397018a0a2a148c253035215141488cfd19de34246808cf5090e0e5c90f429184ea0cd4711920f24320bfc14884a7022a02fc0608a5716c515165648acd15762b6c13a8397241d12a60cc8ab515562a4455d81a904ea3882094c63b0aea04a425485450d2238b4754454583322a245578ab30352121c71344a9862615ec397854504a61ee42d38cc3197a) (q (ReplayFast.packedGroup 6 0x247c161891506821a4423288990c6212ac27f845f119221e427d82cf0fd604148ad9149017e0734142890d12260b9c18f829e88bf103c495805b123e12ac27f8921058624541a08465113e1a4439781a50a2a1ba448985010562480414384ad183a117a280c2c3122a0b2c0d28df522b645241408de522d608a410881c91222243c48682ed092913fe49082c3122a1a448bc887911921454223d257005a54941da819f0aca111c95f44ab924224ac20782c3122a0d04232889f0d22016c48f872f0ba6001400181a50de23a6c255887911921ba4489830b059609d473d9257251a486c6f2824904220724487890d0c062364013892504ba2292256c02d14e112ae00280031d360b0c48a81a522f245ac13a82fd122610d689a867d054a037c09b405b9256248420785d3000a127c24c805b086a248c24382c31242245434892c524ea0ac48cb405b9256248420785d30de224a4255805300b624541a0869108ca225c44c93e10c6212b433086690522244a256c05b122a24a427a849f0ba6069422f8685063e16c414f88eb017e03643f588c8895724a424f89210ba619fc49386630d16117e966927f0586468c1588914886b00142e9849f0932248427a892b081e000c3738e9b067610d4493868b0d9222649c5863109fe244c22f88c9058621e42d682dd232e1294081445f865606941748705054110d64958921081e10d434882c3122910d60d286791226001400186e71d36103c213891504ea45e443c88c905e2294430b44278586103e1da938f0ba61ac402982bd06924e3c01685d30dee161c43d43e1839a41aa1c5c967125e0e2c12d825312f2180c4a5438b92d61fa4497436f89c220a43c742eb825e39fa096c56b068e04b215fc9e105370e2c310861b14150a460d28b98842f11140cf41a184a618ea0bbc7350e66281a01bc6570e0a31c433f82eb05360c9c01b826b033a05dc1a78c1d0342161c23985d5005a067c1f386e283430ec4638829b064e195c382867f05d600dc135819d02ee0d3c0a285e90c664de20bbc7050cae1bc41b687210e4a05dc365864b0a0105de32985c50db105161ac834b0de100de32b80370ba9023e2c7953a80af42c443a90ae806f1c1430486570cfe00dc3658b850522085c638829b034205142eb832705d6198400181770b4617d405f8477033e15bc1b680571c560dbc046808f057e279c50488c3135625f403c83b9837a186c835436f834a0184810436d98d21bd215fc2bf111a216c1b688b71caa278a1b6c2bf111a216c445863106de0ee412d836c877324144fc88bf13de065c2308a4486df0c9c6f985670706048c124836d11c627e449282d910d90db622f863c857f2eec2a785b113da14d447f41a18d96175c3828609064e0bac32b8661034217542d19377017e011c030874300c61c9c378805706da1d4447888a311fa0afc482436d93ce2824461897d057f01e424b42918cae12b210bc46f16f2068c60e41458cae1c1433f80370d9605142ea81778e0a182401685f508ee14ec641819e828b00dc2eb86570e0a19842ea893b127e251c49e894308be15e4522854f06de223442d863c81d706540cd8a36811f519c02dc349057d015e1a58056806f1c143048c7105360c9c32b867f05d6198420786d905e254341dc85c50b6a13cc10b86d301d60ea4213841d00b61f4c6f985bd02ee4ddc01b85890956184c9b287610e561bac047837906aa08941f0829d06da0a445218b57046a42cc7de8145224d0db677f8eb1028a3b920bbcdf3038e00dc2ad81770332009421a85390c72171c2bc845d106a0db453345c796b2171c696436d833215e441a8b7119161544061807906d918e65b38d3b0b8f1f7c34c84368a7329945af8d371a6634ac23587310a7110d601282d90bba34f47bf8f211eca3dbc42f81210ee604120bbc43508d605dc5398ad715b22b5456787350a7315e42e3417788d6066c0bb8adf15ba14e45694177804611ac0bb455b9be618e421a8abf158e2b045628abd0336156a2dec26901620674020835b0121109e63886570e0a19fc175829b075217142de8427085a0d3c2e64639833237cc3c28a2b0f12345c52f8d131a1e346c63a8baf0e6a155c31c47898aa2030c3c48a631a3a34846888c77176a1cc431cc34301de18e23c4c7350f12294c52e8a3d08be0d0c03d8a61033215e40778b6e8f13096c16c801f170e11b43d64785945e2d345a28b49169e2d1c2adc46d0a7315e452244ab8b1212ac5238bf317da2fc45f485570a7112ae255855b08d61cc42d885c7111a216c2f08c0f0af23002255ca4b149212ac5264589960a2c0c5148b0716122c342bc845d033620d22adcc091822300c60b85510a7315e43d544359446284c50f8a1b09562892075c705081e0ee463886570cfe543417882eb0db2182407586f507e6109e638829b064e195c382867f05d60ea450a822100c60a7c9f580e3016e156a075c2170cae1c1433f8c7105d6103c36c84f30b6a0ee4a8682f10c120a6c193834f034217340ce872b04d2184c2ea80372a86168c07580bf01c60afc22689d5086a078c213808110f2234a21ac933114e250c46582cf0f51109e0f1859c842f195c382867f18e20bac20786d90b6a17142de83b92a1a182414d8c1d0a72109c21a83f30b52085c21644358cae31c4382867f05d6) (ReplayFast.packedGroup 6 0xd3c0ca82c303fa0af417086890e3a106c12082c905c624fc4c6897511be0c5c1a1824d276216b2114c17d1242016c1a786eb13ee046437089fd0a92174c0d280cb0452091c4fd82ab134607f415e82e108360b24171893f131a1a0446f8317241a141c4dc42ab8196174c15582b1056e1abc94642478196174c002800300a60af44d188790562237c8e2928b0a360bec09c810f01b61a12114c0cb02fa248402d834f0dd627dc08c86e113fa00b42e986610412268c43c82b1056e237c8e2928d06061abc38f80530a36185c1b1819d033e0f8c0f786510be9082616181fd0d42106c0bfc9fb0cca26320bec92100b60d3c37589f7023215dc37089fd0a9200142e9849d05ea000c0d2817d22c6457489c9127027205fc330824682ff27f42e981a522d205fc4d182c30d4229620bfc33f02fd05f6490805b069e1bac4fb81190dc227f4104817d134619841144119822a04641838323120108a619f85770a9205fa0bec05b124208244d1817d0dc227f4375834f000a000c0d2917704522634148831f054a014c18389fb0272198c06f89ea8453069489d9177000a1bac8a686e113fa0bd4016800304fa1b1433290b513f64c7c02986d70f5e1c74ada92fb22e9082637589f70dc227f42a4834f032a174c16181fd057a1a8438e841b04820b244fd898d0d0225d4332831706860dbc8ac417d867e0aac37589f70dc227f42a480050ba612741a78195034a08240be82ad04520c044c680cd062e1c741b782870cd245048a2908309150dbe3988703233e22441188de512ea092412043018ba6069414882a500a60ba417380bf0d5e27ec46f893f2292073c04c42298aee27f42a486610452263418f8307022a05fe0bf88250f1908a633089fd0e6206542e9827d062e1a043818053110a22443c58de503060924114806f04ef06745ad897482fb00142e986eb093a1b8417a915b22a61abc38e805322ae17f413b817d04fa509c3424277834a44dc8ac82910871082600285d30dd6127437089fd05ea0694159913722a608248ac8247850e4cbc4c687cb05223344029848b0cc627ea104c0050ba61bac24e91530dc20bd4016817d04fa1a14340851314d105f613c87cb19a2122c0b0c49f006d050e18087dc8193107c1d3405b80b6032420785d305860ecc097811100a604b43e38b74825f1a2c34789ac8223283c34889a880b7032402d840f13fe00b42e98005034a0b0c4d1868d13f60ecc1da812d00a6145c3ad8e6f07ce1bbc363873913f22944227867913d6090c088898d12ea237c072861901da031485f412d8766145c25640f785ce0a42064c05b081e03248bc80f501ed03e6240862a81ef0324207842722f2016c4d1816d0766146422340c980b6103c06480f700b6103c07a812f22b64f2cacb40c9825a016c2b5840f0192050ca7280f922d60bf44db89bf136a13d437d871681f303e415889b705fa032a0a1c40f000a174c096805b01921bdc00181370a7e050c4db80f9025d050e13a812f01da03e446f898d01b20bec0b0412f8732463a064c12f0ba61bc437c86f7025a103c0d2838b08560324916814304ee1f0c41d870525da2cfca48901108124b5a0a1c38b081e03240d2922d025a0a1c01b92ec8193103c09685d30dee04bc1c5842b000a147c02d856b005a000c0d28247019215945d6813702861f2c13b827d02fa0824871940324721a0c1d983e70769082613e85d30dee001407283b30a3212b20bec56b0ba61bdc28f81430f9609ec19c827706161ed4233827f050a0a1c0be8159006e06547559015042a08240088229285e39920bec0372241050e668848f091a004c00884f506de05f2064c40f00b604bc00285d3025a0e2c37b82470856147c00181a52402470c09b8143086a3fbc0ac90f5050a09dc3e5876719a2032424780ef22b510d659f803724fd10ae00285d309324b9c233851f0f6d0e2e2e986f70a7e04bc20782470643470c16bc0132269091e17e82c3133104be207842a825b016c2b5840f0ba604bc09686f1084e26b44d187171132227444f889327161e4c2158999048e05b4374898106160d1c397819505fa53dc03782d705920bb49d48de504560e2a16bc6e9130214540028003034a522436380db135204dc27c82d723620a1c35d42478b6645aa096c12f00b6103c07bc2c3134603dc2b582c3135a1c5c44e8793068e456c8b5812d03060454037822f08ca25a2097c05b0ad6065420781a5067e12ac4ff80f922b637dc8b59149055a10d40978115048e25941088321042603343ee8373132e1e2c3b9845f045e060a190d16b034a45241088df70cc21c14508831b29621bf2123d16b22b6000c0d28321109e0ddc1bc834b044a25fc0de822f129240e41239394825f0bd44ff849f0ad644d40bf94a90f1a1e3c8cb93e1271612f4330812f0cee13ec507412f8ba61bbc508812f0b62242a25ec1a52292174c8d180cd1b6626bc28f8c66886b45ac2e980050006069437889bf04ea0bf421a8996895715ac38b889726b612f425544fb89f21aea25ec49f034a03b407c82b111be4804374898d050a0a1c14087ff24fe12f426580db2b52498c4808121260e15540a944ab8ad61c5c44e8793067e2e748ad446586962d6c183445f834a0c7c374830706ee0d2c14f8975119e02fc436405b881e0694490892b00b6)))) (q (q (ReplayFast.packedGroup 6 0x117e4a288a7119624e44a0850708bd126600280030dbe1b8409f447191de253406088cc886b10e421a88ee887311c4024843888e3228c02688fa88cf22bc13a88b088bf066c5c0444f928624cc49a89310e6a0532223c4230b9a2e7a1f3c5d3024a0f9a21cc8b5086b12bc02788a8885722a401088cc884f0694136802703e5093e050825d049e25e220fc2650481103e1b48056873306941cc43e782461bd21ccc2ed006207da1c5c25f04ce1d7c2388854860319142e286d7289a17cc180847104c218ba0afc8f502be26aa17fc33505fd0dbe2ef92788687216c2f04311855e5092187c5ab0a8e50aa053c445000608ec053808c860319140d285f30be20f8c0f9415f8b62155c0af4057aa4a015a03cd029204e08c481a407780ee244403c88a480ef01ec03b88aa855706948ab9145039a3c4213bc053034a09da123c48100a606941238bab0da909de2f586d4849b073c82e4247890211f40194233834a24544888081037a48040ed9278845311ec1d3405b8006022423a809080af0ecc02b805b005a1464534405780b600b402b83b307aa29a207ad197056645c2077c0030482090c131808a80af03d402b80ef000a016c01685d3034a08a402982330e3e067c3618b5d0a2e12641d48b1d04561c8c0fb816d127908ce0298e6f076508ae0d2932c845303d402b80ef0ba60694357822b045207dc499890d128a232c27c868f05a245e48a482330ed621cc08186bb017e0a1433082a5126108ce2be881f09c108a602d8229076508ae02b80f501de071c0b6803500b608a601683d714d105b62ce824d048d03be0b688791191015e07a805b005a0d5411483870592014c17082df05c60b0c344871f0e3a067c12084f300ae12dc01a85f70ca608cc11540578ba600140d2830107ba17dc28883e501ca1a0c0778723131624f43ae86c500ad03be0d28277055605d470880dd04620b940e6890d01de232a180c4f30ba600140d28653045608cc01a83df0a220394341825b04ee0aac70880dd04620e8c0e781748557247c07788dc84b7174c34181a50e46262c4f889ef0eba176c2934233834a096c2ba82330b3a09360e684b8846735740bb8277049a0aac0658233060203bc4938913124a176c92882810f0d0c060bb88d111ca238c2ed8a9724a221fc1408de4855708c42bd4277922203bc467425b834a091c13b80ef124e244412d892484ef069447288e3119e096e2ed9209246a08c48fd4247834a167489b81d3228508ae0d2890d119624bc077822b2272451411891368457232c49889450ba6001411581130a220394341893d0d8a199c860422ba2e60a1404c4229aa7e016a104c5f708fa17ca0bec1a502fa074c0ed904e82ff08bc11a927682fb069482d81cd20d104b60be812d20c105f6117823524a504660bf80ca81eb248402d820902fa1c8415e89a301ea04620bfcd0320e104b611890868233082402d817d0e420af44d1871d124204644db8339034a04b48ae913b229a45d4118897504822124130826304ca256c49f88bb13f2084c16681cf025504b608c89b7034a174c0be820900b61c8415e86af134609d44c68679025a1bd20bec11902fe27ec09682c3134626dc4908005000627dc0a0817d0456091a0bfc2c31346082408c89b71242016c0028003045205fc36f89f7028205f4115c11d2b5505fe35982c3134626dc2e989fd0456263434082750cca05fa115c9fd12420b0c4d180ed11be1acc4db85d3000a000c374825b13d619fc09b89010cc6045cad591d684531acc1048119136e248402d80050006091c36f822b0452096c09b89c1120108a64fe86b30ba608a44c6422b8586268c4db8921000a000c13a898d04b604dc48081170455096e2e981a506520a7c6b682a0848f0b0c4d189b71242001400189f7028205f408e822ba24a0acc89a4209924204644db8339032a016c2e981a506ee0e1c1bf82c900a627ec10488df0456263416f82e7134621e4357893f04b6091c187830d062224044ad89fd044a0174301802f0be6166212dc24d04b625d450189f8848f141c39981a506e637940a3877310fe00540818599017e175c15286610d7d08ae10488df00a627ec399838706ee248408c89b70672016c185822b05860b84344871d127e09044ba824d0f0e175c2ed85df13f24de44e3422b84fa082446f805313f604644db805b0ba6268c43c86af04ea05f436f89fd04531a04a38420980a627ec08c89b700b6174c17182e913461abc4c6827502fa1b7c4fe86810cca45dc0bfd255056e4b320bec9b71242001400189f7028204748ec9129056e46d208cc05b0dc227f40be8119041221e446f822900a60ba40bf422982fa016c37089fd0232082443c88df0cc21bac00285d3093a00b4148898d0cd219944f589fb0a2613341b186170b3e4f6438f841f033d0466114817d1242016c1a786eb13ee04642bb86e113fa152412389fb00a60af44d18879067e237c13b898d062e0b2c1154277800a000c18f856707ed091e114817d1242016c1a786eb13ee04642bb86e113fa152412389a310f20cfc16888df055608ac1848317063a26342b3890084571cc40ca8703110a22443c58de503020924037822b04ed0aae398819505d20bb44c6893f062e1c0c44288910f1637940c0824d04a601bc4ba817912b5091e37089fd0e62) (q (ReplayFast.packedGroup 6 0x2da2088c4430761035e002830706460c7c07040d3834a16844e240cd834a4e540fb826f0be1031e00a8025004224c4456826d2729021e4cf89690c4226b202bc5d300ae021c51580d71a6a1bdc0c59525005a067c00294db27962eb2043d525005a035c0cf8057010e12dc1ad80c70e560ecc28b84fe818f363c02b808706d212da043c0872a4a00b406b819f01a6015c2e98005034a031c1d985170a22038ca918683030a0af421d8833019a0da408842bd830a549401680d7033e0ecc28885d30a2e034c04381a5000a031c07195230d060ed4a54845707aa0f2c1eb87e503ee18141724185aa4a00b406b819f076614442e9851701a6021c0d28005018e038ca91868300ae061415e84ff019a363c395811087bb114431640c7aa4a00b406b8e91033d021e04394a9022a549401680d7033e034c2e98005034a0ecca6d83d507960f5c28c851701c607dc593851d0d06031c1ee80cd09f206d433684dd0e4624f228ec5d3034a1cfc152451b91ea253c4cd89a1115e11ac06185510042221a289c8c7119a012445045018c46182a27fc0d30ba61fd2063c5d30d0627ec4d1890113d6263406384f58cce2ba2043d525005a035c0cf8e9100ae12dc1b49525005a035c0cf80870a2e015c25b835b01a6174c15e86af1b1e1caa207c19b09e9021e02b84b706b6034c255819d076a549401680d7033e103c04182bd006213fc1ad85d3034a144c5ae872b0c4617c40fb808689ff549401680d7033e1474a92802d01ae1da227ac1991141138639a8637092e216c456814d1161021e041808704e512ae19883e6890f000c134825f011911462e9860304d60e0c3784237846e08d406542e58a22090c2ad82e4824713e436e88d081af034c02b85d3000616d42ca858b0b2e13fc1ff86ef069a0c9418381232742061c15e86b101ae044438286d681af035c3158243057e114206bc00304e2180c03280d70c0210d206bcfef0aba4042069d52500ae00b406983b30a32035a228d27d0aba4baa1f2c3a307bf078c453845111950e8e2fb81a5149e264c4988985130627142ef8f5705fa3c82069c0d306fe015c1bb850084b7032c70889b512b207fc4b940f3932623444ca898b0d7223ca069d52500ae00b41d980d30e0a00dc25585110b2e067a069c3b32a4a015c01680d30a22035e933819e81a7001406982df0ba6014c35781a5054a0ddc02b80e30a6a12da069c3b301e652a408a8053070e0ddca928057005a001417984f5033e144407280d304b6035c4a6898b07ba0374091898303fe259c120843b0585035e1ef935d2a4a03cc1d9802d00ae014c17984f5033e034c12d80050a22039427994a9022a000c06b84b7024a0f94034860d171e0e8c46e89f113a6277c4f681990a350e8e2798dc90746251449f8941127214e449d43e5800a144407281a500be00bc527801f001a384200fc8dd127a007c45c40d787be549407983b3005a015c02982f309ea067c069825b29520454001806500d6035c04183b481af144427c800501ca13cc02982c9070e0ddc11f8b930ab600541f286010a9e1c444f9854511fe155c06b43dfaa4a03cc1d9802d00ae014c17984f5033e034c12d80050a220394a54811506fe174c0b583dd07be10b4308849909c10f7ea5481a50a2213e40da853f07be24fc49e848712810f7e28884f9074625640d4815a87bb001407281a513262344498894d131623cc43083190ce9096e002851101ca014c1bf8387034a0f741d583df15fe10a405a93dd01fe234449888f30dba19b207fc1a509f219b44a2893d114e23b433380491f69034e1d99525005a015c02980f305e613d40cf851106fe0e1c2e980970812174c1bf8387012e00141d99525005a015c02980f305e613d40cf851101ca13cca5482c906ee0b0c344938f0e3a0904172856511ba24f44f880ff07ce27cc47f866501a503fe00280e50932180c02e85f3005e03fc12d456581ba38441d188cb128a24bc06286670462447a1d1ce11034a05d443081cf149e0f9429342e58a2206944988967131621840ba80dd1c22073c11883a307ca0b922adc5f3034a153c49e89f112e627bc2ed852723f64824117905a8a9f06940ba80dd1c22149c59a81cf045e24ba2a2c8d111ba231c34d88e68a7315e43998b7c82c717dc01a81a5119624c449b8113114e008451c40f3a952014c02b802d05c20b9c29c84ab096e04443828a9d019a04f41d940cd8ba61abc0b180cd11ca234446e88d30cce13e457440cd819a26a44c089a10cce031489040cd834a03cc8ad86a7019a1b74479416393f6268c4f5898d0cce058c574453985c2174c02986af06ee015c29ac5970e56363c1b4451b8e662e0228ac0530592251449888ed128e044c6c54501a95a063427fc5d30b16165c37b44fb80a60b2447f89f313e2155c33293e689f3058c42e88dc81ff069452780ff0cd913d62e9859709c31aac16144bd9d6e512c75a44b98ba61bc474386ee89570dfc1bb85d30de21bbc099830682df06940b741d38aea12ac8fe81d3246910e62e986070de21bbc1a68133109d10d621c843512a912de2e9812502461bda257c9e50bb6278a097c61912d90446097811113f504be09789ff0d1a268a1a1c343113512b62568a070bba2732256c5db0bbe272a04cc2dd013112ae0d28f370a8a3d2224ec46f0c19) (ReplayFast.packedGroup 6 0x89601881a5019a17dc093c66d02c5041606080570b22049c082819386f206320a9c00501c200b40cf846f01f611444138192827f06947738eef1dda19b417e8934824f0284060810d05ca015c2c8894f006200140a68127125a04fc0708152824f0534454895308d61414167842b00ae00b400281a504b2049c15280bf152650040838509086a1dc40cf885b08f234f44af414d80ae00b43828037272e182c2848c72824f254c2158031000a06940708471129a054c3368eeb1dde3ba443186c11401041605080c1021a00c402b85910ba600140d28105012e1494070837506fe1c340f986f10dea049c11183a303c61b32093c05710c600dc286869f06a6075c42a86d8814303040868031081e0b9402b85910ba6069446988d71142231c05088cd020a23441658315024e025c292837f0e1a23540f988e7066a232c398843704b252c2093c24904ce097c13588cb0efe26944714105834a015c2c8802d00060c9ca56822506f22c4c12f812704d6063c01b951b104e02342618b788143235c450846b118e00c42078049020a04fc46581e3059a028209fc02d000a069417380cd03e62c4c093867b1525041645088c70092095410788d708d600c4207800501c2234418881e3119604149ca837706fe014c0c794ad11ca01bc46a8733013a1d340a6410587020984a56898f11aa09d47f840c1821a00c41728005034a0414029813301c2030446988a1118e23441658315027e012418881e3119609dc0f981f704c2238c2eb88cf067a04aa09fc005021a041409980e100ae1434018813e8183001408681050266038402b850d00620b94060813f827e3204382819380a600c436d81530c0601cc2fa4153806206944a9894d0856293a09fc0570b2200b4286819f00a6043434f835b06a6126436c88550c8a01cc305413380ae14340298591034a0f2c33c829f19020dd4063c4b506a503062c8802d0a1a067c22c80530062103c0608985130223cc45680c7059e0124050cd4f014103060298115006204fc06088f9009222ca060c591005a14340cf820f086a11bc23c831305aa00140708459081e13fc28280c10042012425e84f114f223f448282af05661a7c944890a81830c4c08a88a3117e22dc06087350a22119c09988bd0a9615cc9c48152827f0c4c16a800501c200c40d2819309fe0c440128021114e228c0f980c1049204fa188c1a5097a3ad41428eae83270c4c16a899b11f222cc0608255027f35dc2888fab055e29fa082c115021a00c417285d3000a06940828193062203340fb826f06fe0b9c2eb809701c20c7409f89cd11ae266c47c88b3130a0124060851101323eaa09fc2e5021a04540828193062200c406682e7034a07dc2eb85d304de0dfc04b831d027e239446089070872264c12a8370827f0b940868031022a04140c98311019a0b2417381a503ee175c2e9826f06fe025c18e84ff000a038420787330a0613e428c88a10a26234412a82ff11aa04cc47086bd11d2126409f866511cd14660d28021114622b406085110132032c7d5821521a114460d28faf21aa085487b409985620acc04c44ff91a622bc47a898101821a9227cc4f1097a140c399840f09562284463846b014113c60d280cb1e52085475b44bd834a3cb47a782151d7512ae15882b31ae50c7600280e1006206944a7896112a611c44a688cd08563ba47758eef050e0ac437f43118062103c4a28933126e232c45388ed0e660b74010846b01420c7449640a18632095402480a11d6e0c4475d431d8c0618144a389390aa60c7421b804b2ad5064e082810d0062174c0e381e30bee117c0c984390bbe23e4459804b0092179c302895288732304483804b009227643028960839726a42ef899a8327043401881c70bee078c22f810505ca06947ab8f35042a064c45788f5129e012c302899c8327043401881c70bee078c0e08f46820b043401882e500ae16440d285f108a2121c0f184ad138a117c7a38f571e6a072c10a84bd087234f4082885911ca234c9c582b3032510e67a382e51336254c56581bd08721c74255896c897b3d1c17289a712be2b2c0de84390e3a25e4255c35b109104162828d3d10be1dcc0098104890f00c40d285f103ee24cc49b88cb114e044c4a180211caa3d1c7b2885f05621dcc444445f834a12f2228c031034a17c40fb80570ba6001430488270c1a1c3404b8b1301c2058c3368123030a1fda21dc02d000a531c07284ab02d50f56248813c84a3094412e88aa8797069433c805300ae32041e58222821b015c2c8802d0a16067c23b847d054e04341bc8191090e18321e5c005034a19ec33c83e701c5048e27c812311e50d4e34f872a821b015c2c8802d0a16067c23b847d054e000c1e584f107a60f440c5808d0f720d5c1a9862b021a1b84304415588be24ea09fc8e702aa231a086c0570b2213c4a5f853d034a07dc17285d3000a000c37a813f0b4e12ac0ce810d05e6037c33e82a4821b036c086418b80ae16442e9818b06d23a74a4f43cb80ae1644016850b033e11dc23e82a7000606944038353011a062c1b48191096e0afc1ba8067044a10d41e98ec3001a3faa1a9c35704810b9602b8591005a000c752835303fa0b0c17282a70a16067c403847f04820232172c057058616440168ea509ce04440cf42bd9276306c22f41858192))) (q (ReplayFast.packedGroup 6 0x31e2126c3d30065091e03b823712e102562e281a5104e174c304832f012e2c4c133838701061fe4001810d0112083c02b802d0fca02341ee814f054e0afc0c680950b860f8c1b181e103df01dc853824d20d507860d28989095e0e2491a4095805a0a9c1db8003011206940a883db041202541b081d300ee262438981e083a70f8476f418d857e2434453894912860d0c66f4151834a074a0a7c0030112069401985f50db6044409a84ad024a08dc4b3896d1156008c51c412582fa3b72088c5f50066069408884ad0aea48d2088c5f50006022448688a7125e044c51940959e6e48a49118fdb20ba02543aa408d8106001400186e10dbe0502041c08d0222015c2c8802d010620ac0cf40838222063404182e500ae174c28681250a7a1644a4b83690d5904ce3b693e126b604ca092c05701063a52088c08300ae3a5401680570b2202340418475015e0634001853f024a115c4e484b90f4e044431640af833e143c05741338142151409185d30cfe0014071813302a21c440a788fe82a306940ba80dd02a2084c4798909120e199c37e418d81060da40c641918516129425392b0815f02c4057826d0b85063604180570ba61bdc2c88e9c81371dfc04d415f81e6057c18b83151211057e0d284fb02ea38441458723050e0ac40af413382662532086c1a5065e4082041c08d0106015c086818b8a160ec2099c8cd12c6086c4ac4101834a447c88690df22023ecc85f8101167d0446301860100d5043604680570b2200b40cf847f0221029e09190f08137263c06540998902372a046c0570b2200b4086808d0a1e067c088809900ae023428782e50b22174c0c5836918c9026602b8591005a0234287819f08b2043417285d3000a000c0d280530c2e0bec00a82470066026425c8679014e3a540c68d3500de1ee41ba837906ae1bdc237843f088a07d464385d701ce33a402388110192026c45f8467118a22ac12886191ce2138204dc09b092e1d644e589ef13ae202443240c9915a125c4c840a7834a015c046810d0a1e026425c86790c2e00cc17d8053005a174c00284b701ce19dc38d81ef07061bdc29e8b43099902661ad8190811b043402b8591005a174c0d2808d01320ca412c80c900a614340998679033e2bc4378835b06a6532c053819c84b30ca401681a501be059c152867d07cd03260d28099011a0ca40648377006e0a82064c08d00ae164406484b70319032602b85910a66043402b80c903231644016819f022206420f1cdd3137906260d281f7119624cc4a2811305ba12ac7a340c9821a0ea40468099065200c4172805709b200b40d2803716260a941508dd3019205a41f386f90312121c0f184ad138a3e2479a8f6f1efe12843a241898b8a194c31183b0830b3e547cc82b31f4503262c881590319031e00186030c0201a2060c031090e078c2568acb10210266046810d00620b9402b8591005a00140d280c10662032425b835b0132039421d80c70312067c0c2871d193607dc179819d0b9a190c139943f07610626018844703120bcc2f88398830b16442738760818f0d6c2c8850d018d026604680c9096e0d6c0608331021a0b9402b85910fee09640c280bf0132014c1114099806206940c485f1090e078c2568a390132264a0c4c1a50c9e192c0c4819c813300c40d285f1090e078c4e282b914723d1c04c898084b31c140604193893a120a064c08d0182043402b8591005a174c0028a57032603943fb825906b61bdc382818e81830234086803100ae164401685d3034a0f9c0608509033e0324340805303261bc41ad94cb06a61a7c05386d903e621520c9c02d069a035c5bd40c980ae16440168509033e0f9c2e980c9031e1bbc37a835b01ad063e284818e8193015c284802d0ba605945bd84d70dea285c1d340c18062015c01685d3000a0694072868502ce2dec1c0837f0de207cc11183e4811b043401882e500ae16442e9800500060234023806700ca03040708193059e1a143028123000a038414f824904ce0322167c057005a174c284819f084211e45b48bc50d02124402986ef00e61a7c2fa86d88327000c35b808c819317d400280e100620694091866d119624cc4a18937114e16bc16784690f610306001808d00ca019c086860700ae164401680c1026602842848423033d02862e98005034a0282060c0570b2200b42e98005034a2bc437a8423033e075c28680a181c619fc152408d821a015c2c8802d0ba600140d280c1011a2bc405082a5152614240cf80c90dea063e2488c87099a10341d340c980ae164401680050182069404680a1054a2a4c284819f021a0cac15083770222063a046c10d05ca015c00280e1032602340648123006e0a7e01881a5020a17c4112818983ee0bca082c1a500a6143408240c9800a038408680570b2200b4284819f0142032426b41058fde1b6a050c0570b220414107814c811b001407080c1021a015c2c8802d0ba6000c0508509033e11cc23c83fb074e321c26b808d0d021c24a568a2b0ded023602b80030b2200b4284819f08f211cc1fd8c870ba619dc37a86ef069a06241a986250119028601b80a1020a083c172810d0a360b3c00280e1024614440c980310ba6069414f8377069a0d6c0f986f10c0210d4094877a853f030412cd52d00ad03fe07f89308327030402b85910325) (q (ReplayFast.packedGroup 6 0x2e603a91ed25be4bc4090919e80eb0a1c70c81aa80c7020c001808b0486066c04b860300c60afc84381a520ba41ec01185d70096011c10787050c0e534c854806716020a1c3d980c9209205641524063812e180c02b802d0b1e067c03186070905018e01680570b1e067c1e88023812e180c0418057005a174c00181a50046099c0fb81f505c20ddc0298399054e022c0bc819b00c604bc35640638c5e2be4a3482be8047025c3018057005a069403a81b300460ddc38286db26de018c15380b9021f1ce412140b9806605441bb86db095a020c00181a50112053c15c821d0dc20d5411b82cf081625a413a896680c7020c02b8003034a022c0f08243006605f415f81ef0171008e0d98075012e0cbc301804b0106015c2e980050006212401181e1006605f408780630a7604e4a53410f8366212404b860300ea008c025808303c200cc017817d057e0edc001808900ae136401685d300ce09340cf85850dee213c0ac86cf09d20f3c17884cf021e1a0c05c807702a905f602b802d025f163c1e9819e8047020c001808900ae00b4153858d0066067c0a8846f04b204bc0be82371156008c4b6412f8006022410e84ad00a61c6c0978925117e275c4e58a0b13de160c397825d89fa0f0a097c5dd025e274210ec21d0249096601680570b1a067c22c8151054e020c00180890e560d4c34482b9046e25e4455896d12f6008c16d8503078906ce04b86030106015c01680030366085c0bc81350c5d08760088f46842f022c22a82168367025c3018057005a1c943158135854e12d2075ccdf0e2a249c346891480eb025c301804b008e020c0d280eb114e250c12e807504be1c14303821d1272184c1b381b310b601bc0bc93a902760d2c9b7844e80eb250c236825d010624344978075013a1d5c449878b026a1b8436f8935128215dc08e8e64826b04d466f8948848f41a4853823120f1087604b86031286229c041890d0096011c02b802d000608743828247125e2124121837700de022c36d8497054e044a123c943114e00b403a84970366186c49d82a70066041408941e18006022c12181a502a2091c0be81251d9e073c7684097812e00b43fe819f08e6203204bc7fd012e012a07dc5d30dde0bac37840b98be600b408882a703c1025e3a186088097020c01685d30006012c30286070ffa02e404b8259033e03ec045862f028a05e212cc09700960694303813f0c0a015c284850d0a1e00dc08d80a1162642b208dc0570a1e00c42868509000a039412c4097834a09a4810826b215a0c9c04b40b98096181c09f805702360aac05c8b2b04d50aae08d804b0c0e04fc3fe8057005a174c17d846f05a60fcc37786f5069e0b74395411b8096181c2e9811b26ee0aac37a42fb8006020c04582430096181c09f860500ae174c2fa82e500a6143436d86d9006e1a7c33d82ab0ddd04fe02b850b027d0b9616a811085bb11bc16cc4e7033d0b5601985f30006022412382b9125e250c30d893a85a70e4c21642ab80ae069402586070ffa0aac8568083065a4084001825f011237cc29f853b1c620ec215cc4ad02490aae04b804b0c0e04fc016819f01f60ec2135c04b0c0e00b42e9826908f614941b6819e84b3218c093413f80ae00b42e984770a761f3a093c1a50be207dc0b183df138a12b415c8a4f08be3d5c7c48f351e8e0b644c28993167e14142554097834a012c3028057000a1714284850d0a1e142c01b80e70be2048c04b84c503ee049a04bc1a5045600c41bf9020809706940418057005a174c001804b0c0609ac32c8525215a0dd41bf832706da1bc409f809709021a4c1af819f0122143c28586230456063670a872a82a74334888910d024242fa09fc6251091025e2e986f10dea0db402b802d0006025c1fd80fb0c46067c086c4e70e55025e04180030112001409b8057005a06942a08c87006e039c11180970e56190431f819f03ea143c2858d3107c9025e00280e7005a13940cf884708fa192c0188123019a0f7c09f404b834a020c02b84d90ba600140018609104e1fe4197810d012e02241bc838704ce2c4c02585b50b1a16142c7862f0dee0afc0a78307076e045409c818d02a654bc1e383ab02aa066e03b891d116e01d44b84155a152424ca6b90a082a718bc017815306c2000c04481a5055605540e9905c82ab01dc326891d01da267a0a9c02f02ee17cc0a881548097174c0d28609065e025c1c3810d104e015c01680050096067c3fb850d0a1e142c2288095963a05aa025c1a5104e174c304832f012e2c4c133824906f2020c3fc8003021a02241078057005a11642e28095109e05a4126825900960b3c16a8153114a22ac45f88ad032a0ce411b873505c9054e041807700ae00b40cd8153067201d4478896712f225c418a82d3054e04ac2ee896c82a7020c02b802d124a244c48e8735054e054c17f8e6d12290b5616e819b05aa249448889130e6a08dc19b82e585a60c2c5e142dd914a045c45142d5822e2db2167c917116201d44b5404b834a1824197802d02d20de4427810d0ff20b3c16a8f9320a6414417e88f71162012c4d842d5834a2c4c1338387005a0b540be81cd041217d41c5906b04460a9c15f42d59daa3b4c77082fd16610b3e0d2903d1d9a073481d4259921a229c4978939128624c449a88ed00ea0c2c08b85550096) (ReplayFast.packedGroup 6 0x525a02ec967131201ec489404ba65e0a1c29787c280430ec400d808300960e041928323027e0082025c0570a16020c00d802d060e0ddc1bc82910096017403083a10bde0ef426640618006020c048801b005a00840b4806908fe02cc30683d90ca5017600180830122006c016800501ce03940b4805d00d211fc69f405d876e000c041809100ae13642e9800500be14ec214819b09360552025c50b0006024426c802d02ce008420084770a7650140cf8777078e012c0cd80b30052029a025d0491602426c1dd90a08043000c048806b19ce066c21a8f9e8037020c02b84d9005a174c0028003034a012c010826900c2017400d83b7054e142c23f819f0b0a163c3fe86f70272180c1978307104e18ac1bb834b26de024415f80b3005200ac070807307560f1c09191172222535c88f4073805a0e4426b4067922a267c03d89688037012c010805d00c2015c0168005074e006c055807300ea019c115803505ce01dc0708863173501de00d8067006a01cc11582e10096008402e80610156015c00280e305ce048c1078015059200b43df819f09e601dc27380a18ffe3a3c85a4077808e1d044ce88d31302155418a886880cf012c010805d00c20e9c00d80ab00e601d4051808300ae00b42e980050006143c1d6819f0b1a16142c787fd07f6019c37b81390c060cbc3179367057e044c35692e9255649dc96390a723d24bdc2ff817f0f9101d602b802d000a0694029850d1cea08ac0cf84eb0ffa211c372867901cd01ce02580210036028c0558061074e01740418057005a001400181a500e617d42f880270a1a067c2c685850b1e1ff403381390c560afc33c80e10e0a135c09183c72222443486690bf041a445a039c5d70096008400d80a3015601841d3805d041e015c01685d3034a180c3fe819f0a121434287810b01421a0c091807300ea03cc1d8845709c6139c3f2815b036a0b0c59a815300ee08dc3ff828b12e501de4d487411342234c35c89aa80eb012c010801b00ae02ac01686030ffa326c0cf40738486189c033401b8042006c59d83b080cf043c121401b804201dc025802100ba0184023808300ae00b40028003034a016c048858d033e1424286850f01c6006c03385f700e619b409180a1054a180c4134073800a038c1d388ed127a232c49b893901860e5c229809680cf0014287850901c6143427983a7034a07dc0398e3700ea019c2eb81230c06153407980970182273434e89ce812f025c87440c18a9a202c18a815709f61e0c1cb938b0e52276204bd111046243e200dc05d000a038c03083a7041e1c3c4b7896d12e6233c1cb80c300363bc203bc269103a02ca033c1a503ee01cc02985f0804708c483940218096020c02b8003004617142da850d0a1e142c018802100ee025c2fb85f100e6180c302837700ce063407d40978006089c04481a503ee276c0888113046e091a03bc08300060084113808900ae008c285850f0062143403a85f707be025c060811300ee0ec2060cf57045e3b7204bc0570046143c285803100ea0f7c28685f70106000c010822701123d1c768819b022601de02b80230a1a143c284804b005a174c0028003034a180c311867f0c0a1bbc378806705d62dfc1bb8b1c8043015c011850b0a1e00c428685090b8a020c00180c1004201d403b85f707be025c7a34021806200842fb83df01b63d1a010c031034a0082060c0570046142c28780310b8a1434284804b008e020c0d2812b018200860fb80731c6e17c41bb8603083e25f4455896d12e6233c4b38021043503062e985f701b6049412f88490486194c1a8835900de1ab406040db8bee036c12f8653022712b4089412b80ae008c285850f00621434041800300ea01dc0958097812e036c25686270116043a095c0570046143c285803100ea14340418003024a358c12f80570046142c287803100ea0f7c28685f71eca13cc087813b0c4e0624009816c824b17dc1ef8031000602240088edc80ef015c011850b0a1a143c01880750bee020c001842f0116043c497807701b60492087c5d302f2051439286030c55036e4b6897b0bbe24ba04bc93b125e189c0894075834a018e64d81f68047020c02b802d0006025c301802300c6085c03a8179026a38ea05cc5ff026101d602b802d0c5e18b450682a703465134237882680c7020c00181a5017201d40318227046e0224064d0510462413a031c057012e180c011802d00c60a9c2f885f500a601cc00a858d033e11bc22c85d70096011c087814e80eb02e402b80970c06008c0168063054e17c40d285f50e0a0d84029822300961734199807300620054001858d033e11bc03384590cf21acc0e385d70df2011c107808301b601d4097814f092a090c03780c9102209fc13a828108ce04ac4dd414f92f222ac4b78251045a1e54127412f8006089c11b8089025b41f4118906c81b700b402b858d033e11bc15380830ba6000c09786f706960c140448b7b01b6053c08cc12d0231053e4888979115625fc4b6896f12e6160c39a825c825f00b404186e7021e0d7205cc057012e180c011802d00c60a9c2f885f50e0a0d840298223289a012c2c685cd0d66071c50e820f0e7210bc37c808300ae1364016800500060694121835d0dce0c143bb865d025e02e48d69223228a0484917412fa3aa4aec9608b0f2789))))) (q (q (q (ReplayFast.packedGroup 6 0x9c025805d129624444b889691156065419f858108c209540c087910f161d3404e804911e201e4059896706260b2c3ee8dbb1b560a1c6cf407992d2244446780c101da0854814405d804e00843e980830036017417a80030122032403d405d8006024403d80ab00ba046408a8005034a04dc053808706520a8417380b3013601e406182b101da032c0ff890e810f260c4c48913010e2532059c32902dd012e02b802d009601cc03b40238046424a053c915129e267c4cc80878b020c340ff87d68097000c041809100421f4c013811505ea0c0c02582c900a602cc053816f0182021c064c05d0187000c048811916024cca043c00301060244060801b129624444b88969010e25ec46785810e6603b43dd8213205103060d2904f20a601ec2a1902481670bd40018083012200843e9802716020694059905100f64c3a059c04b00a6009c01080030106024400d80ab129624444b88969010e25ec4ae83130b021ccc17687bb119d02ae08c828700b9029e00180830122006c4b38989122626044a6899300f6065419f858104961ccc73287910f161f043ee831b0426265411c86e10c42265a025c0270042045400180830122006c148838304da09c4014804b00ba01ec1438991131226041dc893080f70694064905c80bb04b4854404b929624444b8896912ce24bc4bc8195067e160416583130ada1e2c0c04029834a414c08c895d12cd009e01080030106024400d8057005a066c0338027023224444b883b1067e01d42c787fd00e61b3c1928087009601ec148838300ba09c4165829b005101ee00180830122046402b802d033601d42c7897f00e6244419f8971070e0b240298ce7005225ec02384330d1a366a013c08300ce066c0108003012200140d2802705ea09d409b805d054a2c4c194816f054205641738d310159009e04180670336008400180910036009c488897112d60cfc181807b010e012c01482c905960a4402e404b92960c4c02580f700b9021e00d894b0492094c12b8383125e25e469181f11a4901ee041896b0336015c016807b0ffa01da03dc0830336000c04886e1057e348c13894eb1a49012e4a5819b000602440d28319062623c402e82a5162605bc5c981591a6100a604189110b02065402b802d0c7625fc2c7808f0dc21bac34f807512fa25dc4bd896d0e62152422e85030fcd009e0418067033600843e9801b00ae00b40d28237067a012c013891d121e092c014890d037a0b340658e4724d247f421882130c760ec4495858f00e900a600d8083121e066c02b826d07060b2402982ed05ce249c464805d0e66066428383130fba0b14449938b01d624ac04786e10d1239744944027846e020c033819b0042000c048801b034a01ec4ab802913c6021c1c18053014e009c05981f708fe17c2013c05313ca00ac01381f11386236c2ec80ed2331029e49d85f3037a12bc93b4087846e066c0d2826d162624ec02e81bd035247f2014c4811a4609c4329838300a607c42fb893b005206f446d80ed22ad012e05389168043020c02b802d004201cc043804a814f01ec4d9404b8096008403980030106024400d8057005a00140d280a720a604648209071129624444b5811d042a25dc7cc94d3190e15041d8847d0719029e01080030106024400d80a7015603044a5891112e225a42c080c301960ac45ab40c3867e065418681a505fa40f481d8d9903020ab4108942e8183030417e823120790306041805709b2001400181a520fa414481f82870182187c580891d13121cb41fd811d054a20f483b840120e6128454240c1819606948288093108606f463140ab834a25ac4d9861f015608c483e933320a102ae0d287e0814f069406c404b8042000c041809100360694053804b015603cc06080c301b3412483d905d21520bf4143827912a225ac99482012671030e06180d912ae25c44cf81ff04ea032c4c481bd05ce24ea079c0030106024400d9087023241040618911023a25dc06dc6df0c15030601080a70096000c04180910036069406080c301b2255c4b8891d133e07fc13a903f1312045c150832911f903660bb80d9124a281c4af89a712f206542c0833f05a20c3412581ff06e6032c3c982b1030503660d2861b129624444bd8969061a095c0ca8581067e0b4413a83730f76259c3c988cf054a060406c811711e1030e4dd896b0c3626ca060c01b034a412483d905d21520bf414389830c161c3415040ab8ba60afc3569049210e41ec83584032155012e00180830122015c2e981a50d66014c11186f1057e1be4824908720f6417485482fd0095029e0168057004201cc0418087833601de1d880758a1611fc0cf407380ae174c2c28c888043020c00d8057004201cc03a80770c1a000c04881a5010e01ac349819b086a3e647d08f931f2e3e445bb8f9c810f00b4002800306462dec183816906ee01a41488481033e142453e407780ea0084041801b00ae16dc2c787fd057e0c9453d8a21057e000c2db8a7b010e024401685d30d5a01dc0b4806929d6348a03bc003012201ac349819b086a061203ac02100ae01d42c787fd0c020afa03ac0210106015c01680750316067a03ac1a508f611dc23c82bf069e0d4c183815d05aa0e041bf81f480e7015c2e9800500061cb41fd83ff0a6e1bac03082bf08f217e2030c50d0d5a) (ReplayFast.packedGroup 6 0xdfc02b94d106c2006c016860d00d2194c2fb82a70a16066c0cf858500e60c1c08a82bd00ca21f403d80ab03a6073403c8d75019501960d28ecf1d5a3b7c7698ed100b708542f1404b80920e1c1bb824100420b8c170803300ae0d8400d8083034a101c104805b00960264032860d08fa11cc1ef819b03c23b3c49880ab125d0196300847708de0b92025c08300920e1c1bb824100b6015c010836105c2082417184070b8a0dfca688033003600b42e980050006069407d86f101c22e8c18380ad170613440918aff0cda03fa024c057004253440fe80210036015c01685d3000a0694025819d069201cc37886f70092019404d83b108de01da04dc53b19ed01960cf87f70a1e2c72024c04b005a174c010819d06921bc437b807306a200cc02b83610036020c024855f02d614fc032860d173e120403a8d250bee4e54051845729d5019600181a50a76180402f84230be202240fa845705c901265e48361005a001400181a5026e025c09180650a7618041d485f103ea08ac024409787aa063c0eb4065979200b40918065012b067c043c4e705850196306800300d60264239847d0336025a025ce2f004100ce02b85d3034a2c4c16f8b3708360a84354832b0de1008600d8057005a001400181a500420a9c2c6804b006601a40358475033e1424287806508ae1f941fe808701ca2c7458982e72a55021e02b802d02ce295c1ba841101f5019602b80210b1a00b400d8003009600cc0348475033e01ac03283750662043407d4065806600b402b8021054e163400d8003009601a423a819f0a1e31f4052850d0136067403281e301290196010801b0006012c019806900ca001404180570b1a00b423a819f0a1e1434284806b054e0e9c26c81a501ca0bcc0b381f7297e175c04386ed0e56027452780b305ea027c0ba80c1051e1d2a060c3a71c2206940ba828b036a029c4818287122a266c9a48dd50aee195204fc95912e6247c4d088dd13e227d4189824b067e027a059c00d04b5027e34687330f0d02764898981131623440768722813700cc016805700420a9c2c6801b0006012c0348475033e143c63e80a50a1a0ddc06685f7012b54643064065810a090a019c02d00ae008415381a500ca00cc58980950482374c597403380ae006c010804b0066019404e802d0b1a001404d80e0813b090c037946b005a0a9c1d3858d034a0a9404b8b9b0246026e2878077033d025e0d282a5086a0e9c7d68faf1f6a3ecc7d48fb10bfa04a499c894d115a2614479898710960c641088397058219c2032c033005a015c01082a70096163400d81a500ca005403b819f0a121434287810b00620a94057812301360e9c04e8097013e1d8c0538397009e254a053c1a5054a261c4ce84f513b1027e40588f8813b252c478804f12dd026ea0c80131f4901e611b8f9504623e5a032c0330096015c010858d005a0a9c00d806500f2009c0cf847508e609ca03cc58d005a0a9c30684732a32067c28685f680cb00cc02580570042163401682a70036020c0028003034a027c0fb84350112019446c81f300a60b9c2f880e108e6067c22b877509ce1f940918fb702023eac7d68faf0fa23e9a032c04b003609bc3064033809600b402b8021054e006c0418003034a00cc032809f03ee01e4044809b019a09dc306409b80ae163401682a706fe014c0b485f10fca11cc22b4079834a09840f9837704810196019804b0042006c02b802d000a0694032807788e61832032c58d054e067c284850f006209b403281f506fe0b9c697816a80cb07c458e93ef0c2100ce02b80210b1a00b415380650066170c23a81d480cb015c010858d005a0a9c03b80650a1a1b6c0cf84730be901960d28005005a015c010807700f2012c153801b0bee025403283310c21019602580570042163401682a70036020c0b487e500c90256025802100363a5c30640878b1a0b6203cc58d08ea067c05a85090a1e0e0404a40778096015c010858d005a0a9c00d808306ee0e1c1bf824102d21f94a4d80658006022422b84730325012e02b80210b1a00b41538083000a000c0d2846f16d6067c284850d0a1e012c03294c7085a0fcc0a08b41060a2c74072838705ce374c12086530b86044c05a83df01120874243406580960014041805700421634016846f033e143c2868509054e069402f803100ca2c7428e80cd07be17dc2738a4f1226260449888d101da1662032c08300060ddc1c3950900b9012e002808300ae00842c6802d08de067c287850d0a1213cc1538b6b0036000c0d280e3054a048c013804b022a04dca5f81390dce0fcc22b82d30faa31f41c181f70bae057a025c057005a0084153858d08de067c002850f004e14240718b6b009610b40328031279602ba032c46f005a015c1538b6b085a0fcc0d282a50b1a067c287850d0ba6027c066812706ee0dfc30083070de9012e02b858d005a11bc0cf850d0a120a9c00d85d3000a000c0d2806500960ddc1bf830700ba028c0fb85f10c021bd41c685a880bb015c2c6841d2689012e136846f034a03340fa80a30be24d1454386010ef9009e284850f034a001407182a50246143401685c30bee139c33680a11265008604180570006008412180ef01160d2c0398026809319b408f81130a4e24c2013c02d00ed008600d8083000606940488021022a)) (q (ReplayFast.packedGroup 6 0xb404b80750102026c027809f09c6150204fc0570ba60014001872d07e6018204dc1a5012b0b84043cc9b03e9020602b850b0a1e14342e2801f0042006c016800309ca0174441854105c218cc22683f3272a01ac057803080f701cc03cc02d00f6067a027c2c3034a0a94001806b009e01e44da404f800601ac16181a5054a029c027894f12c213d44a6404f8586069415285110ffe260447a804f025101e64ac898b134209d42884067800a020c039801f0042006c02b802d034a1c9438e87fb0092067c284850d0a1e142c1d480e3054a01d403385f1053e07dc0408629010e01e4271801104b5021e1d48005000604dc01681d9089a40c43064081803e015c039802d0106006c01087250e3a01240cf8067000a14242e9949701b6126a033c05700e600b40418021003e1c9438e8049033e142400287fb0a1e038c00186230c4a024403c80a100cd01e657e901a80eb0694152838704da09bc1124049806600d63248261088218ba019c5c5005a009e0018049096900960d2830103e9007e02b81a5000a020c00f82a5004a174c150832b05221bd401086f10e3a009c2878375006a2c4c0168003009201e2013c5a51639009600f8035034a0a9405f8033162600840418057005a000c1bb82c900a60ba402e85c3004e01246e9802500ea24cc0e588d3112a05b40098f4680eb065400d833f00ea24dc49689451196140c39980ed02061dcc040837306360c344a386e11269020612b824b128618944974075834a05b404080ed0816239446b82b505620dba012c90d004a2452024c2a70a1601d40cf808b08fa39a2012c2e91192374c48c816d004a0202013c01f006a00b402b82e90b86020c019802100a6017416481a5054a02fc30980270b360124486892712562454464868d0afe0d0438a891d11320a9c3188b2112310126174802d0b02160c4f48949135a23a415380ed1ba61662013c01f006a00b402b82e90b86001404180330042014c02e82c906ee069415280bf1626184c00d8049010e0254037823f0c5a18cc69182a708e62dac1ef8dd3033e142401380fb018e1804a638115172e2b94278877f0e0e24cc4cd89a1072e19ca04ac0210c26007c01981a5054a02fc164805305d201240438035005a015c2e1837f06ee006c04a8115060e01ec0cf824509e6142c04d8949135a23a4076816c813706541a38cdf03062264318809b01da2254083409b9196233446a8253061a18ea024c01f006a00b402b82e90b86001404180330042014c02e82c9034a0a9405f86130036174c487890d124e24ac48a88c904a61a341a081990a0e18ec9af831b061a0c6444c8929122e23ac9c586310dce037c54b8103048a126c492804904650256043818129ee0cfc4d640878f1e1e4c318889d19be283c4d688e901da141c0814035834a2c4c15280210c26020c02b856f0b1a16142c787fd00e601dc04c86330cf2052c0b7834b047e180406b802f80de0454014c035123627745798cde803f0084309801b0106015c016801f054e00a42db856f0b0a163c3fe807300ee0264319834b04ca1d94300819d060e08fc07482c9022a01bc01a802f130d00d6043803503021e443c98815113a1c644f485ab1409021e48e89230a8e16ac1f5852b102500d60ca8365068e0cfc4f48a0f140a26b422d830f05c6141c474402f923625544ee8939032a0c4c1a381a08053015c00f850b005a006c0cf847719ed007e01080290c86021c0148387070200bc010808300ae00b400281a50132067c1c985090a1e025458e809d0a1a00d40d28005070e2c745278057004202642fa805d0226525c22985270ab605d4131801e813316342c7862a812b015c0168005034a16d4284850f004e2c74044d4bf02cd021e2e2807880cb18b4239863280530194014407b8042006c320849d0c55019601080570a1e12d202ec5d3163d012e0418057000a000c2c2805c805300bc02b8005034a01940148b1d0a1201e2014c02f00ca020c01080570052012c1d4819d00ee01e4286802709ce01a41d884e308a650fc311855b013901e625a802080ef1ff4192807280d30cc407d406580a60bca025c02100ae142425a4029805e008402b802d0ba61c9402580290a12135c26883a709221804377404b806a174c31581050be6044c3168b3b0d5a0a7c1ef816301a62b2c4c0402980421c941bb802f0ba600a40a4932080530084392837706ea020c017861300ae00b4a11802902ce0c14a5f807306ba01263139496805f008402b8087096900a61d480350bee0694091866d023e24c449b890d1292306c49e88ed147e149c1df85af032a160c66f855126e1008602b802d0ba600140d2802106c200cca68804906ee0e1c17082e3009600a43fe80fb0dde170c0cf80e103ae13cc28581230bee19b432985148053012c024838706ee090401082e305c20dfc02b83610036020c0168003005200bc30686530bee0a9c04894eb172500be120801b0106015c0168005000600bc0488b93016254ac2e1805f0a7601761fb8072805f00b42c6809480530124016804b070e0ddc120802105c60b8402b94d100660d8400d8083000600bc04480650c0217cc01482a70b1a017408d819e8053000c04481a503360afc0f0802920ba42a4143893080cb020c024838706ee0904001808900420b84171802f0096) (q (ReplayFast.packedGroup 6 0x7e2053c86b10824db2052c44907622b8c28587d30b9e1ef405283f908ee10640cf8297000a163c30084650de5029622483b115c6142c29b85308147554c92040a1a4b6027e008908e813b0f349dd409b8a52200c2444099801a3d7a04bc01300223e3a04ad3751cd635e2048c86b02f5023642985d08113000c9b94087a96600fc01d8f94810b0034795408380224222040c0131e0d01ee03d80132b0501ee03d9027001a3b2a03dc01100f3003caba4077802640ba03ad59320d901ce009918880df493c009917080d31ad426e82b50d2e50f2033c2b310dd01960058f3c80c70acc5e74061a60a4a5202fc01322bd017664a8e1280af004c8bd40538bfe48f2027ccfb2101012e009916c8093003c84b4035880228b2019c00f2121008e019802320c500ce6c1822f046a497a016c287005900c600193a6805f1f64380402d83b606ba015cb4b006d00a63308190804f129440d40258cae4d92010ce3f085208840b985ed0c19007e23f802b1b81006e5c687471711005600080910116005411494ba802b00045e394bc800b16342c786328007000c02b80050b0a320a002c01b029a000e02b8021003e0014001858f0e3a00541c380248007000c002801f0042020c02b807b0c6616340324003800a007c010808304c2000c00a807b0096019200ac0050042020c02b802d0029000e00f8261000a00840418057005a000c00ac58f0e4a009a001c057003e09840168003017e00540b3802f009e045400280210c26020c03d806516fe0e0c039856f0b1a1ff404c806f0c0200a2017c005003e008438e807b0706014c170805c802b001400f802106fe01dc01a871d004900160d28003017e0a9400f802100ae00b42da85090a1e142c09180050e4a1c74024803104da0054a1f823f292e028ca5f8164802b006c00181a5017e0a9402b85090a1e017c0418049002a0084002871d003e1c943fd81230a160ea4016802f00660274184808880bf253446680c512b1012602b850f0042001438e801f034a000c05f82a50a12048c285850d0b6a00b406681f706fe17c40b38623297e525a019c021000a1c7400f87250ff6015c287850d034a000c05f82a5010600bc4898981132623444b3833f01da1ccc1258146805f015c2878021000a1c7400f81a5000602fc284850b0b6a171400d8a4f0062138c13681a5017e0a9409194970c46114c058805f0c1900160d28003017e0a9402b85090a1e048c28583a90a1a13cc2da80210c26006c041802d0ba600d40b3816b297e1bb40028061013a114c017837705924ea407d862d018e348c64d801515ca0c4c0198049068a0d1c48840498e5e03ac44c889f0c623794125891112d215a4467403391d203144fa402f8ba6015c0418509034a000c05f82a50a1e048c016803502ce52fc2da800500c205ac285850d003e0084066822b006202a42f8819d0706189c1ae4005800a007c01080570ff60de404d4005834a015c286801f005e0082001c01f0042015c0d28003000a1434017c05d03fa0252002c005006601e2002c0030066007c01080570b1a0264319827711060172001c003006600d400f80210c26020c02b81a5009e001403d80650ade16342c287fd013218cc137834b047e18fc30081f5005e0c1a01ac37500d1001602b850b0a1e00cc00f8021034a326c0fb80050c5608ac018882d0c59001600f81a500ae00840168035193607dc285850909e6013c019800301060014137860103ea0b9c697816702d652fc023809b0752028448a89a9133626b44d0899d0b061ccc41c403580ae143c28480330006007c01685d3000a1bbc3788b7f01ee0392019c003003e008400d808300ae00b4002858f0e4a1c7401a838706fe0bb41738033033e14240728167011a52fc024403580ae008438e804f003e163c012850f0a16033464d822a804b00b40cf80350049013e029942280931404a4b4003803e008404180570ba6001400181a5009e019c04080630b1e1c9438e86eb009204e4284850d0a160c1c24d807506fe525c0fa86230be1018e027801f012e0d2c418809700ae020c010801f009e019c040804b00ca142c031834b1d0a021428680750ba6000c0d2806117060c1c1bf8086812f008431984530042015c041801f009e019c040804b00ca142c2868075034a025c1bb8086812f006c001801f00ae020c010804f00960194285808100ce143403a85c501ee0e4c03180b100d6011c3168d230a1213cc0d28087002a006c041800306fe0b241838115170618042a28133020d018e28581a50062018a032c02d0006067c04b807300c9025e22280f9042d0206033804f003e00840418057005a000c28782ed00924d0410b804b0c8e18b4039c34b0991012e02b858d00ee223c0254067803e013c07b8057000a019c07080730093007c010808300ae00b42c787250092067a039c0030036007c1768427005a020c010800500ae019c10b80730102161437386470c15020601080830ba6001400186ef02720c949b384652ade4c82039c003005a020c010800500ae019c00f82ed084e085c03985d3034a16943778139064a0c1c23283792ade07d2039c00501c6039c174829080cf142453b404f80ae0014033807b0a1e013c28480e2809f015c033807b0a16143c28685d30dee00140018083026e01cc00f80210036) (ReplayFast.packedGroup 6 0x17fc2948c5f090a128c018828a8137026c05c809882f700347b340b98bfe14a473e800d00623da204dc52901364acca7580f3046210bc05c8ffe813717fc29480f3013610140bc93550946443204dcfaf0946026a0bcc5ff042a0fbc98e861482ef441c95784a302ee4c5495d4177829617f4251817594b6294204dc3d914a2136404d413f801a04fa0b7c0f31f7905b6089816b802645ba0b4c00d1ed23aec0b3c40526ad057e0068f4e80bb073402e414b801a3d82057c00d1ea5025e0898097011a057c05d8011029620fc05b873b002640b403d807f015d052e0088113012e02340af80bb107e057c39d8011029504ce044813282cb073c3d1415f8222044c04b808d0022135407d815e82b721340ad809282c70a1468281c10125057e0098f8f02bb08542ff884d1b121d1c0df84c682b71e840e081ae82b31fcc668839f073a122c24685710a8e13dc231882e82af00dc7ad40b9842a02e20aac01322b9054e07c8ef682a302248b5414fa31202240e7918f029b550c031918c829720dc25941498e7603c495b40978156025a0a3c00d1e15051632f8afa816712ec059414380263c1209fc0131e1504ee2fd8e7882634a542b08f58812f025ca7c40358e9200d4a1c4097812e00440988529027610a404487490756127c2468821001a045c3e68ed528ba3b8a09dc4b30a5229ac2ff813b002656fa09dc5ff1ae200da09cc00d1ea1025e04b8139002202248528031214604ec84f81cf00c6421209dc56115d904e604b81130022022426a8031027204ec07c8bb7027e05060068ee2827f018c400413b81f22bba09cc5610fc618fc09b85fb210e42ac85481d300c504de1e693c8806b127c01a41339ec23dec55c8f7c812f046c0998096826b004c7c7413382621014a7c852926ae00440099355093e00dc81b4131822601da097c013227504b620a87e4825702dc003412980222002093c3d706d5044e9e58113002651ca011c0230f92425a092c08925e5048e01b8ffa823f00447cc411d801a3b7208cc00d00223b5a057c013002240cc80b9039015e40aa089d3cb0232044c06d84170e76046e00884b2823304649e580a5023600340088edf00b63ab208dc1192796029408980f9002200c408d909300b63e6a08dc0110236214c3cf95131f3e085457b81b082370044854805b1f4104669e58110822f00346354113815600449e5883e8223004453540d3893e034a087c03723810436265803682170c340a140b381660e32081c4291b7d00ae32b802b05ea040a083c7970059038e009801101c5041614384a11b65040e01b849f2612338498684010b76082a001c003277d040600184da81ff000c9fd40fb80064e9207bc003092503ce0019312800f000c003408d81120232069d3250755023606991c3015646ec01891c1011a46f48d291b500d24492046c0d3011a03cc2b08f1681e7034c005912481db003407640ef80061752069c2d7011a03bc079803101f2034c0e780f700c603a207cc2c7079e289c1d840f3811a03e42b080f281f3023407780c9006215841e680f7001a3c6c1598063050e071c04981490bf63c8a079c00d1e4d03b60098efe81cf1014670409580060252071c00320464c4c7dc40d3801a3c82063c0d30765025682093131fa1023606380e3064202348de91a5236e46d404a80312381025625082872a2a2ef4433408d811a47748d481cf239e018c01891e0811b032404680ed039e00c404a82b316720a1c0734095a3ae025489440ed806247ac40291d3157247aa046d1a70bfe00c404640e38642031c00180e3104646ea071c03101c6039c07682b3050e2ce40e78013225d03b6009912881d7004c89340e7802644ca071c0ef2349031e064803101da031c8f191ef09422c2c8e640c781da00c406480c701c647848d491b723be473c1598ab9001a1f1478e886b14a20f6426c94b926a5038e064803101da031c06480eb01e617fc07191bf236a47045b280e701c1038e99c884326524c5c07c84a115722c8c8ea83b701c6071c0a440f9a3da0044006904b2a963c92079d1b32396201407940e7838e039a075d1a5235a46bc8d385ff0022172caa8903a818f17ec06391e1235246dc99c93291572473a063c5fb01f2023499c9329018e21143d29339265208c400985e301d644a207cc5fb011a4ce499480f9018f46d48e08287018e507a07cc5fb26724ca407940f7801a3c92079d1cb15724712046c08d235d03b607680ab237647940068f1f14a20f6464d8ba881db03b405591da81db03b400180ab237646ac2f191d1042a03c40088fd526264112077c013224503b605591c681d7523c0d481c481d3003478d40e7876e0522072c29d0576132c34340e3909a33843d08401035a083c6eb40e189420a1c5de8af480ff0f3c1d9821909de0e4a02ac1ed29d60154a3a880f00fe1a4a04ac4dd056e0252063c5cb0d1e031a069c0d30761032606491b881b7000c3a740d98006137a06bc23518fd02b67f48fe5015a3fba069c4e30e7103368a780cb802240b2064c0132255009660e85930049031e2508ae0818b339c15440c38442375a060c5bf0b8a1344059408f8dea023c37740b387920e94237943681631ee405a94bb06f25272057c1cf00cd02b605685ff1fbd02b60558fe71fc23fb47338fba8157000c41140a9879e)))) (q (q (ReplayFast.packedGroup 6 0x25c089808d05fa2ddc00980bf1c0646448cd80b301e621dc8bf8fc70a3e5712057c09d00e2017400981252179027604e80b7015d027605d865f016e02740098071012e044c0e780f30ab23f0c8c782151a8605943ce8d89040a4ca499d40bb8056004c0899187016f02dc04e8145000d02de04e8013039e01c40158097022603cc0038fc5007e458c04685ff2ba502be089958e813b004c015809d1c0a0274009802b022602bc04680bb22c502be0558dfe813b004c0e780710056044c05780b70bfe053404e40b79a920bf49a1809c815f004c0e7807102260a1467c879d265202bc05b80bb16e6023205bc02b0226461a057c071039e33e43d0941080e3004c0158067815645c2031c0f3202500ae00980c7039e02bc038802b0e76044c031808d016e019c2ff815d1a0a0034aab9351087a42da033cdfb00ce0542031d2e320ea550c0319168818f02bc038802b00ba025c06380fd1b19031e29480c701a60a14006813305fa2c9413c849f0f961cdc1d541339eae00d41e785fb27764aaa069c0c722ca2ddc8cd800d006e132c0a940c78e7645fa057c05d005601c40a49173039e00348ae85ff1b123c1c21e8fbe815314a40698c5e80e301c4015805d0226004c0a74071822600ac00680130e7645ec07c8f6080b70bd4aef402b80e2073c015805b012e02bc05480c70bfe0574682815b001a0a1c0798ec5021a3aba063c137015302bc02d80970226001c01f808d25c6025c015805b002602bc1e793bb0152025c015805b026642ca054c0a922d216e40634133879e4eec2dc8162815f025c079802b00e203e408980af02c2350c006879d00624ca409940af81f202ba038c09700ba00ac0898071002603cc8b2815d1f8d03f60b185ff22c901c60b6929c8057025c038802b002603cc7e0402b82ae01c402d8485012e044c0b480fd00260a1c07985ff000e00fc0158fc882d3004c038816f012d055e009807102ad05860068ebc82af025c089816880e3004c038410b893e055a038c10b02ba457c04b810b02f6073c242840500e24eec6c78453076e0e6c3f688410bca18d414b9507292d01c6085815d00e2459a0a5d35502c2052a038c405012e044c038817882f705740bbc05d22c9042e009810b00b6044c8b082151a861e6c3ce930d265205dc17e8097022605e6098808c82ef09ec0e1820682170174089807280b7004c044805d012e044c8ae805b0bfe03cc8b9810b1f7d016e95f92b901e6073c8008d6b0f32016c95d8d8f08a64eec01884d9076e029c95e416d81e64034006805b1eee4ba41e793ba804b0edc01283ae82d303cc7e1414381e63fda085c1cf1b11041626c83b7014e1e6204ec0892b3d017641b805d0226041404680bb013a042c07880131c11042e02e8113020a023405b809d0286025c39d810b2a96530a085c73b021617fc0098163216d042e6f092951cae042c87c41058156025c02e8143013a20dc082816916ee03c401892da82d303c49484105906e1cec0068105006205dc2ff8b771cf23dca082c105252a17ec5e093c8813b05a40a1805d012e004c0188e0b1c1a20dc8b69177051e31b425380ab001a3efc7b183d9013905a6009805d106e052639d916c828720dc02e8113028602ac0a492ce82871cec02b4029851600a425192c28277022478a410b8bf6042a057c113015d04de006814280bb025c02e8131807e001a085c28510864ce4049933526520abc1568cf9036209e40e4810a824b0a1407ec5ff02b502e60798ff0813b31f4a0a80fd038e327a04dc0f31fe9023e009917c80bb02ac089808d012e0174047809b0ac202e4006809d1f0102e600680b91ec63d5406c87d11f09026e2b0813e811f02ac047809b00ba044c0468031001a02e67b18f5516ee3e0a047c09b00ba025c05c954b29d60f64528808f25b217ec01892b125b6031e143815a8173025c089808d01360174063954b29d603cc21780ab1a9602e417e8b77268600c409240c7813602aca75842f012e03ccaa5805d01724b048018231080a08541be40b99a960e147fa409b8226026c09f408f8886197c06384ed071a14b42b1808e813705b402e8113011a025c04d80132a960bf40b4409b822602ac94d405d8226023404d805d0172025c006809d072a04c42fd813680bb026c02e811300621584a148b5309b202240068f7b1efa3bcc15993b48137026c089808d1d4e04ea082c5ff05fa14a401881051cf235141c78178820b041498c934301124be209dc09b0226023404b813b02ef00c40bb954b027105de6c7954b277613641db94d702ed04ee018813a82f300347b9413b80c214a409d81550bf639f40bbc00d1eb505560068f58827714a409d814ba55a03cc9ab84051ff1026e02e8113011a025c04d82fd02ee4c640bc8d8f277600c426c83b70296535c0aa4179801a3de20bbc113011a017404d801305fa025caa58169a63203cc80782150bc6462a0aac00d1ed9052e0068f7a8137044c947805d0226023404cc12122c10176089808d02aa025c02e8b530226025c046816b0136052c0798031013214a40b4414baa96025a04dc113012e02340aa816b013603cc0bd8529001a3d7c0bc8eba81370554089808d02d617fc73c405d80ba026c05cc5ff026d026e2b0814a80bb05dc294809b01724414229803129d64ad402e8f5e8173) (q (ReplayFast.packedGroup 6 0xbc0158053249646d407d806f1fc1017e39d924a80a700bc91d404f805e011e055924e805f03e400280ab005e011c0158005019200bc003803f00ed011e078805680671294027402f800a00ac064802f000e00fc019402f815603c492c400581f20014017806f000a011c0088053015603c4003803f01f604d2029c0ab000a03c401580e3008d00be055800501e2011c015802f00be014c02a8007007e531202fc063239100be055800501e2011c0158053000e017c07d803f00d200447cb92ff011241f483f84a110a61ad40b382b30f96219c438866f0cd61a5413d8283067600ba034c0ab01e2001c01f820280bf00ac075804680a70594023400580a6011c0b7861d0bfe00440099339108a4ca43d29185291e09f40dc81bb038e083c0e285e3044e02ac81680052301014e02f804780a601a40238073015603c407d806f0bfe174401888531fd9020e2e887f307822c8c24f80371fd901ce05580f101f63f9c037c4050bfe17446b487f3085e333c9fc404780a600ac03480ab237617fc0238fcd080a338424f84a1021d011e05580f1008e001c043800f224901a604480ab00a603c403480fb00e606040378fdf21ca490c20284a314a21364983407380de060405580f101f649247ef90e5080a128c1cf87f1109600c46c3924680df000c2584069805646ca031c0550119014e044805280c3085400d4053805646dc91e805323ea015491e85ff24c600c492e80ab24b64984733914e80a7014c2ff92630156496c01892611c22031c0ba925c80a700c407b8096809f0a2439e4049807e02ac1da808b030e525a019c15320c900ae07c8033005605f2019c02b00c20124037805300c601a40448033094200ac027807301064eec6c783b709b20fb4591408380224272039c80528b9013e090804e80d301a497f8033024200ac8c6406980d203ba037d28f0bfa02ec969921d01124bfc02a92d725aa4b44159801128ba42343e280911b1d01a632b8ba680c30124030876f00c700cc015809880c3014c015928f28164872029c0bb0091013e8c5947b22c100162298004809300ac019925902424542019c02b0156499405594f4805703e4019802b009e14a4029804928fa1cec2ff92ff0172059c9454049a8fa17fc02440539d4e4a02027c0ab005601ba024d203017648ea015c033015601240158055009e114c9dd8d8f076e13647278819102e4c5c02980f101e651f42ff93f902864bfc0448ffb014e3ff2029ce4f10320154a3e85ff25264bfc0449297014e4a62027c0490a5200cc055804f01e203cca3e85ff0bf63fe4202814a805701242948033015600ac9dd8d8f076e13647278817262e014c07880f328fa17fc2e0839b073a101424f812280a751f42ff8179247900ae024947d0bfe17ec905802b2489013e0248ea700c1012601980ab0092015402784532776363c1db84d900a603c403185ff01364a8c30e8031080a4aa495381690735018e05593bb076e03c4a0580ab02da026a029c0ab1d464a42027c033009e02ac0788d4b01a6018a027c0ab24b602ac0474049806602ac0bf804f015603c4079804900a6481a027c5ff009d012605580f101e602ec0558fe7015647e4024924080c703cc055809b00c651ec7f3405385fa4c24987932b261a070c67291f9042a3f9a027c073248101262028215177e33ca019c11500660124029804f0e76001c07a861d04fa0154a3e85ff00d24bfc04184a118c2205c41d928d281e4a1a034c27d0a52494492b92ff01424952027c049009d014e03480498066187408a80330156014c078800701ea0124a3e85ff02924bfc08a80ab01e2001c07a827d0a520154008907d20fe028483c41498bfe09f4294805525fe491c9249243014312849e14053809200cc30e80a100a617fc839405380a6028484b82b300aa4244294814925fe4252050c01100a7014ca3e40498066187401980ab014203c4003811501ea09f40249067214a0acc04985ff20ed012608a803301560284078800701ea09f402485ff002206060559240809302ac024809281eb53b402240698156547a024d5a901ea454a019c089015600cc52894eb07b22ea42e2858d190a115a019c03100660124034947d0bfe45740078b3280d33a9c0908529227202ec03484a1050e45549e1915a80d302ec8ac4049815601248a080bb22a501260559059015602ec9a340338062013c0c18181030a41540198069009106160079094830702ac0bf40a1815602820c0d14f017644f20bfd25b0176487a0bec16b249905ee7a1800b22a105e605d920482ef002c89b416f817651620b6c40527a5058615a8093279e1e020a7c16122b505360a68285029d05a605387ec82cb02ec60c416180163d320adc1e5036d055e15a80930016293a0a9c00f22a1027652080110139054683280bb20ad053e14491fe829b434414390f2829331bc9bd414583724cf40dd413384fa2e92092c295037103f614c81ba81a710149d940d1880a1b42063c2870e7901560688055000d00be2a4802e80530e5401440bb834e00aa05bc2ef03a102ce0cb8b94815f18fc3f1409d801e44da04bd263229e49847f182b5167d00166c78633000a1c74a4b40738056377a038c00d00bb004c780402b802600ac04e817680570174089809d00e6025c0578003015e0274038802b00ba) (ReplayFast.packedGroup 6 0x128ca2e80270f9642a43b386570e0a00dc0f4827d267e3e7a040c0110101016e0258011281603fc8229019209a411c25182b3004e317c995805b2095020607f8101209101be00680810156003403794c11e1a004c0258ee5106e3c3c09d802725fe3c4a037c04b001a01bc7a78ebb1dde02ac7b184a301a203ac03980111da901be006806f00963bb430e8f5d056602ac7aa80312aaa3d6a037c04b00de022404580a51df23bf43e880111dce2e44764408b811601cc03d408b814a02ac7c08f8501161f445c88f1e80df012c0378eaf1d7a17fc30e8ec70566323c97f8ec480df012c04b806f1de5025e04b84a3146a17fca2087cd006202247bd8d671ef9025e0558ebf00de3dd202bd339109a4ca43a3938280972f4c0258057017e025c00980111c1603fc84240978096015c01794868097012c39d80570136187401880db01fe03942ff8097257e4af407580b90942130495c40e58e7603fc017800301d21cec07f802f01e600c400680eb1ed256e475d40db81b617f400880e481d700bc7b040e59666029484340db8c3a00c42e8801119a2422484584a1295e40aa04dc04b00ae00c494580db0e76338c00380f30082026c7f840dba38a000c08b80a1814200ba034c0ff19c5012e02b80b10095015e02b80690056526203bc0db005d01a602b861d00d202dc03b80ff29e901de30e805700d201dc008809fa0ee42642fe80a5214101de42687cd016e00440039077214a4264021945d208901a60589291259e4b7405292d90fa2476c5c8809e80af015c03b8069016e03cc072406980ee015c01580eb000603b42ff8031001a1dbc75980691e4903b6001802b001a3ae478c84050a52059c085935481d7015c03b802b01c60044006806f1d59038e015811680ef01dc0018057005602c407185ff001a502c78e40e3816204e203bc057005602c408c405780ae01dc0528013016e03fc30e80a1002240e481a90290fa2408a03bc057279602c408d40578162015c05b802f00ed03869e5807a80ef01dc003803f019204840a340df8e7603fa061c73b22c502e605c80c30e4a087c0db81bb03ce0a62061d56f017208f411d821f01f902c605580b10176044c03840b1818602c400a80f90251030e05880df018617fc017815e818700bc06180df0162000c07480a9290d037e058816a818700bc09480b181624f2c061802f01be17fc09f40df80064f2c017940b01d9030e05893cb01c502c6058801787ea30140b88415002e14dc1fc40b1818603840178b53016217fc06340b1805e02c4008811d001a3b6c7708e671d95030e017808900fb00440a0406d885208840b993d10c1a01f40fd40218186008200fc0df003e01b2061c42901850396015807a81c700bc09b40e1805e045a063c00d00223b62058c4cb057607e465c8c5b053a039430380b0810f00bc03d4071805e01c200ac44b01fe03e420b8087002a1644ad040878006301404340c181560302029c0ab00a5023e055808e800b069c002404f87d2013a05cc1eb024902de05580f08163145c05b40a78156450204bcb0f012e4a0a051c01f173d0286021812a8083010494140598a3e016204dc52902cd025e58785fd2575025695985fd25010246016922e811f014c909402d8c2600b2043c44b008203e420b80b0805b02ac0164083a34a048489b402d805a00bc089808f27960fa48f8808723e6090c8fc80830bfa08d40488c5f00b64c3a048c2a509a6053462e408f81f200b2043c1510226413a029c053244d00ae1f4802a8107434425191f480e7112cab0402d805a00340bb402d80ba3ca200ec001019d001605d801d07d200140a7401d810e0a14039801d00c6020c252802d0bfe323ca06868f15c100b603184a5001200b4a14943509b22b9ca06402d8012023c2fd802c811f34140ed9242810f020c1438073011e17fc5bb88430012002c99a8dcd036208540438006811f020c00e808f16a64392047c073011e17ec048802da0be490c9229323005a4eec0828d8e81230024039408f820e490a041c073001600c48ac407380e617fc041407387d20014039828501260ad47814073803a0fa400280730106210c99a821503623bac086852281070fa40028f3c80e70fa40028eb700c60fa4002947d011a03ec07b95572a86055a00ec0bb003901a625080e6803b01cc031808f00d217fc0189249248e038400e8b6480d30fa4039808f00c651f42e8808d00d22ef44298091177e10141cb8082812303dc01890f2811f018c1f4800501563cf42ff806f28fa174475b808d177a00c407b8dc280e70fa400294b680d30a14251885080c701cc03180688117004476d4073801a02ac1f480051e1901a61f4800501563d12029c0ab00d2014c039808b001a018a045c5ff07d200140558f4502ba3afc07b81631de901ce055924101560fa4002955280a702ac0298069a3f202ac1f480050951018e055806280a70fa404680ab000a028c2ff876f01560fa404680050146014c031c00b22a5014e17e85ff07d200140558f4516ee4d0c7c180d91f0900be017817d005703e4027802f0056014c025873b2a51014e027802f0056001c029806300d203ec01f806f023d01a6027802f00560044037809480c7001c8e7803f0211014e017804f000e014c01f8ce280a700bc01591c4809f03e4017804f00be))) (q (ReplayFast.packedGroup 6 0x13404a87e5080203a49e5802900425292026c0a1006201d4055804d014e031c7a2404d804202840638f40809301647a080e71d6d00fe9ae804b01120014055803f004203dc04a803b00b602a48fa403fa6ba00bc01080b7296d00b621780da804304b40448021009600b4002812d00420132016c021011202ac02491f3013a47e4900803f025643440358031015e01d401991fa8043012409680b1017600b403180bb009204bc05d80b1009204b4010802f25f900860558089006202ec0248077004248cc91c84a5021a363a010c12d009200c405d8055005e008202ac2b301d901265e98003809200440018029025a00bc03c4049843201ec30e812d005e02e40088031106e022c04093d10ca602d402a8609084a55dc2e4804880f74bfc30e80af025a00bc04080b9018202d403d845300910156385860700a9043e20080e8821b136407040098156490425280e109b2568401480091e7a02ac92080e109b202a4163923c80b3002c02c4069a79600f2019c069006501b6034806c821701a4993410980d2215a083c0692825039e03480e6820b01a40b0410380d21dba069c06901a500d60348034820301a41e040ff80d21cf207ec069167903ee03483f081eb01a4a3c40f180d251f2077c0691cf903b60348c8e81d701a473340e980d23382049c06901250396034933281c701a462f40e180d2503206ec0692635036e0348be281b301a498440d580d24e1a03ad15900ea012c01595d080eb4f2c03a40d1803600a2065c28714d9031e0018086818b01a4426409b80d231ea043c0090051010e0078028807b003c0098029810e00f4021903d20be00a4034940b20c100f604d80cf20c500a682f80c50136418c04e803d1f2a4184014812d207900a6034837b005228ea062c069007a3e54830809d008640f482f82fd1af900f601e809b082e418a061c3cd176102a65de80a2814f214c051409b80d2174404d80ab20ce029c06c8a3a814f33443f987da814701a42e8409ba0de01a4055906720c2016426e85cb006228ea00fc0a329da05cc71f84290442007c2044077802202ec04e403b8076396a034c06900ee025e02c914c80d3002c0344095893e00dc708408b828a020415181fb269d01de006806880df0044089406b805a47f2034c06901760044089806b0bfe00bc798406b8176004460c406980d617fc034802f1e8501a6052806880d701a405280691e7a03e491e923f01564904039806b1fbe1014209905f2aa24c1a035cf3d01f248f405592410e7603cc258406980d201ac92285fb247e01bc146923c80df060492285fb247e1cec0374073893e128401b924680df03fc258406b80d217f42ff9269015649c4035925f0e7603fc2fe957280d717f42ff828d24d101a679e85fd1e91018e017945a80533014014405980b201a489b806322a202948ab914b082e3eec030807280c701a4031913680d301ac8a88059229617fc41b91550156454c044915b00d242c401992ff22b101ae02c80a522ae04b48a58cd5224901668a5805900de45440358f03001201ce9e5902680df453c0559153009e17fc781803122b212840738fbb0136560202cd14f226e02ac8a9873b00de00bc03b8fbb229602948ab80ab22a6544c0308cd100b2409a037c0e100c64542036c73d283a2cf2035c0a522ae02ac8a980f9229e1cec0809125229633548a64069a2620fa401780ab22a602a4892800300f5018e044800480b702ac0319264809b00bc3bc404b805e05ea01cd06f00123d32014c6a3097e05c2013c0bb002204ba011c013014d00860068f38802300c401080230042035400880ab250a008403780f925021cec034402381aa008a008c027004202ac06a804b00de008c07c9109220a1cec00880ff2039009e01080a501560354025806f004603e42698027005200e402d8073048656c42fe82310bc63384a06820f009a13640ad80c514a9016e055804b0052029496085fd19c2538ca8740398156400c039811e804f008406a802300de03e40528095002202ac95892b500b64202010c06d29da012c0b982e705460cac18f8a750442022c01c929f21f60084947928301564a6c01386110c16108c32981ed0136031a013c6110c16100431f9357253a147c01386f50cb64a8201cc0210096022c055806d29da05cc110801314ea0b9c15183290656038c06e8039012e01aca408401018617ec305863f02a9030e670915e8173027c05140218116563c036802b0041028e0b982210852028c71f409f8442040c010408b805e022c09f409b816e03ca045c06d015653b4025817305ce0a8c195808b00260ca41108011005e17fc421931700960034765803900d610047848723073d025e01c8cec81170884214861081030e1c53a814480af17fc02b406d805e01ba02dcbe7052501561d3813d07550086010806c804701bc07c802300de00bc02a804b022200bc055808a80ab004c02a405988960a4ca1d851f0a6e049ca3f848e80ab02ac08080c322bd008e03780f900de00bc0448055014a012c009805b004617f4805911123be4b8417e801128ba424c3e580590525008e025802f0112004c02d80a5015600440408023011702f407f4081a796410a02dcb9101950156037802f0056022405b80ab00aa040407f80a50096016c2fe80810022027c80f90ab214e) (q (ReplayFast.packedGroup 5 0xde069800e806b002460c91f0804b02ac0048024801f02ac004800f004b481c0089240801f003c0048024801f002400791f101f20212007c0112296003c00880292796000c02591b3006a0192012d23d00224812004c0bb0011005e06b80528013011c05580092482493c8dd82fd00b6029493880d7021600a410a860f1fcd0026004801700960124925923b014a494c012807501de128428f81090526013c7f04025814a00dc044849f01c60384080851f09b20092024c009002e012c0248055247a01cc054405585fa039403a80370e0a127c085820f042a2e84308810f1fc501260048017236e38046fe80a302b2010e24f84a10085002600b804b006201d400491b52366105c0628fcd0f42032a004c03100ea012407282fd0011012620b923b1fc208540528048802f069c1f4804c8013005c00490e480a74f2c014404f80c200a2024c06f247652ac9e580d0808700dc03a403b8002021a01ccf47237a009e00180868043009c925401d804e47ca00ac02f1e89004e03e80388017004402540078206009a000c00101e500160008006800704c4000c01300aa00ec00a80550e76004c000804f28890006010807f002601540328013002a00740258005034e000402a800b000500860028021002600540009249003a012c0838047238500160108013000256cc00292008077012c9e580428043004c0108001002a015407580750cae0122002c005007500860098021002a015439d925d01f228c2024c055002a137400080e1093e0412010c837004100f602391b6804301540348013002a1cec01780631e81000600a84850002004c02440018042015400080cf1d050086009804f00c63cfa00ac0ab00aa008402f8013016e016c92d801500790086010801321da493c05b80588043017c05e8053002202dc010925a80a7017c029809080c7002c02a4053814a014a02cc05900bf493c009c01300a9016602c925b017e017a02cc28500aa0ac4049405580c6015402c802f1e12003404b4063812e02ac058805f804202f202ac01d00aa016639d80b700cd01569e580cc809b03c4046403f8022023201dc01d0095000e1f4802f01563ca401d8f41020e000c78b403b872a0fa40178f41007614a401f8f1680770fa4017873b00763adc202935725fe01d201dc3e9005e00ec78b852901f603d200fc09f003d011e026803f0042492c0188075008e022492b84a101364532023c04d007e011a026c0110176044c0478011022602ec006802b006200bc0538f388057003405d80110226008490e802b1e5d012602f924e807f00fc026802100aa00bc02580ab012a012202ac0ab0042) (ReplayFast.packedGroup 4 0x24044800300de0002001c00f001a00041ca8007005600fa000c0ab000247e404e93cb0096011c0264001801a004407c8001279600c403a80c3000600147a393cb010d001600780110052006c10781bb036e09f40e3806d0025000e9e58029014a5612000d2ff001e003400580f9002201d400083a7075651541db849f000a000c92881070071000e008807528aa0e9c1db83ab093e0014001800f002203e47a6800b24ae041c01391c2800b02ac008927524de000e07f813301f900060028401001600b4006840107620edc000801f00290006055800f018a1f3406c930d002220dc03a8003000202b400b924f01aa46ea00bc00f002203643a9800b01ba20dc07c80f10a42470c70091bd236a3c5c01980fd00ae077400c81df05f20bdc0598050802b011c022400d801a00540078011002e012c0118011003a0082011c0572495005e007801124960074052801724bd007600782fd007900560068011002a010c0544015803a005405580110096034c01d8fe6802b02ac0088014803b02ac00893cb29fd003600e800d23ea011c055808323f10036011809d001a00949e5921c804b027406f8070801b00341f4802f00b9003e01a8011096200dc00280032796009400780c90132010201bc0250002000c01b80f11f9d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40249 : (runProg 6 (evenMask 217) (s40249,get4 s40249 0) p40249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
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
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h83 h85 h89 h99 h114 h115 h117 h118 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s40249 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R Z6984 u89 89),(R u65 Z28 65)⟩,⟨Z1046,Z4698,(R Z7499 u83 83),Z1046⟩,⟨Z1924,Z5393,Z1924,Z1924⟩,⟨(R u118 Z2774 118),(R Z6299 u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z334,Z3866,(R Z7118 u89 89),Z334⟩,⟨Z1312,Z4930,(R (R Z7633 u85 85) u89 89),Z1312⟩,⟨(R u112 Z2076 112),Z5570,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2994 u114 114),Z6543,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z586,Z4166,(R Z7234 u85 85),Z586⟩,⟨(R Z1490 u61 61),Z5077,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u48 Z2255 48),Z5742,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z6765 u75 75),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z748,Z4422,(R Z7358 u75 75),Z748⟩,⟨(R u96 Z1649 96),Z5213,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z6050 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z6865,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3706,Z7050,Z159⟩,⟨(R u118 Z1140 118),Z4744,Z7525,(R u118 Z1140 118)⟩,⟨Z1963,Z5434,Z1963,Z1963⟩,⟨Z2807,(R Z6357 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z379,Z3974,Z7154,Z379⟩,⟨(R Z1355 u89 89),Z4980,(R Z7665 u85 85),(R Z1355 u89 89)⟩,⟨Z2144,Z5607,Z2144,Z2144⟩,⟨Z3032,Z6660,Z3032,Z3032⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4230,Z7290,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5101,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2300,Z5784,Z2300,Z2300⟩,⟨(R u125 Z3250 125),Z6787,(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4486,(R Z7393 u75 75),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z5262,Z1749,Z1749⟩,⟨(R u48 Z2460 48),(R Z6118 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3496,Z6898,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3764,(R Z7071 u89 89),(R u65 Z233 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4779,(R (R Z7571 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u99 Z2009 99),Z5468,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u118 Z2869 118),(R Z6422 u83 83),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z471,Z4038,(R Z7185 u75 75),Z471⟩,⟨(R (R Z1409 u75 75) u89 89),Z5015,(R Z7714 u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2177,Z5657,Z2177,Z2177⟩,⟨Z3080,Z6725,Z3080,Z3080⟩⟩,⟨⟨Z670,Z4294,(R Z7313 u75 75),Z670⟩,⟨(R u32 Z1579 32),Z5146,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,Z5870,Z2343,Z2343⟩,⟨Z3322,(R Z6808 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R u3 Z944 3),Z4554,(R Z7420 u83 83),(R u3 Z944 3)⟩,⟨(R Z1839 u35 35),Z5303,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2479 112),Z6174,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3540,(R Z6922 u75 75),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z289,Z3832,(R (R Z7096 u83 83) u89 89),Z289⟩,⟨(R u96 Z1232 96),Z4862,(R Z7594 u83 83),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z5525,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z6478 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u66 66),Z4102,Z7212,(R Z506 u66 66)⟩,⟨(R u96 Z1444 96),Z5053,Z7764,(R u96 Z1444 96)⟩,⟨(R Z2214 u35 35),Z5704,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u125 Z3135 125),Z6745,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z716,Z4358,(R (R Z7335 u75 75) u85 85),Z716⟩,⟨(R u32 Z1628 32),Z5176,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R Z5982 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R Z6831 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1014,Z4630,Z7450,Z1014⟩,⟨Z1860,Z5357,Z1860,Z1860⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6245 u75 75) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3616,(R (R Z6960 u83 83) u89 89),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3672,(R Z6990 u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4714,(R Z7506 u85 85),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1948 u54 54),Z5401,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6310,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3875,(R Z7125 u89 89),(R Z347 u67 67)⟩,⟨Z1317,Z4940,(R (R Z7639 u85 85) u89 89),Z1317⟩,⟨(R (R Z2105 u9 9) u33 33),Z5581,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,Z6561,Z2999,Z2999⟩⟩,⟨⟨Z605,Z4182,(R Z7241 u89 89),Z605⟩,⟨Z1519,Z5082,Z1519,Z1519⟩,⟨(R u112 Z2269 112),Z5746,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 Z3191 125),(R Z6769 u75 75),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨(R Z771 u75 75),Z4438,(R Z7371 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1653 96),Z5228,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6076,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,Z6871,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z185,Z3719,(R (R Z7056 u75 75) u85 85),Z185⟩,⟨Z1149,Z4752,Z7542,Z1149⟩,⟨(R u118 Z1969 118),Z5444,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2833,Z6386,Z2833,Z2833⟩⟩,⟨⟨Z391,Z3990,Z7167,Z391⟩,⟨Z1359,Z4985,(R Z7671 u85 85),Z1359⟩,⟨Z2158,Z5619,Z2158,Z2158⟩,⟨Z3044,Z6701,Z3044,Z3044⟩⟩,⟨⟨Z651,Z4246,(R (R Z7296 u75 75) u89 89),Z651⟩,⟨(R u96 Z1557 96),Z5120,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z5800,Z2313,Z2313⟩,⟨Z3254,(R Z6793 u83 83),Z3254,Z3254⟩⟩,⟨⟨Z894,Z4502,Z7401,Z894⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5266,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2465 48),(R Z6126 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,Z6903,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z261,Z3771,Z7078,Z261⟩,⟨Z1201,Z4791,(R (R Z7576 u83 83) u85 85),Z1201⟩,⟨(R u99 Z2015 99),Z5476,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2876,(R Z6434 u83 83),Z2876,Z2876⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4054,(R Z7190 u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨Z1413,Z5020,(R Z7720 u89 89),Z1413⟩,⟨Z2181,Z5667,Z2181,Z2181⟩,⟨Z3088,Z6731,Z3088,Z3088⟩⟩,⟨⟨Z678,Z4310,(R Z7318 u75 75),Z678⟩,⟨(R u96 Z1599 96),Z5151,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z5895,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,(R Z6814 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z990,Z4570,(R Z7428 u85 85),Z990⟩,⟨(R u99 Z1845 99),Z5309,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2483 112),Z6193,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3559,(R Z6929 u75 75),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3850,(R Z7101 u83 83),(R Z296 u66 66)⟩,⟨(R u96 Z1241 96),Z4900,(R Z7608 u83 83),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z5531,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R Z6496 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R Z511 u66 66),Z4118,(R Z7217 u83 83),(R Z511 u66 66)⟩,⟨(R u96 Z1451 96),Z5060,Z7804,(R u96 Z1451 96)⟩,⟨(R u99 Z2226 99),Z5710,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u125 Z3143 125),Z6750,(R u125 Z3143 125),(R u125 Z3143 125)⟩⟩,⟨⟨Z721,Z4374,(R (R Z7340 u75 75) u85 85),Z721⟩,⟨(R u32 Z1633 32),Z5183,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),Z6004,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3420,(R Z6836 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z1029,Z4646,Z7475,Z1029⟩,⟨Z1871,Z5374,Z1871,Z1871⟩,⟨Z2671,(R Z6254 u75 75),Z2671,Z2671⟩,⟨Z3620,(R Z6965 u83 83),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3680,Z7014,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1096,Z4730,(R Z7514 u89 89),Z1096⟩,⟨Z1954,Z5406,Z1954,Z1954⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6326,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z352 u67 67),Z3879,Z7131,(R Z352 u67 67)⟩,⟨Z1328,Z4951,(R Z7645 u85 85),Z1328⟩,⟨Z2110,Z5587,Z2110,Z2110⟩,⟨Z3018,Z6616,Z3018,Z3018⟩⟩,⟨⟨(R Z616 u75 75),Z4198,Z7253,(R Z616 u75 75)⟩,⟨(R u32 Z1523 32),Z5090,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z5764,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u118 Z3204 118),(R Z6775 u75 75),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z775 u75 75),Z4454,(R Z7377 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1657 96),Z5241,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z6102,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,Z6886,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3739,(R Z7061 u75 75),(R (R Z189 u66 66) u67 67)⟩,⟨Z1161,Z4760,Z7549,Z1161⟩,⟨Z1992,Z5453,Z1992,Z1992⟩,⟨(R Z2838 u115 115),(R (R Z6402 u83 83) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z403,Z4006,(R (R Z7175 u75 75) u83 83),Z403⟩,⟨Z1374,Z4996,(R Z7690 u89 89),Z1374⟩,⟨Z2166,Z5637,Z2166,Z2166⟩,⟨(R Z3051 u115 115),(R Z6715 u75 75),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z657,Z4262,(R Z7303 u75 75),Z657⟩,⟨(R u96 Z1561 96),Z5137,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2329 125),Z5838,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6798,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4518,Z7409,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5271,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2471 48),Z6142,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,Z6907,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3799,(R Z7083 u85 85),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z4808,(R (R Z7582 u83 83) u89 89),(R u32 Z1210 32)⟩,⟨(R u99 Z2021 99),Z5492,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2885,(R Z6444 u83 83),Z2885,Z2885⟩⟩,⟨⟨Z488,Z4070,(R Z7202 u83 83),Z488⟩,⟨(R u32 Z1420 32),Z5030,Z7742,(R u32 Z1420 32)⟩,⟨Z2185,Z5684,Z2185,Z2185⟩,⟨Z3098,(R Z6735 u83 83),Z3098,Z3098⟩⟩,⟨⟨Z693,Z4326,(R (R Z7324 u75 75) u83 83),Z693⟩,⟨(R u96 Z1603 96),Z5158,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z5956,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R Z6819 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z996,Z4586,(R Z7437 u89 89),Z996⟩,⟨(R u99 Z1850 99),Z5331,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6221,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3572,(R Z6935 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3856,(R (R Z7107 u85 85) u89 89),(R u3 Z305 3)⟩,⟨(R u96 Z1247 96),Z4912,(R Z7614 u83 83),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),Z5541,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6517 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u3 Z520 3),Z4134,(R Z7223 u83 83),(R u3 Z520 3)⟩,⟨(R u96 Z1458 96),Z5064,Z7827,(R u96 Z1458 96)⟩,⟨(R Z2238 u75 75),Z5719,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u125 (R Z3153 u117 117) 125),Z6754,(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z736,Z4390,(R (R Z7346 u75 75) u89 89),Z736⟩,⟨(R u32 Z1640 32),Z5188,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z6016,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,Z6844,Z3436,Z3436⟩⟩,⟨⟨Z1035,Z4662,(R (R Z7489 u83 83) u85 85),Z1035⟩,⟨(R (R Z1897 u5 5) u33 33),Z5378,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6282 u75 75),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3637,(R (R Z6971 u85 85) u89 89),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3699,Z7038,(R u3 Z147 3)⟩,⟨(R Z1121 u54 54),Z4737,(R Z7519 u89 89),(R Z1121 u54 54)⟩,⟨(R u118 Z1958 118),Z5414,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2796,Z6342,Z2796,Z2796⟩⟩,⟨⟨Z374,Z3883,Z7145,Z374⟩,⟨Z1350,Z4959,(R Z7650 u85 85),Z1350⟩,⟨(R Z2133 u97 97),Z5598,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6640,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4214,Z7275,Z622⟩,⟨(R u32 Z1533 32),Z5095,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z5771,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3235 u61 61),(R Z6781 u85 85),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4470,(R Z7384 u75 75),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5253,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z6111,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3489,(R Z6890 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3760,(R Z7066 u75 75),(R u65 Z221 65)⟩,⟨Z1172,Z4769,Z7564,Z1172⟩,⟨Z2001,Z5459,Z2001,Z2001⟩,⟨(R Z2864 u54 54),(R Z6410 u83 83),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z4022,(R Z7180 u75 75),(R u65 Z441 65)⟩,⟨Z1383,Z5007,(R Z7706 u89 89),Z1383⟩,⟨Z2170,Z5649,Z2170,Z2170⟩,⟨Z3074,(R Z6719 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z666,Z4278,(R (R Z7308 u75 75) u85 85),Z666⟩,⟨(R u32 Z1575 32),Z5141,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 Z2337 125),Z5849,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6803,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4534,(R Z7415 u83 83),(R (R Z933 u66 66) u114 114)⟩,⟨Z1831,Z5287,Z1831,Z1831⟩,⟨(R u112 Z2475 112),Z6158,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,(R Z6917 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z282,Z3828,Z7088,Z282⟩,⟨(R u32 Z1218 32),Z4848,(R Z7589 u83 83),(R u32 Z1218 32)⟩,⟨Z2030,Z5502,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z6456 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4086,Z7207,Z497⟩,⟨(R u32 Z1430 32),Z5040,Z7750,(R u32 Z1430 32)⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨Z3103,Z6740,Z3103,Z3103⟩⟩,⟨⟨Z702,Z4342,(R (R Z7329 u75 75) u83 83),Z702⟩,⟨(R u96 Z1607 96),Z5168,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z5970,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R Z6825 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1004,Z4610,(R Z7442 u89 89),Z1004⟩,⟨(R u99 Z1854 99),Z5347,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2645,(R Z6234 u75 75),Z2645,Z2645⟩,⟨Z3596,(R Z6948 u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z310,Z3861,(R Z7112 u85 85),Z310⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4923,(R Z7621 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5559,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,(R Z6524 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z531,Z4150,(R Z7228 u85 85),Z531⟩,⟨Z1477,Z5069,Z7849,Z1477⟩,⟨(R u48 Z2248 48),Z5732,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z6760,Z3158,Z3158⟩⟩,⟨⟨Z740,Z4406,(R (R Z7351 u75 75) u89 89),Z740⟩,⟨(R u96 Z1645 96),Z5202,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6036,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,Z6859,Z3445,Z3445⟩⟩,⟨⟨(R Z1039 u83 83),Z4678,(R Z7494 u83 83),(R Z1039 u83 83)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5383,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2679 u115 115),(R Z6288 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3654,(R Z6978 u85 85),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R Z6985 u89 89),(R u65 Z29 65)⟩,⟨Z1051,Z4702,(R (R Z7501 u85 85) u89 89),Z1051⟩,⟨Z1925,Z5395,Z1925,Z1925⟩,⟨(R u118 Z2775 118),(R Z6302 u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z335,Z3868,(R Z7120 u89 89),Z335⟩,⟨Z1314,Z4931,(R (R Z7635 u85 85) u89 89),Z1314⟩,⟨Z2079,Z5571,Z2079,Z2079⟩,⟨(R Z2996 u114 114),Z6556,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z588,Z4170,(R Z7235 u85 85),Z588⟩,⟨(R u125 Z1502 125),Z5078,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2259 48),Z5743,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),(R (R Z6766 u75 75) u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z749,Z4426,(R Z7359 u75 75),Z749⟩,⟨(R u96 Z1650 96),Z5217,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z6054 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,Z6866,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R Z7053 u75 75),Z160⟩,⟨(R u118 Z1141 118),Z4745,Z7527,(R u118 Z1141 118)⟩,⟨(R u118 Z1966 118),Z5436,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2821,(R Z6359 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z380,Z3978,Z7155,Z380⟩,⟨(R Z1356 u89 89),Z4981,(R Z7667 u85 85),(R Z1356 u89 89)⟩,⟨Z2145,Z5611,Z2145,Z2145⟩,⟨Z3035,Z6668,Z3035,Z3035⟩⟩,⟨⟨Z647,Z4234,(R Z7293 u75 75),Z647⟩,⟨(R u96 Z1548 96),Z5108,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,Z5785,Z2304,Z2304⟩,⟨(R u125 Z3251 125),Z6789,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4490,(R Z7395 u75 75),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5263,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2461 48),(R Z6120 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3498,Z6899,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3765,Z7072,(R u65 Z238 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4785,(R (R Z7572 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u99 Z2010 99),Z5472,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u118 Z2870 118),(R Z6425 u83 83),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z472,Z4042,(R Z7186 u75 75),Z472⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5016,(R Z7715 u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2178,Z5658,Z2178,Z2178⟩,⟨Z3081,Z6727,Z3081,Z3081⟩⟩,⟨⟨Z671,Z4298,(R Z7314 u75 75),Z671⟩,⟨(R u32 Z1580 32),Z5147,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨Z3324,(R Z6810 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u3 Z953 3),Z4558,(R Z7421 u83 83),(R u3 Z953 3)⟩,⟨(R Z1840 u35 35),Z5304,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2480 112),Z6178,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3553,(R Z6924 u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z293,Z3842,(R Z7097 u83 83),Z293⟩,⟨(R u96 Z1235 96),Z4864,(R Z7595 u83 83),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z5526,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z6480 u85 85),Z2958,Z2958⟩⟩,⟨⟨(R Z507 u66 66),Z4106,Z7213,(R Z507 u66 66)⟩,⟨(R u96 Z1445 96),Z5057,Z7799,(R u96 Z1445 96)⟩,⟨(R u99 Z2217 99),Z5705,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u125 Z3137 125),Z6746,(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨Z717,Z4362,(R (R Z7336 u75 75) u85 85),Z717⟩,⟨(R u32 Z1629 32),Z5177,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z5990,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3412,(R Z6832 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z1015,Z4634,Z7451,Z1015⟩,⟨Z1863,Z5362,Z1863,Z1863⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6246 u75 75) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3617,(R Z6961 u83 83),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3674,Z6997,(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4718,(R Z7508 u85 85),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1950 u54 54),Z5402,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6318,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3876,(R Z7126 u89 89),(R Z348 u67 67)⟩,⟨Z1322,Z4941,(R (R Z7640 u85 85) u89 89),Z1322⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5582,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z6564,Z3005,Z3005⟩⟩,⟨⟨Z606,Z4186,(R Z7242 u89 89),Z606⟩,⟨(R u32 Z1520 32),Z5083,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z5749,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R u118 Z3192 118) 125),(R Z6771 u75 75),(R u125 (R u118 Z3192 118) 125),(R u125 (R u118 Z3192 118) 125)⟩⟩,⟨⟨(R Z772 u75 75),Z4442,(R Z7373 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1654 96),Z5230,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6088,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z6872,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z186,Z3724,(R (R Z7057 u75 75) u89 89),Z186⟩,⟨Z1151,Z4754,Z7543,Z1151⟩,⟨(R u118 Z1970 118),Z5445,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6388,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z392,Z3994,Z7168,Z392⟩,⟨Z1360,Z4990,(R Z7674 u85 85),Z1360⟩,⟨Z2159,Z5624,Z2159,Z2159⟩,⟨(R Z3046 u115 115),Z6703,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z652,Z4250,(R Z7299 u75 75),Z652⟩,⟨(R u96 Z1558 96),Z5122,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2319 u61 61),Z5819,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3262,(R Z6794 u85 85),Z3262,Z3262⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4506,Z7404,(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5267,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2466 48),(R Z6127 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3514,(R Z6904 u83 83),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z262,Z3773,Z7079,Z262⟩,⟨(R u32 Z1203 32),Z4793,(R (R Z7578 u83 83) u89 89),(R u32 Z1203 32)⟩,⟨(R u99 Z2016 99),Z5480,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u118 Z2878 118),(R Z6436 u83 83),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4058,(R Z7191 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5022,(R Z7728 u89 89),(R u32 Z1414 32)⟩,⟨Z2182,Z5671,Z2182,Z2182⟩,⟨Z3092,(R Z6732 u75 75),Z3092,Z3092⟩⟩,⟨⟨Z679,Z4314,(R (R (R Z7320 u75 75) u83 83) u85 85),Z679⟩,⟨(R u96 Z1600 96),Z5152,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z5942,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R Z6815 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z991,Z4574,(R Z7431 u85 85),Z991⟩,⟨(R u99 Z1846 99),Z5320,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2484 112),Z6205,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3560,(R Z6930 u75 75),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3852,(R Z7103 u83 83),(R Z298 u66 66)⟩,⟨(R u96 Z1242 96),Z4904,(R Z7609 u83 83),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z5534,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6504 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u3 Z517 3),Z4122,(R Z7219 u83 83),(R u3 Z517 3)⟩,⟨(R u96 Z1452 96),Z5061,Z7813,(R u96 Z1452 96)⟩,⟨Z2227,Z5711,Z2227,Z2227⟩,⟨(R u125 Z3147 125),(R Z6751 u83 83),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z723,Z4378,(R (R Z7341 u75 75) u85 85),Z723⟩,⟨(R u32 Z1636 32),Z5184,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z6005,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R Z6837 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z1030,Z4650,Z7476,Z1030⟩,⟨Z1873,Z5375,Z1873,Z1873⟩,⟨Z2672,(R Z6262 u75 75),Z2672,Z2672⟩,⟨Z3632,(R Z6967 u83 83),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3682,Z7018,(R u3 (R u1 Z102 1) 3)⟩,⟨Z1100,Z4733,(R Z7515 u89 89),Z1100⟩,⟨Z1955,Z5407,Z1955,Z1955⟩,⟨Z2787,Z6334,Z2787,Z2787⟩⟩,⟨⟨Z353,Z3880,Z7133,Z353⟩,⟨Z1333,Z4953,(R Z7646 u85 85),Z1333⟩,⟨Z2113,Z5588,Z2113,Z2113⟩,⟨(R (R Z3020 u51 51) u57 57),Z6620,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z617,Z4202,Z7269,Z617⟩,⟨(R u32 Z1530 32),Z5091,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z5768,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,(R Z6776 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z777,Z4458,(R Z7379 u75 75),Z777⟩,⟨(R u96 Z1658 96),Z5242,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R Z6106 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,Z6887,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3756,(R Z7062 u75 75),(R (R Z190 u66 66) u67 67)⟩,⟨Z1163,Z4761,Z7550,Z1163⟩,⟨Z1993,Z5454,Z1993,Z1993⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z6403 u83 83) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z404,Z4010,(R (R Z7176 u75 75) u85 85),Z404⟩,⟨Z1375,Z4997,(R Z7693 u89 89),Z1375⟩,⟨Z2167,Z5638,Z2167,Z2167⟩,⟨Z3052,Z6716,Z3052,Z3052⟩⟩,⟨⟨Z660,Z4266,(R Z7304 u75 75),Z660⟩,⟨Z1572,Z5138,Z1572,Z1572⟩,⟨(R u125 Z2331 125),Z5839,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6799,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z920,Z4522,(R (R Z7411 u83 83) u85 85),Z920⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5272,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2472 112),Z6144,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3522,Z6913,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3823,(R Z7084 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z4816,(R (R Z7584 u83 83) u89 89),(R u32 Z1212 32)⟩,⟨(R u99 Z2022 99),Z5493,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2891,(R (R Z6450 u85 85) u89 89),Z2891,Z2891⟩⟩,⟨⟨Z489,Z4074,(R Z7203 u85 85),Z489⟩,⟨(R u32 Z1424 32),Z5032,Z7744,(R u32 Z1424 32)⟩,⟨Z2186,Z5689,Z2186,Z2186⟩,⟨Z3099,(R Z6736 u85 85),Z3099,Z3099⟩⟩,⟨⟨Z694,Z4330,(R (R Z7325 u75 75) u83 83),Z694⟩,⟨(R u96 Z1604 96),Z5160,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z5958,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z6821 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z999,Z4594,(R Z7438 u89 89),Z999⟩,⟨(R u99 Z1851 99),Z5332,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2519 113),Z6222,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,Z6936,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3858,(R Z7108 u85 85),(R u3 Z306 3)⟩,⟨Z1250,Z4914,(R Z7615 u83 83),Z1250⟩,⟨(R u112 Z2064 112),Z5543,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2973,(R Z6519 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z522,Z4138,(R Z7224 u83 83),Z522⟩,⟨Z1463,Z5065,Z7830,Z1463⟩,⟨Z2242,Z5720,Z2242,Z2242⟩,⟨(R u125 (R Z3155 u117 117) 125),Z6756,(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z737,Z4394,(R (R Z7347 u75 75) u89 89),Z737⟩,⟨(R u32 Z1642 32),Z5189,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6018,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,Z6845,Z3437,Z3437⟩⟩,⟨⟨(R Z1036 u83 83),Z4666,(R (R Z7490 u83 83) u89 89),(R Z1036 u83 83)⟩,⟨Z1899,Z5380,Z1899,Z1899⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6284 u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3639,(R Z6974 u85 85),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z3701,(R Z7040 u83 83),(R u3 Z150 3)⟩,⟨(R u118 Z1134 118),Z4741,(R Z7520 u89 89),(R u118 Z1134 118)⟩,⟨Z1959,Z5416,Z1959,Z1959⟩,⟨Z2797,Z6344,Z2797,Z2797⟩⟩,⟨⟨Z375,Z3884,Z7148,Z375⟩,⟨Z1352,Z4960,(R Z7660 u85 85),Z1352⟩,⟨(R Z2134 u97 97),Z5601,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3026,Z6641,Z3026,Z3026⟩⟩,⟨⟨Z628,Z4218,Z7279,Z628⟩,⟨(R u32 Z1534 32),Z5096,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z5772,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,(R Z6782 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4474,(R Z7385 u75 75),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5258,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6112,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,Z6891,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3761,Z7068,(R u65 Z225 65)⟩,⟨Z1184,Z4773,(R (R (R Z7567 u83 83) u85 85) u89 89),Z1184⟩,⟨(R Z2002 u35 35),Z5463,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2865,(R Z6412 u83 83),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z450 65),Z4026,(R Z7181 u75 75),(R u65 Z450 65)⟩,⟨Z1385,Z5011,(R Z7708 u89 89),Z1385⟩,⟨Z2171,Z5653,Z2171,Z2171⟩,⟨Z3075,(R Z6720 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z667,Z4282,(R (R Z7309 u75 75) u89 89),Z667⟩,⟨(R u32 Z1576 32),Z5143,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u125 Z2338 125),Z5858,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6804,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4538,(R Z7416 u83 83),(R (R Z934 u66 66) u114 114)⟩,⟨Z1833,Z5292,Z1833,Z1833⟩,⟨(R u112 Z2476 112),Z6159,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R (R Z6919 u75 75) u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z283,Z3829,Z7089,Z283⟩,⟨(R u32 Z1219 32),Z4854,(R Z7590 u83 83),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z5505,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u125 (R u113 Z2930 113) 125),(R Z6464 u85 85),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨Z498,Z4090,Z7208,Z498⟩,⟨(R u32 Z1431 32),Z5041,Z7751,(R u32 Z1431 32)⟩,⟨Z2201,Z5697,Z2201,Z2201⟩,⟨Z3104,Z6741,Z3104,Z3104⟩⟩,⟨⟨Z704,Z4346,(R (R Z7330 u75 75) u83 83),Z704⟩,⟨(R u96 Z1608 96),Z5172,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z5973,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R Z6826 u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1005,Z4614,Z7446,Z1005⟩,⟨Z1856,Z5351,Z1856,Z1856⟩,⟨Z2646,(R Z6238 u75 75),Z2646,Z2646⟩,⟨Z3613,Z6955,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z320,Z3862,(R Z7114 u85 85),Z320⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4924,(R Z7627 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5567,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z6525 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u3 Z532 3),Z4154,(R Z7230 u85 85),(R u3 Z532 3)⟩,⟨Z1480,Z5070,Z1480,Z1480⟩,⟨(R u48 Z2249 48),Z5733,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3179 u54 54) u61 61),Z6761,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z745,Z4410,(R Z7354 u75 75),Z745⟩,⟨(R u96 Z1646 96),Z5203,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R Z6038 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z6860,Z3447,Z3447⟩⟩,⟨⟨(R Z1040 u83 83),Z4682,(R Z7495 u83 83),(R Z1040 u83 83)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5384,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u49 Z2693 49),Z6294,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3656,(R Z6979 u85 85),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R Z6986 u89 89),(R u65 Z31 65)⟩,⟨Z1057,Z4706,(R Z7502 u85 85),Z1057⟩,⟨Z1931,Z5397,Z1931,Z1931⟩,⟨(R u118 Z2776 118),(R Z6306 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z336,Z3873,(R Z7121 u89 89),Z336⟩,⟨Z1315,Z4932,(R (R Z7636 u85 85) u89 89),Z1315⟩,⟨Z2083,Z5574,Z2083,Z2083⟩,⟨(R Z2997 u114 114),Z6557,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z590,Z4174,(R Z7238 u89 89),Z590⟩,⟨(R u125 Z1508 125),Z5080,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2260 48),Z5744,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 (R u118 Z3189 118) 125),(R (R Z6767 u75 75) u85 85),(R u125 (R u118 Z3189 118) 125),(R u125 (R u118 Z3189 118) 125)⟩⟩,⟨⟨Z764,Z4430,(R Z7360 u75 75),Z764⟩,⟨(R u96 Z1651 96),Z5224,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6062,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z6867,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3710,(R Z7054 u75 75),Z161⟩,⟨(R Z1142 u85 85),Z4749,Z7528,(R Z1142 u85 85)⟩,⟨(R u118 Z1967 118),Z5437,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2822,Z6370,Z2822,Z2822⟩⟩,⟨⟨Z382,Z3982,Z7156,Z382⟩,⟨(R Z1357 u89 89),Z4982,(R Z7669 u85 85),(R Z1357 u89 89)⟩,⟨Z2146,Z5616,Z2146,Z2146⟩,⟨Z3037,Z6692,Z3037,Z3037⟩⟩,⟨⟨Z648,Z4238,(R (R Z7294 u75 75) u83 83),Z648⟩,⟨(R u96 Z1549 96),Z5110,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,Z5796,Z2306,Z2306⟩,⟨(R u125 Z3252 125),Z6790,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,(R Z7398 u83 83),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5264,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2462 48),(R Z6122 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3500,(R Z6901 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3767,Z7075,(R Z244 u85 85)⟩,⟨(R Z1199 u83 83),Z4788,(R (R Z7574 u83 83) u85 85),(R Z1199 u83 83)⟩,⟨Z2013,Z5474,Z2013,Z2013⟩,⟨Z2872,(R Z6428 u83 83),Z2872,Z2872⟩⟩,⟨⟨Z475,Z4046,Z7188,Z475⟩,⟨(R (R Z1411 u75 75) u83 83),Z5017,(R Z7716 u89 89),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2179,Z5665,Z2179,Z2179⟩,⟨Z3082,Z6728,Z3082,Z3082⟩⟩,⟨⟨Z676,Z4302,(R Z7316 u75 75),Z676⟩,⟨(R u32 Z1581 32),Z5149,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z5875,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R Z6811 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4562,(R (R Z7423 u85 85) u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1843 u35 35),Z5305,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2481 112),(R Z6182 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3555,(R Z6925 u75 75),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3847,(R Z7099 u83 83),(R Z294 u66 66)⟩,⟨(R u96 Z1236 96),Z4885,(R Z7605 u83 83),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z5529,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R Z6484 u85 85),Z2959,Z2959⟩⟩,⟨⟨(R Z509 u66 66),Z4110,(R (R Z7215 u83 83) u85 85),(R Z509 u66 66)⟩,⟨(R u96 Z1446 96),Z5058,Z7800,(R u96 Z1446 96)⟩,⟨Z2218,Z5706,Z2218,Z2218⟩,⟨(R u125 Z3138 125),(R Z6748 u75 75),(R u125 Z3138 125),(R u125 Z3138 125)⟩⟩,⟨⟨Z719,Z4366,(R (R Z7337 u75 75) u85 85),Z719⟩,⟨(R u32 Z1631 32),Z5178,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z5998,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3417,(R Z6833 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z1027,Z4638,Z7470,Z1027⟩,⟨Z1864,Z5363,Z1864,Z1864⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6248 u75 75) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3618,(R Z6963 u83 83),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3675,Z7010,(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4722,(R Z7509 u85 85),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1951,Z5403,Z1951,Z1951⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6322,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3877,Z7129,(R Z349 u67 67)⟩,⟨Z1324,Z4945,(R (R Z7641 u85 85) u89 89),Z1324⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5583,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z6606,Z3006,Z3006⟩⟩,⟨⟨(R Z613 u75 75),Z4190,(R Z7244 u89 89),(R Z613 u75 75)⟩,⟨(R u32 Z1521 32),Z5086,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z5754,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 (R u118 Z3193 118) 125),(R Z6772 u75 75),(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩⟩,⟨⟨(R Z773 u75 75),Z4446,(R Z7374 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1655 96),Z5235,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z6090,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z6878,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z187,Z3733,(R Z7058 u75 75),Z187⟩,⟨Z1159,Z4757,Z7544,Z1159⟩,⟨Z1972,Z5447,Z1972,Z1972⟩,⟨(R (R Z2835 u115 115) u117 117),Z6393,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z400,Z3998,(R Z7173 u75 75),Z400⟩,⟨Z1362,Z4991,(R Z7682 u85 85),Z1362⟩,⟨Z2161,Z5635,Z2161,Z2161⟩,⟨(R Z3047 u115 115),Z6713,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z653,Z4254,(R Z7300 u75 75),Z653⟩,⟨(R u96 Z1559 96),Z5127,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 Z2327 125),Z5833,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3264,(R Z6795 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4510,Z7407,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1796 99),Z5269,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2468 48),Z6130,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3515,(R Z6905 u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z263,Z3774,Z7080,Z263⟩,⟨(R u32 Z1206 32),Z4797,(R (R Z7580 u83 83) u89 89),(R u32 Z1206 32)⟩,⟨Z2019,Z5488,Z2019,Z2019⟩,⟨(R u118 Z2879 118),(R Z6438 u83 83),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4062,Z7198,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5028,(R Z7730 u89 89),(R u32 Z1418 32)⟩,⟨Z2183,Z5679,Z2183,Z2183⟩,⟨Z3093,Z6733,Z3093,Z3093⟩⟩,⟨⟨Z680,Z4318,(R (R (R Z7321 u75 75) u83 83) u89 89),Z680⟩,⟨(R u96 Z1601 96),Z5153,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z5943,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R Z6816 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z992,Z4578,(R Z7432 u85 85),Z992⟩,⟨(R u99 Z1847 99),Z5321,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u112 Z2485 112),Z6208,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3561,(R Z6933 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3854,(R Z7104 u83 83),(R Z299 u66 66)⟩,⟨(R u96 Z1244 96),Z4906,(R Z7610 u83 83),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z5537,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6508 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4126,(R Z7220 u83 83),Z518⟩,⟨(R u96 Z1456 96),Z5062,Z7815,(R u96 Z1456 96)⟩,⟨(R u99 Z2229 99),Z5712,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u125 Z3150 125),(R Z6752 u85 85),(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨Z724,Z4382,(R (R Z7343 u75 75) u89 89),Z724⟩,⟨(R u32 Z1638 32),Z5185,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2399,Z6008,Z2399,Z2399⟩,⟨Z3433,Z6840,Z3433,Z3433⟩⟩,⟨⟨Z1031,Z4654,Z7483,Z1031⟩,⟨(R (R Z1894 u5 5) u33 33),Z5376,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2673,(R Z6266 u75 75),Z2673,Z2673⟩,⟨Z3633,(R Z6968 u83 83),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3684,Z7034,Z141⟩,⟨Z1101,Z4734,(R Z7516 u89 89),Z1101⟩,⟨(R u118 Z1956 118),Z5411,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2791,Z6338,Z2791,Z2791⟩⟩,⟨⟨Z354,Z3881,Z7134,Z354⟩,⟨Z1347,Z4954,(R Z7648 u85 85),Z1347⟩,⟨Z2116,Z5592,Z2116,Z2116⟩,⟨(R (R Z3021 u51 51) u57 57),Z6624,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4206,Z7272,Z618⟩,⟨(R u32 Z1531 32),Z5092,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z5769,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3233 u61 61),(R Z6777 u75 75),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4462,(R Z7380 u75 75),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R Z6108 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,(R Z6888 u83 83),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3758,(R Z7064 u75 75),(R (R Z191 u66 66) u67 67)⟩,⟨Z1164,Z4763,Z7553,Z1164⟩,⟨Z1997,Z5455,Z1997,Z1997⟩,⟨Z2840,(R (R Z6404 u83 83) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z405,Z4014,(R (R Z7177 u75 75) u89 89),Z405⟩,⟨Z1376,Z5001,(R Z7694 u89 89),Z1376⟩,⟨Z2168,Z5642,Z2168,Z2168⟩,⟨Z3054,Z6717,Z3054,Z3054⟩⟩,⟨⟨Z663,Z4270,(R Z7305 u75 75),Z663⟩,⟨(R u32 Z1573 32),Z5139,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2333 125),Z5840,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6800,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z931 u114 114),Z4526,(R (R Z7412 u83 83) u89 89),(R Z931 u114 114)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5273,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2473 112),Z6154,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,Z6914,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z276,Z3826,Z7085,Z276⟩,⟨(R u32 Z1215 32),Z4819,(R (R Z7585 u83 83) u89 89),(R u32 Z1215 32)⟩,⟨Z2023,Z5494,Z2023,Z2023⟩,⟨(R u113 Z2921 113),(R (R Z6452 u85 85) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z491,Z4078,(R Z7204 u89 89),Z491⟩,⟨(R u32 Z1425 32),Z5036,Z7745,(R u32 Z1425 32)⟩,⟨Z2187,Z5690,Z2187,Z2187⟩,⟨Z3100,(R Z6737 u89 89),Z3100,Z3100⟩⟩,⟨⟨Z695,Z4334,(R (R Z7326 u75 75) u83 83),Z695⟩,⟨(R u96 Z1605 96),Z5163,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z5964,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3380,(R Z6822 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z1001,Z4602,(R Z7440 u89 89),Z1001⟩,⟨(R u99 Z1852 99),Z5342,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z6223,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3591,Z6939,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z308,Z3859,(R Z7110 u85 85),Z308⟩,⟨Z1255,Z4916,(R Z7616 u83 83),Z1255⟩,⟨(R u112 Z2065 112),Z5544,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2982,(R Z6520 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R u3 Z529 3),Z4142,(R Z7225 u83 83),(R u3 Z529 3)⟩,⟨Z1466,Z5067,Z7837,Z1466⟩,⟨(R u48 Z2243 48),Z5724,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 (R Z3156 u117 117) 125),Z6757,(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z738,Z4398,(R (R Z7349 u75 75) u89 89),Z738⟩,⟨(R u96 Z1643 96),Z5196,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6020,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,Z6856,Z3439,Z3439⟩⟩,⟨⟨(R Z1037 u83 83),Z4670,(R Z7491 u83 83),(R Z1037 u83 83)⟩,⟨Z1901,Z5381,Z1901,Z1901⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6285 u75 75),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3641,(R Z6975 u85 85),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z3703,(R Z7042 u89 89),(R u3 Z151 3)⟩,⟨(R u118 Z1137 118),Z4742,Z7523,(R u118 Z1137 118)⟩,⟨(R u118 Z1960 118),Z5432,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2802,(R Z6350 u83 83),Z2802,Z2802⟩⟩,⟨⟨Z377,Z3885,Z7150,Z377⟩,⟨Z1353,Z4971,(R Z7661 u85 85),Z1353⟩,⟨(R Z2135 u97 97),Z5602,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3029,Z6644,Z3029,Z3029⟩⟩,⟨⟨Z634,Z4222,Z7280,Z634⟩,⟨(R u32 Z1535 32),Z5097,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,Z5775,Z2292,Z2292⟩,⟨(R u125 Z3248 125),Z6783,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4478,(R Z7386 u75 75),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5259,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z6114,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,Z6893,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3762,(R Z7069 u83 83),(R u65 Z227 65)⟩,⟨Z1194,Z4774,(R (R Z7568 u83 83) u85 85),Z1194⟩,⟨(R u99 Z2004 99),Z5466,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R Z2866 u54 54),(R Z6418 u83 83),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4030,(R Z7182 u75 75),(R (R Z455 u75 75) u89 89)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5013,(R Z7709 u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2172,Z5654,Z2172,Z2172⟩,⟨Z3077,Z6723,Z3077,Z3077⟩⟩,⟨⟨Z668,Z4286,(R Z7310 u75 75),Z668⟩,⟨(R u32 Z1577 32),Z5144,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u125 Z2340 125),Z5859,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6806 u83 83) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z941,Z4546,(R Z7417 u83 83),Z941⟩,⟨Z1834,Z5293,Z1834,Z1834⟩,⟨(R u112 Z2477 112),(R Z6170 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,(R (R Z6920 u75 75) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z287,Z3830,Z7091,Z287⟩,⟨(R u32 Z1221 32),Z4860,(R Z7591 u83 83),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z5514,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),(R Z6468 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z501,Z4094,Z7209,Z501⟩,⟨(R u32 Z1432 32),Z5043,Z7752,(R u32 Z1432 32)⟩,⟨Z2205,Z5701,Z2205,Z2205⟩,⟨(R u125 Z3132 125),Z6742,(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨Z706,Z4350,(R (R (R Z7332 u75 75) u85 85) u89 89),Z706⟩,⟨Z1624,Z5173,Z1624,Z1624⟩,⟨(R u112 Z2377 112),(R Z5977 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z6827 u85 85),Z3395,Z3395⟩⟩,⟨⟨Z1008,Z4618,Z7447,Z1008⟩,⟨Z1858,Z5352,Z1858,Z1858⟩,⟨Z2647,(R (R Z6242 u75 75) u83 83),Z2647,Z2647⟩,⟨Z3614,Z6956,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z328,Z3863,(R Z7115 u85 85),Z328⟩,⟨Z1307,Z4926,(R Z7628 u83 83),Z1307⟩,⟨(R u112 Z2073 112),Z5568,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,(R Z6528 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z565,Z4158,(R Z7231 u85 85),Z565⟩,⟨Z1483,Z5071,Z1483,Z1483⟩,⟨(R u48 Z2253 48),Z5737,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3180 u54 54) u61 61),Z6762,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z746,Z4414,(R Z7355 u75 75),Z746⟩,⟨(R u96 Z1647 96),Z5208,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z6040 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3449,Z6861,Z3449,Z3449⟩⟩,⟨⟨Z1041,Z4686,(R Z7497 u83 83),Z1041⟩,⟨(R (R Z1922 u97 97) u117 117),Z5385,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2694 49),(R Z6297 u83 83),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3658,(R Z6980 u85 85),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3670,(R Z6989 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4710,(R Z7505 u85 85),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1933,Z5398,Z1933,Z1933⟩,⟨(R u118 Z2780 118),(R Z6308 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z346,Z3874,(R Z7124 u89 89),Z346⟩,⟨Z1316,Z4938,(R (R Z7637 u85 85) u89 89),Z1316⟩,⟨Z2084,Z5576,Z2084,Z2084⟩,⟨(R Z2998 u114 114),Z6560,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z591,Z4178,(R Z7240 u89 89),Z591⟩,⟨(R (R Z1513 u85 85) u89 89),Z5081,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z5745,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 Z3190 125),(R (R Z6768 u75 75) u89 89),(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨Z765,Z4434,(R Z7370 u75 75),Z765⟩,⟨(R u96 Z1652 96),Z5225,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6074,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,Z6870,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z184,Z3716,(R (R Z7055 u75 75) u83 83),Z184⟩,⟨Z1148,Z4751,Z7539,Z1148⟩,⟨Z1968,Z5442,Z1968,Z1968⟩,⟨Z2823,Z6373,Z2823,Z2823⟩⟩,⟨⟨Z389,Z3986,Z7159,Z389⟩,⟨(R Z1358 u89 89),Z4984,(R Z7670 u85 85),(R Z1358 u89 89)⟩,⟨Z2156,Z5618,Z2156,Z2156⟩,⟨Z3041,Z6696,Z3041,Z3041⟩⟩,⟨⟨Z650,Z4242,(R (R Z7295 u75 75) u85 85),Z650⟩,⟨(R u96 Z1556 96),Z5116,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,Z5797,Z2310,Z2310⟩,⟨(R u125 Z3253 125),Z6791,(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨Z883,Z4498,(R Z7399 u85 85),Z883⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5265,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2464 48),(R Z6124 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3510,Z6902,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z247,Z3769,Z7076,Z247⟩,⟨(R (R Z1200 u83 83) u85 85),Z4789,(R (R Z7575 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u99 Z2014 99),Z5475,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2873,(R Z6433 u83 83),Z2873,Z2873⟩⟩,⟨⟨Z478,Z4050,(R Z7189 u83 83),Z478⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5019,(R Z7719 u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2180,Z5666,Z2180,Z2180⟩,⟨Z3087,Z6729,Z3087,Z3087⟩⟩,⟨⟨Z677,Z4306,(R Z7317 u75 75),Z677⟩,⟨(R u32 Z1582 32),Z5150,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z5879,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R Z6812 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z989,Z4566,(R Z7427 u85 85),Z989⟩,⟨Z1844,Z5306,Z1844,Z1844⟩,⟨(R u112 Z2482 112),(R Z6184 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3557,(R Z6926 u75 75),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3848,(R Z7100 u83 83),(R Z295 u66 66)⟩,⟨(R u96 Z1238 96),Z4899,(R Z7606 u83 83),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z5530,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R Z6488 u85 85),Z2962,Z2962⟩⟩,⟨⟨(R Z510 u66 66),Z4114,(R (R Z7216 u83 83) u89 89),(R Z510 u66 66)⟩,⟨(R u96 Z1450 96),Z5059,Z7801,(R u96 Z1450 96)⟩,⟨(R u99 Z2223 99),Z5707,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u125 Z3141 125),Z6749,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z720,Z4370,(R (R Z7339 u75 75) u85 85),Z720⟩,⟨(R u32 Z1632 32),Z5179,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),Z6002,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3418,(R Z6835 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z1028,Z4642,Z7471,Z1028⟩,⟨Z1870,Z5368,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6250 u75 75) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3619,(R Z6964 u83 83),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3677,Z7012,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1095,Z4726,(R Z7512 u89 89),Z1095⟩,⟨(R u118 Z1953 118),Z5404,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6324,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3878,Z7130,(R Z351 u67 67)⟩,⟨Z1327,Z4946,(R Z7644 u85 85),Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5585,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6608,Z3009,Z3009⟩⟩,⟨⟨(R Z614 u75 75),Z4194,(R Z7245 u89 89),(R Z614 u75 75)⟩,⟨(R u32 Z1522 32),Z5089,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z5761,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u118 Z3201 118),(R Z6773 u75 75),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z774,Z4450,(R Z7375 u75 75),Z774⟩,⟨(R u96 Z1656 96),Z5240,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z6092,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,(R Z6885 u75 75),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3735,(R Z7060 u75 75),(R (R Z188 u66 66) u67 67)⟩,⟨Z1160,Z4758,Z7548,Z1160⟩,⟨Z1977,Z5449,Z1977,Z1977⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6401 u83 83) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z401,Z4002,(R Z7174 u75 75),Z401⟩,⟨Z1371,Z4995,(R Z7689 u89 89),Z1371⟩,⟨Z2162,Z5636,Z2162,Z2162⟩,⟨(R Z3049 u115 115),Z6714,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z654,Z4258,(R Z7301 u75 75),Z654⟩,⟨(R u96 Z1560 96),Z5133,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,Z5834,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6796,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4514,Z7408,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5270,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2469 48),Z6138,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3517,(R Z6906 u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z267,Z3794,(R Z7082 u83 83),Z267⟩,⟨(R u32 Z1209 32),Z4799,(R (R Z7581 u83 83) u89 89),(R u32 Z1209 32)⟩,⟨(R u99 Z2020 99),Z5489,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u118 Z2882 118),(R Z6440 u83 83),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z486,Z4066,Z7199,Z486⟩,⟨(R u32 Z1419 32),Z5029,Z7741,(R u32 Z1419 32)⟩,⟨Z2184,Z5680,Z2184,Z2184⟩,⟨Z3094,Z6734,Z3094,Z3094⟩⟩,⟨⟨Z692,Z4322,(R (R Z7322 u75 75) u83 83),Z692⟩,⟨(R u96 Z1602 96),Z5155,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z5955,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R (R Z6818 u85 85) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z993,Z4582,(R Z7434 u89 89),Z993⟩,⟨(R u99 Z1848 99),Z5330,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u112 Z2487 112),Z6220,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,(R Z6934 u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z300,Z3855,(R Z7105 u83 83),Z300⟩,⟨(R u96 Z1245 96),Z4910,(R Z7612 u83 83),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),Z5538,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6512 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4130,(R Z7221 u83 83),Z519⟩,⟨(R u96 Z1457 96),Z5063,Z7819,(R u96 Z1457 96)⟩,⟨(R u99 Z2232 99),Z5716,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z6753 u89 89),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z735,Z4386,(R (R Z7345 u75 75) u89 89),Z735⟩,⟨(R u32 Z1639 32),Z5186,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨Z3434,Z6842,Z3434,Z3434⟩⟩,⟨⟨Z1034,Z4658,Z7486,Z1034⟩,⟨(R (R Z1896 u5 5) u33 33),Z5377,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2674,(R Z6280 u75 75),Z2674,Z2674⟩,⟨Z3635,(R Z6969 u83 83),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3697,(R Z7037 u75 75),(R u3 Z146 3)⟩,⟨(R Z1119 u54 54),Z4736,(R Z7518 u89 89),(R Z1119 u54 54)⟩,⟨Z1957,Z5413,Z1957,Z1957⟩,⟨Z2795,Z6340,Z2795,Z2795⟩⟩,⟨⟨Z366,Z3882,Z7135,Z366⟩,⟨Z1349,Z4957,(R Z7649 u85 85),Z1349⟩,⟨Z2125,Z5597,Z2125,Z2125⟩,⟨(R (R Z3023 u51 51) u57 57),Z6632,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4210,Z7274,Z621⟩,⟨(R u32 Z1532 32),Z5093,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z5770,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3234 u61 61),(R Z6780 u83 83),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4466,(R Z7381 u75 75),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5248,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6110,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R Z6889 u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3759,(R Z7065 u75 75),(R Z192 u67 67)⟩,⟨Z1167,Z4768,Z7555,Z1167⟩,⟨(R Z1999 u35 35),Z5458,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R Z2862 u54 54),(R (R Z6408 u83 83) u89 89),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4018,(R Z7178 u75 75),(R u65 Z437 65)⟩,⟨Z1380,Z5006,(R Z7705 u89 89),Z1380⟩,⟨Z2169,Z5646,Z2169,Z2169⟩,⟨Z3055,(R Z6718 u83 83),Z3055,Z3055⟩⟩,⟨⟨Z665,Z4274,(R (R Z7307 u75 75) u83 83),Z665⟩,⟨(R u32 Z1574 32),Z5140,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u125 Z2335 125),Z5848,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6802,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4530,(R Z7413 u83 83),(R (R Z932 u66 66) u114 114)⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z6156,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3525,Z6915,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z281,Z3827,Z7087,Z281⟩,⟨(R u32 Z1216 32),Z4831,(R (R Z7586 u83 83) u89 89),(R u32 Z1216 32)⟩,⟨Z2027,Z5498,Z2027,Z2027⟩,⟨(R u125 (R u113 Z2924 113) 125),(R Z6455 u85 85),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨Z495,Z4082,Z7205,Z495⟩,⟨(R u32 Z1426 32),Z5038,Z7746,(R u32 Z1426 32)⟩,⟨Z2188,Z5692,Z2188,Z2188⟩,⟨Z3101,Z6738,Z3101,Z3101⟩⟩,⟨⟨Z697,Z4338,(R (R Z7328 u75 75) u83 83),Z697⟩,⟨(R u96 Z1606 96),Z5167,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R Z5966 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R Z6823 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z1002,Z4606,(R Z7441 u89 89),Z1002⟩,⟨(R u99 Z1853 99),Z5343,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2628,Z6224,Z2628,Z2628⟩,⟨Z3595,(R Z6947 u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z309,Z3860,(R Z7111 u85 85),Z309⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4921,(R Z7619 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5547,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,(R Z6521 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u3 Z530 3),Z4146,(R (R Z7227 u85 85) u89 89),(R u3 Z530 3)⟩,⟨Z1471,Z5068,Z7838,Z1471⟩,⟨(R u48 Z2247 48),Z5727,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 (R Z3157 u117 117) 125),Z6758,(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z739,Z4402,(R (R Z7350 u75 75) u89 89),Z739⟩,⟨(R u96 Z1644 96),Z5197,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6035,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3441,Z6857,Z3441,Z3441⟩⟩,⟨⟨(R Z1038 u83 83),Z4674,(R Z7493 u83 83),(R Z1038 u83 83)⟩,⟨Z1906,Z5382,Z1906,Z1906⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6287 u75 75),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3653,(R Z6976 u85 85),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3704,Z7049,Z158⟩,⟨(R u118 Z1139 118),Z4743,Z7524,(R u118 Z1139 118)⟩,⟨(R u118 Z1962 118),Z5433,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2803,(R Z6354 u85 85),Z2803,Z2803⟩⟩,⟨⟨Z378,Z3886,Z7152,Z378⟩,⟨(R Z1354 u89 89),Z4979,(R Z7664 u85 85),(R Z1354 u89 89)⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨Z3031,Z6648,Z3031,Z3031⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4226,Z7287,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5100,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨(R u125 Z3249 125),Z6786,(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4482,(R Z7392 u75 75),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5260,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2459 48),Z6115,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3495,Z6897,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3763,(R Z7070 u85 85),(R u65 Z231 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4775,(R (R Z7570 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2007,Z5467,Z2007,Z2007⟩,⟨(R u118 Z2867 118),(R Z6420 u83 83),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z459,Z4034,(R Z7184 u75 75),Z459⟩,⟨(R (R Z1408 u83 83) u89 89),Z5014,(R Z7710 u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2176,Z5656,Z2176,Z2176⟩,⟨Z3078,Z6724,Z3078,Z3078⟩⟩,⟨⟨Z669,Z4290,(R Z7312 u75 75),Z669⟩,⟨(R u32 Z1578 32),Z5145,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u125 Z2341 125),Z5865,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3318,(R (R Z6807 u83 83) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u3 Z942 3),Z4550,(R Z7419 u83 83),(R u3 Z942 3)⟩,⟨Z1837,Z5298,Z1837,Z1837⟩,⟨(R u112 Z2478 112),(R Z6172 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3534,(R (R Z6921 u75 75) u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z288,Z3831,(R (R Z7095 u83 83) u85 85),Z288⟩,⟨(R u96 Z1229 96),Z4861,(R Z7593 u83 83),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z5521,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u125 (R u113 Z2936 113) 125),(R Z6470 u85 85),(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨Z504,Z4098,Z7211,Z504⟩,⟨(R u96 Z1440 96),Z5052,Z7763,(R u96 Z1440 96)⟩,⟨Z2208,Z5702,Z2208,Z2208⟩,⟨(R u125 Z3134 125),Z6744,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z715,Z4354,(R (R Z7333 u75 75) u85 85),Z715⟩,⟨(R u32 Z1627 32),Z5174,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),(R Z5978 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R Z6829 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1009,Z4622,Z7449,Z1009⟩,⟨Z1859,Z5353,Z1859,Z1859⟩,⟨Z2648,(R (R Z6244 u75 75) u83 83),Z2648,Z2648⟩,⟨Z3615,(R (R Z6959 u83 83) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z330,Z3864,(R Z7116 u85 85),Z330⟩,⟨Z1309,Z4929,(R Z7630 u83 83),Z1309⟩,⟨(R u112 Z2074 112),Z5569,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2993 u114 114),Z6541,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z567,Z4162,(R Z7232 u85 85),Z567⟩,⟨(R Z1489 u61 61),Z5072,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2254 48),Z5738,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3181 u61 61),(R Z6764 u75 75),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z747,Z4418,(R Z7356 u75 75),Z747⟩,⟨(R u96 Z1648 96),Z5211,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z6042,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,Z6863,Z3451,Z3451⟩⟩,⟨⟨Z1044,Z4690,(R Z7498 u83 83),Z1044⟩,⟨(R (R Z1923 u97 97) u117 117),Z5389,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2700 49),(R Z6298 u83 83),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3660,(R Z6982 u89 89),Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40249 ok40249)
