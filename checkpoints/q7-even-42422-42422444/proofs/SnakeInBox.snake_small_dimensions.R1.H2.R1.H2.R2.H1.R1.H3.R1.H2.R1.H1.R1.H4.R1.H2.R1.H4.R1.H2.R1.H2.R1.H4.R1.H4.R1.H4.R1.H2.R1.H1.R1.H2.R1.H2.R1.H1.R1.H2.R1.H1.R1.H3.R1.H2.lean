import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s22857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297969755648862617644) (lf 57349) (lf 57349)) (node (lf 7583703057) (lf 107763280150566) (lf 7583703057) (lf 7583703057)) (lf 65426781003799) (lf 3244363)) (node (node (lf 9887797112474236461060) (lf 7231763265011608305676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12416622761) (lf 882796793678037030) (lf 12416622761) (lf 12416622761)) (lf 860199) (lf 1134996725959720976)) (node (node (lf 99516339658901) (lf 108861181181966) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466222612656) (lf 1107993268392362052) (lf 104466222612656) (lf 104466222612656)) (lf 1144050661371822294) (lf 981883685752750132)) (node (node (lf 86441664369572614550765582) (lf 7453367392674450538516) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 59928551710733) (lf 3211535) (lf 7822131139562495524888))) (node (node (node (lf 4630618117) (lf 91266444738593) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 16509747250) (lf 1482805) (lf 1482805)) (lf 5973385241) (lf 3424597)) (node (node (lf 25840603750407) (lf 675616917167456268) (lf 25840603750407) (lf 25840603750407)) (node (lf 16778756283) (lf 945847188461338662) (lf 16778756283) (lf 16778756283)) (lf 1639378441399271468) (lf 837759151358033948)) (node (node (lf 10256777031044749778950) (lf 78072305303566) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 125908377215173) (lf 1108000964973756498) (lf 125908377215173) (lf 125908377215173)) (lf 69827377979483) (lf 981886984287633466)) (node (node (lf 3691372583) (lf 81371109064724) (lf 3691372583) (lf 3691372583)) (lf 13893197967) (lf 3244315) (lf 6862999529118679597084))) (node (node (node (lf 4764917767) (lf 6124994647185017716744) (lf 4764917767) (lf 4764917767)) (node (lf 34638307680279) (lf 137452242026566) (lf 34638307680279) (lf 34638307680279)) (lf 1794253) (lf 3309941)) (node (node (lf 927837191354310794) (lf 747674510937079820) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058221) (lf 909835981346619442) (lf 12685058221) (lf 12685058221)) (lf 16846348531) (lf 981874339568369694)) (node (node (lf 84628054144109948558278664) (lf 1125977980356362254) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 5839052807) (lf 14020102025499227553852) (lf 981901277938794580)) (node (node (lf 101166882300040) (lf 7231871356900223533078) (lf 101166882300040) (lf 101166882300040)) (lf 120410819158163) (lf 3309867) (lf 9297933719155262193694))) (node (node (node (lf 110512261177481) (lf 747672311913824264) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 16375513196) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8523603999) (lf 3473789)) (node (node (lf 10134659219) (lf 909804097522712588) (lf 10134659219) (lf 10134659219)) (node (lf 12819325103) (lf 135247849947186) (lf 12819325103) (lf 12819325103)) (lf 136905641074869) (lf 1116987276527599660)) (node (node (lf 155037179559964) (lf 747678905359712276) (lf 155037179559964) (lf 155037179559964)) (lf 50033081294923) (lf 3195139) (lf 1135039058432458864)) (node (node (lf 4228243495) (lf 7453367393773962166294) (lf 4228243495) (lf 4228243495)) (lf 12544308436063486509076) (lf 3350935) (lf 8043618172535514284062)))) (node (node (node (node (lf 1335429) (lf 9298113870836938735660) (lf 1335429) (lf 1335429)) (node (lf 16174686383) (lf 11140923430) (lf 16174686383) (lf 16174686383)) (lf 103366625961301253300994070) (lf 3457357)) (node (node (lf 112709673787525) (lf 9224011624975863758860) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622825) (lf 891803992664358950) (lf 16711622825) (lf 16711622825)) (lf 8121098345) (lf 837759151089598488)) (node (node (lf 7822230220957885309074) (lf 9530343438) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1728707) (lf 7748542346939895201862) (lf 1728707) (lf 1728707)) (lf 2039929) (lf 837769597188259894)) (node (node (lf 12751986838) (lf 9002893894868871446548) (lf 12751986838) (lf 12751986838)) (lf 13758980293) (lf 3440913) (lf 8043618169236979400728))) (node (node (node (lf 13221568645) (lf 5460866824533992112136) (lf 13221568645) (lf 13221568645)) (node (lf 11363716799950966136852) (lf 115461874925636) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 6376087627) (lf 3375457)) (node (node (lf 9961593097067841052678) (lf 107761535320076) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4094124061) (lf 91266713714726) (lf 4094124061) (lf 4094124061)) (lf 17114456239) (lf 954852741669879836)) (node (node (lf 118208171548823) (lf 7748515294555805351950) (lf 118208171548823) (lf 118208171548823)) (lf 8412670172896167502018) (lf 1702428837122097210) (lf 1135009371618508858)) (node (node (lf 100617059377319) (lf 9224470996535902896148) (lf 100617059377319) (lf 100617059377319)) (lf 5436465225) (lf 3375389) (lf 6715371534432717832222))) (node (node (node (lf 22541129293829) (lf 107761266884616) (lf 22541129293829) (lf 22541129293829)) (node (lf 65424633258007) (lf 134153975529546) (lf 65424633258007) (lf 65424633258007)) (lf 2072789) (lf 3424633)) (node (node (lf 44531361898505) (lf 76972793675788) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091053) (lf 1126008766681628722) (lf 16980091053) (lf 16980091053)) (lf 68727597867093) (lf 954855490918711336)) (node (node (lf 84122774184073) (lf 7231799298206673846292) (lf 84122774184073) (lf 84122774184073)) (lf 117661167575234) (lf 2089087) (lf 1135023665269669972)) (node (node (lf 19998916652) (lf 747680008763654166) (lf 19998916652) (lf 19998916652)) (lf 8043744303020015894674) (lf 3457327) (lf 7822230222052832739358))) (node (node (node (lf 900812294115631236) (lf 1107960283043086344) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1515577) (lf 137455329034356) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3383707)) (node (node (lf 1220629) (lf 1098955282677825548) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 9076689904751377694788) (lf 12819292319) (lf 12819292319)) (lf 9298262528114529304756) (lf 954858789453594670)) (node (node (lf 1946329101) (lf 7748380189865518874644) (lf 1946329101) (lf 1946329101)) (lf 181425459019851) (lf 3285391) (lf 7526983229984559317008)) (node (node (lf 11879702695) (lf 9224254824853300346902) (lf 11879702695) (lf 11879702695)) (lf 134704470319301) (lf 3506497) (lf 9371783745845017919518)))) (node (node (node (node (lf 1335443) (lf 8043708259921224646714) (lf 1335443) (lf 1335443)) (node (lf 11879653521) (lf 137450094542886) (lf 11879653521) (lf 11879653521)) (lf 135804116066455) (lf 3539279)) (node (node (lf 7527046280383705464964) (lf 7748299120674179547148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499771) (lf 9224263840848648126502) (lf 499771) (lf 499771)) (lf 2056427) (lf 981874339165716504)) (node (node (lf 1237015) (lf 747675606824828942) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 9224317901636362715206) (lf 46734412128261) (lf 46734412128261)) (lf 66528306077785) (lf 963877534855512118)) (node (node (lf 270365) (lf 891794097059708948) (lf 270365) (lf 270365)) (lf 112713499443340) (lf 3293461) (lf 6715326497336932417564))) (node (node (node (lf 1006706695) (lf 5534662808028219293704) (lf 1006706695) (lf 1006706695)) (node (lf 134153036562613) (lf 135253084520516) (lf 134153036562613) (lf 134153036562613)) (lf 8255135819) (lf 3514795)) (node (node (lf 113810124972175) (lf 9396092940) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107765) (lf 1125991174495895590) (lf 8389107765) (lf 8389107765)) (lf 139654084542638) (lf 1116982328255512604)) (node (node (lf 118209782210711) (lf 909805197034340366) (lf 118209782210711) (lf 118209782210711)) (lf 8412670172895966150788) (lf 140204578660539) (lf 981896879892283468)) (node (node (lf 1384489) (lf 108861718052886) (lf 1384489) (lf 1384489)) (lf 7583965201) (lf 3490077) (lf 9150341752166807830558))) (node (node (node (lf 79790579942186610048679940) (lf 9127657480) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 93696104730989123407757334) (lf 14093746258) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2072733) (lf 3244411)) (node (node (lf 82209907429036952849072136) (lf 7748515293456293724172) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341807) (lf 1107996566926999602) (lf 4228341807) (lf 4228341807)) (lf 1675407239156768852) (lf 837764099630121004)) (node (node (lf 101165338640532) (lf 108861583835156) (lf 101165338640532) (lf 101165338640532)) (lf 40136939708425) (lf 17114816703) (lf 1135024764781297750)) (node (node (lf 7315234829) (lf 891795194289471510) (lf 7315234829) (lf 7315234829)) (lf 1744981) (lf 3227955) (lf 7822239229252087496734))) (node (node (node (lf 13624270987) (lf 9076707886164538376200) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 909818389160411174) (lf 8120639543) (lf 8120639543)) (lf 1925283) (lf 774708755769425936)) (node (node (lf 46730922074117) (lf 81373390077966) (lf 46730922074117) (lf 46730922074117)) (node (lf 17114325151) (lf 9224281871739832057924) (lf 17114325151) (lf 17114325151)) (lf 66528440148023) (lf 981891932828155950)) (node (node (lf 10537312397) (lf 9076545763175022510100) (lf 10537312397) (lf 10537312397)) (lf 8043708269824413548682) (lf 3350935) (lf 6198817661073102192664)) (node (node (lf 11745419407) (lf 909809595349286934) (lf 11745419407) (lf 11745419407)) (lf 14295802005) (lf 3227973) (lf 9298077834343338311710)))) (node (node (node (node (lf 872488965) (lf 10066599958) (lf 872488965) (lf 872488965)) (node (lf 1378133375436881971) (lf 14093533234) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1108003719927611542) (lf 3277139)) (node (node (lf 17043571204103) (lf 9224038646573628030988) (lf 17043571204103) (lf 17043571204103)) (node (lf 1007675) (lf 9002920926362240368678) (lf 1007675) (lf 1007675)) (lf 68727060930605) (lf 774708756574732316)) (node (node (lf 47830836371463) (lf 9002758783581515202574) (lf 47830836371463) (lf 47830836371463)) (node (lf 1459212463588810756) (lf 9076743951245441122378) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 136905708437688) (lf 900822190994817082)) (node (node (lf 1368103) (lf 909808495569223700) (lf 1368103) (lf 1368103)) (lf 12322848423588720623686) (lf 3375385) (lf 6715389547731715719196))) (node (node (node (lf 1543626759) (lf 7748272096877392019464) (lf 1543626759) (lf 1543626759)) (node (lf 31339772796951) (lf 13288407110) (lf 31339772796951) (lf 31339772796951)) (lf 16846119115) (lf 3285391)) (node (node (lf 783713206245908618) (lf 137448349712396) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107381) (lf 107759119401010) (lf 12685107381) (lf 12685107381)) (lf 1974448) (lf 810737553727979550)) (node (node (lf 963870386419859607) (lf 945833994321805326) (lf 963870386419859607) (lf 963870386419859607)) (lf 5839069255) (lf 9372076526007534436538) (lf 1144026466477916236)) (node (node (lf 101166882300070) (lf 10067214358) (lf 101166882300070) (lf 101166882300070)) (lf 185823505580115) (lf 3162411) (lf 7822194193255813709854))) (node (node (node (lf 110510650499205) (lf 137448081276936) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015642742935) (lf 884840) (lf 105015642742935) (lf 105015642742935)) (lf 6376054863) (lf 3375485)) (node (node (lf 79724123619464) (lf 9076680866765797359628) (lf 79724123619464) (lf 79724123619464)) (node (lf 8523341879) (lf 1126015363751493682) (lf 8523341879) (lf 8523341879)) (lf 139104933028069) (lf 954857689941966892)) (node (node (lf 6107160605) (lf 9932996628) (lf 6107160605) (lf 6107160605)) (lf 110514207752328) (lf 1056893) (lf 1117012565295038554)) (node (node (lf 11812577420) (lf 1098960780235522070) (lf 11812577420) (lf 11812577420)) (lf 46734814781461) (lf 3391797) (lf 9150404802561591132190))) (node (node (node (lf 42333143965709) (lf 9224317867551502254088) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 1107976775717503014) (lf 12416639157) (lf 12416639157)) (lf 16443547845) (lf 954870333050617872)) (node (node (lf 46732801122309) (lf 6124994650483552600078) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564849) (lf 9076743947946906239044) (lf 1564849) (lf 1564849)) (lf 140204444672215) (lf 918833290969448500)) (node (node (lf 1302559) (lf 81371108622356) (lf 1302559) (lf 1302559)) (lf 1679437) (lf 3211529) (lf 6715326495137909162008)) (node (node (lf 3288719405) (lf 1107967979624923158) (lf 3288719405) (lf 3288719405)) (lf 1761367) (lf 3211591) (lf 9150566932148176764958))))) (node (node (node (node (node (lf 17314136068) (lf 7527109346167288709164) (lf 17314136068) (lf 17314136068)) (node (lf 11879702701) (lf 108862791794726) (lf 11879702701) (lf 11879702701)) (lf 65427317907479) (lf 3260747)) (node (node (lf 9887797121270329483268) (lf 7305550241306580729868) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416622745) (lf 9002893904764476096550) (lf 12416622745) (lf 12416622745)) (lf 974919) (lf 734172511369134104)) (node (node (lf 117108525703317) (lf 111060204470286) (lf 117108525703317) (lf 117108525703317)) (node (lf 1614019) (lf 1098986069003436100) (lf 1614019) (lf 1614019)) (lf 1144050661371822262) (lf 981891933230809140)) (node (node (lf 105014031999119) (lf 7748515297854340235284) (lf 105014031999119) (lf 105014031999119)) (lf 59928551661581) (lf 3244303) (lf 9150296712871999160344))) (node (node (node (lf 4630683653) (lf 91268123000870) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 16778215474) (lf 64325255864371) (lf 64325255864371)) (lf 5973286937) (lf 3359063)) (node (node (lf 43433863536647) (lf 9224047653772882788364) (lf 43433863536647) (lf 43433863536647)) (node (lf 16778772667) (lf 9002956955159259398182) (lf 16778772667) (lf 16778772667)) (lf 17114734799) (lf 900809546141335580)) (node (node (lf 10256777044238889312262) (lf 78072573739022) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 125908377247941) (lf 1126015363751706706) (lf 125908377247941) (lf 125908377247941)) (lf 69827377979451) (lf 981891933633462330)) (node (node (lf 3154436103) (lf 1098959680724336660) (lf 3154436103) (lf 3154436103)) (lf 13893165199) (lf 3277083) (lf 8043591149838238384156))) (node (node (node (lf 4765048839) (lf 7231799291609604079624) (lf 4765048839) (lf 4765048839)) (node (lf 65425170161715) (lf 115462277578826) (lf 65425170161715) (lf 65425170161715)) (lf 2072795) (lf 3342709)) (node (node (lf 1187857) (lf 747674511205515276) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 108858631045170) (lf 12685058205) (lf 12685058205)) (lf 16577880275) (lf 1134996726899245086)) (node (node (lf 84628054252200188107210772) (lf 9224480000436622770190) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12027664488512367419398) (lf 14020102025498824900668) (lf 981901280086278228)) (node (node (lf 3959808045) (lf 7305658333195195957270) (lf 3959808045) (lf 3959808045)) (lf 120410953375891) (lf 3326251) (lf 9297942726354516951070))) (node (node (node (lf 110512261243017) (lf 747672312182259720) (lf 110512261243017) (lf 110512261243017)) (node (lf 1107989974287310998) (lf 16509747308) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 12987084340326780502048) (lf 3506557)) (node (node (lf 14161191059) (lf 909804097791148044) (lf 14161191059) (lf 14161191059)) (node (lf 12819325087) (lf 137447141638194) (lf 12819325087) (lf 12819325087)) (lf 9298276040563618513108) (lf 1135001675037114412)) (node (node (lf 155037179789340) (lf 7231871355800711905300) (lf 155037179789340) (lf 155037179789340)) (lf 1486237360290627659) (lf 3219847) (lf 1144052854756982908)) (node (node (lf 3154436111) (lf 7748515298953851863062) (lf 3154436111) (lf 3154436111)) (lf 14295916741) (lf 3375425) (lf 8855274911780210950174)))) (node (node (node (node (lf 1204363) (lf 9298276000423524368428) (lf 1204363) (lf 1204363)) (node (lf 11879686313) (lf 11140956198) (lf 11879686313) (lf 11879686313)) (lf 135804116164807) (lf 3490125)) (node (node (lf 112711552868493) (lf 81373255860236) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622809) (lf 891803992932794406) (lf 16711622809) (lf 16711622809)) (lf 7584161865) (lf 878304192119652376)) (node (node (lf 7822230218758660702340) (lf 134149948997646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1613893) (lf 909835983359918150) (lf 1613893) (lf 1613893)) (lf 66528440393833) (lf 918834390481076278)) (node (node (lf 12751986830) (lf 9076680871163843870740) (lf 12751986830) (lf 12751986830)) (lf 112713566560397) (lf 3457297) (lf 6198817663272125448220))) (node (node (node (lf 10000375941) (lf 76974940848136) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025301) (lf 13154189380) (lf 134702591025301) (lf 134702591025301)) (lf 67626072694859) (lf 3408225)) (node (node (lf 9961593105864873598982) (lf 108861046964236) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8389107771) (lf 1098969576328986662) (lf 8389107771) (lf 8389107771)) (lf 139654084772046) (lf 963859940924637212)) (node (node (lf 118209782161559) (lf 882783599538503694) (lf 118209782161559) (lf 118209782161559)) (lf 7822338331541218279556) (lf 1702429936633724986) (lf 1144016570873266234)) (node (node (lf 95668787273890) (lf 91269531746326) (lf 95668787273890) (lf 95668787273890)) (lf 5436465169) (lf 3391773) (lf 6862945487022662680606))) (node (node (node (lf 40133315338245) (lf 108860778528776) (lf 40133315338245) (lf 40133315338245)) (node (lf 34638307581975) (lf 135253487173706) (lf 34638307581975) (lf 34638307581975)) (lf 1745053) (lf 3449251)) (node (node (lf 82208726765350394861289480) (lf 76973062111244) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9298010295745849426076) (lf 945866977925742642) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68727597867061) (lf 981877088682983464)) (node (node (lf 101715094462601) (lf 91269397528596) (lf 101715094462601) (lf 101715094462601)) (lf 117661570228418) (lf 14093889002893577273406) (lf 1144030866671910996)) (node (node (lf 19998916654) (lf 9076545764274534137878) (lf 19998916654) (lf 19998916654)) (lf 8929188018558074372242) (lf 3522863) (lf 7896017198347805163550))) (node (node (node (lf 900812294652502148) (lf 9076680864566774104072) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825655861) (lf 137455463252086) (lf 3825655861) (lf 3825655861)) (lf 1876131) (lf 3408255)) (node (node (lf 15944596496389) (lf 1107962482066784268) (lf 15944596496389) (lf 15944596496389)) (node (lf 17114325175) (lf 9224263857341322543172) (lf 17114325175) (lf 17114325175)) (lf 2023543) (lf 954870335063883822)) (node (node (lf 4093878293) (lf 747678908983590932) (lf 4093878293) (lf 4093878293)) (lf 120410282221707) (lf 3293443) (lf 9297870661063897497616)) (node (node (lf 11879702671) (lf 7453376400973216923670) (lf 11879702671) (lf 11879702671)) (lf 117112149942421) (lf 3522881) (lf 7822338308443889827870)))) (node (node (node (node (lf 1597587) (lf 8043735281518988918842) (lf 1597587) (lf 1597587)) (node (lf 16174686377) (lf 13153894450) (lf 16174686377) (lf 16174686377)) (lf 135254360342726) (lf 3162451)) (node (node (lf 7527046286980775231620) (lf 666609717644263436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 483379) (lf 7748542329347709157414) (lf 483379) (lf 483379)) (lf 1925323) (lf 981891931351760920)) (node (node (lf 30238650343447) (lf 7453232281387094294542) (lf 30238650343447) (lf 30238650343447)) (node (lf 1459212463857270853) (lf 108858899759174) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 113643749955258445950812216) (lf 981884785264377910)) (node (node (lf 270361) (lf 891794097328144404) (lf 270361) (lf 270361)) (lf 1695823) (lf 3211543) (lf 6862900449926877265948))) (node (node (node (lf 1543577607) (lf 78074452492296) (lf 1543577607) (lf 1543577607)) (node (lf 134152768102548) (lf 137452107808836) (lf 134152768102548) (lf 134152768102548)) (lf 12765696389844703002698) (lf 3539297)) (node (node (lf 113811198713999) (lf 9396125708) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 9224471006431507546150) (lf 4094009373) (lf 4094009373)) (lf 139653681889454) (lf 1134996726765027356)) (node (node (lf 819742003801809042) (lf 909805197302775822) (lf 819742003801809042) (lf 819742003801809042)) (lf 1630279) (lf 9372081034555501134042) (lf 1080976071694614604)) (node (node (lf 97318121824393) (lf 111060741341206) (lf 97318121824393) (lf 97318121824393)) (lf 1728595) (lf 3522845) (lf 6862963501421172195358))) (node (node (node (lf 79791760533807327459983364) (lf 9127690248) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107859607) (lf 134154512400466) (lf 101717107859607) (lf 101717107859607)) (lf 1135026967093543068) (lf 3277179)) (node (node (lf 82209907429036952849055752) (lf 882782499758440460) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341791) (lf 1126010965704917042) (lf 4228341791) (lf 4228341791)) (lf 1675405039931916340) (lf 900814494413422636)) (node (node (lf 101165338640520) (lf 111060607123476) (lf 101165338640520) (lf 101165338640520)) (lf 57729259970569) (lf 17114783935) (lf 1144031966183538774)) (node (node (lf 11068532865974057410572) (lf 945838390623223830) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 48933972369477) (lf 3277107) (lf 7896026205547059920926))) (node (node (node (lf 111060205011083) (lf 9224281838754483224584) (lf 111060205011083) (lf 111060205011083)) (node (lf 3825541145) (lf 945847186716246054) (lf 3825541145) (lf 3825541145)) (lf 1990851) (lf 810737552788455440)) (node (node (lf 29139004465157) (lf 6124985643284297842702) (lf 29139004465157) (lf 29139004465157)) (node (lf 96718788214909369626001440) (lf 945863680867319876) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523800663) (lf 1135002774548742190)) (node (node (lf 12684861589) (lf 9224119715764967358484) (lf 12684861589) (lf 12684861589)) (lf 8634004080183119200394) (lf 3416479) (lf 6346391613663047041048)) (node (node (lf 12819226767) (lf 945838392368316438) (lf 12819226767) (lf 12819226767)) (lf 16443416725) (lf 3260741) (lf 9298086841542593069086)))) (node (node (node (node (lf 1409359877) (lf 11140382753) (lf 1409359877) (lf 1409359877)) (node (lf 168228903354419) (lf 852018) (lf 168228903354419) (lf 168228903354419)) (lf 5973401685) (lf 3293523)) (node (node (lf 43431850270727) (lf 82472767504396) (lf 43431850270727) (lf 43431850270727)) (node (lf 12752224443) (lf 9076707902657212792870) (lf 12752224443) (lf 12752224443)) (lf 62129722466349) (lf 783715955829489692)) (node (node (lf 47832447049751) (lf 9076545759876487626766) (lf 47832447049751) (lf 47832447049751)) (node (lf 1459212463857246212) (lf 1107996566927245386) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 16712122552) (lf 918836589504331834)) (node (node (lf 30239724216359) (lf 909808495837659156) (lf 30239724216359) (lf 30239724216359)) (lf 12322848423588720590862) (lf 3408153) (lf 6862963500321660567580))) (node (node (node (lf 2617368583) (lf 81372987424776) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508531) (lf 13288439878) (lf 65424767508531) (lf 65424767508531)) (lf 138003407855819) (lf 3482023)) (node (node (lf 927828394321764490) (lf 747674507313201164) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107373) (lf 107759387836466) (lf 12685107373) (lf 12685107373)) (lf 16577896691) (lf 837759151492251678)) (node (node (lf 963870386419851410) (lf 78072574181390) (lf 963870386419851410) (lf 963870386419851410)) (lf 4899528711) (lf 2072701) (lf 963883583041880142)) (node (node (lf 96768366002312) (lf 134150485868566) (lf 96768366002312) (lf 96768366002312)) (lf 185823505596499) (lf 3195179) (lf 8043555122140730982430))) (node (node (node (lf 110512261111941) (lf 747672308289945608) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802505322663) (lf 16375513192) (lf 135802505322663) (lf 135802505322663)) (lf 8523604055) (lf 3391869)) (node (node (lf 96766755192972) (lf 9224254819355742208012) (lf 96766755192972) (lf 96766755192972)) (node (lf 8523341871) (lf 7248609330) (lf 8523341871) (lf 8523341871)) (lf 139104933028053) (lf 963864889196724268)) (node (node (lf 6107389981) (lf 134150351650836) (lf 6107389981) (lf 6107389981)) (lf 13490503816) (lf 1056889) (lf 1117012567442522202)) (node (node (lf 12617883788) (lf 1107967979624480790) (lf 12617883788) (lf 12617883788)) (lf 64327135158293) (lf 3424565) (lf 9297978755151535980574))) (node (node (node (lf 42334217707533) (lf 1125974681821478920) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 1125991174495420454) (lf 12416639145) (lf 12416639145)) (lf 16376438980) (lf 963877532305375248)) (node (node (lf 10182981059645284720644) (lf 91268994875406) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548473) (lf 9224317900536851087428) (lf 1548473) (lf 1548473)) (lf 140204444672183) (lf 954862087988478004)) (node (node (lf 2080563215) (lf 1107966880112853012) (lf 2080563215) (lf 2080563215)) (lf 59928820162635) (lf 3244301) (lf 6862900447727854010392)) (node (node (lf 3288719377) (lf 1125982378402840598) (lf 3288719377) (lf 3288719377)) (lf 52232641470487) (lf 3293511) (lf 9298239963929923944478))))) (node (node (node (node (node (lf 1138821) (lf 8043618180232095678508) (lf 1138821) (lf 1138821)) (node (lf 11879702697) (lf 111061815083046) (lf 11879702697) (lf 11879702697)) (lf 65426780905495) (lf 3293515)) (node (node (lf 9887797121271134789636) (lf 639588120148426764) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16711622837) (lf 7453376409769309945894) (lf 16711622837) (lf 16711622837)) (lf 974887) (lf 774708756306296856)) (node (node (lf 6641530511650192507012) (lf 115458251046926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1630403) (lf 1107993268392394820) (lf 1630403) (lf 1630403)) (lf 1117028513516011702) (lf 1116991674574110772)) (node (node (lf 104464276177038) (lf 882786897804951572) (lf 104464276177038) (lf 104464276177038)) (lf 12249124497688531386380) (lf 3293455) (lf 9297870665461944008728))) (node (node (node (lf 9463472261) (lf 108858899480609) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412501) (lf 108864805060676) (lf 64324987412501) (lf 64324987412501)) (lf 8120901657) (lf 3359067)) (node (node (lf 43433863667727) (lf 91268860657676) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 9076743931454231822374) (lf 1548349) (lf 1548349)) (lf 17114734767) (lf 918823944650850332)) (node (node (lf 10256777044239291965446) (lf 1125977980355887118) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 117111747289221) (lf 135247849947240) (lf 117111747289221) (lf 117111747289221)) (lf 68727731871803) (lf 1080966176089964602)) (node (node (lf 3691307015) (lf 1125981278891212820) (lf 3691307015) (lf 3691307015)) (lf 113813011087502) (lf 3293467) (lf 9297996768450533867548))) (node (node (node (lf 1122313) (lf 91268592222216) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 13556842570) (lf 30239992635415) (lf 30239992635415)) (lf 1794205) (lf 3252619)) (node (node (lf 9346855575561) (lf 9002758782482003574796) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 108858899480626) (lf 16980091061) (lf 16980091061)) (lf 16846315731) (lf 837761900606865448)) (node (node (lf 84628054252200188107210760) (lf 82473304375316) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 118211393167559) (lf 16980599029) (lf 1080980469741125716)) (node (node (lf 163831125229612) (lf 7748380190965030502422) (lf 163831125229612) (lf 163831125229612)) (lf 133605092909203) (lf 3506477) (lf 6715425577628246376478))) (node (node (node (lf 756688309946753156) (lf 9002758780282980319240) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1107986675685179542) (lf 16778215532) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1925349) (lf 3539325)) (node (node (lf 14161207443) (lf 945832894810177548) (lf 14161207443) (lf 14161207443)) (node (lf 17114325179) (lf 7453376426261984362564) (lf 17114325179) (lf 17114325179)) (lf 9298276040563618513076) (lf 1144008874291871788)) (node (node (lf 155037179789342) (lf 7305658332095684329492) (lf 155037179789342) (lf 155037179789342)) (lf 181424653697099) (lf 3227907) (lf 6346391609265000529936)) (node (node (lf 4228243471) (lf 882787997585014806) (lf 4228243471) (lf 4228243471)) (lf 16443416787) (lf 3408193) (lf 9150422816960100646942)))) (node (node (node (node (lf 1335435) (lf 8043618184630142189620) (lf 1335435) (lf 1335435)) (node (lf 11879686289) (lf 134151559610406) (lf 11879686289) (lf 11879686289)) (lf 118211661586583) (lf 3359055)) (node (node (lf 6346382602072256233604) (lf 7231790286609372577804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9150418326558640242840) (lf 9002902911963730853926) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 66528037642281) (lf 918823944382414872)) (node (node (lf 7822230220957683957892) (lf 135249460641806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734412161093) (lf 9224281872839343685702) (lf 46734412161093) (lf 46734412161093)) (lf 66528440393817) (lf 954863187500105782)) (node (node (lf 104464276177038) (lf 9224254823753788719124) (lf 104464276177038) (lf 104464276177038)) (lf 13758980237) (lf 3490065) (lf 6346391615862070296604))) (node (node (node (lf 13221601413) (lf 7231754255613330292744) (lf 13221601413) (lf 13221601413)) (node (lf 134702859460757) (lf 13154222148) (lf 134702859460757) (lf 134702859460757)) (lf 6107586635) (lf 3440993)) (node (node (lf 87420906365067) (lf 111060070252556) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094074925) (lf 1107976775717945382) (lf 4094074925) (lf 4094074925)) (lf 139654084772014) (lf 981874339434151964)) (node (node (lf 100615985488019) (lf 9076680867865308987406) (lf 100615985488019) (lf 100615985488019)) (lf 8412634141899923931268) (lf 139105067229371) (lf 981894680869027912)) (node (node (lf 100066833784994) (lf 10066739222) (lf 100066833784994) (lf 100066833784994)) (lf 5436448785) (lf 3440925) (lf 7822176178857304195102))) (node (node (node (lf 40133852209157) (lf 111059801817096) (lf 40133852209157) (lf 40133852209157)) (node (lf 65425170161703) (lf 137452510462026) (lf 65425170161703) (lf 65425170161703)) (lf 2072781) (lf 3187075)) (node (node (lf 82209907356971112272592904) (lf 1098955282677383180) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1564735) (lf 111057654333490) (lf 1564735) (lf 1564735)) (lf 66528305913909) (lf 1134999476013858856)) (node (node (lf 828746454143238280) (lf 9932521492) (lf 828746454143238280) (lf 828746454143238280)) (lf 1646665) (lf 14093889002893308837950) (lf 981902377450422358)) (node (node (lf 1417261) (lf 9224119716864478986262) (lf 1417261) (lf 1417261)) (lf 8929206032956583854226) (lf 3162419) (lf 8043591150937750011934))) (node (node (node (lf 9597722763) (lf 909801898499457032) (lf 9597722763) (lf 9597722763)) (node (lf 3825655849) (lf 882796790993535014) (lf 3825655849) (lf 3825655849)) (lf 1990891) (lf 3539327)) (node (node (lf 29139004497941) (lf 1098955282677858316) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226783) (lf 7748542345840383574084) (lf 12819226783) (lf 12819226783)) (lf 8523817079) (lf 963877534318641198)) (node (node (lf 10478020867438799912972) (lf 747678909252026388) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 129207314800843) (lf 3318163) (lf 8043618164838932889616)) (node (node (lf 105015105872015) (lf 891795196571336726) (lf 105015105872015) (lf 105015105872015)) (lf 134704470319253) (lf 3547567) (lf 8855355976573503766558)))) (node (node (node (node (lf 873787397950750852) (lf 9150548933142830039098) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16174686353) (lf 13288128562) (lf 16174686353) (lf 16174686353)) (lf 118211594469526) (lf 3195219)) (node (node (lf 7527046286980976582788) (lf 666609717912698892) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8254873651) (lf 909818391173873702) (lf 8254873651) (lf 8254873651)) (lf 16846250187) (lf 734173611149213724)) (node (node (lf 47832447000599) (lf 747675610448707598) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953868503918762827780) (lf 1098987168515031110) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 113643749955257345633878072) (lf 981891933365026870)) (node (node (lf 270353) (lf 9076689878363098628116) (lf 270353) (lf 270353)) (lf 44535523139599) (lf 3277079) (lf 7526983236581629083676))) (node (node (node (lf 2617319431) (lf 6124958618387998687240) (lf 2617319431) (lf 2617319431)) (node (lf 134153036538004) (lf 111063962566726) (lf 134153036538004) (lf 134153036538004)) (lf 14698569931) (lf 3178861)) (node (node (lf 113810124955787) (lf 134149814779916) (lf 113810124955787) (lf 113810124955787)) (node (lf 8389107757) (lf 909834881834975282) (lf 8389107757) (lf 8389107757)) (lf 1974385) (lf 1144003926019784732)) (node (node (lf 963857191877664914) (lf 9076707889463073259534) (lf 963857191877664914) (lf 963857191877664914)) (lf 47834058006599) (lf 9372081034555501134010) (lf 1117004868713644108)) (node (node (lf 101716168335497) (lf 115458787917846) (lf 101716168335497) (lf 101716168335497)) (lf 50033618231379) (lf 3359007) (lf 7527046288075924013086))) (node (node (node (lf 79791760605869319544422404) (lf 134149546344456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135802102669479) (lf 135254024044626) (lf 135802102669479) (lf 135802102669479)) (lf 6376087639) (lf 3309947)) (node (node (lf 79724190736521) (lf 882782500026875916) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309039) (lf 115455700910130) (lf 4228309039) (lf 4228309039)) (lf 1675407238955171892) (lf 918828892922937388)) (node (node (lf 101165338624136) (lf 115458653700116) (lf 101165338624136) (lf 101165338624136)) (lf 110514274869385) (lf 140204511772862) (lf 1080983768276009050)) (node (node (lf 103365905588364) (lf 82470351814678) (lf 103365905588364) (lf 103365905588364)) (lf 48933972369429) (lf 3309875) (lf 8043600158137004769310))) (node (node (node (lf 1155085) (lf 945830695786921992) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 91266444836902) (lf 8120639529) (lf 8120639529)) (lf 1990819) (lf 837759150552727568)) (node (node (lf 46731190509573) (lf 7231790287708884205582) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 945863681135755332) (lf 1564861) (lf 1564861)) (lf 69826975031351) (lf 819754099167117364)) (node (node (lf 12684861581) (lf 882786895388885012) (lf 12684861581) (lf 12684861581)) (lf 8634058123378647646346) (lf 3449251) (lf 6420178589958019465240)) (node (node (lf 855780697969049742) (lf 82470620692502) (lf 855780697969049742) (lf 855780697969049742)) (lf 134704470204565) (lf 3293509) (lf 8043735266125826129950)))) (node (node (node (node (lf 4630585349) (lf 1056818) (lf 4630585349) (lf 4630585349)) (node (lf 168229171789875) (lf 884786) (lf 168229171789875) (lf 168229171789875)) (lf 5973401673) (lf 3342675)) (node (node (lf 25840603766799) (lf 6124994649384040972300) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451705696443) (lf 9224281855247157641254) (lf 137451705696443) (lf 137451705696443)) (lf 68726792233005) (lf 810737553593761820)) (node (node (lf 47832446984199) (lf 9224119712466432475150) (lf 47832446984199) (lf 47832446984199)) (node (lf 117111747322053) (lf 1126010965705195594) (lf 117111747322053) (lf 117111747322053)) (lf 16712106168) (lf 954865386523361338)) (node (node (lf 3691323431) (lf 9002920916466635718676) (lf 3691323431) (lf 3691323431)) (lf 13893198023) (lf 3424537) (lf 7527046286976412385308))) (node (node (node (lf 4764852231) (lf 7231790284410349322248) (lf 4764852231) (lf 4764852231)) (node (lf 31339772698647) (lf 134153707094086) (lf 31339772698647) (lf 31339772698647)) (lf 137453652033738) (lf 3506545)) (node (node (lf 927837190414786698) (lf 7305658327697637818380) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107357) (lf 1107993268392067122) (lf 12685107357) (lf 12685107357)) (lf 16846332147) (lf 878304192522305566)) (node (node (lf 1253401) (lf 1107963581578412046) (lf 1253401) (lf 1253401)) (lf 5839118407) (lf 68727732084845) (lf 981897979403911246)) (node (node (lf 101166412513416) (lf 135249997512726) (lf 101166412513416) (lf 101166412513416)) (lf 120410953392339) (lf 3244331) (lf 8855211861385427648542))) (node (node (node (lf 92919001391241) (lf 7231871349203642138632) (lf 92919001391241) (lf 92919001391241)) (node (lf 135801968320663) (lf 16509747304) (lf 135801968320663) (lf 135801968320663)) (lf 8523604047) (lf 3416479)) (node (node (lf 96766755192968) (lf 891789699281633292) (lf 96766755192968) (lf 96766755192968)) (node (lf 8523341855) (lf 135247849914418) (lf 8523341855) (lf 8523341855)) (lf 139104933028021) (lf 981879287706239020)) (node (node (lf 6107389983) (lf 135249863294996) (lf 6107389983) (lf 6107389983)) (lf 13490487432) (lf 1056881) (lf 1135026963804553306)) (node (node (lf 1433647) (lf 1125982378402398230) (lf 1433647) (lf 1433647)) (lf 64327135043605) (lf 3359031) (lf 9371765731446508404766))) (node (node (node (lf 24740957888517) (lf 78074720927756) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416639129) (lf 7453367402570055188518) (lf 12416639129) (lf 12416639129)) (lf 974953) (lf 981874338628845584)) (node (node (lf 10182981059645553156100) (lf 9529868302) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548465) (lf 107759388131396) (lf 1548465) (lf 1548465)) (lf 136905775308983) (lf 954870335466537012)) (node (node (lf 4228112407) (lf 1125981278890770452) (lf 4228112407) (lf 4228112407)) (lf 59928551710789) (lf 3293453) (lf 7379409281792660979736)) (node (node (lf 3288703017) (lf 1125982378402873366) (lf 3288703017) (lf 3288703017)) (lf 65426781003847) (lf 3342663) (lf 7822230229749414133804))))) (node (node (node (node (node (lf 1204357) (lf 9150539918246993887276) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 115459861659686) (lf 11879702673) (lf 11879702673)) (lf 103367511432038939215151174) (lf 3342667)) (node (node (lf 86321394720907) (lf 9002650696090946486284) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416524441) (lf 7748524314949199642662) (lf 12416524441) (lf 12416524441)) (lf 581671) (lf 810737553325326360)) (node (node (lf 7822122132367603810436) (lf 9530310670) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1663171) (lf 1126007667170312260) (lf 1663171) (lf 1663171)) (lf 1144050111280234678) (lf 1135006073083625524)) (node (node (lf 10671538318) (lf 882786898073387028) (lf 10671538318) (lf 10671538318)) (lf 12249124497688531337228) (lf 3375377) (lf 7896017195049270280216))) (node (node (node (lf 10000343173) (lf 108860309078086) (lf 10000343173) (lf 10000343173)) (node (lf 11363464596172608782356) (lf 111063828348996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1794139) (lf 3318163)) (node (node (lf 9961448981879765196806) (lf 9395650572) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4094124085) (lf 9224317884044176670758) (lf 4094124085) (lf 4094124085)) (lf 17114685647) (lf 927831143905607708)) (node (node (lf 100615985504407) (lf 7453367389375915655182) (lf 100615985504407) (lf 100615985504407)) (node (lf 125908377182341) (lf 1108019656671527016) (lf 125908377182341) (lf 125908377182341)) (lf 1702429936701104186) (lf 1116994973108994106)) (node (node (lf 10846928735012546469894) (lf 1098959680724369428) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 5436465229) (lf 3326235) (lf 6641584558137745408030))) (node (node (node (lf 13745036271621) (lf 9127215112) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258023) (lf 13556875338) (lf 65424633258023) (lf 65424633258023)) (lf 1745101) (lf 3408249)) (node (node (lf 26939175854089) (lf 9076545758776975998988) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992669) (lf 1107994367903711282) (lf 12684992669) (lf 12684992669)) (lf 2007157) (lf 918826693899681832)) (node (node (lf 84628054252200188107194376) (lf 6124994653782087483412) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 113263121064130) (lf 16980598973) (lf 1117009266760155220)) (node (node (lf 19998818348) (lf 747680008495218710) (lf 19998818348) (lf 19998818348)) (lf 8929206034056162730178) (lf 3359023) (lf 6862999530218191224862))) (node (node (node (lf 900803498022609028) (lf 74773770420232) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1107989974220062870) (lf 135256305746036) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1990885) (lf 3359103)) (node (node (lf 115458788458643) (lf 9002956940865608237068) (lf 115458788458643) (lf 115458788458643)) (node (lf 12819292335) (lf 7748524331441874059332) (lf 12819292335) (lf 12819292335)) (lf 9150688575524852891828) (lf 918829992434565166)) (node (node (lf 1286173) (lf 7453232284685629177876) (lf 1286173) (lf 1286173)) (lf 181425459003467) (lf 3260675) (lf 6862900443329807499280)) (node (node (lf 11142112670088899641358) (lf 9002893895968383074326) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14295916693) (lf 3473729) (lf 9297996769550045495326)))) (node (node (node (node (lf 1597579) (lf 8043618185729653817398) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 135251071254566) (lf 16174686381) (lf 16174686381)) (lf 135804116164759) (lf 3457359)) (node (node (lf 7526974222789667537028) (lf 7453151215494289850380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1531963) (lf 9076689888258703278118) (lf 1531963) (lf 1531963)) (lf 62129453998121) (lf 954852741401444376)) (node (node (lf 7822230220957885309060) (lf 137448483930126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 46734143692805) (lf 945864780378947654) (lf 46734143692805) (lf 46734143692805)) (lf 66528440393785) (lf 954870335600754742)) (node (node (lf 270367) (lf 7453376399873705295892) (lf 270367) (lf 270367)) (lf 13758931085) (lf 3277077) (lf 6641539521041959993372))) (node (node (node (lf 13221666949) (lf 7748263089678137262088) (lf 13221666949) (lf 13221666949)) (node (lf 103366442524820) (lf 134153572876356) (lf 103366442524820) (lf 103366442524820)) (lf 8255135827) (lf 3473761)) (node (node (lf 96217938927759) (lf 115458116829196) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074909) (lf 1125991174495862822) (lf 4094074909) (lf 4094074909)) (lf 131957100495022) (lf 1080953531236483100)) (node (node (lf 118209782145171) (lf 9224254820455253835790) (lf 118209782145171) (lf 118209782145171)) (lf 8412670170696942895236) (lf 140204578857147) (lf 954875282128011340)) (node (node (lf 100067236438178) (lf 107762206408726) (lf 100067236438178) (lf 100067236438178)) (lf 5436416017) (lf 3473693) (lf 8043537107742221467678))) (node (node (node (lf 40134926016521) (lf 115457848393736) (lf 40134926016521) (lf 40134926016521)) (node (lf 65425170161687) (lf 14093713490) (lf 65425170161687) (lf 65425170161687)) (lf 1679517) (lf 3219847)) (node (node (lf 82209907429036952849072140) (lf 1125976880844259340) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341815) (lf 111057922768946) (lf 4228341815) (lf 4228341815)) (lf 68727329169461) (lf 810742501865848876)) (node (node (lf 84122707067016) (lf 107762072190996) (lf 84122707067016) (lf 84122707067016)) (lf 57729259987013) (lf 17114816759) (lf 1080981571400237142)) (node (node (lf 7315267629) (lf 882787994900512790) (lf 7315267629) (lf 7315267629)) (lf 8929206034056095482002) (lf 3195187) (lf 7527091324072197799966))) (node (node (node (lf 13624254603) (lf 909801898767892488) (lf 13624254603) (lf 13624254603)) (node (lf 3825655833) (lf 891803990382493734) (lf 3825655833) (lf 3825655833)) (lf 1925315) (lf 734172510832263184)) (node (node (lf 46731190542357) (lf 1125976880844734476) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 9076707919149887209540) (lf 17114325167) (lf 17114325167)) (lf 69827109511255) (lf 981880387217866798)) (node (node (lf 103914386137229) (lf 9002758786880050085908) (lf 103914386137229) (lf 103914386137229)) (lf 8634058124478226456770) (lf 3326211) (lf 5829873772398985314328)) (node (node (lf 12819226791) (lf 909809595080851478) (lf 12819226791) (lf 12819226791)) (lf 16443416773) (lf 3178821) (lf 9150503881753393463326)))) (node (node (node (node (lf 1089541) (lf 9298140900131284402234) (lf 1089541) (lf 1089541)) (node (lf 32439284441139) (lf 13556596786) (lf 32439284441139) (lf 32439284441139)) (lf 135254360342678) (lf 3227987)) (node (node (lf 1171471) (lf 9076464693983683182604) (lf 1171471) (lf 1171471)) (node (lf 8254873651) (lf 909818391442309158) (lf 8254873651) (lf 8254873651)) (lf 68727060930637) (lf 756694358065217564)) (node (node (lf 30238650327047) (lf 747675610717143054) (lf 30238650327047) (lf 30238650327047)) (node (lf 1459208065542299652) (lf 1107994367903989830) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16712122612) (lf 1135007172595253302)) (node (node (lf 1368227) (lf 7748542319452104507412) (lf 1368227) (lf 1368227)) (lf 43435743043599) (lf 3293463) (lf 6346436651858344083484))) (node (node (node (lf 4764803079) (lf 7453124191697502322696) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 115462009143366) (lf 1499191) (lf 1499191)) (lf 16846119123) (lf 3244397)) (node (node (lf 113811198828687) (lf 135249326424076) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107741) (lf 945863679390810162) (lf 8389107741) (lf 8389107741)) (lf 13577380161131920359472) (lf 774708756708950046)) (node (node (lf 963870386017198226) (lf 9224281842053018107918) (lf 963870386017198226) (lf 963870386017198226)) (lf 5302198343) (lf 9298289549712696230074) (lf 1135019267223158860)) (node (node (lf 828759099802173576) (lf 10067181590) (lf 828759099802173576) (lf 828759099802173576)) (lf 185823237144659) (lf 3260711) (lf 7600833264370896437278))) (node (node (node (lf 92918464454789) (lf 135249057988616) (lf 92918464454789) (lf 92918464454789)) (node (lf 135802102669463) (lf 137453047332946) (lf 135802102669463) (lf 135802102669463)) (lf 6376087631) (lf 3342715)) (node (node (lf 97316510998665) (lf 9002893890470824935436) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228309023) (lf 1108000964973576242) (lf 4228309023) (lf 4228309023)) (lf 134706483601589) (lf 927836092177694764)) (node (node (lf 3959676957) (lf 9932963860) (lf 3959676957) (lf 3959676957)) (lf 13490503876) (lf 1056895) (lf 1080983770423492698)) (node (node (lf 12617908397) (lf 82470620250134) (lf 12617908397) (lf 12617908397)) (lf 64327135158341) (lf 3326259) (lf 8855256897381701435422))) (node (node (node (lf 24740957921293) (lf 9002956938666584981512) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 91266713272358) (lf 8120639513) (lf 8120639513)) (lf 1089999767986520226) (lf 918823943845543952)) (node (node (lf 46732801187861) (lf 82472901722126) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564857) (lf 9002956971651933814852) (lf 1564857) (lf 1564857)) (lf 7986667575) (lf 837768497676632116)) (node (node (lf 103364630315148) (lf 81370840186900) (lf 103364630315148) (lf 103364630315148)) (lf 8634058124478159274122) (lf 3482023) (lf 6641539518842936737816)) (node (node (lf 1450033) (lf 1098960780235964438) (lf 1450033) (lf 1450033)) (lf 1098995421161226388) (lf 3342661) (lf 8855419026968287068190)))) (node (node (node (node (lf 1409392645) (lf 13288128545) (lf 1409392645) (lf 1409392645)) (node (lf 168229171806259) (lf 16375513138) (lf 168229171806259) (lf 168229171806259)) (lf 8120901717) (lf 3391829)) (node (node (lf 43433863553039) (lf 675616913275142156) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 945847188192903206) (lf 137451705696443) (lf 137451705696443)) (lf 1639371844329504812) (lf 819744752848519196)) (node (node (lf 10256632915856673923078) (lf 882783596854001678) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907840344261) (lf 9224471026222716846154) (lf 125907840344261) (lf 125907840344261)) (lf 2056315) (lf 963872585778118714)) (node (node (lf 2751782919) (lf 9224281845351552991252) (lf 2751782919) (lf 2751782919)) (lf 113813078204559) (lf 3195163) (lf 9297933718055750565916))) (node (node (node (lf 2617434119) (lf 82472499068936) (lf 2617434119) (lf 2617434119)) (node (lf 34638307680295) (lf 135253218738246) (lf 34638307680295) (lf 34638307680295)) (lf 1794261) (lf 3178869)) (node (node (lf 927837191354318991) (lf 7453232280287582666764) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091067) (lf 1126007667169984562) (lf 16980091067) (lf 16980091067)) (lf 16443662547) (lf 918823944785068062)) (node (node (lf 13745439023113) (lf 1125977980356329486) (lf 13745439023113) (lf 13745439023113)) (lf 47834057990151) (lf 14020102025499227619388) (lf 963886881576763476)) (node (node (lf 828759099802173576) (lf 137449020801046) (lf 828759099802173576) (lf 828759099802173576)) (lf 118211795902611) (lf 3260715) (lf 9150359766565317345310))) (node (node (node (lf 110511187435657) (lf 7453232278088559411208) (lf 110511187435657) (lf 110511187435657)) (node (lf 855785096552431766) (lf 16778215528) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989279) (lf 3441021)) (node (node (lf 96766755176584) (lf 7748542315054057996300) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819325111) (lf 137447141605426) (lf 12819325111) (lf 12819325111)) (lf 136905641205973) (lf 1080958479508570156)) (node (node (lf 155035032076316) (lf 137448886583316) (lf 155035032076316) (lf 155035032076316)) (lf 1663051) (lf 3162371) (lf 1144034163059310682)) (node (node (lf 3288719375) (lf 7305793441184017317910) (lf 3288719375) (lf 3288719375)) (lf 12544308436063486623764) (lf 3506487) (lf 7600896314765679738910))) (node (node (node (lf 42334217805837) (lf 639588116256112652) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 7748515307749944885286) (lf 16711622839) (lf 16711622839)) (lf 860231) (lf 981891930814890000)) (node (node (lf 117108257235091) (lf 107761669537806) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515697) (lf 1098986069003403332) (lf 1515697) (lf 1515697)) (lf 140204310192311) (lf 963869287243235380)) (node (node (lf 6375596055) (lf 7305793440084505690132) (lf 6375596055) (lf 6375596055)) (lf 42336231399437) (lf 3326221) (lf 7526983234382605828120)) (node (node (lf 3288702993) (lf 11140481062) (lf 3288702993) (lf 3288702993)) (lf 47834326425623) (lf 3162443) (lf 9150395803058917769260))))))
set_option maxRecDepth 524288 in
private def p22857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1794179429f80020ffc1a1424f840a0702114c303065d06fe0cb81b6829b13042804103852a087a064c1a904bd031e16c852c80972d342c940498aea1922023c1950192031c024804702f6012c14f809702220bdc0c281030ee20a243c1801b05021ddc13d87790ab605345cb82fb0535053616781be820709a4088801b003a01140008283050e09f4145878b0f521e9c3d8814f02061eb4266841f04520a9c0af859f0ac6164c0a681208453156c11485d90ae6179432382f3049e144a1c3c4310ad10a7e0bd8047008a006400e80c9018e01240258ba9053e1dbc3b8844f08a22e8c3bf87850ee6074e15a849d03a60e1c2e286310c1514b613584f505e62db42f184d78cd2199a201c64f0b250a7e0888b9c835f065c0d7422794ae10b452641bf854e09ac10b82f3044e176432e85e4829b156c1f0861f0ae618ac32384630806144a025c17b0222011c0248195012e006c00c814d0a3e012c13482f705f6061426b8771050209ec3bb8779037e0a7c5cb44d785f60bdc14385b7053e1eaa025c14d02f604440238049012e006c00c8045173a2ea43b8804b1116011426b8019008a14b42ed82b90ef6168614b88a68a5b059c00c8017020a043c07183d1114e22bc14b842f063b0ee4125c165034f185c04ac6450b41012e0228047022205ec0a68ba9009605ec0888b9d17520bd428f82a1034d012e0238b9d02ce012c12582b9034d012e023804b0efa01243b880c3003600740228017063a253c3c0830104160e3c04a431d820a043c005808d011e082c18e8a1306020a5c15d877a8497147c14f81a785321dea0a6c1a702ce05ec08880470092025c00d801d0032011400b814d0a5a0bdc0c2824b172a1dc41408b9b11152e56008828704fa06b4452424b82ce2e543b8828104952e560b381110506053c5cc810c8a5b05340bd8111008e012400c8045173a14b45ca4b9f8766039a5cdc10f17330fc44544b9582f6044404b81530ee2176c3c0c2fd0381176e5cd8293114d092e082888a829b05ec08880470092065404b801b0032011400b814d0496176a0dfc2af037d176e061816700162e94046452d82a61dc426bc2f903810b7e0b682290b5a192c2ed42a9898211da0a6c17b0222011c0248195012e006c00c814d049709a417b82fb030a0a6c5cb82a90b6e1dc4140827b0eee06fc3bc414d829a059c0bd81110096011c06381950186025c00d8019008a005c3c08153173a1df426b82f5129a08bc14987770ef60abc17a82cd05420b7c29687790f0a09ac125478182ce04440c281530efa135c4a6895f0982098c4ae82490ef1135e083810509ae1dd45cf80948eeb0b04118414d82ce05ec08880470092065404b801b0032005c0a682f705f6061414d8b970b6e1dc4140827b020a1ddc3bc8217129916de154826905060a1c13e87a70f5206fe10b85b7044d05360d3816702f6044402580470092030c04b801b003a011400b8775129a253c4a5814d0526065c5cc8095037e06145ca877d0ef60c7418f82b9057e1e043bb84e90f0a133c4ad4b99812e2e9c5cc477582ce05ec088804b008e01240618097003a011400b8ba5012a02340378ba105ea2ea4083810504620fd41f68a13144e28a4149842d173a1dec2b482e1013e1dd25d4c11102a52e860b3818502a62e825d2c097174a2e9e17a82f903ad2e960c281530ee22e8e10581c0973306145cd82bb173106fe17c8111029a05ec5ce87710ef60b7c17081af037d2e86083877d173f0c741ae4b9d812e061a5cdc29b030a2e660a9877a972f1eac143877a972b0a6c0c2814d0ef52e4e0b28b8d03912e4616f829a971f0c1400a477582a61dd22c0c3030b012d7e5af8592971b168c5c5c6390b7d2e2623e8a4a970f292c5c2c47d14892e0e1b28b3b967607225c0c3b916ff0d9c5bec6010c2d2dee0b285290b4a2de6313865496ef0adc1254b75892211da5b9c54f0a0d2dc62a78491095515362ab845d0a992db62ab854c8497156412546518cba16aa2c0c3eb079915a60b285a30ad2180c1b442918c2e08f63228650834f05ec02380490002078c0d3824516da08f414881c50b76158c2c08593015604841c9833d07f22dc21a5c00f0695188e33486228c1b19a43064b71942a2076182834a847b05ec11e424b85e617942b985ab02d908f6024804703c6069c125823d048a031c0ca801b003220725b7c5b90c6b193431a4b6d8092011c0bd81e3034e092c11e8245018e065400d8019056620760b685ab0ae6179440e82f28b6f176c2ba85ad02d9069e00081a7023e16dc2cac6390b2917ee31385fa96872d0c1b44b6b8ada072a2b2c56500052da60f181ca96cf2d042d04b4b80da2d2a2b8c5710b8515b62e0856b800615b42b54b6586d22cec0e54b638c9e16025b0c40d027517e62fc8b5f8c9e1852300c6450c012d76183802d07160cc25adc5ef0c252d660b4816296af08745a783b88c37189c30d4b558c7218625a9c0e100292d461dd821f169f186c31385d4969b193c2e74b4b805a005207ec169003e03f25a4c247043d2d1e31c85d2968b0d9c5a1c0030c022d063228564967f01b405e4b3d966a0c5a59dc5c11673189c3024b3786fa0d9a59ac5ff0bdf19342f74b3380da035405e4b3182d20212597c06d00292cb632785f88b7b19142de4b2b881a0f3a594c34506ad) (ReplayFast.packedGroup 6 0x2112603c31b07a20f325fdc01d00661592052c0a517f52f5e01b8bd697f7120c23e8a3897e30df418d46698aca2f6c300866897cb087c193cb470acd0c8e191801d0036253a191c849004620ea052c47d17e2029426281970612124423b8323145611ec193882187ca3012193c37d08fa039407189b71436255c124829300462d9c10f8b4d104207442ea8b4703ba1804458856b17b20d9401c885107262ccc483432397f60c8c193832117c92fee23e8c0501ca038c4db8a1b12ae0924149821f0baa2d1c59c8bd917f62142602c4c5086e0f32601c293043d2fce5f9808e9803092410f40a5814a2ffe23e8a4e97fb105c1a44bfb86aa0d1c1c9836500520de419545d3852607242e9821c84cf0d541a4426584ce0bdc1324bf985262d225fbc02312992fd6047820317e70b1c0eb4bf1890a2fa25f7c00306352fb6011856e97d7038c1f383cc97d311f45044be788f20fa41984be587c60caa5f1c5c10bea2ce418b86698cd20d9227bc4f707992f861f483cb09ef001c19840a589ee02925efc5ef062d2f761db86170c2618042f783650cd20c4a5edc003062d2f66019801b0acd2f5e018890096fb0da45be83b897ab12443254bd3885a2e5a5e8cb7d06d116162c285c0979f18641db4bcd86620f441dc457f8afe17da5e5c81d06922f261c9834d178f2cf41b24bc588060492307c39302f203022f4c39b0c1e17a25e1c4270775000e2f78002814b12140524bc1803e15aa5dfc1e3038d2ef628584d2977700c42b74bb9806215aa5dbc56b0baa086a5dac56f0c0e0d925d9c01b0add2ec613d8262975f089410d46478c8e192429f4bad89a62eae31685cc97530e3c1984ba7803615aa3b7c37d0edd2e9641f801d135d2e8e10984b88c770df41ec863a974308dc0d74b9d8c660da45cdc3f9072620725ccc42d068e0d241c983f9172f0da45be8632972b0df45c5c42d16f32dfc31944f788fa13dc50d4b77872618041b44aa9806615aa411c1f1035520862f88565062e00e41a689070f170e8c1a344f789ee1e0e21686330526185c5a885bd0ee708dc3b8c1cb03ba06ba334c34d07260d1a327c4bd0a8a14da1bdc3d906f5193601880c5003215942bd808289ef11f424184f714360fe451c881d072618e2325c303097a1e0a31dc023063518460e883810941117e30d83b6814b11f40528a7486f7008c1db823b96b60c6a052c47d09062aa431d882310420a4c216863316a2185c121823b012a16f4300816502c607240e5836906ce0acc0e7845f014a0dec2f58611073519161c083648c7f12bc25a849e8c7711f42418a8907f213dc40e839314ea18e6216829306d218de10f85d70c0d18ce21683ba8c4f0fd423c87708b3b15642ce42df83221e2a157c2af05bd032613d80c88bdb06445bb410f8ab2043a2f0c1910ee514562ad851482db06440b6454b8aae152a065c195019503360ca80cc8a27156c28940d3832a034a0a0c1930281050e0c98142828b064c0a2453f8ab214fa2a1c5590a85172e2f685ca8b6717b42d9456f8bc215ba2ebc5e10bad169e2f085a68aff17842bf45a58c4e16922cbc6270b2d164631385908afb189c2be460f8c76183a304c63b0c11172631d85c88c43192c31046258cd218922d1c6390b45163e31c858e8c5f191431b457b8c8a15ea2bcc64f0af118b6326863e88c718cc23145e98c5e118a2f3c62d08c50bce2f482f28abf179c17940038abe000a2b7c56f000515862b0800296970c0c5a540d1832a03420c0c18f030118f6183863c819f0654067477186061dc22c5c3090b150cb6181832c86e70c1c1b9432b86060caa198c30306610f2e18483ca87930c241e443c786120f1a194c30306510d261828348868f0c141a343cd86120f321e7c309079d0dbe183836e86ef0c1c1bb41ab832e06aa1b8c30706e10dd61838374835b065c0d64b67843e174c0e445e38bc60bca2f5c2f30bda17aa5a6c21f0396174e5c585d296830e8c40e4b2b80da0354048480f81aa02e22e3c6690b8d201611b821e8f5b00a41ad46058a562de430245678ace000a2c2c6270b09194e31c86528bcb10c41b445c38a560a441dd45938b8614ac2f086568b070564402454182f600e405580031682160a25bc55d096d043e15b85408213043c003810885630ac42ac81f9093a164c2f287ac8f630644159807702d91eb62ac84cf0a851eae0018b6702bd18f603783708c6300bc00a458d8c7a18c42c640cf84020ec4067478b8ee61e2c2a147a7860a00a41aa832c8f17198c2d8c6310b611e1625d84768bcb19242f2478388f211da3c0c30501ca12fc595477f8532072232dc0270029167615b853f0cb6144a2cdc1930b351626325859c828f064c0a380d30b3a192c2c445dd8cd217723bec071002904ae09581528ee70adc0b6458b81c60f2a2bbc5770b1516d633485b48ee300bc198459b828e166c0b6465d8292038409b45ab885618aa16fc19105bd166e2d5865d0b351dbe00e83168ccf01bc00a465b8c8e192632e865a8beb189c2fa462b852a2d42314c3bb0c33000c30c86390acd187e14c860b82f61f822edc431101d1766206881c8b8b10ac1dc45b7852a08722cfc2e30315164e16a826b05e515d62318b6d09ae18a2064c2e7019115ce17d82f70535158e25e84768a5b0c0c21f844106610cbe2608b74854f)) (q (ReplayFast.packedGroup 6 0x2f840348287040a07c40dc4d7988fe21425fac0d5000e002c5fa8b2a988f311c2f84d73801635ca646c4650a9e32345b84d77871611ea6bac465188611ea6b9c0d51ae32ccc05d8d6f85da062263ec3d9001611941bb8373084e0de463e4c17982e17c26b6c20d03ad35ae63c854f1ad3136429a4943811a113c048493f927e11f44a14d6796ee20726b2c1491ac730b40994c1198220c626b0c40d0691357e1be86689abb11041b94d5b8582075a6acc2850a39355e14181529aab0df45ed4d53808215aa6a8c283020d353e29e85289a9b05c40834d4b81c608ca6a4c4671a612d3e5a783b69a8f0a4c2eb856f023a087a6a2c29300820c9c10e4d4380de33a41b98427072617e61dd85f906852ec615f8b90901b12a40d78bb103551e8e17a82fd05f6098c0e081ac8f431e843d1878f02b61f323d1c15d0f451e863d0880d02b21f1a127c24f035d31fe149821c98ab315410e425384a631fc0d64d4197220a6c17081ae9a7f11940f781af05d612ca3e5c54f0a651e1e0da81ac822b04543e581130f0d1dde13e8150822b046c08a87769a7b05c40864d3b920e34e623e890c9a6f081c06e4d358526072a699c06f1a0d2eae5d584d49a2710b46894d318a9e140a697c42d06cd34b61be863b06820dea695ccf3120134a6233825d0a9e06b463685029a4f008c692c61d0bee0edc19c83189a4710fc22383749a4315bc30e86329a3f10b41b449159a3e121423e89149a3f246c240893c998b0e4c5e1837698eb331463a4d1d9a1e207268dc913090224c268cc8fb0902241a68bc40b07952d162168b449a2b12044904d1385262d5a688c21f0a5608dc2a485069a1f12a42834d0d852e10bc5ab4d0b861611ea684c42719fd341e1ce8d0586e6340e22083769a030e7466d4cff86f20dd267ec6190771031e2ab80c6985f0c1c617441d80de33821d4c3a908390b7e15b82de98b7038432d4be1804a316a0dec47917c106ee0de82ff037509de2128276997701c465d4c5381ca314a1b8c06f06e131ae13e8c6a98eb125463a4b7389822dca63cc4c118f133ee178855499f30a2c28e4cf78516054267ac01d06a60c62679c47f120d33c617c82ff04bd33be0f481ae8bbb09740d7459985fe0bf41174145828a09442ee859899db10441a44ceb898a11da3d1c1570f4533a6037837499cf153c29c4c5d8986102c1e747e3874232fa244c4890fc5191e2308c5c8a2b191c28a4ce589f2146a671c54f190533861c5802d0a5a0dd266fc02301ee0c6a66ec4410c9d336e1a3881d069a0fe46514cd983b6251266bccd712b60f645174cd787ae0f6c4a7446382f6242220ec41d08b2118a66ac25d1909334e160822e99a300040bd811e8b0b16140e5424b996210bc1254ccf812a0592666c0290655332e0e88381167533263038368998f076436a4ba9805a2ea21b8c38b06e133162628c6499870f641dc4cc18816207265fc49306ed32f60128b2e85230ee4148852899770e7c05d4cb9897212ba65bc2b70a7d315662a85d4843303b410c4cb5872602ea659c28104f206b2658c42f0775076e0bd88f083b3076417e81da995f00f41cb8bb4896f08041d884b6995b0c1418383a499570c0c182835699530c24182841284ef09dc2894ca7861e0eda652c42f0771328e1db8b5b96b60c62650c071073e0dca258c81d095e12c424884fe993f0d741a34c9d892a0aa264dc49319330e841b9425984b206ba64bc3ff076d325613e81ac99270d741a44c9185e2062a647c4ab191b12cc645c20909712df62158b7c991314f42934c878b4e181a642c1f1035d320e28e850299030af40464c7f850e04ca02ac13f00a92e5e2158b9698fb0c6c5ad83b898f70de40474c798a9e140263bc4ad174606aa63ac43b06e931ce1be836498e309fc28e4c6f81ca103c26183ca98db0a2428e4c6b824e054205fc0bf026304c4174818889ff0bac27f855498d3085406f4c6788222072632c441088e0f32631c093011e083406e42a3892601bc1c68372854300e45b1840301562e6c092423585420bd41514233846a0bec1194c61884e0e4c1bb4c5f8bae08720e3c1d1038d317616e854a8f770e4c5e947b590061e740ab87b48f671e343dd815b0f65316e06a8066900b07744024c59847a16f40e4849d0a51315e14c81ca98ab17d418c4c53881a0f3a2c0c0e30b013146218829916c92cae0128b2a989f10b41dc4c4d869a0c6259dcb3b06cd312e235846916a53126217862a988f18bc24f4c4580e203022c2c5850155310e037838b06e531060dc8068987f2ce41b34c3d862e30ee2f785b898730c5c5ad83b6986f065c15445938b26072a096c12d031130d621583ba98670c2c191436387260d8a618c0b7185930be0c4818b01c21df2616c2ed031530ae031828702a930a606080bb184f081c06f464983ba2e82153c2ab0a7e19241534c2586fa0c6c1b383d1084e0f32611c56d039130860ee823716992e9e0198ba6983f00843344c1d807219a260dc3930bb105862b385a302c130660c480c08437091c10d4c1387ae25ba5eecc130be218041b2839317ba20725d9c03517651dbe1a9876e982f18041b3463b8046000c31d4c15884e0ee2609c313069a0d245eec3f917b9020e0e8808298230edc607c34d07f20d22606c3790661201640281ae98170a4c5a64c09803a) (q (ReplayFast.packedGroup 6 0x5ec01c8293182a15842b2834f076a333a6a1c48114050d3e01c846500160d3c6a14c2f8022001c00581f1074234fc61780c09c1338245224e0b84720aba704c0a91472381e2328e058016341a701c0390add340e650839f1a05366e23f8d9a966f10b459b4e01943203944d64dff939e039455b4dfb88fa2be26f9c3db077136a610a821300d102a60548dba9b2f0df46e64cc9872e3694664499988fe2b32054cdf30152365c4cc8dff1be2120c23f8a4f1bb229741498225043a174411e8dfb14be10c46d44dff933211e423f8a5a9bf711e421b8dfa9bfb28a407289ae9bf7153c23384650a7214cc15f829b17220bdc28e8d489bf30de45954df789b235226cbc0a9133211e46cb8df108fe296c2fc8df587b608946894d9781520ffc6cb8df0933326645cf4df388fe29626f8c47f148925264a480e501c2260a4a4c9e301c625224a3c94701ca03844b44947938a038c4a34def88fe271a6f6c633067a0da26d1c47f1b45183e0ee860e9bd70e4c0604de987fe18ca0aec12502ba087a4ccc47f1331349e0118d269333266452c4d978f0635fa4ccc47f133134b652180e5136526664cc8d97015229146968de7949e03944db49999b2e02a46f3899906fa37346ee4de7852602a45228dd906fa10b45c58ccb06ce0cf430186390b462d1c6f1c163043a09ac1574d9788fe378c01180410ade181c5e281d1022202a4522837d18e62f6c65783931162365c6b989069bc711fc6f145c78b8e079a6f2c2950395378e6ec83ff08fe02a45ca8a449bc3046c0b24ddf884e0f1a4f7cbf5166526664cc80e113dd37766ee80e301c226d26eec94501ca25526edc47f1bb3255c0718a4e9baf25640718a509bab256407089b89ba7294407289b89ba318841ef4dcf92a603844d94dcd885a2dfe5bf8c4f87ae313a6e4c47f1529371601088ac866f254c0718a42815336ec19b80e3015237246e28d81003e36ca6e5cdb91151372619b80e50082360a6e3ca2d08f22982651c02119453716054847f0ad622c42e08dc314b10cde19b8c5e9b870a4c6e0c1d10391367e0bd8d9e9b7f294c23c8a288aff15fc0424337866e36ea6dec9af08f226ea6ddc47f143536e600f894e9b6f11fc4ea4db587b2349e19d8d269947008c44543379b6a328c00f847f0bf211fc52c81d11afe0a4c5b381c9046e16ec2e08c85165a186c19b89069947328c6da80a9001611fc52c81d103b236dc07485f9178b354c1498bc49b6f11fc2328a2b12ae11e41198a5b044a0f6c69187fc994736d4010847f194636dc07089b708ca002c1ff80410c52158421383770726010423f8d7f0742350c4834ca3982a0cee1a0833b194536de1ec89569b6b02a46d9c47f116136c66d88021003e261a6d8c8d50046225244cc8990042007c4c6489991b6008c44c4daf83e231da6c4c0db00c9269e1ec83d7134d268e1ec83d7134533162a78c76982b11940058bef0ade0de430e8c1506e9326608880e6866f00f423283ff1a860cdc66240a988ca32646c480a918bd33fe0b285a50ba931fe1128c7e98ab0f7462a4cdf846e3212312c465001605940af842719fe337a219c625086536b60ee83930a8136ae23f896a9b3f10140924d778046252a6bac13d023d34ae011895a98ab089462a4c9981520ccc6ba8d2b19320e841bc847f149e28ac07280e3136e35cc02083231b2e2f6a590c483164135d60548d7501c6317a6bac47f1afe255c5158a1b0526008c19c85c10baa329e40281ca98bf11fc5274bc58b8207225dfc5c1177d2aae1498c5e867300f42b540a988fe02a42328aab067211e41c58ce9084e296c1ed8a1b16af0a4c1128b5686730ce45cfc47f14552bfe1498abe955711fc0708956815302a40748b9e815311fc05449f7835e09ec0d540a981520ccc1c68c98884708446c843af978a173a0a3c297049502a64fb84c7090e35d46bb8393136e11946748427007a01d41ff83bb0c2a2cb45b18403068605ec6538d9f015602a4092812114ea011c1d781fb0472108c0a349f795fe0f4401e84871b5627dc1ff8c970c2a35d455583931a8705ec6cf4aff9b5627dc01e8339000e0ffc2328aff1aee350a6d5c33908f228aa6d4c2951a9d365606a808c86730ccc6ca8465071a33a419c8023084e330c30e8da5807a15ba19cc3391b49369e4a680e11359369623f85f992ae03844db4339801611941c68373072633a421383331b2a0ffc01e83390bf1368e4d180e113ed368614981c8994f0ffc6534d8f88fe29d2653c03d0c5130860d68c21035531866c7895a869f3184314433986720cdc1a7803d1afe255c07089b702f6367c30a8ca70ac1367e5b184031b3d33160058cc50685349e2b78d269b3f02ac32481249b3b11946474d999b3227d26cdc9d501c225da4b6c96d01c227226ccc0e1134125e64bc80e113ad3656695800b08ca0e841bb84271b29365e1a8834f10a13656241847f1afe286c52e8cd5190a32344db823714be364e1ff862a9b2306ac0d7827b0381326664c8d2a9b1f03844dd4d8d822e2d426a1c32b069a350a6c5c25d035932660058465193136261c5843519d1361e2eb86569b0b01041ff8d2099fb10b467e4d7b800e002c06a8d7b0172062417a82f903ae250a6bdc0d5000e0d5c6bd4d8388fe26da6c0c47f12ad35fe243847f141135f61ff8bd29af7) (ReplayFast.packedGroup 6 0x119c208850497bf002c68389b296ef2f7c6f38ddf02ee001c0058b770042389c2168c4f0c2e18742fc80950b7a18042eb8e3b18960da4240847d0726207463383f90f0625c271dc42d000e002c1498dd506ce072c6d08163043e0de40d081cd02ce024c44e4b7797be377c713842d189e0f5c30b8b7719b5389e6f381771bb9386e4b68dd5852610b43c183f9103a0e4c31c864916c92f7e6f38ddf02ee37541be8ddd17be34bc01086030b462d1c5aa863307f220741c98e07885a0a4c6f186389bcf381c0bb8de71ba5381e6ef802307b2336c1c98e329bcf008c6ef837d1796381c07284111bce0f645ca4de782ee389c6f34e079bbe008c1be8bcb01d205dc4db80e70816378623e89bc9a03008c1ec8d009bbf381c6ef4b698ada2da26efc1771b9e05dc6968c1d0ae2175c5f88a051af70a4c6534d5f84ba104467681ad185604e26a3c03b0add307601183d91821300e1228bb697e312045224625804222ba151c481132105de31282a302ee12046ec4b8383c605ec5b482a10b75200e149879d848a2f92312c1770c4a0914011803f0ad61754601462582ee176e2408a1a8723120452741db83c615020bbc0a917e2038c0bb81db12a10c4e00e8d4683b705dc1518dd702ee2fc4071894d05261894151846706fa357c41d8dd907220084445847d12ba102c1a4881d069a0e4c1b28b830bfe07342f78de10626076c1e88ddf13dd0e460bb82a317e2038c3128dd906fa2f2c205847d12b905de05485db1476176c0548bf1142a189450180231c0a2404149835f01c60444185837d1472351c4258d7b072222ac0ec816903a21e7440182bd02ed176e2ed8a0b0bb6008c60e8e050262242260eca1d0bb7008c3128bf102220df45e583c3081630744ff8a0f04ca0a4c12480a5046a176c5084c1d97e21894011837d1796102c60e81311a75351e1a9803317b5189631280a91a8e23ec5018e1b1409351e71d81110152381c6a389009c7702a451a8131120518963128bf09c6b08dc5f24e0582f600e4639c5670b2a15ac2ea85c10526072c3d581dd035e08dc10c811e8c4b00e423384650c4a31cc0118e030ad615942fb85d5012a381450b817b052630040b28a4b084e102c1a483c7069a0f4418c4e0588ca38143124c7381c6002c68389528c4b00e407180a9146a254450a829302f6008c701856b0aca17dc2ea80950c4a08725f8c2a317e231cc71a8a069c73323420b4e35854638d471bc0bf1209357e00e80331abd38d601c82a30222293c0bd8a190526025c1af84651c6a07740f481cb0b0a12e42e083930956169423e816514aa10c42a782269c6b0d7c23281af035631dc13d8c9105d6098c2a78a57087a08d421887e098e72fc41518c729c5b05ec14985849c4f11f452a4c7388ca002c6838a4297e30a8c0548a36966b31cc59a8bf09c43102c5a04de1800e002c06a89429a6b077469a4d47801607c41d08d3f1831321e1ce881c961f12045874c17807215aa5fac94b0902255a589c48114712a2e14989ef86ce321c0b2482799fe087a231c18901710f4e60b831a8547209c71083d3003a008471382a3001622cc50e8853085a0a4c18e8bdd02f2118c1bc80d517ea02e2413ce2107a6389c1518311085a0d9c5c5860307f2168c40e8393143a10b46f048258902282a1fdcbd1189d0f4e71382a31c5a0f4c717856f006600fc5ef837906fe0fec1d18131118627bc43143fb8ade00fc49183fb122d17a62b7861d0c0e2e721e9ce27054602a4562842d07a633f41dc803f0c3a2a2c1fdcd470f050f4e71380a9054610b45628825104e38b41e98b1309022a2c3c183fb1a8e181c1b48367074e17a2719c42d17a2330a716ce2d1c4e00e4718c56f1c5f1874303842d173938b615180a91c4e00e42b28095158a10b4715c17b05260592713c2a31c4e291a714c22102ce0ed4084813d0241389e7038e209c4b10e43274e2185462c560548a3a951b2a342408b14961712045854d098c3a2fbc6848cc2977f15ac5df4c47988e0c6a70dc4650016340a5cac37d17b90a8e05482a3142a388470d8b951c4535ae1d18d72972b0a8c5ca80bf11f92e56151837d1a5e180c2d1842d02f60594185847b0532288c147846708ca2e5405283f91ad62882711c48113fd38861518e211c0e285a710c2a31c3f02a450a4e1d81aa023a70dc2a31435386601c8bda8b930fe45a044238b9216ba05fcb41074607c4642882300c2108c05f406196820e8c0f88c85104602fc030834685470a8c1be842d1a5e180c2d18b4716aa18cc1498e169bc30a4c6f086389c2f059408d821e9c2b168c0b24bdf9a5e2e642ff834d17bd384e17381f49c2305ec18e4e0f8bea186c667cccf063538362b78c118c3a17dc6084e0b87422402704cd431471117e1fc845e999f34241dc42a39c120a8c1a78293015228d41d9846508fa292c0988903007205ec3f28c771922153c617c43d149a08d421787e08fcb07740f48585039612e41c985c1103a2dc430d83f919622932244c17b00720a4c2b587ab0b8217546d0821f043a0744705434f89022812098c00b168207c464283a302620302151ce0908ca38140548d4301520a4c1d9811101ce30bc480803902f60d3c01088ab0152039c617890108fa28fc1518465072616140c381dd18ee06bc251854f09f608d424487e4869f)))) (q (q (ReplayFast.packedGroup 6 0x87c4fac5d71c5d268e24989a28f3b00fc3ce4803807e200a4f9c5d50b8235ea4d1c251134604bc52349a9830e182a4d1c42d0bd210b471785a70bae0a4c5f149a180662fec2b38629133b02545a38e1687f710b41fd496d9baa282a431cdd510c5177e21585e887f700cc3148bfb07f2359a148c29517c909461fd80231bba177c63383fb12da00440bb801308ee130425d8021004609440708291073a0c2c1fb843d052e10bc24089a31555177e1fd8021004600440bb801312da11dc26084bb04a20b5e24089b6852300440bb801308ee1304696425189d631841eb8d2d052e10bc6868ca5063a088c30b861d012a175c0b1821f05ae09442ef85b10bc20a424b6c3fb004604bc4b6899d01c212044d0499d825e12044fa496d825e25b46338d5f07260e7454b496d87f6008c09789f312d911b6215829516c90fee0978a5116b633b41a68c67072605dc009801107f611dc26084bb073a038418583f7087a11b4217899d07b2330c6868617044a18042f28a48933b10bc14b89a9133a0f5c555c235102526a64a38c6088db11b47198b1f044a2aac60e446d933e251c4d443fb89260fec5ad8e3f18ce1044070812f08da0e4c25383a30a0e08dc5ef8e33163a2a844994bdf8c72266a5adc3fb01ce120409780e91b312a8601d829516d1251e1eb8b5b189d0fee71f8177002600445ef8e4f01c2319c6768393069a2a8423b84bb07f62a9c4a38c5515450fee1c9839d07f525ce2168a9c87f70fec1ec8e33153a2a644b7c2251a190fee4b9896712de10bc1fd4aa1825e2a840978493152f25b47198a969c9f2f7c09789c897bf357c4da8d5f13e62f7c6af8e4d9baa26ca4f9c12f092627cc0978dd513e12f7e1af8bde9c9708346ad4d5f81c2357a724c25d01cd391e14b8c011c8b00e41934e41885e0a64658811902c938f61cf881c994f00e40bd8ca70acd27364e680e112e5385621782971c1b00e40bd8e150acd381e4a580e11355378e4bd80e113b5337e010856a825f2b5c0974ca78b2a04925a7c95d01c226f258dc29510b125ae2258c6290e325ac07089c6906f141c253881c8fcb20dc438817b065e0c7421788728bff10045a78c0086c7124454e412f825e05dc00980110fca2c6c6d38dcf06fa365c59b8b9918c217fc301834d0bde168c5a3831700420d8c14b8d2d0ac712442b14363885a378c1b14b1b825e008c1ec83d3163604bc5028a17183a0a4c2b885d7194d1f960bb812f1c1a1f941be811116360ecc0098011085a365c59b8b990bfe180c1a685ef0b462d1c5aa83170c6600841fc8401103a0e4c5a08cdf087a061c7038dd5144623f411a861e9c0f381c4ff4e35941e12ec50647e582222c6c09783b302ee004c0088a17140a04c44818293007205ec522847d14960cbc3f28235149a10f40d7842f04b606143f04e0d825e0f645ca80231c0a0e8c4818e031839381601183d919b525f64ee80e112f9377e1c98c669a6b0e8c49b4d2d937e03844af4b1b95ae2c6c69684810bf10d8e10f8b510baa0fe459c8363103934b62ed812f02ee004c008824517e2365c59b8603090212145a3821f052e297c66fc491065e11dc25e8a6696372b5c09783d900460f4c66d83a31bbe240a58ace0312050f16218836683b703dc10e412f825e293c0ed812f1bb1076e0bb81db002600441e241db81ca04bc0ed89d5162a076c011812f159a2c6c1be8669090a00e453a813112412c5671e81db83b6039409789b683b7008c09781db16292c6e58d837d0cd200e401f893d02622ab258ac12f148a29741be84850cd2282401c8131120d076e011817700260044261840b162a11dc40e8393074624c470281db1c692f8e0b28117043d04be5f1812f02ee004c0088ddd14321204503847d15ae295419b8131065e0df44828a5702f610c414b89ee97c72b5c07280e3025e05dc0098011129a254c240894b08fa2574098840b065e336440e895f072610c414b856880ab00cc02a44b1874607c42588c849797337c10f4b1989d2138c142851a825f04bc56bc00b1a0d04be0978d2d08fa2b2c58a8ad6825f34b407480e70046120423e8b1906fa2c545e58be3154a04bc69a81ae96332a4c58c8d5f9abe17747068c2c9a0f124c6834d2d9c8234b471e8e4388fa288271ecb15142d0f161e28e3c9a5b34b4720c49302ee004c0088477078b0f146434e3d892611da696c0e51a5a378423e8023090238f4507837d017e19a401c890c97970df45e54c55852e3152696cb151a5a2c540118e3c9c7f00440bb8013065d38d65a084a71226141c14980391c6938f62408a05017e38144814b1586fa2c525bbc53b16ed33ae24a8cea96ef08842744b15804603a45e5845f8822102c073417788be02a40bb80e116ee254222fc0a908be2ddc50a445f88be2ddc0548a3888bf117c5bb8b1498fb089451e445f82ee38f40728e3f07b2008c22f8c7c982b17345dec62d1779117e0548b7708ce0a4c60a83a1120200ec501847d147e09742ee81dd0952072c283845f0b8138fe0548b77146d38f60bb80e516ee02a471dc023146e28d41ec83d3885a0df41e9417796ee05dc05489b09c4f38cc5674e0d98ce357c05b85dc9bcf10445a04bbf80762efa5bbcb7702ee369c0bb8b771c020f640118cdb0726379c7198a169bcf05dc5bb8d011c01377e01d8e0c9897) (q (ReplayFast.packedGroup 6 0x341a470cab31c2a2462438c3971af921b62418a4a86830d04508480f9c1a1eac714821c8efb077411b8c0a8cd70fe4690465b80de341a315c803153917fe182865a8bf700fc60144bb8c3a17dc66744238cce22aa1a5c39d07720edc21383f9069632fa1a0c297194a0d0430e85d7043e091447d43af82f609144134341852e10bc708423b843a361c29441ed832e0666183877c826301c4681411382260d040f68131061e008c1ec83d315362b02089c113153606640f6823b022704c40f68113092a00440098177055205f211dc1770022004c089849504750d061a08a9b03da06644bc4341826207b4562423b8552120c6f141ed861e2a6c0f6830f02620ecc71d8a3a83db0c3c54d81310476280c0898495061e0f6401181ed13e508ee0988113092a0c3c005823b10da382a187c11309220c3c2418199022605dc009801105522d3a187c131033209064d880e112a10666089849103320c3c1eb8241022605dc0098011090611fc23b84bd164d0cee1d78c00861f090423f830f14350c6e2418a20861f090464b861b13e6090418781990906121c53c430f8482325c23f861d0bae044c0bb801300220a4c600821f048a0aa455642418022004c0bb811305520904098817c8483044c098817704820f5c2b18a3c848304c40cc8a3f052617fa0f6c00b1c1d0666089817700260044154417f84b607b40d74113833205fc0898241153625f2120c19902fe044c120802308fe251a14fc3fd14d50906120819902fe044c4f9856b06760f646964241833205fc08984871b6a27320bfc113144609040bf819907fe044c00589f30f0617ec30d8c9707760c3c213829f072632fc52642418332044c243823988fe2aba0bfc199022611fc56f81990082044c23f825102fe200c5574199822604c4520417f890e29ea089c113033205fc11c80231b4d08e621783411b3605fe1d9811107fe010407380e9090605fa0ccc1130472066412083d911c10906470842f09060c6c0bb8013002209044f9831116720d9c5a78dcf09261e1218dc8e107ae368a0ccc1990225090612089f28473044c217819904720c6c011834187b2330c54b861c863711fc43842418c3615ac1a08cb08473121c0894199852e10bc1d9811107fe010407383bb0c5618a407486170472090401080950b7a08f40b181cb0efe14a40fc85ec822704c40898a1482fb2b1c23e8ac2822704c414c831b0976066433589f302fa26c40708113132a11f44c8417d885e186c65885a502ca058c720817b02fa046c66f8b4d16ce07e415981e7084605b2335c42f026227cc30d83b907ae28f225dc13105320c6c546880f01c225943358113885e04c40bb8013002212ec4c984770926263c59b837d0c0627ec089480f82620a644d8842f0262002c5018803048a008400e8b4d043e07740f185d50b4a0594455884b120205e44074a8d82622a341eb8ca50c2e18742de85d70396087c0d08a0293f70f44328466b890a2652328cb470ca608745bb8528863710bc09880070016008c1ec8cc30c2e184c2f789fb063505fe21782991962092c2e186170c3a05f40bf80950b7a15bc5b681630392008433582b30ca205b254dc3d91a4d2a5e19d856e93f70de42de809505322d640b181c918b2059c0e6809311b9268e2178b0c82630ecc098493188fa24c24d0c21101b904c609780ff134626841af842d026127c62ed89fe8c3f11f450d413181fe04bc56d811101fe04bc0bb80130022120423e8a7715c204c4197892315c608d421e81870c3d26a60ee8c56934b11f456649a181fe26824d1c00b1a0e2b3a4d0c12f12f238141c9839d1c4d266e6c3852a90272ffc52a40ff81fe204c5ff40ff902603fc52a494793f603844d2491784f60982409c813090a204c07f887389022972437c01d10ad158e00980110ac5045e08b814690cb21cc03089369027204c0978a0b01fe002c68381311baa0a4c52588651205204e4098d0101fe21bc474cbe9141d238665288c58c3627ca409cad7025e386c40948bf8a6614dc43dc2e5053521b61ec8023001600ec6a38d0884770f64011837306ee0de4213823a90cb09242008c01007205ec1d742a182f60a8211dc23b1985218e019813f0245217e23e8a9a902727c4070899a8fcb10b4149863917362d423c4c01d15510fee0bd816484a315ac4f940ff81fe04bc5284113885a2e0207fc00b1a0e0fec00e8021002205dc009886308ee130411a82930976094408880e7087a044c3c483d701fe1f944098a05048a2e0c68d4813822235ac45f848111c11f964f98a4d0c3632923c4ca49052604442168dd50f1235ac0c387e102f6242a3c4c8e909022312089c01102ee004c23b84c1046a0a4c25d84eb10aa0f5c3f280ff10be120443640ff87ae10b4627831d1026187407f85d70f12044c10f47e58526004c00881311baa1f921fdc01102ee004c431847709761304128800b1a0e0fec4328a4907ae336c60883a316292196149879d02222e647188dd5069a00e44a389191ad62d0446283f906fe2e2a1fdc3fb109a0a4c4d0842f14990fee149879d17320fec6ea834d128e2192431c9a3003a008443182510016341c248843d092208d4097886f148e0a4c2168a970222230c6b589a9122d21be0978dd5148d218e128812f0016341c248886f10f6218c14b8a97848a) (ReplayFast.packedGroup 6 0x13841f984c70892112c0cb822f04d20a041418279033a1acc35886970d061a7c2ac82b50a8607f40c9865f0cca17ac0248277049a090c53b419d87e608bc13c8281154616641f284e1098e11c42248447001200342258093087e348c1e882210566067454d807f0e621cd428a86c7091a1a320cec1970e6e1b3438b807f033a230a551c3f30b3211242238aa30e6e126c25c87609547111c1f98599093a1264346c4b90e65145611782f704d20a0c34684250a2a147c292829d0e352a76359849d0d492a6e47188e51a26232a54cc475001211ac1f78331089a138a54bc20101a1108e071802f07d6108a4b3c00f12cd2a56038806f11092a3600880a908ed016e12e8411060a065c1a481ad002a016c6494a8981c2052409a45938532164a0d9c1b3036a0c02541c4c10922339a4fdc4bf07d2108a4e6c2810f95268e1cb8b96933f10fc1e544df89be33e428e8257026d267612e81ad132b141414484df0a39264e2158b788fc701c43f1499186aa35821a5c30308f20d2a0ccc02903310d961cb8364835311942a78d49035212b2192c0070649263e14c83fa92fb10c4706497380e2326a0b0c03902f605821b1c56f06c501f603e856a92e316945ac44d989b214724b7c01f0ace168c5ac496986f230fa4b3c00d16e90c9e1938bae864b0c941e649478af2158249bc3791675134626084d0922f186c59c8b9c92270fc45d448e185d204dc0c34883826e0622345c68b13462c22345c42d08622c42344c6890d16005235ec6bb0d7a0052432c2e9122d217e1f2853a825709f4095480f864e2fe23f2c3db12dd09660f782588f970414225810a8ee71dcc216842f15e11dce57d843115d9089e113866d886210bc52146438c862a9c2188a928c8710bc4b9462b921605ec4dd45cb8b9629fc54183db12c5172e2e58c1312d1172e1ee83d9154517262e5866c8a83085406d453b897e0f3207dc13f003603ea284cc7918e22dca268c4910f9512ee14b865089130dfc1b3445b82e2114a211c33108820f32196c229088e0cb21b1c3d70975031e22d80c68697065c3c242df860e33aa154c3071939015600d8054837b34ac517415d8ab20b7a08ec0211b71046e25f81bc80b3016423f811d00b20ffc08d87831489047602c847f023a065c183811302ba005c01086671161057608e829300b2354c2e083ff008218a42b084030baa1dcc0ae411d80b211fc08dc059090e282202cc2a9023604746ea8293032e0c1402c801d00020444089884d1b8a291465e890302f611f45258187069612442a78c7703ba07a42c284b907262dc21a5c3b3185d0aa608d830500b2005c089811d032e005403781ed004204441d9887d116205ec1ce8c8709260fe40a388b91c720aa418ec47d116d0c461828b2e823b046c02c801d0042047418e831109022112188c0590236008408e831d0222196c1a78363062205ec1a588fa86c7016408d8021023a120418e434b81aa01b41d18d70863b282412287e50cb6291208ec8b10902229208dce09023a016400e8021146a22ac4258783062205e40bd811b120218e406a806d19690c46149842d13de0c4418e411d80b2008400b8113023a382219dc40104920cea08ec197060e108a08bc1e31699016602c8489023a375408b4119888614d208bcb87023a045c08c82930922153c63b81dd039617042b580391205046605f811c822f045c7018e15182230741a5899e822f08d41d9843d0222046449b8187022d046608e8235076610f4088817f0312045c18588651a6a011464f4117885e0a5c08b87e10232046c5f2411d823a0d8c407880310bd0d8e18281130b9200e47018e150ace18745a3862b11060a4c10f821d06c608dc2688b73065e0fe400483b70a8230744b344d18072159c5a3821f046e38342138e15153a130470186430a9e25f46a485331532142429d83d709a117262e4888311c2244a48cc2bb0535238628f83630a9e0e8c64745c98c56220c48985c9022d220e240880f90062a52244c11d00b228d208ec293085a04746908565133a159a08ec42d0912059404a85d10c2e087c08e8632891304646c6405980b2203c24483b3022234ec20b8e3c901f01640e2ca39026311f451f40598262071402c84899c06307460883d705261224407895880b3124c089830b02220164484839d1a660d1c43e834d0706074418b8c3b1b41150601c856108060f440bd880f0442085c470434b8526203a02cc1ed073e05fc1a3818906ba016465d41c589260d2c48c8293038a0f641eb8901101e12244c941c58ace2d1c149821f046e15942de856f0c3a04c45f783b9076e0de4213811b19d20dbc3d58393035e07742a081c500fe220a48cc039120124564a8802710950d2e098817f022201c40f883a1183104c60988803123225e41a584010492329c48a434b92f2246c70182930c3a0d2c1ec880f12e124664018131151211f454748e19aea042a1a0c481162d04c64c888030682263c2328131128d0d064018991060e246464e897909261e1447083d7068126464018a02931f11940988467131d203e01c8567168e16541e8817b101d263e1ce854f16e212cc10481f505ee0b9c1708c831ad235224bec54f0072159c5a3846708ca383410f8427046e37dc299497980e2341a08bc42f1892045c314494791f638545084919801a))) (q (ReplayFast.packedGroup 6 0x240088107050608c415c8475025614dc22085350a3e01ec0878cb703fe1b6426481950dc107fe24e872f09921cd40cac54f0a3104ae03d8195032608cc0048011020e0a0c11882b9054a0bf417a80e90092013c235812b0a5a2ea43ae86dd0e420e1433e80770f6207f42d888b90cc60a72095c07b032206540c9823300120044083828304620ae415282fd05ea03a4024804f001a04ac220875d0dba1c842ac81ff00ea02340b685b304ea06240c580b1029204a440e873d0e9a0d641d4872c83ff03a40cb83850cfa01dc0ff81570d8206240a48127036e1c4c36582cf04da17b21c2c0df0292062413ac1570d8104ae0c9823300120044083828304620ae4024804f001a024c095827505820744179c5a111710b06394849d0e350a7629e853f052a233213ac12b009e0124004819304660044083828304620bf436a86e3092e08ae25c86de81b71b5403c8383070219c406d8973144d04ae0278009001a024c03d819304660044083828304620ae417e822b0daa1b6436881fd00f219c406f805f0da60c34095422b809e0124004800d0126064c03d82330022041c141823105720bf417a819704561c6c38e807f11da235446588c3033a0f5c28c88e518de097c45082450e1108ae0fe807700fe083633b80df0292055c0c486be80f706540c9823300120044083828304620ae415282fd05ea0124027846b001a1a6435686b30d521a84220852d0ab2024c3528a9d00f6033e004846b0a5a10dc21c828111da23541eb88e480f71a940048011020e04ac06786a300f60a040fec8ef052e232a095cb07052e2aea03dc35f0d4a065c238812b0d2e07f41068695031e0b4c115814900be097c337869f075a01ec13683850c12157a115c695032e037c1ac866f197601ec0fa8885013a1a6a106c189031605246508358832b35640ca420b890e1a2a0cac011032608cc0048107050608c4024819504161ac435984c90d51082e0c980490572056c0cec7290e4e132438e41958022064c1198009020e0a0c11882b900920bd40ca819d02b607560068471084e0ddc1d0818b037f056435d419d88e211d421385370d661a842928a68832b0044213847108ea14dc1e682268093064c0088009058a114402482331aa208c2067c6a9061a1a92024c4750326004422183cd001211342a2804f058a114426384dd019e08bc0748107009211c40068375044d034e0ad86d080931b743ac87410e621ab4159841f00fe06440b685ad0b62012431083e1061a1cb40ca829d01a61c820cac55b059a0be409586cb03fa09d4179412b80c606fa069c197060207dc06982750d96018c0dd40d38ab6065c1798513059e13ac1308712819f0024006809308e20dd4235833108ea00441e682830456089c36e86910e821cc435680ef00fe223c44a837d1119022e03b80790da9013e045804f089a114438b408b8582064c008800904661dd417f82831a9a0752027c2c1032611d423584e3050a08bc0678427009e116c0ec404f9ab6022c0c885e703260b0423a846b09c60a1411780cf01d2131c270847105f207dc106820304160654095851b009e1d243b0855d0762067425684f90ea1013e2f085af0b6215dc3318cb70a3e149414e86c50e4a1c641d8804f01a5065634085e10b62198c65b851f0a4a0a7433a412b83261384160847508d6138c142822f01d2033c2f3808b040607641c681910022109c1e684c7025617842d886630cda32da095c46b03262ea426387490ec215741d8819d0ea22ca423884ae8117113c2f386af0d6615640c986a9058211d423584e3050a08bc0048011020e033c21380e9098e07646ad8ba901160be4101820b0cde1b3434d8697032a0ec40ce86ab02561a8c34d866f08ea065c238851b165213f427c86a7167e1a7c299809f03362472095c6970cde1abc0048197069a013c247806910c204ac0cd869e8bcf083c6ad40cf819e179c22784410d59179e1608475032611ac2718285045e07640b8868c819f0b0423a819308d6138c142822f01d2059c067875d08821c5a067c16709c217842d781d91ab615dc34682f9041a080c10784410cfa1bbc3aa80cf012e02740c586c089c301d40ec419d88aa0ed420d8dd10bcd064e341819d00ea07640c9419d833a112c22384e10e2f1a340ec46cd8a3e149414e86a0833b112c223819d0d1b0024006808f1c96024a0cec43f0d1a11c40068d2307a20672346c47500222fac42f82328d070fbc1f88232832711c40068d23088e13840c982810da9138622581930d32112422386d508e200240068093087e348c346823309c22a641f2868307060e040b489808d0722b437184970dbe1b7423a847106fa0d8446886d708561a0a346c44b0326112421f84470daa0024006809308e2348c1f983f1049a22b437184970dbe1b7423a847106fa0d8446b86d70a7a1a0e46d84a30a6509361c18381144d064e004800d0896111c049843f08e2348c1e8819304660fc41f3824d03a2065c45788a9115a22941be851597ba121c455424d801200340498221049a1a9454d8281945a0dfc523424d80120034049819d00fe1cc4528842d148d06761108a9a832711c42238009001a112c049843f1a460f4411083e51546064c15c864f049a067213bc75d02b61ca2126ca9b00fe090e1138730833b089c35641939546) (q (ReplayFast.packedGroup 6 0x22e10781d680f710c414c872080f30aec095405d82b61c02027cb9105361c34170819b0dd1012623a804900f60174238804f19ba0ae4220887b0a65013e06d829901b6033c02e844100f208d4027808b021e004423a8c650092064c235807b09c61a8403b86750e4201d40088009001a11c4218842f02d2056435e8c9119f60bc405780b109f213ec0c48377095e220c4cb814918d1043e35a875f02b61caa045c08b00ba110411a80db0a46148439040db80f2013c0e88a6481a70a4c511408b819e017422082350092022a027c0cf00ba110411a8049009e022e13b86b2809f017422082350326022c027871d02b61d02045c011019e0174220823508ea319435086ad05e60e34113404f80ba1104045804f01a6013c02e8441046a06fc39040d38a4a09d2027c08b001a0174220807908ea01240c9846b00f6138c14284c7009e03a4116815d0932036c29285230eaa034c3af40db801a0174220823508ea01240c9846b00f6138c14287210e4a148439580d399220bc41808c8b042a128c05e404f811601e411a84750092064c235807b09c60a142cc822f05ea0624088804f056a00440048197001a036c2d680d30b1201140db82990d121b14077842104e6050a06dc011001200340b6829901de1a22069c011001200342d6858905321a2407784210281013e06784750092064c235807b09c60a1411782f50316013c0aa80d308ea01240c9846b00f6138c142822f05ea022c008805d088208d463282990e4210c421781d511bd022e03c82b50022033c02e8441046a11d46328049032611ac03d84e3050a131c0278cb70cb2198c31185b102da03a4077822f05ea022c390869102ae0554360818b05e6034e004800d1b29022e0088009032e00340ad81590d121af467b812902221c7c22a83b5083610242438aa680f3017422080cf009e1a6436e8079046a034a03cc04900ba110423a807b08e2337429982b910f501760678049009e064c004846b001a0cc4229809300ba022c36a86e30d321b4408780790ce205c424b86df042a036a0b8c181087205c41498abb06fe2b3a0b8c38307020a4c55a410f809e012404586e3019e1a6415b805d0da21b54004800d012601ec26382f30a3e32dc33185b102da05c407484970b3208aa045c05d08d6013c0248009001a033c049819308a60cc404586b30e6e1ca403f8171020210e4179410191520df4456408b80ba040438d810f0116060653282951439022e087805d0202033c3528009001a013c04984990e6606040458677042a12e20c0c2f30e35043e02e81010e36033c35282210326012403d84c700120034027809308a6109c08782b50a3e32dc33185b10302126439981d102da03a42cc84b88303055c35f8c9102e2022c33b80af03861b9a0b8c29311950406235804f0092002400680cf0126064c2298331044212740b8843708720a044658293020105c603d84c7093a08840c98049019e0024006804f0126114c213805d021e152453282990d4201fc465899b0439043e23a84710a6a043c0bc8171093a29940c086b50e5601fc0fe4181893a148c350807f119633fc10e41718e361ce42918a6503a222e2087c10f0d4a1c6c0ab86be821f0ad424e85430cb2198c26b85b50b62043c35a86950d42148c323410f832e01fc0fe816d1196230c477871d0e561aec07a880308c20b74550818080bb08d415c804f0092064c067845300f6131c28f853105360b8c02e86e30d321b9435b8cb70cb2135c323405d857201240c980cf08a60a6c17082f9059a2e4421c851f0012004423a846b00f6138c142822f020e013c0068093066205c40e882810d4a1cdc38586e703220acc087808b0ab207e433286770bd6037c136805d0d8d05c615c80490326033c229829b05c60b342988439086e147c23a846b00f6138c142822f01d20a3c0278009001a024c263822102022a74159816d0b5216c426b866302e232dc39b4171893a1d8c36184610a9504060cb88cb1186238c4728487043a27d446e40cf88ea01240c9846b00f6138c14284c7009e11c4161844f088a08bc07481710202033c095c29b046a0b9429940cf88e200341ba846b00120cc423a8537019e1c84368871b05820a04471843111dd033e23a8011079a0674238846b001a0dd423a8011079a00241988195019e04aa0cac2ab08e200341ba847500220f3423580090662065c36a86dd0d0a1b6432187730a4a1084186853f0da6196432f860d0c420f7c1da86db090e1a2c1a286d708ae0e9c1b0839880f70124027819308ea00440068471046601ec161844f088a05c411883cd06ea0bdc142829b0a6e065411386dc832b11c423a8537001a0dd400883cd08d60024198819502560674067c0cf0502090a0cec471001a0dd40ce412b88e200341ba81fd117204ac0cec2270eb904ae24e812a832b11ac00483310e360b040ce828111d904ae2928730819f11c40068375093a090a03dc2330092013c0c98475002200240068471020e0a0c11882b9025614dc29a8441012601ec37187490e6e1ca4067849b0ec212940e186f280f70024006804f08e2064c1198011020e0a0c11882b908ea012409585370882024c03d82fd05ea03a40ca86630b62178404581ff00fe083438d41ff8da219c40ab80df0d6e05240c4419588e2013c02481930466) (ReplayFast.packedGroup 6 0xa9a0c9cb6d0b92079a0c0c355068d05c623c84bf09ed0576177855482b7119c1e6414186621eb4194412b92ce341a06dc4b70b1a036a080c4bf07da162a07bc129031103be26d851c81db00940368b2b058e023a06dc3b1152d034e51d81d11155033e17d8ce481632d1c5aa8653043a0ee4267852881173674198407b96ba10fc1b84079803a0084415405f909e0c3c424405d9636211a027c9c313960ff44e24049885a2a2a006c8e103150026004800d08e2012422384490896348c027805f0126017403d87370dc601fc45980790201017623880490892111c027805f0012003422580931a4601743528699153a2874459828107de0fc4530822512b101ee067807b08e201240068d2307a201740cb808b141628745238a61044a25641f883e7050228b4528848717ba28ea045c04f00be11c400680491a46111c02e81d101621b541f883810115033e02483f300f60fbc058895902d201ea058c04f00be11c400680491a46111c0e8824d0da901ee2388049088e013c02f8009001a112c0498d2307a2065c45288ad116601e4454810100f622d41f28515115d01ee004800d0092111c225804f00be024c23888b31a4601e40808cc7039e229c0cb88a5051e017411282230bda078411f8b4c80f300240068049088e112c027805f01260fbc1f88170809f012421f804f00f201ec0088049087e217c1f38471001a348c02e808b942e254c1128a4880f30044024843f009e217c1f3847508e2112429b805d1446257c1128a6880bf11c40248449087e11d403c404f88e200340248d23089210fc23a85370256034c3904049809211d4008800908d6013c226844308a20cc41e6810d00be050404586d901b60762045c04f089a11ac004833100920044228810d08ea110c1e6805f02821cbc354800d039a01fc049817080bf11d4008804f08860f34238800d089a0dd42358009066211442a280db046a076411386ad0e621b74390807f02020602027c05d009211d4008800908d613a402f810d009e256c04580b1019e03b40a08ba903b103b602e80490012004402f810d08ea11ac274804f12b6022c07b83cd086e08d406986a08163013c024847508d613a4530805d00920024008805f021a11d423584e9009e256c04580f703a22a7445a8c6517520502045c475009211ac274804f00221d240458a6103a2127445a872f088231941c6874114a610b4524408b809211d423584e9009e298436c80b1096a017402480090022017c086847508d613a4027895b0d5203b434780f3032e283400681d901162efc5d482fb121628bc0aa8c4701aa31ea058c05d00920024008805f021a11d423584e9009e256c35480f30e921d1405886d901de125c0ec872f175231941c68a2f14a60f4c52440ef88ea012423584e9009e2982058c49914c1013e0ad805f00ba013c05880ef08a60e34095804900120044086847508d613a45d481410e92132c3a38471044e14cc172829b05f6134428c404f80920024008805f021a05740ad847508d613a40778ba9028201743a484cb0e8e1aa4027871d01a610e41498a19142e25340798cfd18da067c364404f801200340ad80ef00be11040498049002204340ae847508d613a45d4814100ba1d242658747057631b402786c882bb01740cb89ff044a252a0adc05d08ea00441e68437046a034c39484cf0e3903be02480090022017c08680ef00920024008805f021a057402e81d90db2043e0a181d1044a2872077c05d099e1acc07b81d902861b8a058c75d099e1d0202fc475009211ac274805d002200240068471089e11141988375079a017c5148a13145e289c112894f021e22a4149842d0e62332c140405f88ea004422283cd08d600242278331009213a405880ef02b60504397874106fe017c0b8c15d1169017e238800d088a113c1ba847502ea017a0aec05d11160894453415b816203bc23a8011088a0f34238800d089e0dd4235800906620124274810f14a2298445982811b9903be238800d088a113c1ba8a46816311d40088445079a11c4006844f06ea11ac0048331009213a402e80b1142e2924521822507ae254c397810f07060402058c475002211141e6846b089e0124274805d06fa1cdc398872f099e10b4529405d80ba012423a8011001211ac0068471089a110c224845106620dd438083cd0df604340a08545044d0176024847500220024235800d08e202c427486fb00ba113c222833106ea1c041e6814102e6017e45f822680bb012405886fb08ea11ac27480110012043402e823500be14b421b814080bf02c402e82350a3e01240048011021a1a7437d847508d613a43838701079a114c0a0838f04520764367814301de1a1c02f81590d71017e024819718d6017c37a826905161c14264841f0b3a28341238a1e828725640e8888a80bf01240a881550252017c37f8673076a01dc457405d8092002400880b1021a1bec23a846b09d21bdc02e852d028210dc069c29901a5050666b8a2914a60f744aa405d80920172058c049087e112c02e80490e0e0124225869d088e1be4004800d01621b3c049849d00fe22ca058c009001a076415d80b0825711d42388537044d043e0248011001234f202ec6f700ba1a7206dc009001a1144049808f059235b2067c6d901ee1a62058cd6d011d02be2e085a502c5))))) (q (q (q (ReplayFast.packedGroup 6 0x48202dc05b02ee120450040ab87f6169c717405b88e205dc0c284d9039e016c0ed80ab1bf5073e26c8185073a016c0ed80ab039d0cee15f8d4081570e7425b8499052602ac10f8237035e077420040ab896e12640bd803902ee173c2ea8b630b4a02ac71581dd084e1dcc0d783f3176213420e7c4b7093200e40bb8dd515de05ec149833a8097012c600405b89b206140bb800b081203a4073805b039e05dc6ea847d073a2bba204c17701de25240708dd5073a2782200c0391c59076e1c98185830a07740d58465174612ba0c2c4db03b6061430b80950802102425b8499022205dc2388e2b09ba1dca200c617012a05dc054846500161004213842d06ee2b92200c4b7093238ac23841859a7e12dc24c811102ee02a4232800b08420fe4200881d15d206141bb842708e205ec14983fb104e168c11b85bf16e6315c5754185896e1264088817701522b942708aeb085611c40c2843d046a0a5430544e196e608dc6058470884305dc054846500160eec21383770ee6108426ece391039076e26d81770152119400584dd09c2277c57280e106ee03bc23884270526072c05785bf118a2d1c0ed83b889c305dc005840913c2016c23e8aee89bb136c238842d02ee02a41498dd5015e072c4ef88c50b7e03841dc8b4703b603ba26dc17709b6073c4f144db896e12640bb80a915ce002c68384dd08e2131c60582930492017c11b81cb15f231b42e08d490b4a136a26ec1771b7d136e3b983fa896f12dc26cc1770152289225bc0bf08d605dc50044b58746323224cc17711fd123e5e88df288eb1204536447182ee284a230c47d1579047e0bd8121023e0fe411b881d1b5a06ba20fc42d1be503be0bb80ef12e90fce2338465083d03be0bb8461131602a44bf846708ca002c683898107e625244c1841b081620745a08293072623d401c817b090216144b181dd035e08dc413842708620f1c4c6854f01dd0fce0bb80a912fe002c683898108c2262c1f9881d072611c44c68b73046e18e2238c177015225fc1f98b4111ea20741c9800b1a0e2604215846d122e07740f185d512c6117e5d0810287e705dc054897f08c2117c4c541a98a9e119454184d118ee0a3c0f48c2109720fcc0d4446b8902106a230c47d0835116e2428a30887705e405c4421885a2b9207dcbd90b1e03ea20fc54f02322a0a20dc17714551026232800b1a0906fe0df810c874f0e0c5ed432d88222a240a4800c825b0ba409642078406081c4a142db84ba04ea137c2950a7a0e9a0cac02906aa0cb20c9c2db0325063e0c78194828b09bc0a244058082367a029c03300a5086e1ed821a80b7357c02d43df81d20f7a0b8c3e902e10676262819c87e70a2426c43e780262a32029c023027e014a1f2c3030c61013630e8037009a15ba1a1c4150a0d051e0d782ed030904960058c288247002c0f880c0809b01341ff86170b7a02a400980110246120c2438a0f065e284414b814702f2083447d89a9001603041c983a1172e2812091c48713fd013630a8b2d006e0ffc2018b63001623141f281af046e048c092804d02f205ec1a18deb11f90f960ee81f111fa05ec02380a6851b08cc14640af852602bc0e543e185262daa1efc0231b950f761228116851b06ec14643d38902231a1e7cb8d02c9013e02783cf151e0ffc55243cf8802101454343ad98fa25421d4c2e104560a6a177c2ef05c214d21d3cbab043909362b785fd0c0e09346924387804a0c421c2c49508760dba1bac87d03a224221b8c00706590d8626183ce86b31dfc14c80ae869737bc4e14329938e0c1423f89c2861f35dc500430d80da035423142f5817635bc05e42f188f227ea175cd29065d0b8e4dd89ad044a251209cc18b0271085e3818723042e1c5216ec5570ae9053610981b881bb0fbc5ae40b381ba02cc10881aa81df13040a685070a6609fc07742d387c60f32142c53d05090b3e14b843106d2180c30385a3168e2f8c0b1821d01e615ba166c00b08ce10d41e642c9898a108a163c1490265014e4a38052858701bc1c58374821700bc1f8810a8583001468342bb82e60c0215ac40302410ace2088c86855711f4434425b8aa6096c641405f835a1df40d5405d856a0fe400e82ab109e017c03c806f109a0acc42583ff07fa0a9c41f88570b8209745b9805d0ee10ad600e805f00f201bc42682ab109e01b44198bd3072e212c159cdd5108d0aae00e830b10a211fc42582ab08fa215a155c40b19250a9e2168b390c3637b214ec17b070d065e1498b6480bf0074619801700460c2c02f8d791095017e0cb8305002a038c02f428582f61f9a141c37d13dd07be0f78c7705d606ba140c3070ccd09de262830916e909d613a802300420074414427584ea20f400c888c84eb007c00d882c84e70d2c67c4269985a10f403880b71ab909361a183b506d1067e205819e849713c4269424380de31d211fc38b12e508c624a864a8437089460a821a84570bd417e81f484470e0c0e884a0841b05ec1ff824a816702cc69b41ff84f2098417a823083fb113426841e78a9e1244647406b86ae01aa0f0c427180d073e23f8ae708fa2be42088c6708ce12040e78a7e83ab119c207899d18dd073e12e8d0f0bb9070e1f58d16837f355c08341b788ce067e4cf83ce833b10ec1e6418985e206220cdc54f092212b20cac55905a6) (ReplayFast.packedGroup 6 0x89463f8a43039e17341ed8bbc8213076c0058d0700b6032407480c108f205dc6ea8109136a0b8c6de823b137e11f421b81a9137904260728d5f08fa073a064c0c10152002c2fc8ddd1b4e09046838dcf0902375470340c18182046450d80c90016341c50b894d01c628642168e2f08fa12042d38a2113fe02fc08488fd131e288a08cc0e901920304088805b1436039c08c884704ce102c72141198192030408881db000e002c08c84b905f2085410782091a0e250c2318a17114e23f41c081d10c99046600d813f0066030450d8e23018203242b084030962047c47e40f18902281a077c01b1089032670f80c18152030451c8d43015203040778a3714720444232800b08fa28fc0648c85035e24040ee82930802072c1c985c10b4a38ac213842d06ee28d2064c1db00b602a423c8a3d08ca08dc1498c21043e03242e88c77047a03c2077c05b015211e40608a3d0222076c23280e312a203bc50181ef052631fc2e885bd047a072c0ee89f7035e31dc13180f18a92153c6448a4081df02a458980c18222016c23c8465001603bc05f8b4107461e2c647831f06aa0c8407880e30786102c0c4814f04ca145c0608125051a07cc0f5815d0602151c0ba845281e303c423280ef0746323c2a48b4107f202fc0058d070222076c26e81190a7a0a5429386550cae186c2eb8103048a281461a8a068233284408ac48114bd03c602d80ef017e11e413f40ef80b611e408c80ef121600e4071895b022218ac52d80f1141a31cc23e801b083e299a078c05b08f209e2077c11901c603bc0ed816b17ea0894088818700b611e46a5846708ca04541fc83c3077e102c11d82fd06760a3c10e80f11c8a346219dc7a108a214da078c001044a087468c85cf02f6100c07887c884770a5c29e843104750bf652f819b88fa29aa08ac0ef0232038c0b58bf5044a04440c3805b08f2352c2338349103a099c190839304de053c1e382cf022a10dc5db801b10b105ae0ed80ef0232038c088805b08f205ac4ab8cd9052611f44ae840b0a12257c29e843116f505ae08c805b02d6241c63f847d0baa24345d3840b04ce20ca0b5c17b044a016c23281ef022204640c384791a960a4c02f8c7f0f8e174411a8d410b7a0bf417d87710972098c064819a81df044408c818700b611e46a583b30016341c0ed8a4912060cdc112803902f603bc0b58c7281df044450282450bf61f1400d826501de213213fca0d04f3120452d41bb8722281a08cc00b1a0e04640dd817b03fb24140ebcdd5120506ee08c817b1a31046608881870016341c233846503fa06ec25c82f905fa0a6c0eb84dd0946046429c41fd8222039c0058d0703b6075c08481cf014a2e1a0ebc43d044e08d414987e0839f29546ea8a4a8377075c08880e7030e002c683805b03b611e423281fd095a12bc1f881cf03360cec088826500b6039c1f880e903b61f4413c83a917fa016c23c83550a2e0d140dd87d90fa61ea424683b51bb109e622084430f9e125c3ed41cf822210f411381cf07521fd412285530faa097c13f827904f61fe43e687af091a133452d41fd8222061c0058d0700b6076c23c81fd087a089c0e782450faa33c470941cf844e28340e78a1087530444132833b0fa907f608880e7030e016c23c846708ca001c26e84a907e207f42148443075214d2214c11104ca14cc226832b0a2e0d1421482490fa61f7427787d8885329742408a0e83fb016c23c80070a120d14195844103f9075e08881870016341c21481d70866066c1d483f28867044413287d7067709141248a0e83af002c683842909ba039c23281ef0212075c406846708ca14e419d853283af039c02d800b1a0e10a408483f103b6001c220844306561fb43fd8355093a09cc3d187bd03d2075a214c43d044e1fda20fc40b04ce21520edc1db143a375c0548a3b14b2002c6838a47090225b20edc0a91476076c4848a59017e20920edc1771b8e287411280a9147629640058c7f0526173c2ea85cd0ba2100c2d2861b0c5a16f46838a47083e374c0ed8e2a884314f43e0441b8836108440384cf1015108626684cb1011106e40087ff09921ff2138c3550f1509be138803f04dd09c613888f9006a20c2138c03b007209c2204c48114e5101e1438c94857f0afc56c843115950afe216842f15a509ce0d789f71b220be4131413988ce10446258de70a0e33e42a9813884e300c4420426f807200cc41a41e586aa2e620e7c53d052e2dea0c8c42d122d06161c7832a8213016c1f88465000e0fcc6468d4105720af415f810909a209cc2208c79068a0caa077c40b04cd016e2358177140212dc24c805b01c60614077847101ca05dc23382931b7a00e40bd8c730322165c2d28e2b02be109c0758cd1024208dc12483f9035a28c44ca83c6832327cc2384185896e12640e780390836016c23880e301de08941d980a9052631fc2e785d50b9a174420185a50c5a16f471581db030a15ac0b5c29318fe17442de81cb03ca077c0bd85d50b4a057c0b58e2b0322173431685cf080600e411280f501d609bc26a84d3024233442ac827108aa10cc2f141db82f616940af816b032200e4214856b039603d4075847d03be079426a84d3024233442ac82710a22178c3118406839f016c1d981771bf9016e02d841a830b05dc054800b148e341c51240f181e2)) (q (ReplayFast.packedGroup 6 0x232c43f88cd050a233a06cc021062e386449285f10bee16f4701877f03a2248a041c07d073a1764249808115ae0b04683806f068e0d3421a836f0a76113c1bc80d9062e17c42fb85bd0c5e175c041889b021e370c4fe410f852e0874110810d0efe043c12940d98042226a041c9dd13ae227c4ec853d044501de03b808300fa034421a839d0bb2124c04089e915ae25e41b7853b030e08d404289e713ca14f4227844d01371f9c3d28159102d020e1ce849301060dbc0408373087e1114213806f15ae0b0406c82b301362bd457d88d103a20a640e485c10b4a2d644c1810d0442174c55b409b873a124c04082c10136022a06cc0771369020e03b80830712278a041c37901020e7424982b30cb60e2457a8afb11a2074414c808280fb0e742498c87077a111c1b7407780ee01f4068c3e30582341c16680c587120cc203ec39d092601f421a836e80fb01f4643409f8136323a03ec38d081604444bc8493073a061c1bc808115ae1104223853b089e113403e808585322bfa03ec07d11b6027c583407d846a02144958b0511aa2aec01c817b049230043c98b6700fa1752042c085013e2202042c235010a027e0e88082810b0a1446b4083839216e431a8c8f02ba18fa03bc08115ae0b041ce8979010601dc0428cbf00de321c1fc838912522bec468817b00720a64227844703a207242dd85c108061694090815f027a05a40838982813705742aa84af05f212e204cc29507b902162208077810602041ce849312f20dcc1b7806f084e01dc4948afb11a205ec14c81d1172501de1ce849306de02041b98c87088610fc2228111082e25e40c3806f05820604296808b01b211e427c81d900ee21e441c882f10ee05ec0e8842080ef24140ec817b013202143b487eb0f2a1fc43f780770992239a04cc7b90f7e1f043b284c9018a239a042c49b093a1fcc3b587fb013e322c3e1408381020e74249897916462bd449c8c4311ca020c1b78181084e21d400c815081070e2457a408195ae079c1ce80090926196c1a38c87069a0fe4095823101060214040809b028602642e085f50c36034418b811d111503461bc838306de2f0c448409b81360f641a688af070607440b482048137002411883df07f20d3418c85f10be616f45aa809903a20edc4574099892607241478e248103020456b81e712b1021656b839d033a111c1c2408189260e74040837904d9020632d8009025622cc1188ad703ce36c4041839d068e0d344bc83170be217dc2bd8095010a0dd40b48bed010202640af829314390216004812b0cb608c456b81e71b620e741a3834d01060c5c2f8857b166222ca041c39d00120c1c0958493097a11dc646865b03b208c42638ad703ce147c4bc8157008a323c64884390c9e0dbc14783791b8e08540e485c10b7215f431a84a1093e06a408e8083010a08041d88cb70cc215dc068856b0132026c3db4157873a0d1c004812b04620d72095c39d068e124c0958157063e09b2109c47d11250816010857f062d07de23e8af2831f2f042e0415788f604ae1ce849308720dbc1c4865b03b204ac1ce8493068e323c29789791922154432d844d089e0d74220837904fe002416f8ad703ce0fdc6438307065e145c1fc851f05960814257808f097207dc17f821304c2086c0ab841b021e1e820abc253031e1ecc0ab858284a7074453042058cb6002416f8c8706f20fe456b81e7040a086e45788a906f6222a102cad703ce09fc08e81dd073a0d1c226837900120b7c1fb8307065e145c1a6820514a20744171841b15ed08161ce8ad703ce0d1c1a68c8707f2002416f812b06f209fc0ee8493191e15444bc8c91060e0cbc20b844d089e14bc1658253051a04740fa82ff04c208140fb83f70a2e147c10d82e3134e30e2171cc3d038d086e10d81d10836063c0b4898884372bf44c38b03160a086c55d428d823a172c50383b70c2e184c2de85ef038e0c54540425383d2094c180427f95ae08cc0f3c39d03ce124c136c43906dd063e3cd87990f1a1e7c3cb826d031d09e64548019109108f6457838314a108ee23a8ab883cf079c1ce834707120d720f3c39d0582321c223819d089e079c0838149082d08560e888a881db0354076417382e60432107ca17148601644d941b78a8a11ea0bbc1b702ed076e09380b8839f120445d41b788fa0f4a0d9c011036d06a6469847d11b1064617b818a822f091c149811682ef230424288ea824b0044092416b80120cba0a8c2991c19049620581b68233009414041098aca15bc30085f7184903c62b98150811f06cc0d5408d811a023c0e6893681930fac1f6847a818326d47068904815334740d7407b8022001c005838b16ba01ec31e87a7073e25aa03dc011083a0db403d405b806e010c4224011815203c402d80c11362039451b80c908f228f450a87e5148228e400980110902280c175813081e30324060805b08f2002c68380f114b626dc52280e5149e37d450d40f18016341c06480c100b605dc0788e01142e11f42408b9906aa27fc05f81091b7a20fc47b83db003600c467e41099abe2882078c10901820464078811f890226aa078c10901ca03c208cc11902120324074805b08f20ecc0c880e708fa12042ea8a0d141e2ebc11b8138823304240058d07069d04260058d070192030402d8479021226cc52480e51abe) (q (ReplayFast.packedGroup 6 0xb3e2068c9284df070c09f8e4308fa0aa453541c38386054447441c391f60b3c1d884c3020a102c182826f0ad619044ff8a111402043c5068a0b0a7a070c0adc01102b620720e1c4c308160f2c0e183d11296089426a426f807209bc13389c0859f0ec41da8911123a05b4261810511f2102c071881d11e60e4c16743b58762130c082840b02da04bc40e8393076a00e44e443b5968610c455843b1827e0ea623e8a0e87470e4c2f2415781c6055a028c03300a10dbe072836e85e70a1c4e640b581c202d20e1c4c3038509e624382f280f301e413c42c781c20b1a12dc2f704b50c9e4db8a5d14b6255c01c8249064d0e7631b85e482e304bc084413f82e204fc2068a09103a0e4c52f83998bca314430181dd168e117a09fca5f120e04fc4db4171873208d4072840d02da17640b8839315ba2b7c28b8431053209fc27684f310290e66490838d93aa2b7c09fc29912f9014609f8050871311f44ed4387885a0a4c60586390c1e209a1c2cd13043a0f442ea896906610dee008856286db23240ec8866840b12041b640b5816a08121bbc06d00290dd601a8e3086e7121c58542e386060b8a1b8c01101bd0d1601d834486df0c240b5840f18de137c63c436d890a27e21b5c40d15110a062628280840312441008508832f078c0cb436186f22f321aec42d19910d3e67e83d106620de45a2434585262da21a0c13902d50cee4a8802314490cbe2438b0e865b00441b8432b82262892190ca2500b226c218fc0a11056006c4454319803222da18ac48700c62c4a188c8ab003e254217fc3071ae607620f3c01103cd069e1dc81a702c50be614983dc85eb00ac12942f3890a0d02175cb3906d10b8e014801485bf101c0e0415b82b6129c0cf42d3884e1602166c30302560852165c5dd04ba357c6338c3102b10b061f18c04856f131408242b58922153c6d7427780da09da126c35104990ace01885e885530a54146c2910c922daa142c16d002205aa056c40f01590a0621b8bea84ff18141b4427780560052100c30308f208020abc4c3005e0fac2c08c6f02ad09d630c85c484db04bc0b64139882204e463c82570a3901ee01582108013002403d4231801208c2129c009050108f600483e4844700241c3421b80122d4a10ac00905d506660048198842300241884205801217fa100c0090f0907fe00482de83cf002415441d9801232f20e3c0090c9506fe0048b8e835300245a54015801200520cfc00908ed054609280de811305442068088825700245ea410f821e046a082c40d18a603944cf40ad81ca31bc21f83608007000c67a40878012009c544814918b61974174806503fe0984056810505fe021c6c4411b8256110408d410f88160fa40874171897e03944cf878082db130c0cf40b58822319c19680b515110466004811882c319442b3415f845e139a0aec48714290036006813482b714046388506829f05540a7827d02650566208813a82a300bc1f5815106560d5401783eb01c61034198846705a6055e22281be82a300bc1f580e30662119c1e5413381ca2d8206fc00904ed0226220813280af0844044805701bd050e1498299159104f60b4835882670fac07183c882570fa425f83c680f701ec0168280821f11e425f8b19089a110c0b840dd87c6056c04f40d9805a0f8c0c2409f87c62ea204dc47901b9020617a80df184e0be460c40778532315c5c683fa80c7124c1ce808100ee018a045c845090a215a041c4811455018e32d806280fb0eec5af886280c7018c1ce808100fa020c643808b09260fe46478549010a28cc21785c281170e74249838906dd020e213807d00c602041ce849312f2321c1fc808b027a020c0c0809b077624bc4f4861502f600e415a4083990e10fc2228ad7058206fc041408b884e01f4031808115ae0b041ce849312f20fe4222843f020e020c0c0809b11b6263444c809b02d224bc0b089e881070e741a3807d12f2020c137835d0102018c21f8493073a34141b583f9084e0b04296808b09fe06bc0ee83bb0c2e16f404f81c71b8e287453287e512b1020e0318081087e124c1ce8d0506d60fe421382c10106022c2a4862901420bcc2e188b88143007c00c883a813f0bcc0e5408384ea18a203ec39d0102124c0318c8707f201f4041842f0135020e01088a300b2233a03ec06301020e744bc807d030e321c249836f084e0fe404d84450776076430e856f013e0a3c050894111120dd404140a1807226fa04fc61d0ade185c2de809502ca072c0e480a106e9026e14c8cb10b86185c2a485bd135212ca03ec06301020e744bc8379068e321c1a683f9062e17cc5aa8cb1137e016470c892480ef0acc04f406380ee01f4683806f0c4a25e4040807700fa018c4828a0714322a8452b408387061ed2031c979010201dc03e8d0700de321c1ce8493191e13fc648830b068e0d741a68ad7035a018c099823d136a3864482407d886a25e40408493073a020c03e8ad70a7617640c38cbf00de0dbc1bc8347069a113406c844f18ba0ccc04d8021062e38645ed85f10bee00fc2de85d7127e0a5c10f8c01046e1dc448d409b997e01bc11a82f31172026c249836f06f232fc037835f021e2a5429e8886821f38640bd80230f261f9c3ef87e1056e05b429084570b521fa4306815d073212bc1d585410ecd036611a80d905e6) (ReplayFast.packedGroup 6 0x56408f40b580b210b450889bf121e02d401d895f19862fb430e40f18182029a06cc001044e281c4828a5701e200ec4da811714aa319c05a839312aa008c5a140c1815637540008905000210f41138a57052e03641658187018226d2068c0ab01a208ec0928a3311fe280414b80f1135e04bc5188c67016a38bc1c9894f0bae351c5be80f9043904be14b89f5169104960008a2881e309140aa40d1800202ac3b9843d01a203c41658dd5157e247c4e7811b9c5e169c4c740f18156000421e877301a237540b840d180022bec4948ab7052e0344165818713c603060bd82350fc102ae0788305018202ac08d816b07e60a3c2cf89f10226016408f80b502b208dc10f85d50bae2ce460e8b3712b1047e08f89b6823702ac080c083140102ae060842d01e20c14165816b07e60a3c6ea89ad015623f2060c0f100020c145148a19149e03fc2408a07059605ac1f9828f036e13446a08427087e0ae40608017004605cc4aa40f181b2029c6ea816e81b3000440940d1800207dc57c409980422292000c0011c420262067c4310532332a045c021011502a6071823c808f011c4a540998132029e08288e8813302fc000408b86fe2cf4244408787c21754402405f880e054a000c08701160344043800100be292a045c08701a200045c240878002018c0438ab50132022c568409980c609b4567408b80c62692043c00100c6022c04380991269021e0318001010e05b204cc063000224c2045c0630002022c4d9800100c60394053408b80c600040458a050152026452640a98002018c0458a0501be00440b681171495022e0318a270072022c5268297019e15ac72385d51496087c20584c3046e02a2067c063144e0ecc0118337014f05b45c3408b80c6037c0d9812507f2292c1248ca700460a044a940899b8a289a043c927025e24ca042c01b128900360f18076800300340a88000808f08945064001801a0954044804700020214011897b08fa25da042ca130003011c0448001010a008c0108213112d021604480470002021423e88d3003e2612042c8d9003e262a000c089000201d40238045001a131424880df056e061c00881b3086e20846028449037a112c29b8533051e0b94078829b054a0bec0678263010e022c60080850ba212142de877111f5022e4d78023128902160bd8084810f28c4011895c810b09243c887d90ef2143428780eb0b35011e140800c800300340448001038609bc0428087029e0adc1498ba502f609cc0ee81cb0b762d8c15080a70492011c435408788b6021600e805d01150036044800d0816017c0b6881d0726038c26180851426066c519408580462fdc0cd895e80bf130c20583050236056c0b6400d81b200344c880850112017c04388ff004623c2006c0d9001a0b3c06c408581120364042899100be0404043813317ee284a099c1e300020a4c5a68237026605e460d8584823b04741ef8ca31119021e072840d060a021a02fc0d9081a03941a4881d072604fc09a836b185606ac0ee8c5100be288a080c99101ca1034182830f010f0dac32e810110ca021a042c0d9001a0224042814f04b209be509801d108d096612c81171461096600e811710ad021604480d9081a01740428a13103a04fc1c98133146608dc1ce420596720f1206cc0d91a75070e419801d11fd064642d80191175036606c89bd08fa26da0c5c86f1461053e6048a0081b304140b7814f05fa062c507819101b209cc0ee8077886201da0c8c089002e0d7c18288b7003e01cc4ae80e3002903661aa80d8831709240aa410f852e043a0a7c14f02dd05c655e847d157105be30f8a20829f053c0b88249146104360b7810c82e328cc0aac295020617542d2843107f5053e0bd8293029e29ac53184310505053e124882708fa10c452f410f8862209a044c089021e0544082c48510e502260b8810f0112130c08282d6811305c408782051ac217641a6839303160036072840d13220034044814f032205520c5c48509022c94580837d178d05c60b884c308160c14092819f031608dc41b418b821e04440c58d1509020e320c5c10f007e12041488a5e82e3043c4398485021d023e18081e9011d04fe12c818a821f0c1409f8285038604fc087817104330dec41041719c8605c410c825584de037a10cc0df08fa342c496417181be05c415b8de082e306cc1fc8039194e08dc0d781dd07c1043e09f8219021e24f4052893a821f043c15b84c514b205c45154219943604fc483821904aa09be00882c084ab0adc1648326843311ec06f417182e200e44db413f83860c1409f840b098633040928393033e129c283850104aa1474087821904de066c48f826d124509be20584c319820c14092819f094e140428382550a3a043c497826d1281086620584c319820c14092819f094e140428382550a3a043c10c8a2302da130c6608393020a0ecc2188b43007237fc13689d68433102c2618cc1060a04940cf84a70a02141c12a851d021e04140b680e30eee08dc0c38393033609bc11a89e9010a263401c8c1702f61eac2ea82190ef509be1368a64833710c42f282970c062d1c3298d10827f066c69c813e833709bc0cd813f00620e241d882ab132211821d8c5d9072635841a68bc708fa0df4570438980720e220cdc26f0072070c09f819b08fa26f42ec83930731)))) (q (q (ReplayFast.packedGroup 6 0xcdc2318da1174e05dc0e74089805633544d98005061202fc5138789109a07640448d52817f00ac0d481cf039101fe00280570002071202bc48308fe2972015c02b00ad001605f8004806f2bb40438ab6803f00dc50b4015805e0fc4085810719660aea002c015146e001400a8011003e004c0b58258802b00140088013003e05ac00a817d002600440b5831a802b001400a8c85046e00ac005838714690056008801f002605ac64282370056002c00a40499672186c013c011000e34bc2168360800b092c0028057003e009c0f88048809b124466240498922331401bca1d014a2882013c999158100160028057146a009c00f82231469009e2168a3b05261e0c66583f9115606a41908a2505b60df40bc8048802b0e1c4364005990a08dc02b801f000a003c1c38df0800b07c42488c770a9e321411b8005002a01b4149821f0baa169459c8b67039e10b43c1836702c60ff403f88b6800b321411b8017000a00dc01382e3070e289c6da8952806f321411b8293043e175400b80050ad60e1c01b884c803f04b4026801f14ae2864521810f990a08dc081810f0baa05e459c83a30245013605f804c824b37e41b340818022001c1c2404d825a007c642823704aa013450a8a35085602f2026c01f025a321411b8255046a04b421e842f190a08dc0f8801f00160a6409280e104da0e1c04089ad144237a40bf824f009a0c344234125853204b42178c85046e007c724823d024a09ca12ac00b14460e1c526412d803e00ae0f88c85074204b4622401f817e092c05f8057190a08dc113801f1482099c51a401f80ae089c6428237046a10f400f82550506335414c802b049d0a0e11e8283054e1752141c299020609ce0408a2084ab288c52682550f06335414f402b80da00ac391801484c7288c6ea8a4c849f0a641368267049e332c13183930c722f4c1ff89ac84c7204419e826284db28d450b8d93136502061fe8633171602041314267817a2852131c783143908f611e8a3484b311fc590424b98be28da0e8c1d1143104fe14a813e83db2d9452641b5804e101c0da806a803f02fc00f8a3700ae007c5208a35142a32142158237017b0a5408185d50ba22ce41b38c591475007e00f80bc80fb2ce44f9401f8496015c11a817f087a089c0f88c8519aa08dc12a829900fa1c8c0f68017002a01b4127801f1b01093e453824f113507b66c281ed135909565118a4d137e093e1ff87828497092c05ec057087a089c4aa8a57190a08dc05e8a57053208d450c8723020607642ea8971115d02f614c8955109e02f401b806d12de22ba125c057190a08dc125407d949a254c4d9829900fa0104426896f061a22b2125c23d063604961c3806d0c721e0c19f83fd024908f650b8a4d14960ff462441ed8856040c15485ab0baa0cfc175406581aa009403240bd817a213c01b82a9143101f61ff807c833311fc52f40bd802e0054181832280af07b403883a103e225cc05e80570355020662c861680130e7c03881990012020211dc01704a60472111ca3f014a28ea109c1b702320c42107c0e502de04c20fbc035007e20fa0ccc195002206620e8c0871485073e45681d1148d04f645580d30279072e01a85e8837f06fc0088ba88387252c1ec8a00837b28d44a98029003621320dbc9510036212a0d9c033027d069601a8033135505460a88858810b021441f40ef81de252a0d1ca4d14ca191445c419b849210120c2c25d0bba362c67782df1ac505de06a884c82e703d46524171852e0fea03cc01706ee01e20b7c40f0bba30b416d416d8632215a0adc04701f505662df80f3168e16da0a9c293085a2d92050c38101422ed20a8c01b12bd04fe6e080190ad904d623c84bf084504ce01b8041107d04be45581d9109504964ae8a6b116e0494217896e824b0a64535411f884e25ba08dc02d04a5017e02f840704ba093c6c540f18822324a05ac03117722edc5e78641049502ae21582b28147028c6764087800206ec055835f00020c1404389f31026004405f816b0b4a0b2c48282271c5626d2043c35f000200a442780870002213c00b8019003622bc4aa88130596017c1f88d4c81570d7c0148001109e28a400e80879c6e0a4c018856b010d028e5e48c668117122c24f407396fa171405186170b7a3792030c42b06fe022c60789928053018450b80f1016a0d543c580b500c202ac0148305032a099c00883f9002a2814039811b07a223141db411b80520d540c24117846e0b1a080cbad043902d605a80f18902018452240b580c202d2060c1a503462d3205aca0500c229145138001041e0b2c5c440ab80c2000452140618156079403040ab8002286400083910002281c182806100520d541a3832d002a1e2c039800107260e64409838f199a10fc22484d114ad018605580c10f1601841a680b50476044c111842d008a0c1404581cf06d903662048ad481a301b422084451c39030605a80ab0002018408080ff044601645a083f90c6618742eb86170c0210b424480c111362fe46f388b681832d041fc86330c2e18042168489113a379c0bb40b58156018400083910002281a055c0b513e202ac00080b5057e030406882cb144623f408d89ac81a302d40b740c18002286205ac0d10156000407f80c101b210b402c80f1016a0a5c71785a70bae059410f8179046e) (q (ReplayFast.packedGroup 6 0x2fc050806f013a000c149804b072e02140ab8056810b054414e808480972134025801b02ae254a05fc0a100de031c016809d00060ce46d285d50c0e03ac6648caf020e0054213837914d202fc06e40eb807a048206ecc7f12bd031e001806f0142027401e80dd1b4a181c06380150241037618f81570261031e45c8a4d02162992059c0570005028600180b30006027405784c5014212441f3803d1be20e5c063847f10a226dc00d829302f6255c1698568818f2d0c21380dc8143000c05780a11be102ce166805681430284140831e81430e5c262803d1686109c23f858114b20284458409d8246022c075812d00ea000c037843d046a089c14980c7072e347c2b488110c0602cc2d18b4716aa1db40b1821f043a0ee404e80f504d607b405882ae818f03ac0378003018e0444426801b1b9e120c0c28a4a818f022c037800302760e5c43889bf10322e5c215829508da0da413f81df0c06181c5a38571043e08740e482ad018d04ee0018a4d13660a54106406f825a00b41c5806f092633a42228c628097292c4d9804b033503ae091812d011603ac001803d06ba0482045c0030666022c02b413383ba11b2096c12d011d04c6241816c825b000c09680191b6504b66bc80028247317c00141218552293208dc1e70231043e1ff8cb0821b0fe412e865c82170e5c322410797ce0de41b241018292038404d40f187fe2e5a069c44909a102be24984c507ce03c2054c4bf060e11e4249819e811f000c039c33913e5017e1cb824c802b0e5c2f2400380be034c50a8003148224040398a39002a03a404789b104820402047ca3900ee28d40478427085e28dc071847d147e046426188ab0b020084512401592a2005451a8431017a08dc0d781dd1bca0564057407780ee19240aa401586760c4400a821280e7034c4808a150006290440f82a9007228e44d8810712a202a41078a37085e042c51a8783017a01cc11b83d5035e0774236859308b20e5416c84f505b9042e02f802501a6094c075832a820f034c4808003142a290402f82a9007226c451c80e10203052404d81308153240401c89b1147225441078a37085e04f202fc0d3142a000c520829510962f5c1548017003a006400d81b7144a22ac02f8a370152038c178806f147a28d451d8431017a353c11b86570ae21dc202fc0d3142a000c520829512020ecc21780eb146a02f402f8783046e26c412083f9035e04ec0ee8179079e3792075c0150235034e06980011432000c5118063142e10ac47e8029087a08d414c8e2f0b4e15c40b28c57013a07743b689a10355034e000806303a2075c0318003046a034c14b8001087a089c0e880eb059637545c340eb830e1f840bd8e4c81a700040018a5700c6098a05fc02f07d6160423383308137177412e8d6280bf000c21e823500bd023e4f985a502e1017e088815502f608dc0a387e0803f046400ac49300bd000e00188fd002a28540318029108e00c450e8029108e284c50d835304de355450b4015800628540318a1700022864182801f025605ac2848c8d07f21eea001c0150006240451a809b097a02fc51b8371092204ac06f8a25147228ec111837d03aa26c401c83130212212c00b833b00420fb4047822d021a22aa05fca35025602fc51d408f836a07bc04740bf944a01f459b409b802a026c51b80df08f600541848003146a088c10a89b1098a2404100825b07f20634140817b052600e451e895104660eb463f87c70b9e175414d82bd0806305c3c780eb0241026e00a8003076628f451a8a3b0446365c512808b859a10541004003802a240400a8003060e12540088c370389000e00a80bf1472022c121809b023228dc512884b00ba000c1ec82f512a1022e51c8231144a22ac0108a3b01a60e0c6d089f30b7217d431a808b062d02fe24a8a3d017e090c0378119146e212c0188101144a01741b14101823602fe0808a3703fe02fc23d4101947228f405f8a2507ae22ac0108003109628f451283d7060e0a4c1908215147e142c0808221044a0eb448a81490f95000e0188002817f28f451c80bf0526034c5b3847d046e28fc3c384c119c502fe455884b006200642b585d5052631fc10f8951046e00bc05f40f187c6067200ac01500c600040e88dd500220c14522816b17110056000801500c607f200ac00100c6074400a8063005237540788031144e017412840f190922134429805d014a0df442b866901e200e441f40899456008445840158002005403181d0802b018c6ea8089020e00c45228251037a00545c441079baa213202fc0110016338200ac12b0982013412d805f03d2005205fc1ad19de0bcc0e0408980c600a202ac5dd04ba3592028cdbb00fe0ad403f817f000a07c44118cd50362022402a800b01c6118c14980c3021e29944af8051137e0c3402088b9031e3702028c133017e05441548561020e21642bc8050817f26fc042828c80ab321411b800500aa0c240ec8293043e174423f85bd14b23704458405580fe335400283090266015403c847f0552297a02ac07f19aa04cc41181b1190a08dc0158005035202fc0ab831f00aa041e154895e80ab15bc30385610af2159c2ca82a910b2068c02a833510c502fe4df89b9107e04fc44d4089990a08dc66a802b03e205fc00283b3149a26cc14a821f0baa17442de80890016) (ReplayFast.packedGroup 6 0x2cc37e40ef88e6095c0358d30818f03bc0638309060a0c1c21e82350526082c39140c7818e08dc006802505262d9c0e68b2b089e0272063c0f5001a0354063800f004a2dcc080814b025202e40f9820700ae0c042a384d0820332ac5f040f5860a09e205fc0d5061200140098065195204dc07a80bf04c103c61848005060a0524032841301e103fe239846901d6057a049c309060611cc234800f07ee112c22384490126334c27240f58026052c13d813681e319744328a8881df0c140ae40eb88e611a427382c509c501ae181830505120a2c03540dd861211cc18280d30182105428240d385120a2c03240d1801a0c242398305001e035418680b9017e03260c48342818f0c2418183050bb6121c1908a36818b035400781db0619030613e827b00c902fe00782e705d202e2047c08f0bb500ae0158002816b29d423f8a6e8167011c4ff4023844a008c5db4049969201242ea408d80c60d2a043ca8708fe2a7a036c001010e2a4a010c0d5004a01b4218829901190076006801d004204ba046c08d02ce058c1ac85a3039a180c092407d805e26cc4a289bf00fa20fa021c011000e1f8c1e080c4807f010c01f803c809b0c240b58011086e0132058c427064902be240848713d902ae1d082fe814b10bc2d2861b02e6058a050c3ef005902760368d94802b14f400a409b890e0a8a04cc03500fb006c5d982750c0e0f44606807c80ef0fa41ad8228802b005403b408f852a030414a829103422daa045c37f183d022601083a680ff17d459c807e810b00041b9407f80420dfc0f08488805f00bc181800d00e2041425a816a80fb10ac1b34077852a3702017c02f00e312042438a38805f003403b8009860600bc038821b001101de037811517e238bc24085710bae286c62b81a1020500de0008036805b00b40df406f8002074202fc0991401015e01280d080ab0014503405180a2000a01dc07f000500e61af80288063000407f4005800a000a006c00d00063462006c057001a000c0dd400d80aa000c006803b00de00c40e1830f1402280c0318a051296282c052863b166a283c01c839318ce26aa018ca0300c6281401881e501dd00c65018063129612440e38a0d07b627fc0148225108a017c018861d176e0edc11b83f9016a2dcc507406f8006003402a8a030076018c5028a110856252c03780771402330c30e802900bd01de5088063140a01cc42280ef015501be0318a05142210ac4a58a0d07b637cc24786130c3a0e4c2f7805f03020d1c500830f1899017e42280ef177500ee01d805500060034501805f0096280c1af806f140200a40a78845006215bc2fb8a0b0ede2822037c30508f205ac02e405f801a000c02a8a03009600340018055140600ec18289ff14120a4c216805f135605ec23e8569141e0e4c646816a80bf0c141a080a6807700340018055140600ec0258a1110360d7c215805f13fe00a414a814f108a00c45dc856718462dac2b782910baa19545aa8607043a14a42e282b106cd017e21584c708f2189c1fa89ff06f20a541b389930c062d1c3298651020614ac27a8e34807700340018055140600ec025c063140900ee0068003142210ac506803b14022dfc1be8a0a807700340018a1108560d7c506805514060c2c4ff8029052a211405880310c0616fc2b3836906ce37940e480a700320e4c1ca81f918ce074c4d582990095003602a8b1300c62fc4031802900be0034095803b04de078c242818b085a01bc6ef8152807700ec2b78607068a284c59b8a1c80e711e40ca405f80aa017c589406f84de2e9414983ae80bf041402f830502d604e424089b705f2286a02fc055090228e4006c00d00bd00565b78610801b00542408a5f001a26da00ac48106be176c08280151bbe065a02fc481148a018c24080551471017650780a51415015e00080031c1201560018d7e809705ec5bd403d936a007e00089b0802b297c2158a448007000c6dd801519e6000a00ac01f000600f400a8df0807b000c01e8198803f000c249804b003e023c02b84c307ce005c129847f0111012e0018c5f007a015403e808f0006017401180571be211fc52f804b12ae04344d1405580fa023c02e8023000601543128ddb0231015600f807d011e01740108017022608ec129805911360524458809b0639013626280d3079900f601e8003009a000c248803d098a0f9c06f801f0486067403980c9023900f601e806f003e000c0428b9f0046017c52789570226016424189b700aa297202fc47f000500f60378003003e01dc5cf8c5f007a11fc522805f10a1021662f835d1be101f6001801f173d01be037801f000601cc23f80570236022203bc05d173d01be00f800308fe015c5158a4f022601640c289b6803f01bc00f807d0006066423f8057148a02b403b89b680fb007c037800300fa11fc02b8a45149e297c2ee8397026501f623f804b948a293c4db8a5f072e03c200fc003010a007c072816f00ad007e0378003010a012c00f803d00fa27cc23f805701c60fac2d289b714be130c1e6842702e1021600180b300de027400f803d010a040403e408588fe23144db8a5f021e293a03ec47f13e622c45e0895680df000c04580af009b015c1b7804d03ba37c41cb847f080226da025c06f01420274001804b01ca05bc436848314d6005603e80148097))) (q (ReplayFast.packedGroup 6 0x34218896f00e9001e0218031000e00f40128a0d044a006c6a28026800f010c0188a01000e00f41a8801b004e0104005800d114a05a414983e100a61eac0ee80c30875001e01e83510036009c003800b178a014c0e680c31285010e018803d00a201a201ec001142a00040088059001a037c0158c85148228d411b8037886202f2018c055006e00f40218031065d010e0178a28807b3264013402181d200040128021090e0eb2010c0e9000209e401e8001001a010c0268487146a0c445208021036d00f62fd8026806f001406c4027808a009c01b80e5065e00f401b80e5004e021c022c06300de009e022803d004e00dc0068a091bce0ea2022c02700c6176c0138029006e01140708049001a21344a980350036379c0394049806e009c005800d070e091c240800d1bce2972022c027006e011402480e100520c8c0898a2706ea2122024c063004d011601e81131401009e0228487022600f401389ff1c0e00345008293047e1f8c4528a0b084e370c5c68b58804f0114243803d140a00dc08980e10022001c4ff8e07001a2804149842d0102011c0958a110092009c1a7816900b601d601088a480e7176c0088007069e203c5254049809203cc07c81a68093087404085d5014a2932022c113144a01d4039803d008a00dc070809b146a003414980110026001c0248a3f02d6290451d8099019e212c01088aa80eb00f45014073807a0c54501403d806e0394002403780e601dc03a8d83006e278401889ea806f360c03b8075007a277c0008037005200142168ba51086072c4d5403d9b06044c01e407380ee273c0898db700e501de0468077076626ac028803c811b01dc042c3b3090e00f203bc08d010a0044009816b090e01da046c9bd090a021600289aa80fb00bc073407780ea004400389b1007a00a40fb807c80eb01d4015808c80eb018c057407393a600044e840278532058c04a85a30c2e180c013406b86be00a4422406580aa01660008a02804b016401289f080b30094000805780a22852012c05906f202a402b84bf08f20fa4000806b00ca02140128051146901ae23c809f00d50196218806480d7016425f806b01ca3192035c06b026a015c14a807300ae0a540358135063e016425f847907d2000402d807701620582039c31f0002280c3ce89b080d7015c1f4800100a200ec6378295136222ac42581b3147501a600080b480cf282423f8a0280cb0f1425d860280b311e41f480010281015e02b812b00020144520405780ae04ac00082391521015e0008070809f018c03640458bb629ba012cdc900e62a12007c1d906120014239846f018e01640228097001e12cc255822b041207d470982f705da0b8401282c7045e013c29c844305dd013e1848307087a0c1c18483050c861c8c10b8d8f0285009602c8473001e013c1848005008a025c23784b3095608247098507060a1052007c02501ae11bc02c800f19710096181830506ae11bc02c800f095e0c2400280251b52019c620400f809e154c022809706120014007802503ea080c06b8942808b013c02c80c706120014007846f060e011400680d5166602ec02b854f00d209a4321867e80af015c02c8b3303d6003c06a80bb0612001403580c1024e06e4032406b88de016425580d5166607cc00780bb009e0c2400284730a0e140c07b80d3029a0192034c30706120c14237854f094a08d413486430e461d5c0a1847f01b5015e02c8b3303e6003c06a80bb009e0c240028473060a037412f80c8809f01640638309000a0c1403a8045001a025c06a8b3300ae0ca420c8265009e1cec388867b075603342c384d70c1a01a43a984a50e9e036c23f8a6f04922a3a034c45d05b21534241839a80af01640068b3303e607ac0638309000a0c0c239846f060e009407880bf02960c0407680690a36113404980eb0b96015c3a185330c8501a60068059166607cc0f580bf02960c04076800f01aa02ec07880c706120014237802519f602cc28c817519ba246404e4059801a01a405b8091029201ac02c80c706120014007846f004a035405c818300ae03142aa80b30a32193c48c8c81053502ce1848303012603fc2e582330165031603480b70122015c18283090826016400780d50172060c0628097029201ac06380050606009428d809301fe172c07a86eb0e7e19e43a5870f08aa07ec27a8192816f01a402c80c7061200140078cad01aa02e40c180cb016e03dc08040cb860e0c242a7843d046a190c391829313fd02de00780d501720c0c23983050a0e049c1ab8be080d301640688059018e0c24002830500ea011420c8265009e1bb4006809701aa01a2035c05905ee01ac186800c80d70bdc17d829b00b2031c1848005060e0094022811102960244275825700d603bc21e86430eb61bc439187150d2610941688144812302fc656406986120c1420c804f0cf61c440fd80cb05aa171c2c3406780d20a1c03340598726077405b8091018e0c240028303060e040c02c805502a627fa02cc309000a0c1c5498a7100b20a4c5a681170651040e53f8a7d02a629b205bc305060e02dc1d24091860a0c1c04880d5074902462548305001e0c1c0128207074a040c5f980908207015c0638309000a11cc234846f060e00942278447089a02746ad84e90a66190c07ac3090606172c1fb87428167) (q (ReplayFast.packedGroup 5 0x2e001894b001600245018479014e018c0ca806d108a018c502801b001d002e0958a1080070004002800b0026006400a800300521214006801d006a07dc6f38856803b00343c5834d0116022452340038016006400a8029060a000c006806f00422d0401388ad10560fe401a8d208033004c0058003003e003401088a50096000402a806b00c2022c1bf8a11034a028c02e401580c6002a009c01300062802009c481000628aa005c07100cd000e0048003000e00bc5018271001900266bf800780020012001c001000a00bc001800d0012019a001c00b005e28140038003114a003442280a71bce2d0400c81a50cd5003e2ef8033001a379c4d5400b805e019a003c001005e0152001c02f000600840064003800635fc0018a02800300c4000803b015a001c02b40038016000a003c03100a2001c018801d00020c2400188ab0016003c0168a25109625440198c85005608dc00980231479001e003803100060ad401d4007806200ac01b803d0062005414a8001000600ec51284c3000e17545e540158002009451e8015147500f60008a40806f000451a4031800235fc50180011afe2c4a00fc0310019007600f8051010a37ba009c00d0026321402882370432000450a8a35006e2902009c3b3097e009401e80130062281403289ab0082282a009c3b3007a0c2425f8001007e121c51a801d002628ea020c041002500f60128a131402289c4d78245004a0a4c51682191466087c21885d50ba231641024031829e003c02f4007800e01fa00ec007003900b60038276804f001c03c4021800e01ea009c007021100460038210801f001c007400b8352001e0058043000e044c018803d004e01140148a0510ba38bc019814f0add002e02480310086283c018804300a6004401e81950042009c00588451416004c452802d12260f440ad894a8027009c01980310086008400880130099014e01e8011032a00c40218021004e004c0058845141600cc05088a5009b04fc0b58a10809311f4021800707660014504404580c600f6021803d000e0ecc0028a028087001c1d98027022201f40038113010500f60188d7e8043176c01080070766001453a4021800e00840898a12804311fc24080210062012c5374021800e0ecc00280208063001c1d98004804312045378027090200e442d8033000e0044009847d14f205ac53d85df0322006c4898960800f001c2ed803d004e001c01880e300022544010833b100500f62438007806200f40288031007a001c0718daa800f010c0138031007a01040088007108a011406f8a10808b00340138111052e011450280ab0fc6047c4524045852e) (ReplayFast.packedGroup 3 0x200144f880070012000c589800a8007000c0318bf10015000e005800300720034007808f022a0044182816b0209004600684b50209003e00b8011063d002e033800b0026003c5028015172a282a005c00b14010056009800b0006070a009c04f00cd003e0318066801700040048003001628340098965150e08941ed800f140a00542138d0d18fe28442ea84950b2203f416188bc802b00040048013150e002c506800312ca0f6c5ab400f8002002c0048013000628344b28225001e2a1a009c00b141a000c0238063005201b4422800d1296029c6f383db01f626aa007c3db1a25))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22857 : (runProg 6 (evenMask 217) (s22857,get4 s22857 0) p22857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h67 h77 h82 h85 h89 h110 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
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
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s22857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5441,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1221 32),(R (R Z7491 u18 18) u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2205,Z3665⟩,⟨⟨(R Z269 u5 5),Z6891,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1450 96),(R Z7592 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u51 (R u49 Z2579 49) 51),Z4042⟩,⟨⟨Z497,(R (R Z7086 u18 18) u82 82),Z497,Z497⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7757 u116 116),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z3046 u115 115),Z4450⟩,⟨⟨Z749,Z7249,Z749,Z749⟩,Z1934,Z3384,Z4930⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6425 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R (R (R Z7520 u18 18) u82 82) u89 89),Z1307,Z1307⟩,(R u48 Z2255 48),Z3710⟩,⟨⟨Z317,(R Z6927 u118 118),Z317,Z317⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7613 u118 118),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R (R Z2759 u50 50) u53 53),Z4146⟩,⟨⟨(R Z534 u9 9),(R (R Z7122 u89 89) u116 116),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1752,(R Z7821 u116 116),Z1752,Z1752⟩,Z3108,Z4534⟩,⟨⟨(R u51 Z954 51),(R (R Z7278 u116 116) u118 118),(R u51 Z954 51),(R u51 Z954 51)⟩,(R u119 Z2019 119),Z3445,Z5116⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6766,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1372,(R (R Z7538 u18 18) u82 82),Z1372,Z1372⟩,(R u112 (R u110 Z2376 110) 112),Z3848⟩,⟨⟨(R Z352 u67 67),(R Z6965 u116 116),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1556 96),(R Z7697 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2930 113),Z4234⟩,⟨⟨Z587,(R Z7166 u118 118),Z587,Z587⟩,(R u51 Z1785 51),(R Z3182 u46 46),Z4654⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z7322,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2116,Z3524,Z5220⟩⟩,⟨⟨⟨Z186,(R Z6812 u116 116),Z186,Z186⟩,⟨(R Z1408 u89 89),(R (R (R Z7558 u18 18) u82 82) u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2411 48),Z3877⟩,⟨⟨(R u65 Z434 65),(R Z7010 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1600 96),(R (R Z7725 u89 89) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2988,Z4358⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),(R Z7216 u89 89),(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,Z1873,Z3319,Z4714⟩,⟨⟨(R u21 Z1159 21),Z7354,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R Z2162 u46 46),Z3613,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5492,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1236 96),(R (R (R Z7495 u18 18) u82 82) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2211,Z3675⟩,⟨⟨Z286,Z6900,Z286,Z286⟩,⟨(R u96 Z1457 96),(R Z7599 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u51 Z2633 51),Z4078⟩,⟨⟨Z508,(R (R (R Z7090 u18 18) u82 82) u118 118),Z508,Z508⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7769,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3052,Z4470⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z7254,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,(R u110 Z1955 110),Z3394,Z5007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6714,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1333 u18 18),(R (R Z7524 u18 18) u82 82),(R Z1333 u18 18),(R Z1333 u18 18)⟩,(R u13 Z2310 13),Z3758⟩,⟨⟨(R Z322 u5 5),(R (R Z6949 u18 18) u82 82),(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1522 32),(R (R Z7618 u116 116) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u119 Z2833 119),Z4162⟩,⟨⟨Z545,Z7130,Z545,Z545⟩,Z1759,(R (R Z3130 u53 53) u57 57),Z4546⟩,⟨⟨Z967,Z7291,Z967,Z967⟩,(R u48 Z2035 48),Z3451,Z5196⟩⟩,⟨⟨⟨Z153,(R (R Z6796 u18 18) u82 82),Z153,Z153⟩,⟨Z1376,(R (R Z7543 u18 18) u82 82),Z1376,Z1376⟩,(R u112 (R u110 Z2386 110) 112),Z3860⟩,⟨⟨Z360,(R (R Z6986 u89 89) u116 116),Z360,Z360⟩,⟨(R u96 Z1560 96),(R Z7704 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2958,Z4286⟩,⟨⟨Z593,Z7178,Z593,Z593⟩,(R (R Z1815 u67 67) u115 115),Z3211,Z4666⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7327 u118 118),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2131,Z3540,Z5240⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6837 u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1413,(R (R Z7565 u18 18) u82 82),Z1413,Z1413⟩,(R u113 Z2509 113),Z3881⟩,⟨⟨Z459,(R Z7024 u116 116),Z459,Z459⟩,⟨(R u96 Z1604 96),Z7739,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2997,Z4394⟩,⟨⟨(R u13 Z676 13),Z7220,(R u13 Z676 13),(R u13 Z676 13)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3324,Z4775⟩,⟨⟨(R u119 Z1181 119),Z7361,(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2170,Z3618,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1244 96),(R (R Z7500 u18 18) u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2235,Z3688⟩,⟨⟨Z296,Z6910,Z296,Z296⟩,⟨(R u21 (R u13 Z1474 13) 21),Z7604,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,(R u119 (R u113 Z2718 113) 119),Z4102⟩,⟨⟨Z512,(R Z7096 u89 89),Z512,Z512⟩,⟨Z1730,Z7781,Z1730,Z1730⟩,Z3066,Z4492⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7259 u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z1973 u104 104) u118 118),Z3418,Z5061⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6732,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7529 u18 18) u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u13 Z2315 13),Z3763⟩,⟨⟨Z335,(R (R (R Z6953 u18 18) u82 82) u116 116),Z335,Z335⟩,⟨(R u32 Z1532 32),(R Z7626 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u119 (R Z2838 u115 115) 119),Z4178⟩,⟨⟨Z557,(R Z7146 u116 116),Z557,Z557⟩,Z1763,Z3147,Z4602⟩,⟨⟨Z989,(R (R Z7311 u18 18) u82 82),Z989,Z989⟩,(R u48 Z2050 48),Z3456,Z5205⟩⟩,⟨⟨⟨Z162,(R (R (R Z6800 u18 18) u82 82) u116 116),Z162,Z162⟩,⟨Z1385,(R (R (R Z7547 u18 18) u82 82) u118 118),Z1385,Z1385⟩,(R u112 (R u110 Z2390 110) 112),Z3869⟩,⟨⟨Z378,Z6994,Z378,Z378⟩,⟨(R u32 Z1574 32),(R Z7710 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2967 u50 50) u57 57),Z4326⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z7206 u18 18) u82 82),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1822,(R u119 Z3252 119),Z4686⟩,⟨⟨(R u21 Z1105 21),(R Z7344 u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2136,Z3557,Z5251⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1420 32),(R Z7580 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2517 113),Z3990⟩,⟨⟨Z474,(R (R Z7039 u18 18) u82 82),Z474,Z474⟩,⟨(R u96 Z1608 96),Z7747,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3009,Z4404⟩,⟨⟨(R u110 Z715 110),Z7225,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1919,Z3328,Z4921⟩,⟨⟨(R u119 Z1193 119),(R Z7372 u118 118),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u110 Z2180 110),Z3635,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6237 u18 18) u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z7515 u18 18) u82 82) u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R Z2241 u111 111),Z3703⟩,⟨⟨Z305,Z6916,Z305,Z305⟩,⟨(R u21 (R u13 Z1486 13) 21),Z7609,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,Z2749,Z4130⟩,⟨⟨Z530,Z7104,Z530,Z530⟩,⟨(R (R Z1736 u33 33) u50 50),Z7801,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z3101 u108 108) u128 128),Z4514⟩,⟨⟨Z936,(R Z7266 u116 116),Z936,Z936⟩,(R Z1998 u55 55),Z3432,Z5090⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1363,(R (R (R Z7533 u18 18) u82 82) u116 116),Z1363,Z1363⟩,(R u110 Z2329 110),Z3823⟩,⟨⟨(R Z347 u67 67),(R (R Z6958 u18 18) u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z7691 u89 89) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R (R Z2892 u104 104) u116 116) u118 118) u128 128),Z4202⟩,⟨⟨(R Z563 u67 67),(R Z7153 u118 118),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u51 Z1773 51),Z3157,Z4618⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R (R Z7315 u18 18) u82 82) u118 118),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3517,Z5215⟩⟩,⟨⟨⟨Z180,(R (R Z6805 u18 18) u82 82),Z180,Z180⟩,⟨Z1403,(R (R (R (R Z7552 u18 18) u82 82) u116 116) u118 118),Z1403,Z1403⟩,(R u48 Z2406 48),Z3873⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6999,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1579 32),(R Z7717 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2983,Z4342⟩,⟨⟨(R u13 Z622 13),(R (R (R Z7210 u18 18) u82 82) u118 118),(R u13 Z622 13),(R u13 Z622 13)⟩,(R (R Z1866 u104 104) u108 108),(R u48 (R u32 Z3280 32) 48),Z4698⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7350 u89 89),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2145,Z3564,Z5255⟩⟩,⟨⟨⟨Z262,Z6868,Z262,Z262⟩,⟨(R u96 Z1440 96),(R Z7586 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2556 113),Z4024⟩,⟨⟨Z479,Z7055,Z479,Z479⟩,⟨(R u96 Z1645 96),Z7752,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3031,Z4434⟩,⟨⟨Z724,(R (R Z7243 u89 89) u118 118),Z724,Z724⟩,Z1924,Z3352,Z4925⟩,⟨⟨(R u32 Z1203 32),(R Z7386 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2189,Z3644,Z5304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z5455,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1229 96),(R (R Z7492 u18 18) u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2208,Z3666⟩,⟨⟨(R Z270 u5 5),Z6892,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1451 96),Z7594,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u51 (R u49 Z2589 49) 51),Z4050⟩,⟨⟨Z498,(R (R Z7087 u18 18) u82 82),Z498,Z498⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7760 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3047 u115 115),Z4452⟩,⟨⟨Z767,Z7250,Z767,Z767⟩,Z1943,Z3385,Z4934⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6427 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1311,(R (R (R Z7521 u18 18) u82 82) u89 89),Z1311,Z1311⟩,(R u48 Z2260 48),Z3716⟩,⟨⟨Z319,Z6931,Z319,Z319⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7615,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u119 Z2821 119),Z4150⟩,⟨⟨(R Z536 u9 9),(R (R Z7123 u89 89) u118 118),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1755,(R Z7826 u118 118),Z1755,Z1755⟩,Z3109,Z4536⟩,⟨⟨(R u51 Z955 51),(R Z7280 u116 116),(R u51 Z955 51),(R u51 Z955 51)⟩,(R u119 Z2022 119),Z3446,Z5122⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1373,(R (R Z7539 u18 18) u82 82),Z1373,Z1373⟩,(R u112 (R u110 Z2377 110) 112),Z3849⟩,⟨⟨Z353,(R Z6966 u118 118),Z353,Z353⟩,⟨(R u96 Z1557 96),(R (R Z7699 u89 89) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2933 113),Z4246⟩,⟨⟨Z588,Z7172,Z588,Z588⟩,(R Z1787 u33 33),(R Z3184 u46 46),Z4656⟩,⟨⟨(R u21 Z1044 21),Z7323,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2122,Z3525,Z5233⟩⟩,⟨⟨⟨Z187,(R Z6813 u118 118),Z187,Z187⟩,⟨(R Z1409 u89 89),(R (R (R Z7559 u18 18) u82 82) u118 118),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 (R Z2471 u46 46) 48),Z3878⟩,⟨⟨(R u65 Z441 65),(R Z7011 u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1601 96),(R (R Z7726 u89 89) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2993,Z4362⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z7217,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,(R (R Z1892 u33 33) u53 53),Z3320,Z4730⟩,⟨⟨(R u21 Z1160 21),Z7355,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u110 Z2167 110),Z3614,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1238 96),(R (R (R Z7496 u18 18) u82 82) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2229,Z3677⟩,⟨⟨Z289,(R (R Z6903 u18 18) u82 82),Z289,Z289⟩,⟨(R u96 Z1458 96),(R Z7600 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u51 Z2634 51),Z4080⟩,⟨⟨Z509,(R (R Z7092 u18 18) u82 82),Z509,Z509⟩,⟨Z1712,(R Z7770 u116 116),Z1712,Z1712⟩,Z3054,Z4478⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z7255,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z1957,Z3395,Z5057⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6717 u18 18) u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1349,(R (R (R Z7525 u18 18) u82 82) u116 116),Z1349,Z1349⟩,Z2312,Z3759⟩,⟨⟨(R Z326 u5 5),(R (R Z6950 u18 18) u82 82),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1523 32),(R Z7620 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u119 (R Z2834 u115 115) 119),Z4166⟩,⟨⟨Z548,(R Z7132 u118 118),Z548,Z548⟩,Z1760,(R (R Z3131 u53 53) u57 57),Z4550⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z7307 u18 18) u82 82),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R u48 Z2039 48),Z3452,Z5197⟩⟩,⟨⟨⟨Z154,(R (R Z6797 u18 18) u82 82),Z154,Z154⟩,⟨Z1377,(R (R Z7544 u18 18) u82 82),Z1377,Z1377⟩,(R u112 (R u110 Z2387 110) 112),Z3861⟩,⟨⟨Z374,(R (R Z6987 u89 89) u118 118),Z374,Z374⟩,⟨Z1570,(R Z7705 u89 89),Z1570,Z1570⟩,Z2959,Z4294⟩,⟨⟨Z599,(R (R Z7202 u18 18) u82 82),Z599,Z599⟩,(R (R Z1817 u67 67) u115 115),(R Z3235 u55 55),Z4672⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7330,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2133,Z3543,Z5241⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6846,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1414 32),(R (R Z7566 u18 18) u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2510 113),Z3882⟩,⟨⟨Z470,(R Z7025 u116 116),Z470,Z470⟩,⟨(R u96 Z1605 96),Z7740,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2999,Z4396⟩,⟨⟨(R u13 Z677 13),(R Z7221 u116 116),(R u13 Z677 13),(R u13 Z677 13)⟩,Z1906,Z3325,Z4782⟩,⟨⟨(R u119 Z1184 119),Z7362,(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2171,Z3619,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1245 96),(R (R (R Z7512 u18 18) u82 82) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R Z2236 u108 108) u111 111),Z3697⟩,⟨⟨Z298,(R Z6911 u116 116),Z298,Z298⟩,⟨(R u21 (R u13 Z1483 13) 21),Z7605,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,(R u119 (R u113 Z2719 113) 119),Z4104⟩,⟨⟨Z518,Z7099,Z518,Z518⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7782 u116 116) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3075,Z4494⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7260 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1977,Z3424,Z5062⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6734 u18 18) u82 82),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7530 u18 18) u82 82),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R Z2316 u46 46),Z3764⟩,⟨⟨Z336,(R (R (R Z6954 u18 18) u82 82) u118 118),Z336,Z336⟩,⟨(R u32 Z1533 32),Z7631,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u119 (R Z2839 u115 115) 119),Z4182⟩,⟨⟨(R Z559 u67 67),(R Z7147 u118 118),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1765,Z3152,Z4606⟩,⟨⟨Z1021,(R (R Z7312 u18 18) u82 82),Z1021,Z1021⟩,Z2083,Z3458,Z5211⟩⟩,⟨⟨⟨Z163,(R (R (R Z6801 u18 18) u82 82) u118 118),Z163,Z163⟩,⟨Z1394,(R (R Z7549 u18 18) u82 82),Z1394,Z1394⟩,(R u110 Z2399 110),Z3870⟩,⟨⟨Z379,(R Z6995 u116 116),Z379,Z379⟩,⟨(R u32 Z1575 32),(R Z7711 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2970 u50 50) u57 57),Z4330⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7207 u18 18) u82 82),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1834,(R u119 Z3255 119),Z4692⟩,⟨⟨(R Z1121 u18 18),(R Z7346 u89 89),(R Z1121 u18 18),(R Z1121 u18 18)⟩,Z2138,Z3559,Z5252⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z6862,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1430 32),(R Z7581 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2518 113),Z3998⟩,⟨⟨Z476,Z7040,Z476,Z476⟩,⟨(R u32 Z1642 32),(R Z7748 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u51 Z3016 51),Z4414⟩,⟨⟨(R u110 Z716 110),Z7226,(R u110 Z716 110),(R u110 Z716 110)⟩,Z1920,Z3331,Z4922⟩,⟨⟨(R u119 Z1194 119),(R Z7378 u118 118),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u110 Z2181 110),Z3637,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6349 u18 18) u82 82),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R (R Z7516 u18 18) u82 82) u89 89) u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2243 48),Z3704⟩,⟨⟨Z307,(R (R Z6918 u18 18) u82 82),Z307,Z307⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7610,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2750,Z4134⟩,⟨⟨Z531,Z7105,Z531,Z531⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7806 u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4518⟩,⟨⟨Z941,(R Z7267 u118 118),Z941,Z941⟩,(R Z2002 u55 55),Z3433,Z5091⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6750 u18 18) u82 82),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1364,(R (R (R Z7534 u18 18) u82 82) u118 118),Z1364,Z1364⟩,Z2338,Z3830⟩,⟨⟨(R Z348 u67 67),(R Z6960 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1547 96),(R (R Z7692 u89 89) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2921 113),Z4210⟩,⟨⟨(R Z564 u67 67),(R (R Z7158 u116 116) u118 118),(R Z564 u67 67),(R Z564 u67 67)⟩,(R u51 Z1775 51),Z3158,Z4628⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z7317 u18 18) u82 82),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3519,Z5217⟩⟩,⟨⟨⟨Z183,(R Z6807 u89 89),Z183,Z183⟩,⟨Z1404,(R (R (R Z7554 u18 18) u82 82) u116 116),Z1404,Z1404⟩,(R u48 Z2407 48),Z3874⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z7000,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1581 32),(R (R (R Z7718 u89 89) u116 116) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2984,Z4346⟩,⟨⟨(R u13 Z628 13),(R (R Z7212 u18 18) u82 82),(R u13 Z628 13),(R u13 Z628 13)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),(R u48 (R u32 Z3283 32) 48),Z4700⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7351 u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2146,Z3566,Z5256⟩⟩,⟨⟨⟨Z263,(R Z6877 u118 118),Z263,Z263⟩,⟨(R u96 Z1444 96),(R Z7587 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R (R Z2574 u82 82) u116 116) u118 118),Z4028⟩,⟨⟨(R Z483 u9 9),(R (R Z7082 u18 18) u82 82),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1648 96),Z7753,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3032,Z4442⟩,⟨⟨(R u13 Z735 13),(R Z7246 u89 89),(R u13 Z735 13),(R u13 Z735 13)⟩,Z1927,Z3375,Z4926⟩,⟨⟨(R u32 Z1209 32),(R Z7387 u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2202,Z3649,Z5308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5459,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1232 96),(R (R Z7493 u18 18) u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2209,Z3668⟩,⟨⟨(R Z272 u5 5),(R Z6896 u118 118),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1452 96),Z7597,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u51 (R u49 Z2590 49) 51),Z4062⟩,⟨⟨Z506,(R (R Z7088 u18 18) u82 82),Z506,Z506⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7761 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3049 u115 115),Z4458⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z7251 u116 116),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1948 u46 46),Z3388,Z4935⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6581 u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1317,(R (R Z7522 u18 18) u82 82),Z1317,Z1317⟩,(R u48 Z2261 48),Z3733⟩,⟨⟨Z320,(R (R Z6946 u18 18) u82 82),Z320,Z320⟩,⟨Z1519,Z7616,Z1519,Z1519⟩,(R u119 Z2822 119),Z4154⟩,⟨⟨(R Z538 u9 9),(R Z7127 u89 89),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1756,(R (R Z7835 u116 116) u118 118),Z1756,Z1756⟩,Z3115,Z4538⟩,⟨⟨(R u51 Z956 51),(R Z7282 u116 116),(R u51 Z956 51),(R u51 Z956 51)⟩,(R (R Z2025 u104 104) u111 111),Z3447,Z5146⟩⟩,⟨⟨⟨Z141,(R (R Z6793 u18 18) u82 82),Z141,Z141⟩,⟨Z1374,(R (R (R Z7540 u18 18) u82 82) u116 116),Z1374,Z1374⟩,(R u112 (R u110 Z2378 110) 112),Z3854⟩,⟨⟨Z354,Z6968,Z354,Z354⟩,⟨(R u96 Z1558 96),(R (R Z7700 u89 89) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2936 113),Z4270⟩,⟨⟨Z590,(R (R Z7174 u18 18) u82 82),Z590,Z590⟩,Z1796,(R u110 Z3190 110),Z4658⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z7325,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,Z2125,Z3533,Z5235⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6815,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1410 u89 89),(R (R (R Z7560 u18 18) u82 82) u118 118),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2507 113),Z3879⟩,⟨⟨(R u65 Z447 65),(R Z7017 u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1602 96),Z7733,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2994,Z4366⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z7218,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3321,Z4769⟩,⟨⟨(R u21 Z1162 21),(R Z7357 u118 118),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u110 Z2168 110),Z3615,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5603,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1241 96),(R (R Z7498 u18 18) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2230,Z3680⟩,⟨⟨Z294,Z6907,Z294,Z294⟩,⟨Z1463,Z7602,Z1463,Z1463⟩,Z2646,Z4086⟩,⟨⟨Z510,(R (R Z7093 u18 18) u82 82),Z510,Z510⟩,⟨Z1723,Z7775,Z1723,Z1723⟩,Z3055,Z4486⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7256,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u110 Z1959 110),Z3397,Z5058⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1352,(R (R (R Z7526 u18 18) u82 82) u118 118),Z1352,Z1352⟩,(R u13 Z2313 13),Z3760⟩,⟨⟨Z328,(R (R Z6951 u18 18) u82 82),Z328,Z328⟩,⟨(R u32 Z1530 32),(R Z7621 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u119 (R Z2835 u115 115) 119),Z4170⟩,⟨⟨Z550,Z7135,Z550,Z550⟩,Z1761,Z3138,Z4570⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R (R Z7309 u18 18) u82 82) u89 89),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R u48 Z2045 48),Z3454,Z5201⟩⟩,⟨⟨⟨Z156,(R (R Z6798 u18 18) u82 82),Z156,Z156⟩,⟨Z1378,(R (R Z7545 u18 18) u82 82),Z1378,Z1378⟩,(R u112 (R u110 Z2388 110) 112),Z3866⟩,⟨⟨Z375,(R Z6989 u89 89),Z375,Z375⟩,⟨Z1572,(R (R Z7706 u89 89) u116 116),Z1572,Z1572⟩,Z2962,Z4306⟩,⟨⟨(R Z612 u80 80),(R (R (R Z7204 u18 18) u82 82) u89 89),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1818,(R Z3236 u55 55),Z4674⟩,⟨⟨Z1095,Z7331,Z1095,Z1095⟩,Z2134,Z3553,Z5242⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6857 u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1418 32),(R Z7578 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2515 113),Z3886⟩,⟨⟨Z471,(R Z7028 u118 118),Z471,Z471⟩,⟨(R u96 Z1606 96),Z7741,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u51 Z3004 51),Z4400⟩,⟨⟨(R Z697 u46 46),(R Z7222 u118 118),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1911,Z3326,Z4854⟩,⟨⟨Z1191,(R Z7364 u116 116),Z1191,Z1191⟩,Z2172,Z3620,Z5281⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5740,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u96 Z1247 96),(R (R (R Z7513 u18 18) u82 82) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2237 u108 108) u111 111),Z3699⟩,⟨⟨Z299,(R Z6912 u118 118),Z299,Z299⟩,⟨(R u21 Z1484 21),(R Z7606 u116 116),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u113 Z2724 113),Z4122⟩,⟨⟨Z522,(R Z7101 u116 116),Z522,Z522⟩,⟨(R Z1734 u33 33),(R Z7784 u116 116),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z3078,Z4496⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7263,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1981,Z3427,Z5064⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z7531 u18 18) u82 82),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u110 Z2326 110),Z3810⟩,⟨⟨Z341,(R (R Z6956 u18 18) u82 82),Z341,Z341⟩,⟨(R u32 Z1534 32),(R Z7689 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2840,Z4186⟩,⟨⟨(R Z560 u67 67),Z7150,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1770,Z3153,Z4610⟩,⟨⟨Z1023,(R (R Z7313 u18 18) u82 82),Z1023,Z1023⟩,Z2084,Z3460,Z5213⟩⟩,⟨⟨⟨Z165,(R (R Z6803 u18 18) u82 82),Z165,Z165⟩,⟨Z1395,(R (R Z7550 u18 18) u82 82),Z1395,Z1395⟩,(R u48 Z2402 48),Z3871⟩,⟨⟨Z380,(R Z6996 u118 118),Z380,Z380⟩,⟨(R u32 Z1577 32),(R (R Z7712 u89 89) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2971 u50 50) u57 57),Z4334⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7208 u18 18) u82 82),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1848,(R (R Z3260 u111 111) u128 128),Z4694⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7347 u89 89) u116 116),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2140,Z3560,Z5253⟩⟩,⟨⟨⟨Z247,(R Z6864 u118 118),Z247,Z247⟩,⟨(R u32 Z1431 32),(R (R Z7582 u89 89) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2519 113),Z4006⟩,⟨⟨Z477,Z7043,Z477,Z477⟩,⟨(R u96 Z1643 96),(R Z7749 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3018,Z4422⟩,⟨⟨(R u110 Z717 110),(R Z7238 u89 89),(R u110 Z717 110),(R u110 Z717 110)⟩,Z1922,Z3333,Z4923⟩,⟨⟨(R Z1195 u85 85),(R (R Z7383 u116 116) u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2182,Z3639,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z6359 u18 18) u82 82) u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R (R Z7517 u18 18) u82 82) u89 89) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2247 48),Z3706⟩,⟨⟨Z308,Z6919,Z308,Z308⟩,⟨(R (R Z1514 u85 85) u89 89),Z7611,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2754,Z4138⟩,⟨⟨Z532,Z7106,Z532,Z532⟩,⟨Z1749,(R Z7811 u118 118),Z1749,Z1749⟩,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4526⟩,⟨⟨(R u51 Z945 51),Z7269,(R u51 Z945 51),(R u51 Z945 51)⟩,(R u119 Z2015 119),Z3434,Z5093⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6754,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1368,(R (R Z7536 u18 18) u82 82),Z1368,Z1368⟩,(R (R Z2347 u77 77) u111 111),Z3831⟩,⟨⟨(R Z349 u67 67),Z6962,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1548 96),(R Z7695 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2924 113),Z4212⟩,⟨⟨Z565,(R Z7161 u116 116),Z565,Z565⟩,(R u51 Z1782 51),Z3163,Z4630⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z7318 u18 18) u82 82),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,Z2110,Z3521,Z5218⟩⟩,⟨⟨⟨Z184,Z6808,Z184,Z184⟩,⟨Z1406,(R (R (R Z7555 u18 18) u82 82) u116 116),Z1406,Z1406⟩,(R u48 Z2409 48),Z3875⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z7004 u118 118),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1582 32),(R (R Z7721 u89 89) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2985,Z4350⟩,⟨⟨(R u13 Z634 13),(R (R Z7213 u18 18) u82 82),(R u13 Z634 13),(R u13 Z634 13)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),(R u48 (R u32 Z3284 32) 48),Z4702⟩,⟨⟨Z1148,(R Z7352 u89 89),Z1148,Z1148⟩,Z2156,Z3572,Z5257⟩⟩,⟨⟨⟨Z264,(R (R Z6887 u18 18) u82 82),Z264,Z264⟩,⟨(R u96 Z1445 96),Z7589,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u51 (R u49 Z2577 49) 51),Z4030⟩,⟨⟨(R Z484 u9 9),(R (R (R Z7084 u18 18) u82 82) u89 89),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z7754 u116 116) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3035,Z4444⟩,⟨⟨(R u13 Z736 13),(R Z7247 u89 89),(R u13 Z736 13),(R u13 Z736 13)⟩,Z1930,Z3378,Z4927⟩,⟨⟨(R u32 Z1212 32),(R Z7391 u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2203,Z3651,Z5436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1235 96),(R (R Z7494 u18 18) u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2210,Z3670⟩,⟨⟨Z275,Z6898,Z275,Z275⟩,⟨(R u96 Z1456 96),Z7598,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u51 (R u49 Z2591 49) 51),Z4070⟩,⟨⟨Z507,(R (R (R Z7089 u18 18) u82 82) u116 116),Z507,Z507⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7762 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3051 u115 115),Z4462⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z7252 u118 118),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,(R Z1950 u46 46),Z3392,Z4985⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6583 u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1328 u18 18),(R (R Z7523 u18 18) u82 82),(R Z1328 u18 18),(R Z1328 u18 18)⟩,Z2295,Z3756⟩,⟨⟨(R Z321 u5 5),(R (R (R Z6948 u18 18) u82 82) u89 89),(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1520 32),Z7617,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 Z2827 119),Z4158⟩,⟨⟨Z544,Z7129,Z544,Z544⟩,⟨Z1758,(R Z7840 u116 116),Z1758,Z1758⟩,(R (R Z3127 u53 53) u57 57),Z4542⟩,⟨⟨(R Z957 u17 17),(R Z7284 u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u48 Z2032 48),Z3449,Z5195⟩⟩,⟨⟨⟨Z152,(R (R (R Z6795 u18 18) u82 82) u89 89),Z152,Z152⟩,⟨Z1375,(R (R (R Z7541 u18 18) u82 82) u118 118),Z1375,Z1375⟩,(R u112 (R u110 Z2385 110) 112),Z3859⟩,⟨⟨Z359,Z6969,Z359,Z359⟩,⟨(R u96 Z1559 96),(R Z7703 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2946,Z4278⟩,⟨⟨Z591,Z7175,Z591,Z591⟩,(R (R Z1814 u67 67) u115 115),(R u110 Z3194 110),Z4662⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7326 u116 116),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2130,Z3536,Z5236⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z6833 u89 89) u116 116),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1412 u89 89),(R (R Z7564 u18 18) u82 82),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u113 Z2508 113),Z3880⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z7019,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1603 96),Z7734,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2996,Z4386⟩,⟨⟨Z671,Z7219,Z671,Z671⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3323,Z4773⟩,⟨⟨(R Z1173 u55 55),Z7359,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u110 Z2169 110),Z3617,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5658,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),(R (R Z7499 u18 18) u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2231,Z3684⟩,⟨⟨Z295,Z6909,Z295,Z295⟩,⟨Z1466,Z7603,Z1466,Z1466⟩,Z2647,Z4094⟩,⟨⟨Z511,(R (R Z7094 u18 18) u82 82),Z511,Z511⟩,⟨Z1727,(R Z7776 u116 116),Z1727,Z1727⟩,Z3056,Z4488⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7257,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u110 Z1968 110),Z3417,Z5060⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7528 u18 18) u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u13 Z2314 13),Z3761⟩,⟨⟨Z334,(R (R Z6952 u18 18) u82 82),Z334,Z334⟩,⟨(R u32 Z1531 32),(R Z7622 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u119 (R Z2836 u115 115) 119),Z4174⟩,⟨⟨Z554,Z7136,Z554,Z554⟩,Z1762,Z3144,Z4594⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7310 u18 18) u82 82),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R u48 Z2048 48),Z3455,Z5203⟩⟩,⟨⟨⟨Z160,(R (R Z6799 u18 18) u82 82),Z160,Z160⟩,⟨Z1379,(R (R (R Z7546 u18 18) u82 82) u116 116),Z1379,Z1379⟩,(R u112 (R u110 Z2389 110) 112),Z3868⟩,⟨⟨Z377,(R Z6991 u89 89),Z377,Z377⟩,⟨(R u32 Z1573 32),(R (R Z7707 u89 89) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2965,Z4318⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7205 u18 18) u82 82),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1821,(R u119 Z3248 119),Z4680⟩,⟨⟨(R u21 Z1099 21),(R Z7343 u89 89),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2135,Z3555,Z5249⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6858 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1419 32),(R Z7579 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2516 113),Z3978⟩,⟨⟨Z472,(R Z7030 u118 118),Z472,Z472⟩,⟨(R u96 Z1607 96),Z7746,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3005,Z4402⟩,⟨⟨Z714,Z7224,Z714,Z714⟩,Z1918,Z3327,Z4904⟩,⟨⟨(R u119 Z1192 119),(R Z7371 u116 116),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u110 Z2179 110),Z3632,Z5282⟩⟩⟩,⟨⟨⟨⟨Z35,Z5745,Z35,Z35⟩,⟨Z1255,(R (R (R Z7514 u18 18) u82 82) u89 89),Z1255,Z1255⟩,(R (R Z2238 u108 108) u111 111),Z3701⟩,⟨⟨Z300,Z6915,Z300,Z300⟩,⟨(R u13 Z1485 13),(R Z7607 u118 118),(R u13 Z1485 13),(R u13 Z1485 13)⟩,Z2748,Z4126⟩,⟨⟨Z529,(R Z7102 u118 118),Z529,Z529⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7785 u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7265,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1990,Z3428,Z5073⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6740,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,(R (R Z7532 u18 18) u82 82),Z1360,Z1360⟩,(R u110 Z2327 110),Z3813⟩,⟨⟨Z346,(R (R Z6957 u18 18) u82 82),Z346,Z346⟩,⟨(R u32 Z1535 32),(R Z7690 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2865 u55 55),Z4194⟩,⟨⟨(R Z562 u67 67),Z7151,(R Z562 u67 67),(R Z562 u67 67)⟩,(R u51 Z1771 51),Z3156,Z4614⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z7314 u18 18) u82 82) u116 116),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3503,Z5214⟩⟩,⟨⟨⟨Z179,(R (R Z6804 u18 18) u82 82),Z179,Z179⟩,⟨Z1396,(R (R Z7551 u18 18) u82 82),Z1396,Z1396⟩,(R u48 Z2403 48),Z3872⟩,⟨⟨Z391,Z6998,Z391,Z391⟩,⟨(R u32 Z1578 32),(R Z7716 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2982,Z4338⟩,⟨⟨(R u13 Z621 13),(R (R (R Z7209 u18 18) u82 82) u116 116),(R u13 Z621 13),(R u13 Z621 13)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),(R u48 (R u32 Z3274 32) 48),Z4696⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z7348 u89 89) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2144,Z3561,Z5254⟩⟩,⟨⟨⟨Z261,Z6866,Z261,Z261⟩,⟨(R u32 Z1432 32),(R (R Z7583 u89 89) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R u113 Z2521 113) u115 115),Z4014⟩,⟨⟨Z478,(R (R Z7054 u18 18) u82 82),Z478,Z478⟩,⟨(R u96 Z1644 96),Z7751,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u51 Z3019 51),Z4426⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z7242 u89 89) u116 116),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1923,Z3335,Z4924⟩,⟨⟨Z1201,(R Z7385 u116 116),Z1201,Z1201⟩,(R Z2186 u108 108),Z3641,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6365 u18 18) u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7519 u18 18) u82 82) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2254 48),Z3708⟩,⟨⟨Z310,(R Z6921 u89 89),Z310,Z310⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7612 u116 116),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R (R Z2757 u50 50) u53 53),Z4142⟩,⟨⟨(R Z533 u9 9),(R Z7118 u89 89),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1750,Z7816,Z1750,Z1750⟩,Z3105,Z4530⟩,⟨⟨(R u51 Z946 51),Z7271,(R u51 Z946 51),(R u51 Z946 51)⟩,Z2016,Z3443,Z5100⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6765 u18 18) u82 82),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1371,(R (R Z7537 u18 18) u82 82),Z1371,Z1371⟩,(R u112 (R u110 Z2375 110) 112),Z3842⟩,⟨⟨(R Z351 u67 67),Z6963,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1549 96),(R Z7696 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2927 113),Z4218⟩,⟨⟨Z567,(R Z7162 u116 116),Z567,Z567⟩,Z1783,(R Z3181 u46 46),Z4652⟩,⟨⟨(R Z1040 u116 116),(R (R Z7319 u18 18) u82 82),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2113,Z3522,Z5219⟩⟩,⟨⟨⟨Z185,Z6810,Z185,Z185⟩,⟨(R Z1407 u89 89),(R (R (R Z7556 u18 18) u82 82) u116 116),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2410 48),Z3876⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z7009,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1599 96),(R (R Z7722 u89 89) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2986,Z4354⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),(R (R Z7214 u18 18) u82 82),(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,Z1871,Z3317,Z4706⟩,⟨⟨(R u21 Z1151 21),Z7353,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2159 u46 46),Z3578,Z5260⟩⟩,⟨⟨⟨Z267,(R Z6890 u89 89),Z267,Z267⟩,⟨(R u96 Z1446 96),Z7590,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u51 (R u49 Z2578 49) 51),Z4032⟩,⟨⟨Z489,(R (R Z7085 u18 18) u82 82),Z489,Z489⟩,⟨(R u96 Z1652 96),(R Z7756 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3044,Z4446⟩,⟨⟨(R u13 Z737 13),Z7248,(R u13 Z737 13),(R u13 Z737 13)⟩,Z1931,Z3380,Z4928⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7490 u18 18) u82 82) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2204,Z3661,Z5440⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22857 ok22857)
