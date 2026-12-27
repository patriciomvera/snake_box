import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s40447 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 9445872510601273245884) (lf 115457848393736) (lf 286731)) (node (lf 1026919682362613892) (lf 1116971880478695440) (lf 1062960573874798630) (lf 1026919682362613892)) (node (lf 96718788214909369626001440) (lf 7822131141761518780444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 725156514947497992) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797121270329483274) (lf 3424537) (lf 1062960572129968140) (lf 9887797121270329483274)) (node (lf 11068316686594672459788) (lf 1116979577059827742) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119860593516738) (lf 7895990176750040891422) (lf 119860593516738) (lf 119860593516738)) (node (lf 136904835915945) (lf 1157516373229092878) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1728659) (lf 3293511) (lf 1098968476816801812) (lf 1728659)) (node (lf 16308936851) (lf 1117002666804314179) (lf 16308936851) (lf 16308936851)) (node (lf 120410953392339) (lf 8855419032465845207080) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057856721) (lf 141303082745882) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10404369013426501148682) (lf 3539313) (lf 1098969576328445978) (lf 10404369013426501148682)) (node (lf 16711622825) (lf 7379409277394614468624) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 8043735281518988918842) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957162926262) (lf 1157562556476244038) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11208302727) (lf 2105599) (lf 6051171644292049518604) (lf 11208302727)) (node (lf 1035927981128999046) (lf 954846689523687448) (lf 129755660517446) (lf 1035927981128999046)) (node (lf 9445588753034933305504) (lf 6715398554930970476572) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 111061480046600) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582788) (lf 3178789) (lf 738668406630465550) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 918828887084392492) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 9297996769550045495326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255283307) (lf 88520752545812) (lf 8255283307) (lf 8255283307))) (node (node (lf 1252047979033067543) (lf 3539279) (lf 16509747220) (lf 1252047979033067543)) (node (lf 11363716797751741415444) (lf 963886874261880867) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134705007206611) (lf 9372080991117006307372) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 1157540563961659428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044242358287) (lf 3506553) (lf 127556905664538) (lf 17044242358287)) (node (lf 4094124061) (lf 7896107262643771342864) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 7896161336625625464904) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 1157554862176436328) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1188989886728962057) (lf 3514795) (lf 738667307118837772) (lf 1188989886728962057)) (node (lf 89464347826477860678565896) (lf 918820090991370268) (lf 134155988795496) (lf 89464347826477860678565896)) (node (lf 127008023060679) (lf 9150422815860589019164) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 141296639574028) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431687) (lf 3522857) (lf 8707610878401625505806) (lf 113809185431687)) (node (lf 12819226767) (lf 963865983540813870) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 9371927861033094037534) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127590605) (lf 137449758998548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026202252887867526) (lf 3539291) (lf 9224110709665224228886) (lf 7896026202252887867526)) (node (lf 12416639143) (lf 1135026961187029027) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151126) (lf 8043618184630142189620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 1157560355305472038) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140627843072142) (lf 3383707) (lf 108862657576996) (lf 8191210140627843072142)) (node (lf 16980091053) (lf 9150287705672744402968) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9372081008709192351820) (lf 8389369941) (lf 8389369941)) (node (lf 140204713140411) (lf 76974940848136) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 7379382255801213173892) (lf 3440913) (lf 8707610877302113878028) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 783713201077731358) (lf 1044950575827714130) (lf 6789194545579406164104)) (node (lf 12101460473106039095304) (lf 9298140883638609985564) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023655) (lf 1157540562351046668) (lf 2023655) (lf 2023655))) (node (node (lf 26939175837705) (lf 3473719) (lf 1044946173754671118) (lf 26939175837705)) (node (lf 7583703057) (lf 1116992771199516707) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 9150422822457658785832) (lf 7583965201) (lf 7583965201)) (node (lf 17114652847) (lf 1098966829831716886) (lf 17114652847) (lf 17114652847))) (node (node (lf 972865490711134344) (lf 3211625) (lf 137449020801046) (lf 972865490711134344)) (node (lf 3825655833) (lf 6198790635077291409424) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 8043744286519220420662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775538391) (lf 17248911468) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1315079681179164706) (lf 756683906732064784) (lf 9076897052742051069988) (lf 1315079681179164706)) (node (lf 17114325179) (lf 9371864807339775852568) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 9298239996915272777818) (lf 6376087639) (lf 6376087639)) (node (lf 68727732019261) (lf 8707538817509052563464) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1204357) (lf 14093889002893577470014) (lf 135249057988616) (lf 1204357)) (node (lf 10846928735012546469922) (lf 702645107102547992) (lf 8707809049979369701414) (lf 10846928735012546469922)) (node (lf 1564833) (lf 9150296715071022415900) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 88519813005320) (lf 778333) (lf 778333))) (node (node (lf 112709673787525) (lf 3195163) (lf 8707908114877520871436) (lf 112709673787525)) (node (lf 90673421238059478307602444) (lf 1144001175226966046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 6863008537417445982238) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136904835899561) (lf 1157533965415399438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 3457353) (lf 111061814788116) (lf 46732801187861)) (node (lf 16308986003) (lf 1080976068271767587) (lf 16308986003) (lf 16308986003)) (node (lf 120410953375891) (lf 9298239969427482083368) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 137449758998554) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237069845) (lf 3342709) (lf 1654810) (lf 51129237069845)) (node (lf 67624059232283) (lf 6862945479326081286160) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 8855419042361449857082) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393817) (lf 141302815080552) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13355835527) (lf 3162371) (lf 909805199449767948) (lf 13355835527)) (node (lf 31338833174565) (lf 1116976278525206552) (lf 14094516306) (lf 31338833174565)) (node (lf 1630403) (lf 6862999529118679597084) (lf 1630403) (lf 1630403)) (node (lf 1810593) (lf 1157552656710696968) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3309861) (lf 945833992576516110) (lf 25840603766799)) (node (lf 1360121175547961382) (lf 981891932693938220) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12322848423588720590862) (lf 9150485867354883948574) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930637) (lf 90170758299668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118207768879251) (lf 3277139) (lf 129755928952852) (lf 118207768879251)) (node (lf 12685058213) (lf 1117009263874179107) (lf 12685058213) (lf 12685058213)) (node (lf 134154915848402) (lf 9297996778346138517550) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905641320629) (lf 1157560355171254308) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 52228882915343) (lf 3219847) (lf 1126027458379579418) (lf 52228882915343)) (node (lf 8389107765) (lf 8043708236831480463376) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 9298122893429356281928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827377979499) (lf 1157562558757945448) (lf 69827377979499) (lf 69827377979499)))) (node (node (node (lf 110512261111943) (lf 3211529) (lf 945832893064888332) (lf 110512261111943)) (node (lf 128104447402149) (lf 963856087935901724) (lf 135255768875116) (lf 128104447402149)) (node (lf 127008023044231) (lf 8043681221830785957916) (lf 127008023044231) (lf 127008023044231)) (node (lf 133056343867586) (lf 141296639623180) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 113811198828687) (lf 3522861) (lf 13557153806) (lf 113811198828687)) (node (lf 11745419407) (lf 1116988373153112110) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 7379481348182792060968) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399366860) (lf 738678859641421846) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13745439023113) (lf 3440993) (lf 7748380190965030502422) (lf 13745439023113)) (node (lf 135802102669479) (lf 1135039055815114787) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 9298113875234985246772) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150688575524852891828) (lf 13288874054) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 270361) (lf 3506559) (lf 129753378816036) (lf 270361)) (node (lf 4228341807) (lf 7822131139562495524888) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 8855401042256591503444) (lf 8389369885) (lf 8389369885)) (node (lf 140204578857147) (lf 9224002615577585745928) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 7379454317793767399556) (lf 3178773) (lf 108861046964236) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 900806791725080606) (lf 1126027463748436072) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 9372080982320913285148) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1107974028415385612) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907356971112272592904) (lf 3350935) (lf 747680004065902612) (lf 82209907356971112272592904)) (node (lf 16174686383) (lf 1144014369366499382) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 8043681228427855724584) (lf 14027448465) (lf 14027448465)) (node (lf 139654084739246) (lf 90170758299674) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 17044376608779) (lf 3457387) (lf 1126010967584358422) (lf 17044376608779)) (node (lf 8120639541) (lf 9371630615761105649680) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 9371909859828724056118) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672183) (lf 17248993398) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 95119098552453) (lf 837748700024881168) (lf 13557350438) (lf 95119098552453)) (node (lf 12819226783) (lf 9372026936926361485336) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 9372081016405773746266) (lf 6376054863) (lf 6376054863)) (node (lf 114852675792889672658419772) (lf 111059801423880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1597587) (lf 17114816759) (lf 945866981549686792) (lf 1597587)) (node (lf 100617059377319) (lf 756688304778575896) (lf 8707908129171172032550) (lf 100617059377319)) (node (lf 1548449) (lf 7379454319987958022172) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 88519813054472) (lf 761937) (lf 761937))) (node (node (lf 95118293049477) (lf 3391773) (lf 738668406630416398) (lf 95118293049477)) (node (lf 12684992677) (lf 981891932425502760) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629963) (lf 7379535385880762466334) (lf 130306960629963) (lf 130306960629963)) (node (lf 132506789159081) (lf 1044923633766301710) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1243039680132513813) (lf 3440973) (lf 1098969576328445972) (lf 1243039680132513813)) (node (lf 133053390684306) (lf 1135019264605519939) (lf 133053390684306) (lf 133053390684306)) (node (lf 8929206032956583854226) (lf 9372080988917983051816) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023667) (lf 747687706754334756) (lf 2023667) (lf 2023667))) (node (node (lf 85837127663781805736280076) (lf 3277175) (lf 16375513114) (lf 85837127663781805736280076)) (node (lf 1548475) (lf 7379472327789397770256) (lf 1548475) (lf 1548475)) (node (lf 1794139) (lf 9150666026733141884986) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 141303754604662) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 7305658333200028598407) (lf 3260675) (lf 76967558938636) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 711654507528044572) (lf 16510435446) (lf 57727649128487)) (node (lf 47834058006599) (lf 9371765730346996776988) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 1157559253780561928) (lf 2105553) (lf 2105553))) (node (node (lf 43432789794827) (lf 3227943) (lf 909817294212071438) (lf 43432789794827)) (node (lf 1360121175480778766) (lf 1135001672419213347) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 114912858300615) (lf 7896161313535881281566) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314407980) (lf 2105364) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 118207768879239) (lf 3424597) (lf 1108015258624950292) (lf 118207768879239)) (node (lf 134702859460773) (lf 1144030862041055299) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 9150485876150976970798) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028053) (lf 111061815795750) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86440483642843358226989070) (lf 3375485) (lf 7305658340891777351716) (lf 86440483642843358226989070)) (node (lf 12685107381) (lf 9372026932528314974224) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 9372026963314640552008) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727732002875) (lf 1126029660020228204) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 92919001325701) (lf 3244301) (lf 90169349013516) (lf 92919001325701)) (node (lf 128105521160359) (lf 981891931620196380) (lf 137455463252086) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 9298077833243826683932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 747686058225090572) (lf 16443613413) (lf 16443613413))) (node (node (lf 927837191354318991) (lf 3457327) (lf 134149948997646) (lf 927837191354318991)) (node (lf 3288719401) (lf 954862082686738484) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 7379517376979811090472) (lf 5436465225) (lf 5436465225)) (node (lf 1135037413527748780) (lf 10805755926) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84626873552489231146975240) (lf 3539297) (lf 9224119716864478986262) (lf 84626873552489231146975240)) (node (lf 12282290327) (lf 1144046259834699888) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631447) (lf 8043618185729653817398) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827109511255) (lf 1654945) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319065) (lf 119859854393379) (lf 909835987386417188) (lf 1319065)) (node (lf 4228309023) (lf 7379517368183718068248) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 9150566962934502342742) (lf 14832853149) (lf 14832853149)) (node (lf 1144052860663316666) (lf 8559928836122088685576) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1155085) (lf 3162391) (lf 129751768203276) (lf 1155085)) (node (lf 12483674284) (lf 954849988058570782) (lf 8707908153360427843666) (lf 12483674284)) (node (lf 1044949476249747592) (lf 9150341752166807830558) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642281) (lf 141296773791758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79724190736521) (lf 3473729) (lf 90162369609748) (lf 79724190736521)) (node (lf 11879653521) (lf 981886979388424227) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 9371864816135868874792) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 2105370) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 3260781) (lf 111061680554010) (lf 50031738724379)) (node (lf 12416639157) (lf 6862891436130552741904) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 9372062982216054931510) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 1157540566243360838) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905424130181) (lf 927820693310562320) (lf 134151559610406) (lf 125905424130181)) (node (lf 516153) (lf 6346391615862070296604) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 9372081032898448162936) (lf 6375989279) (lf 6375989279)) (node (lf 139105067245805) (lf 91268592222216) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 11074117765) (lf 1056895) (lf 1126010966644834312) (lf 11074117765)) (node (lf 127005875364007) (lf 819738699561877528) (lf 9224480013630762303526) (lf 127005875364007)) (node (lf 2105529) (lf 7379472334386467536924) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 10805641224) (lf 1827037) (lf 1827037))) (node (node (lf 918820095555379332) (lf 3522845) (lf 82472901722126) (lf 918820095555379332)) (node (lf 15906349229) (lf 1144006672785104936) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629901) (lf 7896044219945569435678) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 1107974028549603342) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47832447000599) (lf 3408207) (lf 14093533204) (lf 47832447000599)) (node (lf 64324987297813) (lf 981897974504865827) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711230546) (lf 8043618180232095678508) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 891802896977936420) (lf 2007157) (lf 2007157))) (node (node (lf 120958896832669) (lf 3408249) (lf 1044943972181000218) (lf 120958896832669)) (node (lf 2056379) (lf 8043618164838932889616) (lf 2056379) (lf 2056379)) (node (lf 52232909905947) (lf 9371864833728054919240) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905641238713) (lf 1157552661676752978) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 891789696731086860) (lf 40134926016521)) (node (lf 89462576903014139050622984) (lf 837755297094647836) (lf 134154512400466) (lf 89462576903014139050622984)) (node (lf 1468220762355195970) (lf 7822257242551085383708) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 876579) (lf 1157562552315494408) (lf 876579) (lf 876579))) (node (node (lf 9961593097067841052682) (lf 3375401) (lf 9224110705267177717774) (lf 9961593097067841052682)) (node (lf 11879702695) (lf 918829986596020270) (lf 11879702695) (lf 11879702695)) (node (lf 114912858267791) (lf 9371909846634584522782) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 141302814277652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145159) (lf 3424599) (lf 6125057705276382412822) (lf 118209782145159)) (node (lf 11437260579666835849238) (lf 1135024762163740707) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426781003799) (lf 9372026949020989390894) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 1157552658723962918) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 855771900802154638) (lf 3473789) (lf 8707610890496253411364) (lf 855771900802154638)) (node (lf 12685058221) (lf 6198808653873847435288) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 9298113888429124780108) (lf 6241869901) (lf 6241869901)) (node (lf 69827243499579) (lf 1157562559697469558) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 110511187435657) (lf 3260687) (lf 91268860657676) (lf 110511187435657)) (node (lf 101716168319113) (lf 1134992876326379548) (lf 1126010970805583942) (lf 101716168319113)) (node (lf 44535120453641) (lf 9298113862040845713436) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 891801246301208588) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854093) (lf 3424565) (lf 7748524301755060109326) (lf 26939175854093)) (node (lf 3288702993) (lf 1135006070465789987) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 9371765736944066543656) (lf 7583965261) (lf 7583965261)) (node (lf 17114734799) (lf 1157540563022135318) (lf 17114734799) (lf 17114734799))) (node (node (lf 101715094462601) (lf 3260771) (lf 127553416003606) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 1144052852273938499) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 9371846809433940754486) (lf 135804116066455) (lf 135804116066455)) (node (lf 1684415537923154006) (lf 17248698450) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1351717) (lf 702640711203520528) (lf 1107996570014367780) (lf 1351717)) (node (lf 8523341855) (lf 7822320290746845429784) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 9372026971011221946454) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084845) (lf 9126969352) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 42334217707533) (lf 3293463) (lf 909835985775804428) (lf 42334217707533)) (node (lf 1417261) (lf 981871586225446942) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 8043555122140730982430) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 141296773840910) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252850312) (lf 3162439) (lf 747687700647411732) (lf 7674638256168252850312)) (node (lf 12282405011) (lf 954873077803057219) (lf 12282405011) (lf 12282405011)) (node (lf 12470404365078758056002) (lf 8043744278822639026216) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16175177961) (lf 17248632858) (lf 16175177961) (lf 16175177961))) (node (node (lf 50031738707979) (lf 3441009) (lf 1125990074983677978) (lf 50031738707979)) (node (lf 12416622761) (lf 9371648630159615164432) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 8855337977568157040698) (lf 5973286937) (lf 5973286937)) (node (lf 9372063017957968363734) (lf 1157554859894734918) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 125906229436549) (lf 963849490866397200) (lf 8707755006783841157158) (lf 125906229436549)) (node (lf 499761) (lf 6862900449926877265948) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 88520216551438) (lf 17114587355) (lf 17114587355)) (node (lf 9445872513900345131228) (lf 9076545756577952743432) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 548875) (lf 2089087) (lf 127552476479496) (lf 548875)) (node (lf 1026919682631049348) (lf 1134986279256350736) (lf 1098989370893828134) (lf 1026919682631049348)) (node (lf 1564861) (lf 7895918118056491204636) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1157502079175065608) (lf 17114587343) (lf 17114587343))) (node (node (lf 9887797121271134789642) (lf 3473689) (lf 1098989369148997644) (lf 9887797121271134789642)) (node (lf 11068532865974057410596) (lf 1116979577060089886) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1679437) (lf 8043564129339985739806) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 10805690382) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004497941) (lf 3342663) (lf 1125990074983677972) (lf 29139004497941)) (node (lf 12550856851) (lf 1135017065582231619) (lf 12550856851) (lf 12550856851)) (node (lf 118211795902611) (lf 9150566937645734903848) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445818463007429755056) (lf 134151224066074) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286173) (lf 3178869) (lf 1107976775717404698) (lf 1286173)) (node (lf 16711622809) (lf 7600770206279531741200) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 8043744288718243676218) (lf 14564384921) (lf 14564384921)) (node (lf 9372058511608756486326) (lf 115462278226002) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13355786375) (lf 2105597) (lf 6124958620587021942796) (lf 13355786375)) (node (lf 1035927981531652230) (lf 981868287690563608) (lf 134153707094086) (lf 1035927981531652230)) (node (lf 1597507) (lf 6862972507520915324956) (lf 1597507) (lf 1597507)) (node (lf 1810649) (lf 141300801273864) (lf 1810649) (lf 1810649))) (node (node (lf 1171471) (lf 3195173) (lf 747675606019424270) (lf 1171471)) (node (lf 8707709976289488437388) (lf 927836086473351212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298815628) (lf 9371783745845017919518) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 199019792793707) (lf 141297310679060) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 1252047979033116695) (lf 3162451) (lf 16778215444) (lf 1252047979033116695)) (node (lf 93091568025198314593222676) (lf 981901273039798307) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 7896026214343152943150) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1675407239156768852) (lf 1157552658589745188) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 34636696870935) (lf 3539321) (lf 1044950569250865178) (lf 34636696870935)) (node (lf 8389107771) (lf 8043681215233716191248) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 8043744296414825070664) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854497302006923448) (lf 1157559260223012968) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 747674506507796492) (lf 92918464454791)) (node (lf 97318121824421) (lf 927827290380328988) (lf 135255500439656) (lf 97318121824421)) (node (lf 118210990497927) (lf 9297996768450533867548) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 725162012774154252) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 3391789) (lf 9076545759876487626766) (lf 96217938927759)) (node (lf 1564847) (lf 981880382318559267) (lf 1564847) (lf 1564847)) (node (lf 13893197967) (lf 9372026940224896368670) (lf 13893197967) (lf 13893197967)) (node (lf 139104127590573) (lf 141304022384660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551489900678) (lf 3318163) (lf 91269531746326) (lf 7896026205551489900678)) (node (lf 12416639127) (lf 1135026965952036954) (lf 12416639127) (lf 12416639127)) (node (lf 119311441748167) (lf 7896107282434980642868) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040563618513108) (lf 1125991177113255974) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1318945) (lf 3408255) (lf 13557334052) (lf 1318945)) (node (lf 16980091037) (lf 6198817661073102192664) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 9150666037728258162766) (lf 6241820701) (lf 6241820701)) (node (lf 139105067229371) (lf 909804099669688328) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 7379454313395251101828) (lf 3457297) (lf 9002758782482003574796) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 819741998096760862) (lf 1062977068965134440) (lf 8560118009301034123428)) (node (lf 12101532535098593320968) (lf 9371927859933582409756) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1892551) (lf 1157552656979132428) (lf 1892551) (lf 1892551))) (node (node (lf 44531361882121) (lf 3522871) (lf 9076743918260092289038) (lf 44531361882121)) (node (lf 11879702701) (lf 1135007169977434147) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 7600959370658021179432) (lf 14027448525) (lf 14027448525)) (node (lf 15503843503) (lf 1157560354231730198) (lf 15503843503) (lf 15503843503))) (node (node (lf 972878685320454294) (lf 3260777) (lf 909835986446893078) (lf 972878685320454294)) (node (lf 8120639543) (lf 6862873421732043227152) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 8855401025763917086774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775538359) (lf 16375881844) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1315079681447600162) (lf 783705503086960656) (lf 9224471005331995918372) (lf 1315079681447600162)) (node (lf 12819292335) (lf 7896161310237346398232) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 9372026973210245202010) (lf 6376087631) (lf 6376087631)) (node (lf 68727329366109) (lf 747672307484540936) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634616894) (lf 137448081276936) (lf 1597573)) (node (lf 1324083581899038754) (lf 702645109250031640) (lf 9002956955159259398182) (lf 1324083581899038754)) (node (lf 2105535) (lf 9297870667660967264284) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 141296371138568) (lf 778329) (lf 778329))) (node (node (lf 95118293082253) (lf 3244315) (lf 9224416948942327840780) (lf 95118293082253)) (node (lf 11879686309) (lf 900812289283219496) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504204) (lf 7896026205547059920926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 128108474212521) (lf 111061480095758) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1243022086335823893) (lf 3490121) (lf 945847186716147732) (lf 1243022086335823893)) (node (lf 102266796671122) (lf 1080976068271767619) (lf 102266796671122) (lf 102266796671122)) (node (lf 133605092909203) (lf 9372026945722454507560) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007283) (lf 141304022384666) (lf 2007283) (lf 2007283))) (node (node (lf 33537051025421) (lf 3162487) (lf 14093533210) (lf 33537051025421)) (node (lf 67624193450011) (lf 7822176171160722800656) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 9150566947541339553850) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393785) (lf 141303083516012) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 7748272099076415275020) (lf 11208417415)) (node (lf 22542605918217) (lf 1134990677303123992) (lf 15570911336) (lf 22542605918217)) (node (lf 1663171) (lf 8043591149838238384156) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 1062938031873163272) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3326245) (lf 6125057700878335901710) (lf 43432789811215)) (node (lf 1360113478899384334) (lf 1080958476085461027) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1504246261309030414) (lf 8043699237328807100446) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 68727060930605) (lf 91270269943828) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985504407) (lf 3293523) (lf 137452510461972) (lf 100615985504407)) (node (lf 16443220149) (lf 1117009263874179139) (lf 16443220149) (lf 16443220149)) (node (lf 134155184283858) (lf 9371783754641110941742) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664576213) (lf 11141390374) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52231030431771) (lf 3244411) (lf 1099008059235991578) (lf 52231030431771)) (node (lf 4094009373) (lf 7896161305839299887120) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 9371909869724328706120) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 69827377979483) (lf 1099008062255956076) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 84122371432581) (lf 3293449) (lf 1062926485121351692) (lf 84122371432581)) (node (lf 97318121824393) (lf 963856087936163868) (lf 137454792163436) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 9371846795140289593372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906709733) (lf 738678858970333196) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206245908614) (lf 3359023) (lf 115458251046926) (lf 783713206245908614)) (node (lf 12819226767) (lf 1135002771930857507) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 8855220874082240544808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366828) (lf 1157515274254319638) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 48929945346057) (lf 3473761) (lf 8707610882799672016918) (lf 48929945346057)) (node (lf 12819292327) (lf 1135039055815114819) (lf 12819292327) (lf 12819292327)) (node (lf 119311441649815) (lf 8855419039062914973748) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 13288611910) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 270353) (lf 3539327) (lf 134151425392676) (lf 270353)) (node (lf 4228341791) (lf 8043492068447412797464) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 9150548947436481200212) (lf 14832853205) (lf 14832853205)) (node (lf 140204578660539) (lf 639585915622244360) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1006739467) (lf 3277077) (lf 13557137420) (lf 1006739467)) (node (lf 8560118009301034107016) (lf 918821190502998046) (lf 1099008065007419500) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 6862945487022662680606) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1125988426924900364) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072140) (lf 3375425) (lf 10066509844) (lf 82209907429036952849072140)) (node (lf 11879686313) (lf 1144021519950659638) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 9150485872852442087464) (lf 14027432137) (lf 14027432137)) (node (lf 131956832059566) (lf 91270269943834) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 32437673631771) (lf 3539307) (lf 9224416954439885979670) (lf 32437673631771)) (node (lf 3825541145) (lf 5829873768000938803216) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 9298140897932261146678) (lf 5973401673) (lf 5973401673)) (node (lf 136905775440055) (lf 16778535034) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125905692598437) (lf 900799095143686160) (lf 115459861659686) (lf 125905692598437)) (node (lf 17114325167) (lf 9372062965723380514840) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 9298276037806919712880) (lf 8523604055) (lf 8523604055)) (node (lf 114852675792889672658288700) (lf 1044909887320178696) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 106662426886276) (lf 17114783967) (lf 1044946173352017928) (lf 106662426886276)) (node (lf 96218610196615) (lf 774702703288090648) (lf 9003074048749571244070) (lf 96218610196615)) (node (lf 2105533) (lf 8043537106642709839900) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 738678858701897736) (lf 1056857) (lf 1056857))) (node (node (lf 112711552835717) (lf 3440925) (lf 747675606019375118) (lf 112711552835717)) (node (lf 11611185293) (lf 1080956277062393896) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 7527109338470707314718) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835670185) (lf 1157552657113350158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 3457357) (lf 1125991174495322132) (lf 1237015)) (node (lf 133053390700690) (lf 1144026468625399884) (lf 133053390700690) (lf 133053390700690)) (node (lf 8929206034056095482002) (lf 7822230229749414133804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1157516374705487908) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736230924) (lf 3309943) (lf 16509747226) (lf 85837127663781805736230924)) (node (lf 16845873339) (lf 7379481334988652527632) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978131) (lf 9372026955618059157562) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554793) (lf 137452510781562) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1122313) (lf 3293443) (lf 738667307118788620) (lf 1122313)) (node (lf 31338833174537) (lf 878288799225069596) (lf 16778870906) (lf 31338833174537)) (node (lf 12027664488512367419458) (lf 7379535384781250838556) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1712289) (lf 1107974028146950152) (lf 1712289) (lf 1712289))) (node (node (lf 43433863536651) (lf 3260711) (lf 7748371179367729233934) (lf 43433863536651)) (node (lf 11879702695) (lf 1135001672419401772) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 8043735266125826129950) (lf 14027448523) (lf 14027448523)) (node (lf 13429734148749316948012) (lf 108862456250388) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118209782161559) (lf 3473749) (lf 10066542614) (lf 118209782161559)) (node (lf 1098981675520925860) (lf 981902372551442467) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587159) (lf 9150548926545760272430) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 141300801519654) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664234464075638292494) (lf 3391869) (lf 909818395200110628) (lf 86441664234464075638292494)) (node (lf 12685107373) (lf 9372062961325334003728) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 9298276015816687157320) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727731871803) (lf 1157562559026380908) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110511187370117) (lf 3293453) (lf 7748371178268217606156) (lf 110511187370117)) (node (lf 128104447402121) (lf 1080949679992627228) (lf 945866985710436422) (lf 128104447402121)) (node (lf 8486466157489704943750) (lf 9371864809538799108124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 747674512614801420) (lf 15906676901) (lf 15906676901))) (node (node (lf 927837191354310790) (lf 3506479) (lf 135249460641806) (lf 927837191354310790)) (node (lf 3288719377) (lf 963869282075574307) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 7896026211044618059816) (lf 7583965263) (lf 7583965263)) (node (lf 17114734823) (lf 1157533965952270358) (lf 17114734823) (lf 17114734823))) (node (node (lf 84628054252200188107210772) (lf 3162467) (lf 108861718052886) (lf 84628054252200188107210772)) (node (lf 16577388711) (lf 1135043453861691427) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 9297996782744185028662) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511223) (lf 1654913) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319057) (lf 684626310546522128) (lf 9076689887159191650340) (lf 1319057)) (node (lf 8523341879) (lf 9371765728147973521432) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9298140915524447191126) (lf 14832804045) (lf 14832804045)) (node (lf 1135045111048782010) (lf 8707502788712033533960) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 24740957888523) (lf 3211543) (lf 134149814779916) (lf 24740957888523)) (node (lf 1425580) (lf 954849988058832926) (lf 9003074072938827055186) (lf 1425580)) (node (lf 1044953874296258696) (lf 9297915704756752678942) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 725162012908371982) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316510998665) (lf 3506497) (lf 91262015455252) (lf 97316510998665)) (node (lf 16174686377) (lf 981886979388497978) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 8855364989270316662824) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132188794928) (lf 108862456250394) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 32437673615371) (lf 3285391) (lf 945846087204503578) (lf 32437673615371)) (node (lf 12416639145) (lf 7379400270195359711248) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 9372080996614564446262) (lf 8120901717) (lf 8120901717)) (node (lf 135805995245751) (lf 1044943976006484038) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 954842291477176336) (lf 135251071254566) (lf 99517413499013)) (node (lf 516145) (lf 6420178592157042720796) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 141296371245064) (lf 8523603999) (lf 8523603999)) (node (lf 139105067245757) (lf 909818393321062408) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 90169349832837) (lf 1056893) (lf 8560235080896750436360) (lf 90169349832837)) (node (lf 819750800968704134) (lf 900803493190197272) (lf 13557612614) (lf 819750800968704134)) (node (lf 1450145) (lf 8043555121041219354652) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 17248092168) (lf 1827033) (lf 1827033))) (node (node (lf 918828891648401540) (lf 3359007) (lf 909809597630562318) (lf 918828891648401540)) (node (lf 15906218125) (lf 810742494416699427) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472298815690) (lf 8043618172535514284062) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150634525732254580904) (lf 1157560353694859278) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 47832447049751) (lf 3440975) (lf 15570108436) (lf 47832447049751)) (node (lf 11363464596172608667668) (lf 1080977167783411779) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 102762974726248130400632852) (lf 7527172396562072010796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 1157533966891794468) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 990895282853224588) (lf 3424633) (lf 1062958370958917658) (lf 990895282853224588)) (node (lf 1548349) (lf 7527172381168909221904) (lf 1548349) (lf 1548349)) (node (lf 67626341195803) (lf 7896134315027861192776) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905641107641) (lf 1157554860700041298) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 111060069810188) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 878304192388087836) (lf 135254024044626) (lf 89464347826477860678582308)) (node (lf 1468220762757849154) (lf 7896044218846057807900) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 194620672196642) (lf 725157614727577612) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 9961593105863934074890) (lf 3424553) (lf 91268994875406) (lf 9961593105863934074890)) (node (lf 12819226791) (lf 927837185984806947) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 8855419026968287068190) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091597) (lf 141303082745876) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6715326495144419672198) (lf 3473751) (lf 90170020102166) (lf 6715326495144419672198)) (node (lf 11437512784544570728486) (lf 1144031961552699427) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426780905495) (lf 9372062977818008420398) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 1157554857747251238) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 999887088878010510) (lf 3506557) (lf 9002758795676143108132) (lf 999887088878010510)) (node (lf 12685058205) (lf 6862891440528599253016) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 9371900864724097204300) (lf 8389369947) (lf 8389369947)) (node (lf 67627146502203) (lf 5239505895649074839560) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 110512261177481) (lf 3293455) (lf 909818393589497868) (lf 110512261177481)) (node (lf 128105521160357) (lf 1144000075715338268) (lf 8560235114981610897478) (lf 128105521160357)) (node (lf 48933166964745) (lf 8043744272225569259548) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1157533965281181708) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 3359031) (lf 9076689875064563744782) (lf 44531361898509)) (node (lf 7583703085) (lf 927841584031490102) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 7379535391378320605224) (lf 5436448785) (lf 5436448785)) (node (lf 17114734767) (lf 1157552657650221078) (lf 17114734767) (lf 17114734767))) (node (node (lf 119307280507017) (lf 3309923) (lf 129752439291926) (lf 119307280507017)) (node (lf 1515577) (lf 1144052856904466556) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 9371864823832450269238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684412239320891446) (lf 15570575464) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 29140078370853) (lf 878287698908119056) (lf 1126010968523882532) (lf 29140078370853)) (node (lf 12819325111) (lf 7896107267041817853976) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 9372062999808240975958) (lf 14832738461) (lf 14832738461)) (node (lf 68727732084829) (lf 111059801374728) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 42334217805837) (lf 3326231) (lf 8707754992490189996044) (lf 42334217805837)) (node (lf 33538124849165) (lf 981871586225709086) (lf 33538124849165) (lf 33538124849165)) (node (lf 981897982156300482) (lf 9371720695450234617886) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621357445551554600) (lf 738678859104550926) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252833928) (lf 3211591) (lf 11006148628) (lf 7674638256168252833928)) (node (lf 16308953269) (lf 963880277192015939) (lf 16308953269) (lf 16308953269)) (node (lf 1522263958689046594) (lf 8855401018067335692328) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16175177937) (lf 115459526115354) (lf 16175177937) (lf 16175177937))) (node (node (lf 10404224882845128286218) (lf 3457393) (lf 11140382746) (lf 10404224882845128286218)) (node (lf 12416622745) (lf 6198817656675055681552) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 9150485882748046737466) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957968363702) (lf 1157559257941311558) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 810742502202318980) (lf 981863889644052496) (lf 9076689888258703278118) (lf 810742502202318980)) (node (lf 466993) (lf 7379409283991684235292) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 10805583892) (lf 14967070879) (lf 14967070879)) (node (lf 9445872513900345131196) (lf 9224119709167897591816) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 141841429446666) (lf 69827243728991) (lf 129751499767816) (lf 141841429446666)) (node (lf 1368103) (lf 1134986279256612880) (lf 1107996570148585510) (lf 1368103)) (node (lf 1564857) (lf 8043492070646436053020) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 725157614459142152) (lf 14966972575) (lf 14966972575))) (node (node (lf 86321394720901) (lf 3490073) (lf 1107996568403755020) (lf 86321394720901)) (node (lf 11068532865974057410572) (lf 1134993975838007326) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59929625468941) (lf 6862999530218191224862) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789388489) (lf 17248141326) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190542357) (lf 3375433) (lf 11140382740) (lf 46731190542357)) (node (lf 16308986039) (lf 1144024264971190339) (lf 16308986039) (lf 16308986039)) (node (lf 133605361361107) (lf 9298140890235679752232) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 135250735710234) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944730714125) (lf 3277173) (lf 1125991174495322138) (lf 15944730714125)) (node (lf 9150418326558640242840) (lf 7895918111459421437968) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 9298122885732774887482) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 141301338685522) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134610055) (lf 2105593) (lf 78074720927756) (lf 10134610055)) (node (lf 1384489) (lf 981891931351760920) (lf 135253218738246) (lf 1384489)) (node (lf 581699) (lf 8043564128240474112028) (lf 581699) (lf 581699)) (node (lf 1810641) (lf 945844441561317384) (lf 1810641) (lf 1810641))) (node (node (lf 17043571204107) (lf 3227941) (lf 9529671694) (lf 17043571204107)) (node (lf 1433647) (lf 954857684640038947) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 7600959365160463040542) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 10804740116) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301523) (lf 3195219) (lf 1062958370958917652) (lf 87421443301523)) (node (lf 12416622757) (lf 981901280086278228) (lf 12416622757) (lf 12416622757)) (node (lf 120960776315090) (lf 9150404811357684154414) (lf 120960776315090) (lf 120960776315090)) (node (lf 1675405039931916340) (lf 1157554857613033508) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 52228882915351) (lf 3162491) (lf 1062964968028782618) (lf 52228882915351)) (node (lf 4094074925) (lf 9150485859658302554128) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 8855401035659521736776) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445854496202495295672) (lf 1108013062487457896) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 9395453964) (lf 110510650499207)) (node (lf 101716168335525) (lf 954848888546943004) (lf 137454523727976) (lf 101716168335525)) (node (lf 127008023109831) (lf 9371783744745506291740) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 1157507577001721868) (lf 1892547) (lf 1892547))) (node (node (lf 113811198713999) (lf 3457325) (lf 9224119712466432475150) (lf 113811198713999)) (node (lf 1433743) (lf 981880382318731310) (lf 1433743) (lf 1433743)) (node (lf 14966972615) (lf 9372062969021915398174) (lf 14966972615) (lf 14966972615)) (node (lf 130307497500845) (lf 88520752578582) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551422750854) (lf 3375457) (lf 7305658333195195957270) (lf 7896026205551422750854)) (node (lf 16577405111) (lf 1144034160575987747) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415315) (lf 9371846808334429126708) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513076) (lf 1157562554328760358) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270367) (lf 3441023) (lf 115459727441956) (lf 270367)) (node (lf 1564735) (lf 6862900447727854010392) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 9372026966613175435342) (lf 8389369933) (lf 8389369933)) (node (lf 139105067032763) (lf 8559919828922833928200) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 7379454317793297612932) (lf 3490065) (lf 9076545758776975998988) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 837756396606275614) (lf 1099005865984163944) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 9372026939125384740892) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892519) (lf 1157554856002420748) (lf 1892519) (lf 1892519))) (node (node (lf 44533509398537) (lf 3359035) (lf 9224416950041839468558) (lf 44533509398537)) (node (lf 11879702697) (lf 1135007169977540662) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 7822320299542938452008) (lf 14027448521) (lf 14027448521)) (node (lf 17114456239) (lf 1125988427595989014) (lf 17114456239) (lf 17114456239))) (node (node (lf 7969822190145161576584) (lf 3309929) (lf 1044946174291542038) (lf 7969822190145161576584)) (node (lf 3825639465) (lf 7379382255796850196496) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 9150548930943806783542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672231) (lf 17248977012) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1315079681447624741) (lf 783705504496336912) (lf 9224480012531250675748) (lf 1315079681447624741)) (node (lf 12819292319) (lf 8043744270026546003992) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 9298276025712291807322) (lf 8523604059) (lf 8523604059)) (node (lf 68727329366077) (lf 9127018504) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204359) (lf 14093889002893577273406) (lf 909835985507368968) (lf 1204359)) (node (lf 1324087979945549858) (lf 711652306357305368) (lf 9076743931454231822374) (lf 1324087979945549858)) (node (lf 1548473) (lf 9371657643955939688476) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 725162012505718792) (lf 778321) (lf 778321))) (node (node (lf 112710479126669) (lf 3277083) (lf 9003074034455920082956) (lf 112710479126669)) (node (lf 11879686285) (lf 954855485616750627) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323595) (lf 8043600158137004769310) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803273) (lf 945844441963970574) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1243039678521868309) (lf 3539273) (lf 1044926379994693652) (lf 1243039678521868309)) (node (lf 133053390700724) (lf 1117004865827602499) (lf 133053390700724) (lf 133053390700724)) (node (lf 8043744303020015894674) (lf 9298275998224501112872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846348531) (lf 747687700647411745) (lf 16846348531) (lf 16846348531))) (node (node (lf 51129237069837) (lf 3211639) (lf 15570108442) (lf 51129237069837)) (node (lf 1414164371881811994) (lf 8043537100045640073232) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564270233) (lf 9298140900131284402234) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950812216) (lf 141303620386932) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 8707502790911056789516) (lf 13355901063)) (node (lf 57727112241189) (lf 1143997876692082712) (lf 15839346796) (lf 57727112241189)) (node (lf 1728707) (lf 6863008536317934354460) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 1157554855733985288) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3162407) (lf 90169483231246) (lf 43433863553039)) (node (lf 1360121175547961358) (lf 1080958476085649452) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12322848423588720590862) (lf 9371864810638310735902) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129722466349) (lf 141298384551956) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 3342675) (lf 1062964968028782612) (lf 118208171548823)) (node (lf 16443154597) (lf 1135023662652096547) (lf 16443154597) (lf 16443154597)) (node (lf 134155184308437) (lf 7600959373956556062766) (lf 134155184308437) (lf 134155184308437)) (node (lf 139104664576181) (lf 17248337958) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 52228882882575) (lf 3277179) (lf 1108015258624950298) (lf 52228882882575)) (node (lf 8389107757) (lf 8043744265628499492880) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 8855419050058031251528) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 69827377979451) (lf 1157559260491448428) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 92918464454789) (lf 3326217) (lf 1125976880844062732) (lf 92918464454789)) (node (lf 128104984289447) (lf 981870486713819164) (lf 135256305746036) (lf 128104984289447)) (node (lf 7896134315035445444742) (lf 7822338307344378200092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443580645) (lf 1157515273583230988) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394321764486) (lf 3408175) (lf 127552879132686) (lf 927828394321764486)) (node (lf 1450033) (lf 1135002771931029550) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9150368779262130241576) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 747686058896179222) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 31337759285257) (lf 3490145) (lf 9002758787979561713686) (lf 31337759285257)) (node (lf 12819292311) (lf 1144046255204073507) (lf 12819292311) (lf 12819292311)) (node (lf 122609976631495) (lf 9372026952319524274228) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040562678857908) (lf 17248600134) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1319071) (lf 107212852977692) (lf 135250937036836) (lf 1319071)) (node (lf 8523341883) (lf 8043537104443686584344) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 9372026969911710318676) (lf 14832853197) (lf 14832853197)) (node (lf 1144052860663513306) (lf 6051171642093026263048) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 1812045835) (lf 3293461) (lf 115458116829196) (lf 1812045835)) (node (lf 12550791341) (lf 927828389891694622) (lf 1108015264262176876) (lf 12550791341)) (node (lf 1044953874766045382) (lf 7379454321087469649950) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 1157562552583929868) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072136) (lf 3408193) (lf 1044917583901540372) (lf 82209907429036952849072136)) (node (lf 11879686289) (lf 918836583665786938) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9298059825442386935848) (lf 16174948557) (lf 16174948557)) (node (lf 139654084542638) (lf 141298384551962) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 50029859676187) (lf 3178861) (lf 747687700647411738) (lf 50029859676187)) (node (lf 8120639529) (lf 6198808649475800924176) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 9150666024534118629430) (lf 8120901719) (lf 8120901719)) (node (lf 136905775308983) (lf 111063963279430) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517145063557) (lf 918813493921603600) (lf 127554489745446) (lf 99517145063557)) (node (lf 17114325151) (lf 9372080980121890029592) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 9372063014101892137072) (lf 6376054815) (lf 6376054815)) (node (lf 114852675792889672121417788) (lf 1062924286098096136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 9463472261) (lf 9445881521099733975230) (lf 1062960571861532680) (lf 9463472261)) (node (lf 127005338443943) (lf 783709902542848024) (lf 9076861025044543668262) (lf 127005338443943)) (node (lf 1515697) (lf 9371702679952213475356) (lf 1515697) (lf 1515697)) (node (lf 1056849) (lf 747686057956655112) (lf 1056849) (lf 1056849))) (node (node (lf 112711552966797) (lf 3473693) (lf 9529622542) (lf 112711552966797)) (node (lf 15906218149) (lf 1116985074618228776) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871693) (lf 7600896314765679738910) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063176) (lf 1062938032275816462) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 30238650343447) (lf 3490125) (lf 13288128532) (lf 30238650343447)) (node (lf 1482805) (lf 954876376337989667) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7896026213243641315372) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 11007172644) (lf 2056435) (lf 2056435))) (node (node (lf 103364831715468) (lf 3342711) (lf 16778215450) (lf 103364831715468)) (node (lf 1564859) (lf 7379517363785671557136) (lf 1564859) (lf 1564859)) (node (lf 51133398278171) (lf 9298276008120105762874) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456441) (lf 141304023040122) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 747674506507747340) (lf 22541666230281)) (node (lf 57727112241161) (lf 783712101566103580) (lf 127557442535506) (lf 57727112241161)) (node (lf 12027664488512367419458) (lf 7527109337371195686940) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9445732885817342951584) (lf 1157560353292206088) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3309863) (lf 9002749776382260445198) (lf 43433863667727)) (node (lf 11879702671) (lf 1144008871808360492) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 8043744273325080887326) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091621) (lf 13557309460) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171532435) (lf 3539285) (lf 945838390623027222) (lf 118208171532435)) (node (lf 1499191) (lf 1080981565829988419) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 9371909855430677545006) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 945847192018108454) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86441664369572614550765582) (lf 3416479) (lf 7748380198661611896868) (lf 86441664369572614550765582)) (node (lf 12685107357) (lf 9372080975723843518480) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 9372062992111659581512) (lf 1810525) (lf 1810525)) (node (lf 69827243630683) (lf 1157560360539963508) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 110512261111941) (lf 3211535) (lf 8707601870102859120652) (lf 110512261111941)) (node (lf 97318121808009) (lf 1116978477548462108) (lf 1044946177512767558) (lf 97318121808009)) (node (lf 1646665) (lf 8043708243428550230044) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 10805673996) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3522863) (lf 137448483930126) (lf 1187857)) (node (lf 7583703087) (lf 981883680853491747) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 8855256902879259574312) (lf 5436465169) (lf 5436465169)) (node (lf 16175128783) (lf 111061480161302) (lf 16175128783) (lf 16175128783))) (node (node (lf 84628054252200188107210760) (lf 3195235) (lf 13557219350) (lf 84628054252200188107210760)) (node (lf 16577388695) (lf 1135043453861691459) (lf 16577388695) (lf 16577388695)) (node (lf 118211661586583) (lf 8855337975369133785142) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440148023) (lf 2105546) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 684626312694005776) (lf 945866983428735012) (lf 303139)) (node (lf 4228243487) (lf 7379535382582227583000) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 9371927891819419615318) (lf 16980353237) (lf 16980353237)) (node (lf 1144052310303523002) (lf 738665108095533064) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 24740957921293) (lf 3227927) (lf 135249326424076) (lf 24740957921293)) (node (lf 1523884) (lf 963857187447529502) (lf 9076897092324469669996) (lf 1523884)) (node (lf 8560262142083443769480) (lf 9371702681051725103134) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 1157507577135939598) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6493974569610265067656) (lf 3522881) (lf 213012) (lf 6493974569610265067656)) (node (lf 16174686353) (lf 981891933633462330) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 9150512894450206359592) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161131920359472) (lf 141300532297754) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50029859659787) (lf 3375473) (lf 1062939679260966938) (lf 50029859659787)) (node (lf 12416639129) (lf 7600761199080276983824) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 7896107285733515526202) (lf 5973385241) (lf 5973385241)) (node (lf 140204310192311) (lf 1157552660871446598) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229502117) (lf 954842291477438480) (lf 137450094542886) (lf 125906229502117)) (node (lf 1056831) (lf 6641539521041959993372) (lf 1056831) (lf 1056831)) (node (lf 14967070935) (lf 88519813898248) (lf 14967070935) (lf 14967070935)) (node (lf 139104664527069) (lf 8707610875103090622472) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 9597689991) (lf 1056889) (lf 8707809033486695284744) (lf 9597689991)) (node (lf 1035927981531660455) (lf 918817891968114712) (lf 115462009143366) (lf 1035927981531660455)) (node (lf 2105521) (lf 9297933718055750565916) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 891801246032773128) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453732493) (lf 3408159) (lf 7748308128972945932302) (lf 918828892453732493)) (node (lf 97318390243469) (lf 900814488306475052) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 8855274911780210950174) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579047833768) (lf 1125988427059118094) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1252030385236410391) (lf 3457359) (lf 15838576660) (lf 1252030385236410391)) (node (lf 11363716799950966136868) (lf 1117005965339246659) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230484) (lf 9371864818334892130348) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727597867061) (lf 111061681578020) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 990895282853224588) (lf 3449251) (lf 1098987168514752538) (lf 990895282853224588)) (node (lf 4094124085) (lf 7600959357463881646096) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 8855365006862502707272) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812360920) (lf 1157560358258262098) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1188972293469110281) (lf 3449251) (lf 1062926485121302540) (lf 1188972293469110281)) (node (lf 89464347790445215167578120) (lf 900805692213190684) (lf 137453047332946) (lf 89464347790445215167578120)) (node (lf 118211393167559) (lf 8043618171436002656284) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892581) (lf 1157503178955145228) (lf 1892581) (lf 1892581))) (node (node (lf 9961593105864873598986) (lf 3457321) (lf 909818393723715598) (lf 9961593105864873598986)) (node (lf 11745419407) (lf 927837185984978990) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 9150566932148176764958) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 141303619682324) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7895918115861830975622) (lf 3539287) (lf 909817294748942358) (lf 7895918115861830975622)) (node (lf 11437512784544570728470) (lf 1080983764853276707) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 103367511432038939215151174) (lf 9372080992216517935150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 1157559255793827878) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 999903581619609750) (lf 3539325) (lf 9076545771971115532324) (lf 999903581619609750)) (node (lf 16980091061) (lf 7379400274593406222360) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 9372026965513663807564) (lf 6241869853) (lf 6241869853)) (node (lf 13946297033705294348346) (lf 630578716367486984) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 110512261243017) (lf 3375377) (lf 7748380185467472363532) (lf 110512261243017)) (node (lf 128104447385737) (lf 756691603313459230) (lf 8707809067571555745862) (lf 128104447385737)) (node (lf 57729259986953) (lf 8855419025868775440412) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 111061480079372) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 3408183) (lf 9224263827654508593166) (lf 26939175854089)) (node (lf 3288670225) (lf 954863182198259747) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 8043618178033072422952) (lf 7583965257) (lf 7583965257)) (node (lf 16174932143) (lf 1062938032812687382) (lf 16174932143) (lf 16174932143))) (node (node (lf 119309428007049) (lf 3342691) (lf 134150485868566) (lf 119309428007049)) (node (lf 3825655861) (lf 5756068777307456864272) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 7896161326730020814902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1684415537855774774) (lf 17248878696) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10773132750418941878306) (lf 711647908310794256) (lf 9076743930354720194596) (lf 10773132750418941878306)) (node (lf 12819325103) (lf 8043681219631762702360) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 9372081014206750490710) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084797) (lf 1044909887320129544) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9887652997286160605194) (lf 3375385) (lf 945866981818122252) (lf 9887652997286160605194)) (node (lf 59927477723173) (lf 981891931754414110) (lf 59927477723173) (lf 59927477723173)) (node (lf 113263389532354) (lf 6862972508620426952734) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361843598065704) (lf 747686058359308302) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1237139) (lf 3227975) (lf 111061680554004) (lf 1237139)) (node (lf 12550840467) (lf 981894675969933347) (lf 12550840467) (lf 12550840467)) (node (lf 1522266157712302146) (lf 9150548923247225389096) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16175145169) (lf 141301337702426) (lf 16175145169) (lf 16175145169))) (node (node (lf 10404368998033204142090) (lf 3482023) (lf 111061814788122) (lf 10404368998033204142090)) (node (lf 16711622837) (lf 6641539514444890226704) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 8043699252721969889338) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957968232630) (lf 1157560357452955718) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1026919682631073957) (lf 981863889644314640) (lf 9224263840848648126502) (lf 1026919682631073957)) (node (lf 1056825) (lf 7526983236581629083676) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 134151224172660) (lf 14967038159) (lf 14967038159)) (node (lf 9445872513900345000124) (lf 108860778528776) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 1106053) (lf 14093889002893577470046) (lf 134149546344456) (lf 1106053)) (node (lf 30239724216359) (lf 1143993478645571600) (lf 1126010968658100262) (lf 30239724216359)) (node (lf 1564849) (lf 8855148809891132719132) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 1157503178686709768) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743109) (lf 3522841) (lf 8707809035685718540300) (lf 95117487743109)) (node (lf 11068532865973856010252) (lf 1144001175226703902) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1495254456089575501) (lf 8043591150937750011934) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 132506789388457) (lf 891801246435426318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801155093) (lf 3424585) (lf 891803990382395412) (lf 46732801155093)) (node (lf 16308953235) (lf 981896874993221667) (lf 16308953235) (lf 16308953235)) (node (lf 133605361377491) (lf 9371927866530652176424) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 141303753916442) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537051025429) (lf 3309941) (lf 13288128538) (lf 33537051025429)) (node (lf 1531963) (lf 8043492064049366286352) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9371909862027747311674) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393833) (lf 127556906131560) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208351879) (lf 2105585) (lf 7305550241306580729868) (lf 11208351879)) (node (lf 26940786663461) (lf 1080947480969371672) (lf 137452242026566) (lf 26940786663461)) (node (lf 680003) (lf 9371729701549977747484) (lf 680003) (lf 680003)) (node (lf 2105565) (lf 1044923633363648520) (lf 2105565) (lf 2105565))) (node (node (lf 43431850270731) (lf 3260709) (lf 891790796242763790) (lf 43431850270731)) (node (lf 11142112670088899641358) (lf 981879282806915107) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1504253957957607494) (lf 8043681222930297585694) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 68726792478765) (lf 17247191060) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615582834835) (lf 3227987) (lf 127556905664532) (lf 100615582834835)) (node (lf 16443187381) (lf 1080980466318344259) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716114) (lf 8043618181331607306286) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1675407238955171892) (lf 1098968479837356068) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 34636696870927) (lf 3187075) (lf 1126015363751493658) (lf 34636696870927)) (node (lf 4094074909) (lf 9371864802941729341456) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 9150548940839411433544) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1157560359734657128) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92919001325703) (lf 3178761) (lf 891789696731136012) (lf 92919001325703)) (node (lf 92919941079177) (lf 954848888547205148) (lf 134156257230956) (lf 92919941079177)) (node (lf 118211393151111) (lf 7527172387765978988572) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 88520081489932) (lf 1990851) (lf 1990851))) (node (node (lf 113811198697607) (lf 3506477) (lf 108861181181966) (lf 113811198697607)) (node (lf 12819226791) (lf 1080959575597277230) (lf 12819226791) (lf 12819226791)) (node (lf 122609439662223) (lf 9372080983420424912926) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127393965) (lf 141297310711830) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 3408225) (lf 909818394260586518) (lf 1253401)) (node (lf 101717107859607) (lf 1117024657037197379) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 9371864822732938641460) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618382004) (lf 13288128545) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 270365) (lf 3473791) (lf 127554355527716) (lf 270365)) (node (lf 4228341815) (lf 7379409281792660979736) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 9372081009808703979598) (lf 6241755165) (lf 6241755165)) (node (lf 140204578857179) (lf 8707493781512778776584) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 7379454317793767399558) (lf 3522833) (lf 9224119711366920847372) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 878304192522305566) (lf 1108013065238921320) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 9372062967922403770396) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1098966829160628236) (lf 16577781959) (lf 16577781959))) (node (node (lf 82208726765350394861289480) (lf 3391803) (lf 738672804676943892) (lf 82208726765350394861289480)) (node (lf 11879702673) (lf 1144014369366392867) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 7896107275837910876200) (lf 16174948559) (lf 16174948559)) (node (lf 139654084739278) (lf 1157562553255018518) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 972878685320454280) (lf 3342697) (lf 1062960572801056790) (lf 972878685320454280)) (node (lf 3825639449) (lf 8043465042451602014224) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 9298122883533751631926) (lf 1777753) (lf 1777753)) (node (lf 140204444672215) (lf 16510099574) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413531813) (lf 819734301515366416) (lf 108862791794726) (lf 99517413531813)) (node (lf 17114325175) (lf 9371909843336049639448) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 9372063002007264231514) (lf 6376087583) (lf 6376087583)) (node (lf 114852675792889672658419804) (lf 891787497707880456) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1597575) (lf 14093889002893308837950) (lf 8707754990291166740488) (lf 1597575)) (node (lf 1324087980348203042) (lf 711652308504789016) (lf 9224317884044176670758) (lf 1324087980348203042)) (node (lf 1548465) (lf 6862945485923151052828) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 1157507576733286408) (lf 761945) (lf 761945))) (node (node (lf 112711552868493) (lf 3293467) (lf 9076861010750892507148) (lf 112711552868493)) (node (lf 15906250925) (lf 981877083783626787) (lf 15906250925) (lf 15906250925)) (node (lf 114912724082829) (lf 9371765731446508404766) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 1157540562485264398) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1243039680132481045) (lf 3391821) (lf 1062940778772611092) (lf 1243039680132481045)) (node (lf 133053122248850) (lf 1135019264605519907) (lf 133053122248850) (lf 133053122248850)) (node (lf 8929188018558074372242) (lf 9372062974519473537064) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 747687708901818404) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280084) (lf 3252619) (lf 15838576666) (lf 85837127663781805736280084)) (node (lf 1414197357364871227) (lf 9150341744470226436112) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711884953) (lf 9371927876426256826426) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 135253487526006) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13356032135) (lf 3227907) (lf 675616911396077580) (lf 13356032135)) (node (lf 26940786663433) (lf 711654505380560924) (lf 16376217716) (lf 26940786663433)) (node (lf 1630279) (lf 8043600157037493141532) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 1098966828892192776) (lf 1777825) (lf 1777825))) (node (node (lf 25840603750411) (lf 3211559) (lf 7305649321597894688782) (lf 25840603750411)) (node (lf 11142112670088899641358) (lf 1116987273641295907) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1504253957890424846) (lf 8043708244528061857822) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 68726792233005) (lf 1318932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834823) (lf 3391829) (lf 1062977062656868372) (lf 100615582834823)) (node (lf 134702591025317) (lf 1144030862041055267) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8855337970971087274030) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 1157533967026012198) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 52231030431767) (lf 3309947) (lf 91270471270436) (lf 52231030431767)) (node (lf 8389107741) (lf 9298140877041540218896) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 9298239987019668127816) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727732002907) (lf 1157560360003092588) (lf 68727732002907) (lf 68727732002907)))) (node (node (node (lf 110510650499205) (lf 3178765) (lf 6125057699778824273932) (lf 110510650499205)) (node (lf 101716168335497) (lf 981870486714081308) (lf 137455329034356) (lf 101716168335497)) (node (lf 8486430125394151096454) (lf 8043699236229295472668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 747674506507853836) (lf 15638241445) (lf 15638241445))) (node (node (lf 927837190414786694) (lf 3440943) (lf 129751902421006) (lf 927837190414786694)) (node (lf 3288719405) (lf 954862082686615587) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 9371729708147047514152) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399170220) (lf 1157516373765963798) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 48929945329673) (lf 3514795) (lf 9076545764274534137878) (lf 48929945329673)) (node (lf 16577454263) (lf 1144046255204073539) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068499) (lf 9372080995515052818484) (lf 135804653068499) (lf 135804653068499)) (node (lf 2023543) (lf 1654817) (lf 2023543) (lf 2023543))) (node (node (lf 1319069) (lf 107212987195422) (lf 137449960325156) (lf 1319069)) (node (lf 4228309039) (lf 7379508360984463310872) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 9372081013107238862932) (lf 16980353243) (lf 16980353243)) (node (lf 1144052860663513274) (lf 78074452492296) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1812062219) (lf 3326229) (lf 127552744914956) (lf 1812062219)) (node (lf 12483674284) (lf 927828389891956766) (lf 1126035160329830518) (lf 12483674284)) (node (lf 972891882211819656) (lf 8043537107742221467678) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642313) (lf 88520215658510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849055752) (lf 3440961) (lf 1062931982679457812) (lf 82209907429036952849055752)) (node (lf 16174686381) (lf 954865381221548067) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 9371846801737359360040) (lf 14027432081) (lf 14027432081)) (node (lf 139653413453998) (lf 1318938) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 50029725442059) (lf 3244397) (lf 11006148634) (lf 50029725442059)) (node (lf 8120639513) (lf 6641530507245635469328) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 9372026953419035902006) (lf 5973401625) (lf 5973401625)) (node (lf 140204310421719) (lf 141300801781830) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229469349) (lf 927820693310300176) (lf 129753513033766) (lf 125906229469349)) (node (lf 516157) (lf 6198817663272125448220) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 9372081028500401651824) (lf 8523604047) (lf 8523604047)) (node (lf 114852675792886373586534460) (lf 909817293809418248) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 11074084997) (lf 2105473) (lf 1098989368880562184) (lf 11074084997)) (node (lf 127004935774343) (lf 810731500307120152) (lf 9224471006431507546150) (lf 127004935774343)) (node (lf 1515681) (lf 6862963500321660567580) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 1157516372826439688) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 774704907479523460) (lf 3490077) (lf 891790796242714638) (lf 774704907479523460)) (node (lf 12684992653) (lf 1134999473396146216) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323533) (lf 7822257243650597011486) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 1098966829294845966) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 47830836387863) (lf 3359055) (lf 1654804) (lf 47830836387863)) (node (lf 33538661720085) (lf 963883575726948419) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 9371765739143089799212) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990867) (lf 17248321572) (lf 1990867) (lf 1990867))) (node (node (lf 120957017759884) (lf 3375481) (lf 111063962533914) (lf 120957017759884)) (node (lf 16845889723) (lf 9371765723749927010320) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978075) (lf 9372080998813587701818) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775325369) (lf 1044950573076250706) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 40133852274697) (lf 3326211) (lf 9395404812) (lf 40133852274697)) (node (lf 57727112224777) (lf 810733699330375708) (lf 129756465823826) (lf 57727112224777)) (node (lf 1468216364308684866) (lf 7600896313666168111132) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 876611) (lf 1125988426656464904) (lf 876611) (lf 876611))) (node (node (lf 9961448981879765196810) (lf 3326247) (lf 9076536752677232869390) (lf 9961448981879765196810)) (node (lf 1450159) (lf 900815587818102830) (lf 1450159) (lf 1450159)) (node (lf 14027448519) (lf 9298122870339612098590) (lf 14027448519) (lf 14027448519)) (node (lf 132507057823949) (lf 115459526115348) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782210711) (lf 3359063) (lf 1125982378402201622) (lf 118209782210711)) (node (lf 65424633159703) (lf 1117010363385823267) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9150666020136072118318) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205941) (lf 1157540564095877158) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 122606218043535) (lf 3441021) (lf 8560036937906308562980) (lf 122606218043535)) (node (lf 16980091067) (lf 5829873772398985314328) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 9372081006510169096264) (lf 6241869909) (lf 6241869909)) (node (lf 69827243630651) (lf 1157562559563251828) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 92919001391241) (lf 3244303) (lf 9224110704167666089996) (lf 92919001391241)) (node (lf 128104984289445) (lf 1134992876326117404) (lf 1107996572296069190) (lf 128104984289445)) (node (lf 57729796874311) (lf 8043735265026314502172) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611172) (lf 17248124940) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9346855575561) (lf 3391797) (lf 909835985910022158) (lf 9346855575561)) (node (lf 3288703017) (lf 981891933230809140) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 9150404808059149271080) (lf 5436448841) (lf 5436448841)) (node (lf 16175128751) (lf 141300801388566) (lf 16175128751) (lf 16175128751))) (node (node (lf 84628054252200188107194376) (lf 3228003) (lf 115458787917846) (lf 84628054252200188107194376)) (node (lf 135801968320663) (lf 1144050653250650147) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9150485880549023481910) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975031351) (lf 14094180434) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 702640709056036880) (lf 1098989370759610404) (lf 319523)) (node (lf 8523341871) (lf 8043618169236979400728) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 9150666042126304673878) (lf 14832803997) (lf 14832803997)) (node (lf 2072701) (lf 747672307484491784) (lf 2072701) (lf 2072701)))) (node (node (node (lf 42333143965709) (lf 3277079) (lf 137448349712396) (lf 42333143965709)) (node (lf 1523886) (lf 963857187447791646) (lf 1523886) (lf 1523886)) (node (lf 1044953874766045320) (lf 6862963501421172195358) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361844068098120) (lf 88520215707662) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674638256168252850316) (lf 3547567) (lf 129749620047892) (lf 7674638256168252850316)) (node (lf 12550856885) (lf 927851479636181059) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 7896161319033439420456) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 13557309466) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738740763) (lf 3408241) (lf 1107975676205760538) (lf 50031738740763)) (node (lf 16711622839) (lf 8043483056850111528976) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 8043681238323460374586) (lf 8120901705) (lf 8120901705)) (node (lf 135805189939383) (lf 1062958374515998790) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125905692565637) (lf 963849490866135056) (lf 7748524314949199642662) (lf 125905692565637)) (node (lf 499769) (lf 6715326497336932417564) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 88520082333708) (lf 14967070927) (lf 14967070927)) (node (lf 139104664527037) (lf 9002758780282980319240) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 10134560903) (lf 1056881) (lf 8707908112678497615880) (lf 10134560903)) (node (lf 1035923583082487942) (lf 927825091357073432) (lf 127556637229126) (lf 1035923583082487942)) (node (lf 2105505) (lf 9371720694350722990108) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 1157533965012746248) (lf 2105567) (lf 2105567))) (node (node (lf 918828892453707908) (lf 3490079) (lf 9224047654872394416142) (lf 918828892453707908)) (node (lf 103915460010125) (lf 918828887084204067) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 9150422816960100646942) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9150666052578913616040) (lf 1157562552718147598) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1252047977422454807) (lf 3490127) (lf 16375513108) (lf 1252047977422454807)) (node (lf 11363716799950966136852) (lf 1144027563506122819) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134704738771155) (lf 9372026947921477763116) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528305913909) (lf 141300801503268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 3473785) (lf 1126008766681628698) (lf 1302559)) (node (lf 4094124077) (lf 7822320286348798918672) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185242) (lf 9150512912042392404040) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 9445854497302812360888) (lf 1157562557281550418) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1188989886728896521) (lf 3482023) (lf 82472767504396) (lf 1188989886728896521)) (node (lf 89464347826477860678582280) (lf 900805692213452828) (lf 129757942218856) (lf 89464347826477860678582280)) (node (lf 113812943986823) (lf 8855274910680699322396) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 88520081440780) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387271) (lf 3506473) (lf 7748380186566983991310) (lf 96216999387271)) (node (lf 1433767) (lf 963865983540641827) (lf 1433767) (lf 1433767)) (node (lf 14966972619) (lf 9298140884738121613342) (lf 14966972619) (lf 14966972619)) (node (lf 132507057627309) (lf 141303753916436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551489900690) (lf 3473755) (lf 9076536757075279380502) (lf 7896026205551489900690)) (node (lf 11437512784544503480342) (lf 1117012562409111587) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103366625961301253300994070) (lf 9371765743541136310324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 1107976778603741222) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 999903581619609742) (lf 3359103) (lf 9224119724561060380708) (lf 999903581619609742)) (node (lf 12684992669) (lf 8043483061248158040088) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 9372062994310682837068) (lf 6241820749) (lf 6241820749)) (node (lf 140204713140467) (lf 6124949611188743929864) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 6198790635083801870468) (lf 3408145) (lf 8560036924712169029644) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 783713199668355102) (lf 9003074066341757288518) (lf 128105521160329)) (node (lf 12101532535098593321030) (lf 9150566931048665137180) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638257831) (lf 945844441829752844) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 3424567) (lf 945866981952339982) (lf 44531361898505)) (node (lf 7583703081) (lf 981884780365135907) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 8855274917277769089064) (lf 5436416017) (lf 5436416017)) (node (lf 17114652879) (lf 1157554856673509398) (lf 17114652879) (lf 17114652879))) (node (node (lf 828750302635278472) (lf 3178857) (lf 135249997512726) (lf 828750302635278472)) (node (lf 3825655849) (lf 5829855753602429288464) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 9371900852629469298742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672243) (lf 15839010924) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1315075283132653602) (lf 711647910458277904) (lf 9224317882944665042980) (lf 1315075283132653602)) (node (lf 12819325087) (lf 9371846792941266337816) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 9150666044325327929434) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 1062924286098046984) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 9887797112474236461066) (lf 3408153) (lf 1044946173620453388) (lf 9887797112474236461066)) (node (lf 59926403915789) (lf 1080950779504255006) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860459299010) (lf 7379481342685233922078) (lf 119860459299010) (lf 119860459299010)) (node (lf 132506789404873) (lf 747675612126429198) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 3260743) (lf 1044925280483049492) (lf 14161207443)) (node (lf 16308986037) (lf 1080973869248479299) (lf 16308986037) (lf 16308986037)) (node (lf 1522266157846519874) (lf 9371909852132142661672) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16175145137) (lf 141302814277658) (lf 16175145137) (lf 16175145137))) (node (node (lf 10404369013426366930954) (lf 3506545) (lf 1062940778772611098) (lf 10404369013426366930954)) (node (lf 12416524441) (lf 6862900443329807499280) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 8043708259921224646714) (lf 14564384969) (lf 14564384969)) (node (lf 9150697582724241866934) (lf 1126008769299300422) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1026915284316102788) (lf 1080943082922860560) (lf 945866983562952742) (lf 1026915284316102788)) (node (lf 1056817) (lf 7600770212876601507868) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 137449759055994) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513899808129212) (lf 13557104648) (lf 9445872513899808129212) (lf 9445872513899808129212)))))))
set_option maxRecDepth 524288 in
private def p40447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266c41d883d136625e437b861109c21fbc5cb83af011e4e5a9dbc821104a35c4575862d083e10642b685730aee15ec6b48d5f1ab22f4c28181672736014c00953b5904620844128d711ae6106420987190e3a34fc95d8332a7674e945cb80352763059c5e953a58c62107c20e808f01f54b669d5882115d64b6438486490cb23d7296cc821274a209c41186cb0832104c96c93afa75a34fa96cc821104a35c44138823275635cc38e92d91f454e964108aeb274a1a0c9d4c7170c914e964108aeb104e208c36593a9275620946b88d731f461c7469f810127494ea6318862d0e12192434193a8a75720844128d71104e35bc57588230c6218b433686710cde33646ac93ab275e194438486cb27534ea423653afa75620844138d6f104a35c43378d590ce233643368aeb0832104c38b8101061e4e943298332a74b209c411841d08321b2c0f3826b00924e929d6c1e706654eae9d58821104a35c44118d730c5a189c2918d5f0e363d92443c843110d4eae41088271ade20946b8866f1ab219c466c866d15d6208c318862d0ca21b2c236870b27532094411841d083219243a2866b03ce098a9d3c70b0e854e9602a8012a7473afc3c38eb8a7434c4c4cc539f934e254a9cec6530d954e6e316841f0832058c00f8166a733189c20f841303394e5e0ce8c30a72b08b468552a58caa24a638592a490630014494897310614e4e33086e6a723209c41188210dce190c3e7538f8cc6114a9c6c6310c5a005423b538b807e22b4423c9a7108d4e2695c820ea70f22dc971d2e308714e162aa8452a7070c640f15381904e208c364537f8d1e1e929bec2eb03ce098260ed37d07460e7c60e537d982e0eb462144538852114a9bdc4eb08dd4de641086e8a6ef102c30f81bea6af185c9ab851ca6e7185c9b9880aa6eb185c98b9373937e25129b8c3bb26df073c0cc536d839e0ed41ed8420a6c70f8c10893628e07209c2788702a6d7084c13053699caa395c21053678ba612729b2c8270e054d4e23c84ca9a5b23b42004ca58a1a143c38985ae98ff329405680ab18fd329665280a91a591e069a98400887f10a421f80128efb1df43218780a6c70d643888310a6c3210c4a8535f907a266a9aec9b511850c6e1e3831aa6b7073c2ed9359812a066a9abc94726ab26d4497494d9082253430b4915929e2452462c8c512fa26e29a9c8eb137f27044df534d911221ce4d4887286370e741ae8401269a0c6a9a8c9b511ad4d3e134802f08e94d3646b89b511d94d2e2c587a2a69306049a3c9271117263c4454e4d8d261e92725ce4d1c9610829a2c1d1265618b4210534383260c8c44988d9933a23629a0c70d0c914cfe32f8648a67b192c324533b87720bac210415f83a2057a0dcc1cd03714ce62c284eb08ed4cde7558ead08414cd62ec8800a6671bfc37553318cca1922997c7150c914cb60e8858d02c94cae0e88164a65307341ef81b891fb02f499088fca64f198c3245325885641aa991c6610c9122c605e88b12643263c42b531f854a4c6298ec42b09014c6e40886610f0523964e088e4a6330e6413b444b8852112a407c8190bde203a98bc819101d4c5640d85c90802064c4769313936a2242988c81f0dea4c3e200897b12fa23c2986c9b512ed4c2e4c789aaa6130a4c04b53078caa1922982c7110c9124de4e08936a6071c443bf53019382245a4b6c9a712d94bfe95c820aa5fb255431d52fb8cc21dfa97cc8b310ef25cc43b52f78c4e187c08085aca5eb18c4313801f00264bce00a84a2a5a3167496852f18c62107c20e808f01ed337e411882125e21ec43db87bb1bd1336e413882519c2336c3378cdea5e3208c41092efa5de363c6cbc7af1b2d4bbe3da87a91b194b26411882125914bb64a18900907322dc27f883912594bae95588aca5d320bc44552d5904e209496a52e7907222da972c8b708764b8e41c8902905b20b421288fb08754b3e21392cea5c306840c080bd25bf222442ac9a910a94b761128235045a38d4794801703fd4a460eb9290a5b710940eb8827104a1a5434b8455044a10dc1058901128622d296cc6590d294b5e41880049adb209c41286730cea35b2968c42725a14b5633986751bad4b4e07f8012a5a314d4967c43b09fe4b3647d89a9124920a64148004a597149c6af48ab907222aa964c715258f0e643e744fd884e13f295dc82710464aea962c06f04f24a5e002929703c521a64d3886882ff01b40c2817ea587007c00952c1928624aa4acc9590c751c862138721257f18ec27e895992b24af64b98928a5770a5436552b98c7622bc4d48954a56f08b410652b5820e3af2959c63d104e2094318862d0cba11bc34f52b18c5a189c29652af830a0442956c9590c754aae4d388a0909f269c427482f931e20ba954c0f1003a033a953c7571a754a964128823065a1d1278fcf1f045a3e2278bcf17045a3d72951c82f00094a8641288210aa61de294fc10106254a3e94788ae906b18ec4ad8833906a20cc002529d81fa4a6e0128012a533001494bc8a1134e20a294ac01d00254a4e21d929191f64a3e416882b90560012946c955251726a447d528992ae18ea943c77906aa1572942c9a9115d4a0e413882125030afc374527f884a3dba93ec1d7041d13e621384f8a4f7137416f86730de949e620e84190422098a93bc43d08d9) (ReplayFast.packedGroup 6 0x1f649648fa8a703254c31d52a1a74e208c4138821104a36fc6e08dbd0c6218b43138f650e3636ec9c0863d0c7e192c2918f5d0f0e19bc6cc846d25423da29d7cba7006a35c29d3c827104619443645371904a20846df88231b82106420987190e3a4b2e1998d469f5b22444da887e92f720fc4bd4d7182ce2f826b7c4190826356e38c83329ab3009c07c4d17883a104c00981f319b3005415140a1830609e4355807501423992484c827104a1a5c02e86948d3f1a7c31e869c8e9b25f448447478e9a18fc3a34c8f8c860c3a618c01900252f4e20e841904c609a45cbc01725292bae0ec8332918318c431384a2835f210c4604095812a4ac466c40959042209c6b788251ae206bc6ac866f09ba208c6b988170c4e1c6404a864d0d2a190c3a28aeb1a2e0b6c35583ad0dee25dc41d89b30fde17249b88c3095d7025432688251046209c0d786950c861d1432f869f0e324b2c4108aeb083a1064209937d03ce00cc1518015172e35a45e94b9780e220844138d6f104a35c40d78d590cde15dc26e881706de1e444cd883d191e07244308c3101162e5c17080ee991f01c441088271ade20946b881af1ab219bc2bb88231ae6205c9db8c8f0d522e5c0478d5a9ad318b420f841902c64e6c6afc0fd0025025641088271ade208c6b992cb104a35c40d78d590cde3e843548d5b0d56345c38c857715d618b420f84191abe01c40478095172e30c4647836f17a6059c0b180fd25e9357e41088271ade20946b881af1ab219bc75c8627083e104c731819d186234fe0c28efe99b3208c4108d73104a35c46af871b104e35bc0d78d590cde4b2c31886270832104c9d38d5b094601c469f93b11f5a1aac68b808f012a2e5c6188d6906da0da49d78cd89a7f189c31892cb1042208c6b988271ade06bc6ac93a71ab6128c03888251ae219bc575862d083e107420c8fa10d56345c0478093012a2e5c6188d6906da0dbc1b48cd917a634fc0f3826b008e004c07e8162a763209c41288230c9a1d0c3218694835f4b2c41088271ade208c6b981af1ab64e9e3548f60a74b0a4c04d52d98aaa05020d7c1af0066209c41286310c5a189c96c93a508ee4acc34b864d0a594e9641088271ade4b6466c81af0066208c6b9862d083e10649d286ab2766345a9d2c823104235cc4128d711abe1c6c4138d6f25b2336433892cb1f423eb432693a6a5b306bc01986310c5a4b643368476a5b34e9496592d91f5a3e8434593b1274f209441193a6a7634b2c9d28fa10d161a0c96c8fad10422bac31686270a4a4eae3848648a5b320844128d71104635cc31686270e324b629d2c1af00664b2c41088271ade208c6b986310c5a189c35593cb1a2e4e945cb84a308ee01c404a866d186235a46af93ab2786323a9d5c1af006620844128d710c5a107c20c857b2761323e41188211ae60ebc2e488271ade138417081cb104a35c440b841f191d35a641188211ae60ebc2e488271ade138417081cb104a35c440b841f0e3615cc647c7911332266c41d883d112221844a4819101d6185c0d480a326ee323a281c2bf044506be318862d0a0619b423b8821104e35bc4128d710a0619c466c88231ae6205c9e0805d00b62f4c5cb81c909c206bc6ad86a91ad201c40778865108225fc3794d699042209c6b788231ae61aa49658e6500ee35a20d7c821104e35bc4128d710a0619c466c805b172e01745e993c527824b2c3188627035e128a6b4d399186106be41088271ade13844128d710af607244118d7300e203bc42f886110c620ec41e883f11862204478894b02aa06bc61880951a2e1aac1d68284835f044c41188211ae6205c30f841f081617241d78617080206bc0de8c8e8a074b2c41088251ae2209c6b788231ae62bac318862d0c4e107c20c93c70d561aa468b8d5b27964f242518071011e02545cb8c3103960b842e483af2756217c41d88910322064c9de85250ada15ec6b48bd30a064efc97a8162a79720844128d710c5a107c20c836f278a4ec29e4c821104a35c46af8573104635cc38d88271ade4f1c3548d5b0d56345c9658817083a104c3c8899b107a21849e48e29274a38c45cb864d05c21d343a193ab0c860a8c0f38696a79320844128d711abe15cc4118d730e36205c3c8899b107a21844138d6f278e1aa46ad86ab1a2e4b2c31886272782128c9d5c071011e2e5c0e593aaa78f4b2c7b053c586da0dbc66c805d17a54f0e38c852ca7830b7c1708cd900b62e5a9dfc62d083e10640b353bda59620844128d71104e35bc4118d73102e18c43168627083e104c29681990e3230c43c893b7030a266c35586a9107a345c6ad88610946023c5cb93bb85c24eae27080eea59720844128d71104635cc316862727564b2c32586511f464b6638d852d1abd4b2e41088251ae218b431392d9259615cc2928d5ea7730b8427086f6a6b30ea43f752cba5b2209c41186c90d962084313841f08264b2c9dc935918614ee69d586a5104220946b888271ade208c6b988170c5a107c20c85c9075e1fbc9db89b307f60db41b7883b19b22f4c4bb81670dee017426e8d58a59720844128d71104635cc31686270e321c6c96553b7875e17243c887ef276b26649cbc9b513654b6641388230d921b2c9d586a5104220946b88d6f1ae6205c313841f08264b6466c836d05be4ed49db87911332)) (q (ReplayFast.packedGroup 6 0x3de47cd85351f5d07b64138823104207b46788deea54303ec5d84f018cea342a6f9c65504010c7e688866f063d2fae3388cee97cf2fac3aa8be69b7f208c41088251be2209c6f786310c5a11dc6db866f006e38a26dec7551bb135664128823104237c43aa8ddc99e31ab46904be19042209c318841f083a03e45d3c0bf01821bb20f6c827104207b2589c827104a1a7c4108ded17d2342c6d88675063f00ec71441ed8d521abc68f40a1904e2094318862d083a1064130846f0cbe1a52042ccf1063e1c64050866d03da20944108dbf104e36f440b808527362f842bd8791133620f44bc8b131ab22e9c6ddc2e11a8f138437a4b1381420c7c326882727790216042882110462c4c00980a1063e1934412862d0c4e1c2c08085250e8533c64108085162620946df836d06d20d8c6788d47012a37cc17c8012863f0c7c0f68821104637040428b13104a36fc31686270832104c1998d690a4e351c5f08dbb18a71c7495a431f83da20844118dc108260214050866d162620946df88170c4e107c20c810100264e6c1998be11a8e15ec1b7831f0332040c6294d598c62107c20e841900863564130431f8e3a0ea418f8ebb8f22235c4da89989be720944108dbf0c5a10641b7836317c20254023812f2655366631686271ae3149468ec101002532b641388250cbe094c34b486790424e6462992a1104e36f44118dc1082610740f682a31a3a1aac144ce651d7606147804085814207b49508821104637044138dbd104a189c20f841d0826021414482a31a3a1aac7328e2d033a314c03a8ba7009a013c34f4289810a028433681ed254220944108dbf104637044138dbd102e18b420f841900e200549b88e2d1be6059c3558be11a3a15ec1b780870f222e9c4d182e109c203bc048c84310cd0216050866d03da4a8441288211b7e208c6e088271b7a205c316841f0832104c0198cad02ce2f842bd836f01222e9c04380851a3a314c3558ebb276e040c38c92ca812320944108dbf083e1064019862d195a059c5f080a1083a07b41448cf104c2197c95088231b82209c6de80371b321a2c6b88d1d0122314c9868d471dbe1c740818ebca61b104c0f688211626106419992b38e1619226b8c6ab1ec132b6019841d03da208495088231b82209c6de86310c4e107c20982a301f634749e08ba6851300cc41086310c5a107c20e8419051203ec9d74289904a20846df836d044a00cc050866d03da208c6e088271b7a205c316841f0832104c0b392b317c21a5c2bd80350c9a2e9c1998087010a351c68e8c530e3a1aac9db40a183da4a8441288211b7e209c6de841d08260284151828919e219c4656938d002a021c6cc8e2900722e9a656c821104a36fc4138dbd051233c43388d711626004c77f81ed104a20846df88271b7a0a2467886711e46187c20f840b261a3ce41158e29003e0074656530d904a20846df88271b7a0a2467886711dfe187c20f840b0056009c656cedb037a3a4c0d08caca51b00d47144d71801220944108dbf104e36f41448cf10ce207b495080a1082610741518b130c4e187c20f840b01fa35a475c81991dfe3b6c0de8be1013205246568d711c510a260f692a10142104c20e82a310422c4c4128dbf104e36f430f841f0832102c13582630042005400982891b3219bc77f80fd1ad23b6c0de8061195a35c607881a11d250a269508413083a07b415180150c4e107c02d8199013102860f692a1104220946df88231b82209c6de841d083234743558fa10cde19c46cc8cf104d6016c02a8ba70142314c04d939883db4a8441088251b7e208c6e088271b7a07b400c828919e219c46b88d1d03fe1aac3278fa09ae30a4c0f6443388664a3431d428983da01c40ec8821104a36fc4118dc1104e36f440b8d711b3215dc26e866f051234740f38d470e3a0ea41b4879113320c7641d88d706393b7e41288230c5a189c3a287470e121492144c2db0d560eb414486f7261a230a6b8c8211ae2016c9a88ba69ae307b400c92a110422c4c4128dbf104637044138dbd0c6218b4313841f083a10646b887190e3a1c6c6a38dbb03ce34743558e2d02ce149c75d8be10202052404d80131dbe009407c4d7183da006403881d9104a20846df88231b8218b420f8419274a314c04f85c9075e079c6a383692686040c6b85343838e4d0a9d2c41f0c4e104c0cc535181aa07b400c93a483db076441288211b7e208c6e088271b7a18c43168627083e107420c8413276619b433786711b3233c49e18ba703da072c9e281e71a8e0ea40ce8c5326a211d4134866b25054d461b4803300ba2f842bd810302ae0c8c9a8887ea69f18c4316841d083201249a753c5904220946df88271b7a4ecc3378d990ce233c49e18ba72542208c6e08627083e104c68e93c18d56399403a93c083db20844128dbf104e36f49d9866f1b3219c467893c3174e4a844118dc10c4e107c209871d1a8e079c0f68d1d01424f029e1c631083e107402d80faa783067462953bd904a4efa9d9d3b31042193c41288270c4e107c209819d18a64ef49dfc6590d2d4ef641093bd1a8e4ecc95088231b82209c6de8631083e10740f381ed04ba347407d80a1174d4ef69528821104637044128dbf06d20ea438e81d9102e0c7446b883b13321e442b992b11b754ece9508821104637047d092a51f46) (q (ReplayFast.packedGroup 6 0x107400a841910be09ac3368791133620f44778997108a236c3268edf0142330c10b8205174e025408a83d106710a1e4118821104e37bc4128ded0c5a189c20c8413050d02860638821104e2d4442080130032238c5f488231bde20946f6862d0c4e106420980a1050d210630f841f081603f40de40a190821c2c9528719018e208441288271bda238c5f4836f0af6208c40b862d0c4e187c20f841d0832102c004801510be09ac336864d0f221d0c050899b0a4a20f44778ba725b206f25d3c217104220944138ded11c62fa41b781c9104637bc40b82f70422364c69c83a30792100416982cf1762021c68f485f802a238c41388250c6218b4589938d08de1974326869690831c2c95280c711c6209c4108b51104a208c3168627083a10643a387450c9a14940808013002a4e341358b1288af31942e4810326a23eb40a9430191de100210bc0c7104e20845a883011abe208441388e317d2085c0638b510602004c4118def104a37b4313841f082610fc6a6871d08ae3af408193d088af238c10b8821104e2fa40638b510602004c21f8825104618b431387470202149221fc8271042187c20f840b05f202540de811519850c06410882711c62fa44118def104a37b4318862d0c4e107420c8413003200541308b13271a11bc32e86970c9a0a1e29683331b9a314c6a64217842e209c41086630dce12ec76b42318602080a10bc0c7104220944138ded11c62fa41b7857b0392208c6f78b51102e18b43138217006600540aa8013110a21044d082310cda1e4438c871b1b9a04042934231904220944138ded11c62fa41b7857b0392085c0198155110220f44a4887f1076230c448861f0816107c42f81c1198639d47698ecf083a106476d823104c64e547654231904220944138ded11c62fa42bd81c900e2208c6f7881703b20a4c68f83ad05020a1c16c823103da2ec4685808500b602346d88c6508ae17240c881a90c2d085e41088270c3e102c20f885f0382330c73a8ed31d9e238c318841d01f24f2c10b843f1762193c15280ab0cb24b6a42fc2c51042209c69c843f0146208441288271bda238c5f4836f0af60724038803301e205545d8888105a620f443080e6887f085c1498272842f383c76788271042107420c82611d9608ac68540c79042209c0638ba7104220944138ded0c62187c20f841d081603e400f8045008607045f5869f1986084e76d8e9303423bfa063c821104e238c5f488250c5a189c20c8413018e4d3c1098049042e097432c86950c9a3aea10bc821104e2ec49a78213009236c426f80210066107420c826303b2208441388e317d2072403888231bde0a4c68f83ad05b20a0407788c3136a217a109d34f104e107420c843f26d609a4109821726f14dae41388251042107420c86590d2a193c9b586e8887f208441388e317d22ec49a7843f278b18b4318846e887f003400388271042209430f841f083a1064205802d005200bc0e0826904c2330c32e864f278e1a546ec843f022e37140558e74a69f20844138bb1001a001c4718be9039201c4685803505ba4d3c5898e07107a218407780e709aa028c6e2843f2789381e16e8035104220944138ded06de15ec0e488170c6218b444088bb133605540898e0708ea19b411f878f040a1d3c9e44e07801a001c41388210c3e107c205843f0052371470381c10156330a9a7c8e3018e001c01180691042209c4718be9104a18c431686270832104c23686590d2e19343278ebb866614b46a681071b99031e41088271762003400388251bda238c5f4836f0af6072440b86310c5a3aec9e984d509be37146d8843f018e342c01a81571c16221400f802110823a8c4d093c927aa11b2063c007104e2084006843f00924d3c9e28683018e1ba275dc821104a209c6f688e317d20dbc2bd81c9102e107420c82d305ba0b6469c8d0b1a3e084c75d81571c16221400f802310823a8c4d082932792098c9eac74f0cda1e3a9e9c821104e2ec44128ded11c62fa41b7857b00e2208c6f7862d0c4e107420c93cf006600dc01a8db11a164d3c33693d504c23aec68f93d30e321c6c2968dcca7a7208c41088271bde0eb40ec88251bda238c5f4836f0af601c440b8791133220ec46182809d7700cc20c841d1042209c01a8d0b27aa09840ec80371b624d3c33688251bda0dbc2bd88231bde205c9e9937d1a9a1c7475d8322a7ab209c410861f083e102c013802b042639c40e08d390152330a9e9c8231042209c6f78627083e104c1d793d1833231929e7c1c902ae03bc9e6c881133a21829e5c6310c5a107420c826908ea2c4a9e4c827104218b430f84190816158c1ac8dd9023202529e3c827104218c420f841d088e008c2218dc501f236c45d880370156381a9e2c821104e18c420e841f01f22ec431684df08de36c2471d39b275e03f49e248439086238a9e2d3b32783209c4108b5100254ef64e088daa76718b420f8419002a059a9d7c41f083218b40b15399929e22127accf690a6a3d629b8c02700254d66099932aa6a30ebc0c94f018e3a4d6270dce1b1e9a11747ae4beb904e20845f5866f1e012fae413882117d636c2946c67125194d0e44d8944a61b18c420f841d018203da965c61710c722044ce8948907f20fc431489b9382226a95ac1571f5a064a4c6c9a913193e6e32a874499e3) (ReplayFast.packedGroup 6 0x49602c8113104e20843168627083e106400b816317d2045c6ec81251b9a04a62808524824b208441288271bda107c20c8059022618b40b18be906de18c420e80a101f62ec44118def075e071c40b8129024a20ec7208e0b11da038420040db8226209c410862d083e1064181809502c6036a095c821104e102c30f80590226107c0de8cc3034202845a8841d0832104c098812d010a11f49868bb100ee38f400e8027268a380c130812b17d104b6413882108f204b46e2413180b2068405081311c7a061473841318226209c4108b51083a1064209840b003a00a4013934517d24f2c08b81152792193c6ec80950cb61dcc324412d9042209c205861f00b2044c20f81bd198605a40d281a1014218c420e8419082604b44d889b3136e211441d883d122e251c098801d004e03ec9a2826117622fa46858e07162504c64118821104e37bc2e481c701422d3c5a688251bda205c318841f083a03dc5d884d5000a185c25488370ada15dc971412d814218c4313812d0d4a128a096c8231042209c09840db822a2fa202cc8231042209c6f783af0b9220946f688170832104c02c883b1366036c09686a51e021fbc6ad8d4c825b04b405088c0826337bc1d785c9104a37b440b8f010fde35bc6a6412d81b602844138821083a104c042812d0546347c0f6807b1cc904b606d8059107626cc4118821104e37bc2e488251bda205c20c84130d4a4e9c78083331a99036e4138821104637bc4128ded075e016441d89b30b92205c06d86a50fde1c6c6e687192561036e05086310c4e128c09680db002e016441d862d0c4e021409882170362149407f8ea3030a3b1a10bc0591076036c09880171042209c0508b510c5a189c722801f03674b4c29241b1904e20845a88077176201140094131802e208c41088271bde20946f68dcd0e3615cc098892f0b921472098c82710422d4408281b2825b016441d89b3125e208c41088271bde0ebc2e480a1104a37b440b86310c4e36c42bb812d1b9a1c6c3f786a5094602140f68f650a3a1d1c0f381b0825b036c00b8821104e2d4409681b10262353408181b39ad22fa20d8c0a1104e20844128ded17d61a7c69f8e628263036c0ec80591076230c410882703ce091c12e8d1f02624a94413882116a218b4313852702022f4a098c8231042209c6f783af014218c420f841d01ee2ec403a82d9050104b606d8631083a107c0508821104e208c6f785c9038e016441d889126a220946f683af11ae07640988d4d025a2ec407b8821104e036c00e801716a2004c07e8ea2825b209c41080d500ea04b468f41318e3a0da4191412d802e079c031939b00d1036e413882100b220ec09480db1b9904ae01a8d0a825320844138631083a107c05080fb176226cc44888231bde0ebc2e481c7104a37b440b86270e361fbc352812526a201dc093c4a310cd049641388210c5a107c20c810502ce2fa206dc62d0c4e4a9429640599042209c0e380a1104a37b440b86310c5a189c20f841d10fe266402c8be90af60dbc0aa81530066041407d8dcd176200dc6d884770a5a1c64336879080b318b420f841902c626640508821104a209c6f688170c62107c20e81291bb215b40928bb101f604ac02b80591a161a7c1b68e631d721e3c0c280da824b208441288271bda04a46ec812706da049468541279042209c0938d4d025237644108827102e26644128ded0ada18b420f84190826059c096801708ae0ccc38c8790825b20844138b511ad1049620f84190c5a059c9cd8821104a209c6f6856d128e208c6f785c9038e2d4440b805d00a236c426f86170bda330c09280128253208441388ed104637bc1d781c7104a37b440b812d025204cc0988cc3012a0d8c1e884011042209c44e81c7014220946f686310c5a107c20e841902ce06cc10b8bb100ae03dc095869f01463ae473181850361085e413882116a20b746858051002506ce413882100b201745d882dd1a15049e476889d10fe208c41088271bde0ebc0e380a1104a37b440b8631083e10741b4821717d2049c305856d0aee37646d893af025a04cc661809507a210040da80a301ee2ec40d98827104218b420c83f305ba036468581b500ba330c096932a8367208441388251bda049c2bb8db10ada3764305887f042e2fa41b488ed113a208c6f783af038e028440b8e45025a04cc661809507a210040da82dd01ba342c02e8e028257015c02c8bea81b7251c44e88231042209c6f785c9038e02844128ded102e18c420f841d0eaa02540958cc30bda185c0d980a301b603dc5d84127904220944138ded06d2208c6f7871d102e26643c6879110fe085c5f4862d083e10640b3816308ae10fc09481271bb21d5404a445780a601445f5443fa7364f0210bc369038e15ec08181528143208c41088271bde20946f6807111c62fa40e4857b06de10fc6a680a1274a115a063c1c90b92040c9a840a1904e20844718be90142330c08b8dd90226217c10b80c716a218b430f8d391a3a157a21fc821104e217c0638b5111c62fa410b8d39002603f408082f9087e2e9c04a4dbda7463af269cc825104219a41a987110ef522f64be88bc98a7072495a4ba7904220944138ded0c5a187c771855f1b79236e200815511de22064ce888090bf208441288271bda238c5f48019050e1c641b7857b102e)))) (q (q (ReplayFast.packedGroup 6 0x1c41098033014219b438c8823104220946f88059102e07241b7857b0f22266c4ce886110ce4eec5da4867904620844128df10af60dbc109803303921c64050866d102e1e444d0894f110a0554089877308d60214413841f0c5a187c20580f100b6070434b8cc70cb6045c2b18ddc90bf35a45f647738142208c9d8882100a62d6c6cc4053842600cc050866d010a1c644118821104a37c45ad8059104e205c20f86270826002400a8edf033a31a40e380531b6e1a7c26e857700a201345f68bb506de0b843c8899b133a21844bc80ef277201d43528d171a41014e41188210826189c20f8015033a31a40e38017006602843368719104a37c402c8817083a014c0278bed176a0dbc2bd82e109c21e444cd899d10c225e407793b9050f01d435282a31a41084e05082130cba2084411808516b64aca109d3c5104a10640508085104e107434f86950cbe24a413040a1883e189c2098199050e208c41088251be2028402c841f0c3e102c011801f003a0704663831f1b6e19bc109431f8c6218b423642879042208c050939b17da208c410841f0c6218b420e84771b7e36dc5da8e1b005203e2050c821104620946f880590c6218b4050847710cd0286410882318d220946f88b5b00b218c4316862700660a1c1b7857b1eba19bc3388db71a2211b402a805b01422ed403882e109c24f3c0828d711b9d0a2600a8012850f208c41088251be201645f6828700ba34443388f5c850f208441188251be2219c02c40858caa1934042831f0512217a042c8231042107c31384130ee60a1c0ce8d211b82021403d8c68863f208c41088251be2016420e8419271a4ecc00a8db717da09ac18f42898c9a195441188211122008c1448be1176922464118821104a37c432680590c6218b423688679b6e19bc7ae485f90be208c080882116b6004a42fc64d104620844128df100b218c431686270a4a373c7ae866f0ce236dc688846d08ee017402d803317da2ed4170805909c2208c41088251be20dbc2b9841f0c4e104c0508071279e041441ec19918d104960928d7290771c14326865b0c9115b634186488513208c41088251be2016420f862d083a1064017802d0046098c0b28d11251a2fb213dc5c926a209ec3f741318aaa04f2042c827104604c404242878c62189c4334125904620846ac81251bb909ee4dd81ed929e225a0d8c65d08ed066e41288210eaa04646878bb3006a383a093c82510422f9a092c1191dc5028638c8429104a208c4108627083e107420c8413033620f477892a50e16028431e866b0cba1d1413182f7012a049c13682a30d4a04940d88f390ada081c613412580b220944118821102e343c60a8d11199e071c2e483af05aa04943f7939711d906c602c8825104219c46338d3b1cae06141038eac824f18c43138287036207b409341b18c4e104c20f819b00b22094410828903623e82050c6270826107c0cd871900b2209c41288231042205c42f88910d9e021426c81ed051239947928c6718d2307c050827b0b8a0b6c5bc87ef136620ec4bb86f70ce219bc60a93c318952246318862710be219e14384a290bf1dcc324483d8e1620f20c7c18f18c631140bb8c0c908b12ec98e418f831e328c0b68d8e907b10a413a93270ee7107420986550ca20a8a2b6ce631dfe061475c4457885212ec23e443f885212f42404287904e208c32886ca842f4c3c37b41b198ce19c460a418f82e205ac660412b8cc61b9a06dc2071e71028603b8079183d016641388210c4e107c20980a100b206746324059814220844138631083e107420c841308160164089812b01f64d145d88be901b6021403b8e0302923902098c6cf03da399206dc6310142036c313849c8257036c4138821006604ac6e68ef900b2044c41388210c5a187c20f8419081606f4661816b02da364c10b8de28257036c02c8113104620844138def075e17244128ded102e18b4313861f083e1064205871b0ae604ac0de8cc302da378c2d785ab0f4e13dc3f589b7107a24c428d8105036104ae4108825104e37b44118def00b2044c1d785c90c5a107c20c81b10ae6071c1b7810502ae3eb40c7412586c60f3c20040db80b2044c05088271046208430f841f081606f466180db1bc605b42f38e49050e2fa408a8095024a040c6a6812b1e160bdc3e8412b904620844138def0f660bdc6c94125904220944138ded06de15ec4118def075e17240e380a1102e18c420f841d031e224441d887f128e055c30b803301c64a8206dc05902262084413862d083e10640d880db1042209c205861f00b2044c20f81bd1986208c3168627022e04546ec8095025604946e685010b5a157c3b987ce8257208441380db02623734092c1051d4d036e410882716a2036c092812a850f016408993ae842f04c40d8c16317d104ae095801282632084413840b0c3e0164089841f037a330c4118def104a37b440b862d0c4e15ec1b78117022a376404a85010abe16b43a787a702621c7417b8d4c82630ebc2e487eb276a1e3206dc821104e102c30f80590226107c0de8cc302d6036c6c941259042209c205861f00b2044c20f81bd198605ac6c981a3104620943168419024a04c40b18be9022a0a1c04a82f70e8d04c641088270816187c089841f037a330c31686270832058c5f481171bb21404096c3990b59) (q (ReplayFast.packedGroup 6 0x156c42080a30c8a209c4108631083a106413186ed099611fc978846d00c62ec40938c451eb9049e41288211a6636ac0cd81269a671d4c3ab8da6908319944204d2f884a10da692c0870545348e5f58da70ce2339a683c4251e9922860f1863b273e2282420c66310812d3679c83371db52c4e7c2859d1df10166412882100b2379c3388d06812b2d345898823012a2d343d68d6a90832104690c8210c86208c96348419d0a19844204d1f91d21a845d34d1d8d4218ea68bcf391dfe398c0eb806d18c934464138825104637846808d4b1bbe1c747d14d05884a4b9493e4cf9904620846d58da30f5636a25d8c45500c2386a5adc82310422ec45898d870f563612420c41908162d6c07e835910823414321863d104e20944118821058a1bb413b84a509860bf43a28cb11ede3e5477c92d11f092d6e1628d050c3e18b42ad882710421964376831f094a130c93f8f6f0c3e189c2d68f9516b62e747c84bd3845a33a25adc64517a620945ad8f391e6e3bb45f5859d1ba219c467c4d0b9e6e4b447764d058c8a190c0808d051a16144a687cf0b1d8605fc7364d0b904e2084313861f058a1bb426185ae9a0b04042978827104219641628c270dda1294261927f1ede1914313861f0b5e2f4c7ca8f3316b7075c21d88fb135225547c48bb516b61ed431d4b5b9f122ed40eb863b10461ea45ad8d049763208c4108bb11b0533ae3a88cea9a03209c4128dad1bbe19d46804cad904e209465641e5845a0792684c42503ae4e2267fc22d03bd33f63388d7a99ab332c66a8f7c9997334c6654cfb904e20946eb87531ac533ce28b87871b9532c631686270a4e107c20c81630c3e156c7be8f9d1d7e3b8c7da85170a6e32c46ae811517c5338e96a8cfc99af334c66acf710a723b4a669c5350a763b625f5c82717d5333e1a8814496a32ed4413882516a21eb466d8d910cea35e25a8c827104a208c5a84ccb9f3a14dc7714beb99f64b546d24bb5904a208402c8beb176a19cc6da4cc79ef64a9478d4cc38ce219cc6984cad9a6e332c33a8d2e98cf209441080591bb619c467f4c65884a4a4a021c7b10f6e010a4acc95909fd31164138825188a35b46aa86711aad20e641c820e98c73ca400b8e34988b209c4128cd519ae19bc6684c278cc6196418f4c1f9d12109474d8827104a18b430f8e750ac60cdc29d8d651ac619c43378816982b4ae41064bed802e0282025c6450026107c31684190276012c0b34be99ac62f9e66986711ac92f866798cf50cde338a5dac82510422fac6874909904a20844848bb50ea61d446914bb59042209448480950eaa34d25d9c66f19f92ec66e987ad1ba92e9e4ae863a973b1914321852f0a6a144c7c24b5b9f12191478f8235172e388a5a8cdeb1a1219d46d74b4d904602546a887ab1aa52c4e3dc87b3008526ce350899b83ae4bfa42bc0ab015a320a417cc7f173902f60d080bd000a20bc42b406980d2001c033492f838e04141b581568e7700dc16c8075279d1cae395873b0c91245e17680f6921334949538d32808f011c0b2447389ea0bd407c447188e218ac23948ed87861ffa471c4e326a5235e27585cd0c691bd640f86f48e7f1cfc2ea87fc9187208c1be87330f4106760e7819c9183051409f801f06f6059a44ec7110202144a44bc3af0fd922460998375017d22162bf85fd09ca18d2433c0250195219630b93430369218e2b8846090bf071c1d58075032520f600292e902f50a1e1b7857b0c2e218c0a940bf8b06058a050c01f1abd010e20984190c4e18b420f882110462d6c02180a1050e2fb429680bf1d62373c0ce8c690212353c19980171ad10a1e75880431046208420f862d0c4e104c29680bf033a0a1a05fc0bf1046208420f86270826217c41e40bf802a006405f485f8086208c4108b5b0c5a189c2968dcf1d62041442f4817a70e08323b9c2bd04ed0a1e6e7810518d102fe02188231042107c31686270832104c1998167017e14b46a78bed1d7a041c6e742138ca64aea0d9c36d0481028675888231042107c20c862d02ce2fb40218627274a028463440c1820a170c62940a1820a028205fc043104620844128df10c5a189c20c8413066614b46a7871f1b9d02862968dce810b387c06b8e5a80a719643734045929e2192021c823104220946f88059102e1c64050866d00a64e6c5f6836f0af61e444cd899d12f202140218dbb1769010e4138825083e18c420e80f9008a010c34f4085810a01c44118821104a37c438c805327362fb41b780a10cda205c2bd8791133626744bc8861039201640518125176a02fc0608d3d1b8e0b5426986f4824b0b8427080ea810b0164410882300a602145da82e1102e20946f8871927362fb41b780a10cda15ec3c8899b133a25e46a34085883e18c420e80fb003a03da029c0a10cda021438c8823104220946f88827102e107c31686270c3e1064209840b042600cc65680530ee611ac433819d18d2071c0d98bed06de15ec3c8899b134226744a7886112f222140aa8113050e4f0c34b865b0ac60d640924287838e00cc33680591046208440b841d08262ed402f82e109c24ee412e828701dd06ce41188210c4e107c050821300a602144128b5b0c5a10640d948678142084c0298085104620844128b5b083e18b4313841910ce2fb40d9c1631212190c0d9874290cf) (ReplayFast.packedGroup 6 0x164080884101461914321863d104e2094411841f0c62107413682f70d961d1497a80f9174a10c47c08f7b1ef21f643914ba5995202ac5d24baf904e2ebc5f386750ce236725f3c827104a370c3398d9e97c32ed4316861f0832102c2b1835902cb059404a404b809619847b4419b83ba18ec79486a104263eba025c65900963d74613819a80971964331804b1e592f7e212843b0eb623fc4c8c97313212f6e0ea81e28097012c7ae4bd38f7a26b64b989ac97a334747d0404b883e2104051827726ee016408082730c8a190c31e8825104618b4313804b0a5e143c5e882f70e8a14b25e8c31f176a05963ab8c44809721040eb80590202028c30f874f0c8a190c31e8825104618b45e88563184e012c19a813305ee04e43a28013171e019c6838e1b02ca1e1c7bd8e31046a205a5c7c41f0c62107404380f680972ed402c81011082028c412841f0c62107462282070ea631c40548b8f01f2007c0254bd1984e025202cc66300b12ece2ce8cb480b3199402c4b85815a02d45c2419b904a066a5d7c827104a2f825cec827104a2fa25cac82519fa336a097cf81025e3ee2589c20b0d424ae2484c645083a10641318269002e4b0a41cc825173901663308058833732b46618ccd0cde332202cc0591a423ee47a081d71efa1094316861f0ab6209441186591f4e24246658c2710722ed45ca82a503360cd493e88b711d225745898b510c76010c3d48cdb0ce23652589cfa71a423ee47ce86430c7a209441186270c3e09b417b85ad1e0e4b743a2859d162634425cecb131a012e5632c8fa71a423ee47ce88410146191441388251042107c31886270c3e09cc37684cb0b5a4ddc783847f0b3a4bc46808b130ce219cc0b24b139a0619bc674490980b219647d3862d0c3e156c4848b13184e20e404a4b139a421914313861f16261b8c7c885ad09012c4e77188410146187c20f840b038232040d08f06921334847dc8f9d0c5a187c2ad8841014619144138821083e18c431382a504e61bb426585ad26ee3c1c23f859d25e232d40548bac9073191420e841904c62fb41344095904a242469140858c5a189c2938825083a1064209840b1e723cdc79e8cf3266d0166690863d012a24a4109862d0c3e156c42080a30c8a190c411841f0c62189c20e8659172a1b8c02c80fd184e066c5d9827506220a4c0f980f7014216b470d931d10722e746788f811ef6021458987d9175d2ece31e841d083209b417b820303fa005c134419b81fa21040518643083e18b41879377118101665ca86e30cb2348404a862d0c3e156c20c840b06b2335c1098643033609d418681e700b1066e41388230c4e187c13685ad263a066c68a8d631ace35843558b131f65066e30f86270b5a2084093819b162637525cac095042621040518645104e208431886270c3e09cc98c86ed0526132c2d684a308fd16a619b8ed925a23b1a06dcf2f066e3b4a04ac62d0c3e156c321863d104a208c313841d0832036c32c86e304c6025413a83990b5a4c742d4830305ee309c3a28b95173a3cbc7ba8f811e363dec589822d0f0e340a5cac83912123e2241cc61f0c4e16b467c8f948b53107c42080a326ee187c20e84190cb2098c316855b0b5203f409f939b028916a666b8f89104a319c67d8be70337187c31385ad104a049c3a98b131ba1025620e84191082028c20580db0cb2098c37182a50c5a187c2ad8645104a208c313826d2722016419a835901fa309c04a85910b5211f4978819b10722e547978f751f023c6c5da822d0ea2336c5d8c7ad1a192e5620e841904c6209421885351f3e3e6479b8f2116a208b43378cf49073107420c826312123dd479c8f99084a075c41c419b883a1064131882503362ec429a8f2f1eea2e5478d4bb1883a106413188251f323cdc7908b95976a08b4675419b904e209441188211b3636ac6d28da91b4e339c6ba8ba109a619c41b682df079a0e8c0e59310812b4c7420e841904c6209404a819b173a3cbc7ba8f811e362ed4589822d0ea2340a0cdcb5b12123ea204ac41d0832098c04a8b9d1e5e3dd47c08f1b16262f4a097c5351f3d02565ad8f9480b3190c18992f701fa4c7402c80951f2901660938b1316b6334c3ab80591ee9049e7a283371dcd036e13982772632036c18182f70cb2049a028c01f0142014409e41278c86208c31e88250e8a10642058359083e210405193770c3e189c2d6862d0ab6191441388210c62107420982630dda309c25284cb08fe4bc49ad81270126066c09789091eb23d32484c82517d64b545d9412f904a04bc0b2419b9eea3e6429a8d16825f2ed43c3875119f23eda093c8410146191423f92f10c86208c31e88250e8a18b430f855b1042189c00980a1025e148c70d812702ca1d446de8c4b17be040c6a24165995234c40548ba4824f33e46d08d4317b6041c76140dba63209cc0cd86590c5a187c2ad8909083e210405193770c4e16b43228827104a2084318841d0832098c37684a5099611fc978831f01b6001c0a28bb102ca386c0938d55172a355c668928d17a12ec620f862d0832058c03440db8c8a0c7c20e841904c6004c06d8c45169b3dd47d48eff25a23e6206dc0db1c36007c5a68825176a1d4c3ab8ce281b720944108d33176a036c677419b8c3e189c98c85ad04e61914004800d01fa35a432c862d0c3e))) (q (ReplayFast.packedGroup 6 0x341c093831501b604bc7ba8f8102ca09d413c81f51e3608b4450804319b505960eb82a5104e208c1c3826d0d9e3de4350863b12aa255c4d4898f115e26ac10587bd045a1f64663412f83ae0a9441388231a0a10ec19a88fb12020c4c4d48943070e09b44448955116a1b3c1058f1703ae107c3188627083a104c0fc80a1033203e404b8d0f17a218ec11a86a11c59049e0258821104e1ba40eb86e725920a94252882306220c3c13683350d9e083c68288b71f02347c7bc40bd82021c5c318861f099610ac25288e30a261444796852f017a0c3c19a8d051e9902f63168627010b1d042964059809618c441088270dce187c37482c5099610ac02887170c92040496482a5094a4a0c411862d0832104c205856306b2144c287830f0626238c3a0826d0d9e0164327833280b31d0420f937700b20c7c06d80bd0c3e18b42b18be10109036e20e841903de098a042c8231eea3ea477f8edb1f463e840d0853b0fb232da02cc41908160d647408e9303ae307a028c04b104a2084316861f00a21c44943877a80a318c4410804b104e1b9c30f86e9058a132c2158627259216b423f841f26ee0a942529283104a18b420e84190ab6036c042805901fa025402882610c9e11bc34a405181fa014204ac04b104e2094318862d0d3a1a5c32592f508dd016602592831042209c37384a50dd20a9420f82c526ee4b2406d80850c62187c265842b0c4e16b420e841900b202547ce8f411f4e3ee4783859d024e00cc050831f002e318c131822d1071049e7d38f410c6218b420e841904d211d471a82351071025615280850c5a187c2ad8165012a049c7974095866a187c31385ad03360a94025841d0832075c1078b4d116a22dc4a188e9120224ac4ae8095025e084c32481e324f209a40f880a08427066c1828cdf0c75078e4128823063e18ec5da87a90f6a1d446f241658c6218b420e8419028a007c1348475169a05945da40858c5a187c2ad86270b5a33540428f9d1f723b8c78381a11765036e7448e791d1e3a7c9688e9a810b335420c840b06b218b430f855d01b60214093cd0b1e89036e77a8ed301b6068464540859a0a16a4093405981fa335402592830832102c1ac8821104e1b9c25286e9054a0b14316861f0aba066c20f9377083a01641128263254a32c404281d72592082c45a8943120224ac04a419b884a109c7b8409588763dc47c08ef50b3a13fa02cc0fd19aa18b430f855d00964a0c411882100b2025438a87ce812b106420583590c4e187c2d68b5b1f723ea40938b9c80b303f466a804b2506208441386e7094a18b430f855d07320c7c02c80951f4d01665f08b4c80970164080804b0c8a190c31e862d0c4e187c20e84190cb2199433086631212098c2b189290a5a143a05ecf411efa3c1c77181d7084a019e03780bc8097199442080a3009619640338f390cc23d0433186e30c8a2094411841f1a42309c7a28bb517c22ebc799847d26ee066c622821304ea2d4497884810ce619bc0f1448196a22ed441288230901084e6908f45184e016408086591e7219847a086631e5e1914321863d104e2094411826d05ee1b2c3a28f3b25ea3cf43ec8e170f0e11746d9419b883e2104051864500b2012c37180670cc6196479c8c27175e3ccc9bb847d0cc23d045f081010c8618f44138823066a0c4c13686cb25ea2fa2033c05925922104051804b0cc2019c7dc86631efa19647d381d70dc60a943228643104a208c20f8101184e2ed45d78f9108fa4ddc109827904da4bc4189831116a20cd418a820f116e22bc47489a912ba228c0cd8481974a2e5433887ad19d9066e21286730335084e21292c91f72075c31e882710461b2c96e8b131f5d078e5d88ce080cf016496481d70096198c32c86e3054a190c08080671eea3ea4212848104ea0c4c1888279066a0c5410788b7115e23a44d4895d11462f4410981e31e45120602c92c91f52109408081d7054a191431e882710460e1c13686cb1f422f44350895512ae26a44c788af1356083c10583371db63e2423e848125ea164471487bd04561f6479189291f45019e02c81011082075c051804b0cc6198432c86e3054a1914321863d104a208c20f9377184e2f845d787230a5e254c13a831306220cd409c8133041e004c45a88af171e250c4d480671202228c5f584810a02341c70d8743174a10e43c38f7a97d7191400981f304f2075c331865924fe386c21c8cff1e35254e391852f1082028c02586e300b24b246138baf0cc2198c5f0841f26ee04040eb8659054a1914321863d104e2094411826d0d96254c23e848125ea14043a18be9066a083c45a88b7128623a4480895d132a2fac7bd8bed8f0e1d6a5f5c425087211747168d1d1c712fa641286311082028c20f841d01f22ed43318659188a1d4c70d8ba492a74b240eb927f12a60cd410788b711d225747ca8d1d1f15254e02c81010c8a190c31392c90c3e16bc288851524fe2ed41878c45062a1d4c96481d70c7a3e547c586a10c7625544a989a9134e22bc4c1820b0e4a3c7c4948f8c8e472104051804b0dc601649648c27176a2ebc2f786610cc62f84089841f26ee04040eb82a509ee191432188250c4e187c04a85130a1e1d5c3a885af0a2a3114107847d116e23a44c4872304ea4bc45d2843109a215ac2538be78a7e24744be893a8e47) (q (ReplayFast.packedGroup 6 0x337e29a843a99b7160c0b34cd7a72e34b266ac3370419334e3278cd18cb21922667c33524f9333630281be97a33f04834823508ba2f441064ccb894a10ea664c4a50ddd331e1dc82e30841330e331844e983f1f543e785cf183d32c67308e5f084132b677e8efb084132a62769364994b26444594c678cbe319a645c33504192c4e29c8b12990314d421c4c7189ce113a633c249043d1e063c0880c98c70cb4187432f865e37ca625c4ef1071311601780292155309e3ea87cd076e1e7a60fc3bd0f3d2fae1bb869c97d312dc232844e97c304041884bd188721d5433e4bb58a5e10e24aac33724fa1d741528954976708d41064bb18e9a22725d7d2ab13692e963898512973b4bb421c4b95a322145c87a4b8f8a2e13ea5adc70716a319343244b4d8d3a1a5a589c337024527061b7840a936b08ac0ef49ab866e49f24d4c89f0801269e4c88912933b23cc44e49998d321a541c0898f8b021a724c2c59109fd260e115899a92fb24c4406497388ba10e24b7c7870e4925ae495863a92d34b3427d49618292048443b92d692bf0cbc1228df292bb13bc07c495b8f7e19224abc999272e1faa4a8c4e712a1255640186ee92a7145c87d495185e64d924a7c23703bd252e28b880109f6252696088a8928f0b2410f494587821e7a4a1c0d725462144040493992f61bca498c94d139124be213800492574b0427d49298e0e4c1a3acc8030eb1247e38a80fd06252476379891792f62272489c75d09fe200c2c887d48e77137c39d428783920a1a13dc1c704f5243e40d93b692170dcc9b14909885a3292483c1c7262903062ba80c0920315d4497404786fe011a431c4d710c5225e40d889691fb20747804825904a4dfa47dc379267523de4128e4c8f2320743c8478f903a1e3a0c8c1c70321064e0e3819290172064405480d90322032403c819100d202640c880881cf072c07340e9839603a23c6c81d0f191fa640d87e883bf07540ef4435884a10d221cc425087107860ea81e083bb07540ee40ef839603ba075c1cb01d51bde40f86f682af07240ab41538392054a0a8c1c902a105560e481548fd7206c3f547ef90361fba3f3c81b0fcd1fb640d87ec8de7207c37948d591ee2352464c8f71191226647b889891eb253c48f48e9929e242a44fc94f113d0016474800490f723a443d486f91d221ba426c8e91099223e4a1888e90f3250c43c486d928621b2429c94310a5212e4a1884a914325f445048f392fa2472478c97d122523464be88d091df267449c48ed933a24c2475c99d120d237e4ce88de91cf26d448748e3936a239a465c973130922364b9888c90d725cc43548bb931e25ba428c98f10a122de4d48960909326a442448b1934e260a457c9a712bd1a8e4b586a2914325a4351463b92b618ea30bc9510c2d22764a586169123252430b4889928e185a41bc9450c2d10064798400904723c42004005906e001227dc42709f513fe21384fe81db072c076420d83ae0832104c1d70411082e0eb820a8877109421d41b5838a06d239fc8230e7d216e412934a9083208c476483983a6245a40bc42d113902fe0e880be824b072c0924815903e4ee2400c1d527051ffe01693848ffb16149bd47fb86f24df23fcc4eb26cd1e9600c93088f47208c99a40fb83a603ea07ac1d301e903e60e980f881ef074c07b4197839e065a0cac1cf032911f6215847c838307340e041bd839a06f2287c42d0a1d1436216850c8f43207c93d445188521142226c4290899113e214844e8a2310b42884513885a144a0b3c1d102cd05860e8816082c707440b1447b885611ea23fc42b08fd1e7e41188008f3b20943d24723904a1e8a34ec8250f4118c6412879e8c5b20943ce41bb839a06ea0dfc1cd037d189e41088148c3f208c3ff45a990461ff2240c8230ff511ce41187f8886f074c239441f83a2224220ec3bf26b5106620088ef0827267445d440b8802185c9b088f4863f23ac2004213880223dc47a420f8cc61324014845283e303c404d41ef83ae4ada0ccc4250331078e4e088ca83374a2c451419983ae205a0b2c2bd004e034a097c02b199d049e14d827481b7024c00940bd857a009c111409588561922028c42d0c91010e410804b104e1b9c37482c5054a1294941882500a21c5c021877b0ef20cd41aa852f012a3a047978ecf1dda109421d806f034223f204ac1d71a0a3a2477a8ed300de0684458820e80b3250c42d404380a21c5c31888210096209c373861f0dd20b14265842b0202189c31686490086193402c92830c9e14b4287852f0832104c199864b012a341c25281271d023cbc7768f1300de07546324095883a106404a92f504c1010e025928300863cb2042c1d51141010e31888210096209c373861f0dd20b14265842b00a21c5c324862d0c4e010c0428d070096208441386e9058a18c4373861f099610ac94182a500a21c5c32480bd08fe164408092c90622036c7ba81651f01036e0eb804b1042209c37482c5054a014438b8101061e0cd410788b711d2257445a8943111e240441192830dce18c430f84cb0856192402c80bd062209b436783871a0e11fc2c892c9094a10dc70d80a1002a343c31d86a11ec1010e0258821104e1ba416281d70c621b9c30f84cb08564a0c15280510e2e192402c80bd08fe164408092c9094a18b4287852f08da) (ReplayFast.packedGroup 6 0x395e349826a9c470af401386651c461dca726c277076609ca724c2b305de09ca722c2bf04e5390e1df82749c8310dc17a80f71a1e4d943328e40883307540eb803506d6106411c4e4184a633d271ec6650ddd258e4c889629c7315fc46b4e35857e087a718c37719e61e743b1898487270e4c13a4e2d8536049c04e8e29876a4dba70bc66b005e385a711c21f1c3f09cc1ed8e1b86e628f270bc21f06e609dc1ed8def9bde09da707c3e5026e18040e04347857e19947078dd907be0704139802b0446087c1a38a3c9c1f181430386ee9c1b0aec1374e07852e09d2701c2bb04ed37be1398a3d85d60ecc2104a0d8cca087a437c86f125928261ed827693af0a2c13949d3804e37b24e6c62f0c42074c0e681cf03a207540eb89cd0012003408080fd13a63bac7558f0f1d9a1e947288185141228bc0a48117034238545248e7d00c2157421e80cc93a718bc0e681cf0c5207440ea8df113ae28f44e98ea91dd239ec0d08a2f141a04142928a70947b3b244e78e0c93af37c40e981cf03aa275c7648ec51d4239cc3d28def1c85275e6f881cd03a207544e98ea91dd2381c73d49cf83a607440108e02939b074c0e781d7139e1e947078e1b147a387c4eb8e231c2a385c00b89cd0025388e0e981d11a96380c7064e1f9ca2352c72149d783a6073c0eb80d713ae385c6a58ea1030a3b1270bceeb030a3aaa51ec9cf039e074c3d28e0f1c3618bc0e6863303a2075c70f8eeb1d5639447668e7d1c2e061409e80cd006628244eb8037147a10f42374e1f9be2352c7394e1b839e074c3d281cd03a2075c4e98eeb1d5639440c28a09145e05240d08e1693a7073c0e987a503a237c44e98e03802e380a70bc1cf03ae3bac7558e7d1c2a061400b89cd2529383e0e981cd039e07440eb8e0f1dd63aac72881851412275c5178e171d9a05240d08e15003a39f270bc00f000e00940508e7d01ae3852707c1d3039e009c015802113a639cc7508ec51c8638346f7c18501ae275a4e9c1d303a237bc7528e111cee391c0a480d713a537be0e781d11bde38ec7028e6f1c1706140a48a089bdf07340e781a1145e37bc70081851c1137be0e681d1034228346f781491c7d273e0e681d103aa075c7878ea91dd2273c013802b004239ec7648e131c0f06840a48a0c939f381c0ea8ee903ae3c3c0e680131be2352c4e78e7b03423b22703c1d51dd23aa40eb8f0f082e07340e78411083610240e880071be239ec6a58ec9034228bc50681850292392c00a8e129a9707340e88d4a9c07091c02f4df183a607346f64def83a607340d080d713b937b615e80ca9bd711540344de78a6e4b3a5d7c22b04162ebc4564de5839a074494592850876083408c811b1785378e38b850e9bc31b2c36683bd1bbf17642d44ddda5da25926edc66b089d376615f82769baf18040dd4dd5824610ec43d89029ba715f46e8c5fd0c69254637486ef12a2087a6e7c009000e4a2c424928508720104106852f028e0cd40a04dcd8e2a0c426e5c3df0bf606f2692c2ed1a49371e942928b08721d541064dc5865a0c326e1c715061d07c6078801503e202641df936e9b8303ec6dfc2e704e536f61bb8beb0f3a1d8c3b5933c9b771aac6d64db78b021c8a5adc65916b536d61dc83b317c2157a6d9c0ff0aae1c3c28748f7870223da6d8d35d050936be1b4871d0f1936b616d86f29b5717fc1f387750c4d36a613b827307660bb41514c1987821b1c30f4b91983201dc03d8b909833306403c8b729b4f0bd407d4967846a19f44b3820c8d17163c0b1456d8d1615b233fd3650c3e19fc6d2cb5b0f3d367e2c7879c9b37193c0fe41438e5a192209fc13f001a050a6ccc6450c821a5a6cac5a708fd364e38693229b230afc6874d8f84e60f7413a4d878cb21be43754d858b9a174c2884d7b8c961264663c6f90d99010e0218cc691af010c46b48858086221247dc04311f535e6021936c8c6b010c31a4421808610826bac28f04e535ce1c382769ae3164498e4d6f9a9e32fa6b6c16d188534ae03588329a5334a469587ab1a4d35ae00c809e9ad31c9c27e8d67a582261a6b2c94909f9358e2528d2e9abf09e41394d5d8be60f649b94d5b8be60f642054d59937e20326abcc4f195605ac6be4c798612192263bcbf118f205c463b4d5581e2018260ac1d71829354e11a820a9a9f36340b58c609a9b215405d4d4b86a204ea0f8c01503e1351e9af88909a8b00bc1104d43870e16443de4d3f854a09ca69ec1a100de06049a6812292b314e44ac4d3ba5562f6a69cc06f25c134de64c8c8902322f12651c7ab194534d63f2840a88671d442194d33805e1142698c293003207fa68ec0171a39348e21486489a431c4c3244d1f845a082a68ec24703fd345e18c81e09a0b12946824d15845a077c975820a92cf4b9c4b349858ca219224b4c33500970c5418740439eaa012c021482792d210ea410c9852639012e0258827104212ec3734d1180de20ca687c29b04e5343608085129a17194c3244d07a72e22224a1c06b1285340e0ef8d01914633fe942820c99fb4a3c106484d909a240a67dc24719e933e624a847c99eb008410f4cf386ee1c8a678c1cb113a224441f888101da0fec0ab4cef8b9616ba676c02f044533ae1f481be99d316142be844a99cf3a0c74286348cf31e1c33c4ce388aa1a62670c7850eb5))))) (q (q (q (ReplayFast.packedGroup 6 0x19b434986f51aee25fc2bc894ca4f318cc20d868f26c9439e076883f104526a608a8361135206d2848c1cd039e1ee43d68d6e9f7307340e787ab1adb35b46504fb78a6a2e3a7dacf89120634ba7d9c2e305453ebe2e8936e9e373c6c8734fad92a6472a7d4c0fd0c0a06f4201840507ca0f7c199830c9f4f0e4413a4fa38bea15727d0c88b02f9059e1bd858902cd15ce2b9871b0f193e7e2e8819c9f3b2d6c3134f998c0206f27cac37d0e721e727c8c2ed01f53e3603780049f174e3c71c8cc29f13075c0024f8588a213942294f8183aa200418c863b0d4e1c9a7bec70513093dee38687d49ef33c8c2ce93489eeb11fc7b8c4e326393dbe38387f10fa53db62d483b706522f827b4c6070c4d3d9e196870b0e953d9616082b5084106c630d861d08a606c42264e1b870e09d26f9c6531d55374e1ed82031c3637ca5d2c4e30e2636143898ba51ba614427b0c01525291b8e23e86e304ed3d7638387f10ca21f3c37086489eb30d147aac32706193d3621392be905b20b44924f4584fe077a7a0cbdb1e7b4bac93e4f3b83a607344e94f39865a37ca6b9c2a51ae53cde0348061002e098a799c665057e1baa798c66308953c7632692b29dab1934215870b19a13a2e297813c9cbb04ec09f802d0ab537b601280cc9bcb379471d806f1c8d3796036806b1ced339e22a82250d352f7631986290c92192c2514b6597ba2d946738e4700d6339473b4ce797ba2d94037806d1c7633960e981cd058a130c0684c6d83a6073401484bd019930463268cd097bb2f7431786210c6618a4673806f1ddd2f765b282c502512f6670c8f15175e3caa5eac1d3039a073c004800d013211e40664b6596ca3a2c0378ef696cb074c0e68b65179f0b140654131839a074407f813096cb001c013801d005200945b28ba3858a09da5b2c1d3039a073c77b806d1cba025c3d2827904da03442528b649743003c5cfc6610e1e19225b2c417083609847988e211eda3b5478e8b65045637944514b659e6238844da8f1c8253074c0e681cf019603440038479013101060e981cd039e0744003800900822dcc5b28b811d5e04145cf8ba1025233945d14ba183a607345c081d116ca04f45d081171da12f1e4408300808301047574bbd892a38b2052c3af0fd5010672a8015000e18bc31081d3039a18cc31481d118222f1c02080a518da37b46734041802a006400480070081258631786210cd219ac2b1404183a2286c4e68e191e2a2f745ea8bbd1da220a44238041044a08ac11b8f2b1eb6197c110833512c214bc2288f490a760d4c7b34bbd83a2073c5de81cd027a04ec0948bd902120bdc5e74bd583a207345e381cf177a2f540b58eee97bb07440e68bc7039e2ef45ee8ce582da3bba608ce55002a00640048007039a074470c8149006a3b4409e813b066a352c2978e1902923b443178417039e18a420d8f2b04c206646088f49020a15542928ce49e5f1c2c1874f2d815239ea094c62f0c5204a2636c417039a073c208841b08124da47958e1900323c54130822b182231b40b48eee9e53125436787c508fd031627480c49e4b0de41b882209e47167427f4f2188d6008c2274f1f80be019427988389e3742440d090f09e2f192c6684f1385c2138437a456586de15ec0aa93cd01d915862b2861b0ac13c3e05483d503693c2e26d85bf11213c1e1b982e5042209a2780c01f02893bfe08087171dfe0c4c77ed32907be06fc2a88efc9dff1c5c08083e51c1e06fc77ec5fb0a2536d62ce84fc98e316142be8450846318fc118429f8abe1c5c6da429d853a0a7c210473f877a1cfa381c70318e24d9277cc2e308413bd6261847c9de316043164eed908e00fa773c53709f52aee2ee936e94db0a4c13a49ef87da181c0df49e38b9e187a4a8c66512a127764f18a6d14be27724f1cabb13c602d44f74abb8152297c55d424985160922771c27504ee0a441458c6785761082124c2910cbe0924327826d18ce087400383db04020dc42104e9b85263a6a76fc4e70dba09cc145829526c93a6e74d8272969317645a440c585ce031407b4edb8e0a4c8a76cc4ed27253b5e3d687b916813b4e3ec878716a53b3e149829509453b362fc87cb0c4d2ce61f583e104ed28261f18a0895c72ce43aa8ae29d971f44764c7d50e0e1e7a5a4cc191692187a763c3e70c4d3b1637386ef1d870ba49b24ebf88fa4c7422784531c7317d471c4ebd86e607f2368c2950ca61b4275dc60119d5297e05680ab14bd3a6e16182751d0300641498d311d023a6c1014eb98dca1f42758cd070fd53ab637c86ca9d57001c74fc27504e607fc1018e8f07623a7a754c6dd04e53a6e1d88e9a9d4f363c2104ea38cc61baa750c27504e63a7e1ee8e9b85ca1082749c5db03393a3e101837903fd3a2600b825903fd359e6b3896e9d0b005c12c82009d030a4c00c8d3106f2080a73cc57d0ac539d630081be9bb700bc6ed4e65802e091c7324e73804e199416482229ce31f64736cab114ae01d45014e6583fe0ee410045598ab20502731c02f08a53986148827496930edc13a4b09857e3932555c3b104e9128668e82470c7a088224fc4a10c4a127a54fcaab16122a7c3558b0e95572aac35686a915612aae55586af1691397e1da827496af16043ce4b3791be0c02570cae1166e1d5c5ab4ced8cd633b272dc1490081) (ReplayFast.packedGroup 6 0x70c109831f0802268c0f180450f2219bc3388c49182624a44cb80a9015630943728c54932f07340e78c0514a2070c4d482ad185e205c6124929839e074c5bb81cd180a18bc31985f10bda06a462a8c5b01da10f441dc03308e9205e20b841b0dc2084449482629013073c19e8c610c521044764861e8faf073c31484110c3e1e7c3838a510faa15ce310840910763e7219ec1cd039e30141e587a907460cf462f836f0af615cc3eb87e38e2a1f4a3f0c70d0fa51e36422846c8ae7206c0e781d316ee073460280e90c42070c319841b08123ec42b98627031e17cc3c6866d26ca317417087808f1b07340e78c050be6206c0e98b7703861e3462e82e109c2084c20589a30fc61e423c6c1cd039e30142f9881b03a62ddc0e1880d138a27244e5935f04261e4416987e3184a253436e84d518a915ce40d81cf03a62ddc07481cd03861d3c2b9866d0f1e265c4d189bf04260b4c1708c2518ba1b6c404818e8ae71d3c074881b039e074c5bb862f039a070c319862908364d9462e82e10426272c4d188090f1a15cc0c7871918ae148c388810106261dd440b433d8746206c3eb81cd039e30141e581d316ee1ea4074862f082e070c319841b067a1f440c787e126ca1c8c3ce8c5d0e9e1c6417088091386272c9cb82130fd60d9c2e08c2b11df1ce462b47e181d23ec40e781d316ee073460287e118ba1aa43558d57183623bc71b8037006a31243498c1291df074c319862903a223bc66c869325e6017a66cc1d30822106c0e8806900c2097466c48ef803a007c74e81a11dc91f860e781d316ee074493c868d1826150603480351c6d0cf63eb862f0c42105c204833d0c4e1a7438387d2867b1f5c0e681cf180a1ea407481d10ebe1da43b38c2f027e04543e98ee481d318840e681cf082218a420481d10f4e187c07486270cc20cf43af87690ece04fc2a087e10f52360c0b58d4f14a2316c617811b11dd360e0e681d1027e18a420887a70c3e29f465f8c8d196a0464477cedd0fb20c3477087370c911f860e681d1027e18a420887a70c3e074c0e181cf0c66106c64d8b991b1a30f45eb8d831aa2206c2e483af023615bc2f6836107a23b743ec8ee10f264d946c482e109c2102a2a0c7a70c421024313874f0c52104430f81cd038607442cb859d0b360fd42198d6d10361f840b68bbb1a6e32642b7889111de15023f0c81b039a074409f81d30386073c5fc8b71185a30ec08a836107a215bc2a08edd127a24dc3f08887063e20dc072815487eb07340e7927a867b03a431484110f4e187c0e681cf067a0fd493dc17702e21ecc60543f58f4e188420486270e9e074c0e78fab07ea49ec5dd816d16e2138426a8c3f0db230da93dc4330af60dbc31484110f4e187c6b6881b0b36165c0e981c3039e18cc20d8569129a19b44d093650f1a1f742058d2902da2dc41708c3e9a53074c0e68b7f05c232721fac62908221e9c30f8d6d0866188420486270e9e34a41fa4fab839a073c64f816d188135b60e681cf1ad934a60e981cf177605b41ea8b711846138436d8c3e9777074c0e68b7f09c2135464e86d9192910ce0e681cf03a22eec0b68bc487eb0fcc1f883f50b36165c0e681c3039e18cc20d857b0ad2253433689a112fe4d943c687d90de632740b68c3e867b1e9c310840901d2189c3a786290822187c0e981cd038618cc20d81d1067a4d946a38d2919362e646c68bd71b16362440d83af06de15ec17084e1086602444438213034e068c7bbc125030a054a694c1d3039a070c1c4838b0f5205ac65e8cbf170e34a465d4d4783a6070c0e781d1187a318462f8b77177e31741c4838b1a53206c1b7857b05c213841098433934626043c687d90de50cf63d38621081203a4313874f0c52104430f81cd039e19b42198389071634a419e8c2198be05ac65e433d8f521d3c0e981c3039e20741b7857b0f1e265c4cf89a3277a25ec1098d470ad23ddc0b585f10bda06945bb8c5518b60cf416986e50eea30827bbc1d3039a2e1c78982d319761b6c6414d4783a607346a3816b170e3c4c26a8cbb0db232ba6a3c1d3039e2ddc78984d518ba1b6462a4d298c5210443d3861f039a073c6788a5118c21f6c3ef883b1f5533c60b585c9197d1ea60e681cf03a22f2c0b58bbe8ad320741b7857b1a8e1e3a219c1d3039a070c0e781d119362e646c68c3d17ae362c40d85c906de15ec3c7899f134225ec7898d890db235fc2f884d5129903a631484110f4e187c0e981cd0386073c319841b03a2063c40c90911f72326c5cc8d8d187a2f5c2f985c908660b8416e82d31b12337469493650d1e1a4436e8d8b1aee35fc2bd803709be02ac44e8cf1107e06140744433839e30f431484110f4e187c6c685c9075e073464d85f307b207445eb81d3173220640e18633083615a420082131396268c98b874f24f636249b2866d0866362c3468d7709be15e42054433839e30f431484110f4e187c6c685c90f52073464d85f303a22f5c0e98b9915e620644e681c30ea215ec6c1894d0f22137c26a87d91aee10cc6bf843d1eed49ee0e18213130207445eb81d3173218bc20b84e11e26102c336857b0e46362a2b4c1cd193617cc1ec81d117ae074c5cc88190c5e105c0e1836b06c20dbc1b38cdd1aa2362c6a092791b12138493d87231f2a1d3c3b68d81262e360c2b48930a4f7)) (q (ReplayFast.packedGroup 6 0x220c616813f022a3b9440887d6855f074c0e7816d16e2308c05484e105c2207c51c81750bce10cc4e681c30af621944a6883711a625fc44d82af0dea3c3c338811519f921960e78a3b0c5e074c0e686330b76310c63087e30cc61b7c0688e910cde11b46194323841208540e981cf02da2dc4270881f1476179c21981c30dc21b9461b80ab0fc60c8c7d58769110630b461d81150ade2192191c57b06451f8e0e78a3b082218a42dd85b7188630e42f7c72b0f3d0c8e0e981cf16e21384170881f0c5e070c319894d106e185c4bf930101221bd425680ed0cda19bc217803308ea30ca104c1d3039e08540b68b71147628e40ba843301d227340e683f307b2069c0d183d507a2063c6118c2d0db61da461f8fab09c2159401a8833181e22d42f7821104123d0c40887e2842b07340e78215193624c46c48323178f0f641ea818f0db6349a191c1cf042a30f40e68c9b15ea18cc20d89311b124d946308d4f075e17240e88bd70646362c2bd836f178e074c5cc80e9038635740c785f3101a27244e5894d042613541698d839afe1b746934d5d83a62e640e68c9b03861b6c36c8d271afe0b4c2f884d50815255e4ab879098c31044314861f16b61e7a498c1d1042a2f5c1918d8b0af60dbc5e38af5039e30f40e98b99039a326c20b81c3082218a420d82e109c20a1c6a7861f0f3e1c1c49881ab074e0eac0c3818b1a8234649e7873d006600d466e81e70ff64cfc135493195ea07445eb81d31732073464d81cf07b2069c0d183d507a2063c2b28d271aa215cc01980351e0e33720d5c1ab09c20b842058401031206340229399024a06840a941ab85c206aa143c2e10af60dbc1d78287035706ac0d481a5080201149cc8f76850f0ebc2e484e105c215ec1b7840b0c2e069c0d18091024a06141434323978e085457a81d117ae073c61e81d31732073464d80e90c5e105c0e184110c5224c4191836b06c20d9c66e8d511a8249e43b48d89031e13842f98c610f3e1a7447b8d4f0e9e35dc2e485791ab931860e88bd7039e30f40e68c9b03861c6439c87331b02353c2e185751d612f1e10a8af5039a326c07481cf082218cc314841b103e206440d8dff1b12063c6a793650da63692191c215197a24c419181d117ae073c61e81d31732073464d80e90c5e105c0e184110c52106c2008d2d060201149cc8c5f272e104c6bb8c6119ba00d44808d81178e1e7c3ce8d4f0cda1a342e48897048236240ec84e10d5603bc68c80710545318610a8cbd12620c8c0e98b9901d249e463084e11b1132f657a81cd1936073c1ec83d1031e1da46a84931839e085461e81cd1936104431483a7075e35044988d4e98c307445eb81cf187a074c5cc81cd193618bc0e184011a5a4e649cb8c5f1aee23dc5e38d810b8615d4082840b034a054a62fd399008a15e44944bc78e321cc46a785c90fd50c8e0e98b9905ba0b8466e92791b11085607481d3039a070c0e787a9042a05ac1d08a7d170e0c8c30586130c1e15d42b785790af632cc65a8ca7197a0e3c441818f117a239410982dd05c231bc4cb8cba91cb18bc0e6836b06ce31bc643873911ed22f63178417039a272c4de880b0e9e1a7438c873111c9220e3178621082e10243b387d78e463e7434e438f839a29f40e783c7079a323419ec769031d0c8e0e6821502d6074c5c38a7d07421ea407484170386073c208832318de00d416e836b071e063c5e38cbb103e138419e83c7191a1da465e86710fae4f3c077810310c2321c9af84130f2206cc38c8aea8faf0dac16e8035039a073c208841b00e201d40c28c7702ae0a8c44181d9117a06ca19ec36b05ba00d420087d7008a0cf25e3c1d3039a2e1c0e186d90db632bc0688c8309aa215c1e48df921cd0e3e3d4836b03a607340b58b8705ba00d41d081c310320f343eb8213080206144e5804501de18344064323839a08540b581d3170e29f43d480e90386073c208862906460e3c1f8836106de0d9c6468cbd190e49e465d84e10ed2063c40b874f0eda32d42f5880b1392253467889318e661e7a40bc1cd02d6074c5c383a10c5e105c461872317d633c465f866d0e321fac4dc897b1e251da63178621082e10243b487231f3a2faa1c7c21502d6073453e80e9039e0e3c1e483c7079a320c646818f0bde1b9440b87e38c4210243f18626902f204498e8f928bdf1044314861f0f3e15cc40b438f842a05ac19181d3039a2e1c07481c3039e1044314838f05a60b846418cbb132e1b7436d8ca7195e063c76584df0bde187c4068cf1126123963f58cbe871f08540b581c306460e8418f88e5071d267e082851c871f08541d080e9071d265e319841b0d224d92494c03709be20260ab833d830a03ba191c1cd103e207465d9279197908563d4841703a607340e181cf082218a420d8c0516ee0f2c19e8c610f3e1c6410a87330e6230ac62b839d06ce041c2ba8dfb0fae304c93c8c5d05c20c0444088d902ae0c8c019803703b2395c62447d7806a0b745e38156842b18a420881cf067a318430f879f0e0e1c640e68c050796074c5bb8a510f5218cc20d8c5f06de15ec3eb936518ba0b84270880912520e7c1ce8c1b18561cf43248215182600d43388791133e0cb441f82a300e203ba10ac4170836079c131821504ed24a60e781d316ee1384170857b06de207438c81cd180a) (q (ReplayFast.packedGroup 6 0x25fc2b9894c82870854052817702e20abc02481cf03a607345b581b3180e1384170881f03a22edc0bc80e90c5e105c0e184110c52106c33681430e9e204430f8fb1181616ec1d186ab111222444a68c77272e4d7c3f587190f3a30241b786711b5e10045f78bf5078e079c5fb835304c5050e3368435039e073451981d1176e18bc20b84110c521c8c604836f0cde2fec2a081430ae716ec2db8c0b0bde30020a1c435055e073c0e981cd16d61384170881f146607445db8a31139a070c208862911222274440883f12f6055c07786f3254621442b98c0b0f3e050c3958bf5020e30022b9cdbb0d52020a2a0c62f0c66226a21ac1cf03a607345b58a31139a18bc20b86590cc6199433086e10dbe1c8c5f980d117fe30240568e991d0e3a4473e866f0ce2371c41542af839e073451981d1176e15bc2bd8c0311063022024c1cf042a02940b88177039a178c5ff85e5031e28cc20886290dbe01241d1839d18162fd43cf81438e7a050a024c0a5042a05dc0b881cd039e17940c785e317fe1b945f983c90dbe07445db8a330bc2300c4418c0906de074c5b581b3180e13841708a3102f203a431781c30c664c44336866f0ce22fec5f7843d08ea15040248dab1efe088c21a92911e8506ce10a80a502e205dc0e681cf036617942f1818f04131b645ff41b3842a02940bb8171055e08240e681cf146618cc20d936518c2302c1d185bb1036074c5b581d1176e03a43178417038625344dd88bf0fd61c640d98bfb006e0c8c60492790d3a01a43f08e3686471c640e681cf0c5e18a438d852d180106ce38c81cd039e28cc319841b26ca3184605866d03a62dac0e88bb7082e1044191899718122fbc38e803505ba06cc5758bf4855f07340e881cf176e15e42bd8bfb06463022104c0a5039a08540bb8171039e28cc319841b26ca318460583a31036074c5b581d1176e03a40e1860d09aa137c5ff8bfb0db21b74191818f17e630241e682d306de1e02052c21501d2074c0e681c3039e10443198629083610cc1048a6717f22dfc2b980a51f560dbc157860d09c2135426f8c9d192a324436c86dd0cfe063c63e8d6d07ae0b4c1d78780855f085421980a51f5615ec1b78573039a073c1048bf90b7a074c5bf80e903860abc0c785e5129a185c4e48091110e1f5c40683f3125220246488035132e31aa3ebc215086602947d5857b038607340e7820917f216f42b982af031e17944a6897f137627240e98b7f01d210443148c9d1e261e2c40688070c3e0fbc3c387eb1ad90abe2b98215086602947d5857b039a073c1048bf90b7a070c43286170122074c5bf8907192a0abc36d8c7d05a602b43eb80ea855f07341048907192a15cc10a8433014a3eac2bd81cf17f216f40e188650c2e221c048883726020dbc0e98b7f0c5e18cc69482af12522024648803308ea10bc25349078ae6085421980a51f5615ec0e681cf04122fe42de81c310ca185c443809106de074c5bf862f0c661b6469482af12523244404889b806611da404c88701222022432c215039a08242f18c950dca09da2a0c8110a811f8e0e6843d097632443378f868a8318bc31084110c52156c2b1871301fe1f4c2f78510855f19b41048d29039a327410a8433014a3eac2bd836f039e2fe42de81d316fe299c0748c611e2635b44bf8977075e01149cb8957112e1c6438e86a90d56321464982af18ed02962b981cd0412299c10a81cf0a821f8c05285e10bca3264441818e8ae707341048a67039e104431986290836207c40c881b193a063c65093650ae61e7a3f1c1cd0412073c5fc8a67042a10cc31784170aea15bc2bc8c9719323244441818f064634a43eb87e30e461e747ca876d0e6232146448d6d0752040c1b383d3120d1f8e1918d29039a32742a081d316fe19b43498c6b006a03bc022897f0de91f5e0e681d316fe073c5fc86330c5201c403b84a319250c8e319841b064515060e681d316fe18cc20d84e109be327464883238d1a4d92052c215039a073c1048bf90b7a074c5bf8433038618cc20d894d1112185c4dd931326aa024444380a5193a4d9493c868d18d6324416e836b1251029610a81cd039e08245fc85bd03a62dfc21980e9082218cc31482e1014a1c643cf8d6d112e1aa43558c9318ee0abc64280c700e2128a157c1cd03a62dfc20b8411055e01c407780350666079c63542af8c6618a425140a5839a073c5fc84110c520294650879f0e62267c64b420983a6073c10a816d16e20c8c61f84e105c20734157818f103208242f3843301d218bc20b81c3082218a440689c7139225ec37a866d0f16187c6b685bb129a15ec7d585410f391e2e20886291d95150638c89c3272e27240e181cf0b761fac4a683a90aea30a439c8c38864707340e782af031e206410481d3042a05b45b88a3b0bce10cc0748633083607449b2866d18c220346b687d1138a27244e585bb1f624d7c1918fab24f21a342a08c0e8647074c0e78b7103860dbc2bd8791129a1f9426a8213186e0b4c36e8c22855f08240e981cf042a05b45b88a3b0bce03a43178417039a070c319841b055e30fc9b286db0da61b646308c23186e03443f18d6d05a602a426a8e951d3a206c4088b5b1d321a7474b8fab0f121e2c69a42af8412073c10a816d147610cc074862f0c42105c0e6840903a20c8c1578fab0ed2) (ReplayFast.packedGroup 6 0x3aa063c1d117ae09ec403857b103a07b439681d31732073464d8af50d8a070c0e784110c52031c6c4828705c213840d58d8d07b2069c0d183d507a216a40c785651a4e1fac3df8033006a00dc66e8d770ada3c1a063c1cd19361b140e78bc704f6201c40e81ed02a61cb40e98b9900921a940e181cf0326084c06389bd1a3201d4733809d0d7624742e487ee832707445eb827b100e15ec40e81530e5a074c5cc81cd19361b1402486a50386073c16c82d31a32349c0c986bf0db624746be818f0b921fbc26d85f31a0d09ee0f681530e5a074c5cc81d117ae1b1402486a50c5e105c0e18cbd04f637f43ce866d042e3624412868d19ba01a401a8e2e84f71b1465e81ed02a61cb40e98b9903a22f5c0e68c9b15ea012435281c3039e19447b789c1031e206413d8d8905c206ac109860f0aea26f46c087ef0e62363213dc0490ca22bd44b041ed82a61cb40e98b9903a22f5c0e68c9b15ea1b1402486a50386073c1fe836106de0d9c3f588071a821da40c785f303da1ccc39c891d1b0217242ba81050fde09ec4dd807500ee253468c8d5709c21afc6c441ed83a22f5c1b7880706c21fac57a80490c5e36f20a9c1d117ae2bd4024862f0e32054c1b0836f0fd636f440341538c521c640e88bd70c5e054c082889482a7074c5cc87b11a320b6439681d117ae1b140e181530c26183c2bd885f100e07b465e840082a710443148719127236342d481d317321ec468c807505b207445eb8af50c5e18cc39d8d7702a618442e193cf1b0200cc01a8cdd08ee148c389856c82a7074c5cc81d117ae1ec468c873b1aee01d416c87190e5a073464d86c50c5e070c42f8c53112607b401a888119ba054c47b81a3100e207420049399272256c40349c98c5e18a429649398e32074c5cc87b11a320b6449c8d8910361cb40e88bd70d8a18bc20b81c30f3a32f4412868d19ba35dc1b58c5f0801256e38c862f0c521c6c44ac52d1b011ec638c81d3173218bc20b84110326247406382dd05c233746c48825100e1c749d68d40818f064c48e81d31732073464d80491272362435f8d7d09b601dc063883f01d602a40558d82818f074c5cc80490326247449c8d890d7e35f403b81d117ae105c2088895018e1ec46a049398b92206c39681d3173207445eb81cd19362bd436280490d4a18bc20b81c3039e0a1c27088070f3a32f4336881512fe26044bd80450426256c1b08cdd0fd623dc3b48d77031e15e42f9889c83271cb40e98b9903a22f5c02486bd0d8e36246be80770b8e24e444a81931392040c6a049c98092105c20887b09273074c5cc84e105c2012435289388e5b1b140e68c9b02d2074c5cc81d117ae2bd40248417082218a420d83f707f20eac0c583a7030e0ebc68c8d411b1a1af46c489c9006600d401b872d19ba35dc38c81e70b5209ac38a856c9393074c5cc84e103a22f5c02486a50c5e03bc9e780450aea15ec4bf8d81100e1bdc3368f948e5b34646a081d3173207445eb8af515e6273420b841b006600d401b8cdd1aee20cc0f388a904d607742b6872d1e4d27163f784db1a0d085e17084e1042d270e0e781d316ee30f4362804905b20b8460d86bd132d27063108409126b3b6c31347e78b761f9a498c6bb1f71245e27089171029222626d80771112239c24440e3839a073c36280491ede1fa428d816d14ce24c40c785e51032074c5bf85bd08661c640e187310e66325c6428575020a0d9c071451b8d8a1fa421980491ede1c6435281d3039a070c0e78a3b16e22fe449885e7031e20644e087310e6630e461485b70aea0d9c08380e39d82167475a851b036624d49aa8e3f110e22240718156938307340e78bf907b2179c6b68fb90b76270c3f347e980923dbc38c86c50d4a07340e7817102ee28cc498818f0f7217941e689c118160e8c3f489c39ab226c24e0c1cd03a2073c5db87310e6630045fa899f820e3b024cbc1cd039e31740b58cba92c33b6c4ab495b806a0dac077818b0425255e31784170e461be402449318c42102431387651ef9201e36288071b15247636281cd039e35ba483c3cd1015226e14a827090cb4abc4348828900f07340e78c208fd71b140e681cf1aa232240b68c2c8fc307340e88007001204f2362c6c51ded1f5e40887d48d8b11fc02487d70d891b06360895a8faf4c7413b82750d8e3ae23d9c64b0df23c5c39e87bf0d911ec614a83328d8b376477586c51ded1e2e14a82748d8b1b1478486210812189c024931d04ee09d423f84a5054a0a5436384bb1dd23bcc3c5878d25de1ec43db8de88f1b1eec3da8d968d8b198477b8049085609d423f86c526091e2e21289cd03a6074497e899b251608941158d2f1bd6384239ec6f90cb21ba233fc6611ef917be38785530a2515ce261931c8a830b84379443585c2138448e42638af6270210ac42d02024a7c324851306a225820d9c49508fd050e31986290856126a024c0491ddd03a631786330f19029605287b30f5a3302052cca319350126317841703a607340e181cf082218a40e880e9042a02940bb8171176e2dac0d98c07103e0b8427080490286063c3c583cd0c3e203460589c3138e26fc2dd83a3272e25ec41b87eb0dea15ec38c866d0f3a30220a1c049039e0854052817703a607340b88b6b0366301c270881f146605e40e184110c520abc21a81431e26)))) (q (q (ReplayFast.packedGroup 6 0x293c5288049139a104431483fc835707b40e780c7187a1b140e68c0502e6293c5288049139a104431481ab07fb1e9c2d486511382063c3db88348357073c0638c3d0d8a0734602817303a22efc0e98b77149e27340d58033006a304c41988a907fa0e7c1ce8c1b03be30ac3fd81e70ee639ea1fec1d1039e031c5df81ed03a62ddc0d58035182600dc6248215100e0dbc40e8c3d039a301401983cb14a201243178417038618cc20d831f137e0a1c1c787bf0ada11d4134826b0cd6342a1c7c7150fa90a1e0e780c7187a073460283cb14a21b1402484110c5216a432889c1031e17cc406421583a2073c0638bbf009218bc47b8f6f0e661cc4615899f18ad06ae0f681ab039e031c61e81cd180a0f2c0e98b77009218bc20b81c301da01141438215100e1a7413d88c31ede30ac6ff839d080108560e781d3018e2ddc0d580ed008a07b461e81cd180a0f2c0e88bbf009218bc31084170386102440e836f0aca10040898115022e0e7c1ce8c2f18b6306c61583590abe1b0c17d8214850f073c0e980c716ee06ac076885d137e011461e81cd180a0f2c0e88bbf0d8a1d3c14388070aca045408b81a5185e316c4058775031d0a1e0f681cf018e30f40e68c050796294402481c304f60e3c200839f073a306c61586c303261d7c143438f839e031c61e8a510d8a01240e6881f103237fc4cb818f0f7e1ad4143c7650c9109ee0e881cf018e2efc528836106ce30bc6158769032507b60f6827b050e1f447b54287839e07340638c0503a62ddc1438c55071e02a43728c24871f031c0e7828718aa24740f685c118ae073436285c51aae182461e83a3103606ac60283cb03a22efc0e98b7714a2070c4d48c2f0ed2201c1b78823080220fc44f80ed036a00cc01b81171892316c21e87fc850f073c063891d03da170462b81cd0d8a17146ab8609187a0e8c40d81ab180a0f2c0e88bbf03a62ddc52881c3015626a46178769100e0dbc411883f11e603b4019803718921ff421784a884f724740e681cf018e30140e98b77187a294436280490c4210243d387ad0fb6054c0c78c550c4e02ac3308f7d1d2e0b1406841ed839e031c61e891d0746206c0d581cd180a0f2c0e88bbf03a62ddc52886c5038607b43d6818f02a6315405585f11352098c6178769100d054e3d38621081207340e786c5123a031c61e87ad031e189c3a7866114a20124317841702a63df46a3879d0ebe3c5a0f6c1cf018e30f41d1881b0356073460283cb03a22efc52886c500921a94317841703861fb44d889bb137a26fc109836106de0d9c617880718561da40c785f3101625343a7857511de1a720d5c1cf018e30f40e68c05079607445df81d316ee294436280490d4a18bc0e186150c22136c27084d51aae265c62a86bf0d76247460e81530fda26f4109836b06c20dbc6098c2f100e1a3c36a8e3082a71b140e681cf0f5a039e36c818e818f1b1402486a5139a074c0e680c70f5205ac5c38a7b035607b40a983f107160f241c788070af609ec48e8cf1112e26dc4dc89bd110220fc1438157101205540c284d500ce039a143c6c5018e05ac0e681d3170e1ea40d581ed02a60fc402486a5071609ec678891d112e26ec62f8ca7137225ec1e48c83078e3234019803518de3c1c3368691102a265a13dc6c5018e1ea40b581ab03da054c0e681cf079a063c1e48c83078e32340e98b870742012435286db132e138413d8c770d8e32ac03b85c7050e25fc48a8488850f074c0e68b8709c2150213dc4e100ea0a14463935d008a25dc07786f7006600d43368f0718dd07b60e981cd0d8a031c0b58b870092073c40f881b132e32fc35d86bd1956027403b8df68357074c0e686c5018e05ac5c382d305c2320c4cb86db03a6073436280c702d62e1c17089970092073c16c8c770d7e32ac03b86bd123a1f4405281271cd5054e0e686c5018e05ac53e83a10f52070c0e784110c52054c305860f0ade15d42bd8579196a32cc4038ca7110623940c78213117a1e9c84887310b51054e0e686c5018e05ac53e87a900921a940e7815306c20dbc1b38c8d100e321c3b4818f032624746789091112e26ec4d889bf035617ac65a876d12ae205c4cb41ab83a6073436280c702d62e1c0e1894d09c2202c4cb874f12ad064e31784110c52230c3998f7b0b51054e0e981cd0d8a031c0b58b8707421ea402486a50c5e070c0e786331046084c696840111e225ec4de939918be329c0a981930356102c67885c70312355c0ab86bb0066265c23b866d042d06ae36280c702d607340e98b870742012435286090de6265c0d5891d0fda029436c86db10ae32ba0d5c1d3039a1b14063816b170e012435281cf0d7a1aec63b8cab00ea122a0c9c1c3018e0e846968153104625ec41f81d3039a1b140b58b8700921a940e780eb00ea01dc63b8d570d7e15044cb415383a6073436280c702d62e1c1d080490d4a073c26d84e11aae265c35f8c7700ea36c2063c6c50092074c0e681c3039e074457a8c9b17ae2e6439681ed04f6201c40e857b018e19447b789c1031e0f640d58d8902a635fc36a92b282a7070c36281cd1936074c5cc81d117ae09ec403881d0af607b439681cf0092031c3288af51ede27040c783d9035636242f981530d4a1354055819305b2346435e891d0b9225344dd87ee8327208c205883f031a) (q (ReplayFast.packedGroup 6 0x7340e78bf90b7a074c5bf80a50d8a10cc1b7881d00921a940e180e1031e06ac0f684db09c213546498c9d192a1afc35d86dd18ee35b463e83ab0fda0f5c66b41ed8d8a031c0e681cf031e06ac2f28bf90b7a0294219857b103a012435281c3082218a44a689bb112e35b41c785a88357104431487a70b523ee20b9c1cd03a62dfc0e1866d0d2205ca0bcc03709be0546404861681c3031c0e681cf17f216f40e98b7f014a1b14219836f0af6207402486a5038603840a8866d0df205ce48b8c9c82a307340e78bf903a62dfc31781c30c66038c64e86d917761b6c64a88370c2e31f49808091110e202405684ad125200cc21784751921038e35281c3086903860e686c5018e10cc05280490d4a18342f185e1192a326407086d9193a07340e78bf903a62dfc1b7857b0c5e18cc3f1854112fe260462f880910763242070c1cd0c1a1a9433680e10dee1be464e40e1839a178c64a859b039e2fe42de8a6703a62dfc219836f0d4a1044314897f12ee317c9cb8c91112e1a0c6b685a90d821b943d940a5818e1b1402486a50c5e105c0e981cd0386073c0e880e102da16f40b88b7f178a299c64f80a501c623dc3ce8825192219b40a88c9d1a5215e440f881512fe317c4a683610bca0cf43f540e3818e1b14070816d039a05c464f8a670b7a012435281cf0e3219447b789c101c6063c6b685e51f720ebc3f789b1137e05cc1f9880c82e71c6407086c5018e05c40b681cd193e038c6b683af0b7a012435287ef137225ec4d889bf039e19447b78a671382063c7dc85e5014a074c5bf862f082e05cc1f8880b0e9e1c8c336868f02a21bdc64e41738e32038436280c702e205b40e68c9f01c635b41d785bd00921a943f789bd1376073c3288f6f14ce27040c78819014a070c109817307a61faa0b9c1cd14ce07445e281d316fe18bc20b8c5f19221a4c391876b1c61029606386c501c205b40e68171193e299c0e88bc503a62dfc2de80490d4a073c6358035014a1c643288f6f1382038c0c78d6d1f720ebc3f789b71102240464b8739190a040c76040a58d8a031c070817103a207340b68bc503a62dfc01a82dd193e299c024862f082e073c34e879d0cb605440b980ef00e201d403b8c7719261b1c5ee8d6d0ebe1d8c3b0870d014a34dc09f8ee482e707340e98b7f0c5e07445e280350c522184440890102a714b464b415189c2137c64e868d1921038606386c500921a94317841703a6073c0b9851b0f3a03840a9843316e205440bc84e109be30fc3468c3282f3074c0e78b71181e00d416e817901d905460e981cf16e2303c01a82dd06d607345fc84170c5e1e7433686a5038610440d081a70df230fc40f8815042e25fc4c09399035e054412081d9062e0ccc614417983a6073c5b88c0f006a0b740e68bf90bce105c317879d0cda070c31481d1008a02444bf86f7187e1a340348c331bea15e430b85b70a5a30e20a9c4170c5e031c28d879d0cda054c3a786c5009207340e78177146606ac5f781790df2301a0bcc1cd03a2073c36280c702ee2edc0e98b6b006a0b741b58a3102f2012435289cd0386207c270881512ea25fc4c089bf008a06bc077824125ae4a8c435885103da0abc0c787b9120d07b69cc836b129a055c2dc85b7255e076c04140e18d8a031c0b984170c5e146c3ce866d00921a9407088f7042a074c0e7843316e230fc0f68c32842b105c31780c70a361e7433686c500921a940e981cd039e07440bb8b6b176e301c5fd81ed89c220542bc803712fe23a423141ab818e1b140e681cf0bca17840c78883180505ce0e681cf1f5605dc6044153818e18bc20b851b0d390386063862f082e073c0708c410a362092070c0c70d8a18bc20b81cd039e05dc60487e91049031e36280490c5e105c0e981cf018e294461e8b7702e60b6416e82e11836304c4cb86b901c2201c412868f1db61c8a070c049018e05cc36281cf187a074c5bb82e1132e03844e1891d05b2306c35f8c4f0b8a136c35c82dd18260b4c61283fb07fe073460281d1177e29443528417038610242bd815302aa044c08a8117034a30bc62d894d042226ec1ac88fd18560bec3bb864882a7031c0b989c3123a073c0e98b7705b2306c02486c5187a0b844cb86bf189e171426d83f907fe073460286a5038621fc440939711221fb42f8815318a9064e0d081a925960552070c1cf03a62ddc16e8c1305a6309416c8c1b03a22efc20b841b006600dc07080dd18921a44135826905420b2471d4173839a073c0638c0503a22efc0e98b77187a294436284170822106c0f681ab034202a40558c2518aa1b9410a83f7073e0e7460d8c2b0326201c2bd817302aa00cc01a8037182631240f3826b06661c2c2b64173839e031c0d581cd180a074c5bb80a9184a02ac62a86e5187a1b140c7817303520f2c6ac887c842b07340e786c5018e07b40d58c0503a62ddc0548c2501563154372818f103205cc0d481a1187a0f2c0e88bbf0c5e105c0e18215050e201c13d831f060226fc440880b02aa1d3c2ba869d0e62315a143c57b06de236a10ac173039e031c0e68c0503a62ddc0d580a9184a1b140d481ed187a0f2c0e88bbf14a2012420b81c3083600cc01a80371826312410a8807103a0dbc18f89bf050e20340c787bf0dc215b4685826a82e7073c06381cd180a1b140f68c3d02e6) (ReplayFast.packedGroup 6 0x38ea052d27717f501260e681cf00921a9436280c7018205c40bb80e5031e038c05286090c1a178c5ff80e718160e8c3f689b912f605460e781d3039a2dac36c8541180d039e0e681cf0d8a03940c780c7018205dc0b8804901c602942f18bff0dbe28cc07087bf0c921b0c13a40e1882218a407040e3839a073c0b881771466104431487a707ea03862d48651138102960e681cf0d8a03940c780a5018e03040b881d102ee2edc2bd81d316d6207402486a50386039c1f783c917e605440708c0b0fda26ec4a684e10db6301a070c049014a207436280c7018205c40bb81cd03a2073c5db857b01ce0fbc072818f07922fcc0a880e111920fcc0e98b6b0d4a070c0718bfd0356064c63b41ab80f20a120a8c1cd039e28cc20886290b7616e42db8c0b17fa300437086c10e5616a2073c1cd039e1b1405280c7018205c40e88177176e15ec0e98b6b103a012435280e71302054463b839f05b2038430885bb0b72302c5fe86bb0de6301a070c9bd0d4a07340e181cf0c2e1fb40708c0a82a3073c0e981cd16d6070c0a8861709b613845fe86bf180d05460e681cf0355039e05286c5018e03040b881cd03a2073c0bb8bb706de074c5b5881d0092070c0a88c7701ce06ae2dd85b918161b1c5fe40e78d8a073c0e680c7018205dc0e180a5103a05c40e98b6b03a22edc1b7815118ee15ec02486a501ce302c0c9c6bd02f310d46034151873e0b6410940e7814a1b1406380c102e207340e881cf02ee2edc1b7857b03a62dac40e80490d4a070c1d187ed042626ec17082d9129a301c63b84db0d7e2ff2072c0a50d8a031c0608171039a07440e78177176e0dbc2bd81d316d6207402486a503861ee42f283cd01ca302c2dd83a30fda26ec4de894d0426136c27082d917fa301c35f8c7681cb03041e680c70bca1ee405286c502e207340e881cf02ee2edc1b781d316d6207402481c301ca16e45fe86bb0d8e301c63b82e1073e1e02072c0490d8a031c060817102ee03841e685e50f7202940e681d1039e2edc2bd881d038625f2070c1cf03a607345b584db09c22ff435d8c068183029440e80c70d8a012435281d3039a070c0e784330af60dbc07087190ca23dbc072816d0b7a2dfc53389c1031e1794060803709be05e40a8894d07f20b644dd87ef18ee1af46b640c1818e07340e786c5009203843288f6f01ca05b453389c1031e17940e98b7f0b7a0294219857b103a1a940e18889018e1b14072816d039a32440e7804901c219447b78a671382063c2f281d316fe16f438c80a508660dbc2bd881d0d4a18bc3198c9301ce054435f86bb18ee35b41d58075121e314c336810308da321433180c10c921cbc64b4151839a074c5bf81c3193a34a4270815082e704140a9c1570a3a4d5443f40e7839a32440e98b7f0af620743178633006600d4635817308ed039602480e11ede1b1406380e50b2e3daa072c0c70d8a07340e78bf9139a074c5b8843301ce05d451c8833006e00d402480e10ca23dbc51d89c1031e0f642f38719014a0dbc2bd881d0d4a070c07281531342268c4a6821309b6138461a8c3f0d7e1aec60e415392ca0dbc2bd881d03861e4421a867a81cb073c0e98b710d8a031c21980e7006e30cc01a8c0f039a2fe402480e10ca23dbc51d89c1031e0f642f380a50af620740e182e105a6039461f8c23106e1a449de81aa81cf07340e786c5009203843288f6f147627040c780c717f2179c0e98b710e320294219836f0af6207435281c301ce07b461f815307f20b6460b86bf0d7a30d44e28d6c82a7073c0e1843303a62dc40e68bf90bce07b461f83d90326136c0a98931186907b617084e10325039e0e786c50092031c2dd85b91ada30d4071c6c704e9038636280c701c603840b681cf0b6e272461c40e383a6073c06386c501c205b45b880e7187e179c05284330af6207407180488357031c36280a508660dbc20b841b006609a478382050fd6045419c40e783a6073c06386c501c205b45b885e7014a10cc1b7857b103a01240e681c3042a039c60781ab0c2e253404889bb0482305c16c8217186a1aec0f68d6d183a1eac205818f07aa1b6c6114241842a073c352841708221af46b688fd275a30a210bc1d3039e2dc4317863305b201e40778033006e30cc348847683db085435281cf0d7e1aec60e87ed1ad906ae06386c501c205b40e781d316e20294219836f103a01240e684db09aa30d461b86bf182e1b6416c818f07b206ac0a940e780921b14063816d042a074c0e78b710bce0294219836f0af620740e681c303da136c26a8c35186e1aec6b682170f56039a10bc16d039e074c5b881c30866179c10a81ed09b630d435d8d6d0d7e307401a82dd0d4a054c3f681a3136e22040aa4215839e16ec2dc8d6d0d7630d20f6c03505ba064e0c98617012203b20a9c1d3039e2dc435281c30c22136c61a86bf0d7630746b68213137a1fb2070c0a50d8a031c219836f009218bc0e981cd039e18a45bf8bf901c231ac01a821503da136c2708c93193a1afc63b83ab00ea03040a94215839a038463580a5018e1b140248bbb086607340e98b7f006a0b740e78bf90b7a0dbc2bd881d0d4a070c40489810c2e178c64a82150db2327210ac671102903860e681d316fe1b1402481cf01c234a416c82d318ee31f435f8c9309b61b6c0f640e1818e))) (q (ReplayFast.packedGroup 6 0x27a41fc37d0f3920ee0e781d3012d209615f821c8a5b1444289857d0a59208642588a8902f0d4c10e48158db61a7a406c3b9155515be0e2856e90171f643de480991762292403c19b1a5d1fbe1f180428fdb240c21c47eb801a18f458482bf0b62088c13b83db0841179e24785e68fd30f6c3f447e78c7e18f43f347e987ba33b23f2c7c50fc91f9e2a18c710a1d1f961db85a88fc74c747ba8dd08fbb186430d852c8fb717ec0dd47838c96190431f863d0c36204c3c18e310ef11f461ba81628f83143c3e085128f931da429647c385ce03e23e0c5cb0a590c8e2a1846906451efe19a821c8f73151431a46fd8dfa13ac34f47a982021ea2244c2bf09111ede36e86ce8f670afc98c47b18c7e18f43bf877b0b0617fc2ae47a986a60c3a3c8c4bb263a3e2c23e478186a2055a2f2c8110bc91dde0ea8ba7115608ac4da86b513351dd6080830e8ee322a40f047698b96174c23f4765845a1d8e19b820d194a2fb23b0c63d08d21a1431a85f90dcd1cee31e89548e7312cc247847c8e631644967472fa5821caa396d2ad0c764af4976872b88761c3625288208def0e6413146f584e61b4e152820a8d8b1904361c01525851b0600a80a08d7b08ac4da820b0d6b09e469f46978b4e36545d2931c8d27172c31a468f99160c3a295c02308d61142294c52b0c4614a2345ccc908751a0e2508ba68cf7232c45346178732049a30ac2a51a3d184e252863f0c7a2e9c31d88ab25ce4bb45ed843b04f214bc13982a50dca49f419a87828c1f0cd43bf460d8db21a7a2f2c1b30bc918260938cf91a1e0a6c36e8f288bcb18fc2f2847e87270a5c1c945e7892618d22f2c493184d178e67c86568b77186c2d645b7925a36d22d9c5b10c7e09dc13a830d05860a5c2d9457b8c7e20441cc87cf04ea049c2bd45b3868a10822d8c28d0b370adc139457b8faa173c4a2456f9032356a2b6c1c9135115a6213896a82e715d40b944198396106210bc653042d15960e485688a83072c78545238e2e3db228ec6551ba5146e1ee8e8089b7075441941798cb205e2250c4251f11122e7c88dc08913385c67644758566275a231c4f51c8110d600a8d548867009c4a343ff8caa3d9a133c7171a190996133841504c908c6004823087fb0a546f943fb8e163d621fcce231ce50fde01084a087eb03f46a54347839a0d1a1f9c70d26350fc63858dc487df0afc71e43cd8cc62fa2023c1d1008d0f262e4889681cb03f4072438f8b0e3e52098c02d02610d9e3358e62867b1974790433187da3da2191c66b1a650c5e212921a86030e0c6cf42fb89ea369a164c1011bc50abe1c1868a85430f8476642878bb2306213dc717253d098e38b8be08487177442042418b2214bc2894217852a07f41018009002e09cc783830e842b088411182450486319a104c39106520c320f6c37f02c506ae27480f683270f040c7c5d50c3d05e637c869682ef195419881fc82e30e447b2415781fa0c3a0a8c5b30c3216c2077c5171e9903a615c822281cf14ec21c40e58e220d5418740e38e161d22070c5cf0b51031e1db87c30b5103060e483671a590296024862103a607340e181cf0c66106c20481d1180a2dac5db82af014a030460585bb018e206c5ff84d50bc6185c44380e5181203843e486270e9e15a4071866d26ca301a070c1cd03a2073c5db82af014a0304605881b0b76074c5b58bff09aa070c2f18617110e0394604836f129a2684319841b01ce03a460393650cda0382074c1cd03a2073c5db82af0182302c40d81d316d62ffc26a81c30c2e221c0728c0906de055c048894d137628c44e682e101de03b403580ad25ae2fcc435826d17e20eb435587ef11fa1c6c08840e7839a07440e78bb703a62dac5198033006a00dc5f78bfb0c5e18cc2b6847681cb0abc0e681d1039e2edc0e98b6b146618bc20b863308361da44418bf718060d8408c8155006600d401b8bef17f61a4c23a872304d2199c73140c7839a073c6028049014a030460585bb055e07445db81d316d628cc0e186d9180e207c17084e10dca1b7c5f980e30c92031c604876911062fdc09f8c0306c204641e785e11dba102c3f283a91dc21cdc5fa40e3903e07340e780a50182302c2dd82af03a22edc0e98b6b0c42070c20487c90c4e1c143b7877118062fdc09f85e102323b8421a87d91dc9031e0e681cf0092301405280c11816031c0e88bb706de0abc0e98b6b0db2301c27082e10dea25e49af80e186461e42063c1cd039e301402480a50182302c36c8c07103e0abc0e98b6b038618cc314866d0cde2fec0638c030bc210d43548bfd01d2126a063c62f0c6649da060c4110c521f0430f40a5839a073c0e98b6b014a138426a8209180d02960e681cf1466031c60585bb10361a9415781d316d618840e1840901821b640a88c0712ee25e421a939726be178460188831812029431387a706461f9a052c1cd03a2073c5db8a33110630241b786d9180e0abc31786330e9e1dbc78b878f0cde0292060c1cd039e28cc0638c0b0b76206c35282af03a62dac0e18bff0bc603040bc40c78f820382060c1cf039a2ffc0e88bb703a62dac51986210386102436d86d317e6034416980ad1bf2030432487c90c4e03844e08e9d0ee21d7c6058e970fba1f6c5fb8c09079e098a060c1cf03a607345b586b90d6e2fc404e8bfd00f2) (q (ReplayFast.packedGroup 6 0x1094004827304ea174415281f11c5201bc04b882b01aa215405b81a112ab03f48ab494d915e19f24a5c39105fa38a421081fb04b221024a3c25903f524e632a842f0192040432682f9238a48d47ab918b03aa22443f591ea8d6b01bc35a4915845634040f046b5a52e1ad403348bd80de20d2448c6150bc5209e3c2867c8ba30024249847f0ba2027a17cc0fd05f11cc600684328c2b109468846138c7a17962618ba3058a4c743e586ee8af715ec923864b248115ee3268651247d0be617c86150af619548ae85170ca6456c7688a6d0fd60e648a1916103ae241c899457b85f219543298615084a00241498a6d107609cc3f582a5125222d41cc85e50c2615ec8f7461389ee14a4350863b03ae47c41c885170fb2120459645e5801247d42bdc20b044a0bf40fd42f9885e07c417c913b03aa3b4421287eb228615ec2f1883300de44ca2f1c22d115222d42d2c1df0d6a347a2bdced10fd6450c30a81d5084a4564325864d22b6457428b83190b4a164498e84a5104e14d48af86130bca1a848b042f98a6e18542bd85e30ca20be48e481d511ca463a17cc6150af6178c3288929116a10944488f150e62075c31d86a1239e0be498c89472399224649488b50a6e1ce421281d50c761a8445e88e522f622448ca48e5922e1dca45ec8bd0fd61cee0d08eee8af715ec3b8893903aa24944968917251623a42528cf9231d15ee4948993130e22d44548537084a24540eb863b0d4223944a585171f02209c8e784a50af61cec8e6494ba49e4c642bd82a513564932472c7190c9a239492282f92632490c4a3c2a5135524564c388a90e6224544a2c5171f0124e629b8ee709fe145c2c881b3247e1934923491d8756064248ac8e50fd647b432691f091cb3d6c3268f628e633c543f591ae8c2b43ac30a88e50ca61094494863b0e624472472c1d7139a1fac88247318c2a1a8448a91228bc719b447287310bc522f6336863d0b624d940068f33057e129411183351ba9185648e866d084a22f487590fb1d5e19440ea911d125222d431d86a122464c643f58615220924a629b92ed25821c34474491d92522474498c42f03e121be00684c310de4c7248ec91d1253193c88d491d923a24a4325871921d6447487d8eaf0a6e075487a81a10e5a1a8489193190fd615ec1529105224226ac97c8b128e5b10943964929923a1c642f188e5094a11fc2c88de721d9247688f864d2235245e2128f8c922b0e64536490f81e2025a398c4a50e6211fa483c59d0d423d32480c31503c122ee0028773920624b439544339be218f415e80bd0866387c3b9486f97460b14404cdcb01a509ae10f822306e609aa3b8d1c70c964722353c8090d6516ce1e0861e8b4b13f47a68d6912461a9c69d41f18b6603240f8438589b61dc20f8c5a5243505964a48d16819316cc2d288fd01fa16cc2d280c903da059432691c322aa3ffc88b8385245505960f88164909b22ac68b41f181fa455488b81f1120248ba1c2c45d11de213445241f18a6e075421290171fd2388418c851710de3b9c0a38925124624b44398869255622c400281111a2e20043928169044a09e43c2812304ea09cc19a82fd070a05c20b2c0fd02ca3fba0b0c58302c1059621290fd227a45c48eb85370292145c27d8925124624b44398869023e04340cf816902ca3e248d941ed9176186430e861b03e207b4236864b093507b6078800d001207b2064c0c90b4a23f60809228886b0e6413a40c9886a12942d280fd11fa19340648fff22aa445c487922a91fb10d42d2863f1f5223f4483490f91de2134474490781fa3ffc8aa922f222e24060a4886f8a2e0c64773886f021d10d62d291c2819323f430281bd07be032413b41ed886a07b403148fd801a03c45e748f783aa4a6440045a582020034261931d08fa169424985ad0bf623ce16280d28b4b11f42d2931c9177003445d48ef88ba08dc72d48e98a6e10ea472c4950cad22f62f184a50cae43ac0d987318a6e1cc22d2c5a51179236e1628272918f05bc088482d8a6e20b477348bd81fa003445e48c3854a333a45ec39926320b0413a81bd011e03321c9c39307324c641fd8f64917703c495488a7819a0fa40de472f858a4c622d9c72f21910be631f863d0b660e6498c83270e6e0be413a877b1672010a452c53708711cbe3978e830fd7003431e82bf0fd622561a0822290bb0b0c210472f8202432c08080fd10ba42b43268651114a431c84c90bb219a433c29b822d0e5e077c13c827504e60e6415289b321a91cbe45188a925161cba448c61526312176453885d05fa09d242ec8a7020203f485681d500122174206809b1122027c24a87a30a52431c86890952196426486788950a2e0c6429b8d490d4e15a242ec88910b9229e08080fd215a09e444a48a5884a109c86c4897a1821a848624895a18e434484a90cb213214dc4a5485d81fa0404004833310ba026c448809f092a1e8c29490ad218e434484a90cb2132433c0ea85370a2e0c642b48d130d4e352242ec3331d060a3431f8893084221741864893872a1082448d36f011a174423f4889852e3e9a2d9c3990b65220e30c86230ab9026e04b809b0bb64dba440c55d1f4617f498e4499893218d243fc5f719dd21f631e933290c318fc42fc395062621761f1827690af4c7423e85f50b9a16b2420c09712ba) (ReplayFast.packedGroup 6 0x267e41f877e876b0ed40ca44998192441c84989392211125e24b8498933b0524087499784f201d413982a5016d25fe2a984528973131c25c863492fb180406645a5845a16924bdc06d205125de21a8977263125e621a931921c225de13c82a51a2925ae1a0842092bb22d410648fd8226028c0d088fd14e1255e0d08a7092ab075c0ea91b0927318f400688a691fb18140dd48f1911a0602472d34909f9229e25e8c6d1d7d21964ce84a6905b05d427f47eb801a13245d1820f058a034c1ef8f9882fb11e46ed8e3906cd03260be80c9112107b607e90ea819305f447e88a710ca1fac28b882d094a265c22e811302fa10bc8c48fff019201b4037906b03da4322064c17d0192229c3f5823f125a128447848a7819219540be922e90cb0324327817d24551fae0be91168e6303f489e40c992ae03240be8890819305f447e81d50fd605f449c80c9222e219411f892d2582245c2f1873123d121969168651245d03260be87eb12720754217842511ca229c38c851712aa08fc432864b125a0324840495b8a2e13f23f5c7eb12af05f48e1495583aa05f4217842524ca449c28b823f10ca24b4064907e928b0f7c0de47eb82fa1fac448490781fa44ca448c0fd22a91636080858c8193245c06447eb82fa10943f581012452445c11f92c112891fae4aa86a103aa1a940be8f51120e462491987eb263247a416288912191255649c81d5084a18ec0be842f106a185403681f120d524e60be91888ee31dc4327895c926748b432991c291e3256c8f4489d91e22272398c73121911fae3f5895692531d344994907a45e193491548ef858a343a472c8e50c96193493548e5a4c6194493248a7a24e192c89448a59ac64aa2440c6a1225505f6080817c9063414432990708e5b45bc329918e8c2719548b742f9a11a01b48d5417d8e5a0be40be906d00da462a236c8a7019d05f6396846d0ca60be4212906d246e03f488c898122ae462c0c2817d21961cb439891eb03ae109441a86a10c2648f20bec0a3034205f451787db0376181498e417d83424b5c41e888d070e05f413b8591127111b6236872d23891f5e03790488d6b1944838446d820211b22c6c0fd226911b63968955020211b4212872d114a1f5c0ea911923160c6403686b51066432c2f1883088db2294212872d0fae19b40ea842f001a002491c86512232462c91b818500da09fc41592a31052212442892ab11de020c03e81df2002120c06a822508fa018c02f84e50b1a11b23ebc10103aa1f5c91a864b2232462c91b83191101229639682f9114922ee30281bc914b0404836488180da09fc94b48318e6247aa3ebd2390c9a48d2396c2f90e5a20c407e903f09ee109431f913b21d644cc329865513020614036915b22ba14a428b8a45000a241c49691611f6e13f41cc915f0b221f5a418c0fd0e5a0be4212903f21d644cc03689a122ba1934328915903aa076421288330bc6255c8a1472d89ee0be4212872d0c9e1934418905121f614a47d6916f1dce01b40c2892d000a2604522483183aa1cb4326864b05f210944948831117643d48c78945232120c68399071128a40da396c97909ee0be4418872d0ca641442948fad22de43ec4c0899f11751cb64bc883105f21cb427b88e5114a22ec440852903ae26044b581850a2e29124b5c95b220922064bc88310e5a229445d88e503ae14dc08984f705f210bc4c0896b030a145c5248a450afa22024b5c95721f12296472897910620be439684f7001a00244b590f5231a145c773882d124a1294945931d08fa22942e684a308aa117430e84ef1fca16b403181eb086925ae49482f9084a43c48ba85171dce24b44b581d712ae45b24b5c63b000a25dc03590a091cb25e441882f90e5a14dc8c888bb03ae23944ad91f091cb075c0899101237626044b581850e6206845248dd7145d1cb617c904520e614dc08984f7085e18fc31e800d11ca41c429490371caa1cb428b81d7164241642b0835304120852472c2f92066415428b88e503ae255c82748e58a6e0be4472890712fd20c64bc8537084a0754494897b1176463487a91910bc6145c4be8ee700d620c24bdc1d505f2411483788e50bc625ea4d0c51710c925164c388a9128922ee29b8425117525e617c86510caa25e48b789a103ae255c8d749a18ca219548e489290a6e109431d88e50d4242b430991ce92f30be449489790a6e10940ea863b1342268c45dc06d1175268e32886550bc6255c8bd49a18ca248fc8c686a111ca491430990cc92f3194432a82f920a241c482281d50e5b14dc17c872d11ca1a844bc486580da075418c8864933f06145224997914a4b347734981832a0ed4721497fa0ae184c810495b8c7a00344ad49578c7a00344ab497da2f61cc4852497ba0b21cc48124979a0ee184c81249778d42184c8bc496ba16a1cc48dd496185de4d924aec7710ca648fa4adc2bf04e607ac10f47a1a0be192c830423f8a2e3b9a0d7c7a1047e06bc4c04957857e2c24139821f05d60a8a4a5c5a7263924e698e82a5094a019a17cc10105f11ad635a806f034212949519297263a222c13c859104ea0e1c0c04931916a49f22e8c855016d0be617c8f5712620a4c13982c50b6229b42e88d8f0012252a498c2f9238a075449c9239084a446418c918b12ae4b14498495785f2462c8e281d5085e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ac85190c5113605ac0998ed685072b0c140812513f60a0c13b433f95be075c08980fd06720cfc189836306c21d3c3858b3f1446163c34e42a983ae10141ad81b902260d0c4e24283850201e44e681d707220e549948421037e044c1ad83430c0a2b7c58c8339015a238446882a685030f5c1ea8b4513de29e2092cac303ae049415441b580f24c644e881d503ae13d423180f71a1e4d9432c8e4d04e63c7414991bb090246fc5d287d91681049698c81e312ea01e44e88273024a03e407b80151a1e023c0458293052e0284583847f149a0a040da8b3c850307540eb8463236506d60f18975119a238c4e6881f09b21bcc3548b410902187c30c81bb14f206d44498af1047b05ac1d0838c836b071c1ad8327063e0e9c56a41258c4a133427784f5160e2cf437986a50d5216cc5a04079859a103c15b807913f60bd417682f1151e049453c83c513de18143764125954e2b0c0ea81d7038a0f5415488cd024a4d740388d0f050210d41d683ab168204ce1218a4c824b2cf440f8aa703aa23340f1935d024a29341d5831f05020a0c1b2836d00f61a943558ad5167e2c1c5a087330f45049655381d5033a176c2ee8b41153e0eb41414079856e2b0c20782cd03ae04cc54782eb05e62a9c59e81b514f202a41ea82a711a60114092807100ea01e45268e93160d04ce20381330372105409984ad044a0adc56182cd03aa075c53c80a907aa0a9c46988cf008a104c1cf90ab1f9a03b411e823919ea137c336836d0cd22bf442d8b3e895b00d452f8a22873f0adc56181d7059a29e405483d5054e078c0e5840f05162a9c23a8e7f073e2b7c1af89c7063d0e7e55382b71586075c1668a7901520f5415381e3039639fc1cf82f715aa0e941b2831e873f0adc1374133844a0adc561840f059a07540eb839f095a42ac1458aa7036a29e473f8132895b0adc56180a9036a29e21cfc02b06a2086a099c9c7026506d615b8ac3080e3bfc4f781bf168a177c302860111aa2c6459984ad149904ce08981cb03ae02a41ea82a7073e234c0f18a23113e0c7c0da835f0bda2b7c0998b3294bf00cc01c932d15f9271e1d683ab11732d0455d8a4c873f07540eb803506d6106411c83a5073e22e456a8af1277a0bdc4e2c33915bd235630c840f26dd12b626a82cd03aa075c05683d70552234c468804511ea271c07584ad101e01d429a8aa7051642ca2f5cc4f23690f1620381be868f03e42d8848a83832ccc4e881d503ae297c1a390c3237a419406b80d91ff2005c4e2860503822b0c4f781bf168a0f142f59317055223544e541c1858602840e049c583ae07548de801714f2460c0d089c5229e007c60c9204868f075c15f8347158629e416983d5015217b415588d11bb2271c98b8b450c06310252fcb3304ce075c98e8b190bd2481415f834706ce2b0c52f8a7905a6436c87182ab0a6e234c44f8f0e97d74c7430d81d70c0e0d1c3008b45166648144e8874f0ea21d5c59f8adf17d633cc32c8f1c98a70bd407b4c4f8a6a25524b5c39507222734724896b0a05312617781d503ae42ac4ee84f501ee023c23e91b29887193c5ff4c41872a0e643134c3f801a001c385832d061e147628e8310987b1c242884c3b8b1618b234ac64b0d2930e63218c3788fe144428985d3186b15f43f14c3386e20ddc3a24c2f8b3a23c2616c1a1016d15b684b806b20710f461e8856c937f13944df43078c860c1a614c425106505ce2e18172984f10947da441985ba1062612c42b265d26c601089b09847184c8c8492f83ae24ba519c653146530862168d208a07199428147a98e1e1ea20bcc64b02f114ae32e852a87f33cec1fc43f580560fd260ec01501e200740314c1b930e3e02234c46911ad30662158012941b0afc5064c17897e4c72609cedf0dd1303e15b842098130bcc3814c078976330a601c2931c89300633188a697ff18f416284c304e61bac23e82ef19512ff625d938e97f710ac76d47eb80321faa219c02708652fe612e80170401183e297860e818f0a5413a86cd0d9612440634bf788564dc2453c029114d1a5637c869497eb075c0ea80fd22712fce07e916297e3364c8ec4b71a5164a146978b7104151f1e98e87c70dcd2fbe0088be98cb24cba5f0d31f24f92f762be877e938721ec97389c290171a844054bd78e22196c04a4bcf8e224c8a5e3c59d24b12f162fc80538df2014a5dfc65901292eee94292ab0b4920b64168832974b075c0ea91b897330fc479c83e306e60d625c3c1d703aa45b21a7c34f07e12dfe07e90ee8d331be434c4b71844a338a416c53910f24b044164b21853612543664af5a68e05fa579c7f10e952bae0a4812095570a547224a67853635ea527c06f21bd29262e786c8947706840c04a3380120a5474f4a2f8cce00449a046a78d4e077a4e7d2e711561692416c82d1625270603781a113824b5a478c06f034223c496b49c981fa451a4e2c0fd229d270e58989ab015e00124e0c877024526fe312861d09d616b423d49b1939e26c24dec7050f261d22495c539125526ee008932e936f0a4c10141938e92064c3a249b19cca33ec1238d1d0442080417183e31e4a10824d4c5d909451fae74d8293107504d609a87ea93471d2c3a189a186fa36da45ec1d711790c1e006830704620a4410a450b8a16192209ac00d09920b14107813501a5) (ReplayFast.packedGroup 6 0xce40ca815f06f608220afc113006607540eb815f041343e40a48a22832b009c10d411b95be015c05189cd03aa075c08d8329064a0cb47b28ac326320f3c0ca82a7119e104c46f8209151e0d7c11c823b06720cec019866d02261d3c0af863114462cfc08a8280847b08f453c420980ae273419483251eca079c139419585a20b3c54781e7154d046e56f80d90236233c08c411b832a288c56f807901b20e6456a835d03ae237c19d874f04120e0c08d8b3f050329e43a9823d86622d12104cadf00f203640eb8ad506ba237c19c8113032a288c1ca8209139a108414581c104aa057a0cacadf00f203641ca8ad506ba082402b80a3139a075c0e481951eca108456182cd05160a9c55381c103c60e94179831f103e2cf20cacadf00f2036456a835d0182049647088d10233015c05181d7058a0ac456140d980ae0f3c1628ac281830e540eb811b067229e40898119037a180459940799746015e06c80c100ae0ca4104405781822b7c06c8057024a01e44e681d705022bc41f883c7032a0c9421083e907d629e45a281c510320aa45118361022a08f419c42a99032071456f8af1078e075c1548b3f06c61d4c19d823d91ba4ef4471831f047a0e8c45c42a9855e163c07e869d05071c44189419581822b7c1408af1078e03641f88057139a075456a830d06160d7438a8a3301fa29b424081951682293440d81c7063604cc081839e8503030406c812500f227341ca826d08420c940e0824506fe288c03c89cd072a108406c80c1024a09b419281c107022cfc12c8ad5154e0e640eb82810a3603d44fd8195149a01d4081903485032b540eb86550ca612045a0871d23e107060fe81fb0c7e069e004830e818303640928079139a075c1f1823108420d04192837706ea0dcc56a8b3f14462a3c0608af1073209b41828d9b03fa07ec10b86550032005c24080f5168227ec38e80351fed030603c812507c6273406c823108420ddc59f881d0686069c53c832506ea288c56a8057073a0f2c06081c111c60e32118c3911cc108261c88291041208c418541e9939a0c34183830a838329e40e2812507c6036402b8079139a10841ad832506ee0dcc56a8b3f02662d040e0839904da0c146cd81fd042e195424041c194f22bc4536816b149a17740ce41a787c606e206cc12503aa075c06c82bf215504ce0ea83a90e3a0c7469640d981b20afc09240d981b2049403c89cd026629e40d38adf0382108475d8ceb13de2ccc3028b4516320f4c3ab82a9101e210c4e541c18722069c7218a4d04ea0e44578840d15be07540eb8f111e1a036402b8125139a010c14b8ad5209e0c6c0c2916c834f036409281b919d60d543028bea826703640928079139a07540eb8b870342069c5fa913902660d0c210839115e205ac52683bb077e0f0c6e68311168246fc31f870b0f5a46ec5a287d90db61b2c8dc4133970e07540eb8f111e1a036402b812500f2273456f813307220e641368421154e0d6c08d93bd063e0e941d683ab15aa2d045268327036b17742d4413395be07540eb913917ea3c4478689cd15e20c2c48f816b237e29341c483bb08420d6c59b833881b304940ea81d708060e541f483e305760fac5788a7921562e1c5a281a102d644e4526891f06da3b5c8df4057824a0b0c02b89fb05ba2a3c09282d9154e09b409981b515e201e44e681d503ae23ec21083bf052e29340e0830b042242ac06c904e8383075407e81b914f205ac85080d9208106d60ea8405081a0dfc1bc837314462b5418580fd037229e478d8103020e293459185d726dd04ce092805713f60b64553826d05c22cf416e8a8f00f227440f381eb052a0a4c131813306e60e0412d8adf06162cfc9b286db179e03f430e862b168a157c3a981c08267015c4fd82d9154e0a440928079139a217202bc12500f227444e681d702662cf416d82df154e2a3c0da829103ce07a41498ad501ee03d4312861d00ae028412c8247144606ec210819d14f20f8c5268adf0206045487441b5824a09b403c89cd03aa06d410882bb04f623ec56a830b061a03f438581b914f23c6c1408057049e288c2108103077e2932140c0f501f2022c312862b149a149c0848b22836b01e40ea81d7036a03d413087fb01160dfc56a8a4d1446040c87c41b583aa075c855812513a201340509139170e068453c83e9037104ce092807903aa075c27a80f702660afc36e8a6d263a46ca099c43713a201e427a80f7002a028409289cd03aa075c1c8839504da4ca42108aa714f20b5c547805706e6093c12c8a2315be045489c41259586049416a82d3167a06d44fd412595860a0403c89cd03aa075c09289fb050629e405482a7119e104c46f813307220e54210835b02362b7c1b98375151e288c01a823882370d6c0eb83390676046c08a874f1666288c1c18b3f0ea62d142ff8c408397090c2ee8d0f033904ce56181d7050204944fd828314f202a415388cd11c6078c0e5807926322734578823d149a0cfc1b68b4110360e8c18f835b0266108219fc3bf04e104ce5618281050629e40eb812513f602a415388cd11c62bc411e8a4d119e237c0f181cb2632100c0998adf067e2bc41b68b4110360e8c18f836306c20e7e59f82af14450db612185dd024e0672099caf115860a0409289fb050629e4054931903aa075c1f3834b168a)) (q (ReplayFast.packedGroup 6 0x57e08d826d026608540da8057072a0e444e6834102be108210ac11b00ae17dc2fc85f5026607041cc839507220bdc10a826d07de1c5c080850f0e7e10b44e681d503ae46fc37682ef08420df4193877d0475085602b85f5023608540998717020217e428783990e7e17dc0e0842d07de0bdc1be877d064e0e640ea81d7237e08ee8dd91bd15c22b8c3c387d9236e3c5c8dc421582360e541c889cd0b3610820e0c1010e2e186c0e0832d0f81070608087170c360e541c889cd036a070410a837308420b9417986ec842b07f432a87c083831874136828b042904ce02b85f90bee187408d82b103821054099826d042b0a5408c41338562070402b85f702360e640a8847d064a085412d8259082a0bb409b861d0c320e440eb8133061e085c00484a31d1e4dbc11d88408267186c1588619139a046c1cc805702a214940e085f708fa0c9410a838104b20d6c09b85fb0bf218741c881d70c7e1c2c74d80e109160a045528a71165a2b3c59789f31652071440d83d905b204ca0e0c11b0732015c0a885f708fa0ac417681370bea17ec30d85df0c320e541c889cd03ae1084166828b04e63a8429282e703820cb417e936f11820a040708163154a29c45228b2d144227cc56e8b150756206c05583d085db0e541c889cd05ee08541b98a3d1d41085630e8619042a194c76784a3003207ea10ac61d0c323b3c0fe4137872a0e444e6847508420d041ca8391139a11d42108245064a04dc31e8643061e00241004137872a0e444e68215000e04dc31f82ff1d56080413682451bdd04de4e68391042a00341ca830f064a04da158c057056217dc16dc5f907dd04be07e812e8563075c0ea91b502360e648df8b8700ae054421585f50bf617e42fb861d070e000416d913905ba42ac0d08f79056214dc3308bcf272646c422586ef0f061a1476142dd88fa0b1406980d10dda09cc00e808f05f50b6e02b85f50bf617dc30e811b072a0e444e681d503ae03f4168895505b60bdc0a2813f1e0200941bd83472156108415b89dc85b703f40eb81d502360e648df8b871e223c3402b85f50bf617e430e839507220e1c4e6863901ca46f429a92d109fe29d459d8ad3124a249c1ec898d26161ef416d8145066a0d0c3ad842106d20b3409942db83aa075c012801f21560d1c05589f685a300b43c842b183ae07548da9139139a46f429c8a750ac2215c223879083c7010c21a411b80ae09dc0f18ba302363764155c1d503ae46ba11ec70b1ea907a60ea90b922f2477c8f1914103d208f488142a987823e9a0f4c5cb0b76149a08dc9cd02360aec15981cb046210820e5c325068207a208dc9cd0236072c004801101fa28cc73089e305521c2c196865507e22e643a2876b0c910aa608081d7050239845368f9f0202075c2948a71148a2bbc0b5917a8397046c4e681d70552098c18583111cc20f8c31f870b14da09d4070828b0396108448583751d0a03d42948281159e29c45468aef165a27cc510839d0796206c20c42a9939a0c9413a82c300850a068f591f10a2e441208dc9cd0e2a08e46e68313064a0f8c08d42398e2a27345198e61086a0a2c11c8325065a307c1f58420847303f408080090e2a27340eb830d07c6108411c852923d642ec8f8917b2286441411ec51712ad08ee064893923cd08e61fd8b9883c72e8c0f1420f8b5a173423e41e384ee015c2fd8cea839727347308421064a0d0c185415f85de057a045c2ed01160a8a0e4c4450c91057e2fb85f90dd9046637786ed01b319649b240c187ca0c4a03cd1f50fb247ba02bc057174601e406080570232036209bc475084104661ca8391139a0d1408c4125819622ec06740d9872a0e4403c8057139a036408ccf6513ae108206cc39901b22b0c08c83d707aa08f208cc0c106e62a3c06c8ac305a20dd451181c906ee2cfc40e835b05ee2b541cc839100ae028c0eb82a70266078c5a0831f03960e9c526407980ae0b14060807905ee2b541ca839100ae028c4e6811906aa0d142108273059a27340ea81d7147a0bb41778a8f13f62cf41b284ad09c208e40768045117d046656180c100f20bdc56a83950722046402b80a3139a07540eb91bd04e60494210835905da219c09b82671666083c2f5412583aa075c1ad834306ee0dd41b99139167e288c54782d10556233c20988d9047208ec0a487870641046e021827482330fe402b40c180ae0fe406081b515be036456183cf00ae4c6456a835d023607540eb91bf236a04943888277237a2e1c1c38119119e237c19c811302bd04960eb811b03aa03040da91b500ae036498c91bf02ae0c345c39139070e04943a7815f8a72057c59941b58e2e1dd20afc0a303aa00040eb84f71ef215840cf8c450992034a092cadf01b22b0c1e780c115aa0d740eb81250675036616280568183046c56f805703aa075c0af82bd1e1a3c440608af104f60f1c8da81b506f2036454741b582be015c4e6880d1ec903660ea81d700ae0af4788831506f60c9c51191bb21f2145c6b484fd0746248c20c886913f604440618a7902d62e1a060c057139a0e441cc80d902e209b41ad837b064e0de45538a23151e030416b93bd063e0eb41d58b41036a2932104c39504ed057e08d805702be0de44e68277072a37ba0afcadf15860f3c05181d503ae2a3c168835f054e233c20988df0472) (q (ReplayFast.packedGroup 6 0x4042964181852a0a4c7678f71093d04de09b81ca818b00042c881d7018a1c5c0808d8508fe47a2062c0bd018a027c03d8325000216440eb821508fe1da420e813383ae0a045968a45159e1c7459483831442040c87991130b3a442a062c181013e00042c881d704764c7423f876904e6124c2ed811b018a04ca0c0c09f00f60c94000859103ae0a5432986d103fa174c24882450301027e03d8325081a027c24085a9052a194c153824503f9027e03d8325081a1c2c04f861f054e257c1a081a6813f1c2c1928295042e096c107407b939a01ec04f8391072a10841458475054e187c2d4870b065a083c12b8216854f00042c881d70bb2175423f8180813f01ec153809e8303046c10a409f9cc21e2c240407b830201ec4e68ee280f7027c03d80010b22075c1558c1704290aae0c0809f00f6187400085910e2e0404289827b0bfa17fc155840707c6226c08c4181813e01ec00089cd03ae0e441ca842108ea060410a80010b221f7408d4181813e0e544e68391084211d405e828b030209cc174939c8557144c2a8854f06b1027e4e682a707220e5404f42a784ee1954196870b139a0a9c15583111cc20024210828b04050aae15389cd072209b421082e5041d0a9e1ca83e307e101ee4e6807b05160a4421082c3041101ee11889cd054e01ec9ce827305d23a9a153c9cd08ea10841ca8e0c80f700042c889cd03ae02f40c082150e2e0404289811b047615f431a807b09de4dbc3d2849e80f7060411d936f03ae01ea11dc0010b22075c10a811b02021c5c6c285d700f735ac8fa81d72402416c3ec807a842b47fc903859d22f906060008591139a075c23f8f7504ea09cc1ca842105ce0aac25185db0ed2046c099c13323ea075c2ce917f1ce2410a099c1d72412483c738905c82371c5c0808510817b00042c889cd03ae485c8c0859d2416480c03cc717020230da02bc769186900060eb8079000247c405e811b072a0e444e68057013f10841458ea1041d015e05e813302360e641c88057064a027c2e780e113c616b432a82951d7a06d204fc0bd00ae046c1cc813300f2000419281d7013e1c5c0da83771f3647c204fc1d70b5a172c1ff91f080f302f409b811a8003046c1cc839100ae1c64070809f1f3e04cc10a823b00020ac403c807b0fb2046c1cc81d723e901ee52b8b0f00f62ac203cc0bd00ae046c1cc8133042a08ec1c8871901c21b441ca89cd05161084192818119de05440da807906ee2b64596871f16a5060605e811b072a0e444e6828b08420c940008057073204cc10a823b0e320384368809f1f3e075c215807914ae06042748f91035645ec5cb8e850146061424c418194ae2c3c03b8a02800302f402b811b073204cc10a823b07221c6407086d1013e3e7c1ca8387139a00040eb86391c9e394c821906720c2202c3ec89af134a295c447896d03020af413c826d05161ac4565842107aa0b541ad832515b20e9c41188d1054e028c05481ab14050af602b811b073204cc10a823b1d522a7a04fc05702360e640998215047602f41c8829300323ebc04f42b182360e4402b81d7017a0e64099821504761c6407086d123dd08ee2e684790b5d085605e813302360e641ca839100ae27340eb815f042a08ec2108325036a0d041a1837506e60ddc158826d041e07f40fd8d9b0ca6006400b8f9f057a48548a59213242241848bf8ff5221e1e1c0a4818517810af605e811b072a0e444e6823b0842015c1cc813302be0c940da8373056209b40fd8019041e03846cd8377068208540eb82bd20ca419c82f8ed320c50af608d839100ae02f41ca89cd047610841cc813302be0c940da8373056209b40fd80191f3e005c107837506860d040eb82bd229a46048888e0b1fed0af608d839100ae02f41ca89cd047610841cc813302be0c940da8373056209b40fd80191f3e005c0fe8653041e03841bb8341057a01e452b8e6d00f6122c2778b0e80f3075c03c42bd95362abc38e8ab08563046c1ca8391139a08ec2108057073204cc0af80bd064a06d41b9821505420ac4100863d0ddd0ac608d839100ae0e6405e8395139a08ec21083250266057c0da827305260d0c6e5834103ae001c00b80d301ea277485d423b847602f2155c0190135085605e811b072a0e444e68057073204cc0af8215084208ee145859a842b0c941a281b4841f0cb432a81fc83d304040f440bd817a0aaa0f4cdb30aae0d540728f0102cf059c09f41c183aa075c8d941958cc21baa0afc20f02a102f6099811b072a015c4e6815f1b9606fc1a882bd032a02f4321827311f61e020afc1c107f2057a0e0c11b072a015c4e682a1057e19943888353043a088c0068def06f20c3a0afc2bf0266046c1cc83950722015c4e681d507de199437484a508c625ac724800d005e00ac2108341043a0de41c081b5061e16b438587110b96220c0f4815f214242bc85b92d12165057e0ea815f038244fc8bb91dd23c2254c47e41c195c21d443aa8ae682bf29d455f80a913ed04ce02b85f70bf20fbc0af811b072a0e444e68273181e046c02b85f70bf217ec2fa81330382057c1398b87042a06d419a838703aa075c1a1834506ee44e48de823b058a42aa11dcd3d03422a1c3a88a8082bf04cc08d80570bee17e42fd85f503821874136815f0dda0bbc62480d301a200747c88d0f0231) (ReplayFast.packedGroup 6 0x7340e880250de60cd409d43d38e3e10bc07e83f50c5e18840e981cd039e074427b855b1cba04f419a8025003e0f4c7758e111cee3c1429a8c810332240c11592e71dd249f43d28b851bca309a1e9c1d1039a03f4317842f0c421c7c27b855b027a007c0128e5d066a10941fa883d107e14d440d8f3f00de166c6139285094a2ecc93e8f8f10460a9498e8d8707a520fe0e881cd01fa18bc21786210e3e13dc2ad813d004a397419a83f5087223fc48192bd13224b9c420871507324c6448982a524fa3cfa41ec1d1039a03f4317842f0c421c7c27b855b027a007c72e833507ea38547198535190223fc48192bd25ce3c8c93e931f1c6d1c7e07e81cd03a21d3c1aa8711027e0bb4189852f073220f447f92bd107e384438f8f231c6d20fe0e681e901fa20f4481868f004a105c208841b081220fc65685d51d1920fe0e681e903a20d5409f852f01fa1c441898399107a23fc95e883f11f24aac94589030d1e009400380e5062a109442088431bca166a421c1d3039e1e9441d8ee9102f09e440b48419e46175474e483f87ea3bac79a8f231e8520f60e6835503a22ed409f4835884a207c105483383a6073c00a8098905f074c0e681cf16ea2e0c0b68ba8905b074c0e682c510cd20ae115878090533acc0c28e5890473dcc7d285351f2d207e1d188b490373a6429a8e86902f08ac0ee47d3884e1f4a407c2a50fdf0e8c49846f3804a074c0e688670de603323f6d28b09311f4e3ab84fe8f9b05fc44585588d63074c0e886b08f83009460c47bd83a6073c5c88c47173601d468d4721884a1c823d4c38710151e8e11583848f17105c0e9841b03a2007c79b478199fe166a3bec06d03c51dd670c8f2b0d7a3c523abc00512591d560e981cf01ae06145b747538852004a39fc1d303a2017c030822508aa0662399c01f02791c8600287ec8e3f38cc2ab8e248e3b188431485ab00911a3e0e681d106aa04ea0f3c22503ce1a3a379c2a51a091b7e697800512051ac600f80608d0710a4331932e854f0c14324400180020a9a31dc0011a55078e00081e28c7300044e14631800220b230ac0010d05181600089588bd700044e045dd80023e322edc001252d175e00086148bab000448b45bb800230a2077c00101dd16ce00088348b5300047a64569800215a22cdc0011055157e00088288ab30004951455180024b5a296c001174d149e00092ac8a3b00049c044d980024a22256c0010c75126600092fc800b000400240678002019a249c00118c9118e000883c88330004390441383a607346f643fb87324c64997871507d31b843e743d7800223c21e9c42b0c420734319841b04ee04643e582a102be2f3c33081e90dd600c49b286870c4210241af862687a30e6402443cb873238da1e3c00112850f162158bce8777000461743a98dbe1f321cfc1d3039a0e7a1d3c42b25290e8e0008832874300bc603439f98fe0e7c5c980b517010e7e0e981cd105d0e762c8838700910e3e0168558871b193c5fc436d8e220c3a175c2eb04d10da63858c62817f0dfc05f431b848a0c9418d82010c7a18fc110800d061d0d9622e867d1bba10e21b1c66926050d86196865501c5030638b810107be03021afc669102d0d76133811b0afa17f42b143598e2e04041a387a9071e0cb45ab82c8868f1c8c6db85870a1d0cfe01782b9043e0bcc751433b876e08ee24089e30476187a19cc6e9098a189a190c37b03690c7e2c185890a1d0c762c0883e8637001c0048c8f04410c1e2bf927685ff0bc407d42fd837a06fc012814085db007c09d42d9a32e2f1c92942d58ca607fa166c3db06b10af60468e92856313d462942ab851609540ff42a79a56257214fc70b065a147211dc521187908e61ba935883c7109c41941d786e210d43f7931883ab1fc47b787cf0bf2172c2d541cb8a2e345c40092af02221c9c16b83ad050a23141e441c1826a004a0d3c70b0621060632e8648826f01bc51d40bd8586303a04fd18900f348a42ce9232800301e41cc8ba3000101ee372931c8003027c03c80010b220e6438a87d5139a01ec05e830d07ce09d477c8276817b01e498c807b00f200042c883990e2a1f544e683eb03c501ee03d8079000216441cc87150faa4c644f786e5263a070411c83251b9901ee15f807a813f01e438a80010b220e6415487d280f74c6403cc001139a075403d8079017a04cc0c081b504f60e540d38137013d069e332807883030754000807b017a04cc38b85910202144c6d5807906a60d441a58341023615f44e6813707de06042fe842107220a7c13841818cca069a099d17123b616748ea40bd80f219940998181039601e406289cd0c4e1c441a980bd061d072e03c80c5000216447ba847f139a072c0eb842106820afc3748273043a1afc128936483af2c2403c41cb8566069e72486e8830300042c88c16826704cc00680790606140a09bc2bf00f104ce6ec8078818b0e5470140bd8c4e19a415f809f843a23ec139407980f600042c889cd03aa075c5c391bf0b3a46cc03c91b480f701ec192809f017a1c2c7cd838106ee069c19740bd813e01ec09b83250002164405e80c50302072c1b981fb03fa002431f82751c5214b409941cb830201ec09b80c5017a027c1928001036a09d471481338a5204ca0c0c07b026e0314000859103ae060423f82150e2e)))) (q (q (ReplayFast.packedGroup 6 0x1e2c0058015002e089432c8f1d1c96083473388ad2556345a0a7c1cd03a203f409d8335025a18842048627000211541fa862f082e074c038814f0d6201a43c5800b044a196478e820d0d3a22d434a8cd904e60b146f283a2829f04b401d80011c2238dc03683a30b36001445a8993251624b4106927d0eb63c8c15286751c4a389c09886590d1638720a6c06d074504f6106806d103d04b61fa8f2a80770fd47958eef0066000407e81cd03a204f4098802d02760cd401d814d029e04b401b8bc3142205a43c0414f83a6073c0e88b6d006e2ee20a6c1cd03a203f4016813b026210a41fa8621082e18a420d826104d21974327932f0b5a0a9c024412d827a04c401d81cd03a203f4016813b066a10a401983f50c42105c0e98629083605340968b7b04c209a432e864f265e16b402482f7060a2df404a81031d6904b631081d30c5205a40b6816b041a22d41d189e9025a27f20a6c1d3039a07444ea803d16be21240b4859a8077000431081d3039a073c31481d1007200ec5ae8b5f02da05ac5b3812d16c504f6000862103a607340e7862903a204f40a68039046600ec1178b5d16be05b40b58b6716c60e642d681e918822da42f983d9029e3c643d28828829f206400081c308b611647578189030e102a0a6c03307ea105c0e981cf0836053c13087a503320774414814d05ae061472a41dd8002066401b841b07ea105c019814f04c2074c0e787a503a2282c0ee814d1bca079a16bce3f01ae39ba0f3c1d1039e07345db883501523a0a0eec19908360fd420b8033029e09840e981cf0f4a073472c806d01ae0e8c74388b5004a1b4c06541999e92073c0e981dd13b6106c1fa84170066053c13082690c9e188431481e703322fa42d641e7882e00cc1fa841b029e079c13041dd88360fd420b8033029e09840e981cf0f4a09a441481dd03cf0664024839903a6073c20d83f5082e00cc13087a5029a379413480010c4218cc0f384cb1f0620bc21884a1125a3c8c7c941e78092193c07e862f0c4207340e8842b17ae39741828cd283bb193c3108629033216ac2d6842b17d106660e981cf0f4a05346f28425103e1c5c07e81e70de9053e09e81d3033227840a783a3116a188431481d3039a2dec0e78b6d02d62e241cc816d171a16b40e88b61041a0cd409f85011716041475741998002074c0e681cf03a200dc5dc8bc302d206643d2882902d220d40a680a91c76061473741999e3220d40a68f2c827b00cc00083f5082e073c20d81d103b208ac130813d16ca053c01b8bb902de2f320a7cb6503a6073c5b6816f171904f6000822b08360fd420b803303b209840e9814f006e278409e414f83a2284409ec3a30279053607e81cd03a220b209ec0fd0c5e18840e681d1115222d4106820b066a0a94139827903ba0c5407281b51cb902662128f4880834e2c106400181fa0fd40e681d100820f2c098802d027a14bc00080991bca3a3473b8e7d125e24b43e98f230b220f4474e4099879600b4214804101fa0e7c0094001839a074407e83cb005a04ec19a813d0a5e1a3c098804101320fd40518de5029a3bac77d8f051c8e3a94213892f0fa624b44ca80010b2213ec3ad822b0092145428b8785060a0bdc7818c230e91053602080a31bca07440e680fd079600b409e852f0262053475b87d30b22167402483991d81053602080a31bca07340e880fd079600b409d8335027a14bc09883f5082e104420d8409029a32c472881e30fa622d493e859d054a4c64735414d813207340e880fd005a04ec09e868f026218840e981cf0c52035c0c289d916d62d745b9855f029a053c21e8847109e2dd401f807d00fe133c16b848308fa16ac0248b7718820bdc2dc8b790eaa0e942b74041833201047a4414380de0f4a020ceef03a2073407e802d027a01c42148013008210f4209813b066a04c40e981cf0f4a02641fa8e831eae3cac78a806f084e20aa04cc1990286026400a8e188287050c1e5c1991e91050e07e8621082e07342088629083607442148131005a04f42978143073e37941e580170de6012413a85ad04ee0a8c6e68f5d06651bce1cc8f571dde3dac1e9c59d0fa50f2e7088e250fa616442ce83cb00910e7e0e681d101fa00b409e813103a618cc314841310ce10f40208c6d0e3a09b424e87bc828703f40168752813303f40e981cf013220ec14d8143002602840168e1c83333bbc1cf81cd03a2066419a813f0a5e10e42ea8902873f07340e880fd03320cd409d80250e3e18bc3108e5d000e0bb470283f51cfa04fc297843911f24aac0da831503a6073c41e87a51076205c73d419987ea3cac39983d3084a03f40e681d1033214bc3f0813f027a00941cf8e8d04ce2d942cd9285176649f41068e91054a08941158e7b0c9e080417b8276873f1ccc77786f3120634bc252806f006610bc212862f0c6611bc407839e8de701bc25041998e660664115843912061bcc21281d3039e206c73d87a51bca3e22399c823085e1c7c1e9873301fa0fd40e681d10e7e381470a882d804a3a2c379473f885a03f41fa81cd03a2007c09e852f0e7e005441e882d1cf920f63798de50e411cfe0e881cd01fa007c09e852f07ea4a5439f8e7c8e6703f43178621039a07442ad87331c49208e07e81cd03a2206c297813d003e386240dc4391206175477746f381fa) (q (ReplayFast.packedGroup 6 0x402b43fb80021f8a1fac0011871075e00081d685a3000416843d9800211a21e9c001092d0f46000848887970004519417d800205f21d2c00109710e7e0008696873b00042f3439380021d821c7c0010f210d5e0008392866700047c54171800205c214ec00105390c0e00083fc85af00047b242d5800238e2124c00104910a9e0008dee850700047504269800228f2119c0011d55079e000851a8087000402141d38002235a0e8c0011109073e00088fa839b000431a41c3800210820ccc0010c7a114c2fb8f850a1e1f9c34941758c7a00ac1ab82210efe1a241c087350b0e1e720b4c0010e1e4c747ba8513097e1ee209cc3350a5e2fb2094c355050504760478f90820703dc41c8dbe814b03f41aa8f00813b16440814099884a00143b940938fda23a2041c03701710126435810a804f192c5eb4001804e3bbc7a880010b2202740e681cf082218a4036806f02ea05bc72a8e83014a303424a872f0c3e3dac3d58c0a804f3d4401384a51ae20002013c09d033207340e786330c52012472a849d004e02646368e831dde068409c40278c5218cc04e8049093a001448180010b2206640138c6d1e92124c474852f04ce3d5a013ce830092009c72a40499ea201240cc81cd013231b47418eef034212ec53740499ea2157c2cd92ab250a01240418eee8093012426181c2809300042c8804903a607340e787a513a609b4065801d0ee9020e2cd88730ab24c842af92ab013a06640e981cf03a23a0c03381a1054a02e4139827901261e9478a81df044a020c70c805f00d2008c01084551e92309c7954083844a06644a789b5006a3d6c795811d0cb21efa000cf51000233947414001810639547a88129107606640008f571dde068404e84951ebe18840e981cd039e104431484090f4a3c540b48a7b13be11e42d38a6f1ed6187c0568a8514c21f641368f6314ca1c243d68a890202098c13d86271b5630645d087410a1d05a60418e55025220ec13c80011eae3bbc03780a302d2176c0f2c387062a098a094cf511dde06640418e55013a028c04980151d5e38640a482331c3605a2041c0831e9206643148633013a01c424e8eef18da3a0c0d081cd039e04a409cc2d5146104a63148633013a01c424e8eef18da0e3c74140838c5218cc04e8071093a10940418275070e09a2081c1392639020e04e8eef00da10942af884f090609e416a8082804f0b5c77740018002109c777806d004e0b5c74140278c5218cc04e800100e212740cc8c6d03c900067a88e55004e13dc00081cf039a30140e88bcb0c5e18a47578525020a32ca000c0011d061cec0cc4001804e012421584f703320004317862103a6073431981d118da3d242ae8537175a2f9465a81151ac20c0c7b08e1908de00dc6d1402783a6073c3d2809d08f210ac0e981cd02063a0c5ea81291ec203340e182a5004e09e45ec410382063bba084c6a10959040e213819916ca3c5427b81e703420f5c1c3827504f2176c31781cd0c5207447578525020604245e4409d833202747a88eef06663a0c23f8d9508fa16447ab84a5084e0a9a1c7c06f05ad0cce7a8809d033231b423e847f1b2a3d2425285911bce3d5a16bc1e705ab061475741e78332154444681e6854f0f5c6b9806683cf06840bd839d03e502760f3819903a607340e78eef013a39547a8847f0b2209a404c8c6d1d0606845358a3100ee277a134cce502d102760f38f510332074c0e78eaf106638640a4809d04f21e9477781cd08fe1644119816913a604a41528bd8846706640e681d10132283c63681a11d0508be29c87d283cf188431483870092079c2d7827b066a2d9423e8277057e0a9479584bb1e9210943f741f383423e842ac41e78092188431485ac83cb3d240eec5370fa5070e0e981cd019a001c41d419980023b420c4c105142d05b645489b482d300047778e8307ae3b420a7c29505a904f61d185e28273129424941318e2a0e64189412d873209ea01dc4270c61002e29b8772800300ec07e8621039a18a40e8800106aa07a4388838f027e0bb41898e251c3a14bc70883990b5a38dc2ce814f259d0006098812d02720e64024891f066a04f4005931900020a9479e400b8c4218a4215842d0b5500061fa800b073203f46e684350ff609e418a812d0076104431480011c4e079470981f51e720a543cf83fa80030fd4005839901fa373421a87fb26321c5400084550c5e105c5ad8f170d3a205460f413d825a00ec098813900160e6448f833501fa373418a8435263209e40f982a51e82384a005c39901fa3734000845507ea105c208801f0d621e2c0058017086a4c641998f5d19b104c621284271eae04c47a4413982721f8401d800108aa1ac470c4139807618bc31081d3039e14bc09e8007005a009400f81391c3a156c7028e11036a09ec0378315070e38240b48e010f4a20ec70982790bb505a6702806f0f9a124c2c8814f894a4c74710413d8a5e04b401d800108aa03f40e981cd03a204ec19a814f1e0a38cc3588069002a089409e8e68829f000422a814f02d205b435880151c7d05b601d8e0882d304b40e681d101fa04ec19a803b03a605a47088e371c0205b41d188b524fa0a9468780cb1c5638140c3c6a1117905b601d8e1100de38846728e0482d304b4000845507ea105c0e98411083610240e886b100d2) (ReplayFast.packedGroup 6 0x431c006838f2191019e0d0885b0c7a00340048005074615442cd8067125a22a443b8855094a02dc229844f01aa14bc791811f028e05247ff923300be10d4112827903d6077c8e1410f910a216c07e80c922a6461c0d0810f23821954911921b000a019c49684a51ae2256a2b2c85b0202003426a8655071e48bc8358517052629b421a8387013e239226ac00d1091043e442885b020218f4006855100ce21dc252810f10ba47ac229813d0a5e211c08f833d10f5043e033859b10aa02dc26a84a50192043c8f3844f23d1043e2a8887710d60e8c45a8005131224b4064863d001a04f44d588470c9a043c9118453067a14bc8038149023d043e28b831912b6043c39285990b2a1592442c101001a109c42e887f871e48a243dc1492001219e1c7918890c700341c7485d819221720b7c3191a2e22a443692c10a2e256c088816f03c52176080921c90b703240069115071e445a426c2bb038521261c791c2908f032490f800d071e48aa227c63d001a113c31e800d08a64c7416a847c88db0034229897d08d9210e2d081cc90831d143a5858719e5088e1118312906f10c42b5846085cf071c2e1883685c70b8c173809a836317cc3fe80290361124e2e58c7109251cde11b81e0863b1cdc18e41b18c3a06c241fc42b12691b7e21286de83e701bc0f941d583aa0e5a0b3c16703691ec625d87b0907b1c3c97d42c78cca0b1a399c2910e65070601481c08777109c1dd47c78c861f1a41dc4250a4d17262f485c8853b145c14e4493805e124a16ec4c305b90d6618d8358867f199419f47ed8cb21fb20adc01f02b51a66329869888d30044234441b8606106a183c4e5060d1a5632c86948557005c1554839802e26c241ac64d1379181e1b986069037132440d42f5876e0bd239ac5cd0e691a2607f86888be716142f947e58b9e1f92094c0fd025120ce0358996902b22a460d4615884a18521c9c46507251fc63bf85ff0ef5059e00f802505923bfc0b344fb884e13ea3f3c665001a140c15f8e45043e225430382768bf72ec422f456f8bfa17fc37745418ae21502292c5250ade47ec29b920c8adf14e429d91f689c3137c27084d51b390f7e2fd83df037d156e00e80d287d70f7402143b98ab620542b743978fce10d438386510fe21d0c1be83b9051e070c1cb87cf04ee0fac021482f8b9a17d40e64605884e1812416c6670aa6112a415cb9d0f7d1bde2fa85630c4616ba096c12d03ae1bda195c3270656070a414c0290cce25fa411cac513fa13bc31748218b3a2bd46da429d9aca200212ac1c3053a09540fd41e78ca6049c0f38d0e835f19cc0d7481f858a09cc08e80ce903700a4661480f8c3a203a40cc01d01e204923c8c3350f21205e2168b9e902b08ac11b910c8b8b16fc2e245c98862134425345c589ae121a2e0c5c50b9217042e18c508b93171462685c91b7117162df85c50b8e3162409c81926e9203e25f8ec4900f10948e047c581ce4bb43df455b9fba156c7ea44f5a15a08ac7e742f58f8a278a06cc4f505ea03623fdc0ff00561c5c1a887e18fc20c3a3f6c57f0b021a523f4c31912de08b4426898884d70bcc13547e78e0e194457947e3800e17dc2fd80d28127109c04947e1844609ea3e6c5a30c691efe21284ac8f7b0da46798360833318fc0cc422381d2088c79284c48f7301b43e647b18cc6112c2f9847c8aeb18f4321874882a715d40a947a5896a11f20adc0ff0a8e056c0a04791862a3cba3c5c84710e10f9e5f68123069321ec4ca430186021ec2163c2c712a20f9c11142458cd209141a4821c86c70d4c1b14781886e03e427786cc8eeb0cdc22c4001820200023b0cfb723251226035848886370d0418d475780da10943e646f58e2a1bd23aac52f02891d4e289850f0e83114c7c285f70b9631c40e6473f906e1cee49b853e8e6b17dc27181cc8e670a2c59c81c28e5f109c2cd41818852060238fc58717b913ee3ab84fa8e3b1a8429389ad10151bee31e847d263a32a42e686e70542204c3e585ac8deb0e6425cc31109720c4a379cd0f16421b7467c46d38e1e144428785a10a8a073225cc37104ee12e413a46b18cd6351234ec2f101e91a6614a814f04ea09cc1018e8f05ca131234bc45d100e253a01fc821007d03de17880f68d1f1bec25b868f1d451a4e375868f8c5204aa0bac63f0aae05d46d946898aaa1a22345c725116214720ccc1990a251a2631f8513005a066231ac26700ae046a300ceff03d10fb61f686008c670bcc318c37303850ebe2e483af032118be17380f685530aa4240462987d6189a310c6631a45181e1ed8268898f0edc0e1400180020da20d8c46f098e06c22a0c54111d6218a300c607037917ce2e984eb03990476277811c8707163c1c1869c81db138407644c587620f740e14323805e0f3419181cd0a9a13140d845e789d20bfa2dcc6590c961a622d5c58b09ca07322b7d0f9046a43fa2adc22d1fad14968a2914f0a6a452228dc54d0399132e7d691c485c348dc9238517223903b617080ec89730f8c02144978bee06c2249c66b06ce3e142fb81cc891306140f944698192192222dc5fb0c02099a22cd27d08434be4091441b8796306220bc24b049e070a209c50f10fe144a208c42d0e264cf2204c313061e1fa41d881c2853f01bc2d9400180020a7a1fec001187d02f600080bc80af))) (q (ReplayFast.packedGroup 6 0x17e498e46898f2a097c0bc4599870216e2166c70b065a0d841b48311106a1e64166453d8be2129a260c7070fe61d12258c0e502520c94249c395038506de77a85730986173429e81b70b59113e07e86f4878717543b9437182020e7a1b2c6890aaa1ffc6108095082505ce0b9834502e10d7e0ce83c305321b3a0b9c0670c7e0c44189837106a5054e2139228820f054c0b9810718550d4e15a82c10086113a18ec06f20450a9e033863f1d8e310418942418c7a1ba437586030c4d087e73a81408333008c0cc416f80ce18fc2f5824107ad02c6033863f072202c209cc02f0925039e418835f027221fc07384c120b208b410f906d208a05bc81b421f843e039c43f866d0ca204e4260905900ce18fc31e81990aa6008c1648fc1110a245419a830f0e3e267a0f7c0670c7e08b402581ee82730d7c43f82a7045a04e483a9059206e166428b903f12561e1c033863f130e264c392831506320c3c81a83350b322fb429c902e854f04e443f835f20ea0a9c2cc9059206e145c3f442a7a07e14e40879036827341b443f80e7043e0a9c1b283530a5e12c411680e70d1221fc31e835f207e416409c831d13260cd443c90450c7a048c0d09025114e41aa258c36500ce18fc28884b10b4241aa258c0e7043e0a9c1b2835309621ad482c80e70d120cdc81f46b58962039c153887f043e0d941a9852f06be2fb44c5899525564b9c68b820d206912c607382a70a9a150c0e684b701ce0a9c43f821f06ca0d4c6ed845506be1e1c09c89630cf90d4e033863f0a2215342a184b1039a0d4c8424595862a0cd40da44b18b4242121b2c2a70a5e039c344836520ea0d7c43f8765207d0d9683a851506be21fc07390590272262c458888512dd0a9e073821f20d6019c31f85130592172c2d182a7039a0d4e258887a854f0b2431e84bb19d1087e43f866d03b20d7c38c865683370e6440840e790fe039c35a821f20d241b42cc903f0a6e066c1a990748337019c31f8595061e008418a8fc10e6e066c4b9421fa0d2039c35a835f20da1e1c29a859906ca40fc7e080210b2a0cd45f68993258208fc81b40e7854e1ad41af8599207e41c483a90690c9641bc29d878706ca3f040108595066a2fb44c992ed01ce11544c588b1115e2f7c2cc80670c7e18f443e8225043e22144b785150a1e14442fa85630c560c7c03484330c5d221618c903690fb1294325906f0cf21bc47994365846e0d92153c2a70d6b1ad482c487b891a11f23d0c3911aea070a35ac6b510f607bc45692ab045a0d7c68b90368d6b21ec3d0887d211241ec2bd84250d6a40f243dc87b10ff41c443ec64b20dd21ee82c8335045a019c31f907120d20c3c2128315208a0e14037906b204a078626181e090cf070c05e8d7490bb01bc823485b80de412a424c3550efd1ad618c81d900ce18fc825908109720e4435a827304f20a8c2ed887d00de130c81646b5854a0b1493e902d0bae22d20ccc067033118ce033863f0a221944326831105ea0d1a1afc6b520e50cfe29a87bf25823c8a19cc353054e2f3c0078502857318f40e1833f0572087c3198338854f0afc033863f06a60d7c1b6831306f20e5415344fb8a6a145c27d48478a6a1dca408c0670c7e12e20ccc5530331078631e82c504e61ae4375404b866a012c0f047ef870e12e235ec8a9116a1af23b6c5910ead1cfe00a8c188b3300ac1a88594868f040438b850f036a1d1c1bb876d068d1656033863f0c7a088e111830e8273019c31e802f063a04e40cc44c787ba131a2b2c4ef105d14f601280d28a57023c62544db87821b1c7d944318bd210c42b5873e832b065415044d586e60de40da44a18afe157221dc64b198d105e2b98ef509862e8c1628dcb04e6047406841cf882e33d2059c655275502c613881cf062102be21280af08b2048c6ea887701661542057c425015e240c21d80b501621fba057d2e7094202bc93e44c18c7a0d4c18ec02f01d2019c31f84091e4a0c3a14fc81107e6364c18e877a83d73dd423f8491039904f626081cc826b19648e3411f80de136a087cd1712922e3a033c10100cd032649b853c80cf165403388470c9a04d408f80c9084e07ac037885b0fce0a7c09e85dd0aa224b443584d52446043c2ce895a89ab193431e800d09aa145c18c8b8f133a14bc295845309763ffa26ac38f245d04f603388470c9e04f214fc0fd0b3107ae0648867230d04f606484d52381019e3f38595109204f40f5800d071e04d408f87e70b2a212407e8599027a07ac433806f084e019c152827726320e1c1dd923283d704d408f842701920a7c8c3413d826a047c21380c903d6159409e91868acb07ac09a811f084e219c09ec06f027907ae09a811f03d61a84087886700de07ac350810f10ce03f42cc885d0ac9219e006886690bb216c2138135023e06840c280671ae6118a087c135023e03248c3922700de4c64152810e8acb00341c780fd0b3204d408f9189034215920f5c0c9001a24cc1c781ea90931f9c06491e7001a0e3c8f44421834210822ccc0c9001a454c1c791548b2b032490e800d10fd113e262827483e312441fd416582ca256a0f5d1c10ca6488209ac1350192486c0f591c10ca6310a0f5c0c9230e076406480a310ba07c4213885b20d201b40f588470c961934910922304fe23da0f5c0c9086604f48f3411f8192) (q (ReplayFast.packedGroup 6 0x5c03241a383e2054c2a9854d0d1d062e325865d0e0226620b0c1530e1219440f884230316058422486488317054c384865103e2108c0e4416183e2330c01ac1f102a6154c918855522aa153406e852f0886110421e80e9006a073423381611ffe03365759116806b14bc06e81f102a615342aa91550aa648c4220843d088603a401a818b0e12194429087f50e861d2c4d0846b0199062e0a987090ca20694090878502c2073429087f50e85058643c89930eba200c27886e6819b3ffc03fc149222d00d60f881530aaa45542a9923108861104074843d08aa153406e86a50a5e48bc01a8fff067a119c9158c3b039a1e1c1f38bed0b6a2c740d2819f1326262c0a38853115e19f433b822506d6134c16f816100fe280405580cc80ff41ac06a807f014602d43178ac880ff17c47a78f5300061094254891911ea462447381a3090e10040c5807e82c3005402f918901e206848644035a45e07c40a9855522aa154c9188443088203a421e854d1e9e3d4c06e86a50a5e00cc01a81cd08ee0b2c2da841107a6445c0b081c70292287c50e8a0f034a133c24385f10f12227201ad22f08aa48c423284f3245630ec3c38bed034a28044c5803512990b2e835803303e2054c2aa91550aa648c4221844101d210f406e84770c9610441ae81c7059503a60a98335066e47a435880e90e2e040426a84088597054c0f88441082210f422182cb01ae033606690c885970b2c4f3435d81f60bfc17d841516990d268938185234107c6213842503e24872168c5f50bfa11ea0f8c6a5084a0c5c7a38f4b03e21894266848d230e1e94863847d08fe139427384e90a0e14242808e2d20d20d7c3f782d11dfa0d244f689df13ea27ac4ec85c7035215c444e85c4869310947a580d7069229045238a31147e06a42a04349884a0b9a168caed13d201dc51c41f1862e03741d081f105a10b9e0c2911485a30c5c06e83a108fd0b2e6d58052838f0cc402941a582420d243ad40dd884e06942a1854b01ba48a20d2c5830afa16042bf85670c361a9421384250a5e0c5c90e85470a8a454c9129187038e4c7428382d1014611f43f6921f05960d740d282e716022be457b8787095e488c48c93010ca21d0c9aa89750d761b1c28c8aff153a18446d642e7884a461c0d28483062e33e48348f4b00060e243c38a2916562c7408a84af09a21d6c48d9301132623ac173885308c200dc03f4389884a0c5c67c9069230e3d2c7a392230ca21d0c35d87f71f3e0e2433784dd16562c7452a84ab26020b9a1c4ca5316362c9c513818d020a13449ab435d884a2a0c53487870cde488c53f86510d761d0a165c1bd128a0b2c13b42d1862e071c98e8425084e48742a387db230e454c86381a10afe29a42c08a830a0e1514912857d0fda487c3c3866f244629fc32887430d7611f20e3c425230e109c90e8545244a151c8a983170afa16042bf85670d4a071c16887ed0986487c3ed90c7034229cc5358a8314d216fc2e28787122223b428c42d1862e11fc0e3c425084e48742a3854508f20d720c3c5390632145c6b38b8e827319ac28781390a2505b633485ef0aa604e4287412b85a203760be84f7084e1cdc431838f0976198c6008c1907a211f498e815f10ae008c24185910fb618742ef85f908961524377812b19f20a943788ec30d0a2d2434683d902da071c06e91612286061c8ad41c7a1aa42ec86784f51365037603780dc82db46548bd8fe5231e45bc350898281bb1a443e983d9054a109c29985390d260e1c13a8e0704f202f41ad80dd232a47d48e7811f02d903760e381a101b9071e8bd918f22de08ac35086a681bb109c1c4838b000a1cbc0f9892d10aa071c6da80b70b86037406f881308162074662469387ae2f5c8c946919fca402c0d086910a722f5c80446919ef232dc3d68cb88b5b41647e0823520dd15260be84f70e6e12ec3318bfd0896008c4df931d08fa17342d684a30d6a0d9a248c6911811115e18983b1061d0f6632787ea86cf186c2fa8477089505f60be83d906cd101e1d0931c87b312ec3318ce9263a168c28087b086cf1cdc25d866306ce18741ec882d080e11f21ecc4bb09d611f21b3c36710890e862d1884286cf168c2d0869282fb05f4168915682fb12ec3318c0102fa33e435a83d908ae1234865906d246a0e841b38bfd089647ac0118455200211dc06b82350b16010419a8337260648ea1d0c17d08ae12ec24683a1105e4c721d0cc0102fa0f6486584bb19f241b435a92350afe15241d08cc3247647ac011833720022ecc06b8235116a212c01e814922310cce248833287b30f6425d931d08fa168c2d0848d0d2707342a182c887b312ec3318ce9263a11f43b485a3066712340e6417d82fa12ec23e873710c612ec3318693089613ac98e85a307b217cc36983331d891a4e39b84bb0cc6154c2a68543263a20bc203c4ed0d2505f625d817d26390cce31486270dd6101c654417d8976115c19980230b9a05f42c881130e6e198c60088570fb616b4225861d0bf204ac40783930d22462c86584a3247a47ac80081a1169234c48e2822b14ba31cc63a87ad07ad1cde43186f48e3f0cdc66a8ca50eb91c1e035806f20610e3e003838e8d6b12ec3258d8700a61be435a87070c521f1c31047078976014c35a864b08564c7423e932707b21d7c34a46b58976) (ReplayFast.packedGroup 6 0x487a0a3c42702fa051c2ff818b1b5604540238041006a120c2ec84730c3e05dc201883e828f062c21292271b5604540238041006a051c91187d915662a5c5a58ae509da258436d8659159a087410391e6828f062c6d58115008e0104241814702ef109431b863d0caa1934403921f0d4e08b441291e6828f062c2ff8b39107d041608a8047031600d42118427084a2ad41438b59020a2d3c276896102fa1964913921d0fb2488c3848b50820b062c0238ab5050e2d6408a8427084a068c913921d0fb2488c3848147222a107452d805716621444082806701fe28b41578742828f062c0238ab5050e2d6408a84250346489c3ef87d9084e48740208a9908f20b542808b1f160a2cc426986730ae2117c4948518822b00d4213842502fa4882023c42702fa011a03ac7d91509011e2128427243a06242fa85cd0a0200d4910818b04f2010413a8b4904e60f7403a862b0a8e16042c184a322a606f41c88177100e06b40238747222a38a40a39222808f109491382f7064e488c3ec80471456045457241ad872202f20bbc01903f60c9417184c480eb062c0c48035169209e413a82d50bea1094213921d0a0248849138041105e15941ce84ed20d209fc8e081771f3e0ffc91187d9140a01d452c4177884a10341d881771b36487c3ce81f0831310942138635243902ce0598a04829716c46544147863228dc0c48ad0824711e431a407f8d522ab2020c07f0082109c2129153243a03fc02ec71700b901062138425008201fc90e870f084a109c90e81218202017602e84b880ab07343b486d280830104213842500aa05f491240f7950a1eac54440cd81561dd202ac113008201fc02a85630c3206b202ac11300aa01fc2b082f3006a18ac9b286590d0e020e21193a880ff068c020406180ce142a02ec4d507220e54134828280ab062c02a85ff00b72ce43134055884a010409582250a5e015426190c700b6479c332928080b704ac66a8337116a21e409181a1230d015609584250dce1bb48c38665054a479c3ba819f03420b748634041862e010440d815300820c5c2a98555084614bc22a8441087a01747ff805b00aa11b494a405d862e48c48aa802901d208941264047839229ca020c153044a00d42978083062e48b483585430aaa154c8aa92310082051c023837f2656017405f844501d204844388877255622cc7a28cd52386091c8f440418106033407b8153062e154c918855522aa020c8358035219248b4112852f00821114223843d01d201fc7ff8061002e470c7a288a310e6071c091407f81ae01fc4ea404182a60c5c2a68543019a07342da8553246215548aa808320d600d424f90c9031648cc7a78f53044a14bc0a58805042202fc6ed802323d23ffc19b80d7008227544f689f10af2135c0d242118a5e00d40c58153062e15342a9855522aa052c401866308861244373414b862e198c91882250e3e47a40178ddb092203a4751862904222ba2066c153062e154c918855522aa020c8358035093e43240c59233245a3d3c7a984cd019a3ffc34e80d713aa27b40a58485096e27c40d288050be2281c19889de834b109443240cd862e008c23384b7017f330c18b40b3945600dc581408382a6109404185532435020e0418fff02a6089401a852f062e48c486485550046455405991e90cd6093c129824b01d236dc6eb918924561c0c0d08a7f1506298c337821114d20c1c75140b3866e33542109188810709440a980cd062e1554019852f246245549158083000e00641329117017e19ac0a480e91436069450c866f042209ac5134083819a48ac0a983170aaa45549188033044a108c2978083005e112413291e90ec602cc9174083819a48ac8648153062e15548aa9231006609442a182250a5e375c8c481a1010609948f48763000248ba041ca690066000c297866b1bb603a42528a63024608e443a8a0f2642020a128c153062e1554112852f08aa110c220923104a24552066c425019a486a165c7d9145503360a982250a5e155432e923122aa033422a844304a303a4126d11715d61e2c72d40cd82a6062c919855522aa48c42a182250a5e0b2c402824d23d20cdc66a88b510f20332126d1551e9e3d4c32e866d00661094017824d04a20c8c07483cd01f24cac2da91170292286c4ea81a509be15dc2fd42cba2aa197438f91e9005e03a43ae9117132621e457541f183e22d1c5808673152907c60f88a8b0cde2a4a0f8c6750ce22bfa0e4ca830e362a120d6c5f507f5068e213817c831704b403241639f6609da032c427084a01940a94161884e1094032c12b243900d60f8812b02c200d429781f102a615548aa8553246201940b0922f0f0e0694331833701d200bc8f440dd8fa20c840b1406583e2054c21180650ca21c24993406580ca00d6915803503e2054c2a980dd0b32263a06ec0350d29019691781f102a6154c06e866d0c5a1c5c01a81f11036432433181530aa648c43c38b010af2062c2da81470aaa45547a78f530d4a108c2978065264e47a4033802f1b0a03a458683e709ae06b444e84868317051c01a81f102a6154c918855522aa153406e852f039a0584917818b2456068c389806523d2376c335802f074a03a486483e7038f06848c44065806a07c40a98553246215548aa84230a5e1d943b191c3044a08d46858fff0892))))) (q (q (q (ReplayFast.packedGroup 6 0x154c91880410a5e013486491170112138c27584ef1bb647a40468e0f083e01a47ff814901be2752046c33715b6279c05680cc8113011c2139229084a486c01a8543093620bc2e9811a809b011c212804d0992486a026c047009a054a03ac6430aea052c3a140618b9a174c286404d808e108c21281012436013416480a90ff216147b081b0809b011c212921b0052040438b8d85006a126c27580be808f011c0a38161011a099c16485a300ea034427783a10b0e1094023814702c2099c2d182c90be601d4054808d01a213bc1d091150a3e040438b831f1b0a252c21180c300c202ac17884d5009a0e9c5fb929d1ffa0bfc130915319f2148c0a49221142628ac3558a26809b0bc42778089009a03ea030c14702c2011c04682670b4601d40688425059217cc054918702021c5c6c2894b084613b41d0831f0a3e445406d80d30026030404481bd05fa41a40cb8355030a4894313806081b710949119227003a00947fe82fb22a633e40a4922108e60b2a068c0cf01a20094064c0c10379030e0a3804702c2099c2d182c90be601d405481010e2e36140468423016a02ac27686bf05de046425180db011e00941f680d0816b1c5c09040ab884a0452054c029089901d62138425019202ac023814702c23bfc13385a3059217cc0808717084e109403a8b1714de2bdc2f681c507aa02a42b589f109de14ac1d08aa3063e161c1678a1f163a045c40e836f0a7e24f4109839b07560af452140758156011c0a381611dfe099c2d182c90be6040438b8d851296109406180b509de29dc53483a10b0e147c54180ed14fe10dc15881c719f2489c911922108e601d2076c4d10ad6109433785c9040e117a055c047028e058477f82670b460b242f981010e2e02342138425157a2b045308ab70bda15ac26880ed0156279427783a1063e161c50a8ac9022e0dbc29f893d1276221c3a6815508be00cc3378437158d03b62138425019305f486340c3816a02b44ef40bb87be4c72046c2c50119024638b81010971023602381610346023404887fd059102460a381610122168c98e4091811a03246758091073a02ea048c091028e33ac04680c9034610948638ffd0b1e030c06f803715ee02ac53440df941e02ac50f40c989de1f0a048cceb03461094863808d01221f0c023814702c2068c21290c719d602442038567011a3ff48c38169017633e406180df019229a401b8a0f0b120b22064c427084a06a405581a10a7e2bdc58e893b0e9a117c336866f1d862c6a061c1a3084a051c05d8cf92442011c863816902c2252c91391871e963d1c21389eb13e2277c26881a108621f7c5a48a048177011c0a381a3084a431c0b4808d1ffa05844a59227230e3d2c7a382a5084e41a406b89eb13e2277c26881a10862165c0c6882313b23e7c20e8e5e8123023421281a31ffa011c0a39187084e133427684ef091e05a483480d713d627c44ef81050ad6117c2f481a10e762412046c08d09d6051c0b08407008e05840468585059102360198047028e058421281a50122101c2b3808d162e2bec2688461120a4c04255853d014633ac53b408d808e051c0b081a50066071c203808d0db61b5c98e82c90c46252c21292270a3e161c0648505244633e43bc922108e648943ec8b590ea22d52046c1a501220b1404640918c3605da046c047028e05840198425038e461c04880c301aa06944a59227054a000c31b90c70c5e14ac67c839d011a488498e85670b2203b458d8a6f01762a8c52188590d5605ac5e940ed839a17a4213842515fe29a4269853d03422f9a061c0c319d50246212821109c207242f484a712362484475809103122bfc07680a319d607c2108c9eb13e2073626881cd0b91081e475891a83e3109427081c90bd202ac2538a69039b246c4758836834b10940238147038e05844a59227230e3d2c7a38033099a187427684ef0e72123483492210392069430584a7124202440e6856b15fe27ac07680a3015633ac53441cd966a27e40e680ec834b10940d28afb08c2241498084ab039b028c6758168834b10942f481a5094e1f7c0c6891b11d606245818243147d07262138425162e2bdc58d89f10ad61184482890d126e024407680a319d629bc0d481a10a7d071e011844c8313134441b40c98ace10948349187084e161c88a8197030a290c5258a3f00c217a426880c908c105de0a3840702c105a64fc8b17015629da0a5c3bd0c3d051e0d18479008e109c21282672439048e13281f081930324482410593fe27ac3378a0080c3292c52d875114a9011e213817d084a109c90e8105100601040c5803508462d240a380470cb2487c03086230c5615fc2c084a3029607c2030c425243e190c31e8427243a0104030856301fe0fd416a8501105e268c2768ef103e1011e023812280c318642d183fa808f108c2128427243a018402080350c4618ac2be857f0b02128c2d88047022b07c434f921e808f1094213921d0316489c08a8047008200d424186370de232a4359869b12e218fc32689ad0a22488c2c887ef1015048e2128427243a048c276882f0c69048e2128427243a041440181230dcd051e330854f0e1e15140308d8502d2015423c8ed8820b01040c58423084e109408285ff028e1bc40d1921d1672189c33087670ede15140308d8502d2015416a86fd03e2) (ReplayFast.packedGroup 6 0x55a135c6590bc909a637a844f10dd0986330829e84a7175442342518e2a066c1cc843526321b8c26d83e8849f14ec0c6424d8cb2066a123c12b048d043e84a810f21a1092e19a8bb2848f091c0cd41c7838e13f2123c247089e0e6498c82a522a625dc90f865b244a14e40f941958e7216c4261857317460b149b281950dd9091e0cd866306e2066c32c897724b5090e10c90c6847306f4106421d80da081a0cdc19b1849086e00f873e831b0cdc0c6421980de081a109c64304320aec195830c8423198c8c34207820a178a0f9c337135622cc32192bd134d010e13a804304ed036e06880db04c507c6724824083d300ac1a8850283c3041408441d7834a1cb205cc0b909fd07362638eac81734af40b040b1817219241a58341005e0afc71a80b1057102ae2528455015504c638a8130839314bc42441c7a57a05aa0e2c5b1111221840e141bb8aa61c3c0dd41bd820a22d20ddc2670592104c6778741105a33a430e802308ed06c613f818082df051c5dd81548007000c0b7411f8006047a0d5c003070906a600187b8834b000c38e41a380061222084c0030211067600181f2829b000c0a64199800618ea0cbc00307ad063e0018638831b000c2f5418b800622f20c4c0030bb9060600185da82fb000c40a41778006166a0bac0030abd05b6001855882d7000c2a84169800614b20b0c0030a4d0556001851c82a7000c26c414b800612b20a3c003093100160018004827b000c1e340858006021209cc00308c501fe2ab807e826311a407dc0fb0261048e29a87d2824322d44d5411780061e8a076c0030a5a22ac115804b01d90456001877681872634061410580060e8a07dc9bb0e2a03ea061cce1018503ee1cc81d7062103de11680cc81db08ac06640e98e16261206fc13b1d76050206dc35304ed03460b883950f4103360018c1480ff099c164835503d20fcc03f4021848e00841fb83eb0435030e94592850872339c10640c180061a2a028c64d0e12014205fc295086902ee080871706c902e638b87e0815f1c5c05740b38fba33ba057c64f030102b6387816c81571a5402987850eb102a60f08bfe811b11fc7ba89a8811302ec13a408388ba41a2032c337015d01064b086e88073000c4cd40358b66000e01c84252436019400191e9005e19ac01a80411c69000e032812d0072019400182670592040438b841319de187430d85f90072109490d84230cc64e3c373844b0046192434284768007000c01c84252436019429785530aaa48c48aa8775033e46240d090c900521324479407f88b633ba01cc427084a00e40d1921c80ef0f044f1847e8073068c01c4047876e063a01cc07f0072011c23f85a108fa000c21280910fca1b4440380830d9e1b2413c8299051e0a6c136864b20d2067455c8a35243e01dc68a89e523ce10cc0d54083808e11f47548047012210948c3803908fe16840018299053609b4834819d05ce28d203fc039008e11f43848651012a1b542128047007244548c3865100062c8436690691302061403f8a348073011c23f847d084610940448709011a4884041827505ea00e2041c047084a11f423f8089230e020c2118709011a1644252800304f202a4033864d0caa1fbc90f88071a2a479c21990c71a72454c0158175057e0b1c12040a9808e0224054851f00c102a60448709012a011c23f85a1010601d416480470b020182046c4e70dba09cc60889608113011c23e808d0dba0224139408d81060aa404480a88073011c01c808d0d561abc585408d808e0232054c047084a489c91092230fb200e4046cb110d5a2d2a044c0830552000c21292272442488c3ec8acd00ff09b4048405d896a04f201cc047156601fc55040358e2e040409c4003884a000c90d8663084e48a41528035219200a4264882901a61bbc0c58330806b000c15282770846109490d8663084e48a438b864902020e6401a8553033217bc16484130b9633bc22583930c3a0d9a01ac39924660e448c484272452109490d81010cc61c5c1b291550342028c77f84230c9200e42c88267006a153411d82a701ed00e6918838723120684212921b0cc6109c9148a7b05421bbc209852f088e03a469e400380720a94212842702fa48740808717008e461c77a90c7084611f423f87ef04e6017403084a50966164418f804d00d203540818087000602848a940038006068409b92df017101362c2804c8073109c0be8425243a020c91380471dea0a942118ffd0072022438b810104ce11f41398e4d00ba01842c285890b0e147c055922301c210dc36a86490d7248843ec80b2811300e4213817d084a0b2490e4039808e1094213817d243a3bd41688061008210947fe9187218e109c90e857f0b02151c05581bb22a610dc0d08a6913be00e452e4083808e3652030c47d08fe12cc1d0404d8afe0b22023c08309c6013402384272452109490d84230e2e040413382c9027201842fb8735093617cc2c38663264e3c5c68584510d6e48ac01181228107011c044842724520134046800d00c2126c212921b004602a422580ad0c96020a056c06108ee4ce430d890881531094331921a811b011c21392290202011c02684252436114c32e8643089a0224213922908460184287849d05124ce2044c047009a109490d84eb1e61013602384272452109490d855522aa)) (q (ReplayFast.packedGroup 6 0x4d94799435780de01ac82243559f8e1a847e440998a6e02621a5d0d50d42433a055c45d2455029e29a8cdf0156320201fc697129e08dc22e80a7007d06c603581b0867b10ac998433b801a0e7a19bd0a900da40aa147c86d25820a3a02bc70900ae30f2198c2bf1c8a140c506860704ed0c8e379865103650c86035885c862f01ac3eb41cb854a0bca0e0c45d10550626078801500bd036e0c485b6805300a425e843f0382057a02ec6350b46168402e81cb01b50c3621680ff25350c1e42b814485ff001442342f380d60bca17ec06b0b75046e036800481a7046c73c826680af015c28940c9800e1f8c06480d285e7035c6a6817682ff16740bf42f18b3a0772071c0e32381072e38b81ca81c7470c07191ae8397194428f83270f361d22071c0e3039506ce0d9812681c704d48e780e308560bc40f1867f0ca21bcc8e2916f0b3a414417991cc85f71674179c06d02450bc607190fb0d424724265916f05e218fc03384b9070e06cc073882123890bc6350916f23921bcc26591c51b6a4af4173905085d701ac27d42e780da05aa071c13505ce473c35080910c6a0e541c885a32392194443382af064e1e6c28f80e285cf0b9c09a91ce85cf078c04886350fca0b9c8b790fb0c6a164404883870eae4142173ccf91a1e125414d87b6855f0ccc03041e38d4247220e5d1c1238646bc15781e300ce0f140a5809303e6072a0f1c1e302960bac1e282e685d702a485641e38296078c173c1f32399078e38883c5029612e417386570d4a078c0d9ccf9092a343c0d9829b0fca1eda0f1c0e700d6078a173c61300de185216fc59d01dd024e0a592c10a6e1c34049418d868a0632157d1af05be0abc8e242e3868a0db2157d16f055e040421580910c6a0e1c2c890ad1ec20b8c82842afa2de18d42c88091070e04040a5888f026e44ec10d82ae85c71d5c87d42df85be009485642df831645ba02ec05d056b0ccc23e42afa0a205343df424f868a0c9c0da41d780d6081a0dec1d7184506ee11a81bc831b0c9c1874003809e000a05dcc3100ce1faa01cc235007102be00c89b680a7034c2f380ca805f361c3148052800704ac8648003015e04b40178663020206ec918402f805e081400184290e9e198c38b80bb1a1604b41279189016614bc0c6818b22d21a848b341ef8d4248b2000c017000100be1e891e8800704ac00190b1025a07bc01782af23b107be0968663020200bc0dd91d8805f04b401791b30cc602ec89e87170569000e864812d05be000c0f784290e2e3c5c8c4806f055e49bc0f0926c83df04b433181010e2e46240dd806f240a499c0ba8105255622d40f78620856b0ad4310400385be198c05d8717085245548f483370006192216fc12d005d0b760d081388167099c05982c885ab0e1c0d242cd802e1a62127c4290cc61c5c6858101049d0b0610082eb0405093e1278369065a1954420833b04c50abe2a981010e2e10a45e78413055d0ad619b800382021c5c8c487ef00050abe03385ef0e1e154c28785cb055d0ace1a5834108ea070c194839104c50ac61528287852a09ca127c1010e2e19741fe82cd0a42147c3a983cd0a350656035819484270acc1094077850e01da03ac63d00e9075620782e2835f0b7c0d740c78c7e031a0e2c067038907062fa849682c71a94073408b877e022a058c06710c102b603386c4810f07640b1402f8e2e0404216866b005e02b4058404f8cc610a40e084c910360b1401486eb019e09cc278804f010e3e42090c1210de9072e07e913e8243058c09a91d5026a058c033801117e204d40b191890e624c7c090403d829200f20b1c1350dea058c1588977020249820b1c9770dea019c00884f70562093c09a87a7224e468407e9165265e4c64152812124ce0ae492a853702c6072c9324163a6320ad4160843507321c541ab81d50656058c186876b09810b4683f8f6120250b3e22e8dcf02ed072e18c8517171e248c9608869255622c40be81ca85471bfc15142cb820a1af2163c06d20d50af629a853722bd0aee035906a849f04d48c486f502020ac437a8135049d0ae60338a2e849f0ae44bc8067002201bc6c98891049e081c93342b992f2019c008806f02ee21cc15c81a10d06364c9298b1324ad0ae6033868317e5048601d812085631bd40338bee837b06f466a42af872620b2153c3870b22065a150c7cf0b9e1e7a098c65902610a7e14681c281e703cc04d4271817a09c2135c3991b990986037897a826b0dc409a419581ae117411a8eed02e904d61308195026a45ca0cac37104c2065421586f512ee019c5f491a284c309848b78261033625dc32c918c84d308ac6814025882e0094261881f1de9098627b813484a3199c453424d85421ba2123c7bf03e74b0497685350e5504d61348195215a04d41268195238a0654215819b089e0e6498c913b054a14dc0d081f308b20cd41234135849a06543368715026a1bd2126c195215a06548e2806f032a05dc43986f500ce03f461291c12276199c0d08b132399091e38a91cd1b2609840338dc2826b04d42344195825a065412689772469065612882470c1209ac0ca428f918e256a123c247051e0a7c126842b033625dc31e8d9324850a7e423833725ce2f82147c29f051e08642279158853f0a3c2ea8847089e457c32d819a851f113c84c427f9202) (q (ReplayFast.packedGroup 6 0x190c12641bd84ae3f620ddc039003204241e2802903360014095824b037500a601482db028e052c01a928b250a22dc96081bd00da43d48c88761230d006600c829304621fac03380b104e607ec0ea81d8821300e40f78001013e052c08285a9058e2e5201cc00102120a4c3f582730c9e400491b923d054a48d435080388213000491b923d20da04240a6918a83d707ac01a42b1800248a2104c28b0412070a143c329017a09dc1928329017a0e544eb81c284af401c7fe8fb72011092e15e87728477188c2c3861f07fd08d62ce918884030c9474241f38c9e0c9412d820083cb0d0c0da41bda0de2f4483a408385e20b9a000c003010600048c340e18516095c1074001825a020c0708017000206f20ecc325038506f68ca91912312024431a841b070e16440d2918e81c3020c08087171fca0ce48c6845d01c246441b4832d066a085c118823b03e6259a070c083232a1c5c0ec87192312024431a8231070e164407081bd034a02548c78295050e1b5c9ce4083825a0cdc0018083020210b40f28017252a005c8349227218e066408482e483cb020c19b8003067202aa0a7c2e9098902ae8348ffd244e487c0a688b50212354c1589220810704b40a7833701060004839911f059248ba041c339029e040438b80832236447c7ec823506d20cb422e8335042e08c45d9823b03ca22b2041c0ab066e040438b8003040a41cc7e085ad20de020c196824b042e22b4118823b03cb22bc4138f9a829f04b41998017029e448c88b80910c6a106c1c38591034a44720a7c101085a0ccc00b9295066e066c38c833d0e2e07940a682c9006a259491581ef052a194c10b814f1bc22f3c11286f10cf248c219ec1010e2e193c1c682ab06520c9442f81c286670ce419b871703ca02ac88b80910c6a169c11883870b22448c0d28333223907968358371067902ae0f282c901563ffa19ec71720d641dc048863504620e1c2c881a520e20cce10b8333050d020e0418fc086731c5c2168cd28593024431a83870ed9079603682e70e4221ac29781e484970cdc080907320de092c1b441e5830a0b2413385150b2204440f281a8866f006408081fb052609cc4068333864a02f20ddd225243e454c0dd8ffc83c348840f09226859f490c8af9225046a0b3a028c65900a10c5e261802e85e321ac95742e5a442106c90d42db804a07ba153c06b00de039c350904c85434654350918e823311f408c84ed0dd907be0f7923284df41dc350907084ab469c35091a483ff0a2c0ff82e504dd07ee0578293111218fc32781fb1b1e09cc187837304aa3c1a130c261231108be665885684470b448704221825648a20cdc357033640920cad06b032a3ffa109c4a50df507ce3c28f9a83e30a843ea41eb862e0cda020c0bd008209ca0eecd870c061cf20e7c02510de4a520e4c0bd0dd900a60018028831300740c4418d8e0a06320c3c3f9005504ce161829910cd04c63508161135a034e31a80910b221ea204ec09d2159029e497892d12b502768e1809d01a600ac0538131085e475476a80e28263029c0158133085e038c32681308267029c0158133085e038c76a91db23b214d40a1918882a7078c0e74133814e1c1421780d30056038c326879317f64624099806f0cc207743e981c92279029e053802b235d029e05381352385048e00f8c18814f029c0698153238a472c330871108d212e41c391cf2392048c0d24153814e10bc01591c3004e038a053c02b085e470c07180d3014e47148e691cf02a60cfc8b740a78366016c15281cf094a078c11291cd01a600ac0c380a725ce082c8d741e3897e1be432581790b72162c2d58333149207aa0c3d1b520a601ac0c341cfa63a2f1401741878df2192c32c8b7102ed034e09680d282a7078c8e7405b9b0e1cf425f805a81a700ac001842d0e2e034c071866d0cb219248e786a10ee1034e38b802b000610b4071866d0cb2192402881532616473c8e18771239618d404887d91a85031619c80c480570ce4069802b018a4712069c339005642b401580d3030e45dc0f4913f0f6601bc17891e4830f474c09591d881a713dc069802b030e07a489e41878056034c8c4806f0f6604cc1174123a2de16748e740d381a61ecc29a81ce81a700ac04ec12b238100fe2e8817680570ce404e803f005503163d9803f807e1ecc33287fb0e2e040400182bf01a61bdc06282c881a7000c133856f01a5031620980c4821f18d41538090818b172c16d85ae807f199405a803f10490276096802a807f0afc13b8b09018a0d0418281c303e20cf2015c02b245200ac864833906be00ac3d9809f231201bc091923080570d7c01590cb067248ec15f81e904ee455c1c3918b0a76065c037809c80570d7c01f802b0672434a015c535030e19940f9909901fa00ac1a8822304421c2c112810e83e714d4049834b1b221dcc8128005033701b485241878336084c227865f212a434484c8187219900fe19c803f06bd020e041906e839f0f0c3b99195232600140f98357021236448c7403f8cca10ac06282bf03d2391458481cf057a09e401f8f1d0ee60f0c45590f51002464201fc773078600147f2803f23190d8e2978362814f240c4ca80a686bf0d7c1e890c686bf0f4490e833907a21ecc912922706be07a48a9435f8a72050c8c3421383360e64109931886bb) (ReplayFast.packedGroup 6 0x90a0a1c1a70002198c33086592486487c8e38087248a463491a8535245603640a190cc837b069c00086630cb2199407141bb87220e5443341b78986156a0d3c1a70cc619948f341a78cca45ec0db81a70cc219948f980d904a642ea0dbc66523d106ae0688ba2834f19948f54195a4121a8490740d9858a2e8c06c8025098615cc0db801d101105fe35091f482e71ebc393411984e61bb4177811881b3009477a84c30ae60b1446d85e5003a1f2c37680cf0d7e036208bc2d5097102061cf80670101033628a8397240502ce82e82fd217d02b605690a300d6410a056c06d063901fe38880870cc2000403f84f7019a0f1403380b30e7207141a2818d061e06cc32b837d06f21dfc3bd87f110ae1b6434f857f094202b423740b3800219841e2871100ce12e41c880b3070e021c08b80010cc20f14388806709720e44059819b0c2905b60cd8206822f052c44781170316409c86e817f212d045e8238199214d033603f8117243619843889189010e053c0a58169022a062c96089cf0199058e2d88172819b48cc7ff90c924563c8c06687930c1d053e043814789ee445c04f80ef245d045e08b9188823b05449929117013e053a08bc2c7006901fe330871100fe0f140338117023a1ce40e28345061e0df43bf87f100aa487208ec1170e220f1403384b90722198400080b303d6000433083c50e22019c25c839101660e1c31a8591006a0c842b690270352429a08bc3c500ce1c440438661028e4a2c08b8739038a0d14187837d0efe1fc42978055045d045e1e2871100ce12e41c88661000202cc0cd803480ab151402a40b391b60b14261811d015101fe90d80b300fe05b4914407f8e2219842348001022a01fc30a40b38e22198423480012312021c0a38169022a18540c592851156169403f806d02d222ac0a3928b0e2219842349229085a205c0598223038a14bc1a2879509aa10e4187877b08aa0c5434f8bdb0db6357a03fd18900da41f47e18261085a01fc40b816311b60b145d1801d252a02c41d9811682e7236c5d18297092505b640b824f0389053e0c28a50827b049c0d68d0e82471e546cc411d9b0e0a8c37541179a4a0492084c67b100103ee11c8969035503de11c87910355012e116804b01ed03360a380cd25164a14112927d183a0a9422a88a481c3045c2ca8238818f03fc10d40bf856e073205bc259065d02062d3871301023082057c017024502ae155801704e609d474484c50405029e28b828e811b0dfc0fe40838c9e10ac66886f9018d020698e808d0751014e0128017008f10ac18681ce800f402c10d91608003000405f80068073423c04191ac800f00041cc8231000e195419681a707e24c6400483e303fe18c479c400780021c541188399000e00a40338311064a07d413840298e2a192400880fa800f0e6438a823103e21b8498c4001840a00043858655065a00a404a8231000e0a5410b820f04b60a0a003c32d0caa1c2c00380a700123ce410186810325001e196870b0072001c0048369034e02043b58361008e3e6a003c32d0caa1c2c79c8007040500a6000832d0052038402982950796083c7d381a704b6124a029c001065a00a41c680e10caa02bc1fe80a7001208c479c81f3044a070c1ca83f1066a0f941f1823900a60982053c0e1065a19543858369034e0e541c881c318661e6402383608053000401c802881030cb40d383690caa1c2c42080470c3e188c3de4039865a1c2c10b8655002e0aac10082030522064c0e1823b072a0d3c391402980021c2c32a862100020cb438582170caa02bc014922b2192065490d4029865a195438582c5174608c413983950516064c0e1838106ee3ce40048368800f0b041c081928003001c14a81e70ca60b34000827304ea0a94012801903fa089410588b50336041200cc653064a053c6f040018002001c01482b103ce098404f80188053001c14a88da8033445c053922e800f001c00b80290c7e019c25c8231003209b405e8325128d00660038017005219040008067252a0064058863f0972020405b4019813e07bc91485a9172a062c00c4029800e08040e582310179006686880ef2129001e00082050072006408480070c7e019c014819b006a0014082892d116a02ac0fc81f7061e230c13940ab8696006413780670c7e12e4058864f183204ac01880ab037a02dc15282b704260bca05bc64f04e609041458edf0df502ae11884b1056e0202014c0190212001c32780670c7e08c401c802901020b5c0b98325061d02060338273039607d41714007803204240558bd7027a00e40008009000e08c4215811d004a066c01a800502da09bc1a5892d264204ac66881bd01ae020415280bd05e602dc1a184a5033e0c1a040c16d10a209cc13b8279060a0204241847f0b220f7c3aa87d2823b006408480ab17ae04f401c8009000e075411882db028e4a1408e82a505ae49f4192825b066a0c2c1368d9a823b09cc13b8395024a122c08e87a481570064084813d007206ec1e281130052066c002892d025606f416788470156461a0eac19b000a04ac12581e0827b08c409e81f3017a072e118820904e504f601c8019021208c40dd80fd0f8230640cd8233005a00d40028279051609bc1a5892d096206f409e848308fa11fc2528edf039608c42588277072a070c192834302ae)))) (q (q (ReplayFast.packedGroup 6 0x9c038800b00731f340488635016a0e4401c862b096601840e984ef09da01a406e860102b231040e440398c6a040c02683a0801703e4000805b00e201f4095800b0d4202742158029024201dc1c3898100f600e4843925d04aa05343ab81850bc616443da87af0212030c98e8279055209cc3728c688073000403e809d0016016c350807101f200e42f182070332216a01cc00100fa0274095800b00b61a8403880f9024201ec2158029018600e45e780e70af60a9c0cc83190a2e071c4c38172807303ec18c85170072036c8cd82eb209503ee93a91ab211a0bec92f40c38e321c2c2bd809480f71a84215912d0e0e43dc06d8207225e3c7417040778002048407c805b00e201f4095800b0d420274215802904ea09dc13c82a51f66345403b880d00f603ec892903d225a44bc0358f1d013243bc5bf812909720c2c17091310c7e0cd429a80c3124a13e207dc00b005209d4038805b000209dc03b807b04f201f404e86a1054a3454090842b01f6042203dc2770b2201ec3c64109a10e0954938814d1e3a22a4400927281f704ac14e857b078a025438582f924ea0bfc92f407181f201c4013842b0d82002c350805b22b6043c8c740558c6a0e8408080550f2e0d1441e4071804e016c000802900e203e421580270d82016c00586a101f61a84095922081f7456c032924881f3000403e800b0d42016c8674071824210ac360812b179e1c4403381c5031a0d1432b879504be1dfc3bd885711060744306405b804e002c000807d0052016c1918001013a10ac038812101d205b491a9241219a446c28b80db231901c6191807080b7016c34480f904ee3934067405b80b603e412f815281f30b0c3258867053202fc13a40718f9a0abc3158103009b1c5c05a8101009a0c7c034402780161a84802800100fa027401385e3064601c2053c64b04ea0e440de4027804e002c350800100fa029c39c85b101f203ec084901d0c6a0e8439c85b101f204247e9842b0e2e040477f8cd1063e3fb40e2810f1fc2048e2a38343027d04265338bbc81f70c8c80f40a7804e000403e809d040a029c80d8fd11f8a1c5c0488635020201ac1c3859101f63fac0d483b8814f009c800800b0d4210ac0148717012218d478b83870b220d547f681a91fbd01c60828fcf00d63f02013c027000201f4095800b0d4202740388fd3201e407c2f185d71fd901c6000807d004e0c8c04e80711fa23eec7e5877d0bc501c6000807d004e0c8c04e80711f7a075c7f54071804e000403e809d00de081c80140279fb2000403e8fcf00e213dc090800b0d4210ac78e80a7004e4012053c12b02d64af412b407180d601c437c864b16423f02038c00b0d424012005c029201601c4000807d013a00a400582072489002e0958029244e01c40a1800100fa0274014800b014e211c4e79244814f00a4928400b800201f401490d500020f14038814300fa0274014842b00de0a9c8d486c1139e002c89b4071828613dc090802902c6056c091800100fa027428b831902fa21b496080a702222e3c4ad85bd0bc2167c4a0893f113222843528071075e0644393827d021105f6000807d013a048c18c85171152261c0be8d1710021c9c39286a3044a089c1d68785119205e4038828482c7048c0a1800100fa02740b5810510d6232c0b18517063205f43938111114226e41e44163828600a427b812102b710ac78e924e828700a491e81430246000403e802908561c5c048863502020e1c2c881a902c6056c78b834b021e001c83b416380020274103806f21a9056e872908b021e031c8b5414380524652032c53b00c9048e014912280e301c427b807d025600a40919227069603448b04123825600a491380290286048c91e4143805209ba091c029249601f404e80290246039418a81b10695048e03e8029069600a403582ff24a103460358098819f1cf41f0812310cd01f603e802500fa032621580bb074e3d8400ec01d01b20b142b984c30f9a03240678da90356056c157407d817601f416280d10286055c81d4143805240647e186a11a1e4052068c07d1fb601f401480d1110244a2068c07d17460e541628187005203440919189221243f410e91268247192c0a186f904be048c5e7407d8176058c0ab906b174646240b188db04f20e1c162801d030a01b40ba8139109e067c03e80d50195058e0ea86a1030e00a47f98fef202a013c5d182c51a1e40341c383951f8646240368757040e08d480990110c96069a0abcba3072a0b1400e8163002a0a24078881906860564323805f06f2055a0eac0292465056e1a1815a8177040403380111746048463c408188560cec05d80808233304c08c412d800204d2014c12d0dea04840338028839b192c40b85730b460c5a0decead1bbe10ea0d3c81702870774313873c824304849148121034e050c00091c5010e48f40de92370d4205ba0dec121034e050c00091c501b2432c19181d720d904863308121246204843309193034e00048e6814301b208648694121834e198c0de8121039700048e08087244d04860de81a70002072c09091ce839714d40de8143034e07340439232837b050c0d38643037a08b40e5853503aa4624791892512464a14955820d19aa0cd413f915483ab072c29a8143034e06f40e6c9cf0ee5072e33181a7028606f490d821101b2) (q (ReplayFast.packedGroup 6 0x7c02987eb052a46245559147240e416c46d82e700da061485e888d033a06843dd817a808b010400f800915564422020c187003e47a201ec041030e0104004831b073200f2020c04100a6007c8a380052212052400486170796416c8c4826b05ce061418a80488083014c00f9147000a44240a480092366185c82d918905ce0614435810b021a0c64066403d88ea226c730884c803f00f400f80050d7a462408f806b00f900f60028041003f000400f800121fa000401e809d000a00cc01291c2807b00f40028041801200cc03e80250646066a01ec05322aa0014115807901461af44258e5b007a137c46d827900e201041e782d3055a234c02280eb00f705348c44079800a1af48c4811f219101ae036906b00120a6c46d90c880a702240028079000202741158053231201ac864806f01c101e603580ff085a0024002803311b64a6c14a829b003501ae014807900d6014c8ff800900a6462403c808d000201ea046c06d149e23bc83e4079800a014c8c4811301120004046809d045601e488b90c902ca01bc44880f7245d0236044800100a6462400480050066236c5d1829b076a006c08e929c811307a402991e880f701f48ea4071975e0012035c0710011014e029800906860132029c00500660094004832300d60274029819b00f9014e00480fd00f6014c3e682af00b3151c0b34053800a00cc0128009064601ac01380ad02ea4aac04e805904f2077c4a7822523da00240f18053178a4c7202cc06b089e00240028033004a0c8c13982b701ea0484013809d085603a40538529050209948f6823700b22e2a03ec2cb000901ee60c806b0012001401980778646006a035c0050066009400483cb0ca60c0c14a827304ea0b0c034806b199a0222035c13b028a018c66d406980120a54329800500660bdc0fe8373017e3c1a031c37b011900fe8f3803f23d5016e0cc906880b342ec06b905880a7002432586f90b724efc0f1858b056901061348004807f0bfc8f940098052009c004817f23dd0026004803f025601043509220808300fc004812b039500fe0208009000a00cc012803f0d7a000409a85d7069501060048001026a0a8201fc0010012007e0028033004a0272004c02903dd00160148009000a07ba006c405003e03f41a18159028239d409d400980820b3403e809d000a009c0208009007e42f4029905b00b2451c4e4801f001a06ec0ac834305da0e5410f400d84ee016c0064059800a009c014918900de06840c0831500b2098c10a81a3221101660138005070e04e40c2910880a700240138005217a00a48c4806f008200fc90381270536343c09e838700b6451c99481a10776065c0c091ff0b221ed418a826718f636ac0da403fa17a09e41398275054a0e1c0dd918900b601bc8a381a102ee04e442a818300d220cc06a905b002a025a004c005000201f4004803f04ea09e413b82a5024e013404e80291a2a4384934907f00d604140c088b5062a49f4131833524c208f411a9265053a449a01fc05304e60a941c3804d081a0024000807d013a0104002918900b6018c00a809b01aa00fc8b28219213500fe0009189013a00fc68f88b500b24324034c06f185900fe870806f034200fa031c2610002027410390e120fe45941a482dc80b7007c07e81590686037a029c38704f20a6c000807d000a09848c4804d00120274014805321c249a483f8181062a449c1a481a9027208d40d0926103ca4592029c00100fa00141308207013901360dd800c80130104014864b001200340268299076e3ab2026c0bd0099003613a813304ed0026325800100fa0104014840d0d12097c02681790f320e0c1be8377037a0a6c136830b0012003478f404d819e09da020c0051ffd009e0c3800b9c8a002c18d87328017061c72282bf04ee09243328c1307dd0016002800b002f300c0c3400b800a002c014801700a601040ca8027018e0132013c0290016005c0208195000a014c00a842b0226073c44b80910c6a0e1c2c88197004d0106014800b002e13dc06c8897008201bc013404da2a21a848a54041802e00a4005812b00ee00140298015085602640509142804f4614350917e802f0c8c002c04d004e002c8f58017009a002c020805b000a01f409591e72176034482c4041809a002c7f84005809a002c8a1801700b601f4005804d0256479c056800505fe1dcc8f9852f078a02c40528783037d005e026800b23de00a4005804d004e036444b86a120ce01ac907812b00ee005c04e81b101320bfc18a915101ca486200bc029001601340138053018612cc2528017025601dc090807b08aa018c32a80b7012a02ac020838d04ba1ca434d40638016009c026802900a604ac03b80c3094a01ec06c84b3020612fc0318287096604841c6804104e606b413a404185221ccc020406388aa005c1ad825900c601a400f815d06f60dd42ae87c905020e347428edf0602149467b81af1b9101ee06c807a818711f498e85cd094618740af407b815a1b7a03bd1fd0d4247e2026c029030e11d45558e45057e013413b861d097e09241ae40719556061a02dc0170835014e0148ff50d423fea026c1870cca391415f82770492046459c8733048a189a00cc1fd041e0062013c6350b2202441c3800b018a009c01c8fe31f7e06a47eb402780a601f2005c00100fa) (ReplayFast.packedGroup 6 0x9c0368008804f000c01c800b0002474438b802700ce4032013c0390016009c8c44039807200fc38b800b0002000c02580190042002c00f89cf00d2466201cc091070e18d42c8800b025a000400180190042010401c832300d2467c8ce81a5233501060058001007e006401080030016005c0348fe6807f002c0008003013a002c000801923a100c600d803100b900de02f800a804f00f40348020802f00ac005c009004e002c00b83f904c1009e00591e8804b0104400401981920092005c073006e18fc0058075004e0dc48fa80190c6a024400e80b10b220e1c17a803d00e216c400990bb00c247c4025851f06560d1a00ec039003a011a017c057005e0e82005c02700ea002c3f5842b007e011203ac027004a42ec004806f22f500de013807300fa004c00c802f23e247bc039802706e204c48fa402f902e188c1b887090a3e00bc04a8bbf006e268403a407d80fa009c8bd407d804e00d40a6905880c300d40d2888f229604dc8bf40138f9a0e7403040118022004a002c0110009001e008800680af004402b407780220b42038c0110435019e008807c80bb004460c403f80222e5a01ec01102ad00de008850e803300fc013801900ce00fc013801900e2036419180b28033009c00c86510de60174022402f80221c2428f87490b02143a00cc077102e004401b8027073e47c400c8085007a0c5400f88ab1002077c03b81b3005e1f3438b8091009a06d404a834301020ee44a2826d036e00e2017c011006e009c1cf801f1156006404281df044a00441cf87cd03c600ba042c003013a0734071403784f201dc01b8081802209d413983f50fca1b5c3654077804e192c0d980a9008900660148073052a09d41398653016a0062039c03f004e47aa01fc027007e45ea035c0030441012e2158c10808f011c06c400d8022003201dc07312390046035803b01fa040405d804b00221634034909c8097012c0358087007603f405d913700d2427a008c03b03da00ec483804b00220c2413a82790e1601ac05d859d053a0212025c04b000201ae01d87e701fa450a025c0bb013900ee05d804b0076040404690ca80cf04ac8fb404b807604048c5403b80761c2c008c10100ce0044025405f8116463201dc08f00be4644035803b249901ae047800100be472c043924f232201dc034922321a20944044405f80be43d401491230b3a0204035912080bf023c03380110a2e2f3c000805f00a614e495e9193239a36d40439250811f1f9c8f8910522f60404140806300be167429c853723ea47cc15c91e6807700ec01a408580d24342040c01100ce2f3a01fd1e9007e023485d40778a6e1674042400b801604ac00091e70ca647bc32a91f100ee26b4047808101a647d2047c64f025600048f3803525da47b403b92bd0caa47c403391eb0086450c0578ff108ba34bc252931d0b22256c882406d80da41e2046c06f0011012e0908648800b0014025407f800a01fa045c00502dd02260028146810b001405c4083800a030203ec00501d901e6002833e80ef001441d4071800a1efa035c0050c0901a6002818a80c70014077405f800a15a2029c00502c1003600686c2809302441c883950c6a1c5c07e842b0d861ce42d880250742070c77f831f0245010e0028092807f13dc06c4033800a091a00fc00502d1005600282de80270054009800d8c821fac006400f800a1852006c00f00920034019803f003e03c402981250022191c1a981710621007e215918900862824214842d003e10ac16c8151037229f402f84290856458a02fc4290856068486b4043866a010c1528070808709dc726827307b60a7a01fc0330c8e00441898457002a0e5401f4033809200cc0318327000a02742159189029e01aa019c415009210ac8c4842d001e00443238429002a00cc1878311066a0dd41b9837700d2017c04e801f02a2010c13982a500d601dc0388bc680ef2b5c54881db155101c60028d0880d710b42158a4f0011010e0028429003e0d6c206842b231210b432386410536023c0458193090214a42e08043149e18549294043800a10b4294842b02a2027c56b8a2516862c9420c8106801b00443238043001a0d0c031830e80870044323806b06260c441a6804280d700541ca8391007f00fc0e14049885601248f4406980d20dd41b9818880d30f6c00a8d7903860ecc487406386f60de40c44053801e0f8c1f280ca809319043228839030d0116056800880834aac0028154806b00140a5402b800a0452010d0c9006a008401590d10e2e04042168f170c6a164408b90ce806b00d486a403f851a03ca015c0510043001402090bb009209ec015831b036a00840228359219a3f3c0e08363007d012602090bb056600aa022c003218d010600290cd000205bc04e403fa1a60014866845d03821f1429790991dfe04ba01ec005010900de38b8094806b432401a833b066100d6080801f073e42f200fc001010e0272004c035000b00f401b8187003e0024002803302560094191804100ce04041e280ad007d010601e8053025600140198037030e00940188c1900ee002201fc01f007d00de01e801f00a6002400280330ca60f2c14a8aab04ea09cc0958025078a013403482b7064a018c1b48781036a020c14085290ac214942388bab1b4200dc5f1403d808a00240208653007a))) (q (ReplayFast.packedGroup 4 0x41ca007c00f003e22ac01a92c110da0c640128d1700c6145c7db8b8f0452164c04181110a621e3c9d0803a8043004c014801d214a0056001800b00d2432c86a801521a1007600f8013003242542ea90f48027000c06c80130016000400b91c28027006400e800b002600f48c482c7001d00760098ffe803701fc04e4019803200d402d90c70026486a00cc01b007a00647fe401b8016431c03491868033002c00080172381004e06c80038016000401c800300320272001c0390f9a002c000801306460134157801d0036000c02e834300b1004e01c8017001600040108049003a04b4805800b007200840248001003a005c00f89cf0e2e004c8038053135a034c80240218072002c00080190042009c00f85d500721f34001873901220e441ca85b103860154005800100320084013913300ca464a009c03900ae1644005800101220e1c0258013003a3f147ee81a91fd5004e048839506461ce400985b1005e147c19586328007002c0008019040a000c00e80308073002c00091c3222e00e401a80270b76009413c88db231201bc0104005803e22ac00240398016462401c8717007e019c80b403f8072009c01a85d7029a008401e90828073002c38b801f11560014033803500a200e40108069231100e6216807b00ed009e00180392312) (q (ReplayFast.packedGroup 3 0x7c00280030256013c00590c92462063c8aa400780160004001804f013a04ac016802b001243247ff8011057500160358003800e00148c48003003200a491980792461001e00580010026006a002c0070856000c385800b0002004c04e8019182200dc019807f00d2434a001c003000e1c2c005800100260274914842b1822001491a4007801600a40008013013a006401a801d002a0094010800d0116066400b8007245e010c8ae4007806a4b04005800f047e001a012c0030052004c00e801523150036089800b00520064009801d002a000404e80350116005c0108199001a003c003d233000e41da006d007001a) (ReplayFast.packedGroup 1 0xc002800b000204ac0278711013a019c7ff80030256462400f811b004600448354005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40447 : (runProg 6 (evenMask 217) (s40447,get4 s40447 0) p40447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h69 h74 h77 h85 h89 h98 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40447 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3210,(R (R Z6841 u34 34) u98 98),(R u1 Z13 1)⟩,⟨(R Z933 u81 81),Z4039,(R Z7607 u37 37),(R Z933 u81 81)⟩,⟨(R u32 Z1642 32),Z5066,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z5954,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3434,(R Z7011 u37 37),(R Z270 u2 2)⟩,⟨(R Z1116 u21 21),Z4241,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5229,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2663,Z6120,Z2663,Z2663⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3649,(R Z7212 u74 74),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1290 89),Z4579,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2110,Z5408,Z2110,Z2110⟩,⟨Z2878,(R Z6332 u77 77),Z2878,Z2878⟩⟩,⟨⟨(R Z644 u9 9),Z3832,(R Z7420 u77 77),(R Z644 u9 9)⟩,⟨(R u96 Z1457 96),Z4774,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),Z5733,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3050,Z6600,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u112 (R u96 Z3300 96) 112),Z6887,(R u65 Z117 65)⟩,⟨(R Z986 u81 81),Z4093,(R (R Z7736 u34 34) u98 98),(R Z986 u81 81)⟩,⟨(R u96 Z1658 96),Z5103,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R Z5998 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z299,Z3488,(R Z7068 u77 77),Z299⟩,⟨Z1140,Z4335,Z1140,Z1140⟩,⟨(R Z1975 u98 98),Z5266,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u49 Z2686 49),(R Z6170 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3688,(R (R (R Z7255 u34 34) u74 74) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1331 u25 25),Z4649,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2168,Z5508,Z2168,Z2168⟩,⟨Z2965,Z6376,Z2965,Z2965⟩⟩,⟨⟨Z735,Z3863,(R (R Z7462 u37 37) u77 77),Z735⟩,⟨(R u32 Z1522 32),Z4862,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z5768,Z2326,Z2326⟩,⟨Z3101,Z6656,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3337,(R Z6932 u77 77),(R (R Z165 u2 2) u3 3)⟩,⟨Z1015,Z4155,(R (R Z7756 u34 34) u98 98),Z1015⟩,⟨Z1799,Z5145,Z1799,Z1799⟩,⟨(R u113 Z2509 113),(R Z6036 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z333,Z3515,Z7102,Z333⟩,⟨(R u85 Z1188 85),Z4399,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2018,Z5306,Z2018,Z2018⟩,⟨Z2777,(R Z6230 u74 74),Z2777,Z2777⟩⟩,⟨⟨Z562,Z3741,Z7319,Z562⟩,⟨(R u89 Z1388 89),Z4701,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2212,Z5603,Z2212,Z2212⟩,⟨Z2992,Z6444,Z2992,Z2992⟩⟩,⟨⟨Z775,Z3881,(R (R Z7522 u34 34) u98 98),Z775⟩,⟨(R u96 Z1560 96),Z4918,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z5816,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3135,(R (R Z6721 u34 34) u98 98),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z189,Z3394,Z6966,Z189⟩,⟨Z1036,Z4199,(R Z7797 u37 37),Z1036⟩,⟨(R Z1840 u34 34),Z5185,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6076,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z365,Z3577,(R Z7146 u37 37),Z365⟩,⟨(R u32 Z1221 32),Z4501,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z5370,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2831 119),Z6282,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z613 u74 74),Z3794,(R (R Z7361 u34 34) u98 98),(R Z613 u74 74)⟩,⟨(R u32 Z1419 32),Z4735,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2239,Z5693,Z2239,Z2239⟩,⟨Z3028,(R (R Z6552 u34 34) u98 98),Z3028,Z3028⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z3987,Z7564,(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1602 96),Z5028,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z5864,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3167,Z6774,Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3233 u55 55),(R (R Z6846 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R Z958 u51 51),Z4049,Z7613,(R Z958 u51 51)⟩,⟨(R u96 Z1646 96),Z5070,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z5962 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z286,Z3443,Z7022,Z286⟩,⟨Z1121,Z4251,Z1121,Z1121⟩,⟨(R Z1948 u37 37),Z5247,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2669,Z6136,Z2669,Z2669⟩⟩,⟨⟨Z478,Z3656,(R (R Z7219 u37 37) u74 74),Z478⟩,⟨(R u89 Z1299 89),Z4605,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2122,Z5413,Z2122,Z2122⟩,⟨(R u113 Z2927 113),(R Z6346 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z678,Z3849,(R (R (R (R Z7445 u34 34) u37 37) u77 77) u98 98),Z678⟩,⟨Z1476,Z4788,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z5743,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3055,(R Z6608 u37 37),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R Z6893 u37 37),(R u65 Z127 65)⟩,⟨Z991,Z4111,(R (R (R Z7741 u34 34) u37 37) u98 98),Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5116,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2480 112),Z6008,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3495,(R Z7075 u77 77),Z308⟩,⟨(R (R Z1170 u21 21) u55 55),Z4352,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z1999 u37 37),Z5274,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2748,(R Z6178 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z542,Z3703,(R (R Z7267 u37 37) u74 74),Z542⟩,⟨(R u89 Z1338 89),Z4661,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5540,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z2976,Z6396,Z2976,Z2976⟩⟩,⟨⟨Z739,Z3868,(R Z7478 u77 77),Z739⟩,⟨(R u32 Z1532 32),Z4878,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,Z5777,Z2342,Z2342⟩,⟨Z3107,Z6672,Z3107,Z3107⟩⟩⟩,⟨⟨⟨Z177,Z3352,(R Z6939 u77 77),Z177⟩,⟨Z1019,Z4165,(R (R Z7761 u34 34) u98 98),Z1019⟩,⟨Z1811,Z5152,Z1811,Z1811⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6044 u77 77),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z346,Z3534,(R (R (R Z7129 u34 34) u37 37) u98 98),Z346⟩,⟨(R u119 Z1193 119),Z4411,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2022 119),Z5330,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2781 u117 117),Z6238,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z567,Z3760,Z7325,Z567⟩,⟨Z1395,Z4713,Z1395,Z1395⟩,⟨Z2223,Z5636,Z2223,Z2223⟩,⟨Z2996,(R (R Z6534 u34 34) u98 98),Z2996,Z2996⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3885,(R (R Z7526 u34 34) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1574 32),Z4930,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z5839,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3144,Z6730,Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z193,Z3412,(R (R Z6992 u34 34) u98 98),Z193⟩,⟨Z1040,Z4215,(R Z7807 u37 37),Z1040⟩,⟨Z1852,Z5192,Z1852,Z1852⟩,⟨(R u113 Z2616 113),Z6094,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z375,Z3613,(R Z7175 u74 74),Z375⟩,⟨(R u96 Z1236 96),Z4511,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z5377,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6294 u77 77),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z620,Z3806,(R Z7376 u37 37),Z620⟩,⟨(R u32 Z1426 32),Z4750,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z5697,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3032,(R (R Z6564 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z921,Z4007,(R (R (R Z7589 u34 34) u37 37) u98 98),Z921⟩,⟨(R u96 Z1606 96),Z5053,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),Z5868,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3180,(R (R Z6785 u37 37) u77 77),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u119 Z3248 119),(R Z6856 u37 37),(R u65 Z32 65)⟩,⟨Z967,Z4059,Z7618,Z967⟩,⟨(R u96 Z1650 96),Z5078,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R Z5970 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z290,Z3452,(R Z7039 u74 74),Z290⟩,⟨(R u85 Z1126 85),Z4296,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1958,Z5258,Z1958,Z1958⟩,⟨Z2673,Z6146,Z2673,Z2673⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3674,(R Z7224 u74 74),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z4615,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2134,Z5417,Z2134,Z2134⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6351,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z695,Z3855,(R (R (R Z7450 u34 34) u77 77) u98 98),Z695⟩,⟨(R u89 (R u85 Z1497 85) 89),Z4803,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2295,Z5747,Z2295,Z2295⟩,⟨Z3078,(R Z6624 u37 37),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z139,Z3323,(R (R Z6902 u74 74) u77 77),Z139⟩,⟨Z996,Z4123,(R (R (R Z7746 u34 34) u37 37) u98 98),Z996⟩,⟨Z1770,Z5137,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z6020,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z315,Z3501,(R Z7087 u37 37),Z315⟩,⟨(R (R Z1174 u21 21) u55 55),Z4361,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z2004,Z5292,Z2004,Z2004⟩,⟨(R Z2756 u50 50),(R (R (R Z6196 u34 34) u74 74) u98 98),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z547,Z3710,(R Z7285 u74 74),Z547⟩,⟨Z1351,Z4671,Z1351,Z1351⟩,⟨Z2191,Z5548,Z2191,Z2191⟩,⟨Z2984,(R Z6418 u37 37),Z2984,Z2984⟩⟩,⟨⟨Z745,Z3873,Z7492,Z745⟩,⟨(R u96 Z1546 96),Z4900,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),Z5785,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3114,Z6686,Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z181,Z3375,(R (R Z6949 u34 34) u98 98),Z181⟩,⟨Z1024,Z4172,(R (R Z7768 u34 34) u98 98),Z1024⟩,⟨Z1815,Z5163,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z6050,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3540,(R (R Z7134 u34 34) u98 98),(R Z350 u69 69)⟩,⟨(R u32 Z1206 32),Z4443,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5353,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2785 u117 117),(R (R Z6254 u34 34) u98 98),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z586,Z3764,Z7331,Z586⟩,⟨(R u89 Z1400 89),Z4720,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2228,Z5658,Z2228,Z2228⟩,⟨Z3005,(R (R (R Z6538 u34 34) u37 37) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3954,(R Z7531 u37 37),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1578 32),Z4992,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z5854,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3155 u117 117),Z6742,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z247,Z3422,(R (R Z6996 u34 34) u98 98),Z247⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4225,Z7818,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1867 u98 98),Z5205,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2646,(R Z6104 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z380,Z3617,(R (R Z7188 u74 74) u77 77),Z380⟩,⟨(R u96 Z1244 96),Z4533,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5389,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,(R (R (R Z6312 u34 34) u77 77) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z628,Z3814,(R (R Z7403 u37 37) u77 77),Z628⟩,⟨(R u96 Z1440 96),Z4757,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z5706,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3038,Z6576,Z3038,Z3038⟩⟩,⟨⟨Z925,Z4019,(R (R Z7594 u34 34) u98 98),Z925⟩,⟨(R u32 Z1628 32),Z5058,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z5872,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3189,(R (R Z6808 u34 34) u98 98),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u48 (R u32 Z3274 32) 48),(R Z6862 u37 37),(R u65 Z67 65)⟩,⟨Z980,Z4075,Z7632,Z980⟩,⟨(R u96 Z1654 96),Z5092,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R (R Z5990 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3458,(R (R Z7058 u34 34) u98 98),(R Z295 u69 69)⟩,⟨(R u85 Z1130 85),Z4311,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1970,Z5262,Z1970,Z1970⟩,⟨Z2677,Z6162,Z2677,Z2677⟩⟩,⟨⟨Z522,Z3682,(R (R (R Z7250 u34 34) u74 74) u98 98),Z522⟩,⟨Z1327,Z4629,Z1327,Z1327⟩,⟨(R Z2157 u34 34),Z5459,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2946,Z6366,Z2946,Z2946⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z3859,(R Z7455 u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z4854,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2308,Z5760,Z2308,Z2308⟩,⟨Z3093,Z6632,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z160,Z3328,(R Z6908 u74 74),Z160⟩,⟨Z1010,Z4147,(R (R Z7751 u34 34) u98 98),Z1010⟩,⟨(R (R Z1789 u3 3) u51 51),Z5141,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2501 49),Z6028,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3508,Z7094,(R Z322 u3 3)⟩,⟨(R u119 Z1181 119),Z4387,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2010,Z5302,Z2010,Z2010⟩,⟨Z2773,(R Z6212 u74 74),Z2773,Z2773⟩⟩,⟨⟨Z558,Z3719,Z7307,Z558⟩,⟨(R Z1381 u25 25),Z4685,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2205,Z5583,Z2205,Z2205⟩,⟨Z2988,Z6428,Z2988,Z2988⟩⟩,⟨⟨(R Z771 u77 77),Z3877,Z7496,(R Z771 u77 77)⟩,⟨(R u96 Z1556 96),Z4905,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),Z5800,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3121,Z6712,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z185,Z3386,(R (R Z6961 u34 34) u98 98),Z185⟩,⟨Z1029,Z4183,(R Z7775 u37 37),Z1029⟩,⟨Z1825,Z5176,Z1825,Z1825⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6066,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z356,Z3566,Z7138,Z356⟩,⟨(R u32 Z1215 32),Z4461,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5362,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2821 119),Z6268,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z599,Z3771,(R (R Z7356 u34 34) u98 98),Z599⟩,⟨Z1411,Z4731,Z1411,Z1411⟩,⟨Z2235,Z5671,Z2235,Z2235⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6544 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z3979,(R Z7544 u37 37),Z883⟩,⟨(R u32 Z1582 32),Z5014,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z5859,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3163,(R (R (R Z6754 u34 34) u74 74) u98 98),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z263,Z3428,(R Z7001 u37 37),Z263⟩,⟨Z1095,Z4233,Z1095,Z1095⟩,⟨Z1899,Z5217,Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6112 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3642,(R Z7202 u74 74),Z404⟩,⟨(R u89 Z1283 89),Z4563,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R Z2105 u9 9),Z5403,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u119 Z2867 119),(R (R Z6320 u37 37) u77 77),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z638,Z3828,(R Z7410 u77 77),Z638⟩,⟨(R u96 Z1450 96),Z4767,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z5713,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3046,Z6584,Z3046,Z3046⟩⟩,⟨⟨Z929,Z4027,Z7600,Z929⟩,⟨(R u32 Z1633 32),Z5062,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),Z5883,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3205,Z6816,Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3211,(R (R Z6842 u34 34) u98 98),(R u1 Z14 1)⟩,⟨(R Z934 u81 81),Z4041,(R Z7609 u37 37),(R Z934 u81 81)⟩,⟨(R u96 Z1643 96),Z5067,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z5956,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3436,(R Z7013 u37 37),(R Z272 u2 2)⟩,⟨(R Z1117 u21 21),Z4243,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1924,Z5230,Z1924,Z1924⟩,⟨Z2664,(R (R Z6130 u34 34) u98 98),Z2664,Z2664⟩⟩,⟨⟨Z471,Z3651,(R Z7214 u74 74),Z471⟩,⟨(R u89 Z1292 89),Z4583,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2113,Z5409,Z2113,Z2113⟩,⟨Z2892,(R Z6338 u77 77),Z2892,Z2892⟩⟩,⟨⟨Z671,Z3842,(R Z7421 u77 77),Z671⟩,⟨(R u96 Z1458 96),Z4776,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z5738,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3051,(R Z6602 u37 37),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u112 (R u96 Z3306 96) 112),Z6888,(R u65 Z118 65)⟩,⟨(R Z988 u81 81),Z4101,(R (R Z7738 u34 34) u98 98),(R Z988 u81 81)⟩,⟨Z1659,Z5104,Z1659,Z1659⟩,⟨(R u112 Z2477 112),(R Z6000 u37 37),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z300,Z3489,(R Z7069 u77 77),Z300⟩,⟨Z1147,Z4339,Z1147,Z1147⟩,⟨(R Z1976 u98 98),Z5267,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),(R Z6172 u74 74),(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3697,(R (R (R Z7256 u34 34) u74 74) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨Z1333,Z4653,Z1333,Z1333⟩,⟨(R Z2183 u98 98),Z5526,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6380,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z736,Z3864,(R Z7468 u77 77),Z736⟩,⟨(R u32 Z1523 32),Z4863,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z5774,Z2332,Z2332⟩,⟨Z3103,Z6664,Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z173,Z3339,(R Z6933 u77 77),Z173⟩,⟨Z1016,Z4159,(R (R Z7757 u34 34) u98 98),Z1016⟩,⟨Z1800,Z5146,Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6038,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z3528,Z7105,Z334⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4401,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2019 119),Z5309,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2778,(R Z6232 u74 74),Z2778,Z2778⟩⟩,⟨⟨Z563,Z3756,(R (R Z7322 u34 34) u98 98),Z563⟩,⟨(R u89 Z1389 89),Z4704,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2217,Z5611,Z2217,Z2217⟩,⟨Z2993,Z6446,Z2993,Z2993⟩⟩,⟨⟨Z777,Z3882,(R (R (R Z7523 u34 34) u37 37) u98 98),Z777⟩,⟨(R u96 Z1561 96),Z4921,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z5832,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3138,(R Z6723 u37 37),Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z190,Z3395,Z6968,Z190⟩,⟨Z1037,Z4207,(R Z7803 u37 37),Z1037⟩,⟨(R Z1844 u34 34),Z5186,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6080,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z366,Z3579,Z7156,Z366⟩,⟨(R u96 Z1229 96),Z4505,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5374,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2832 119),Z6288,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z614 u74 74),Z3797,(R Z7362 u37 37),(R Z614 u74 74)⟩,⟨(R u32 Z1420 32),Z4740,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2240,Z5694,Z2240,Z2240⟩,⟨Z3029,(R (R Z6558 u34 34) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z3993,Z7565,(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1603 96),Z5036,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z5865,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3175,(R Z6780 u77 77),Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3234,(R (R Z6847 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4051,Z7615,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1647 96),Z5071,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R Z5964 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z287,Z3445,Z7026,Z287⟩,⟨(R u85 Z1122 85),Z4275,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1950 u34 34),Z5252,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2670,(R Z6138 u37 37),Z2670,Z2670⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3658,(R Z7220 u74 74),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z4607,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2125,Z5414,Z2125,Z2125⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6348 u77 77),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z679,Z3850,(R (R (R Z7446 u34 34) u77 77) u98 98),Z679⟩,⟨Z1482,Z4792,Z1482,Z1482⟩,⟨(R u112 Z2285 112),Z5744,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3056,(R Z6612 u37 37),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,Z6894,(R u65 Z128 65)⟩,⟨Z992,Z4115,(R (R (R Z7742 u34 34) u37 37) u98 98),Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),Z6010,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3496,Z7082,Z309⟩,⟨(R (R Z1171 u21 21) u55 55),Z4353,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R (R Z2000 u37 37) u55 55),Z5280,(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨Z2749,(R Z6182 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z544,Z3704,(R (R Z7271 u37 37) u74 74),Z544⟩,⟨(R u89 Z1340 89),Z4663,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2187 u74 74) u98 98),Z5541,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z2978,(R (R Z6410 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z740,Z3869,(R Z7480 u77 77),Z740⟩,⟨(R u32 Z1533 32),Z4883,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),Z5778,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3108,Z6678,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z178,Z3357,(R Z6941 u77 77),Z178⟩,⟨Z1021,Z4167,(R (R Z7762 u34 34) u98 98),Z1021⟩,⟨Z1812,Z5156,Z1812,Z1812⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3536,(R (R Z7130 u34 34) u98 98),(R Z347 u69 69)⟩,⟨(R u119 Z1194 119),Z4413,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2025,Z5336,Z2025,Z2025⟩,⟨(R Z2782 u117 117),Z6240,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z574,Z3761,Z7327,Z574⟩,⟨(R u89 Z1397 89),Z4715,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2224,Z5643,Z2224,Z2224⟩,⟨Z2997,(R (R Z6535 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3886,(R (R Z7528 u34 34) u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1575 32),Z4932,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z5840,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3147,(R Z6733 u77 77),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3417,(R (R (R Z6993 u34 34) u37 37) u98 98),(R u1 Z195 1)⟩,⟨Z1041,Z4219,(R Z7809 u37 37),Z1041⟩,⟨Z1854,Z5197,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6098,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z377,Z3614,(R (R (R Z7178 u34 34) u74 74) u98 98),Z377⟩,⟨(R u96 Z1238 96),Z4512,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z5379,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z6298 u77 77),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z621,Z3809,Z7387,Z621⟩,⟨(R u32 Z1430 32),Z4751,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z5700,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3034,(R (R Z6566 u34 34) u98 98),Z3034,Z3034⟩⟩,⟨⟨Z922,Z4011,(R (R Z7590 u34 34) u98 98),Z922⟩,⟨(R u96 Z1607 96),Z5055,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),Z5869,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3181,(R Z6787 u77 77),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u119 Z3254 119),(R Z6857 u37 37),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z968,Z4063,Z7624,Z968⟩,⟨(R u96 Z1651 96),Z5083,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),Z5974,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z292,Z3454,(R Z7040 u74 74),Z292⟩,⟨(R u85 Z1127 85),Z4299,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1959,Z5259,Z1959,Z1959⟩,⟨Z2674,Z6148,Z2674,Z2674⟩⟩,⟨⟨Z512,Z3675,(R Z7226 u74 74),Z512⟩,⟨(R u89 (R Z1306 u81 81) 89),Z4620,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2135,Z5436,Z2135,Z2135⟩,⟨(R u113 Z2936 113),Z6352,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z697,Z3856,(R (R (R Z7451 u34 34) u77 77) u98 98),Z697⟩,⟨(R u85 Z1501 85),Z4816,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2301,Z5749,Z2301,Z2301⟩,⟨Z3080,(R Z6626 u37 37),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z141,Z3325,(R Z6903 u74 74),Z141⟩,⟨Z997,Z4124,(R (R (R Z7747 u34 34) u37 37) u98 98),Z997⟩,⟨(R Z1786 u51 51),Z5138,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2485 112),Z6022,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z316,Z3503,Z7088,Z316⟩,⟨(R u85 Z1175 85),Z4363,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u119 Z2006 119),Z5293,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2757 u50 50),(R Z6198 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z548,Z3712,(R (R (R Z7297 u34 34) u77 77) u98 98),Z548⟩,⟨(R Z1359 u74 74),Z4673,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2193,Z5574,Z2193,Z2193⟩,⟨Z2985,(R Z6420 u37 37),Z2985,Z2985⟩⟩,⟨⟨Z746,Z3874,(R Z7493 u37 37),Z746⟩,⟨(R u96 Z1547 96),Z4902,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),Z5786,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3115,Z6688,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z182,Z3378,Z6952,Z182⟩,⟨Z1025,Z4175,(R Z7769 u37 37),Z1025⟩,⟨Z1817,Z5164,Z1817,Z1817⟩,⟨(R u113 Z2555 113),Z6051,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3542,(R (R Z7135 u34 34) u98 98),(R Z352 u69 69)⟩,⟨(R u32 Z1209 32),Z4445,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z5357,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2818 119),Z6260,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z588,Z3765,(R (R Z7353 u34 34) u98 98),Z588⟩,⟨(R u89 Z1401 89),Z4721,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2229,Z5661,Z2229,Z2229⟩,⟨Z3006,(R (R (R Z6539 u34 34) u37 37) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3973,Z7537,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1579 32),Z5001,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z5855,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3156 u117 117),Z6743,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z255,Z3424,(R (R Z6998 u34 34) u98 98),Z255⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4227,Z7824,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1868 u98 98),Z5206,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2647,Z6106,Z2647,Z2647⟩⟩,⟨⟨Z391,Z3618,(R (R Z7189 u74 74) u77 77),Z391⟩,⟨(R u96 Z1245 96),Z4535,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5393,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2864 u55 55),(R Z6314 u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z632,Z3823,(R Z7404 u77 77),Z632⟩,⟨(R u96 Z1444 96),Z4758,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z5707,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3041,Z6578,Z3041,Z3041⟩⟩,⟨⟨Z926,Z4021,(R (R Z7595 u34 34) u98 98),Z926⟩,⟨(R u32 Z1629 32),Z5059,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z5874,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3191,(R Z6810 u37 37),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),(R u48 (R u32 Z3280 32) 48),Z6863,(R (R Z87 u74 74) u98 98)⟩,⟨(R Z983 u81 81),Z4083,(R (R (R Z7733 u34 34) u37 37) u98 98),(R Z983 u81 81)⟩,⟨(R u96 Z1655 96),Z5097,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R Z5992 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3460,(R Z7060 u37 37),(R Z296 u69 69)⟩,⟨(R u85 Z1131 85),Z4317,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1971 u98 98),Z5263,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2678,Z6164,Z2678,Z2678⟩⟩,⟨⟨Z531,Z3683,(R (R (R Z7251 u34 34) u74 74) u98 98),Z531⟩,⟨(R Z1328 u25 25),Z4635,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2159,Z5464,Z2159,Z2159⟩,⟨Z2958,Z6368,Z2958,Z2958⟩⟩,⟨⟨(R Z721 u77 77),Z3860,(R Z7456 u77 77),(R Z721 u77 77)⟩,⟨Z1519,Z4859,Z1519,Z1519⟩,⟨Z2311,Z5762,Z2311,Z2311⟩,⟨Z3094,Z6636,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z161,Z3331,(R (R Z6909 u37 37) u74 74),Z161⟩,⟨Z1011,Z4148,(R (R Z7752 u34 34) u98 98),Z1011⟩,⟨(R (R Z1791 u3 3) u51 51),Z5142,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6030,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z3510,(R (R Z7097 u34 34) u98 98),(R Z323 u3 3)⟩,⟨(R u85 Z1185 85),Z4389,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2015 119),Z5303,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2774,(R Z6216 u74 74),Z2774,Z2774⟩⟩,⟨⟨Z559,Z3721,(R (R Z7310 u34 34) u98 98),Z559⟩,⟨(R Z1382 u25 25),Z4689,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2209,Z5585,Z2209,Z2209⟩,⟨Z2989,Z6432,Z2989,Z2989⟩⟩,⟨⟨(R Z772 u77 77),Z3878,Z7498,(R Z772 u77 77)⟩,⟨(R u96 Z1557 96),Z4910,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),Z5801,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3125,Z6713,Z3125,Z3125⟩⟩⟩,⟨⟨⟨Z186,Z3388,(R Z6963 u37 37),Z186⟩,⟨Z1030,Z4187,Z7776,Z1030⟩,⟨Z1827,Z5178,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6068,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z3572,Z7143,Z357⟩,⟨(R u32 Z1216 32),Z4483,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z5363,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2822 119),Z6272,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z600,Z3773,(R (R Z7357 u34 34) u98 98),Z600⟩,⟨Z1413,Z4732,Z1413,Z1413⟩,⟨Z2236,Z5679,Z2236,Z2236⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6546 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z894,Z3980,(R Z7545 u37 37),Z894⟩,⟨(R u96 Z1599 96),Z5015,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z5861,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3164,(R (R Z6756 u37 37) u74 74),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z267,Z3430,Z7004,Z267⟩,⟨Z1112,Z4235,Z1112,Z1112⟩,⟨(R Z1919 u69 69),Z5221,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6114,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z3644,(R (R (R Z7205 u34 34) u74 74) u98 98),Z405⟩,⟨(R u89 Z1284 89),Z4567,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5404,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u119 Z2869 119),(R Z6322 u77 77),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z639 u9 9),Z3829,(R (R (R Z7413 u34 34) u77 77) u98 98),(R Z639 u9 9)⟩,⟨(R u96 Z1451 96),Z4768,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z5714,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3047,Z6592,Z3047,Z3047⟩⟩,⟨⟨(R Z930 u81 81),Z4029,Z7603,(R Z930 u81 81)⟩,⟨(R u32 Z1636 32),Z5063,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R Z5887 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3206,Z6817,Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3223,(R (R Z6843 u34 34) u98 98),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z936,Z4043,(R Z7610 u37 37),Z936⟩,⟨(R u96 Z1644 96),Z5068,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z5958,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z284,Z3437,(R Z7014 u37 37),Z284⟩,⟨(R Z1119 u21 21),Z4247,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1944,Z5236,Z1944,Z1944⟩,⟨Z2666,(R (R Z6132 u34 34) u98 98),Z2666,Z2666⟩⟩,⟨⟨Z472,Z3652,(R (R (R Z7217 u34 34) u74 74) u98 98),Z472⟩,⟨(R u89 Z1293 89),Z4587,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2115,Z5410,Z2115,Z2115⟩,⟨(R u113 Z2921 113),(R Z6342 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z676,Z3847,(R Z7422 u77 77),Z676⟩,⟨Z1463,Z4778,Z1463,Z1463⟩,⟨(R u112 Z2279 112),Z5741,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3052,(R Z6604 u37 37),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u112 (R u96 Z3309 96) 112),(R (R Z6891 u34 34) u98 98),(R u65 Z125 65)⟩,⟨Z989,Z4104,(R (R Z7739 u34 34) u98 98),Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5110,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2478 112),Z6002,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z302,Z3491,(R (R (R Z7072 u34 34) u77 77) u98 98),Z302⟩,⟨Z1148,Z4341,Z1148,Z1148⟩,⟨Z1977,Z5269,Z1977,Z1977⟩,⟨Z2734,(R (R Z6174 u74 74) u77 77),Z2734,Z2734⟩⟩,⟨⟨Z539,Z3699,(R Z7260 u74 74),Z539⟩,⟨(R u89 Z1335 89),Z4656,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5529,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6384,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z737,Z3865,(R Z7469 u77 77),Z737⟩,⟨(R u32 Z1530 32),Z4865,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,Z5775,Z2335,Z2335⟩,⟨Z3104,Z6666,Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z174,Z3341,(R (R (R Z6936 u34 34) u77 77) u98 98),Z174⟩,⟨Z1017,Z4161,(R (R Z7758 u34 34) u98 98),Z1017⟩,⟨Z1808,Z5147,Z1808,Z1808⟩,⟨(R u113 Z2513 113),Z6040,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z336,Z3531,Z7106,Z336⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4403,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2020 119),Z5311,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2779,(R Z6234 u77 77),Z2779,Z2779⟩⟩,⟨⟨Z564,Z3758,Z7323,Z564⟩,⟨(R u89 Z1390 89),Z4705,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2218,Z5616,Z2218,Z2218⟩,⟨Z2994,Z6448,Z2994,Z2994⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3883,(R (R Z7524 u34 34) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1572,Z4926,Z1572,Z1572⟩,⟨(R u48 Z2362 48),Z5834,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3141,Z6725,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z191,Z3397,Z6969,Z191⟩,⟨Z1038,Z4211,(R Z7805 u37 37),Z1038⟩,⟨Z1850,Z5189,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6084,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z372,Z3589,Z7162,Z372⟩,⟨(R u96 Z1232 96),Z4507,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z5375,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2833 119),Z6290,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z616,Z3799,(R Z7371 u37 37),Z616⟩,⟨(R u32 Z1424 32),Z4741,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2241,Z5695,Z2241,Z2241⟩,⟨Z3030,(R (R Z6560 u34 34) u98 98),Z3030,Z3030⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z3995,Z7566,(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1604 96),Z5042,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z5866,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3176,(R (R (R Z6783 u34 34) u77 77) u98 98),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u55 55),(R Z6848 u37 37),(R u65 Z25 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4053,Z7616,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1648 96),Z5072,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),Z5966,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z288,Z3446,Z7028,Z288⟩,⟨(R u85 Z1124 85),Z4285,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1953,Z5253,Z1953,Z1953⟩,⟨Z2671,Z6142,Z2671,Z2671⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3660,(R Z7221 u74 74),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4611,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2131,Z5415,Z2131,Z2131⟩,⟨(R u113 Z2930 113),Z6349,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z680,Z3852,(R (R (R Z7447 u34 34) u77 77) u98 98),Z680⟩,⟨(R (R Z1487 u21 21) u25 25),Z4794,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2286 112),Z5745,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3075,(R Z6620 u37 37),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,Z6896,(R u65 Z129 65)⟩,⟨Z993,Z4119,(R (R (R Z7743 u34 34) u37 37) u98 98),Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5127,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z6012,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3498,(R (R Z7085 u34 34) u98 98),Z310⟩,⟨(R (R Z1172 u21 21) u55 55),Z4355,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2002 u55 55),Z5284,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2750,(R Z6184 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z545,Z3706,(R Z7273 u74 74),Z545⟩,⟨(R u89 Z1342 89),Z4665,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5543,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z2979,(R (R Z6412 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨Z742,Z3870,(R Z7481 u77 77),Z742⟩,⟨(R u32 Z1534 32),Z4889,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),Z5779,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3109,Z6680,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z179,Z3359,(R Z6945 u77 77),Z179⟩,⟨Z1022,Z4169,(R (R Z7766 u34 34) u98 98),Z1022⟩,⟨Z1813,Z5158,Z1813,Z1813⟩,⟨(R u113 Z2550 113),Z6048,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3538,(R (R Z7131 u34 34) u98 98),(R Z348 u69 69)⟩,⟨Z1201,Z4415,Z1201,Z1201⟩,⟨Z2030,Z5337,Z2030,Z2030⟩,⟨(R Z2783 u117 117),Z6242,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z579,Z3762,Z7329,Z579⟩,⟨(R u89 Z1398 89),Z4717,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2226,Z5649,Z2226,Z2226⟩,⟨Z2998,(R (R Z6536 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3902,(R (R Z7529 u34 34) u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1576 32),Z4947,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z5849,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3152 u117 117),Z6734,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3418,(R (R Z6994 u34 34) u98 98),(R u1 Z199 1)⟩,⟨(R u85 Z1070 85),Z4221,(R Z7810 u37 37),(R u85 Z1070 85)⟩,⟨(R Z1865 u98 98),Z5198,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2628,Z6100,Z2628,Z2628⟩⟩,⟨⟨Z378,Z3615,(R Z7182 u74 74),Z378⟩,⟨(R u96 Z1241 96),Z4519,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z5380,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6300 u77 77),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z622,Z3810,(R Z7398 u77 77),Z622⟩,⟨(R u32 Z1431 32),Z4752,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z5702,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3035,(R Z6570 u37 37),Z3035,Z3035⟩⟩,⟨⟨Z923,Z4015,(R (R Z7591 u34 34) u98 98),Z923⟩,⟨(R u96 Z1608 96),Z5056,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),Z5870,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3182,(R Z6788 u77 77),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3260,(R Z6858 u37 37),(R u65 Z62 65)⟩,⟨Z969,Z4067,Z7625,Z969⟩,⟨(R u96 Z1652 96),Z5087,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2468 48),Z5978,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z293,Z3455,(R (R (R Z7043 u34 34) u74 74) u98 98),Z293⟩,⟨(R u85 Z1128 85),Z4303,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1960,Z5260,Z1960,Z1960⟩,⟨Z2675,Z6150,Z2675,Z2675⟩⟩,⟨⟨Z518,Z3677,(R (R (R Z7248 u34 34) u74 74) u98 98),Z518⟩,⟨Z1307,Z4621,Z1307,Z1307⟩,⟨Z2136,Z5448,Z2136,Z2136⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z6362 u34 34) u98 98),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z3857,(R (R (R Z7452 u34 34) u77 77) u98 98),(R (R Z718 u74 74) u77 77)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z4839,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2302,Z5750,Z2302,Z2302⟩,⟨Z3087,(R Z6628 u37 37),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z158,Z3326,(R Z6904 u74 74),Z158⟩,⟨Z999,Z4135,(R (R Z7748 u34 34) u98 98),Z999⟩,⟨(R Z1787 u3 3),Z5139,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2487 112),Z6024,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3505,Z7092,Z320⟩,⟨(R u85 Z1177 85),Z4367,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2007,Z5298,Z2007,Z2007⟩,⟨Z2771,(R (R Z6202 u37 37) u74 74),Z2771,Z2771⟩⟩,⟨⟨Z551,Z3715,(R Z7300 u77 77),Z551⟩,⟨Z1360,Z4679,Z1360,Z1360⟩,⟨Z2203,Z5576,Z2203,Z2203⟩,⟨Z2986,Z6422,Z2986,Z2986⟩⟩,⟨⟨Z749,Z3875,Z7494,Z749⟩,⟨(R u96 Z1548 96),Z4903,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,Z5787,Z2348,Z2348⟩,⟨Z3119,Z6704,Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z183,Z3384,Z6954,Z183⟩,⟨Z1027,Z4179,(R Z7770 u37 37),Z1027⟩,⟨Z1818,Z5167,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z6062 u34 34) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3543,(R (R Z7136 u34 34) u98 98),Z353⟩,⟨(R u32 Z1210 32),Z4449,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5359,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2819 119),(R Z6262 u37 37),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z590,Z3767,(R (R (R Z7354 u34 34) u37 37) u98 98),Z590⟩,⟨(R u89 Z1402 89),Z4723,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2230,Z5668,Z2230,Z2230⟩,⟨Z3009,(R (R (R Z6540 u34 34) u37 37) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3975,(R Z7539 u37 37),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1580 32),Z5002,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z5856,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3157 u117 117),(R Z6750 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z261,Z3425,(R (R Z6999 u34 34) u98 98),Z261⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4229,Z7846,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1869,Z5207,Z1869,Z1869⟩,⟨Z2648,Z6108,Z2648,Z2648⟩⟩,⟨⟨Z400,Z3619,(R (R (R (R Z7192 u34 34) u74 74) u77 77) u98 98),Z400⟩,⟨(R u96 Z1247 96),Z4536,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z5394,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2865 u55 55),(R Z6316 u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z633,Z3826,(R Z7406 u77 77),Z633⟩,⟨(R u96 Z1445 96),Z4760,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z5711,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3044,Z6580,Z3044,Z3044⟩⟩,⟨⟨Z927,Z4023,(R (R Z7596 u34 34) u98 98),Z927⟩,⟨(R u32 Z1631 32),Z5060,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2428 112),Z5875,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3201,Z6813,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R u48 (R u32 Z3283 32) 48),Z6864,(R u65 Z115 65)⟩,⟨(R Z984 u81 81),Z4087,(R (R Z7734 u34 34) u98 98),(R Z984 u81 81)⟩,⟨(R u96 Z1656 96),Z5100,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),Z5994,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3462,Z7061,(R Z297 u69 69)⟩,⟨Z1133,Z4331,Z1133,Z1133⟩,⟨(R Z1972 u98 98),Z5264,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2679,Z6166,Z2679,Z2679⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3684,(R (R (R Z7252 u34 34) u74 74) u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1329 u25 25),Z4639,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2162 u34 34),Z5480,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2959,(R Z6370 u37 37),Z2959,Z2959⟩⟩,⟨⟨(R Z723 u74 74),Z3861,(R Z7458 u77 77),(R Z723 u74 74)⟩,⟨(R u32 Z1520 32),Z4860,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z5764,Z2314,Z2314⟩,⟨Z3099,Z6648,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3333,(R Z6912 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨Z1012,Z4149,(R (R Z7753 u34 34) u98 98),Z1012⟩,⟨Z1796,Z5143,Z1796,Z1796⟩,⟨(R u113 Z2506 113),Z6032,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3512,(R Z7099 u37 37),(R Z326 u3 3)⟩,⟨(R u85 Z1186 85),Z4391,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2016,Z5304,Z2016,Z2016⟩,⟨Z2775,(R Z6224 u74 74),Z2775,Z2775⟩⟩,⟨⟨Z560,Z3724,(R Z7312 u37 37),Z560⟩,⟨(R Z1383 u25 25),Z4693,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2210,Z5586,Z2210,Z2210⟩,⟨Z2990,Z6440,Z2990,Z2990⟩⟩,⟨⟨(R Z773 u77 77),Z3879,Z7499,(R Z773 u77 77)⟩,⟨(R u96 Z1558 96),Z4911,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),Z5813,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3130 u57 57),(R Z6716 u77 77),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨Z187,Z3392,Z6964,Z187⟩,⟨Z1031,Z4191,Z7777,Z1031⟩,⟨Z1828,Z5183,Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R Z6070 u37 37),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z3574,Z7144,Z359⟩,⟨(R u32 Z1218 32),Z4485,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z5368,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2823 119),Z6274,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z611,Z3774,(R (R Z7359 u34 34) u98 98),Z611⟩,⟨(R u32 Z1414 32),Z4733,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,Z5687,Z2237,Z2237⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6548 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z905 u50 50),Z3981,Z7550,(R Z905 u50 50)⟩,⟨(R u96 Z1600 96),Z5016,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z5862,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3165,(R Z6758 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3432,(R Z7009 u37 37),(R Z268 u2 2)⟩,⟨Z1113,Z4236,Z1113,Z1113⟩,⟨(R (R Z1920 u69 69) u117 117),Z5224,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6118,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3645,(R (R Z7207 u37 37) u74 74),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1286 89),Z4569,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5405,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u119 Z2872 119),(R Z6324 u77 77),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z640 u9 9),Z3830,(R (R Z7415 u37 37) u77 77),(R Z640 u9 9)⟩,⟨(R u96 Z1452 96),Z4771,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z5720,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3048,Z6596,Z3048,Z3048⟩⟩,⟨⟨(R Z931 u81 81),Z4031,Z7604,(R Z931 u81 81)⟩,⟨(R u32 Z1638 32),Z5064,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),Z5943,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3207,(R (R Z6839 u34 34) u98 98),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3232 u55 55),(R (R Z6845 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z941,Z4047,(R Z7611 u37 37),Z941⟩,⟨(R u96 Z1645 96),Z5069,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z5960,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z285,Z3439,Z7017,Z285⟩,⟨(R Z1120 u21 21),Z4249,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R (R Z1945 u34 34) u37 37),Z5242,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨Z2667,Z6134,Z2667,Z2667⟩⟩,⟨⟨Z475,Z3654,(R Z7218 u74 74),Z475⟩,⟨(R u89 Z1296 89),Z4601,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2121,Z5411,Z2121,Z2121⟩,⟨(R u113 Z2924 113),(R Z6344 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z677,Z3848,(R (R (R Z7444 u34 34) u77 77) u98 98),Z677⟩,⟨Z1466,Z4779,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z5742,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3054,(R Z6606 u37 37),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 (R u96 Z3310 96) 112),Z6892,(R u65 Z126 65)⟩,⟨Z990,Z4107,(R (R Z7740 u34 34) u98 98),Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2479 112),Z6006,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z304,Z3493,(R Z7073 u77 77),Z304⟩,⟨(R Z1169 u21 21),Z4349,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1998 u37 37) u55 55),Z5272,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2743,(R (R Z6176 u74 74) u77 77),Z2743,Z2743⟩⟩,⟨⟨Z541,Z3701,(R (R Z7266 u37 37) u74 74),Z541⟩,⟨(R u89 Z1337 89),Z4659,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2185 u74 74),Z5537,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6390,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z3866,(R Z7473 u77 77),Z738⟩,⟨(R u32 Z1531 32),Z4875,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z5776,Z2338,Z2338⟩,⟨Z3105,Z6668,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z175,Z3351,(R Z6937 u77 77),Z175⟩,⟨Z1018,Z4163,(R (R Z7760 u34 34) u98 98),Z1018⟩,⟨Z1809,Z5148,Z1809,Z1809⟩,⟨(R u113 Z2518 113),(R Z6042 u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z345,Z3533,(R (R Z7128 u34 34) u98 98),Z345⟩,⟨(R u119 Z1192 119),Z4407,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2021,Z5312,Z2021,Z2021⟩,⟨Z2780,(R Z6236 u77 77),Z2780,Z2780⟩⟩,⟨⟨Z565,Z3759,(R Z7324 u37 37),Z565⟩,⟨Z1394,Z4711,Z1394,Z1394⟩,⟨Z2219,Z5624,Z2219,Z2219⟩,⟨Z2995,(R (R Z6533 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3884,(R (R Z7525 u34 34) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1573 32),Z4927,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z5837,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3143,Z6726,Z3143,Z3143⟩⟩⟩,⟨⟨⟨Z192,Z3399,Z6970,Z192⟩,⟨Z1039,Z4212,(R Z7806 u37 37),Z1039⟩,⟨Z1851,Z5191,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6090,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z374,Z3591,(R Z7174 u74 74),Z374⟩,⟨(R u96 Z1235 96),Z4509,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z5376,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6292,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z617 u74 74),Z3800,(R Z7372 u37 37),(R Z617 u74 74)⟩,⟨(R u32 Z1425 32),Z4746,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z5696,Z2242,Z2242⟩,⟨Z3031,(R (R Z6562 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z920,Z4003,(R (R Z7588 u34 34) u98 98),Z920⟩,⟨(R u96 Z1605 96),Z5046,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z5867,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3179,(R Z6784 u77 77),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3236 u55 55),Z6851,(R u65 Z27 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4055,Z7617,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),Z5077,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z5968,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z289,Z3447,Z7029,Z289⟩,⟨(R u85 Z1125 85),Z4293,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1954,Z5257,Z1954,Z1954⟩,⟨Z2672,Z6144,Z2672,Z2672⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3672,(R Z7222 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z4613,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2133,Z5416,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6350,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z694,Z3854,(R (R (R Z7448 u34 34) u77 77) u98 98),Z694⟩,⟨(R (R Z1488 u21 21) u25 25),Z4796,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2287 112),Z5746,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3077,(R Z6622 u37 37),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,(R Z6901 u74 74),(R u65 Z130 65)⟩,⟨Z995,Z4121,(R (R (R Z7745 u34 34) u37 37) u98 98),Z995⟩,⟨Z1765,Z5133,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z6018,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z314,Z3500,Z7086,Z314⟩,⟨(R Z1173 u55 55),Z4357,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z2003 u37 37) u55 55),Z5287,(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,⟨Z2754,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2754,Z2754⟩⟩,⟨⟨Z546,Z3708,(R Z7278 u74 74),Z546⟩,⟨Z1348,Z4669,Z1348,Z1348⟩,⟨Z2189,Z5547,Z2189,Z2189⟩,⟨Z2982,Z6416,Z2982,Z2982⟩⟩,⟨⟨Z743,Z3871,(R (R Z7491 u34 34) u98 98),Z743⟩,⟨(R u32 Z1535 32),Z4896,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),Z5784,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3113,Z6684,Z3113,Z3113⟩⟩⟩,⟨⟨⟨Z180,Z3372,Z6946,Z180⟩,⟨Z1023,Z4171,(R (R Z7767 u34 34) u98 98),Z1023⟩,⟨Z1814,Z5160,Z1814,Z1814⟩,⟨(R u113 Z2552 113),Z6049,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3539,(R (R Z7132 u34 34) u98 98),(R Z349 u69 69)⟩,⟨(R u32 Z1203 32),Z4441,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z5339,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2784 u117 117),Z6244,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z580,Z3763,Z7330,Z580⟩,⟨(R u89 Z1399 89),Z4719,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2227,Z5652,Z2227,Z2227⟩,⟨Z2999,(R (R (R Z6537 u34 34) u37 37) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3906,(R (R Z7530 u34 34) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1577 32),Z4981,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z5852,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3153 u117 117),(R (R Z6738 u34 34) u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3420,(R (R Z6995 u34 34) u98 98),(R u1 Z205 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4223,(R Z7817 u37 37),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1866 u98 98),Z5203,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2645,(R Z6102 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z379,Z3616,(R Z7183 u74 74),Z379⟩,⟨(R u96 Z1242 96),Z4525,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z5381,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z627,Z3813,(R (R (R Z7401 u34 34) u77 77) u98 98),Z627⟩,⟨(R u32 Z1432 32),Z4755,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z5704,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3037,(R Z6572 u37 37),Z3037,Z3037⟩⟩,⟨⟨Z924,Z4017,(R (R Z7592 u34 34) u98 98),Z924⟩,⟨(R u32 Z1627 32),Z5057,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),Z5871,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3184,(R Z6798 u37 37),Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3264,(R Z6860 u37 37),(R u65 Z64 65)⟩,⟨Z972,Z4071,Z7631,Z972⟩,⟨(R u96 Z1653 96),Z5091,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z5980,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3456,(R Z7044 u74 74),(R Z294 u69 69)⟩,⟨(R u85 Z1129 85),Z4307,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1966,Z5261,Z1966,Z1966⟩,⟨Z2676,Z6158,Z2676,Z2676⟩⟩,⟨⟨Z519,Z3680,(R (R (R (R Z7249 u34 34) u37 37) u74 74) u98 98),Z519⟩,⟨Z1324,Z4627,Z1324,Z1324⟩,⟨Z2146,Z5453,Z2146,Z2146⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z6364 u34 34) u98 98),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z3858,(R (R Z7453 u37 37) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u85 Z1507 85),Z4848,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2305,Z5752,Z2305,Z2305⟩,⟨Z3088,Z6630,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z159,Z3327,(R (R (R Z6907 u34 34) u74 74) u98 98),Z159⟩,⟨Z1005,Z4139,(R (R Z7749 u34 34) u98 98),Z1005⟩,⟨(R (R Z1788 u3 3) u51 51),Z5140,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),Z6026,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z321 u3 3),Z3506,Z7093,(R Z321 u3 3)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4383,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2009 119),Z5301,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2772,(R Z6206 u74 74),Z2772,Z2772⟩⟩,⟨⟨Z557,Z3716,(R Z7306 u77 77),Z557⟩,⟨Z1380,Z4681,Z1380,Z1380⟩,⟨Z2204,Z5581,Z2204,Z2204⟩,⟨Z2987,Z6424,Z2987,Z2987⟩⟩,⟨⟨Z768,Z3876,Z7495,Z768⟩,⟨(R u96 Z1549 96),Z4904,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),Z5788,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3120,Z6708,Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z184,Z3385,Z6958,Z184⟩,⟨Z1028,Z4181,(R Z7774 u37 37),Z1028⟩,⟨Z1824,Z5173,Z1824,Z1824⟩,⟨(R Z2574 u98 98),(R (R Z6064 u34 34) u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z354,Z3564,(R Z7137 u37 37),Z354⟩,⟨(R u32 Z1212 32),Z4452,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z5360,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2820 119),(R Z6264 u37 37),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z591,Z3769,(R (R Z7355 u34 34) u98 98),Z591⟩,⟨Z1406,Z4725,Z1406,Z1406⟩,⟨Z2231,Z5669,Z2231,Z2231⟩,⟨Z3018,(R (R Z6542 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3977,(R Z7543 u37 37),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1581 32),Z5007,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),Z5857,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3158,(R Z6751 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z262,Z3427,(R (R Z7000 u34 34) u98 98),Z262⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4231,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1870 u98 98),Z5211,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6110 u77 77),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3620,(R (R Z7197 u74 74) u77 77),Z403⟩,⟨(R u89 Z1281 89),Z4559,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z5397,Z2083,Z2083⟩,⟨Z2866,(R (R Z6318 u37 37) u77 77),Z2866,Z2866⟩⟩,⟨⟨Z634,Z3827,(R Z7409 u77 77),Z634⟩,⟨(R u96 Z1446 96),Z4763,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z5712,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3045,Z6582,Z3045,Z3045⟩⟩,⟨⟨Z928,Z4025,Z7598,Z928⟩,⟨(R u32 Z1632 32),Z5061,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),Z5879,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3202,Z6815,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R u48 (R u32 Z3284 32) 48),Z6869,(R u65 Z116 65)⟩,⟨(R Z985 u81 81),Z4091,(R (R Z7735 u34 34) u98 98),(R Z985 u81 81)⟩,⟨(R u96 Z1657 96),Z5101,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z5996,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3465,Z7067,(R Z298 u69 69)⟩,⟨Z1138,Z4333,Z1138,Z1138⟩,⟨(R Z1973 u98 98),Z5265,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2680,Z6168,Z2680,Z2680⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3686,(R (R (R Z7254 u34 34) u74 74) u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1330 u25 25),Z4647,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2165,Z5505,Z2165,Z2165⟩,⟨Z2962,(R Z6372 u37 37),Z2962,Z2962⟩⟩,⟨⟨Z724,Z3862,(R Z7460 u77 77),Z724⟩,⟨(R u32 Z1521 32),Z4861,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2319 u37 37),Z5765,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3100,Z6652,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3335,(R (R Z6922 u34 34) u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨Z1014,Z4151,(R (R Z7754 u34 34) u98 98),Z1014⟩,⟨Z1798,Z5144,Z1798,Z1798⟩,⟨(R u113 Z2508 113),(R Z6034 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z332,Z3514,Z7100,Z332⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4397,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2017 119),Z5305,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2776,(R Z6228 u74 74),Z2776,Z2776⟩⟩,⟨⟨Z561,Z3738,Z7318,Z561⟩,⟨(R Z1386 u25 25),Z4697,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2211,Z5597,Z2211,Z2211⟩,⟨Z2991,Z6442,Z2991,Z2991⟩⟩,⟨⟨(R Z774 u77 77),Z3880,Z7500,(R Z774 u77 77)⟩,⟨(R u96 Z1559 96),Z4916,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),Z5815,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3132,Z6718,Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z188,Z3393,Z6965,Z188⟩,⟨Z1035,Z4197,Z7788,Z1035⟩,⟨(R Z1839 u34 34),Z5184,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2605 113),Z6074,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3575,(R Z7145 u37 37),Z360⟩,⟨(R u32 Z1219 32),Z4493,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z5369,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2830 119),Z6276,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z612 u74 74),Z3793,(R (R Z7360 u34 34) u98 98),(R Z612 u74 74)⟩,⟨(R u32 Z1418 32),Z4734,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2238,Z5692,Z2238,Z2238⟩,⟨Z3026,(R (R Z6550 u34 34) u98 98),Z3026,Z3026⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z3983,Z7551,(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1601 96),Z5020,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z5863,Z2401,Z2401⟩,⟨Z3166,(R Z6759 u74 74),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3433,(R Z7010 u37 37),(R Z269 u2 2)⟩,⟨Z1114,Z4239,Z1114,Z1114⟩,⟨(R (R Z1922 u69 69) u117 117),Z5225,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2660,Z6119,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z447 65),Z3647,(R Z7209 u74 74),(R u65 Z447 65)⟩,⟨(R u89 Z1287 89),Z4575,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5407,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u119 Z2873 119),(R Z6328 u77 77),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z643 u9 9),Z3831,(R Z7418 u77 77),(R Z643 u9 9)⟩,⟨(R u96 Z1456 96),Z4773,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z5727,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3049,Z6598,Z3049,Z3049⟩⟩,⟨⟨(R Z932 u81 81),Z4035,(R Z7605 u37 37),(R Z932 u81 81)⟩,⟨(R u32 Z1640 32),Z5065,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),Z5951,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3208,(R (R (R Z6840 u34 34) u37 37) u98 98),Z3208,Z3208⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40447 ok40447)
