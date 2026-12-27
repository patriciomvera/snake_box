import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36840 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3506479) (lf 7748380198661611896868) (lf 286731)) (node (lf 1026919682631073957) (lf 7822320290746845429784) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 9150539933640156676168) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 9224047651573859532808) (lf 1827037) (lf 1827037))) (node (node (lf 9887797112474236461066) (lf 3178857) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 97318390243469) (lf 7600896313666168111132) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181393931) (lf 1157515273314795528) (lf 7181393931) (lf 7181393931)) (node (lf 17114456239) (lf 9002704739286475030540) (lf 17114456239) (lf 17114456239))) (node (node (lf 46731190542357) (lf 981870486713819164) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622757) (lf 9298140884738121613342) (lf 12416622757) (lf 12416622757)) (node (lf 102762974726248130400518164) (lf 141298250317844) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979451) (lf 7305658328797149446158) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983818403986) (lf 7895918111459421437968) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 8855419035764380090414) (lf 16845856923) (lf 16845856923)) (node (lf 6107586587) (lf 882796797234806822) (lf 6107586587) (lf 6107586587)) (node (lf 3211529) (lf 1126035154961088532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9076897052742051069988) (lf 9597689991)) (node (lf 1035927981531660455) (lf 9150566928849641881624) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907840311429) (lf 9372062994310682837068) (lf 125907840311429) (lf 125907840311429)) (node (lf 23757406242) (lf 7305658325498614562824) (lf 23757406242) (lf 23757406242))) (node (node (lf 17043571204107) (lf 3162487) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 1157507577001721868) (lf 5436465223) (lf 5436465223)) (node (lf 1675407239156768820) (lf 7305793435686459179020) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118208171548823) (lf 981883680853491747) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292327) (lf 8043600163634562908200) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 141303753916436) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654822838458) (lf 9224317870850037137422) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 846764701413228684) (lf 7527172381168909221904) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 9298276004821570879540) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 1126007669787672644) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 7231871356900223533078) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188989886728896521) (lf 3195211) (lf 9224471006431507546150) (lf 1188989886728896521)) (node (lf 92919941079177) (lf 9150296715071022415900) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489772093634) (lf 9371927891819419615318) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 5534662810227242549260) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198828687) (lf 3391869) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703085) (lf 8043537107742221467678) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1157560353560641548) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 693632409685622798) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 48929945329673) (lf 1117010363385823267) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825541145) (lf 9150503887250951602216) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 1125988427595989014) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114816759) (lf 891797393312530452) (lf 17114816759) (lf 17114816759))) (node (node (lf 87421577519247) (lf 7379400274593406222360) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 9372026953419035902006) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1157562559697469558) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 9224470997635414523926) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454313395251101828) (lf 3391829) (lf 9076897078030818508882) (lf 7379454313395251101828)) (node (lf 1523886) (lf 7379481341585722294300) (lf 1523886) (lf 1523886)) (node (lf 119310502125705) (lf 88520082333708) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980418733) (lf 1098955282677137420) (lf 16980418733) (lf 16980418733))) (node (node (lf 79724190736521) (lf 711647908310794256) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550840467) (lf 7822257243650597011486) (lf 12550840467) (lf 12550840467)) (node (lf 185823505596499) (lf 882794047180668942) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050661371592886) (lf 6051225688587089690638) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673615371) (lf 8043465042451602014224) (lf 32437673615371) (lf 32437673615371)) (node (lf 1414164371881811994) (lf 9372080988917983051816) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384969) (lf 1125984577425514522) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 1107976775717404692) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 7895963151853741735960) (lf 303139) (lf 303139)) (node (lf 1056817) (lf 9371909862027747311674) (lf 1056817) (lf 1056817)) (node (lf 14967070879) (lf 9002650693891923230728) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 7748515301152875118618) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 7305793448880598712356) (lf 1597573)) (node (lf 1368103) (lf 9150485864056349065240) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9298122893429356281928) (lf 1728707) (lf 1728707)) (node (lf 1826977) (lf 7305604282303086018568) (lf 1826977) (lf 1826977))) (node (node (lf 95117487743109) (lf 3342697) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185293) (lf 9150422815860589019164) (lf 11611185293) (lf 11611185293)) (node (lf 1486246157188972554) (lf 945844441561317384) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139654084542638) (lf 7231862344203410636812) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1243039680132481045) (lf 819741997224189982) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16443154597) (lf 9372062969021915398174) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771141) (lf 107762944606228) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243630683) (lf 9224119712466432475150) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 33537051025429) (lf 7822176171160722800656) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 7822320306140008218676) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 945847192018108454) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 7305604289999667413014) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 7748515307749944885286) (lf 10134610055)) (node (lf 1384489) (lf 9372080980121890029592) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9371909873022863589454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15436906690) (lf 9224119709167897591816) (lf 15436906690) (lf 15436906690))) (node (node (lf 43433863553039) (lf 3309943) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564847) (lf 8855419025868775440412) (lf 1564847) (lf 1564847)) (node (lf 12322848423588720590862) (lf 1157515273583230988) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104933028021) (lf 9224254819355742208012) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118208171532423) (lf 1144021519950659638) (lf 118208171532423) (lf 118208171532423)) (node (lf 16577388711) (lf 7379535391378320605224) (lf 16577388711) (lf 16577388711)) (node (lf 65426780905495) (lf 738678859641421846) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227619388) (lf 693636807732150292) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1302559) (lf 8043681215233716191248) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 8855337975369133785142) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 1157559257941311558) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 9076545764274534137878) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110512261111943) (lf 3342667) (lf 9224263857341322543172) (lf 110512261111943)) (node (lf 101716168319113) (lf 6862945485923151052828) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 9372081014206750490710) (lf 1646665) (lf 1646665)) (node (lf 8120770601) (lf 7231763265011608305676) (lf 8120770601) (lf 8120770601))) (node (node (lf 927837191354318991) (lf 3506557) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702701) (lf 6862972508620426952734) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 141296773791758) (lf 14027448525) (lf 14027448525)) (node (lf 1684412239320891446) (lf 891790796242714638) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 101715094462601) (lf 1144034160575987747) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 8043744278822639026216) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 738675009941438490) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 1125984577425457172) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 6198817661073102192664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 8855337977568157040698) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 6051162634893771505672) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 7305649328194964455450) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 1351112876781576204) (lf 7822230220953321111580) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 972888033719779464) (lf 630578716837249032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131956697825452) (lf 6124994649384040972300) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 6493974569610265067656) (lf 981891930814890000) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12215287954) (lf 9297996769550045495326) (lf 12215287954) (lf 12215287954)) (node (lf 981902380739748034) (lf 945844441963970574) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8121147509) (lf 7748326143371455447054) (lf 8121147509) (lf 8121147509))) (node (node (lf 10404368998033204142090) (lf 6641530507245635469328) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16845873339) (lf 8043708252224643252268) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 747687700647411745) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 1098986069003108372) (lf 3260675) (lf 3260675))) (node (node (lf 10773132750418941878306) (lf 7379481339386699038744) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 738665108095533064) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 7748524308352129875994) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 106662426886276) (lf 3522871) (lf 9224254832549881741348) (lf 106662426886276)) (node (lf 1324087979945549858) (lf 8043699234030272217112) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459212463857270853) (lf 9298239987019668127816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810593) (lf 6125057697579801018376) (lf 1810593) (lf 1810593))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 1360113478899384334) (lf 7822320292945868685340) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 5167947789) (lf 1107974028146950152) (lf 5167947789) (lf 5167947789)) (node (lf 1974481) (lf 9076536751577721241612) (lf 1974481) (lf 1974481))) (node (node (lf 47830836387863) (lf 963857187447529502) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 7379508369780556333096) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 141300532297748) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306040904549089338) (lf 9076680867865308987406) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 51131384569877) (lf 7379481334988652527632) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094009373) (lf 9150539922645040398388) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 1157560355305472038) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3375377) (lf 9224065673668950442006) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 7748524314949199642662) (lf 13355901063)) (node (lf 3288670247) (lf 6862900449926877265948) (lf 3288670247) (lf 3288670247)) (node (lf 1468220762757857351) (lf 9372026966613175435342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443547845) (lf 9224254817156718952456) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105863934074890) (lf 3449251) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819226767) (lf 9298239962830412316700) (lf 12819226767) (lf 12819226767)) (node (lf 13893165199) (lf 891789696731193356) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982748884) (lf 9224263826554996965388) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7895918115861830975622) (lf 1117002666804314147) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 882794047717539862) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599029) (lf 891795194289242132) (lf 16980599029) (lf 16980599029))) (node (node (lf 34636696870927) (lf 8043708236831480463376) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 9371900852629469298742) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1157562556476244038) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 9224254824853300346902) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187370117) (lf 3359055) (lf 9076897070334237114436) (lf 110511187370117)) (node (lf 828755251310133384) (lf 9150341751067296202780) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528713) (lf 9298276025712291807322) (lf 4899528713) (lf 4899528713)) (node (lf 197920146653224) (lf 9076437672385918910476) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 26939175854093) (lf 3473791) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686313) (lf 7822230222052832739358) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 1157509776159227918) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 1125977980355641358) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 5756068777307456864272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 8855419032465845207080) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 891801247240732698) (lf 5973401625) (lf 5973401625)) (node (lf 1056889) (lf 945846087204503572) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 7600770210677578252312) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 8043699252721969889338) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 7748263089678137262088) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 9224110711864247484442) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122891) (lf 3514795) (lf 122891) (lf 122891)) (node (lf 11879686285) (lf 6863008536317934354460) (lf 11879686285) (lf 11879686285)) (node (lf 7181295693) (lf 725157614459142152) (lf 7181295693) (lf 7181295693)) (node (lf 16175128783) (lf 9002686724887965515788) (lf 16175128783) (lf 16175128783))) (node (node (lf 7674638256168252833928) (lf 963853888912646168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325255864341) (lf 8043699237328807100446) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1107974028549603342) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284696) (lf 6125057700878335901710) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120407194837147) (lf 7822122127965194256400) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564859) (lf 9372026947921477763116) (lf 1564859) (lf 1564859)) (node (lf 16711884953) (lf 882795697723179044) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 1098987168514752532) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447624741) (lf 9150395792063801491480) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548465) (lf 9298276008120105762874) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 945830694041583624) (lf 778329) (lf 778329)) (node (lf 3391789) (lf 9002956948562189631514) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11074117765) (lf 3375425) (lf 9224263839749136498724) (lf 11074117765)) (node (lf 127005875314855) (lf 9150539907251877609496) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 9372081006510169096264) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 9002749773083725561864) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453732493) (lf 3195253) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450159) (lf 8043699236229295472668) (lf 1450159) (lf 1450159)) (node (lf 121509793800333) (lf 1157503178955145228) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867061) (lf 7748380185467472363532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033067543) (lf 981877083783626787) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639127) (lf 7379517376979811090472) (lf 12416639127) (lf 12416639127)) (node (lf 1761367) (lf 141301337702420) (lf 1761367) (lf 1761367)) (node (lf 139654890217690) (lf 9076689875064563744782) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 85837127663781805736280076) (lf 7379517363785671557136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 8855419039062914973748) (lf 12685107373) (lf 12685107373)) (node (lf 1126020867820241050) (lf 945863684692525124) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490065) (lf 7748371183765775745046) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3260743) (lf 9002956955159259398182) (lf 40133852274697)) (node (lf 2751766537) (lf 7822131141761518780444) (lf 2751766537) (lf 2751766537)) (node (lf 118211393167559) (lf 9372081013107238862932) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 9224263824355973709832) (lf 1892551) (lf 1892551))) (node (node (lf 96217938927759) (lf 3244411) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719377) (lf 6715371534432717832222) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 1157540562351046668) (lf 5436465229) (lf 5436465229)) (node (lf 1135041811574325428) (lf 9076897039547911536652) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026205551422750854) (lf 1144026463994478627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639543) (lf 7896107275837910876200) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 1157540563022135318) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 1125982378402168852) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 9372080975723843518480) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 8855419040162426601526) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1126015366369067090) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 9224263832052555104278) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261177481) (lf 3227987) (lf 9076743949046417866822) (lf 110512261177481)) (node (lf 12483674284) (lf 7822194192156302082076) (lf 12483674284) (lf 12483674284)) (node (lf 114912455614661) (lf 9372063014101892137072) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980517069) (lf 747674506507747340) (lf 16980517069) (lf 16980517069))) (node (node (lf 82208726765350394861289480) (lf 107212987195422) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16174686377) (lf 8043600158137004769310) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 1157515273717448718) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 7305586271203111387150) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 7379382255796850196496) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9298239969427482083368) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 1098966830100152346) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 882796790993436692) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 6715371531134182948888) (lf 1319071) (lf 1319071)) (node (lf 499769) (lf 9150512904345811009594) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 6051171642093026263048) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 9002758790178584969242) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42333143965709) (lf 3228003) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417381) (lf 8043600157037493141532) (lf 1417381) (lf 1417381)) (node (lf 7181279243) (lf 725162012505718792) (lf 7181279243) (lf 7181279243)) (node (lf 16174932143) (lf 6125012663782550487052) (lf 16174932143) (lf 16174932143))) (node (node (lf 1269907) (lf 878304192388087836) (lf 1269907) (lf 1269907)) (node (lf 11363716799950966136868) (lf 8043735266125826129950) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327403610181) (lf 88520752545812) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410180837560) (lf 9002749776382260445198) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120409073901723) (lf 6346391609265000529936) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 7600896323561772761134) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087635) (lf 945846092506480676) (lf 6376087635) (lf 6376087635)) (node (lf 3514795) (lf 1108000964973576212) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063557) (lf 7600896311467144855576) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515681) (lf 7896134315027861192776) (lf 1515681) (lf 1515681)) (node (lf 729169) (lf 7305586267904576503816) (lf 729169) (lf 729169)) (node (lf 3359023) (lf 9224470999834437779482) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 17314365450) (lf 3391797) (lf 9002758795676143108132) (lf 17314365450)) (node (lf 1026915284316102788) (lf 7896107267041817853976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9445588753034933305504) (lf 8043744296414825070664) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 6051225685288554807304) (lf 1827033) (lf 1827033))) (node (node (lf 9887797121270329483274) (lf 3211625) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879686309) (lf 7822257242551085383708) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360290627594) (lf 747686057956655112) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 139654084739278) (lf 9076491715581447454732) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 46732801155093) (lf 981891931620196380) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443187381) (lf 9371927861033094037534) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 91270269943828) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732002907) (lf 7748380186566983991310) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983952621714) (lf 8043492064049366286352) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124085) (lf 9372026949020989390894) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 1157532867514368038) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293449) (lf 6051225692985136201750) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 9224471005331995918372) (lf 10134560903)) (node (lf 1035923583082487942) (lf 9298239960631389061144) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182341) (lf 9372081008709192351820) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 7748380183268449107976) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226315) (lf 3211639) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745419407) (lf 9150539909450900865052) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 725164211797442572) (lf 6375989319) (lf 6375989319)) (node (lf 1675405039931916340) (lf 7748515293456293724172) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782161559) (lf 963870381587218467) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292311) (lf 8855256902879259574312) (lf 12819292311) (lf 12819292311)) (node (lf 65426781003799) (lf 137449758998548) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 9076897040647423164430) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224602) (lf 7600959357463881646096) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 1157562556342026308) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 7305658333195195957270) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188989886728962057) (lf 3244363) (lf 9224480013630762303526) (lf 1188989886728962057)) (node (lf 97318121824393) (lf 9297870667660967264284) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 9150666042126304673878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121098313) (lf 5682236762817187397644) (lf 8121098313) (lf 8121098313))) (node (node (lf 783713206245908614) (lf 3416479) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3288670225) (lf 6862963501421172195358) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1125988426924900364) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 738668406630416398) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210772) (lf 1080983764853276707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 8855364989270316662824) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 1157562553255018518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114816735) (lf 945840589646282772) (lf 17114816735) (lf 17114816735))) (node (node (lf 122606218076303) (lf 7526974227183351070744) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 9372062982216054931510) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 630578715964833800) (lf 16980353181) (lf 16980353181)) (node (lf 3326235) (lf 9224480004834669281302) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379454317793297612932) (lf 3424597) (lf 9224471030620763357266) (lf 7379454317793297612932)) (node (lf 1417261) (lf 8043564128240474112028) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 10805583892) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16980222125) (lf 1107962482066096140) (lf 16980222125) (lf 16980222125))) (node (node (lf 97316511015053) (lf 783705503086960656) (lf 97316511015053) (lf 97316511015053)) (node (lf 12550856851) (lf 8043618172535514284062) (lf 12550856851) (lf 12550856851)) (node (lf 120410953392339) (lf 1157532865903755278) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117028512710705334) (lf 6125012664882062114830) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50029859659787) (lf 5829873768000938803216) (lf 50029859659787) (lf 50029859659787)) (node (lf 11585104751533025091610) (lf 8043618180232095678508) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885015) (lf 1125988427864424474) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 1125991174495322132) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 8043537104443686584344) (lf 319523) (lf 319523)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 9076437670186895654920) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 9002893898167406329882) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 7748515306650433257508) (lf 1204359)) (node (lf 30239724216359) (lf 9298059816646293913624) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9371909869724328706120) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 7748326140072920563720) (lf 1810649) (lf 1810649))) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1157540562082611208) (lf 1679437) (lf 1679437)) (node (lf 139653413453998) (lf 7305649320498383061004) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1243039680132513813) (lf 878304192522305566) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1098981675520925860) (lf 9372080983420424912926) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206597) (lf 107760797122580) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827243630651) (lf 7305793436785970806798) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 51129237069845) (lf 8043537100045640073232) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074925) (lf 7822338320538517733428) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1157540564095877158) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326221) (lf 7748326147769501958166) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 9002893904764476096550) (lf 11208351879)) (node (lf 22542605918217) (lf 6346391615862070296604) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9298140911126400680014) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 25840603750411) (lf 3342711) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433743) (lf 9150566931048665137180) (lf 1433743) (lf 1433743)) (node (lf 14027448519) (lf 747686058225090572) (lf 14027448519) (lf 14027448519)) (node (lf 136905641205973) (lf 7748524300655548481548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118209782210711) (lf 981886979388424227) (lf 118209782210711) (lf 118209782210711)) (node (lf 16577388695) (lf 8043618178033072422952) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 1157515274254319638) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 738672804676943892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044242358287) (lf 9371846788543219826704) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 9150485880549023481910) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1107994370789785670) (lf 8389369933) (lf 8389369933)) (node (lf 3326231) (lf 9224119716864478986262) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92918464454789) (lf 3391821) (lf 9002956971651933814852) (lf 92918464454789)) (node (lf 6789194545579406164104) (lf 7379454319987958022172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899528773) (lf 9150666044325327929434) (lf 4899528773) (lf 4899528773)) (node (lf 197920146980936) (lf 7305550241306580729868) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 927837191354310790) (lf 3539325) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879702697) (lf 7895990176750040891422) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 725162012908371982) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537855774774) (lf 945833992576466958) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 828750302635278472) (lf 1144046259834699888) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 8855401018067335692328) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 747686059164614682) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105473) (lf 747687700647411732) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104910) (lf 6420178589958019465240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 9150485882748046737466) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 6124949611188743929864) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 7748371185964799000602) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1812045835) (lf 3440993) (lf 1812045835) (lf 1812045835)) (node (lf 1351112876580175884) (lf 8043591149838238384156) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 972891882211819656) (lf 725156514947497992) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 138554572898476) (lf 7231799293808627335180) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7674566190327676371080) (lf 702645107102547992) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12483723410) (lf 9371783745845017919518) (lf 12483723410) (lf 12483723410)) (node (lf 963886882651390098) (lf 1157540562485264398) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147481) (lf 9002704740385986658318) (lf 8121147481) (lf 8121147481))) (node (node (lf 10404369013426366930954) (lf 6862891436130552741904) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107355) (lf 8855419034664868462636) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 747687708901818404) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 1107993268392067092) (lf 3293443) (lf 3293443))) (node (node (lf 1315075283132653602) (lf 7600842268271616311320) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1564833) (lf 9150666026733141884986) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 747672307484491784) (lf 14966972575) (lf 14966972575)) (node (lf 3375401) (lf 9002902905366661087258) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 9463472261) (lf 3359035) (lf 7748524313849688014884) (lf 9463472261)) (node (lf 1324087980348203042) (lf 7822347312344609701912) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 178125984563269) (lf 9372026963314640552008) (lf 178125984563269) (lf 178125984563269)) (node (lf 1777873) (lf 7231862342004387381256) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479523460) (lf 3506545) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1360121175480778766) (lf 8043681221830785957916) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 12249052440094493409292) (lf 1157560353292206088) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974449) (lf 9224110704167666089996) (lf 1974449) (lf 1974449))) (node (node (lf 47832447000599) (lf 981871586225446942) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579666835849238) (lf 7822230227550390878248) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1098997070630109380) (lf 115454224113684) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204713140411) (lf 9224254820455253835790) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85835946946058649289785356) (lf 8043564121643404345360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 9298113875234985246772) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253867162) (lf 1125991177113255974) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408145) (lf 6125057705276382412822) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 9002902911963730853926) (lf 13356032135)) (node (lf 3825541159) (lf 7379409283991684235292) (lf 3825541159) (lf 3825541159)) (node (lf 179225630408775) (lf 9372062995410194464846) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443547813) (lf 7748524298456525225992) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598986) (lf 3506553) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450033) (lf 9372026939125384740892) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 891801246301208588) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982748852) (lf 9002956940865608237068) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7896026205551489900690) (lf 954875284275494988) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 9371783751342576058408) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 891801246972297238) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598973) (lf 945838390622994452) (lf 16980598973) (lf 16980598973))) (node (node (lf 52228882915343) (lf 9371873810140984098832) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309039) (lf 8043744286519220420662) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1157559258746617938) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 7748524306153106620438) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261111941) (lf 3490127) (lf 9224471022924181962820) (lf 110512261111941)) (node (lf 828759099802173576) (lf 9297915703657241051164) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416069) (lf 9372063002007264231514) (lf 5436416069) (lf 5436416069)) (node (lf 1007723) (lf 675616911396077580) (lf 1007723) (lf 1007723))) (node (node (lf 26939175854089) (lf 3506559) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 8043591150937750011934) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 738668406630522894) (lf 16174948553) (lf 16174948553)) (node (lf 136905775440087) (lf 6051207674188580175886) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 972878685320454280) (lf 5829855753602429288464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622837) (lf 9150566937645734903848) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 1157533966220705818) (lf 5973385289) (lf 5973385289)) (node (lf 1056881) (lf 1098968476816801812) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 7895918115857467949080) (lf 270365) (lf 270365)) (node (lf 516157) (lf 7896134307331279798330) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 9002641686692668473352) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 7231871359099246788634) (lf 3440927) (lf 3440927)))) (node (node (node (lf 221195) (lf 3539297) (lf 221195) (lf 221195)) (node (lf 1450157) (lf 7379517370382741323804) (lf 1450157) (lf 1450157)) (node (lf 5302231051) (lf 1157503178686709768) (lf 5302231051) (lf 5302231051)) (node (lf 16175128751) (lf 9076473701182937939980) (lf 16175128751) (lf 16175128751))) (node (node (lf 10403111059) (lf 981868287690563608) (lf 10403111059) (lf 10403111059)) (node (lf 64325524299797) (lf 9150503881753393463326) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158341) (lf 1157560353694859278) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 7231862345302922264590) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102814874558611) (lf 8043483056850111528976) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845889723) (lf 9298276000423524368428) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 1157532867380150308) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 1107994367903711252) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 9297969744653746339864) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 9372062984415078187066) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1125974681820758024) (lf 778321) (lf 778321)) (node (lf 3457325) (lf 9076743924857162055706) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221601413) (lf 3408193) (lf 9002956954059747770404) (lf 13221601413)) (node (lf 127004935774343) (lf 9298113859841822457880) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840344261) (lf 8043708269816829296716) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 9076536749378697986056) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453707908) (lf 3277173) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524477583) (lf 9150503880653881835548) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 88520081440780) (lf 13758931085) (lf 13758931085)) (node (lf 66528305913909) (lf 9002758782482003574796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033116695) (lf 981879282806915107) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16577405111) (lf 7600878305864728363048) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254343) (lf 134151224066068) (lf 65426915254343) (lf 65426915254343)) (node (lf 139654890217658) (lf 9224263827654508593166) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 85837127663781805736230924) (lf 7379535378184181071888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 9150566944242804670516) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868826) (lf 1157540566109143108) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522833) (lf 9002749780780306956310) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 9076743931454231822374) (lf 40134926016521)) (node (lf 89462576903014139050622984) (lf 7895918118056491204636) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127007486189767) (lf 8855419057754612645974) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892519) (lf 9002956938666584981512) (lf 1892519) (lf 1892519))) (node (node (lf 113810124972175) (lf 3277179) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703087) (lf 7379454321087469649950) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 1098966829160628236) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 9224470992137856385036) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 981897974504865827) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 8043681228427855724584) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 1098966829831716886) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634616894) (lf 738675003700232212) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798358) (lf 5829873772398985314328) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 9150566945342316298294) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1157562557281550418) (lf 16980353237) (lf 16980353237)) (node (lf 3195163) (lf 9002956946363166375958) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3277139) (lf 9224317901636362715206) (lf 110512261243017)) (node (lf 12483674284) (lf 8043555121041219354652) (lf 12483674284) (lf 12483674284)) (node (lf 119310502125765) (lf 9372081028500401651824) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980517037) (lf 882782497342128140) (lf 16980517037) (lf 16980517037))) (node (node (lf 82209907429036952849072140) (lf 119859854393379) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 7379535385880762466334) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846528083) (lf 747686058359308302) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 135805189939383) (lf 9002686725987477143566) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50029859676187) (lf 7600743184681767469072) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9372026945722454507560) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1157559254988521498) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 891803990382395412) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 6862945483724127797272) (lf 1319069) (lf 1319069)) (node (lf 499761) (lf 8043735281518988918842) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 6124958618387998687240) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 9076545766473557393434) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217707533) (lf 3260771) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 9371765730346996776988) (lf 12684992653) (lf 12684992653)) (node (lf 7181393999) (lf 1157507576733286408) (lf 7181393999) (lf 7181393999)) (node (lf 17114652879) (lf 7231817308207136849932) (lf 17114652879) (lf 17114652879))) (node (node (lf 14161240211) (lf 900805692213190684) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136852) (lf 8043744273325080887326) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51132995510293) (lf 141297310679060) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 9076536752677232869390) (lf 2056315) (lf 2056315))) (node (node (lf 837756402579759250) (lf 6862900443329807499280) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1532059) (lf 8043618181331607306286) (lf 1532059) (lf 1532059)) (node (lf 8255168603) (lf 1157559255659610148) (lf 8255168603) (lf 8255168603)) (node (lf 3547567) (lf 1126015363751493652) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 8043618169236979400728) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105529) (lf 8855365006862502707272) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 7748308125674411048968) (lf 1056857) (lf 1056857)) (node (lf 3408175) (lf 9224480007033692536858) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 1106053) (lf 3424565) (lf 9076545771971115532324) (lf 1106053)) (node (lf 1026919682362613892) (lf 8043681219631762702360) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 1827025) (lf 6125012661583527231496) (lf 1827025) (lf 1827025))) (node (node (lf 9887797121271134789642) (lf 3260777) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 103915460010125) (lf 8043618171436002656284) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246156383649802) (lf 882794046778015752) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 139654084739246) (lf 9224065668171392303116) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 46732801187861) (lf 1116978477548199964) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058213) (lf 9372026940224896368670) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 141298384551956) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732002875) (lf 9002758783581515202574) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1286173) (lf 6862945479326081286160) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 9371765743541136310324) (lf 4094124077) (lf 4094124077)) (node (lf 8255135771) (lf 891803996489564198) (lf 8255135771) (lf 8255135771)) (node (lf 3326217) (lf 6125012669280108625942) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 9224480012531250675748) (lf 11208302727)) (node (lf 1035927981128999046) (lf 9372026936926361485336) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670172896167502018) (lf 8043744299713359953998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433767) (lf 9298113862040845713436) (lf 1433767) (lf 1433767)) (node (lf 5302181903) (lf 738667307118895116) (lf 5302181903) (lf 5302181903)) (node (lf 1675407238955171892) (lf 9002893890470824935436) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118208171532435) (lf 981884780365135907) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577454263) (lf 9150404808059149271080) (lf 16577454263) (lf 16577454263)) (node (lf 65427317907527) (lf 725164212468531222) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732084829) (lf 9224470993237368012814) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117414157133615939724) (lf 7822320286348798918672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 8043618185729653817398) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 945864784204152902) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 7748380190965030502422) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 7748524331441874059332) (lf 92918464454791)) (node (lf 101716168335497) (lf 9371657643955939688476) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 9372026971011221946454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121098281) (lf 6051171644292049518604) (lf 8121098281) (lf 8121098281))) (node (node (lf 927828394321764486) (lf 3441021) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7583703081) (lf 7527046288075924013086) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1157562552583929868) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923154006) (lf 747675606019375118) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84628054252200188107210760) (lf 1117012562409111587) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 9150512894450206359592) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 738675003700289562) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114816703) (lf 1098962979258581012) (lf 17114816703) (lf 17114816703))) (node (node (lf 7010483411371519295630) (lf 7895909108658213191704) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 9372080996614564446262) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 5534653800828964536328) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375389) (lf 6125057707475405668378) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767399558) (lf 3318163) (lf 9224480037820018114642) (lf 7379454317793767399558)) (node (lf 11068316686594672459788) (lf 6862999529118679597084) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7969930299079227113608) (lf 88521021857818) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554573095116) (lf 1125976880844013580) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 114908697059469) (lf 927820693310300176) (lf 114908697059469) (lf 114908697059469)) (node (lf 102266796671122) (lf 8855274911780210950174) (lf 102266796671122) (lf 102266796671122)) (node (lf 118211795902611) (lf 891801246435426318) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050110474928310) (lf 7231817309306648477710) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 50031738740763) (lf 6198808649475800924176) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548475) (lf 7527172396562072010796) (lf 1548475) (lf 1548475)) (node (lf 14564384921) (lf 1125984577896005658) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 891820483057057812) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 9297915701458217795608) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9224011622776840503304) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 9076680874462378754074) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 9002893903664964468772) (lf 1597575)) (node (lf 10846928735012546469922) (lf 9371846792941266337816) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 46734412161093) (lf 8855419050058031251528) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 9002704737087451774984) (lf 1810641) (lf 1810641))) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142112670088899641358) (lf 9371783744745506291740) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448837) (lf 1098966828892192776) (lf 5436448837) (lf 5436448837)) (node (lf 1974385) (lf 7748371178268217606156) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 927828389891694622) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8043555127638289121320) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 141300398063636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243499579) (lf 7748515294555805351950) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 7379472327789397770256) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 9371864822732938641460) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356763) (lf 1157559255793827878) (lf 138003676356763) (lf 138003676356763)) (node (lf 3211535) (lf 9002704744784033169430) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 9076680881059448520742) (lf 13355835527)) (node (lf 2751782949) (lf 6420178592157042720796) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 9371927887421373104206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876165) (lf 7748515291257270468616) (lf 1876165) (lf 1876165))) (node (node (lf 43433863536651) (lf 3408249) (lf 43433863536651) (lf 43433863536651)) (node (lf 12819226791) (lf 9298140883638609985564) (lf 12819226791) (lf 12819226791)) (node (lf 14027448463) (lf 882794047046451212) (lf 14027448463) (lf 14027448463)) (node (lf 136905641205941) (lf 9002902897670079692812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782145159) (lf 981891933633462330) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 8855274917277769089064) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415315) (lf 747686058896179222) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227422780) (lf 747680004065902612) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 34636696870935) (lf 9150503874056812068880) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 9371846809433940754486) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 1157560357452955718) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 7748515298953851863062) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499205) (lf 3457357) (lf 9076743947946906239044) (lf 110510650499205)) (node (lf 828759099802173604) (lf 7600815248872875294748) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 40136939708425) (lf 9298239996915272777818) (lf 40136939708425) (lf 40136939708425)) (node (lf 197920146980904) (lf 7748272099076415275020) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 8043564129339985739806) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 1157507577135939598) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672231) (lf 1098956382188765198) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 972865490711134344) (lf 1144050653250650147) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16711622839) (lf 9150548923247225389096) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1157516374034399258) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056895) (lf 882795691481792532) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843072142) (lf 6862900447727854010392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 9298059835337991585850) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 7231754255613330292744) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 9002749782979330211866) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106507) (lf 3473761) (lf 106507) (lf 106507)) (node (lf 11068316686594672459788) (lf 9150395794262824747036) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 972891882211803272) (lf 630578723279699976) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 138553767592108) (lf 7305586270103599759372) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 7674638256168252850316) (lf 711652306357305368) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12483739794) (lf 8043681222930297585694) (lf 12483739794) (lf 12483739794)) (node (lf 981901281160872082) (lf 1098966829294845966) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147449) (lf 9076491716680959082510) (lf 8121147449) (lf 8121147449))) (node (node (lf 10404369013426501148682) (lf 7379400270195359711248) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16845873339) (lf 9150566939844758159404) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 747687706754334756) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 1126007667169984532) (lf 3318163) (lf 3318163))) (node (node (lf 1315079681179164706) (lf 7379508360984463310872) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105535) (lf 9298239979323086733370) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 882780298318872584) (lf 17114587295) (lf 17114587295)) (node (lf 3424553) (lf 9076689881661633511450) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 11074084997) (lf 3391803) (lf 9002902910864219226148) (lf 11074084997)) (node (lf 100617059377319) (lf 9371873814539030609944) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521434181) (lf 9298276015816687157320) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105561) (lf 7305649318299359805448) (lf 2105561) (lf 2105561))) (node (node (lf 918820095555379332) (lf 3539313) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702695) (lf 7822338307344378200092) (lf 11879702695) (lf 11879702695)) (node (lf 14027432133) (lf 1125988426656464904) (lf 14027432133) (lf 14027432133)) (node (lf 2007157) (lf 7231871351402665394188) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 1116979577059827742) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544570728486) (lf 8043591156435308150824) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098999269653364932) (lf 115459526115348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139105067032763) (lf 7748524301755060109326) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127537679366701088780) (lf 7379508356586416799760) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 9371900851529957670964) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 1157562554328760358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440913) (lf 7231862349700968775702) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3211591) (lf 9076689888258703278118) (lf 1122313)) (node (lf 2751782921) (lf 7526983236581629083676) (lf 2751782921) (lf 2751782921)) (node (lf 179226167279687) (lf 9372081009808703979598) (lf 179226167279687) (lf 179226167279687)) (node (lf 15369543845) (lf 9002902895471056437256) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288719405) (lf 9298275991627431346204) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378695822) (lf 891789700690919436) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982617780) (lf 9076743917160580661260) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7896026202252887867526) (lf 981896874993221667) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 7600959370658021179432) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 1157533965952270358) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549853) (lf 1098960780235292692) (lf 16980549853) (lf 16980549853))) (node (node (lf 52231030431771) (lf 8043744265628499492880) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 8855401025763917086774) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1108000967859552338) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9002902903167637831702) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3162451) (lf 9224480030123436720196) (lf 92919001391241)) (node (lf 828759099802157192) (lf 6862963500321660567580) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5973286981) (lf 9372081016405773746266) (lf 5973286981) (lf 5973286981)) (node (lf 16980517093) (lf 693631310173995020) (lf 16980517093) (lf 16980517093))) (node (node (lf 26939175837705) (lf 3539327) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174686381) (lf 6863008537417445982238) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 738678859104550926) (lf 14027399313) (lf 14027399313)) (node (lf 136905775440055) (lf 6124994650483552600078) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269787) (lf 6198790635077291409424) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 9298140890235679752232) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 945844442769276954) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 1107975676205760532) (lf 2105599) (lf 2105599))) (node (node (lf 270361) (lf 8043492068447412797464) (lf 270361) (lf 270361)) (node (lf 516153) (lf 8043708259921224646714) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 9076428662987640897544) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 7305658335394219212826) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 7527091322972686172188) (lf 12684992677) (lf 12684992677)) (node (lf 7181393997) (lf 88519813005320) (lf 7181393997) (lf 7181393997)) (node (lf 17114734799) (lf 9224047653772882788364) (lf 17114734799) (lf 17114734799))) (node (node (lf 1237139) (lf 711654505380560924) (lf 1237139) (lf 1237139)) (node (lf 64324987297813) (lf 8043708244528061857822) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 1125988427059118094) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 7305649321597894688782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603027) (lf 9371648630159615164432) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325083) (lf 9372080991117006307372) (lf 12819325083) (lf 12819325083)) (node (lf 8255152219) (lf 891802896977936420) (lf 8255152219) (lf 8255152219)) (node (lf 3449251) (lf 1126008766681628692) (lf 3449251) (lf 3449251))) (node (node (lf 95119098552453) (lf 7379517368183718068248) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 9372080998813587701818) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 5682272789415183171592) (lf 761945) (lf 761945)) (node (lf 3506477) (lf 9224317877447106904090) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221798021) (lf 3440961) (lf 9076743930354720194596) (lf 13221798021)) (node (lf 127005875364007) (lf 8043744270026546003992) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 9371900864724097204300) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445732885817342951584) (lf 9224110701968642834440) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7527046286980976582788) (lf 3309941) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702695) (lf 7822347314543632957468) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989720716) (lf 141296639574028) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727329169461) (lf 9076545758776975998988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834835) (lf 927837185984806947) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 7822239234749645635624) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 141303619682324) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144052860663316666) (lf 9002956941965119864846) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 103914386186381) (lf 7600896307069098344464) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 9298239976024551850036) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1157559257807093828) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 9076536757075279380502) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 9224317884044176670758) (lf 40134926082057)) (node (lf 97318121824421) (lf 8043492070646436053020) (lf 97318121824421) (lf 97318121824421)) (node (lf 113812943986823) (lf 9150566962934502342742) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 9224479997138087886856) (lf 16577781959) (lf 16577781959))) (node (node (lf 113811198713999) (lf 3309947) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288703017) (lf 7822176178857304195102) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1157559254048997388) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 9224479999337111142412) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13745439023113) (lf 981901273039798307) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 9150485872852442087464) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 1107974029086474262) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093889002893577273406) (lf 747682203089190932) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 86441664369572614550798350) (lf 6198808653873847435288) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 9298140897932261146678) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1157560360539963508) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 9076743922658138800150) (lf 3244315) (lf 3244315)))) (node (node (node (lf 6198790635083801870468) (lf 3293523) (lf 9224471024023693590598) (lf 6198790635083801870468)) (node (lf 1425580) (lf 9297933718055750565916) (lf 1425580) (lf 1425580)) (node (lf 110514274869385) (lf 9372081032898448162936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174915757) (lf 891789696731086860) (lf 16174915757) (lf 16174915757))) (node (node (lf 82209907429036952849072136) (lf 684626310546522128) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12550856885) (lf 7527109338470707314718) (lf 12550856885) (lf 12550856885)) (node (lf 185823237144659) (lf 747675612126429198) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050661371723990) (lf 9076473702282449567758) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 50029725442059) (lf 7822104113566684741648) (lf 50029725442059) (lf 50029725442059)) (node (lf 67624059232283) (lf 9298275998224501112872) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 1107974029354909722) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 945847186716147732) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 7379454317788934766616) (lf 1319065) (lf 1319065)) (node (lf 466993) (lf 8043744288718243676218) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 7305550239107557474312) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 9224119719063502241818) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42334217805837) (lf 3309923) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548461) (lf 7379535384781250838556) (lf 1548461) (lf 1548461)) (node (lf 6107553803) (lf 725164211529007112) (lf 6107553803) (lf 6107553803)) (node (lf 17114652847) (lf 7305604284502109274124) (lf 17114652847) (lf 17114652847))) (node (node (lf 1728659) (lf 918841536836894748) (lf 1728659) (lf 1728659)) (node (lf 11363716797751741415444) (lf 8855419026968287068190) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 64327135043605) (lf 88521021014036) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827377979499) (lf 9224110705267177717774) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 981871590655615122) (lf 7379409277394614468624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2056379) (lf 8043708253324154880046) (lf 2056379) (lf 2056379)) (node (lf 6376087579) (lf 1157560355171254308) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 1108019656671526932) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 7527172385566955733016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 9150512912042392404040) (lf 1450145) (lf 1450145)) (node (lf 1056849) (lf 9002686722688942260232) (lf 1056849) (lf 1056849)) (node (lf 3440943) (lf 7231871364596804927524) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 1204357) (lf 3506485) (lf 9224119724561060380708) (lf 1204357)) (node (lf 1026919682631049348) (lf 8855337958876459368472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630403) (lf 9150548940839411433544) (lf 1630403) (lf 1630403)) (node (lf 2105567) (lf 7231817306008113594376) (lf 2105567) (lf 2105567))) (node (node (lf 86321394720901) (lf 3309929) (lf 86321394720901) (lf 86321394720901)) (node (lf 12684992677) (lf 8855274910680699322396) (lf 12684992677) (lf 12684992677)) (node (lf 1486246157188956170) (lf 891801246032773128) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 131956832059566) (lf 6125057699778824273932) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 1243039678521868309) (lf 783713199668355102) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16443220149) (lf 9298275992726942973982) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 107756703195156) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727731871803) (lf 9076545759876487626766) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 7379454313390888255504) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 8043618184630142189620) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 1157533967026012198) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178765) (lf 7231817313704694988822) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 7305793449980110340134) (lf 13355786375)) (node (lf 1035927981531652230) (lf 9298275989428408090648) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7822338331541218279556) (lf 9298122896727891165262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 9076545756577952743432) (lf 1892547) (lf 1892547))) (node (node (lf 43432789811215) (lf 3277175) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226767) (lf 8043744272225569259548) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 738678858970333196) (lf 6375989263) (lf 6375989263)) (node (lf 139104933028053) (lf 9076680866765797359628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100615985488007) (lf 1116992771199516707) (lf 100615985488007) (lf 100615985488007)) (node (lf 12282290327) (lf 9371765736944066543656) (lf 12282290327) (lf 12282290327)) (node (lf 65427317907479) (lf 1157509776696098838) (lf 65427317907479) (lf 65427317907479)) (node (lf 14020102025499227619420) (lf 9224480000436622770190) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282853224588) (lf 7896107262643771342864) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091053) (lf 9297996782744185028662) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1157540566243360838) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 9002758787979561713686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110510650499207) (lf 3293515) (lf 9002902928456405270596) (lf 110510650499207)) (node (lf 97318121808009) (lf 6641584557038233780252) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 9372062999808240975958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7583899689) (lf 6124958620587021942796) (lf 7583899689) (lf 7583899689))) (node (node (lf 927837190414786694) (lf 3473789) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703057) (lf 8043555122140730982430) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 88520215658510) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923153974) (lf 882783596853755918) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107194376) (lf 1135026961187029027) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9150539916047970631720) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 738678859909857306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783967) (lf 1107970178647539732) (lf 17114783967) (lf 17114783967))) (node (node (lf 8191075032088930599054) (lf 8043483061248158040088) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292335) (lf 8043681238323460374586) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 5682227753418909384712) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 7231862351899992031258) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793767399556) (lf 3375457) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351112876781576228) (lf 7379508363183486566428) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 936859236700815496) (lf 137449759055994) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 138554573095084) (lf 6051207673089068548108) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 97316511015049) (lf 981863889644052496) (lf 97316511015049) (lf 97316511015049)) (node (lf 12483739828) (lf 9150422816960100646942) (lf 12483739828) (lf 12483739828)) (node (lf 120410819158163) (lf 1157533965415399438) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 7305604285601620901902) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845128286218) (lf 6420169578360718196752) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685107355) (lf 9150503889449974857772) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 1157562553523453978) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 945863679390810132) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 7379472332187444281368) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 693629111150739464) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 9224254827052323602458) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 9076680879959936892964) (lf 1597587)) (node (lf 1324083581899038754) (lf 7822338305145354944536) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1459212463857270853) (lf 9150566955237920948296) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 9224065665972369047560) (lf 2105565) (lf 2105565))) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (node (lf 1360121175547961382) (lf 7527172387765978988572) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6241755205) (lf 1157559253780561928) (lf 6241755205) (lf 6241755205)) (node (lf 1657395039200477232) (lf 9002749775282748817420) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 30238650343447) (lf 954849988058570782) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 9297933724652820332584) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217476) (lf 108862456250388) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13946297033705294348346) (lf 9002893891570336563214) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069837) (lf 8043555114444149587984) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 7822347327737772490804) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 1107976778603741222) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244303) (lf 9076491721079005593622) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 9224254833649393369126) (lf 11208417415)) (node (lf 26940786663433) (lf 6641539521041959993372) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 9150666037728258162766) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 9002893888271801679880) (lf 1876133) (lf 1876133))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745419407) (lf 9371927859933582409756) (lf 11745419407) (lf 11745419407)) (node (lf 14966972615) (lf 1157532865769537548) (lf 14966972615) (lf 14966972615)) (node (lf 136905641074869) (lf 9076689873965052117004) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6715326495144419672198) (lf 981894675969933347) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 9150422822457658785832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1157516373765963798) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025498824769596) (lf 882787994900283412) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882915351) (lf 7822347307946563190800) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 7896161326730020814902) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1126008769299300422) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 9002893895968383074326) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325701) (lf 3490125) (lf 9224317900536851087428) (lf 92919001325701)) (node (lf 792726454291169416) (lf 8043537106642709839900) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436416071) (lf 9372026973210245202010) (lf 5436416071) (lf 5436416071)) (node (lf 197919609782312) (lf 9002650696090946486284) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686383) (lf 7379508364282998194206) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 725164211931660302) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1107963581577723918) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972878685320454294) (lf 1144052856904466556) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416622761) (lf 9371909852132142661672) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 882794047985975322) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 891802890870751252) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 7379409281792660979736) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9371846811632964010042) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 7305541231908302716936) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 9076536759274302636058) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812062219) (lf 3490145) (lf 1812062219) (lf 1812062219)) (node (lf 11879686309) (lf 9297969746852769595420) (lf 11879686309) (lf 11879686309)) (node (lf 6107553869) (lf 1157502079175065608) (lf 6107553869) (lf 6107553869)) (node (lf 17114734823) (lf 7748308127873434304524) (lf 17114734823) (lf 17114734823))) (node (node (lf 7674638256168252850312) (lf 954846689523687448) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1482805) (lf 9150485867354883948574) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 1157559254183215118) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950812216) (lf 9224065669270903930894) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87421711769747) (lf 7600761199080276983824) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001394393243) (lf 9298239971626505338924) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 1157516374705487908) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 945864778902454292) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681447600162) (lf 7822230218754297856024) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548473) (lf 9372026955618059157562) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 891787497707831304) (lf 778333) (lf 778333)) (node (lf 3506473) (lf 9224263834251578359834) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 13221568645) (lf 3350935) (lf 9076689887159191650340) (lf 13221568645)) (node (lf 96218610196615) (lf 7896161310237346398232) (lf 96218610196615) (lf 96218610196615)) (node (lf 178126521466949) (lf 9372062992111659581512) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777825) (lf 7748371176069194350600) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648401540) (lf 3178869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702671) (lf 7896125283639350624284) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 725157614727577612) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867093) (lf 7305658327697637818380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 1144001175226703902) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639143) (lf 9297969753449839362088) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269854716100) (lf 115457378631700) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204578660539) (lf 9002902898769591320590) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736280084) (lf 7822230214356251344912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 8043744285419708792884) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051418) (lf 891820489163980868) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3457297) (lf 7305649325995941199894) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3227975) (lf 9224263840848648126502) (lf 22541666230281)) (node (lf 26940786647049) (lf 7600770212876601507868) (lf 26940786647049) (lf 26940786647049)) (node (lf 179226167328839) (lf 9372026969911710318676) (lf 179226167328839) (lf 179226167328839)) (node (lf 2023655) (lf 9076689871766028861448) (lf 2023655) (lf 2023655))) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288719401) (lf 9372080982320913285148) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 945844441829752844) (lf 1712209) (lf 1712209)) (node (lf 1117027413064843444) (lf 9224317869750525509644) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7896026205551489900678) (lf 981896882039767116) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 7822320299542938452008) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 945844442500841494) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 1107967979624251412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696838159) (lf 9372026932528314974224) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341879) (lf 9150548930943806783542) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1157560358258262098) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 9076689879462610255894) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3195219) (lf 9002956972751445442630) (lf 110511187435657)) (node (lf 12550791341) (lf 7379472334386467536924) (lf 12550791341) (lf 12550791341)) (node (lf 4899512329) (lf 9298276037806919712880) (lf 4899512329) (lf 4899512329)) (node (lf 16175112365) (lf 738667307118788620) (lf 16175112365) (lf 16175112365))) (node (node (lf 44531361882121) (lf 107212852977692) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879653521) (lf 7896026205547059920926) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 738668412871671822) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 7231799294908138962958) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 17044376608779) (lf 6862873421732043227152) (lf 17044376608779) (lf 17044376608779)) (node (lf 16711622825) (lf 9371927866530652176424) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 1157540563290570778) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 1125990074983677972) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 6641584554839210524696) (lf 270353) (lf 270353)) (node (lf 516145) (lf 8855364999165921312826) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 9224002615577585745928) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 7748380193164053757978) (lf 3178789) (lf 3178789)))) (node (node (node (lf 24740957921293) (lf 3195235) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 7896026204447548293148) (lf 11611185293) (lf 11611185293)) (node (lf 6107537419) (lf 141296371138568) (lf 6107537419) (lf 6107537419)) (node (lf 17114734767) (lf 6051225687487578062860) (lf 17114734767) (lf 17114734767))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608667668) (lf 7896161313535881281566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 64327135158293) (lf 1157562552718147598) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315055288) (lf 7748371179367729233934) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008776339) (lf 6198817656675055681552) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845889723) (lf 7379508373079091216430) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978075) (lf 1157533966891794468) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 1098993765584617492) (lf 3482023) (lf 3482023))) (node (node (lf 125905692598437) (lf 7379535382582227583000) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515697) (lf 9371864833728054919240) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 6051207670890045292552) (lf 761937) (lf 761937)) (node (lf 3522861) (lf 9076897047244492931098) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 882795696314450053) (lf 3473729) (lf 9224317882944665042980) (lf 882795696314450053)) (node (lf 819750800968704134) (lf 8855419023669752184856) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747289221) (lf 9372026965513663807564) (lf 117111747289221) (lf 117111747289221)) (node (lf 876579) (lf 7231871349203642138632) (lf 876579) (lf 876579))) (node (node (lf 1171471) (lf 3342709) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 8043708243428550230044) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 725162012774154252) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 9224119711366920847372) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118207768879251) (lf 981880382318559267) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 7896026211044618059816) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 135250735710228) (lf 65426781003847) (lf 65426781003847)) (node (lf 138555311210682) (lf 9076743918260092289038) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 121506572230797) (lf 8043618164838932889616) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1157560357318737988) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 9224110709665224228886) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188972293469110281) (lf 3162443) (lf 9076897053841562697766) (lf 1188972293469110281)) (node (lf 101716168335525) (lf 8855148809891132719132) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023109831) (lf 9298140915524447191126) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 639588114242846732) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 3375485) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288702993) (lf 7895963155152276619294) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 1107974028415385612) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 675618010907705358) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 31337759285257) (lf 981902372551442467) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 9371846801737359360040) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 1157560354231730198) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093889002893308837950) (lf 882790193923571732) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 86441664369572614550765582) (lf 6862891440528599253016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 9150666024534118629430) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 1157562559563251828) (lf 16980353229) (lf 16980353229)) (node (lf 3277083) (lf 9224317875248083648534) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379382255801213173892) (lf 3342675) (lf 9224480031222948347974) (lf 7379382255801213173892)) (node (lf 1523884) (lf 6862972507520915324956) (lf 1523884) (lf 1523884)) (node (lf 114912455614601) (lf 88519813898248) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980418765) (lf 945832893064839180) (lf 16980418765) (lf 16980418765))) (node (node (lf 82209907429036952849055752) (lf 702640709056036880) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12282405011) (lf 7600896314765679738910) (lf 12282405011) (lf 12282405011)) (node (lf 185823505580115) (lf 1157516373229092878) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050661371723958) (lf 9224047654872394416142) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 50031738724379) (lf 7895891089861657165840) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624193450011) (lf 9372062974519473537064) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 1157560354500165658) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 1098969576328445972) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 7822176175558769311768) (lf 1319057) (lf 1319057)) (node (lf 1056825) (lf 9298122885732774887482) (lf 1056825) (lf 1056825)) (node (lf 17114587355) (lf 7748272096877392019464) (lf 17114587355) (lf 17114587355)) (node (lf 3326245) (lf 7305793443383040573466) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9887652997286160605194) (lf 3342691) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1417357) (lf 7527109337371195686940) (lf 1417357) (lf 1417357)) (node (lf 7181295627) (lf 738678858701897736) (lf 7181295627) (lf 7181295627)) (node (lf 15503843503) (lf 7748326142271943819276) (lf 15503843503) (lf 15503843503))) (node (node (lf 29139004497941) (lf 963856087935901724) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 9150566932148176764958) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 90170758299668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979483) (lf 7231871352502177021966) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983952629915) (lf 7526983229984559317008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 9371873826633658515502) (lf 16845856923) (lf 16845856923)) (node (lf 8255135827) (lf 1157562554194542628) (lf 8255135827) (lf 8255135827)) (node (lf 3178761) (lf 1126034055449444372) (lf 3178761) (lf 3178761))) (node (node (lf 810742502202318980) (lf 7600959361861928157208) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105521) (lf 8855392028460266979400) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 9076473698983914684424) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457327) (lf 7305658340891777351716) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c3ad866b0eaa24e43ac8c211846307c5c691830d3209e48c2c7570eb619ac1318d7b228618b46ce86430c8a104c53d81eaa3071d6c3ab862b0cc946063e388c30f5d223e3bb888ea2ff1a54185517d87f60fd41854b099252043c3ad87590eaa2c24086860708020fb40e4917b81f2458a584cb050c862c228bcc4050eb61d541ff83fb22f6190c324917916b545ee202875b0eb21d541ff83fb18b2191c5af9179a2ee00ac008801d002e09528bbc3ff07f609341299173802a41fa8b7c61508020fec0a7916122db03d4008516b81e600428aec4190a2d2f161528226978710d420a8bc1a11a20ca5d8c4190a1d2eb61c7872e970b22b4593c8c31181103e20788310fbe07ba53dc7dd105f219441749298eaa1d645e1875b178224a43ab86190c2a19143218b27175a29ec31586670cca1ac48b7841908c529ee53d87550eb62f043ac8bc30c862eb43228b2712520fec1fa80fd05d22e14317830a970b1d6c3ab83ff07f6199c0f98255009245aa53dc7550eb62f043ac8bc30c862eb43ab916d22e6199c3328b85093610643ab8755178a1d645e18bb10d2e457453d4b858eaa1d6c5e087591786191459383fb07ea2e148bac1f3061545ce8b687550eb22f0c3ab8bc50c2a183c316850d17621a5c6d991711b391ede3bd87b6970b1d543ac8bc30eae2f145c286991b661854307850d1b3a2ec48b8c4f51a3945b63aa875b17821d645e18643175a191459389290eae186430a862b0cce45b4231916f8eb21d5c1ff83fb0c521acc32081f3049945b63ad87570c5619943aa8bc10eb22f0c3218bad08321ac28b5c053002145a63748d20a2cf104c413c621104e22d443a51658c5e199a53dc75507ea183c20081a714f632f468e81871ab6458e1bd82eca2c3185420083fb029e008c0a9515d997a1d548af915d14f5457e307840107ea069a8aec0f91ab6061c68e515b86fe03e4176509b80e2121242dc63321351da6001885b11161da28acc6370d05455e3ab87550e3545561bf817aa2a718e42235151838205f28a7c6190c2a006c009846ca29b1f843bfc8b50efd435e3f490d70869452e29c8446a29300c4223514781f600428a2c2f503dd450e3ad87570cc9450616881f3049529768a08389070a29728a0ca5507262a2a2e4c7510a9e17242ff4447880e111a89ac4cf226944ae895819aa27f1d54342513d87da181c0e5417382e6004289dc1db034544e60ed839b077e100a89bc4eb0b25272e05480a7139544d620c8464995f32b465784029a0310642dc849c93d7340467f840293a3274405289eaa267206c1f15131880a10aa892d12507c544be203843d002144b63bd8872a25717fc3e388c310d1444e8898192a253230c3f842f787560bda430c8c310c121be3bc886f0bfd449e1c9884f8b5609b424987f510e2213a892c819119b233c46647bb8f761e9645b87a4a243160480f42f787060ccc1f1912105ed448e129803308d5448640188c31035447e2b686f6a23b05b442c87bd914a1ef26b9cd731ae2100a88dc2d1073e07cc653cca9194e100a88cc1dd2216185420148059162201288bc39f05a2100a0a5c1dd029507160ec81c4a22b106423651138f9a0f8c3bc88209a0b340c6828402a22307640ee89c8a21f18ec314510d83ba15bc0a8510b83ba0542862c1d9078607123f1d0c50fc544264218858a20f18e431451058c6e18a2881c8a50f1d440614590faa1ff1d0431b86e49027233c40950fd81fa3d4287dc37d04c1110620384408e7f1d342ea873ea1f31d3c2d783e30336206c87bc8c30f8d22e642c88a5117143d613b8092a1e718cc3144851919e2142878d0b1041d43be43b8620a1db03f472f50eb8c6e1b8a874c7e50f4f222c3d350e78c1e181c07e80f90b2943962c190cc965b1d6c3ac8b2f1652190c59650e38eae1d5486050e190ca20ea86fd0a30fc143763b287bca1b7127c83950d18eb61d6486847718ee21fa286cc7e9086e435e3b8883c8ec71d8c41a84368f1b22dc3c64c93845208d41168c931afa005410150d58ed2000a869c01700212efe3ad87590c8e19245df50d18c8e192462150cf81ee0042866c51f219710dc864c4e1218f20d4862c8b710ad210e4528842a187105c3afc8270ebe1d763ae80028fbf1dc43ef50c186fa1c6a85fd08d10a942ce3ad875721654206001908103dd1e7645a879ca17b01ac0c3816aa177008c00850b98046094a42ec86510b921ee43d8620a16f188426f887b90f642d6445885aa16709e433350b18c421f8c45b8876a15f08b410850ad80360042855c1031a3942a60c3810aa14f141c35850a590f61882851c8b50fad42860f187668f0f22d43c35071a0e2210a3b2c8a50ec9427e02380eea13b038401080c6a1371d643ab83090d6541ce8398488908f21944235099845a35ca84bc22d1af51d9e24388430ece42563b28002a0e741cc42150938912424621b8841a0ea2102847c83f211b22d4413508b8eb21d5429b86dca11303f41765079a0f21f8a3b6c62110fa1dae3b6876b0005421e07a908580520042841c00321031f5c45a875ca0ff0084008507d886e41ee41a90798ec61d863b08002a0ef21dc83ac8b7106941ce3b3887990f21882838c8a510f141be45b87e2a0db1d6c3aa82a50d0941ae0f18212a0d30ca431f86dea0cf0ffc1fd82150499) (ReplayFast.packedGroup 6 0x468a028c6150c1e216c28b404f8eae1d543ad8c5b072a074c05a875918b2186430a840107fe1ebc0288b9f009e28942ae8345028a050c01a810101e230dc4db803700722d6c60980b703ca07cc5b8807708da0afc205841903fa130442740b787fe0fec12a404f8eaa1d6c3ac8c590c2a10041fd8153009e1d543ad894b22dd014640d87d10f5e1d5c3aa875b18b60e540e980b50eb231643a5861908020ffc19f80b7144a01442f8854f0ab23114609919b0242048c5828929076a0f8c0df809f01da26dc08e875b0eaa18541fd83d7058603445ad81bf00b62c14090910a823b1d543ad875918b201442ac8c130a9e31142f887af016e289419f881b0fa21d5c62d839503a602d43a58ca10242048c5828929076a0f8c0df82c301a62d6c02d8c6e80a31d543ac875b18b20cfc3ab8c5b0d321d2c45686ef0f5e02dc512861508020fec0a9814f009e085c08f811d188a1b04494404f80a2013c59f4217a2c2467a05bc33f03a6157407f8142816b1d5c3aa875b18b61d6462c8075102228940ea855d068a02dc5cf82171a4e085c69587550eb6086c58280b5102228940ea894b0c1e10041fa81a302aa05cc63d801117de22fc0ba83af0efa313c3e785cf037531ee3ab87550eb6316c3ac8c59016e2e7c34c838f1a5602d44a5874b02e600445f78175189e168c383872a85bf07542d780ff2319085e3ad87551022289410d8b05022231140868d2b042e02d44a586150c0e41a483b8546816f1d543ad8d2b016a252c4088a25042e41a400880f501fa0b7c63d80b71251463e3748d5ea2d345a468e50698eb21d54834513f83aa463a05bc7550eb21d6c62c86150c0e34fc2a380b6a25f1d643ab90a69a5f0f8c0a2881d0f6322c43d84d2b803234aa10dc0b50eaa1d6c4a590ab0022006c00c8811144a1d5c62d875918b2185430783fb07ea34bc10d50ab8c0e10041f680f501f20722697c85b1a570ffc1fd8013229e09548c24d27956616bc07f918d2302050a647c81d07c51ad6647813d1a3909ae307840107ea05bc0d14217816a1d6c3aa894b04d645b43aa875b1022289410b80b5129609ac008875718b61d6462c860f08020fd463d8b9f0d321ad468e80ff01f2068c55946b59022085c3aa875b144a02d44a5826b002231ec3ac87570c2a183c35a86b30c6203f42874c7b8eb61d54303840107da0b7c07c89290392043c582426b87fe0fec00c80130496453c8c2421b8a2e0c2c61b90ab173d085e13583ed042e02d43ad8755199a181c20081cd160a1d6462c8811144a0d142ae81d512961d2c01a8013028a00443d787b10ee61dd43f8881d0436349c69583e304fe31ea695c7570eaa1d6c62d838f07122e7c1708bee9a4f06c407c8d2698f71d543ad8b7107fe0fec15e824d16b509ae63d8d2f0eb61d541ff83fb04a609aa5c1c75b0eaa18e4342426b846a2d6a10dc7550eb601d43ab8c5b03ca09dc5b8839304d5085e15587550eb62e0c10b809f0eaa1d643ad8c59102228941a2855d03aa01d401a80e1028a26dc3d882b90eea1e5406c4217842e09dc12e421798f634bc3ad875507fe0fec1258d2b04562d6a05ac7550eb6085c05a87550eb21d6c62c861908020ffc0778047008a2cfa10bc7550eb626dc89782170092304c2628025006a0ffc1fd824d03ca1d543ad8811144a075403a875718b609dc5b88393057e099406f87f111861e4a10bd12f0eb60ffc1fd8253042e086c89f519d8eaa1a0a897c7550eb626dc0058005102228940ea807516b600dc161919d230a46943ba879501be036425d809f186244bc8d051a5806e1d543ac875b18b20d142ae81d50c3218543d88145021a11ac00580050eb61d54303840107da44bc0168c3118e607340538b04a33b1d543ad89b716b60b0c4088a25006e002c002875918b20d142ae81d500ea1d5c62d874b0c321854307860708020fd41f680210046009c0128067039a2c148ce80df0f2a1dd43d888af028a4694088810f0d76311449486ef0a8a1a5c34c8463186e2e7c20c84e305ba02540c181a2a33b1d543ad8619233946a60ea814701be469e3d888b10f2946963ad87550c2a181c1fd83ed0a960cbc62281131251468e2c28c4ea3431d543ad861907fe100407789b7233b181c25d84b5186120468b0919b01ea46723bdc77b102146768ce919f8eb61d544a580109013233c404519d8c2a10041fd801302a5466e20083fb0c2a053a8ccc8710f69465e2258d9f0a3e366a8c6c39503352eb634c8bac967f1d6c3aa8b3f0c86463259fc75b0eaa2cfc60951958bfe464e3d888b110d51dde3bb8796a323233c3e7518f828e46040cd48a3916e228a8c6c64916b5462e3198204967f191459f51898eae1d543ac8c5d0eb6316c30c861508da461e3218c18816f1b0462240b5816a02dc34451858eb61d643aa8c5916b6192460950ab8d3242aa891c41714f607b283bc0fd002141c63bd879a983f03e40084c1d81f2068a218c43117ef41dc31042f98ee6200c17c4b8d8c3218541ff83fb0092448a49cc8750c41103e3109071090907f68c18b8d05de1d5c3ad866b04c61d5449c87591842308c60f86190c2a183c0fe8697183a46148a186230c5a1434374864317ee118c8458d9f081e35f28c2c7570eb609e433541fd971a1d5c3ad866b0eaa24e43ac8c21183e46140fe8664971b)) (q (ReplayFast.packedGroup 6 0x4c00847958eaa1d5c3ac8c5d008e461c3aa8757156e186430a8795032e11aa3cac7570eaa1d6462e879506860d145b0805b14511e5622e80350ee61a543ab87550eb23174023874b0c2a181c4278a290aba19145b0805913720b1c26387950dde1aec2a18c4910b6308c20c8c390202346440d8d1090b7074c2d6807901be1e6c3cb8825112221cc3d985ff0a4e05123cac047098e0b1c3ab87550eb231742ae81d3115e22cc45888710f2a1ed406f814700f2040461184191871213e3ab87550eb23174023805b109719145b0481b8eae1d5430a86070d76147c2a18c489023098c04d4803929e00423f8c6431832065c23147cd983e068a3e3c64718311ad62d7918d0d6a1cba3bec53902611de63ad87570cd51dd6203801708ba10a23b9c631225d1ad6464854f90e21f3217fc45d00c509962039106843718c431441fd8c5618a205ac0b5155e2a340b28a44816b02d4575815b17d1065e203862b220d035e3ad87570c56199a05bc0470eb21d545f98645166502d60af81591605013e31c8682808f1d6c3aa860f08020fd405a8047034e2aca023c0b50eaa1d6c30c840107fe0fec1fa83ed009e043402380f1223226dc51280b703fa01e4637813d193902de3aa87590eb631641ff83ed07ea0fec027810d008e44645128619080202d407889b70eae316c05b80d70d2e1a6461b8b9f1a02304c8c2803918de01dc8ba8b7081af02dc3aa875b07fe0fb41fa83fb009e043402391190d6a289205bc619016a183c24e862d0eaa1d643ad8c5907fe0fb41fa83fb009e04340239119144a0d142ae840101e226dc3ab8c5b072a16bc0e9874b0c2a181c34a912f0e5e23043b98869115a1bbc35d8547188a148c2938cb91916035c2ff4047809e04343ab87550eb6316c1ca85af016a252c3ac8c590e96186430a860f0c0e0fec1f6803505fe30dc2a78a250aba0d140238695016e07f4680849d1826141c584872f11822cfc3b988ad0dde1aec2a3832f188a009410c85230a5211146d340b78916460c023c1d30eae1d543ad8c5b0b5e0e5401a82ff186e099410d81990a9e28943ac8c590aba0d140cb80ff173e252c30a860f07f60fd428885170616005c31a80fd016e07f40238428816f1d5c3aa875b18b616bc1ca803505fe30dc132854f144a1d6462c855d068a065c30a860f0a2203fc5cf83fb07ea03f428b80170616074c10d8199016a252c30c840107fe106405b89b720fe03b210dc7550eb600d417f8c370a9e28943ab8c5b0b5e0e54132875918b215741a2819701fe2e7c027810d0e961854307860708020fb43e687791192086c34a85110a2e03f43ba81fd0832304c584872d05ba2fbc3838c4f09c631140888b0522f207323bac7570eaa1d6c62d85af072a00d417f8c3704ca153c512875918b215741a281970c2a183c10d869501fe2e7c1fd83f50616145c31a848b2285086e3e6877911921d543ad821a832f074c0cb4265809e04343ad87550c2a181c20083fb07da05540e48b0502b2056c5f78265189d0bfe027810d0eae1d543ad8c5b072a16bc3ac8c590e961854307860708020fec1f686970aaa1df40aa81c9160a056c62785970b261bec26c872b118a1dd443184ff02020bfa3bec7550eb21d6c62c875718b6013c08683950b5e185420083fb05fe15540e983450202065e0a39181032d156607c81808a9f013c086919a84cb099417fc14f144909963aa875b07da181c027810d08020724582875718b61d6462c874b0c2a183c2ae83450222043c622892909c6151c2ca86bb0df6099434c82dd173d09961ca85af0e562e14377421786fa1652028c4e30a1d013e3ab87550eb6316c1ca85af0eb231643a583fb07ea013c3b988c100a22eb4397917f173d01463ab875b0c5e19943ad87550eae316c3ac8c59072a013c3b988c10b5e1d2c3978697186e1a5402886150c1e457208ed0cf0a1d011e3ad8755129601e44db804700210146027877311821d5c3aa875b18b60e542d7875918b21d2c028811d186d048631a842a80a3014400a87550eb6252c0909185042e2e7c07f916f1449085e02881e5009e1dcc3f887550eb607cc1208b71042e216c3ad875512961854307851101fa45da10bc7570eaa1d6c62d8395016a186420083ff01da26dc03b82bf04c90486028861907fe100405a87550eb61d5c62d85af03a6013c3b987c7231a1d6462c8395100607940908b9f016e26dc07687550eb6014401080151296004407a8cfa816f1d6c3aa80cd00ee02dc5b841218d320cfc17f40b7802a07cc030916100cd014602787730eaa1d6c2a78695016e085c3aa875b009e1dcc0908051186d02de3ad8755024230dc30c83ff080202d407889b710961d5c62d85af0c2a183c05b8517081610640fe80790982124a2a7c75b0eaa013c3b988c104371d5c62d83950b5e1d2c39740b78eaa1d6c20083fb0c2a054c51280ff173e18641ff80b501e226dc6099185016e07cc03b8b70842f304c3aa875b0c320ffc20080b501e226dc30a83fb02a631dc01c8a2482431d543ad88c10eae316c1ca85af0eb231643a5811d8d2e1cba05bc7550eb618641ff8401016a03c44db861507f631bc01c8153144901463aa875b0c320ffc20080b501e226dc02787730f8e1d5c62d83950b5e074c307860700a210640fe8079033205548718cc50b2e) (q (ReplayFast.packedGroup 6 0x2a45664067835602cc00187650f1d0196033800500c91ed601c82bf00ee46a23cdc3a5034d1e6616980ec88d3135c16d80ee88cf119c30984688f2f132425a4795899e16cc30e45c989aa03b22aac2bb0d1d13ee3ab83530d521bd20d3c1db034d139e09c813300460d440a944e581fa13ba25fc3950e5910f6316842884d718b421641a38052030a0c8c1d3072201dc0cd4175800643740b34151868a15742ff9193028502762b2814e80b7008c8b6404987ea0fec307861508021d543ab894f0f2a012421e809d1452145c0a8805b1872069c55b810517460c2c00a916e813b05d402dc09d087a008402487950eae1d544a7805b1a3a004400a885a82eb01243ca87570eaa100430a860f07ea145c0a881a709f505460a8809d013e1d5c3aa894f008e100430783f5087a00d401080e1002226e40c881d7058e131c06e8ab70f22068c0b9826b02ea233c0aa8bf5161631543e783af0b9e06f221ec04923111076014916a82a30124009801902a1064602487950eae1d544a786150c1e145c61c805b0202213a02dc7570eaa1e5430a80490c1e145c61c8d1d1a1a13cc07e8d1880a7435c1084049813a027c3ab87550eb231744a780470802186430a860f07ea064420e8c390aaa190c3228c1916c211ac024805900a6016c01a88c1002226e451481d7098e03741a2879711221ecc0a38101183a2ada20ec191013a027c3ca87570eaa1d6462e894f008e186430a860f0c86191460c8b6108d6106420e804900b200d44608c23002226e425f81d701ba1e6c41288730a2213942738c4918aa16842e4442b8c5a10aa0c8c0470eae1d543ac8c5d0322461a0dbc2a304c106463aa87570eb23174023864516c211740c8801d0f2a253c20086150c1e0fd421e80fd01f245bc28881b7034628a427dcc3902022ada21ec45d0eaa1d5c04e802d0322007440141918eae1d543ac8c5d008e0ffc1fd8255109505463ca87570eaa100430a860f07f60fd4185815310b6145c5d18a29087a347204ec151013a06443ca87570eaa1d6462e80470c2a183c1ff83fb07ea0c2c5d1864516c20954126845d00b6291428b8a29087b040c61c41b999de1ba4679411d8c5e42ca04ec7570eaa1d6462e8047080218641ff809d137203bc8c387570eaa1d6462e804700b2212a04ec1910f2a1d5c3aa875918ba011c20086150c1e0fd404e8015023a069c55b815108ba145c21e8c391a3a32f4082864500ee2e8c5b081f316e905463ab8755008e1d648c38c5c823b00d402384c7058e075c3ab87550eb2317403a80df0f361e5c412889110e61ecc8c38035032205443ca87570eaa1d6462e80470e96100430a860f0c0e0fb422e8517187215540dc843d19de367432284fb16c217fc02d8a29023a0d144568144887b1d5c3aa875918ba1e5430a860f0a2e30e40dc84f7087a366c3748d9f0ef318f484541b99a3a34348b484f30c7a422c68c409d8eae1d54200861507f6054c51481b90032027463b803716c206de3ca87570eaa1d6462e83ff07f645a48348252813b1d5c3aa87f1183210041fd861502a628a406681510f2a1d6462e80470c1e06dc55b81011872145c04e884a83731d543ab840107f618540a98a2903ca1e54023860f07ea069c0dc8ab7020203fc61c8ba30a2e1de403b807916ea308c0f984190f8e2d823bcc7570eaa1d6462e804707f60fb46378643006e30645b0841922361de20dccc9d18ee033c66441918eae1d5430c81910eb2317402386150c8611ac60c41b78eae1d544a784010c1e0fd43e6419182a21d5c3aa875918ba253c02384010c321854307860707ea0fb401a86430c8a30645b088c108c6016c02c8053145226e40ea83450aba131c3da80df23521e643cd879710e22094448882110e61ecc0a2810d039a2c2c0888c490a8a064404e9147034502763ca87570eaa0fec1fa8ab7020203fc61c8ba308320c2c0f9809c83231d5c3aa860707da100408681cd16161d2c30783f51932069c0db81b9156e0f8c0c885fe8f6b1d543ab80470eb231743218c190c8a2d8402c89b900b628a446080350802183c1fa8075144a1ed40d38ab700ee03fc5ba81f317451ed602384c70eae1d543ac8c5d145215741a281d50e96051c3da887111261a3a512c075008e1d543ab875918ba190c60c864516c2016c51483ff07f609345128a458f2a1d5c3aa875918ba41a48b44a258f2a1d5c3aa84010c1e0fec1fa81a706162adc07f8ba29183011c3ab8755058a0b1c5b08059137110f63ca87570eaa1854307840b09fa10f242dc7950eae1d543ac8c5d0c2a183c1fd83f50616145c5d1869b187105463ab87550eb231740238151230d10f628b8c3882a318643038151087a12d20a8c6190c2a216c0a8803108d505463ab8755186a216c46089b90802185430383fb07da05440e68a291616029c6398037171a2d824dbc893129721c43cc48c1880218641ff909e915f0b1c26380da915b07340dc8b0a909f45bc514411d8eaa1d5c514894f0802185430783f522d6068c55b8101023a30e23cac7570eaa1d6462e8047230e1d5c3aa8401109e0fd43078795034e068c4a7914f183d216e3ab87550eb2317402380491095213e3aa87570eb2317402387f118322e3442547f18eaa1d5c3ac8c5d0c86011a3cac7950eaa1d5c3ac8c5d008e186430a87f09037) (ReplayFast.packedGroup 6 0x18dc31386150c1e181c582854b0b2e13ba42dc639169120ee21b86c9107220d644588a683df07840f74803911622ea200c4010c0e0fb40e580f30399012631c863b00911f3e05480af13011dce3ad875913251ace31383ff07f6093412980152175139e31386190c2a118c2358127802e42ea024c637024e438c6e08d9103c636b430a86070a861d643ab86b310762c143b98b2316920a2c273830d20d61fa440b887f0f9e2cfc31080490dfa2cb43228bf08f9f438c6e08db70c461d64307860706f6095c2ca8d5f1926160c5998b530c862cea359c1271b5a185430385430f9e200c58287730d65200e8718dc10372200c33f84a50eae1d5430786071852309c42d87010b2a0dec5e948039a7e06e404f860708020fb40e6826115960dec0d58d5e8f9f181c0dc809f0eb61d5430c828b16851dce31383ff07f6093451282528d671d644568b38824f047409344e781ea06e404f84010c2a0ba4176837b227a139a093c6150c0e150c31187590eae183c1ff83fb07da0934093825f06fa0dec2ca8773065e0b7458286b30f9e24a46c38db11aee36a455b822d0dd22d4a3e7c8ad0c0e183c2ca88351006300a3b9c4010372027c89e860707fe0fec12686150a861dcc07a813322c204e23b9cb4b0eb22c2c57b89b90c0e183c2ca8759164a1afc55b8c3c824f0ffc1fd83ed1692093433f86150c0e150c307825722ae1f3c19780f5160a1644313860f07ea1dcc0c08183024e004404781a68ee70ffc1fd824d0eb21dcc45689291b0e36c46bb8b23156e08b435e8b528ee70ffc1fd824d03721dcc4948d871b6235dc55b8b5892532d4428f8dba8ee71dcc5fc84a51b611f3e17680f921ce03d45ab87cf1b76359c2c0892896af2c9455b87730d86011a592cd950622350a456c759164a43444564b498c0e06e404f875b0eaa18645a1c4b50d1106e631d81b896732c94603864516712c860f09122837318e40dc4ab78afe16146ab49298eb61d645dd8bb90c8a2c82023c7590eaa011c629864516ad1f3e3e787cd0eae24a43e7870117792ace3ad8757008e31343808be29007359c2c08dba8373438c0dc863710052a3600e8202942f4364835485b8eae1d546138c290dfe309241ac7570eaa302c60186ff18111dce3ab87550ee61f345f086ff17bd200e1fd83ed100603d419790ab21ce03e430a860710b6150c311875b0eb21d5c3aa82ab0d12098424f82e10d66285c41a8db11b0e369c69a857f0622148c5d94835951a2acc41d883490070aac42d826106f6200a3ebc8b50fae07aa401c60704ba18542a1875b0eaa1a24401849f156e36c46c38da71aa6078c2c180730ca641ca55bc62722ee181c3078595151a2adc5a48b51005236dc2bf8d910c4e2d0c13b90ad1afa465c5acc22d16752d2631391770eb220d46c58d4d164a160c61e864516912d463ac851f1aae2c8c2c286bd169f2ccc607864716a52d0e6c88cc11b6e078c329857f00da41ca55bc83b106a3644559cd8b21ca3532546cdc11b76359c2c090cc90b7189c07e885b151a13ba557d06f10512a3630786070556098443bc37b0b2d216e28c875b0eaa0aac3448261093e0dec42d8db11b0e354c0f1865300e61614839485b90b620d46a6865300e616148494835886e20d445b887703c628a63298620929f194c03985850911216e6ca8d6703c601cc83e41b98c6e339c5a781b919e633ac28f8cdf03c633dc3ad87590eaa183c303885b06f633442ca8583188230ec61e86bf1519216e679851f19be33dc1fd83ed0afe1dcc8738b43065e0bb23b9c7570eaa216c5ee41b9969e337c0f18ce70c461d643ab840107f60fb43b9837b227a253c186832f05ba28a455b86b3042206e43f48817111219424a7c0fd03c6100430a8aaf09ce0ba23b9c0fd19e6337c3ac83fb07da0bb41758773065e2acc5828a29156e253c35e8b3c969f33cc6738cdf0c2a181c28c85430a9603f45a1c1e30eb22c145148ab700a60c341748ab316461afc59e4ab78c4e112c2288ce3156e31ca3b9c0fd03c60984176828b061a1dcc1094b338eb61d646068c4b0c922d420f8c22d03e120ee5a18b328ee71fa440b88ab0fce219441d8cf3086a1b24225877303712bde3ad875918861afc5da4a178c2a183c288840107f6053c30385431b5a36dc6908d3f1b7a13dc2908af7175e043c50b4b4b9686369c2918d349687147c2948d38964b1d6c5924b3f96461d6c3ac884b0e022cb45f586491791212e3ad87590eae212a599cdb70a4234fa592cb4b21a23012591c7590eaa011c59f894f0c8e305a45cc71111721382585c7590eaa011c6238645169d1c1607981c103050126382870b00912c263ad875916122efc5d4864517551dce3b98ce296131d6c3ac8b23164a190c58c4b058c72189c30c861508c611ac55bc01700b52ace31d862707fe0fec126825303f2016a557cce719e61d6c3ac86150c0e33342a583110a522edc5da8a8d8c8a190c0294a45a1620842514c627045a08d466c8c73144b005402d49b9963e19145db499396862d143218b34929f1d643aa8b3f16bd230601481c1019522b63218b4c90b730fc3808c40909f21fc310484b98ae2d643248c109007189c30c861508c611ac3f8c02121a51f3e3ab8929174a1bfc5d347cd8e1a1c1c02447c783c643c23c7c765130602bc4c94765814e)))) (q (q (ReplayFast.packedGroup 6 0x33ee28f843499ef449439e4cf3869e094a675c30905d1339e28c84dc99b31374668c4490a321112666c033005a3bc2664c2f51cb13286417841696e34254620884316e1327627684eb0a56162a64cc4ab1845324e84181ea9917004c0314c7b869a1bd263bc0fd05d531ce2098c6f94f607aa4e8c4a513a210ca62ec44b0825316e28c843498b308d41084b7188922dc2622cc4509d9162e2c3858b0c39315600d8428989f0c445824c49a1463072623c50709d63116003842c988742342094c418ebe104a61fc4a521c210da0cec19d02f530f688484de9877438421a4c399fc613dc79f419f82fa076c0cf861c986f13dc26e4bb58b022ed261ad109091130be21684f109bd30a6188811a8f171e2c4184c27802e11748984c25868a208a611c4590885307611581ea98330c448354c138faa0f8a608c8351115303e420848897ef2fdc21a4c0d891613c42164c0b889213c48984c09889610d2603c8d30e79301622884349807115c7044bfd8dd21a8a5fdcb5b0c412fe6252909109092fd621a8befa18e13725f5c13d02321e9c86a437986d20baa1b7c36f06f12fa631a8b5886f30de420143a98b860ea40d34be18c760a7411e822297bf42342084499893210b25eec4a520f92f4e17786b69793147c2918f9696e32dc42214bbf89e613dc7a64bbda01a13d47a94bbb847207aa5dcc22903d52ede28c849f088d2ed6244910911352ebe42e87dc975b0abc1114bab8d1a1a1a461c4f51185020e06790950f12020a5d4c0f5064e0bb25d3d08f0825086e202821a9747228c3644b9f880e18e48794b8d911e1a3a5c2c4f309b9234e43788d297070c343644b758c6a00742164b71893e12125b0c37f16bf03e41754b5b90ba13725acc01d040d27462428449091610a24e5c76120ea10d2461c4dd116f42fc20b48b588ba009c02f48b181ea0bb2452c49f0911226e2c084e0912f129421b48918d1e223c434488b8d96138439c85730e41074e0e9912a9107074c88947b5898a1ed2215c405085505460ea81508d6b074c35a488183a643e2438c9cb13a115563a9855485ff005c17f44bf8e9e12fa432c7511759214e0e9918c904b0d3c88b419983a606620c9c1d3032506560e981948337074c0cd473b8e9a1cea39ec74d0e7903660eb80d88ddf1d4437747298e9e1ca20f5c1e103d507b60f081ec83d307840f440df83ae037a06dc1d701b5051e0ea8146828707540a1414583aa0512395c74f0e551cbe3a7872e8e4f1d3c393472d8e9e1cb2347c7530d1d1fde41287f6902f21c442947d590e21f52001c81700051f0e40b87c28f57205c3d547a3902e1e8a3c5c8170f151e1640b87848f8321943e047a990ca1ea23d0c8650f411e0e4328782909b224442647ff91221ffa3f9c8910fe5218e4588862901b22c440648159186205243ec88b11351efe44587be8f3f222c3cf4789914a1e22439c8b711051e0645b878090db22d444b486b916a2202310c87d0c4117fe43985fe90d321b42ff486790d617fa410c8690bfd207e43385fe87c720841f1476f903e0f8a001c76f00052d5e3ad804923391e6e20290ac837707440dd41bd83a206f206ec1d701b908460f18210841b078c106420f83c6083a0dfc1d1037d023e047879a8f2f17743cb4b518eb2447a3ccc1df0f3117260ef85c889cb1024272409d83ba0272090c01d024110f6202843c84d7101413548af83ae22ba5a7c1e122892d2e018914a9693159c89a4b43869e450259dc4cf1a012ce600c90f481e3077c07840eb83be03aa074c1df01d103be0ef80ee8853101421440ed83be03b20d0c1db034106960ed81a4839b07640e641c983b20722213c405084d10b6202842c89d7102427544e9881213a2212c4050849111620384448887101c22144ed881213b2277c40909dd054e0ee8152829b07740a6414f83ba053a37cc7590df11bde3ac86f68deb1d6437a46f38eb21bca378c7590de1071e0ec81c6839707640e547498eaa1d2239bc7570e6d11a60ef846896672e0c3594b2d8c7641b240ec3e3103a1fb645887ec90eb1c8c38f482387c617fc89688228faf18843eb8874903320641f14b2587c620944114b0b8c7212c401684469613038404b4b0583c642ba4c9c51f1325233e14582608ff3233c3fc4af7a0ea1f62565c1e300a528a6131825e93730dec13049938afe432a45dc06f0ed122b613f825e914f0a8c015822690ff0e04130485b861a0ba23f4c38122ad1dce20486288d6701243ad87550c32181c3418685055612d233fc30b05d5139e83d8432837314a421b4049809203f40dc86270c2a183c30383fb07da18ec31b86390d660cbc2a582ed09de438c43b406780de019a109c7590eae305437f8c0e837318ec0dc885b042618e46c3867f21c6139a109d0e30372216c31b82130c7236b433f84e789ce12943b944e7809203f431b83fb07da2c14453832f22c5084e02480fd03c60fb442d86390c6e19fc14583fb115a0dec176830d065e084c27387e90ee6205c43f90e303c622ec0dc48ad90b619fc87188a70ee618e414588ac92531ba436448ada1c606e40f188ad061a084c3f4881710fe22ee2528a291b6122b630790e30c0e165c59181b90eb22c2435f84a51b62354c2c28b4e8ee71d6c3b988ad0c9219145fd48ad8eb61d64617864717f9229e02480fd0c72) (ReplayFast.packedGroup 6 0x22062cb84ec90971e3405847e9845a1f1a3ebc37b04bd1eee193812e8ef3004c584475b8b02137a3acc07309111d5e22484148d6713cc20a4647905e1052322cc6f08291866145825c8c2b06a414580ca8c1f06ac037816d0f76046a303c0f906f6060a218c0250021103e37f8aea87ff13c420a43fb8d7a10c21fac03308890fb613b8019040504761de873c80af1aec39d4049802e10a2023c6b316ae12c4023862d0eb61d5c33386450936122c08e8b2d093e01240f083ed19be01c402b840e87db2d5c24f811d165a19142458047093618b4024875b0eae199c131822d01ae015e32990e3110101266b78ca903c601b4207865321c635fa023c645023a0ffc1fd8b2d049a1acc20380470892012430c860f07ea0fb424e80571ae6115c64080270026444c222405780ae19142458b2d0d662d5c2588b330516186430a860f0c0e1f5c0388ce319de337c3bc87e10ea91916023811d07fe0fec596824d0c8a11245918b330eb61d643ab866b2256095c4408b3f0e02191c3218b2e8faf07845ab849f081e194c3eb884b0ef21fa2425c05721c636fa3f4d0e31b451f5e5968b57093e2ccc14587e1107e120c2b991250eaa36523bcc047023a0ffc1fd8b2d049a19141fa83ed2146423420b84fd0d3a07b41168d048eab08b4107464588921d643ab884b0c8e190c5ae433f85ea07b206bc1e10fad015e3ad87570c32183c31580d7219e1992023cb3300921d643aa80570d6604743bc87e9224a0cfc4568645179e1b7436f851920ce011c6dd8da3198a13cc2488413217e1372322c33f115a015c3f491250d66101c08e80490c32183c322849d110718b43144645966601243ac8755230636fc36f9067008d0cfe02b86b30ef2047459980490eb61d643ab87550c2a183c12b80d70cce18b436f850d20ce0b8c19f864521ba367468c8d9b09ee3432322c75b0eb2300459b864517fd1fa635987790c1e181c2c887e90b251d2e24f8a1680af438c02b874b1b7e035c440c26316660a2c08e8b2d1afe36543e6c22d03d6437c107474b80ae3704599828b0dd204745968d7f1b2a08b4328820f0cff1dc44444401861a084e17782e8816f0e0445640479566011a02bc2130d66047402b833f07f60fd40cb867e808f02dc3e68046867f1acc2038b330eb61d5c30c86150c1e095c3358667083611b424e8173804e206a02bc11d04261bec599875b0eae186430a860f000e439c49882570cd6035c333841b22fa11b424e81730126038402c840100ae011c1bd80fd156d05ce00580070d66101c30783f502e644ea02bc075006a1d6c3ac87570e96024c02c805711021bfc19f8b5d17422dcc62b8ab5160e289c162838b0676056c1de80ff11050cfe3ab8a1f1442294c4f28b170b4a0e4419f4a218eb61d5c3228343173a288c558838b0aba03fc2d2913e943f1d6c3ab8b0f0c8a2dba440c75b1102288450f8b6b0c8a2c32510c75b0eae31343228b54943f0e4c50f8a4f162a278c2d7833f867e288250fc64506862aa450f8b990b5e28862ae80ff227d22063ad87590eae312c6288b5315fe2aac5b68a2117360b141de8391067a03fc44049318df6439c08e86b307fe0fec456915f215624c45598b2d04992ace3ad87590eae2acc3e686ff17da2fc43228b3095671d5c5598bcb0c8a2d543808b2a97971d643ab8c510e022f92498c19712621d540bf80b5231e356a498c7590eaa314c3e68bf284272f3c5e687590ca6084c6cf811d0dd224c487788730ca22cb484c8d828427194c5e686fb0eb21d5c3aa860f0c0e32f43748c15182e1c041098877179532f608e875b0eae35f40f08621105e104c24584910cd609fc6604bcf8d6618b42038d7a979b45043298bcf03c2213c43c89390fbe210c8468bcd1b1a367431691430916126c243806d197936363ad87570826122c6c68db3a25a19aa5e6cb330eb61d5c2b98bcd0afe161412b8db31ab619ac33380fb091618b427691351b394506359840722812f363e687570eaa2f328a0c62b1af701243144bcf823a35ea5e6cbcf0dfe2f3289ec1e1221544d62788410a15b42b4347512f97de10da362c6e90d8944b613181eaa2572ccc3ad87570eaa19ac12b871aa24b1d5c3aa8718a247200c388511f80de1daa88dc4f309b544660138444a22f09fc12e511387f60044031811f823e0272885c827082943e63178628a1eb2c9c410408782f6021c0614cd199a21942878c57f09c1437668c91711b65346627984fd1a31020e0348082a1af07ac869c7d921a341bc10850cf84fe1272859c8730ca141e683c8210a16310cc857c785107942b644788d0a13f112c6395097804a088a849c44b1885423e5e08432988710cc6218832a117112c8b34d8d83ca425c5968d8ca1070d3437b50778b62165a836c01d085141a601982269b7b0f340e54db78ace157c2204ce399c2338c30e4db18b1e03ec2764dad8dd219326d4c0cb018a0b340784da78276018a6c8cb272265362e29184dc9b0f13c42b984ec9aef061c04287892129359e18882109abf14646abc4f109d5354e2c780fb09dd35360e480ca9a870e7c16484029a7f18e42214cb9997232dc2014d399aae35542014d358dd21942695c4f30d491a8637486a09a4f13cc7af4379860a0de2690c56b029d347641a87e49a2311442194d01861a0842614c5231851)) (q (ReplayFast.packedGroup 6 0x241e236844491cb0f442f681ca91c7113462148e191c6243448388e091c7247447180af11c9247605289071239453e13b914ea2db09e412e516b869a100a8a7d14f04b945a616680bd01d9459e2ef87170e9117a62f4916387961d228b0c5db0c3a15842af81208f2b176c3ca515f8922104a8aec2790c5e19b28abc5e71b79241e05480a7120d453e154825f226b006413b83ed221244d410347598c3e160461e8758a29715fc26f5147800a44e612f825d0406081c8958397227144d61cb9134a28b2cc420151438c721a1a8a0c3810e3d44e61e091358596100a896c829082944ae103834f0405449600a82490409444e22b8412a21309dc00c83ed069e081a873c00b005213bc27690e38abe152a3e1c7c310912ffe0198bfea1bb00ac31d82af044d42ae2dc861ca133150409a50698066111a833c27504bd37061528d9c929b0e5c12f49418f0a20c2493c92712821b0c4a64dbf8c8241a26ddc13d0085368e3748c150ca135ce2bf8d729b3f112c20a4d0d854600ac31d8d0d036d3676130839904b9366e14a82d504b93656152825c9b1b0e9412f4d8385b635fe88b80ec903b07840f180370682207411d4d7d8c761a2a6bdc71714ad221641a88848f2b15843ca4d73891244242704d6f854a088a6adc8ad034d350e25784469a330d340fe86f886db0db412f4cc18c8200cc6604d0d844633be12e83bf19bf0d245d84cc184460d2413083bf18ab31541304ca9879204ac64ec5e7039931be152863b18de2fcc1e181cd04ba00bc1138223063a2ec2637c5eb0bda1a2a62ac25d17630b441cc840291ff0a8c01588f58c76088a476c4fd082923ae26f87a310bd237e137825c91bb00ac62848d78c2e18240ef81d903b607740f081e311ae001c00580f901fa03d446e8d4b1a0635ac6968b391956061c47588f5027a04440d58c8311fe336c02f85450872031246ec61707f2077c0ec81db07e618441fe83eb03ba078462b88df11f6237467f8d4719aa31fc0d5805f11ea23b40c38101194e243c5d8809491f734a446c8c7891bf315c0ef81db03c2237c6948d2519f2332c59c8c55193d237e62b81d903ba078446e8cff1a8e327466a48d983be07740128c6e91af077c0ed81e31902236459c8ca9198223ec66288df19be320c65e801511ae004266fc1df03ba1eec6378c78998b32ac3dd8c9e91bf077c0ed81e3019e237c65e87bb19f2061c6924cbd9a96061c68148fb990223640ed81df167232a4660861703b2186c0ee81e3198a352c6818cab1a5a336c65e81870262031401a88eb11be235c01c801111f6007421c8464998b315c3dd8cca9983076c0ef8b3903b207740f188dd1a96340c655818711d623d409e81ab197923760ed81df1672077462b88dd18df00546374cbd83b6078c6a58d0319b6320c0c3801511ae41fa654c1df03b2076c0ee81e31952352c6818cab030e23ac46f88f5197a34b409e81ab1906008466d4cbd801a0014014805b19b6033c6414ca983be076c015802f004a23746658cf91a4a327c63c8c55830e033c46f48dd83be077462a8cfd18fa333c651813d019e237262ac1db03ba315464b8c71198e061c09e88ea98ab07640ed81ab11ea3154635818718e931560ec81dd035623b462a813d1935236664081d903ba07840f18d6b19fe351c46c802b005e009466a8d2918fe32760d5813d11d9236664e81e11902351c0f18d6b03b2004462b87bb11b233540d58d28993b07846408d4719fe078c6b583f903b2076c1f983fd07d607740028c5719aa1eec69481ab11ea23b40c3813d194e004c63f47bb83b207743dd4c8183b2076c63dc37b02f531be120805c98af077c0ec8c5098ab077c0ec81ab019e2382629cc4b082d314615180c2989b122c20b4c4ba17e137a624c5212195305e115820f18921f82333c6670cd20e8c2df8736982b43844434bff8c82110a5f9c2a504c12fc631b87410db92fb61e185e102f207225e7d06f20ea10d436082108ef303840098779012a0e9489d4bcd81e22f2e166825c97430d3437c4b9d8dae31ea5cdc5630ded2e662af84e30a8d2e4e1cf839918ee151a5b9c0f70a7613aa5b7c3570df12db6894826896d70b043474a578bca0f2c36c87488ae315c41ac8152931b295c03c807d1319295e52b807b12d92d5e16d80f08cff08d4328867f04212d562b0856f02692c4e2b8814e948f46040a149d78ae21be209bc9d71626040452341338266002c09b4b3f854a445a599c49b18a92cc612e83c104bd1e362d985b909d902ce3c687a501662edc08d4047808e350a0cfc047033d2cbe0238c9c8b17011c2c5436f808e0dba3cac0470f2920960238824965b011c89c461d808e1872201c04708052c8e139825c963f011c12e8223044e09cc1a48402962f1d7c20a4a6f86b609824f2c9e5160127ce5c989f3020229ba545c15b15152c56034876a961f20bc44e4b0d8d4a137c584c85d11392c1e20a8aeb94f607b2563c49f086528ee2ec83bd1045209e4138416938b28ec08789c49587233439e4ab995322bc40ac8bd0956f03ec2c7817c956728ac563815f15852ac6271859294a7038402f4a4588ee1db2513c38104bd288e3bb87ca944307843b6482783c2209a50fc1e31489285e11a820e80a7078c294831100a5276655c8b1f022227624f2cbe702b22ab2498c53909dd) (q (ReplayFast.packedGroup 6 0x185c1fc81db0c220ff46c0824b1596292c6cb81010a72143c59b430f800a001c0fc80190026257c0ec81dd133600dc5948101082a20a4837830f18f204bc1868a6717122b3c8358c82861f07e400280070032004c4af899b006e0c3c6418a67159f077c0ec8acf03b2076c62f430f9652001400381f90032004c4af80ff0202105441887df03de0e44414906f13360b0c01b834103b2076c5338b89061e317e0378c7b18f90c3e62f81cf01b2252c1f1830f20d52e260ef81d90516028c0618c709653001400381f90032004c4cd803712be2ca45bbc22d19052ca60ed81d91466077c53380a1159f31446384a6791ae077c0ed80030eba310441890a30916105404c810304c607ba4cdc95f07f2076c1fe91c904aa292a4afc3f903be07640ed83fd03ba31fc09e80371a5204bc4af8a331496092c10a80c3132a29824afc1dd03b231fc09e8d29025e00dc1fc81df07fa03fc4af8b11159e092c10a80c316ee26560528cd492bf07740ec812f07f2076c1fe87bb05ba092c0bd8b29157605646a341f9a0f20fe40ef81d903b60fcc1fe83eb195a33144af897d1466470455d8c9b01fe472456781f9194d257e6629079195a001c46b83f903be07640ed83f307fa0fac64d895f06b644b40bd896d14ce328c8e08c6b02c200548de875c92bf326c66281df03b62e244b6899b12be03fc4cc82dd13292e2664d8cc520f232b41fc83f307fa0fac8a691c1237632ac5c491bf14ce0c34635820d002a1f848ded1c3194d46ee66291c1193641e465683f903be0fcc1fe83eb03ba46ec63588d900ca329c8e491bd042a46fa8ddc209193646ec66251c3a11a428c20a810303d947060ef81dd045200dc0328c6a998b07740ed8cc5138144b600381d903b60d6c0ac817b194533165c4895f03ba27d40ef895903b2273c8a689e9043a470c1048007000a18243dd8cc5065232fc8e08b99225947060ee8a03088a14a4659512d83be07745c4895f13ea25640ec89cf229a27a410a806520f232b45008c9b09fa04148e2801e92bf2e2400380050c2e18240ef81d903ba0c340978c9f225a08a4032822518d618fc3208cbf0a9632cc294895f006e280a896c005000e07740ec830d025e327c8e08b8920f232b48e3824103f231ac64d813d008627b43c081052259471e002800703ba0764186812f193e2e2483c8cad11ae0fe40ef83f307fa0fac6538c9b239225644e791c3022a280c0288a01020a07b43ee876b0142471c64b51c9820203fc58351c7800a315a8e0c1d903ba2aec08789dc97132e2464d514d800a077c0ec91c09713077c0ee8b8900ca31ac655914d046a27728e2ccbb061227b2028c6170c2201428e1c1dd03b2273c00381db02fa28140ad8ca2a29b2e240ef81dd00ca31ac6559079003e453400380050c2e0764308810101fe04f464f81310a32470c01b8b371596143c29c8cb2a387185c0ef8611134a26541848516a29b41e46568007000a185c0ec861103ba0c340978c9f027a0ba41848517197613f45004b899956001c1fc83fd19362e2418682e903f209325c4c229000a077c0ec81dd171225644e7914d23830a2c05280c3192d453683c8cad07f20fcc1fe83eb229a31ac00a8ca7041a1f9c3f0882f2146105408281eca29b010c8a6820c971308a483c8cad000e001430b83f903b20fcc30883fd07d6077408080ff160e329c00a81f918d62e2409e850f193e04c428c8539159632ca533c03520f232b41fc81df03b60ff40ee896d138200dc52591bd051646fc1868215049632ac0fc820d1936299c3f381030c8d46fe0ee81db138207645198007000a04bc539810f193d46f60ed81d91466077c4b68005018647045305079802e006c63583eb07fa0fe41f9801d194e41e4114822b237a32aa83cc017003631ac64d91bf027a41e28e0c0a5192d41e6002800703ba076400d8c9f025e0c3400b840b11ae1eec6628caf20f146fe00b801b18d6007400288d707f2077c0ec83fd03ba25644ee89cf0496010c3c087610142314464b51bd80360fac1fe83f907e600746538209000e001411c91bca377001c00291baa37b326c0ee89dd237704f46624caf800e00141fc81d903b60fcc1fe83eb03ba32bc00e801b194e092c64d8c6b195608ac5258abb13ba055c09e80ff1946327c588817b05ba04ba657c007000a185c1fc81d903b60fcc30883fd07d607746578d81190a00646b8824b1a1208ac5258abb13ba055c09e81011a9e34c459b817d00a204c28dcc4570896321a8dbc3690e3545a62669168a36b0d3c1a38224a36713f48d8c4570dd210548c38650a35f00641448206956316c42ed8ab0a35b160c27051ab86ce100a8d3c1c10e0a03cc0bd85b7034d469676181ab1e75257e4c0810f12bd468e031805d0ac2135430e454d868a15740a291a701b915262a686030a9146861a482cb042a094a377c3450ddd467e2f681cca33b008c09c519b81fa467417690c50786072c29a919aa33b03f41e48ca90396466e2f084eea32f160c26f5193860e100a8c7c5670abe1112142c6e50dbe14bc37c428185020a14201518d89ba462685f8414a30f20bc44351858592100a8c1c63f0c5146062b186f0a2ff1dfc020432d805e0cb4113517d8a4213728bcc4fd082a04248bbc7a3106145c626a80eea2df170c89d4c43868e011a48ec6350409) (ReplayFast.packedGroup 6 0xc1463b4a0190e61f624fec45d223127de424848893eb001c8a849ed8bda1d224f5c4f317f927a62d98121099e4582153c2a7052e100a24cc01b0931279e07c82eb068e0bb24eec62f228d273e1df820719be462a4d5c41308e210ca4d4c4f509bd04862028120934f1e7c3ed49a5802641fa4cdc7310c561c6c33e862893330aac43f499181f245524bec007012902ae3088609015613640dd85928ec71d8c42b495fa1be41aa4acc1df03b22372431c86300d201bc6514863992e01ac66748138e8245623e8c28b14dd1f16032805f002a09323bec63b054a1a1a322c4f32312446a2fcc51902610d8e09781330062150a187c029018908de28f85211a7907e627a8c5283cf185c0ef861b03ba0174032801708c506ee07c8c80815702ac0398071199e33a407d8c808157077c0ec80ab03330aac061419383b2077407b877c815700140558192832b0aac130419383be076c0368073194609fc04940ab80163202048c6170c12186c3088ce309ea33a2028c1df03b2076c0ee8005000e41e40fc8019002602444b6895912fa02ac08089a5032a01440be89a902b6353c63e81931a8d06560ef81d912fa07744ac81db12da04c44d381111a5231e4698819384724722055c1df03b202444be81dd12b2076c4b681f90026006483c8007000a0fe41f983fd07d631d46318d0913d6064c0ca80510156269467c85a90aae04bc0cc8363046e06ec67e85d902f6079c4d5423783be07644be81dd12b2076c4b681cf02ae0c3c5c48341046e0e340a184ff8f62323a1b1c7d10fa643dc3d8819b07b2050a0f3c6d922cd06661e983d5148e066a0cac1df03b225f40ed896d02fa26a40ad8cfc8157024483c81f9000a0fe41f983eb07fa00644f5801318ea342411c81df03b225f40ee8959021e26641f983f907fa0fac4f58987061e092c10a80c3132202ac663419383be07644be81dd12b204c44d3811119f102460fc8013003241e4003800507f20fcc1fe83eb012231d468489eb033200dc0f381950bee16a45838645071a0afc1b1830f0142055c06d8a2303250d8e63a803707e60fe41fe83eb13d634240ec8362832b001400381f90032004c0488199032a079e63a803707f207640ed83fd03ba28cc525824b03ce08540978a73021e33e20f3c1db03b228cc0ef80c303ce29820cac1f90026024463a8199006e0fcc1fc801907fa0fac4f590791a12001c00281d9032a0d8e55d824b061e077c0ec807118a2331a0cacd0907e60fe41fe83eb13d6077c0ec81db061e02840ab8cc719fa0654061817b0f961fcc1b18c7307220afc134436383be076c245825701310c3e46b81df03b61d7462090a309162cdc0f5419983f2024483c8d0903ba076c4e081d9139e06640ab815913ee001418788d703be095c04c848b18810c3e0ee81d9139e077c06189e903cf0294663419983ba076c4e083f303f20fe400c83fd07d602444f5801318ea41e400281e70b5206620f3c1dd03b2273c68488d707f20fcc1fe83eb082a20a484687810eba010c050822b198e315c682419983b2076c00381f9012233f40be81990b1e00641fc83f30c2207740f3869506161cdc4f6869d1415079e04881dd03b627040ca87cb0eee1f2443187c52322066426c8cfd03b2273c00384ff0be217e40f381bd07ae036a0f3c1d903b605f42c78d230ca615cc0ee89cf11ae028405390728333001c0ed81d9012233f40bd817d03ba270483c8d090c2e18243088d150a1e28042d484f3032a153c46485910df61c5450583950e5502460fc801320f2001430b860903be076430d861103ba0c3c4e7895f014202446578c5119c502460ee81d9061e273c0ed89c120f207e44af81570032001c0488c7b1a8d02460ee81d9061e273c0ed89c120f207e44af81570026001c0488c8118f902460ee81d9061e273c0ed89c120f207e44af81570142001c1b1817b012216a408289ed05ba27d41da81e707220afc0cc87c50f9646443bb81bd0be6036a0f3c30f03de1f643c0899a8123105441488310f021e8c021810905860e340f389e7012227f42d684c10332288c06d436383ba076418789cf03b6270483c81f912be055c050800503be333c1b18813082a20a43c08043045631446a54813800a077c0ec81dd061e273c0ed89c120f207e44af81570142333c06180c50b52204c0cc839104ae279a409c1dd0f961ddc4578679140d0d8e0ee81d9139e076c4e0800713ee0ebc1c389dd09e216a427a81991aaa1f14275919110260bb40de83630bb21bec52b8a0c93bb105441887a302120bbc175495f83ba07644e781db1382004c00c800714ce257c0bd89f702b227724afc005000e00640098a6703ba07644e781db1382257c0be8a0502b627766a388d714062e224afca6703ba076c4e088d712be2774501c105162d27761fc83fd03ba27b416e8a031a5231e412a81dd04722772501c1dd13ea07644e788d7022a280c3ae877f21462ca41148b8918fe317c662c2351ad5317e56782249713235c3ae90a303be076c62081ef09162cde13180989653010c0f68c7e959f185c304863f0c82152a533c8d7190a35c43ae877f133708e4021495f83ba076c4e081d9026204bc0288a01020a0b744f6430f83f2004c00c9079000e00140ec81dd061e321409e80371a6204c4097830d0f761464642813d1a62))))) (q (q (q (ReplayFast.packedGroup 6 0x27ec1fc83f30f960b7c2bd8b8682a31d3c0ef899f03ba27ec0ec8ae302fe185c1fc81cf02a2066e37c8932831b06240ef899f03ba27ec32d866317c62f4403c85ad031a1f2c0cd8afd01fe2e1a57ec3f907e615ea0c6c1df133e131c1638b8c831305fc1ec83db072206341c68189072a2d8c5c38be70cb62f8c57e81df133e131c0ee89fb0c2e46a42ab855d17b6291c4994afd96c62e1c0ef899f03ba27ec1fc83fd006a00dc5958ad583e60952554c72f098243d254dc1db03be25cc542817f057e0b1c52d865b142928e630483eb220a1d22517c659151527960ec817f140a28bc393815b137e1a9c570810114711c9e0bf8a2f137e281434a81d903b623e44f280b50e4e1a9c3548a8314ca040c51cc5851a451c9e0ec81db14620ef42e785451516168c51c8726945f281434a817f03b2076c0af816511ee279405a870d0b9a0ec45178a4307121ca451ccac3117d28be0ec81dd03b626ec35386a9147228bc538c1031a4528560ec81db1552056457e49f9a20a41e24f2c60907d61d2436681fc926705fc4998be49367185c2728b9d211126c60bf81d903b627924d6c27904b5267685489378f3a1d72499c1d903b62bfa2bac17f03b2076c5d28ad502b629c20bfc1d903b605fc2ba88ad194522660ec81dd000a001c09845758aea186c3088075113224cc24e8405133924ce0ec81db02fe15d450289ad1ab2185c30884050812353c2868491126e24ca4d6c5750e3e07640ed817f113228146ac861707f2077c4d88d5d0dea18ec314862d0cc21ba46a7849116ce26b403b8a9a9363233c2ba499d8e3e18ec4c7c65f0c5124de27e8cfc91d3077c0ed898f00f2296a44cc5751132233e3a08720913307640ed817f0aea28146ac83f907e60ff41f581dd1aba1c7c39087230e72233c186832f01ea0bac17788e91a721a8444c88a30d96146428f813100623542474c5750e421ce40ec81db02fe28146ac84ef09da146427886cb17fa21b445048cf87f20fcc173825f0af709e4185457583b2076c0bf81df0c3618446b188ad19462fcc6a58575080a453448188e9093a01e449b457583b2076c0bf8575032a333a2bac60907d62da43a481d903b605fc4568ca31ac6186c04f8c1b119e15d431c8d51096a12944d845758aea15ec04f8c650c2e18241fc81df039e186c0ee86390dee354425a84a513661c345bc8bd913f22674339855d11222f5a4d9c1df039e07745bf89b3142a30cc339855d112230c260dc1d903b605fc6b18653119e306a615c27904bd2da60ec81db02fe358c130828b054a352c5b48637229a194c60d4b6983b2076c0bf8261054a352c31b828b1ac6194c5b48407183743e43f48d4696d307640ed817f1ac6194c13082ab199e22b443188d71aa2129483949b183be076c4d88c2d17aa2a7c380807700f230ac5b4866318352df60ef81d915ea26c40528b7ca2c318dc0fe51558a6e13ba8a8c2c70d1d45361fc83f307fa0fac204914c91230b1c2638890984b1574612509f881203f4844862909de0c9c5674b0386121442232c46500a11c1e116909e881f103c38387011605103e2078ae2a29b15fc69c51478c6a18a266fc7b720e2337a896c3bd077202d433b8b7aa23b2f5433c8b7a823b176408e4aab9556131c163882307c6062c0c7894b233222bc0d5814295570b1c5554151858e15741a2839502a22aae0da81b3035e0f8c4a59199155505461ca85af098e0b1c2ae8345104617fc0d881ad20e222bc0c38150a237076457181db077a0ed405a86d11749156e8cc894b0ab6338a86fc61703b20d0419e8ac115a61abc5b7472b8c2e0fe40ec88d511961cec35d86f50d2a1a9c39546cf8c2e0fe436786f6995f07640ed83ab07622b6436880b489ff0d04161803707c613fc4a58caea0f3185c1fc86f68da3185c1fc86d10ded1cae3958b0099c700e42628cdf828e32be0c380de89ff00dc16184ff028d322e3578aa0990307640ed816502be1c1c5214aad83be07644bd82c715c92a260ec81db15ce056c544454583b2076c2a249cd83be07644bd84c709762b9433a8ade937f07640ed81dd137e056c4e64aab915e061c0a1435d83be073c0ed81dd150a2ab45558973138e2aa41ae835f0e9e0d1416384c7164a22543474aff9556056457f4c7b82b216bc5804c1383b2076c0ee89d502b2271a5d4c10f066e304c0df4ae983b2076c386870113c92a2e0ec81db0dfe15165458ae886af0ca431d87410dbe1514174800b001e089431483570c562ea22a2c3290e8231ec31d86df22b643fc1a98c810a8a1c641b985db17521ab4314800d0812164c1138611053a100a640c63b0e820ca487f86df0ac61aa437c4ba98c760ca43a086df21fe158c37c454586521b7c2b182e721121c6c3908ba90d520a142a24c7b86d246dc1d182e698e70d1c1974c638a3e30da62fca23107a10ca628d18f0c392fde0058443088e112428c918c977f46947954bbd977e2ef25dac76909bd2e266f48e17186e386259bc46d09a6133c3354b2986ca097a483ca0b120d15162ed854482d31ef40b44b1788962fda539c3510ad6054a0b8c1710b6e0692537c12b14cf179c0e44a6181da322c0774a4786a61abc37c40f185a603c2519c06f0005288e0f18002941b01cc5da4a0b888a132c2234a07a35a160c88e4a058e621c7a501c737073a) (ReplayFast.packedGroup 6 0x25cc0e78ba914f21b4449983450ede0f8c3bb87d501ba06fc01a803902222a4c5538439169109b60ed80d9136206442d38aa103b205fc2d58ab90bde2a141c4874f031e28f41d781dd138e077c4b981cf014e2ea453c86d112660d143b7877701ba036c01c807516762a4a0dac9b103b2076c06c8a3d03be25cc542890302fe18241f586fb0e021c940c480b5153e1d24053863703fa33b40cdc2ab019106460ed80d9150a26c41c4874f031e076451e83af03ba271c0ef897302fe073c0c88701016a062454f80a70bae2ea46128a790da224ca0c4c6fb0c120fac0ec81db02fe26c406c8a850e0202d43a486371206185c1fc818903fa1be41ae419183b6036454283890e9e063c0ec8a3d075e07744e3817f0c2e0fe40e7872d117e232446588cd164a0cdc1a2833d14f224cc53586d1016a176439d886f0d76155c64586f4831f076c06c8a8503b228f41d781dd138e077c4b9890302fe185c0e785fd0bee130426384bb1572285454f865d0cb226c452e81890e5a232c5928337068a29e449986711a3106260bf81d903b61c040a8c675016903660bf88d703be07640a88c1302b2260c0c7819103120f541af83ad195e24cc2ae81b5136231ec25f88c5118e232c3d887770336051c66f8145030e12ec03380d8833705fc0a8815903b2077c4c18c13031e06440c483ad159a0eac0cd8ad8836b05fc0a88c1302b2063c0c88189195e24cc2ae81d903b60ec405a83ad159a0eac56c81df13060e1c0e78677142a131c0da8ab30cc62bc403c85ad04da224c4a5886f01b6129c3408af484db077c0ec8983098e45420dac4c700ee09a43fa894b01be066e01a803723422b020c8c1df03b205fc0a881591306076c3a9874f142a2c0432c865b15e2026403c8c60831f077c0ec817f02a205644c182b9058e2b3450a867703be07640bf815102b2260c1638a1503b60afc559865d15e201e432d89b10e3a103c4568cc2831307640bf815102b20e1c60981cf03b60fcc30881890be217d42a885570aba2bec57c89330d9e437c05a8b250e561bec57486a70e6d06260ec817f02a2056460981db03120cdc1a2833d15b224cc56986d1016a06344d88c7b15d212fc45f88cd031e174457d86d720f1063e39d86bb20f106361f986110d52062e39087368313077c0ec817f02a205644c183871826185c0e781db0c361dbc592913307c61fcc426888f119643dc8cc855b15da062427f818d031e208c2d6818b0b522ae40a387c915f1063e0bf815102b207640ef8983070e17bc3478a15031e26c4396840f0cea19dc3b28af4831f077c0ec817f02a205644c183871826076c32d865915662bc403b826d03224724249418d839e05441c3913303121dbc447877703be07640bf81591306076c06d807700f22acc55c865d22a228520c4c1df03b205fc0a8815913060e1c0ed84c1098e2ae450a865d156601dc5b6415182fe077c0ec81cf03b607744968ae313f6267c0c481b505be24cc3a8855d02a218ac5028a39016a0ef45558be3031a2f543388628831b073c0bf81d915c6077c4cf81dd13f60b7c49987510aba06d40c481db02a218ac4968a05147202d41de8aab17c617640cd84bb014e063415f8b630cb626c42d7886f11921cba0c6c76f10461ddc0c780da82a307744fd82df126615743a881b50312077c4cf81d915c605fc0e7815117c60b1c2638aab036206b41dc83b50a9a2dec2ba8035006e4684595415183b22b8c0bf81db225a0b7c4998751036a066c0c481df133e073c0ed818d164a05444658b6300ee32ec04c8659136216bc397418d83ba27ec16f89330aba1d440cd818903be267c0ec8ae302fe073c0ed82bf05722d8c5bd818d0cba19dc4d88bd1016a16bc39784c10bb243d216fc61707f21be4315892d13f106d60cd818903be267c0ee89fb03b22b8c0bf81cf03b60f7c19b8345067a15d44998b870da202d42ec81b50d521abc4d88bdb0b5e155c080872f0d6a232403b807910de2d8c55c84c70cba2f8a0dac1dd13f60d1449983370aea185c5d0419b83ba27ec30b869503360cdc1a28575174224ca0cdc3f30c221a540cd8be70e6e077c4cf82df16c601dc15f818903ba27ec0ec8ae3125a05fc30b83f9039e153c0c5810101fe2f6c5c385170a220c2c31689b303ca24cc314872104da1d442ae9129226619f433781b5077222445c0454f83be267c16f8b63057e06240ee89fb02fe073c2bd85fb0bea15740c889330a9e446c1f1457b83be267c16f8b6300ee0afc0ee89fb02fe185c0ec81db0c361ed45e3857b0bee16b42d491a915722f6c3e4c035222915ee0ef899f03ba27ec16f8b6300ee0afc34a818903b22b8c0bf8617039e064489f87c90a9e00dc3d88b2b02862dbc0d689330ea20f8a0cdc57b12661a5c5ed8699170e07744fd83450336077c4cf82df16c601dc15f8695031205fc30b83f907e61844185851703ca10641368bc70ab61fd22bdc6950c2e0fe437c419b8d2a185c1fc8bd10336077c4cf84c105be2d8c03b82bf0d2a185c1fc83f30c221a6434b8b8717b60c2c28b81e50816449a16fc69503be267c30b83f907e606344d8815105862cac37c89330d3245d45c34151831a26c40ef899f03b22b8c0a88be30cba2f44260807905be1ddc06d80a5014e447216fc1df133e06344d8815117c619745e8807903ba)) (q (ReplayFast.packedGroup 6 0x173c06989bf0aba1d440b040df83be076c02b817f01b2056c4b585cf01a626fc1a2855d0ea207640e781af02a229240c785ff10d221bc838884d119206b452a82bf01be29fc32c81910a8a297437f8823016a0ee433b8a5e835b06bc0ed83f907e6196c2a2886522ea299206fc1df03b625ac30b861b057e01ec06f8493006a00e4205846d14f906460d781db0cba196452e872d0a89063e02b817f01b2056c0ed81df12d6034c4df83450ea2076426084bb14fe2a0432e8a550cea0afc05a83bd031e062a0a8c17f00ae056c0d781df03b625ac2e780d3137e0d142ae875103b2073c0c884c1097629fc54086590a8a06b437f8150835b056c0ed81df12d6073c4df85cf035e06442608a7f0cb2151432e8a5d006e0b0c0c5872d035a23143d88144835f076c2d185a10a8a196453f4191806e0b0c06ac0d50bfe41c406e418b83be076c4b581cf0bee130453f865d0cb229742a28b2511961cb206cc1d903be25ec0bf81db01b22ab415f82b915662b2432e8add098219dc0c540d980ae07640ed8a310b4a077c4bd80d302fe26fc1a28751039e036405a818f0316130426384bb15ba2b9456f865d0cb219e4559854515920e4439683bb1b21062e0bf805703b2076c05a818f0b9a28c42d280d3137e15743a881cf07e6184443788c9097e062c2a2418f87e6184437d87371515063601c84c50313337c2ff40d980ae07640ed8a310b4a034c0bf89bf068a15743a880d903b2076c51881df12f6185c0e7861b02c22b9433a89cd0cee2b7c40f85ff1592214483887b719be02a42548ce3006a10bc2358ada82c3073c44840d982fe15f402b40d380ae05fc30b83f903b2034c0ad815f15ce1be402b817f01a6056c0ec815f15ce242c2d281db0d2a18ac5028a3913ca02d42a285cd15160e5439788bf119a03641eb873c81b31a54069817f00ae057c0ad81d915ce27942a283950b4a1cbc45f88cd03b618ac502890b147202d454585cd0c2e0fe406c83d50e761aec37b40d98d2a034c0bf805702be056c0ec8ae713ca15141ca85a50e5e232c0ed862b140a242c51c80b50e9a073c59280d9076e15d206cc1d91216185c1fc86f70daa3462069c05702fe185c1fc80d30e4e1be2069c1d903b62a240b28a4080af05fc30b83f903be076c06c8903150a25cc02b82bf058e296c50a865701a624cc88286f681a7036402b817f03b62a140ef8973058e285406982bf14b6195c1618a4f0572298c1ee81d9147a07744e3890307f20fac2ae8161028a0434087811114f22a9c10a832f0db618a20b0c0d900ae2a6c4d881db03be25cc15f8a5b02fe2a141638a150cba2a642d584c107b60f840ec8a3d039e1ebc3d88b2710ce1cb42eb8189153d03560d581b3232a0512069c1db03be25cc1618a4f0572298c15f8a5b07f20ff401a80d501a609541298289055e325a02bc1d903b6036451e81dd138e077c4b98a8502fe0fe41fe8057031e06ac05280a714c62a7c340819107b20e141c18a5b14d60634499855d02c2051401a803715aa293a0b0c1db01b2063c0ec8a3d03be25cc0528a63014e2a7c3408a8502fe02d40b081b3075e2b0c3d6419183b2076c0bf80d900ae063c51e81df12e6029453180a7153e1a0405a874d02c206cc0d58a85075e07744e3861707f2073c0d781b51266064440c8c8f119a1ec439d81450d76155c37a86a7154106d62ae83451a5d06be0b081db01b2076451e81df12e6063c0528a6302fe06cc02b8a85075e07744e3890307f2073c1fe8035006e293c0d789330ea20d1440c88cd0e7a02d433e90f904a905860ed80d903b228f40bf8057150a058448188d707e618440da418f80ae076c06c8a8502fe076451e81611206235c1f98611031e06d637d87370c5628e405a870b0ed9063e0ee81db01b2271c0ef8973031e00dc5278039152600d4481861707f2186c1fe846b04a6095432090f8835f07740ed80d9138e185c5b78a050d521a9c5358a711541063e02b818f03b6036454281d9147a0ebc0ef89730c2e0fe40e780dd129606bc0da89330dea064427d8a0514d6319c1c183e2836b076c0ef80d912e6063c06e894b00ae2a140ec8a3d075e07744e386170c120fe40e783eb0ea20d142a683e3021a043c088838514f22a9c52d832f0a8e198484f41af83b6077c06c8973031e03743c888cd12962a140ec8a3d075e07744e3817f0d7606d4499854d021e04440d78a79154e1cec36c80b4836b015c0ed80d9150a076451e83af1206073c0c8826d07c60e141c18a5b14d619840da818c84db076c06c8a85120605fc0ec87530e9a285405a8655036b1b34314419183ba076c06c89c7066e0cf453c8a6b0da2063202bc18f03b60364542817f03b228f40b083af03be25cc4d881910bde16ac2d38ab9154206d413680b50e3a0b7c1ef80dd0f220d74466805687bf07740ed89c703be25cc46b8039152631041afc4191b410d760c881b503b6036454289b107121d3c0ec8a3d075e07744e3861707f2073c3c9894b164e0f8c39483450d2a1bd449942df81b2076c0ec8a3d03be25cc0538a9f014a298c0bf826d016a06440da818f150a19e408e90ad142909b60ed81d901b228f40ef897304da2a7c16f80a50d02298a16fc0d903b609b454f89b10322169c55081d902fe16ac55c85ef150a0e243a7818f147a0ebc0ee89c703be) (q (ReplayFast.packedGroup 6 0x213c3b891170cb30a2c3aa464589e617f40f088ad222e0a2c32180d506f61fa43298edf1dde14842c0844b0c89190e78486530bff112c88545fd89e63bc477e81e30bf715fc32990b68bef08b42258b068beb13f476145f389fa3b122f8c44d04562c1a1b6c27b06d917be58486a28baf13f476545d181fa3b2c27e8f1c8b9f159422045cd90be465a2e5c4fd05ea429442788270f3e1f7c245818582162d3c0c288108b5f3c8467a85a88b5b13cc27a8ecc8b5303f463b82e90b4b0dc41b2831b0805168e138859f853209722cdc07113a116663a68a3a8afb0efc8d542858c7a0a122bdc07117b915de01690e68aeb075c40e4087800a021a0dac62f0369156e20289e88aaf18cc4e74551878244d22a7c1e10ed50b1e0388bf8831b13240c64161858e05822a6c0f1179915166608dbe8a030a5446f44ff89ae360a27dc01314a512fe3188c4684a300ac5d6424f84a20fdc12744a784f2277221dc0f71261109e68690dc8833176c5cc440f81ea1eea1fdc1d918dd0fd61528d7c85ff009c17f43ed8b5e214a06ac0f501a90f8e31783ec87c30f2453743df8ad2291a0c9c03103250f76320906887b718bc8d743d987a227b21ebc3d1233d0f5632083f487a70d644eb43b18ac62e721d7c4d716ad0e0e3168b3286bf03f4275435d86b22c4a19ec3c522cd0b7e31a906c811f16f40474289889609b65e78650843313cc67d851f17dd073e2b9851909dd06d613c8201040e001c00a825d23420ba20d9c457082906be0f1844b04221f9c83790e1105e43bc2198471082106b61b2830505cd06461aa814e831f1334076418d8c1a184c2658429084e062e31885108313141c2758007226105fe1b282a682cb03d41744161898e036c4db915082bf166c300859882a313dc85b41478c7600bc06fc29d044d0366294843481ab0cac17440d38b6a1cda05ac3f907fa0864129405783b2076c0bf805701aa057c0b28147016a036406985ef0be6172c51b80df14860e2439688c7111e076c0ef81d912c619d48a88a3e81bf07640ed817f028e02d402b80d502ca057c06c80d30b9628dc33d88f70c52198412f40d983b2076c0af816511ee0fcc30886fb19021cdc3158a3881a707640ed817f028e02d4069805701aa057c0ee8165137615740ef89630ea2073c0a883d3075a28b40b080d914861cb4464886f098e19dc51f40d981a61d440bf805701aa057c0b281d903ba076c4dd855d02a20f4c0a380b5075a28b40b080d90fee0f5c0ef8963039e037c51a818b03122aca0c5c07b04d105860ec81db11ee168c2d08a43146a19f44c7415183b2076c0bf80d300ae03540af81dd02ca26ec2ae81df12c61d440a8889502c22acc1c282bf01b217dc2d185a1148628d432c868f147d036646581d9039e076c2ff872d01b2290a0b0c1db03be07644b181cf02c217fc26084c7146a197451f416183b2076c0c5415181a605fc02b80d502be07640ee81db02ca26ec1a281df12c61d440e78161156605440c5c5a30b42290c3318a3482a305fc0ed81d900ae03540b281cf01a61d440af81df12c607744dd834502c22acc2ae81511486062632d8891147d05861c282bf16490546069817f00ae03540af81d903ba076c0b289bb068a15740ef89630ea2073c1c4872d164a232416382bf10de28fc55984c10cba28d20a3c0d302fe015c06a815f03b207740ed816513760d142ae81df12c61d440e7870d0b9a0ec40a38a430b460e2439688c9119621bc59284c1098e0afc51a8a3f0cba2aca0a3c0d50762015c2e6870d01a605fc0af81d903ba076c0b289bb068a077c4b18751039e051c2d08a350cb2198c51f8ab3058e0e1467b414782fe015c06a815f02ca03641d885cd0e1a034c0ec81dd03b626ec2ae8751039e301a06cc1db03be07644b184c1098e28d432c8a3e81ab034c3a8805702fe077c0ec81cf03b626fc2ae834501b21a543158a0501aa056c2d2897b121628e405a85cd028e00e4262818d02c221bc1ed82bf11921cbc559865b0a89051e02b81d903b605fc06c862b140a03540ad890b147202d42e681df12f6169434a80d3137e15743a888d7039e2b6c0a384c110de1614237847511662b7c37783fb0c5210ec6d7414780ae05fc06a815b03b22b6c0ed80d90c5628144858a39016a17340ae85a501a626fc30b861b15ba05440a3840b220e118a0b0c1d903be25ec0e78ae5155a131c0c4414783b205fc06c8a0500ae03540ad85a50d2a034c4df83450aba051c57084190b0a36820a3c101028e140443087ae82a307640ef897b11ae00dc3b5815081ab0364502817f00ae26fc46b81df03b2076c4b58a3102c6035401c8a7d02c216842cf857714fe31041af8a8282c3015c0bf81d903b628c446b81df12d626fc06a81630ed600e401b85cf01a60546443855d0ea2073c448864e81ab07640ed817f01b218ac50288f9147202d402b8a310b9e077c4b5869501a626fc1a2855d0ea2073c0a88161150e03541ed82bf14aa197432d8a7f1552151206ac1db039e26fc0ef896b03b228c42e78161150e0ef406a84c1031628bc53f4161858e131c06a415183b605fc02b85a30b42151453f80df8cc6097a06cc17f00ae054406c815b03b6168453f859f1506037c54380d303b6185c30886430a2e106453e415183be076c02b817f01b2056c4b580df150e) (ReplayFast.packedGroup 6 0xd1c844448d9de23be4246844b222e0a2c34084148bfb175c2fe47bb8c461eea2fec51b05de17f477a8f011e2a07841168b2103da1f74851885d127211d426f45fd8bfa0bbc321c5f703c2198c32145fd9df23bdc33185fc92070f1c02348f9907a10d247bc00b0c46370415285a3044e09841df84028a372cfc28d48cd877e2332464c623119123361e08dbe91970e6c89d48c78e2a231a1cec66b01360e748b748c98a56463c27548c7873a1cda462c529125122fe11c91b091671804301851691231834309851690d31d0438c46558c461a0c32a871890cf20c420a48658bc2071a430c6230d260a743434853889614a45e148518696053a411c4eb09de16c428b481f90fa1a8a40ec2a50a89204642a87f5a146423443681ed082a192435147c9854a43ea3e3c2631b291eee3a086de8f5b160424347918a421d9626e885720ea3022397c0730ed91c060f0884f0fbe1c022fac5f51df11c061158c1d0c321f1a377c0fd05d11a9e1ad8c768ce3147c5fd44778c42213c41790b7082e11dc00146598fba07b22d2d11720de196228dc5a50a361a9c33884f10e0217cc3d685d70e5e1bbc76d80f70a7213aa397c51b0ce2169435387010be61eb42eb84f109fa1cbc3c884eb0a723afa397c0fd09d6146436b470b86221e4a36bc22d0f691abe366885f113519c6353851b0b4a188c38586710f761b5c3578ced0dde1f2476d46ef83c20c44377884f0ca61d92357c5a50a361a9c38586710f761b5c20586230fea1abc329881d102203dc018872f09d6463c483481d8a7220463ab8ede8d5f0784852884f0d5e20d43ef8519045a24a419f830d0f220ba23fac3110dde20c4444889f082e122c11686e9042236b434f87e10d1a1c8c8518db28daf3c1436b86530eae3c2236bc6e903c242943108835105e1b5c28c80fd17060ba23ddcf230f763c1a3e4cb4b01ee00c429c843b095612bc27585b118a11eee11687b70ca61d5c79347b783c2213c3ef833f1d9d1b3603980028ce319c428c87bb0d9a1f243db86ae8f9314643e486af0ca61fce3318f208f93146429186230d5e194c3e48031088a112420a882910e608b469a47e98b0226a23e4c6631dbd1b3628c86231e0a3c0c2918ed50062111422486cc8f7719c428c8f1f0d5e194c79388ad04fe03bc1c0882d1dda42d43ad46af83c21884417827f01dd19c60f087bb0d5e19c478e8bfb0f6f194c3318f248ce31edc1168ecb05ea0cfc3388bfc8d5f3c1478184dd10aa21b435789ea8f773c7c3dbc1e10daa2fea385cf011e2e3c6411691b11bba1c2c78a87b706221e4c32987571e351ede3978ed88f6b0c441088d1d12511c2e88b828b0e151ebe67684fd198d175e2eb85ad1e39175e27985d68f5b3c5c27e8ec88f27078442786ef8ee22c12353c51b0b4a1bbc35385f28f2303dc75f47019e4613f476746ef8dde1c04116844b082a20a443982888eef112c20a8bc119f51c0679187010bed1dbe84784148ecb1d5c792472f81ee1cba3abc37d18ed1cf612e873b8516083a397c6250e57004c85d47298026016a36ac1e10daa1372380c2f51d9d1bfe1158c1d041e186613186188ddf3c1c782844b0d9b1054416887d17fa1abe17a8ec48a3716947788efb1df2146c2fa8ef51df21ba43578ef70d9a078c8528621106a20bc37785190a721b241888ed28d5f078c3668621105e1c04377451b8bea123677d86e908963bc46698cd70b5e3bdc3578411091a123c28d86cd8ca6198c77e451b8896078c8778b1710e6149428d82890c9621a41188b8c8d5f3bec311882920ea21cc21a843301b2192c28c849f1da61a3407b8683115a0cf427745af889608622d2c5a50d5e1b3437f85af0be717cc78246ff8d9a16bc37f47278b621872392cd0105d116be45691170516168c11687c706fa194c2d746ff8d9a3c0478185370dae20bc66d81e10b46445c15486f50dfe3c2238ec82f0ead1c360f08827148a42da385c22d03c21d543e387e70cee3282380c51917f51b36456911704fe0a2c15485ad0e021c2c0f0870d01de1ad41be86cc81df168c3118417082a122c22484450882001401384ab01de025a386c51909ba215c83787548e17168c0f08ce50e16146437a85fb1e351c2e0f08bfb0ca60df478d47018b46336c78087010dea3c242bf8c4b0daf188c0d984150dae376a380c6230a32137442c8855108642340d984151bb6112401384430d6a0df424f8ee3129e3c22357cef11dea3be43578ef70bea14dc0f18cd50b46445c15486f50dde3bf441786ff8ca6188237ad0ff06da45ac5f846ef8c4606cc20a8dd90daf112488c46af89e61abc0f184df216e1b5642a908d0cee105a368c58100e61d9a367c41708ee137a366c82d216a20c400184df00e615fc77746b586f62d7a28ac0310889144e28a860b0a251abe2b9857f0b023bf4770874107021c822d2c5a51e0a3be4353c22d08961a9c354c28b222d1a9e3e3820f0fce1916870882f1355174603989ca8b5307b434d86508b4b19142e885a3222e0a2c2d485a508961d5455784148b5333542d48ef68d03078c414882f20ea41bc310843520d6194c28c830d21fe3bf22e8cf0319b6168c2d445a589fa331c2e882e90b4a0baa33dca23109d191633186448cef11d423c8bb48ce321f43ed466386fa22b2322c6451e0a3be479281e30ca6)))) (q (q (ReplayFast.packedGroup 6 0x39144ee8e8694ab13d42798e6083ef0a9412e81f70445294e3168e6a949318ac7c64a478c563d7a522c4f722f9290e2798d9e948303e47a14a3f81f23fc251ecbfd1f7928ee07a8fac873b09fc45691170cf20e7251cc48b030928de86190d50fba122c3cf8184946308ac517d0d303d92856037876c93f708a46d349e98dce194243ac57310ea1a924eec00b04a1269e3b5894c931f03e47c3494d845a1f743f3893783d618643aa48ef85163062453c2d70b51224e070805c90df03d479a46d581ea3caa357c2ef03d9196629090c90be917c609d810884a3315c0dbc6230546229c1288cef036d172e114805c8b53088c113834904a913e6116833e894708e42d444a18c5a384a069c0d3022e18ac060448f847206462a78658818303f407a80f9018218b40c842f3975e0cfa178c13d05ea13dc11c822f8212269c19f41918c46144c0c8822f03c20bc41798f711e8227a47b242f385e63f7c4e78f8885e7078417984fb1f690bce0f084fb139e411a178ce2b1c6a37bc70482f10b0226a442a879d214642346268184845f2ef47a78f971f92385409e89e503c623bc7ff814b06aa09420c8d0131ede3ecc7f48e3320ae41140f0813d00e60bd427e811f926e0422060c0f901ea030408f411781a603e407a80bd023e045c31580fd01ea03e40c881e1045e3eec7c58f331bf601cc3b587dd04720cfa117c0fd032203e41178a150946128431681e105e63ddc6898d171e863d9c03986cd089a153c6208831111210543ee848f09f221bc449823917762dac32742f385e63f8482580730a9e1f7419f8229045623fc81442f3827a0bcc4fd8ff085e70784039875d0efe272a117c0fd03c203e46f88e3b1c1601cc3b587dd067e08a447f822d1c45064607e80f501f243f47cc8fcb129a385c09e80730eba1dfc2288043045208d447f9000822f03d407c80d3017a047c31580f901ea045c0f08191045e3cd479489e509e618b4797422f81f203d4117862d05e5106e3ef833e85e707841798f8d1f0e0bd427b844d0be22c1c7c2822911fd0bce039875d211a13ec7d7844d09ea1052117c1e11bfa13ec6fa419183c20644179862d076a3cfc1178f4485e714840f086af1bcd06460c8862d05e50ed629086ae85e714840f0800705e225ac7068e070daa172a178c4f509ee38ba117c44d037b13cc3f9419188a2272c85785f4822f03e407a80fd0836045c7cd8d291e563e0c27b89e503c6109c7c941178a42045c4c78f3a822f1484005813d0322128c4ee8fcd1a92351427b84dd10ae21543c087a50f3a045c08c810903520ed418682f105e603140de90dd019a46447e2803f045e20624eec521131f226c42b9075180906460c889dd1f99106e6fb85211712217c3168e030b0237a470c84f70a261b3449e866302bd047e4c786010c0a180c3bc811f0836118a08fc0e10016001c08f4a1583c203e407e8a151e861b3441e8d10945b113421949fb85ea27ea50ac4512162272a4fdc44d22f127e613189ed86fa097a4f4c4f313cb16040398bb4832314840c849dd89ee1d8a27dc58100e613dc5da41918b02432a060c9dd0bd607241e180c104c1047e27d819100c102f607c800704fe22b488b8365017a047a4eec00b01c206624ebc2f509fa04244e8d177082d273e27a89cd847204f422b81b31282010a4c7c00b131d272e22882391b7526fe2908436830b001c17a8184936f13cc27a8f7093672d3c13189b1855609723b1c5210ec645f24a6c0fd0c46078c4a69000933f127c3b7475f8ebe06ca4c7c0e1213a25ee06283cd039125360db82e3114d1da615590fa81a703f406987690c5a3c323b4c62b01a61da43168f0a8ed3034c4a681e101f203d43168f0f1d8e3b9476b84f700e61da48be496b8b021b3442f84da81a718ac069494d81fa03d477b8ef51d863b4c47b862d1de523de27a87908fe710545e085f58a4210d22f9c00b0c460a9447b85d7862e089a28dc27b1651047e04980970b8244ea077c51b01a6047c07745a58bba41da08fc623006646d41b6830a81df146c17780ef0bea16942f940ef8a36034c08f80fd05de25342eb8931045a2c1c0f687dd0fb620bc43e84571bc22ff413f80ef0a6e378a2ebc1e105de25aa08fc5d70a36034c177894d023e25ea246c5810919047e0f082ef023e08b45838b2103da1f74851882f10ba24e423a84571bbe136c13f851901dd047e0f0811f0fe6263c240875c8fe7194c4c7885509be1fca4c7c2ef2146260e11681ec823f24c4013801303c20bbc3118939214642340f6841504521124031844506a2047a4bdc1e112d73c143fa89390ca6198c784494d8a36034c778896b129a37624b5c23508ae06cc414878110e601040b0864e929b24c417088ac92670cac09a49318c4a05ca496cb0f0d45034e59f80d290ef0d4c37c481188ae08e458347bb83b6077c04946438abe145a2fec329044116de12f839f0615123640884de86db0e7c4a640d38a3617f424684f106da03f427584ed0bb609fc456839701a621dc3c685b70cd6026c04c801308d116660e885988b4b08b40f685a50fb1123628d82ef091a3bd47808f1703c208b45838b2103da115c24587db2146377443e893900262ff435186531e321b9c78d87bb04fe22b42d18347165a026a246c51b05de190c246436d86da242e185837d0d03) (ReplayFast.packedGroup 6 0x19c237847b153102ce005822504460c3405943e18c562a021abc62b1fe10abe06680c18c56415a05ec62f0c560abc1f080bd06ae13cc07c84fb00e61d6c42a908d01821b3c0f185ac8d9f188c5958ef089f703343118fc916563b821abc0bd055e18ac317840b2006078c07c8bbd13ca3f3205ec3e1055e02f4279835700e61b3c4a680f9019a188c7718b2b1fa90d5e05e84f303c216b205ec3e1055e18ac311800b01f20d5c039806d09f63f647758f451d0213d405e894d0e3a110a27dc073019a03e47f543e187c213cc27d8071055e18ac31784d90816033431185ad03c62ba407c8bf70a262b947e245ad9676430a1f0c62f0c5613ec157900303c601c4205800301f22ef41f044fb80e20784001885f09f613cc26f90c308ea1c3227dc07106af07843b58003055e18ac07c835707c3033453385ac86af13d44a68f5e855f0abc07c862b0c5e0d5c1f084f314be1d6c42a908d09f503060668ef501823a2c248841689f7082420b849114b6277407743e186ae0abc104862b0c5e29721abc2af01f218ac26c840b06ae13ec2798513136e188c1f049b78c5e351c40e48658b6a164a27dc357055e03e4315862f09b2102c3118fcd136e144c1f0c9e515ca2fda1abc09f055e03e4315862f09b2102c08680cd1f9240542c081ab09e63d3c289886509f50abe07c862b0c5e0abc039807100da277458442af855e0d5c07c81e1019a000c3b590d52186279453387dd0f3e122c2488e7d030a2b22157c0f90c560f84537835703c20aba537c35703c203e406685ad93ca2c3a1f0c07300e227747754357964a13d427981e101f218ac537835707c216b21abc623001628cc42f88491136146429184471efa127c1ab894f1efd1b3e417885d0d9d2cee0018677109d26de31584f309ea03344db8d1b10392cce08688d2965b14f46a14865927a21944874b2b89622fda49bc22d126d2c9606689b78c5626da589c2f50fe92c3e3158fea8f9b27b487d826305161f32584c0ef1c852c0618b840295fb1f9c1084ae5821a027c0d58ae5121d2ba60f181e11ffd2b962f581c6959303e47a04ac381c2025247fc06f134d229e07c8f3a855f000c533405989620abc47f8059114e031a02cc4b1055e23fc063805908852a863df816c81670a2c0594a9f8016065415584b102ee032a54cc623001601c45b84a8b90ba22a2533c623001628fa230c52f08c2111251fc85f106228ea51ec4f50c46002c417885d1477336420a4a29822613721f0c00b16160abc86e84b107c2032a4dfc16309c1234e00584b1032a2c2c15580cb0786299a08ec8d30239033631780cc931f03f451d47e981ea3cba3d6c451027a08d402144a181fa3d9a08bc0730f59033608b80cd09421d8e07e8aa08943033408b80f501f23cac7c1862b0c5a3e6c7ca87e91485033608b80cd01fa03e487e8a9b137e3f2c27e8073089610543b78831094a288c54f40cd822e10bc00580070a4203e43b18aa9155601cc2c08c490cb2226c252844908a2216442a80d309421e243de879d1566263c27b8187217a041c1ad813b00be0334514807e931f18b47a64763881618ac5de8790822f188c00581170ec621bc07e80f50c5618b47dd8fad05ea13f422585f7082a2c1c7d2882d0452089443e8329147921be07e8a988ec7045c0f080f510de263c574862d0ec5263e08b886f01f203d400584f50c56263c3f48d9e931f13d43118f8d0896290c17a882d0bee2c1c85a8f850452318c462c22506523e3a3f4c82d216a1fa2437c0f901ea3ca4315862d10de2b24797476389f6263a08bc1e10c46002c3b1811701fa03e45458a3f0c5a3f8403986cd0eba22ac851833f045208b48148225061a0ca4462904c947f18b47b341178ec6078421780fd01f2045c225862b147e01cc3668c41107a20c42488433082a129427e80d31d6528fe2258623001628fc27e82f50ede17dc58384a51fae08a45d68ee8822f03e407e876303c210bc7a186cd107a20c462e844b092210cc08b90ec8ec707845618afd0ec603e41da862d15c91d8e27b8a4508fa1d8c42f847f00052bf656181e101f20ed457e4aff8c5a396a57ec62d1e7d2b0e0f08ac295f313dc26f49f780e6129451989f695eb08b4649498f81ea263a544c0fd1511045e252811695db1294607889688fb148423e49bf8c5a402a23ec62121c221744df84e108fa1db2574c62d0c563eba573c62b20552b963158fe295c73c143188efe95c30d6c5f94adf893e032a56ec52111352b6e7ae80fb1e792b66252806695ab112c2fa4ad38b02112c32c4acd8556445a564ca43217e1d6a561c44b0a4219645608481162d2b0683d85f48eb713cc3ad49d193a242a255cd0e112992ace317862d1d112aae3178aaa955b18cc3188fc6955718b47e34aa98c5618b48064aa181ea3e624bdc97b018d2a7e80089dd1ded2a6e315862f20352a6607a8f32952713f43fa478b8f160212031c2290276018a545c62b0c5a412a544c0f501f23e2a543c5eb0391018e2248062950b3b2c4ee8f5c950703e407e8e7e95033c744ee903894ff3f3431a8fe294fb13d4279886e933b01ac0f082f5133929e60f086d494e301ac0014a6f8c563d12535c5f5218e45f2532c1a107363632531c1ab023507de311800b03ed172602e85c900c5297e4ee8ee094bb3be44ee900294b7)) (q (ReplayFast.packedGroup 6 0x2dc447780b303c221ec17185f3206a0df42918f5b032a13d445d8f0091df230c27a82e30be602cc477806f06fa065476448ef83c6003c3b587e7220a43ec4778f7296e302cc0079104916f13d42408479116d2b767d180f31fa929f62af86e294d7147c26e4a5f85de042a52ec85f2359296e6a88b0f1f9128566968b0f1f2527ee6c28b0f1ffd0b8e059800f220a0b8a461c1e313c90b8e17180b310f7003c88742e3918613642f980f50a9229740f182e31ee6296c53e8f810a4221ea171c1e301ea17cc1718f3109f6285428f887a85c7078c07c85f305c63d24564865308f90b8e291831103c603e426c815f0be602cc52f89fb09e213cc4df87e711523064364828b0dce098417182e117661adc2c18f7e93f7078c005800709ba2fec5358857089211343d2906f165a04644fd821094bf3dd443dd1ad0ca621ea52ec0f909b2057c07a85491eb629745378aa11ec2147c2c08add127e21ea461c4f501f2297c0f18b711186279453348c383c613d42f98b790a42230a5bcc9e51fd92dc60f184f501ea17cc5b88b790a3e230a5bcc5fb1f712dc60f184f50a46230e461867717f5297e07c84d902be13d42f980f50a922dc47ed8a5f206a14845bf4b7181ea03e45b884d909ea17cc2a48b7901f213640af80f51f563e8c2bf86530a3e24fc85b4b7989ea03e42f9852309ba215c42c907510862de427a84dd216a03e426c815f08e211bc5bd4b7f8b0224fc4f24b7b927e42925bcc1b91faa253c81b4b7189ea230c20b882d216a2dc42918f85232e3eaa5b8d043232e3f6a5b7c5230f6926fe4df876a96db000c27a885f1062213c4d48475082d0dae0f181e11f8909f613e836b04bd22ee45d84dc96d70c241ed4b6989fa2ff24dfc5230f5221744df4b678e621ae245bc8b713512d8e09e811896bf3f6c0798fa8964b188442e8b2496b7164c02b4b25913616040398b2496af09e46ca4b4b8ca6407a59dc1ab02d9045e2c08c3d022d2cce0378e4e965b194c6f94b2b8c7a2cb251fc4f3147d27a617789e90d6d28ee2798a3a964b146486d8446961f001c13c9138961313cc85b475b89e646243ad4ae584f2081a550c6531ec52a7e31e848c953703d47d24a9981f23e12544c7710fbe24da542c8ef21f52a0e11684dd0fc60842449c00b000e224a4dfc9bf1851290603781ab14824352540c06f03562a8486a4a7d81ea3cda537c0f51e59299e07c80f51f1d297e07a8fa894bb03e479e4a5b81f23d1a524c6e717a529063d3811a947b01b473c4a3980e201b47234a3781f23f124eec0f513b9285607a8f3893bb03e47c849d7827a0bbc084494188ae08d40d989411b7527462918b5a936f13cc5ad48ffa29e09dc3dd412598ae0a8c2a240d3824a034a469c6b90d6223161a98b9a90df078c50a45f38c7202cc246c00f0c51030631e8628816703d406680b301823cc406680c1016612342e5c0f501f23e22246c0c101660334311800f01ea03f47d984f521f218ac7cb848d1f690abe4368bfc818302cc06082af09f703d407c8f28855f0304059886f0b9607843158a7d13c903062e580b30c46002c1578a8909ea03d407c8a4905ea030451e8229045a22747c28bfd11890d5e17a8bfc855f03d403982af06ae13d42e581e10166188c47f84fb0c5616045fb89a9093e216442a8843090612445898d3b0be639c227dc4f50c5612347d342af86ae13d42e582af091b0bd424642af81660aba060c5cb067e1f7c060435781fa02cc2e5862b1f7613ec1ab475981de39021abce6f09fa07841ab45cb8166172c31786d48b9702cc2e5862f07c303d41f045cb8166188c2e584f517ee127c3ac89e48b9718bc3b143e181f23e0a1cec6230a821b8a092c00b02490abe31580d31db5049625882ab1616049406540c189ea299a059c62f016502f60f190c28167030405980bd019a03f480940c181fa02cc05e80c10c5e43f2060c0c103c602cc05e86230016001c31780f91f961b3454d883109fa105c20a848b09221124746839d088508be43b86e283ef115c62041b780f229a2060c0b3017a0304317900081a72a7c46940c1818207dc05980bd1af22072060c0bd019a40c405e80cd016607dc80940b381a6030405e80b301f203f408f807300da29047748a8305ea13f42e5822f1c15047e0f089a681a7030405e80b301f203f40f081e5150a0bd427e80d300e61c740db89dd1d32172c08f8e22836f1a5407e82ae81a7355477481b71fad03060608073017a02cc0f089a701fa0f82060c0bd016603f407c8ee9166603e407e81e5019a034c7f48f6f1d56030427dc2f509fa1c721abc76b146d047e09e811e855f03bc72641858c563aca059c1e1030a01bc3b587dd0ec206ac15780fd017a188c1ab84fb04c62d3c0f58229016625347ae435783c20614037876b0fba1d840d582af01fa02f431184fb04c625340f58229016618ac81c4185817a03f452080f900e206141ab42af81f203f405e80cd1fd23dbc03782af03c21d743ce876b0fba033427e899d218628e475545cb800e03842e5848b04fe025a38ec49113a1172e27e82f50016001c4eb8b210276172a117c22b027a08ba0c2c4fd05ea07843b5875d2102430c3ee879d0916042c0c2807d15051c3627e90a88d9f04f408445ad88ae36ea27dc1e100de43543df81ab04be09741ad828b02da) (q (ReplayFast.packedGroup 6 0xaec15c894304e2239a091c91f051e036c46b81e103c6048c47382d11226029414687fd0fda20340eb836506e2100c1988361124a0d241a5891911e600dc11d43618662078c1898315022a043c35d893f11e60d644a286bf129217945bf43438b86445c0d241d7923e078c147812311ce0b4448980a5051a1fec40a87f90c0e075c06d88d71256099c480838706c2251c3a7838910320cc41a18402870f0e9412d4343923e0a3c168891303c6048c47380a5051a1fec40a892b04ce24043fc860703ae0f941a18925116224ac1b089470e9e0e2440c8339066e25141ae88f286c3170c45681a48687247c147812311ce0b4448980a503c2078c19089ad1de10b4648f828f0246239c168826085b7078c1f38331038a043418c881685a30a3c06d88d703c60dec1b28371218a100c0e5810d06620c642f5892512760c4c054880f0ffe0a32147c3bb075a0ee44a4892b12260dec4724123923e078c091828e84e3036c47841238ff2223406d81231afd099e0ac838706c1048e25b84d70d1e250a06dc2b307e20a6406d88e705b60b4c48681231226248c47285eb0d11048e486891f03c60ee41479117123607843fd9129024624041c882668247246c0f081a50b86251c1c9826681b70a6448f83f10566078c091891905a20b6448d890d1286036c48980a507720a34400894b115e01d403b807b120224d42e081a482470a641f48123068607140e683d7121a252413884a886870fdc09185c704520a6448f82b303c2078c48980a507720a3440087fd12961fb425d8ef11bb2037411d9097098a0d0c31f892f16a225122e3c03711a223ca25dc299123e078c1598913014a0ee414687f90c0e075c1f8826f1236140466e84bb124a0cd43f588188977246c14c891f03c60acc48980a507720a343fc81d719ba0d0416e892107160cec40c434185320962091c2290532247c1f882b303c2078c1a084bb1de209bc48d890d01b6244c66e812289770a6448f80a5122626e406d4341805e0c9c10f41238fd6048a06dc299123e0fa48cd88e5039625242e385eb0bce12ec49d893f01b62402091c10d03ae078c05283b9051a0d0440087f911e61f5440c81bf066a174c4928123127d234601a803b221a24ba3f5c39307220e164a3916f12010d060f081e3006e0d042ba823b07160e143f589211256202416e88178626249225dc60107e244ea254c3f10c02171c2f585e71276139449f8b01034a240406d8299123d036e25d82b303c2078c05483bb051e20043ff894b102e234406d84a90e7e01dc28f891b04de3bda580c3f106f603e40d381808e8f1d1c800492387d20b3416981cb121b0dec12c43fb9276180c0f185ed07f6179c4a4893f121a3c1c2528f07206a3a740679153004e389a486c6bb0d7a1b0c4a29083124913fe1be837b06b6078400081e309fe06a48cd88e507f64004345836b200e281c31b8639200a1d1e28f8ae889ff07840f1890d0e8e18dc27f837106f6235c005825d0cea0ca4110882505d124360f081e3121a00bc0118ef108d22382486c0f506e20d9446b81e103c622e477888e105b611a42018149063204ba3a3c1e103c61d1c27fc8b91de213fc47048f189ae35fa45cc37106ca235c6cd8b0112b11d1e1b8836506f6235c0f0825d05aa100c33a863b09fe0fd4019831711c22dfc77a82211da63bec2f2852906aa23c4491810f122119d60f081e306d63bc47c981ab11c224342348027094a2ba2337c6750e720df41ad81e103c6187c12e866f16fe0cf41ec85e50196032458584e5004200a41d78277200e40148008bc90b0222e2337c37106ca235c12e82d5080619d4337837d06f60d6c0f0800103c61d1c18d8b8106020d4c80386e30a322e0c06581a90392281c29d90009707003432b910497030dc41bd82e902ca002c6a64b7f86e20df43a445578aae0baa5bdc77f04562de68e180428de3002c27580050c621e522b6c56d0de117fe0f085fe96e319a433283a70b761cda5b6c50709d5139e22884e68f2b1e548984b0f80da12442434795885a1e542764aeda26210a42af90aa95d72bac2094ad384c61f5a564c63d03f903be03a80ee80b318e402c4aad80e22bb22bac2c30ae9021e003808694ff2ab453f455b8ab62dd2557c62f161d118631e846092b318ec5e241898c62062245ac0171169109e4ac8426881f00bc20740618026038401080608b9f15bc2e74a9989ea3d0247ac2a511e929e614c840290cb219438d4a6f8e621c62533c2ab222e3a5a52dcc59142b2abc0d948ff845a435a45bc01911fd09460158250824b00cc09244fb97be2152171c2e3116e13ec27a85f30b9602cc007844b082a20b485a910514d6299a4d3c7310cd923de07a8a9890f7078c0f080f51f250b8e171887b118709e44f6487b816621ec47b84f501ea22dc05989a7118628524d3c8f709ea07844f248f7916e1b5453c88b7016623dc43d8a6e91ef01cc4d348ef8cca19bc38c48bb89e62fd245bc8b711ee22dc45d861f08962b042408658917722dc45d80b308fa078446b8b0f114d22de45d85f3159223bc30f88b716d923be2f988bb159213d405988ef13f6148c26e885d0c42078407c8a5a93f703e47f648ef8be622ec56484f50166003c4fd918311dd27ee0f1847691df03e47ea48bb95a623bc05988bb10f617cc05989fa9177) (ReplayFast.packedGroup 6 0x40a481584f71eb1052e0a58d271eb9052e27e84f5207103a646b812b05d60bb418083c701d104ae46b8aae8247310c17640dd86320d44097408b832a022a05cc5490a8e1584221408b84c20f3402285e111ae36f412f89e7008e1ad202ac2d50bba177c344404b8c16152a022c045032a012c045804500aa0dc41b288d7063602e206dc0c3150e031a02ac37106ca012c02288d700aa02e615388df080501561be80b9123e01541dd83b903e901560458349123202e448f82b7069623cc0ea834d128a1d4419882dd12420d941bd8045013e078c14680550ff2251c40c8343071a2402025c0450556022c02582dd12420dc41b28045013e235c06d832b0636100c12e82b311ae07840f18bb105a60b5448c88e712860cec2e384c7047603744a587ee81b7247c045804b05ba24841b8836501b6011404f88d703c2078c802825d0246100c19782d3034604ac272893f16161d1a091c1e103c60cc418c834d06960d247c9894511e6246415b82910ffa1fb4402823b027a1ba417e40e9808e097a06dc4270089022e022842703c6048c0f0808b0dde400402280b921f6401c35a816505ce0dac7c9835b01b61aec291893f013e078400081e309b2281c2a481a9199a12c406540db924a02e448f83b30116248419981e303620c5205cc2ab0089022e0918925008a07840f1814b054635a46b6808b125642241d5900101b60d3c05c891881b7052c02288d706da0a9a05cc1e103c601141518d6d05de0d4418188f320063d2c27b8b0d09be0e2442a85750f3a239c08580b90c0e244c0ac836a8117011446b836506fa03a40bf825706620d44181834f123623cc48c80db057a202440c83930722251c0458900835b0dc4130414b824601140a5834f11ae09841b88c548297249448f83b3013e07840f18919056e0cd414687fd0fda203411d8313035a052c1a882148297043401a81e103c6052c10acf4b027a23ca0d6c02b043d048e4928045013e235c0f081e302460c141808309054e247c87d83b3035a0a343fe87ed101a085448c833504760c4c18a8035021a1aec0a586f311e62514087824083eb07d44894215808a235c1828301054e07cc12e41ad856e0ad448c81f31235048e49280e9035a1ff409141ad842a23cc492804b01d20df4490833303c6203418a86bb035a0d641b089450483244c35f81f587b225220d6c925009603a40f1892106662034189810d042a23cc1b881ad11ae100c13781f5048e052a10ac925009603a41b88921066606b4022809f11ae078c0ea8215054e100c48f82b304de0a3448d81f50ff20e2c16c88190ea6250a10ac925009603a4490833301b606c640787ff0247011404f81e305560a4c48f40e9808a0ecc155891e81b70dc41bd81e306c20c4c489810d022607242f3893e80970654022c04b036206b40d889250096011409180db11ae078c074892b075608541808403079a0f3c3038913129207443a6824111e60cdc0878249062509063a681d1124a24ac1d581e30482251419c86bf062a09264058809102a2064133838907090906458835c842b06c417380e98362012c09180db11ae0dc412b8403060207d411f835511e6036c46b83710806012c0d8812304ae0c040fa82491242246c1bd81e30c5e154407488e70342240403b80ff1cb107d60ff81d7800e0ba20d8c04b0362071e1b290668363048c1e3804b01b6235c0d2c40301a30c040da404b824607840f1804b054a3bc202ac1e1071e1a6417c91328097012c15281228097015409180db11ae012c48980d1124a069420181b105da0dec8ab8dbd11ca24fc2f5894912760edc36182db0e7e1dec46a41b181f203d40e241a586ca03446c6890104be0d9449583ef124a07840f18d6d1ad20154022812311ae011c13d892105ca3a1c17b8187146d034602a80db11ae07840f18ca909ca24fc80081a508060d946c680d104bd06960f081e306320c6c7c985232009034613d85590246036c0e28dbd065618142f583fb01da239a025c05501b6235c0f081e30352181c1b581ab036221ec7c9804b0632100c1b2892b02b224041d082ea809707840f18d6d1ad20154022812301b6235c492804b06ca0df412b840312360cc41b0880910320e2c1c983911242251c48083030117170c39b404b83c2078c0254055824607840f18371079a0f1c150860712263bc41b581ab009722c47c9404582460aa402288e70586246409182bf1236095c02580551256036c46b81e103c6209420183a504f6240404582e5042a3bc40688e868117078407c80f5038a244c0ac8ee101a239da02ac1e107ce0fbc1aa834f069223cc49082e501f203d40e28913177e03fc0818901127a16f489d404b808a239c15f82791235011609180db11b6235c0f181d712860b04162891b1232012c13a81f303ea09dc49080ed01d21834302804500aa016c1248241183e23cc0e38403034a244c1e38901124a03fc0878f2c8097048c12b88d700960854150882505cd012e06d81e103c6012c074824b1686022c1aa8921120223cc07f8f4a809707840f18ef10246236c022804b00b6307c7c9836b0356244c1e681c483af036c26b80ed115a11a446d80db09ae03b4009805b0246235c0f081e306f60d941b88257218a100c48d8913057a246402a8349048a09244798925021e3e4a091c91f0246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0a0a7c2b3029d0b0e8b48064857f18fc2fe42bb8ad213aa14dc2430536425a15cc033053a088c16c9142856f1a142578748856b0d4437742b38aca15ac27542a98ac621da135c46308d6005c13542a18abe16ec30e4299804604ba149c29320b616147f442938b0215fc7f742918c5e080a147c63504050a3613b825884eb2c5457e42718612155a134c3a1034d099e3fb8268843f1a4c333421589ee23ac85441e3868e27b448190fa83c31cc4502871b0bbe16c42c941b5855a0cb20d2c0d3002105c607e8beb21aa0c343cf89d705d104ae2d885df0c3903a61548a788117022c2c08585209d022e7f3857f1fc100060b8808b000215cc1be872111ae03a409582e70796097c8c282608257022c87d80e9011600042b9837d0e42235c1e7821e81d303a4045800106fa279c0d281b502560c0417541b583c2078c1b5858120010696045837d0d021d5a074c2a501d105c604580010ae60df410a871e81d343ec045c00111ae078404580e902e2092413386ef21120dc413881b5034909c631d817084cf0784000808b01d209242b980fd09de295c0b88329064e0c8418b804b0abe235c0da83f50396178c20183651726096a0e5c63b039509261248fd10afe3f2a124c585224108ee5e48521202d072e6cd8684836b0a940b841a58442209412e417181d2022c00081e103c60dac2c2900681d300042b988d70c0e06940b880e9079226e402387d6834b03e41bd80010ae60604303808b11ae07840f18c7705ca0f244dc825f05920e942018317200e15fc800417186f6279a068c01d1239022e06888d7011605c4615836506e2100c28081a50e6e06b618481b4834b00042b981e30b76012c02a4171800215cc1bd80f90302419c2e18d5a81d303e400085730c0e0dec46b82e51372097c1e680468117235c045826f04ea100c15481ac8117071c46b916504ba0b3c8a2405580aa40f42c28fd680ab15fc2c08fdc809703f427640018002022c1b8836511ae0694000826f0b3d01162d9859680030114045837b06fa01540b8815f01fa0dc402581cb01d207840f18ef1200e0dac1b2835b11ae187c000833d0476092414c840306320ba406e8351006204cc57485191559092627f86888477078c0f090051f2606ac48b823b061a0cbc1a6824884770ba448486c30d7e24444628914800303f446b81e10002078c30f863702fe3e4c0d5816d0f8222f4388873922b21a2c16784030636099c174417f81fa05fa0b8c08b06f6015402580e906fa0d6c0b8804483ab0cac372417f96e614ec19580d5233a29cc0994171893e07840f18ef106d6000430f907702be165c1af860d091212d442285390f7e2cec7c9404b855605c4074805501160df41bd8045047605fc065802d02be075434590770b2e18dc025835e83ab0114045837b06fa0154074817f06d60cf433786370d0d05fe0ea817e847705c4074805501160df41bd804501ea00a4065817f893e000430f84b115d241dc0af84eb091214648484171811603a41bd836b06e20d941ad804511ae000430f81a917da05b401487bf108a05c418c840302fe08ec12e417181160df41bd8045055605c4377815e84cf0d4c36f417185de078c0f0808b06fa03a4803835b0c3e0dec1b58001035205b43e088bd0e1e1ee43ce837106ca011446b825d04ce100c1a9830320063d2c88b81711d0e061c85486971209099e04580e906b6187c1bd836b000206a40b687bf108a01145f6802904770b4c45280c681d308ec0458371008a235c19e82a50c760ca41108227001603a462a423b854a08ea120c013086108ee045837106ca235c31d86851172366c0058403062e0884074c34f05d1015602285dd0bbe0fd402a808b06e20d9446b825d14f2022c02285dd0bbe17842ed80e90476015412e837b06d60904377830d06b607840f1831906360d347c9900504920aac77842498c1e06ac48b86bd1229015607482410dde022c02285dd0bbe17842ed823b01fa1024302837106ca0dec46b825700aa1a2416a84030632092406580c90042445c078424983c2078c778867511c20044044879880ab022c12b80e904821bbc022837106ca235c18b80550805090604580450bba177c2ed80e904760dc41b282dd0482095c1fa88d703c2078c34482d508060d4c18186e10491090602285db0116090407485df0bba08ec1fa82dd06a61b8418181e103c6092680190050dd2249a120c08b06e20d9446b859f080508ee07e860306e20d9446b823b06020c24201882304de007431a8241040508ee07e860306e20d9446b86ef04f208ec1a4840304830b2c16c8688847708043198635104507d62ef83f481d3022c1be837b02be0112045c04504c2022c37d81f5055203a412f4123a11231cc63b40e991ae048c175408b84c203a40f081e317e6235c803808b01ea22c417583c7068e087e02389ec81170984045819501d207840f18bf31de2235c10f900305320aa411d82ed05d60d1c8c9423b83c2078c7c9800f01fa28dc80081ab05c63ff4318821b220a18e480285490a46244210fcbf3008a0984045819501d207840f18ef103c2078c7c988d705320aa410f82ed05d60d1c19784030e820e8c8db421f8d2a07840f180fd01f23d2c80084f706d606ac48785b10a22180c2c94215874e2ca20fac0f903ab03f40af41b18296) (ReplayFast.packedGroup 6 0x428c37782ef03be076c3a48b390f761fdc66a40a9881e02a4058880f19b6131441e86c3086502a605487cf01ea07640ee81e70a3204c401487fb19d2139405583a520de31623fdc1dd03b203d40f38519026202a401a80b1085e185c30d8675107a10cc400846b046a1f123a3c4f106bd19d60378a2283cf02a4565822b086a20f433a81bb03be076c0f38cd51672218c51140a9815210bc39287cf015e03d420781d903ba1d1c6388c830bf300a42fc86748e8f102407a840f03b2077401181310a321d1c0098749101e336a3a4c1bb0cea218c39f474783ba076407a802302621464207907f0e92336a057c0f50c2e18240ec81dd0a861d1c64440a981ea07640ee81e70a322264098802318ea103c64180b100de1fec63582f7030e1f9c62f906b01520a2c05747fb881e320c0ef81db16721eec63f820b84c623fa0f3c435107a1314058c40f085e03d40dd81d903ba352c0588c7d00460a64098830d0a322b2c11481e6816306ec07a81d903ba02c428c813302620c340148ccf04161f9c87085fa8417103c0dd8c591a9502c605881bb081e352c21a883d0ee23162058c1bb081e352c33a8ccf086a1fec41b91031066428c3bf87cf1aaa03d40ec81dd061a1bbc09782ef000a21e465180cf0082082c25280b08ceb03d40ec81dd0ce91fee20781bb1a9603d40ec81dd0ff6333c33ac0290cea0c3409747fb907a1dc441990a3081e06ec6a581df03b6027c4318b390dfe351a3e7c725085e03d420781bb0c2e18240ef81d903b6077426c854306c604c4186802900461fec6a58c7d199e357428f8cfb159620f411587711a8e41ac59c87cf10c6317a3fdc1dd03b203d430b842f0c121c9426c8543026200a420788190a3e1fec6c7806f109f129462f481983ba076407a8617085e182439284d90a8604c40148363061a103c21a8839107a42d441a877110ce0df487d888b051641ac6c7472581ea06ec0ec81dd0d760cac099829905da14641be8819107242d44278c7d0e4a46b464a484f83b205fc07a8819107a1afc01481bb07f20fcc1fe83eb109e34e42628ce890f708ac0f6484f83b205fc0ee832b0266146407a82ed06fa206441c90b5109e20cc8519075107a1afc014800501aa0bbc0dd886710f2218c1d248798376077c0ed8b390f76351c3fbc2630fed219e8d684c519e9213e20781bb1a9636248d68d929033076419581dd18b604ca40bc7f9041d20560ef81db00260252407c1df03b20aac0d1480d8b021faa405c22b0ecd20266a888059a1e061c659480187f20ff401790b88fff20e441a89288ffb42a43ce83928ff733c428f8ce48ff30bdc3f347f7845607a23f7d0b5070d19d601481df03b2068c33a80c48fdb41d41ac47eb8ea613823ead0bd0f7a0e423e2c1df03b2261c0538aba8f83077c0ee89a313fe00dc59a462183be077431047b983be076c4c68a8f134201dc5b2478f83b2076c0be477b883e13b23b6c3f903b60ff40ee82090456092c09b476b87f2077c1fe81dd00461f123b3d0d107491d86318840522091d7e6428d810dfe35c23aec4df01561d4e001885e8ea3077c0ed80cf030e25a23a7c40700211d2e536810113e11d260ef81dd00ba017c114844915951d1e01181308e7f000c47c472f8006219a392cc910a763222388c0070c1207640ed861100ae05ec2c946e18922174a35fc1d903ba1afa057c1df03b2076c4b380af12c51b4e29085291b6905c66388171198d1b4631d90f88d9b129467846c3894a336a35fc32b025d1af611481f30e491a0630b83f903be076c30d83fd03ba094c2358c8712da270401b8a4a8cf724a433bc835070d19d6145874a8ce310cc001883c8cdf210c1c846218046017a30fcd890b02352a307c1df03b625f2303c1df03b21e3c5be45fd87f20fcc18581db03ba115c63f8c8d18ea17f417a8b910c9204da2fec4fd18ea08e422b8b110d362cf22fdc4a5086517ae30481d903b618440be817b070216422f3c2f70fb9174e27e82da84eb077c0ee8313072611248518bb900c90006000827482e300040b844e78002139a2e8c0010ce111de00084768b8f000453845c3800226fa2e0c0010cf5167e0008b248af700042fd457580021cba0fbc00103ed158e0008b088ab300045204557800227da2a8c00115e911f6000847c8a23000484545018002420227fc00115b1131e000911e898b000451944bb80022b0225bc0010ebd12a600086d088d300044b54431800227921fdc0010d990ed600083b487eb00042e843ef80022c5a0a8c00102a10f5e0008676879300043b643b9800215ea1d9c001216d0eb60009072875700045fd43a780021d9a1d2c0010ec10e4e000875c8723000484a438d800243521c4c001109d0e1e00090a4870b000449c436b800221e21b0c0010c410d6600090ee8007000400140678002019a1a6c00120f905d60008174868700046bb430f83be0764187433d80022a0219dc44d06250ce620583378c361844867433586fa015a199c37d19290cc611c8cc48107000404143158182048a189c00118810bf630b86090d6213ac369854a85f3102c30b81df0c360774005805f0be6118a17bc0010ed50b6e00090c285ab15cc1ad805685a700c484c41d7847e0c040eb82050c46089400582e885a3178c2a342cf88a2194460a8434859316f446542c58896)) (q (ReplayFast.packedGroup 6 0x276c083c37d0b2d02a620781bb012200d400081df03b62ce46558cbd0282079a048c0010376185c0ef861103ba02440838d55015208a401d803d0456351c67e813f1a9e143c27a895c827f000422486170c2203445818120820f00040dd8193020d02a60488001037602a4083c4511aa102a60dd8d5501ea07640ee8031026204bc28c830d04221f9c42e80a90ae6015c1be857f1ac502a60dd84e11aa9024601a800101ea07640ee8091032600c4097830d015205040f3813f0072041c4e441e783be076c0ee8965007226f20a0c40f07f20ff4129413f8122064c05481d903ba03d4018812f061a00d420783f903be0ff4083825312ed041e0ab8766815300040dd860903be07640ed861103ba00ec01e895112a6056c0ac8961042e255a048c235006a000420781bb0c120fe40ef81d903b6186c1fe81dd0122092c59c813f0072041c40280a910c6079c0c38817192e0a2c25a8870820f000409f803907fa103c1fc80350122092c0ef81db167211240dd8141089a02a4431810683cf326c0678cc6820f07740ed81d91376205c1c980a50f3a331c670810709e204820a0c13f07fa103c1fc80350122092c0ef81db16720764659806b019e0bdc67287e700521cec061413f87fa103c1fc80350122092c0ef81db167200042248141027e343c659806b05ee0e4c0f387e70f0e1e7418780810916084416f830d1b2e1bbc2068a5e827f0fe401a840f07fa024409f824a82830ff420783f9006a024412581df03b62ce4402813f83be076c59c81bb0152218c3fc80f50d7a1cf2048c091000204fc05882f70fce05042288d748283182430881bb03be07644bb81db12ca05644c2837d02b6262c2ca81dd12aa00042248b39100a1134108830d0266138c4c481210202342209fc00103be07640ed81dd007226f44e48157027e2ce44028157102e02a40528c97030e331a09fcd75102e02a44ca4091806a000420783f903b60ff40ee81e50456092c04880ab016200e44de815d13c502c605581df03b625940ae898a812308ac17b8090815303d40ec81dd0bf1024607a86170c1207640ee87dd0fce0844107830d0516097413181e905de03543778362800303d420781bb03b2077404880a9032600c40988519000202c44318ce9199e336c511885f0fd646b42b9833519e902c60548031080e024407a8421002100060ec81dd01ea02a4018812f061a04c428c86bf03260244058840f0376027c431813f1a9635546ae8ca319fa288c3f5885f115600042b984dd0d9208ac02b84f109ea13dc37382dd1ab229fc35b413f812206ec04f886303ba076407a80a9006204c428c8193027e34543f585730b06015c1be8d22827f02440dd809f10c607640ee80f5015200c4097830d026214640c9840f07f20fcc1fe83eb027e32e465582f70fd61f9c8358583051643ec661413f816207640ee80f5006204bc09886bf032606ec30481df03b61844067818712c625444b68393027e050421c877f0f0e25bc020807f010212e415e859300ae25cc5bf82dd0b4225d43a8838b0b3102a604880a91966343c05481bb1aa2061c20780b1006a02a43404091816200d405480f5081e06ec0ef81db167202446a88d851aea08ac0f3830f08121194008802919ca01bc263833288cb01d430b861b00361192263c40903be076c59c8d7501ea00443dd812d04c61bbc21fc2ef0a010cce04f80b103be076c59c80a91aea103c6c2822b07fa0fe401a824b113213941af80950f2e2d243e287c0861f103c6c281bb1aa203d430b860903b207742a1836302620c34014821119ca131c3f341e78376354407a81d903ba0cac0bf86bf02660bb46d280290a320df46728daf00de1d22048c0f5080e00c4008801b03ba07640988519032606ec048874f1aa902460ee81d901ea00c40988075080e00440288439061e006c097830d0a32064c0ef81db167202c420783f907e60ff41f58091198e34140f386c2812302446708d811ae2079e037880a812302446bc8cd509ea137403787528123079c04884f500de36245bd839283cf1054418882d216a13746c4867519d102c605481e701622264009801b0a32321c63a8c85032610fc64441e7815203d420786170c12077c0ec81dd03ce32cc6c28c8700460a6435f8131061a150c2048333002e41fc02e8ce504520002199c0a919660ccc054837d1b5e03d40ee81d905320d6c6cb86170c12008c35f81310a8636ac28c830d03763544687872509da13c420a8829105620bc45187bd06c21b2c38490bc8e4b06ec6a8806b0ae61f52199c609196606ec30880570b2e365c0dd8d5100d612444f68d0f04c60d0a0f3c0f5037618241fc81df03b20fcc30881dd080e064c01881310a32079c2108863066622d400a872500ae165413082eb0f73266c185472586fa1c946cc8cb709220c4a392c1bb0e4a1d3e67e843f1a9d1c9639287498b061faa392cd231b4210fe27a918c866706ec63e8c890fd615cc2c1833300ad10860ec81dd01ea00c40988193080e077c30d8611061e068c21c843f00a21c4412b87b90c52108424e41e781ea00c43a740b184fe1eea054c0b103ce07640ee80a9061a04cc28c8435098a20f2361c1df03b6326c59c8cfe83cf07640ee80f501520c3409780290e4a185c3048363000a0a64638840f19b604cc28c84351066) (q (ReplayFast.packedGroup 6 0x458431c8d3d0dee34cc28f86b1094a027e278912e806f00041fc81df03b60fcc34a8037013e327c59c830a82031f7c1c440a58002349403580a4813f000467c803705de027c69884fd0e3a04da04fc0370c1218440dd809f01fa0b845ad409f80021a541fc803707e60c2c04f8ccb027e007408340d1a332050a04fc00119f2034427b809f1a6d034601b82ef01a1027e34a83f3006e0fe4204830b013e00042528d330c7243e204fc03705de027c27880d180d20342050c49105b5027e01b869507f20fcc04f830a80ff34940c3807f0f120e4204fc0a10002077c0ed81dd19f2027c4b7895b020226ba04fc001013e33e40908187026f06ec69241218142077c0ed8971000233e427b84fd1a6e34c41af84390241027e09b861b013e182425a4137814200040ef81db03ba25bc4ad89af020233e2050c069006e0bbc05084f101a306ec052c001033233e2050c001019e31e434a83f9006e0fcc18588d91a5a01a40ef81dd014222d434a83f9006e0fcc1858121089200044278d32814300040678c7919f201a40ed8d3109fa02840018831082e01e403d8a588143000467c84fd0d2a0fe401b83f30616077c0ee81f300ca112439740378d2a0004052815901a2332c0508c9f006e18bc57280010c2e184400a8cf90a2e31e40678192806f000469480010142327c01b8159014a1a5430b81db0c2233e428b82f5036e064a050c0a5006e122c00080d11996056434a861703be07640ed8611013233e428b813704c6064c69482f5169e2b443ee80a105ed06fe2488c9f02eb09fc04c403782b200040528d310d2a185c30881dd19f2145c0c981bf082e0ce441887df02ea327c3dd8137002634a463c82f5067e00dc4f74175800203446658069000503460ac8001014a1a5430b861b0c22034403a8cf90a2e05d424e81bf83b607745c58a9501fe283a0bac0010d2a02940ac80d119f2185c30885170326076c03c807b14d2296417a82791a51056600080a51a6213f467c40d18002327c67c81371a520bd4068414586721eea068c001014a1a5467c86170c22145c00083db1a52077c0ec88dd04fe34b43dd80130eda31e2052c00103be076c0528c9f0036126c04a40a580da029205ac1d903b605ea052c1bb0002029467c80b509e20662052c001014a332c0ac8d3719f20bd469480fd01a204fe00e840507f2077c0ec83fd11ba41fc12940a58002056469b8cf9013e04fc0a282f51a5231dc37780d10c6a0074103813706b60c341148263193e06ec692818700020bdc1c981750fce1e1c03f80cf014a23ec1068d2c828b027c09f80b509e2000467c8145193e06ec0ccc7fd1a49051600081371a52006c04f813f0a02098c3dd413783b6077c59c40b58002056469b8cf9016a1a540ed8c770dde0d7c02583b1026e051434d81050d3a2ad20a2c1db03ba27cc34b874a826f0fcc30887150e6d02d60008cf903b6079c0ee89ef03b22b440cc819302b234dc202869518ee1bbc1af804b1af60ec40558b95172217641de83450aba06fc3e987b1028a00d401b8393026e428c05a833f228e34a20f3c00102b234dc67c869503b618440ee82f51a5231dc377835f00960ec40f381f101fe286434c8a1a83e32a8c34c8aa483cf1c545014199800233e40ee81df0326066463c88b503cd07a6224812083cf0004699809f0c12076c30d81dd096a12945098a9d01fe2e3a0ccc09f0002077c0ed80cf193e006c09f83930126428c1318b4f167234a20c9c1df03b607744cb897101fe25720acc00119f213dc0ec81db0862349407c817d0ae61d7209fc00100e2332a099c0011a9e338419e8d30825b1f2400083f907d60df44f68265025a0cbc3a086610e3504b61be80570376182430880910b25041e13c8290816301cc08f40af801a00ea053c37d05d902461be9088807b003c20485eb014d00ee0ef81d90331000601d80f5037607640ee8001065605fc35f82d302660a641768c890052321c28c8c7d06fa31c464a8583094a432a000c03d01220df4458830d21f60004145895e814f182430884090b250006000837d01ea0bac4f6826305de00f401d81f104f231fa000c37d01ea0bac000844907f20fcc3108009002a1ee487d40918076000422480911132188464a80b10002112444c8621007607740ec80f5026200a46388031190e32440dd8c7d03be1394057858321ca147c57d80a7136902c60dd86090c22165a048c03b0376185c30481df03b6024400280310052008c096854318e231f464a86ef211201bc177835b18ea02c46358b390f7631fc1318500816331c403785850fa9024628c803d0076000422480f50376077c0ec81dd025e0c340588d5d1922188403280130452024465f40b1816200f40ec81dd01ea04bc186803b020e31ac09f82f70fce0506354906a827f00ec0dd807318f9041e0008449081e1daa058c1d903ba03d4097830d00021124207876b007a00ec00081bb18fa01ac17b87e71152084432486c8815301ac17b4091842201ac3fc403d80760004224840f0ed6320a01dc001081e06ec30481df03b2076c30881dd0122352c054803b007a25444a9815b02b225840838956815300041fe840f07f200d4054824b03ce06ec0488d4b1ad6340c09f803901fe02c40c8413f8002079c20781bb1a9618240ec861103ba27240ad815913c6) (ReplayFast.packedGroup 6 0xcdc2c280b5015e368467084a51b2e18e4314865f0caa21a45bf409980ee186c308849d00ee122c01b8337000621242428653222e36841458769144e33840338d4e80f301dc2458099195a02946708337015e127c06180ab00f1030e01b8099195a02946708077066e1eec0098c851a1204f400380af093e122c30b860903b2076c30d81dd033e27544e38d4f02ae0fec4248482817b0d6c1778c76814b02646568071014a00640098d710a9e1f743f38b3f0ebd029603b833701321eec65640998c22186c03b8075093901e6337848280ef01dc05e80790ed2338203cc0bd06fa015c2b9803700ee06ec6a780bd025a01e42528d9680fb00dc1c687bf00f902160ef81db012901ee290834c80f30cf43e8806680ef077c0ed807700f2030c03c80bd07f207640ed83f307fa0fac03d8ab70c1e029203dc1d903b62adc2f5407980da124405e876900ee02f403c808500f633f2042c0bd00ee01e400188490ba601ec6ac83350c1218442b98593090612946a8862b0c721dca03dc1d903b6289c1c08ab704c605ec388808305c60be4644407983b2076c6678381156e05ec1718ce880ef02f401b800107f207640ed83eb03ba02640358769092201ec03b8cc7030e174c47e8a35138633b4088810f21e62a5c53a8acf037d01de01b81ab00ee09e403c407d8356059c16a814480f701ac1c987870b8e20c403d8cc7082e061c3d7808504c604ca03dc06b006e07640ed81ab00ee28d4041818718ea09d467f407783be07640ed807b146a01dc4bf407b83be07640ed807d00f6258a099c62b134d026605e8769013200dc0b48133192d05a60ef81db02e904ce19e85730669026605e81df03b60d6c02b80ab0726428c3b48ae102d2325c66d80991672098c40a813282d3077c0ed817502d2015c05583a520de0fe41f983fd07d6329c65587550516096c131855082d300dc02b80ab074a41bc304861102aa164c30b83f903be076c59c8cab04c20a2c60c84ff197e32cc29b86370e822e7c37c86dc826f1f7c35740bd83be076c09b80bd02d205d40db41f38b0a33d20dbc03703be07646618585067a325c1fd8849129e127c0cd4169817a077c0ed81bb018705d465140bd80da182430881bb0b2e030c09b81df03b206dc46e81691ac6352c2488653074e15fc6aa804b09e202f20b4c1bb0186076430486110b2e00dc0ee849102d206646dc858103e50666329819883e71fac5788111142106fe36d832e836f12441fc83f307fa0fac0db81bf1ac634e40f8c6530afe0e9a0dfc1bf03cf00dc0f3816b1b71079e01b8581067906fe67a8ce90ca612a20dbc6090c22165c0b441998b0a0e9a0b5c585067905a602584f105b504ce66a8c1d18e1030e09b81bb018632b46a7806b1b4218240ef81d90c22165c2c2865300ae04cc001839110921ef4244848702d6127c03e80c904ae23a2061c1bb1a9e368409b860903be07640ed86110132025400285970b0a015c09982570185056629187ea80f3077c0ec81db158a28ac03c8978826f1824308835b00ae07640ed813701fa05ec2cb4145835605a41c8413780ae18240ec81db0c22165407c817a81af1d4c4d440a585c632e203fc6531ae500f629087ea806f000401e848b00fe183c64f800f000e051401b8d3b01f203f46928d3705c634c4318842d09e20bdc1c680a50fce42d417791971a8218a41be90fb05ce0a2c186821d20d634b203fc1bb0002066406b8ccb007a122c01b8d3b0c620564216801b193e005c63c80cf19f204dc131814500fd056609b80010332035c66580371a7618c420286090c3618442838d370bd634942c9858100ae095c3039107096904de0008199006e34ec318803d03be076c2458099193e269c6a08159028a33e412f835b0faa04da0ccc001007a122c0ef81db037e34c206bc0011362098c3b48d410ca6077c0ec88dd1a5a09e4694822d01ad064e2258c5e828b00f424580010c2e18240ec861b01560514307819f00e634920a2c00100da327a09fc013028a205205ac0090f7502be0ef81d9018a00143dd403d807a000401b8d3b0c12077c0ec86110c5604fc6a081590326332c46e8d2d015e06dc005802d004206646998c790156165c2c88487016a20fc422835b0c524234401870f0e460bf427885071a62113420841b78002064c01d8cca833300f4000800b0f1e349403990a08327000409f80711a82056401e83a682b300042b985850afe349469b80fb0f1d04fe00080371a7618ac01e8769199604fc84d84a504ca34ca09fc001027e34a40ac8d31006e34ec398862b107e428c846841709e21ae417789f903dd056600080371a76086c202813f1a521da4665803d0c2e18241fc861b07fa0fac8b0863b0c7234f437b832f1a5a093469984b5045a12941638b1b0d822d1209fc001006e34ec398862b04f204fc00e8309040d00f600080371a760fe41f586531a8218ac01e84090ee6458431d8121865e024201ec0010ca6350401b8d3b0e6234dc0908d31027e34a401e84f519f104fe0ef81db0c36184459c849d22b900f600081211a6234dc3298d410ed2332c01b8d3b0e62105c4149075027e101c01e8d3310d208dc44b413f90e6000401b8d3b0c5618a48b0863b0c7234f46968d33045a0a22090c0011a6e194c6a08769199600dc69d87310c56185c1fc84050436)))) (q (q (ReplayFast.packedGroup 6 0x1452242c4f30af51196494811b0f5622aa215c5db0b2d10a622582808843112c67d429f81fa00020ebc31703ad067603882f6826701ac3ea40e3838203cc071811102660672071c29f01c6068a20ec4ef082313ac207c447141617742d8918f024110362ee84c90241100e2f181de87fb0efc10382050692056a1fcc56914f90ad63a984dc829f053c2b5885105690fce1be825385d6094c17641e9803a18d45ac820305de08a43678dbb09e207a21f5c6e921660d62129c34704c2094c12f43db84f2041c12f825d040e44ac16582d4867318e419c914908b614fc09043d1a15e010a1e5c4d709a219aa1e0c4f1133e1a0a0e6c44b180505f60be81cd03010ef622b823903da280432843918c4614ec371436f8a32355c20a41298252060a1b1c4a52125023e6d8858f144e0e040478180868b0aac46043398062110a19bc45704722baa19acc590cfe1f9c34d864681cb223c3d9409581ca02520c5c53903150cce436838481ff03fc27743318ca60fba0c5c4ef006203fa0bfc18b0a1d05e607a8179233605fa18fd15b03b21ad218ac2cd22e107261e881c885b30b641a48110861f0dcc39083cb05d90bf616680ec85f318c462242e1877e056a000c00119d50b7e03883ac839b0f0c0e641c98bda072216ec9f508390236268808c85ab0e5c1e08110858f124484942bd854a098431d8959077e054a153c7ed19f5046618885290231076e28381da8543448c1c34299846a3d2a148c84d09250a3e1168dea85133e8c7d4851f1f490a063f6843284eb0d6483a85c108e610ca138c4ab024107be0f78a7b0829095e5de900b203613f47a84253878e011a098c64107ba282c2ee8120807304c409c856b007105e60bf853b013205e42724245819a18a2121c243048a0442126c5e3085213240ef424b89d6169427742378a0e078a10ec57f0759085e252912e841b112c20841e383c613aa004c0090c5107ce17682e9119a0e5c08841e7846a46c2000c00104e1078e000879481d3000407441df80022bb20eec0010541076e00086f083b300040f1412b800204aa0e1c001103906fe0008aae8377000437a41b780020a020cfc0010af9066e00084a682eb00048d1417180020a9a0b4c0010ab5059e0008c5482b700045d84157800215120a9c001163d011e0008046828b0004597413f8002162a099c00106dd04b600088248243000430e41118002100a07fc0010c46111c2ee8a0b09d6232439340c38d5615a41e986f9063e04d2057c30d0a3224a2055cc290c2a306204cc32b05d9023604680f081270a0c16c828e810b070c6d4407d882e015e846838480a303b43cc8bca807704c401cc34b02a500de31a8a8c800306ec01b80010c2e182430880930186152c028859709ca00e46d58d51052636940398158807300dc304861100a2165c04986170002030c2a584e503be076436980391ac635746aa857f13261fac24f819b013100e6304861100a2165c04986170002030c2a5805709ca00dc369835b03ce01f406186090c2201442cb80930c2e00042a583eb00ae13941ad81e7006e1b4c1fc81df03b2076c0ee81f311ba0cbc01c89c514ed00e606186090c2201442cb80930c2e00042a583eb00ae13941ad81e703e600ec01081df03b2237430f83f9065e00dc36981dd02ba056c0998ad713a6260401c8311192101f61f580510c1218442cb80570126185c00080c30a9600dc1fc81df03b2076c0ee8a1d15f62a9c0878bb3065e0b7446e8b9701fe331a028c05100fa006c24d8084814b14a41dc407d8186024c01b80a500fa35746a88529069a1294057407d800204fc052809307f20fac3b4807d0156048203eccbf19e2347c0c3807c81571da4052813f006e04b41d29075015613c4294811111b2225c0b8411180a204fc055850707f20fcc088412d814a1da4096413f814a02ac27880c3012600dc09f8dab1b4a35442918468827f024c01b86d3074a0e3483a90b509ba225c3b48ce8815702ac19a4133806e1b4c39f40ab8186024c30b80010c12152c0288405006e18440559137000e10ac2248769025a0e9483a80d90d9a10ca096c0c31aa2202403e8ce48187014420280c30c6a441a061c1dd00a2077c45a80930002185c30483f907fa030c2a3812d049604fc0a28133006d04b60ee805103be22d41fe812c827f182400086170a8e077402881df116a0fe41fe83eb065e092c09f814586622ddc63f413f806e07640ee89d8826704cc08a8113222104ce01b81d903ba27840878abe8187030c07e80510c120fe41f9861102660c2c2838880826701440ee81df116a024c00083f907fa0fac377832f025b190401982a50b51030e19a805101260fe41f980c30436044618587568187185c1fc80510dee101400083f307d6188c3208315065e1c5437790a7061502d6202862d220902be3b48cce814b1da4431409380a210140499104813301cc0388cce812718b40284079800e1dea03bc44b06250146049807700f20ce4308861b093a02d403a861707f2077c0ed83fd16721eec04c81fd08da095437c85170bfa014204cc63923721192049c61b0c2201dc24e813f00f3026403c8573012601cc6a7409980f215cc04c809380ee185c30481df03b2076c30d8611093a0cdc0cf80070125026604c849f00f215cc02b80770c12186c3088d4f093a) (ReplayFast.packedGroup 6 0x1c462ac8e4e8e1f01c425286708e1318ac74e8e6905a63a5a37cc623045208e411280251b851bde2ae8e568deb02cc001873f10621acc20a8d5f1d1919564768e5687a7194c2e0439d81661952169c0b305a60f4c1ce46cb929a2a24870882f0d951afe11680b30d7e17b441e84b48de308b41888a2e8db718ac3168ea48da70af43ec878120ea08e405988110b5a13c427a818509d61464602862b1ce2062c75645e98c56374a0c0c4e30c8616f40c042d981fa0f941f883690d390afe28f836110ba46b2006c32902ce44140068958856f295c2f440598c46044402c829d04460b6415b4167854a02cc19482bf05d20bb41a7837102cd17a62f48446856b147c27b82b48caf12944c946558a6e03fa29fc6230556097432b86868a5b14fc3a088130a5a1954348813e8d9f1a8c34f838f0e591b3605989308427084c0f646cb93560e22129c35b04a51b0e3ee87e70dfd1afe3b887df016617aa35ec02f064e1ab2358c58118a517f605985fc8d5b02cc31182d585aa0ba2057c0b30c4600cc06f80af01fd1aae01480ca8d530d241a786ee866b02cc177885b06691a861219096869702cc1a5835105d104b612d812d05d519de311832901bd07ce37486770d8d037e01980df016607cc8da82e88d3b0bb438f82eb07460d1c088469981ea3e5a34bc45b0a561112341c75315f103361be80cc8d0327f428c82fe816718b405946659512197e32983888be301c42cfc0731dc5128632983c885ff13dc17a8c3701a62154114879d0be20bfa069c33f175e30da066c87509bd02ce07e86650b3e03e425080cd0cbe01c4059800310be047c06985f9155519d603883c88ccb0b5c05980f91fa612842c080cd0cbe167c262885f15f22b9a250c0cd0cbe02cc03882d720521284317900b0ff21d52250c0b301f23f8425080cd0cbe01c416b90290516199412e826121f6402c13b835b01161f54751466f80d20e32332c0b301f203f40588fe081a718bc55440cd81a6199405980cd0ca61da4824466581a602cc06680f90aea3f7a179c2f315f1197e059865f0c5e3bca32fc0b30cbe18ac787465f816603f478680f91dca16042cf862300160bd40ae84f715f208a411688551dfe21b41128bfd0cbd198627b84308cbf0ca47884647986a2be2310ca89071117e62c08af882bb0bd419f87dd0f42217427b8af90216057417b459f816603e479f84a1019a3d94311800b0bf23db4329859e8bf302cc00580cd1eca18847b580f901fa0df42fc4621816612843f4852305ae18bc3158f591e9a1b5c7b4461f871a1e7c36741178916045a2fccb2b0e82219446745e580e60bda2ecc57f01d5175e20381fc8a1f1ba4668892885ab0b54176426d88a208d4439826c8257159c09544958242143c24a86910cc904c62d8918f0261175617583fd05d1100e0198641002e27f422e818d0806110a0c6c18d184516ce036849103ed169e225820d1abe10d215ec23903d9085e279821683c30784023411d8e9a047205fc58f017d06660398198810b181404241a5805a069211dc10d047506ee2d181ba857718ac15d42b99b820af2098c0330261037607a80dc80b318ec15c402b80560162047c007011d0be628382f887b718bc1ed4245801e0912049c01d01250a5631c8c9883970a540e5455b8bba0112170c34905c1154e25885f8881b16cc206418b81ee062a261c5b5118d026607a8098836b18ec0da4461804e11821dbc92917fa1ba46d686a10d8a194426185a7076e154c21b83850baa1bf4603419b833606fc00843d188a208d41e88c04879f14841f742d78c76002c4ac82a51b2a088c2eb82e104c1074612a824f069236fa08ec1d10bb204720bac5e30bca1a2a075c7ef09c1017e075805e81db178c2f2868281d704842b280ed01d60b5c0ba40bb81762982144c289079e40d4290903a879f148c2949030853304fc277428f851e08e414c40478ab627b431587310d620d4c1cf827302220ddc38d8261079e011a30ecfb7094a3b72220c63d0a6e110230dcc3b06c1185e2ed854b0c16165a048c09103b21d5a183c40701810c0e181830702211856417885d147518461a88d20848f1d1409141b7822206dc12381fe8c1f18bc45b460980da0282140c4510501181e07c85fd86f6094a046c2ab04ba023406345f9805a34fa06dc02101c2036a2f6c8310fbe20a483785eb842210040f643cd806619041114237881244120c1c631046d02fe204808f070221fc0088183017e0f3464e45d38ba63ccc27e8fac8ba713dc2798f2e8b531fb406c428f851e37a22d2c74d19ed16867fe844b1ffd166680182391c491656527846f1499164e07b802f064e145e28b82e88b1731745e08c088afb01b41d3441b85ea2ff4116841b113d15ae3d1889e8ad301b41e4455d889623b22adc62b16cd15461168a2e8a8b15a41ef908305d114fe2048bf122c2441415d90fe8a2f0b5484445158a0e13b21d8c44b01b10aee312862307620aec68c42d581be089c8da82d489ff14cc26bc50502410cce1998bfc898f1614263848889a3188c35b40c58996135406244c787f6212225cc6230dc61ab417444b581660dbe22582dd86de3022168c44505a2110a03cc6310a0e109403c9130834f0b74382839b034d0876329821c895f00a43cd4271895e09c2253c653094a0872249c44919ce)) (q (ReplayFast.packedGroup 6 0x146431181eb02ce110c2248415105220b4439887d0ca22ff41168cc882cf14640c581eb09e218ac0f280b30872053c0b385530c5607940598181061a0ba41cb830b07ee0d3c0c78064830324a44508b13030107ae278862301be02bc18688a10fea0bd41288180833f0b8433541818316394c71f85590bfa39520bec05105fa009c133818b0a6614ac31586230db639c425a8e9b01be0c5c1b3882b108607ac5ff845f024216f418684190a3218b431580b30c4a188c008804d059a06040cf829b02f90b367388e8112f61c420f5c62d016607ac3c684c9093907ae21c818b016607ac166822905d60f3430882c286cf188c06f8317004e13c40c58417082a122c224844303d608a41e6916905b3027403241eb804e188c221862b01be0c840c584190a6618b416c82cd112220fc0ee90a303d6098c335867906ca1a8216cc0b305d60bbc0f687df0cbe3aec38f84ab03b90b3601386230886037c18b832103161064299852b0c5a18ac44881dd05b22e4c0ad8d2102221a84166806485b3127c33586790d420b641b38ebb129e3a0225ac02709e2062c0598623041208b46b386f10fce0bbc41786ef05d610541df8449065e110c1fb834b069201942a9818e85fb13c4133851900a2062c316862b05fa08b41e0844f0db639c46e98a151acd113e36b8a5303ce371217ec4f100a2062c31682fd1d4e39cc6ea89cd1cc50bf6028818b09e218ac17e862d00a20f3c05788a9114220bc4368bfd05ea396c0d98dc2879f0f3c74a426780a2062c316862b016603fc1af8033004e13c42a282671d363a5474e83cf917e372a133c051004e18b4315826707833a9c75c8dd50653115c19a881084cf07940288033004e093c016862b04ce0bf636d8e711ba627347304267845a18b43748b4d04ce39ac72482d39ace06743f342678dd208b40f38c6d18d237141888d670a4e14743f387e10fca41bc417883506b2105c2d586c68433396474a89cd1b95059e05982eb05da048c1a383e5061504ee19582d280a304ec028821904ce059c16086bd14a6148417e83290c5a3a9a17ec0b30d5a0ba401282ef0e5a06f615e8af71809059e133813b00a218ac0b38eb30d7a39c452a879082cf099c10c813b00a202cc0b38eb506521ab4174802505de374415e90a30fbe1c541c24167889613cc0de80b30d7a39cc19486ad05d20094177816684cf086409d805101663abc755862b0c5a0ca47568ea10d5a0ba4279802505de20446e742198276014410c8eab0c5618b435e8ead1d4239b437484f30a46362c42b88551146428c364830d0969086609d805104321b6c16086e90a3e084c39680250d5a0c34494867b107622a442e847b09c1086609d80510c56112c13382190d7a39bc374844b037a14a406c82131072374441a8025089e1b22133c44b1d661af428f8e710b160f3c23c84ba8277014405986230276099c31583c11d5a3ae422586bd1ce214a416e858b17861f74443848b09e213ac27685db0a96184c15985610d9e08a411c85e905fa425a367c0b303da07ac32782ef04c61a3417584c30cd50f06133813b00a20f04757844b05ba0d8438a82511ca21a6e26285678bfa3a0a1e0c26700a2159c1e042dd8166438441782dc87831af4736844b0782438441784350d1f1054326c5190e8d0f0622586bd0dd2188c44388a90ca2192c11c868d1b8a0094356830d12521b1c28c873907820d7a2b3c26700a21ba42b38529089630245e18833107213f443588350ca224a418686f88acf1ba41338051196a32c42b38a2100060bdc45583930fba12d418689290d8e1464293851d06be13c416d85aba11a21b434f84150b561bf42298821164e1b3a2b3c07104a2392a25ac0b30d5a0ba401282ef057a373a227c30d0d59099e09d80510db61af4529862d1d4e3a8429486e90426373401286ad061a24a445490e101b21124450886d10d620ec35e80b30c46099c1148223059e2ff427884eb09da176c2a5861305660bf6032825105f90b3e17a8e5a84cf127c6d6868d0ef9084e11c82ce82cf20446e2413b82ce014613382130c5a18ac74d844f1d323a5c74a844b1d3602cc72c84fd0aba0bd4414883110222c1c0f790750f46372c114826318121464084835f104604ec448856700ca0974155805087230cac1c8444f9d2e3a5422580b309e6290c3f98831105a39a43d190b5089e008c72c82f518c630dc0848e9d0a3204ec499444f9d2a3a5c22584f30fe639a40f28dcb049e119c11c91b116320cac74e42678426099c582862b1d5a08b43f090a3067e3972133c213160a1f9c870882f04ce12d41098b050fc2428c11686db067e2bfa133c2130e76099c160c62d1d45099e109855105de2c143f3885d04ce45f45298a830a3e18b406a8ea684cf084c58286db0aa223fc1c587e110d608b434d86510c9a113c160868f04ce225239dcb050ee21c541c442a18ca60a821a9c3530615084e186821301660bb41be8e9f0bfa10ce73c80730ca62882109c30d016608b439d8433041e1f64109443381660bb4174837d05de3ac40f690a30ca60e12107d06f041e0a2c43990750c46112c219864f093e2eaa39dc30d0c5a08b405982e905de17f473d807303211cbe08880e916451cb63168dcc8e4f2e14392ca8b12511c7605980ff073a146433d8e908e2b20c441e844b1355) (q (ReplayFast.packedGroup 6 0x2ec55e404181722224072822d08ae06cc32784a30fb2428c3c0906f00821d541c980a302c103b631680cd01ba08b431580b30c46374429b835f01da1f648378b0502370c3417483f9045d03b619f8dc281731f7c3b880b881bb19dc74c839d0a6e009c1af84f10431033606684f301ba039420b83d708ed0396414883120de1f7c05c40dd89e619dc06e84df1b9606cc25b882f09020d8206ec85710aa41bc851908d017206cc6e540cd8cee188c01386150fba1f9c44e83610172332427987f51a56215426f8703019a3a7a05cc0b3045a17aa021c6bb1cd20cac384402b8c56014431180b9005608b402186db1d723a6c35e80df1ce20c342918a551b16463442b86491745010e015822d047202e40288623008637543968dcb0dd200cc35e80df1b8a0c34291861511521b22021c62d004e010c0728e951cb61af427b8e6b13a20372072c62309e6185406ec6e90166227445486a305de0bd41748e59061a1af449485231ca5010e3118ea71d3a398c17a8a9310aa094451d8e510d3620c2015c0b90c5a0144311802b004e010c06e8ea71cc60cfc30a87dc81bb009c316862301ca037435e862d1d2a396c27b841a81cb0394735852301a6396a072c0270c46037630a80d18166188c3ee8887115207b4200850e8087014401580b90c563ae402181c31d35010e36d862b008639c46b387e710ba29546c540438db60144315862300860c3410887e714aa20bc42e84930829010e028802701660bb4174839705de07b43ee882f0db618ac02881e50c462954185841507ee0d2c1a780dd089207bc22184cd017500ae05c862b016600ac36d8eb91ba6115c0768e9b030a1bb4375811b021a034418682e905de07b419b86d30fb21e0483788730082010c3aa864f0982050c072855481a3115c62c90d7145e1f9c3f0838b0f062dec17d804301a2201a08dc62b1d3639c46b387e70b8617f474040ed8c561af473889cf1cc100ae05c862d00a2188c0768ea7005639ac29186d71d2a037c186892911521ea442e854f023613840b181ea805718b40768ea7017200ac315805103ca188c35e824f1d2a05f409f4185816619fc328830d111204de09b82e882fb18b427b8e5a827f00c4374817d083646042988b470a1a167430685b90b7a16ec2368b4114a22d7459e83ed097a0a443e540ed817200ac316862b00a2079431184f301da1af4018824f027e1ba48d883cf18da106c0be91810a622d1c286859d0c1a16c42de85bb08da2d4c5288b5d167a0e5422984550af2074a0bec445120e15b48c78b46827f0f0474e40ed817203b47398dd505e2398a076c4f30c5a014431191b11b8a148c26e844f10ae0f3c43988a30066037c186850e817300ac02882c1030a3ad41238eb50c46009c05c80ed088a146409f8e6f0dae3a6416680df0fb20c344518928827f1af40be8e9881db3ad437484490ca222243ef82cc8173009c75a86e90c4608b474c80df061a02e445089290a3211142248e5f09fa0bd449688ec817308a41168e99079a188c35e8027211a02e42228449027d02e643580271d6a1ba431180b90a8e0b44224864b0d1a03b205cc6030aca158416180b8859b0cfc72f426790d6428c22b8239094646c2123cdd1047246cc72f417d845a05f40f687db10fa2da472f417d85ea397a09fc8ed1cbd013e22b8335077900ae02882670056013c05984ed0a56062c311817d045208e411685fd059a0c3406f8dcb013a04fc12342cd8a56146431582cd027e0b6412342cd8a32062c315809d1ba6371c1708928813b188c013845f08861334032834b013907ae2fe8e7a82fb0144133802b009e02cc27685190c5605f42c38589059a07ac16cc2d91d763a1405782e187f622aa16cc6530cbe19ec1fd8e8083d70144133802b009e02cc276817d0b0e162416685190c56091c0f582111d761dc432f42cd80a2062c311830d01be091c1888e750537194c0c7424788663a7a0bec05104ce00ac02785330a56062c316862b0166188c090817d048e0c3417482ef05361ba416c8e95077a0b346e542d98dd202cc18682e905de01440c586230622294c1de8dc5059b009c22f84ab08850a6e73883111d35091e0be805104ce14cc29581210056013c05984ed0a32062c31581eb0db639c474d8d670de2435c3f387e105de098c41790a310d61bbc17583bf09860cbc1e5834b069207bc209848b0d9d07be36d844908ae01942f441eb9252228445590a30ee20cfc1088e5882fb014413385330a560484255862300a2037c186803304ce14cc29581210056013c28c818b0c562ffc22484d502fa17f4166417d8dd202bc4428650809f02cc27685330a56062c311817d0242013c01980df062e07ac11482391baa117c22184cd05b107ae3158eb90ace01cc0c882f51cc5013e74e822d03163a740c786531d7a12ac348837d048e013a0c7c3850712428c0c0c77103da0844177830d0ddd05f62c385891d7a3a0c0b3c6530ae900ae3158051031618b405984f105fa059c7538eb9029e398c17a802b1d3a08b419f8b210322428c23c8384805718ac75c82f50c5a3a9c01584490f8e07ba015c0270c46110c01582c3079900ae3158eb903ca08a419f87dd00560674728416780a20bf4133818b09e21464316817d02ce39ac36b8e95015e228443682cf17f9059e374802709e2) (ReplayFast.packedGroup 6 0x5f61b280e882f3157c26b415d8c62234c2df85b505f1053e2828498828711648988425000a13246114105800e02cc898410389e20bbc08281030d6e1ae42b883a9137900ae0a78e991d3600ac74f865302b900ae015814f1d3218d474d8405037e062a015ce9b080a3a1c0bc8e9f0056050c74c817d031718a431c831f06fa3a5c73c82ed0a3e226c1868724830b0eac60582a682fb050c74c80f901ea39e47348e5905e2148c6e582ff076a3a5a0bcce9b0ca6050c74c815d8afe054472c414f9d36050e07e815d0c6a00740f18e5909e2053c199865302863a7a0aec0fd1d0e050c74f86530cbe0e1c3ef883502f213c41af851912520c3417482ef057a00ac0ae8dca82f33324199416384f22fa20b0d1051d39050e316816102861d5a0b0c507008d053e17782f50dde31dc743801d07f9050e0a18409029e18a20aec01703c5053e48583a3015a19f48db4143881200740cd40658c8213ac03284ee827f18fc8aa853700ca13aa098c4fb09bd04b610f8cf2825713d47a4411b85da0e5c174410f8f16104a084c4fd00f903b611e823f0221039e1b8811081cb17d4605917c81bf147c44b40dd809a1532061c07300e2390a056c365015902be059916316fe0bb2056c39f04b5028e116818e813b02cc2ac81cf0679026605983650259010627985ef170900ae015862b0c4a188c87c80431d1a027405180411d16148428f8e671d220cac04c80d50dc60e5c1a94041815e00ac312862321f22acc04e80c3015a0102061c44908ae11140138dc8815f00ac55980410c4a188c87c80431d1a13cc05985fd1cee465c1f98e92815b21548468654814702740158ab30082189431190f900863a3427980a31d162e1442a908d03663724013844508921952051c02b15660104312862321f2010c74684f30ec902760158ab30082189431190f900863a342798519013a1d94745409d8a3200ac55980410c4a188c87c80431d1a13cc06180a3170a215c42a906f211a21b40d980af1b923a44056802b0cee3a1c29785db0c56037418686d9042208a404e81210b6a430206ec0b30c460bb41748717019b0aa436f40c380562acc02086250c4643e40218e8d0c5604ec74880af136e2272057c02b00822acc312862321f2010c74680b313d60bbc174830d0e4d028e0158ab30082189431190f900863a345c2885510da00ac55980410c4a188c87c80431d1a13cc05180ad8af63a4a051c0b306fa0bac38f82ef0e4634aa021c02b0c4a188c87c804300a23a1a032c0330261014602884f10056003474886bd1cce010455980b304a217f47228e7700de06ac25b8dc9004a1ab418684650a3214a407f8e8a80a300ac0068e910d7a399c0208ab30c5602cc31184eb09da14648c080511d16037c057830d11521ea412885fd1c8a298c73b40518bb6146437480b3085e112c604854b10720acc2b08835141224a4087830d15de2fb417640438056189431190f90166010c73380511d2205e45b9853b072200a4061405180562acc312862321f2010c733804100a20c3403284fd1cad0196059802b05d20bbc0c58e8b00822acc5fe80a311390146312862321f200ac0218e6703163a2c0208ab3015a14643a3802b0082189431190f90dd201440f986c70ca62284749886d0eae0bbc35140518c4a188c87c802b1566010c733818b1d1601040568525194a028c37487e7113a0d84108906b0d3e1a8c329823304620eec1c785a4808700ac312862321f20104559840b0c5604340218e910622014427881e71b9202ec74580650166009c07f860d0c8502ee1888529015b1ffc60440658056010431580b3004e03fc38e84190a66194c0ee8e930eae1c7c1b2890a80a30c44086802b00822acc05984eb0a321ed4494867b045208d44548dc921c23024745809d028a194c74940438056189431190f900822acc05980431d1601442758519181220cc84686f680a3189431190f90056010c7458ab3016613c402882e907be1b8c28c82c480a302ec11480b3057600ac312862321f20c9418d830d00863a2c27880511566112c0868041081618ac3b782c5082a22440a78519105213bc36e906f0dea04ac83580ad00ca0a2c72280e71b3a044205dc30d0c4a188c87c802b00863a2c559804104221f9c051c82f0ded01460158ab31b9208d40d9820f1051010e0158ab3073a14dc013835f1b9213c44a08e56808300ac31586250c4643e4747402b80a218ac01580410db619dc74d80e500863acc1ce8537004e0d7c2f484f10365010e315813b1ce219dc74d80b910be08b4316804301460c34192821121ae1f9c13182f70bfa2ca412e8e8102220a5c59940a38c5619dc74d822d01660bb41748285072e0bbc1e2811103da1f64837875505162c8a021c4d901660d2c18d82e90a2629541a78b1d1452277a020c02b0c5a014433b80411d2a08b402182c10bfa39ec0ae8e5a8087010431680510c5600ac33b8e950166188c1ce8537004e0d7c39682cf023628c2020c0510c5600ac09d8677085e033402080431cde0e7429b802706be371427883288083014401580cd0c5a18ac06e822d008203b4013839d059a009c1ce846101ba0394116810d03ca02cc31187d90fba41bc3d08b05061a0bb4174839705de21dc3718e5f0a260c2c27e88ed02120fdc1a5834f0892043c04e844300ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9437181c906ba275213ac0f5060d04ae05c81d502560ca413a865308050ca626c8fd104920e747e6412b81720b8c0ea83a9025604de3298136856f0c34582412b85c608b42eb8fef089617b4095841484eb0cd47fc424780e2129a05cc32903aa091c7e58ff50ca602e413a8fe88173101c05c8628848f075406584090c5202cc1228247056e0e4632980a2856f1afc7f74247848e3f22122c537048902e605c8388848b13941af824b20ee103c2208db70c0a009c23641d5856e0fb41c8832b1fbe09140ea432b880e0932183c541065612e41834391856e0e441f6440385c604da1fcc22d07df260c2008a1e87230b8c1c880a687db3f1c19284f109e6011c7e6438f88961b2a0eac38f014d033606a832b019a07521f5c0b30a590ade0488fe1056e3fa40ecc3eb0c4a09140ec43eb848a0cda15bc5f3080e07660ec82b6866f0cdc05343df9fb63f7432980fd1e7a0bd419984f10c5a078a022cfdb07be3f64318804487bf3f7432f87df04720cfc79e40459fba194c1b090e1008a112430d80d90a323e1407b8b6c87af194c2ec40d3845a034a17dc63105f5034e7fc80d31e910bee70782fb1fdd0d461ac906f045608446b38007030a172a0c4cf41067e3faa08dc0fd061a0c44377811b03120c2c1fb86a906a2008c83f87290b910f4670684f91bcd06267c684f91e5101e607e815c808b141c03c8189084a176c02243cd8ca608421e2c51f0fd5032e18d80ca82bb141c5b6851502ba10aa1ddc405049b18a419782b68337005c01389fd08ba093422141438286066a18dc4051105032e18d80cb1fca3f9c7e38fd30ca60eec1c390b5079a194c32f8771045a359c7c38387216a101c01883c508920fac0fe8fe2879b0f347ef43bb81963f4c194c31b1fce194c7e38fe1045a197c50f87df061a1abc37740cb81960ca418d80cb09b20eec7ee80550ca60e1c85a89a91e790eee18d80cb07760f2c2bf8653070e42d44d48f41079f194c1db43cd8a3e43c21e5cf49078313d419243bb87760c6c06583c10ca615fc1c390b513520e14846840705c608446f38027078a112435981fd1e890f161de8444826f08b409b43c18782175c7fc43c189e6106c7a443bf8cbe1dc4329838521461bfa1dec51921e10eee18d80cb0753136412483a8876f147c2ec43a99fa2194c1c390b513523cea1cec6530ac5032e18d80cb1f9e0e747f94275889609d4288439d9ff6194c0518fda81970c6c0658fc51fba3f5c32984090cbe0d641c2878520ea0e747ea844b0a2203642fd84911f0a3b8c73c80f7134a381479e823916f10e767e2865301fa0e142048629069618ac73c8fd91262099c7024395881226941a58e7881970c6c1ca830d01963f2c7fa81418ca61e4a065c31b01960c341ce81410ca62c147f787e7089619120a0c0fd061a0d648378409069618a40a08042873b0c341d48653045a102414b81fd073a3fe43f087e504ce21ac41a8e0f004e143a1d4c30d0f250e8e025861706bd032e1868fd10ca6197c1ac877120ea316470183a31f92112c835842901b217ec145849f1f063b84345802307b2032a1d1c65f0ee20c3462c8e030ca603f420480270c520e7e31580ff073e3f321cac31b072a3f2c7fa822d0cbe1f7c3b889831ace3e2c1778164872b0e541d183a90ca63fbc225822d08121bbc17781fd05663fe21d4c3890fbe1bbc177898287471bbc14b82ef0746194c3788f9087470e243ef8982872b3f4432984090dde0bbc31482470c563f247e683950cf61934199439f8a3219ea1cecc4f1f210e5618882971f050e46171838f861a0df417582ef0aa10e2e177875686cf12441b1431b86360d4e19b832f06350d2e248857d1b0e209a19bc48d03b101de248806d00ed0cd62798324865f02cc0ecc37d03b20baa194c32509ea3d1a192c47707ae0b6c2408c5284a33f1c7e4851f04a10c6e15b800f014d0ade05380b30c51072e31681ca83a31ab431441cb854a18ec0198403056e0f340e581d0826b114425d412f825e455c09a42ff88a20a9a17ed0b514d50be620282f885f7005c0c2c51f03090be633b918285c30e241c2913d0fbe21ac27889e903d9063600b863d08ba009c0c641db8a42076a0efc63d000e002c0c6c445031a14f40ef413b82760c1a16cc1ed0fb21f6c851907510e6228c43e83b6859f147c2288da31809034e27b82f5067e034c51787db0d82207a166c52306222d8c8748d66826f287c1c4830d026d0b0e35991871a6907861be81e0842308ac1ac838520de428c108840110f50b061ef90ea8073178401c42bb842629240de42b39a6a28040f6428591a613b4023828483b704f41e8419b83b6066c25f8697081a111a0a1c5370a6614ac318850702ba050c09042a986f2044214bc0fd0a7200c4208843a852322cc83b42858b6a165a12dc6ef07fa31da128c44b07de2fd445d865309e23f340238fd0848f18ac7e68fd10ca6091c7e582490ac5091e329842906c220bc1ac90750166169c23984a0847f269473b423d8a32186a119c027024209c422f8d3e846341fc770422f976e1faa015c02b1d39087e86c821084331294776420f889244f20f9c4f1086107be31d81fc83d71b745d086e483a7388c1168e168137006c04d4139816603fa032c0fd00c900ee01d8138836700741ed419b8a0e13a20c5c4cf08c5) (ReplayFast.packedGroup 6 0x18c08c43a9933201e21d1c0730fd50e762c08073075902ae291889b141a215c24f87a520de02aa082c52107ea11a4224810486ff01b41ce434788fe11e4471432386fe2d840e091a707422642071d15b16c20d1c19180e2873f0bdc361439d800621242488b0f1b0e0b6a1cac4050fe10dae240847f219904a633e8720824f101409340bf8fda037a047c4090b1e354c0478381017e04a4008435d863e01e21abc49b222e09fc18d83538ce619a21a8c0b3153d066e31c819a868318e4246410589e20412109c6e904250cbe29486d681ff009c13288c901fe14cc1194329894a312218ac48b185d07660ec8360860f0c8c08842fb80e6170204bc315012d0b7e3168424822f1dd408b8c2682e7101c0b9411789e2045a16ec2f5042909ce1be8273068107e624881f8854f441480742a3819e114411a8251a2fe0e4a093c0f3024d09064179112847f441480b421f85ee1f9c1be89ed21f6098c145906b061a10fc17341bd94d6302c67d418f89e2050e3a984de820301bc16d40d380a2011403c80d30ca6050c21786271f96092408082510cae147c7708361054e2174224845109b6380c2788017020a41fa069c143085e189c3118fd11fea08b431b8ffb0a3e0f2c7f380d3031e27741888d67043e1f9c23f82f6831f3f447fd851f031e383c00b907f07723bba0c7c22d08a206f42008aca81a73f441a882fb01a5050e0a1818f0462194c116838506b2428c8378d670c72172c1f742318c723fba0f1c06d0759044e31b8112831f18dc31c8fec831318e47ef41438c723f2208dc63b1fad01e6022805100f20cbc1f990fb0c763f5c7ea88f7055614841dc8ee2813f027c02340798f9a0fcc0288045065e43ec145837d1f963f241f0852100f2040631b8fce80f30c4460c87e5216a3042022c0450c6e0142022c0510122040403c8045022718ec7ed40798ca618ec7ee4045865e03f40808231012201441c290a30226046c03c818f0312050c31d80448287188c1ac907506d6210c1c2886d2146189c11f801703c6166c2788142847f379c19f8e0c831f024403c81010462014411c863b1fb2381400b83de828741fc16f411b8c763f4a089c3850c460a8c7ea811308ae08e4133830682270d2c73e862704810406118809100a2189c197814300f208b40898ffb1e8e3fdc3298101067d044e07e818f0ca6197c08987df0ee2005c08d8b04831f35846b28fef1e920b747fc4143865e03f4118822d0122028c3298ffb1fde3f9c225818f00a62f3c3748f9110523fe41ff814284630144194832f1f9203f40488fd11f9e194c02886270c4608fc7e3836b06c20d6442190e104da380c00b859b046108fe329842906c20d6425290e1105e09b47708285047e380a197c63900a109061208e08865b0bbc1868550865318ec7e243138c7618e47ea430785c23faa16fcec106ae3baa16ec2f5045a106c6af82d88547112c1b085ff21c213c42fd84eb0a32301431d8e05072a3b8a0c7c44b045a063c3288645110d0a1624885a6844301b473d42198ca611f2108c2550441083e3298674839700cc0e5895880a30c6c02841ef805e0c9c4ac41eb88a21c3a0ecd0e1108e166a0eac51f077104ae61f836081ab148c87840cb800620f41c9908d089626ac1e440a780e212941d640518196003402884d9014e03547f2851f0256022c7f384e103a3194c3f7412b83b2029a06ac1c9019603547fd857f0ca6109c776821905bd035628f83b901aa194c2138eee81ab147c1b085d110ba13d406a40a780a204ac7ef80a71fde2a642bd40a785c60d4c05341538ca608741b0849f10ba0ef41ee405180a200340654125a0ea28b202cc44b144219c4238831280a3032c0288ff31fc201647fa865306c243847f081251fd2112c06c85fb1f16054c77441258ca6049433a8ee880b301647f48427167e3ba41b38e7e80b300cc20381d1065e18a2028c0cb012201447e78fe500b23fb47fd86530bfe13c42c983a280b3032c01980fd0a2e102402c40518122032c0288fe70ca60d8487081d51fbe07ac2c98f8683d7102429488971dca07bc86e8fe3061a19ea0eac6530066102407e80650a2e1464186867b03de3f8a0a9c02f05460cb46ce8152828718ac275853505090146065809103aa102407e859303d60e8c27881fd0c52083c329834b227a050c028881b0399083e7c888531fdd07ae07e80cb0122102401980998a2e01663148321062e00cc1528d6f013201620eacfc71fa2194c1b090e10b263e0c0ea83b11f91075607e84090066145c186910701660e7a0a1c025039a0d641c4836105ba44f443987df1fd6128c704412b8386032e18d80b902863f743298fc501963f4c095857f03d63f4c329820f1faa07542ff420f880e2b22095cfd31fba194c7eb82111fb2083c7ea844b0bfe0d6427e907515b617ec0958ee2841f3f747eb8fd30ca6091429b800b15b6111427e820e842310240fe41eb8ac63f620eac4f51e79050e1dd814301723f4c0e4c2e307e5050e05c80911fad04ae2258359070a17fc1ca88732146128c7024115828614dc8aa84eb0a0641dc2ef81ea822708441c290a307a102e618d80b881ab43c47a440b983aa02e426c815f019604ac7e3808b1fce194c11683852146044c35780d48227194c1c390b506b241bc7c38b0521e20c3408981150a32)) (q (ReplayFast.packedGroup 6 0x7bc4dc8ed91dce148c0e891ac822b070c3e481ef054a26e410482b9004a3654130826306b60a4c09d833d00de04546fc4339906220f41b7407fa04a01fc7ce43178ca63b7a187c06f00d239ea0dec003107a06f203fc52100fd073e25281ce860711c433842dd894a253a16dc58521790b562178dff0c3a139a169c6530ad10b465b4856b0e19054e038815284a301a4128427184e20ce2128c0cf04a10b3e034806f1cf90aa62c082dc854f023c03c405780ae444a151c57f07790a7631d8050810b1774042411b8236014214dc07307890a66228861a807718043058543007509a626285cc84af095c2bd42338b0204ca0b8c58502e105ee00b818282e32c3c3e190bc810701a404186190465021e204908701fa0dec35a81c113ce1c140bd858904d20e840b8808684cf0f9c133429786f61ad44f385b6821f01cc0c38491021d0a462c28556829f053c24d827f115a232c04d428f881203dc8424275899a15320e7c0710772073c1d6404380e2010a133c3f7063208fa04bc01b09360e0c13f8097222d0996225825386b241d421a8d5f009d091602590e309c908fe18182e88467033c42583a4845f08d416742238a060a620dec85f0379088615a8f5683e3160c03583c483bb1ddc7aa41a580d60e320cfc0a91c8905ce225814c82d7114439f414d87261cfc846868e828308bc1d6413fa22e3a3202fc639002e1174013803313fa017c221413b8626014202fc5e305a2184c02f4139892207c2096c0330386400202fc5650c16017a08ec4f51ec5045617b87dd177503fe0398220806700b401940f180e63fea068c491174e2c3a05cc491033102be18486a68147173c0a6409d802a0a7a04ccfab067a3f72044c4e505220d7a032c01507b500ce203863921f200ca027c057082900de09680368067024407e80330c7a181c08a4033880e18e40fe8639052e013c07e803300ca3bec77c8efd1da6194c32f83110ee219ec62c8519013a3762032c04f006601947918f270ca608b43db40658c720c6c02780330c720a5c0328ed71e260c440a04065809e00cc31c829701fa099404c808900c9026676f865306961d62044c07306220bdc3f38b04809f065c02740658c0e0112027c04f0c720c6a027c639006608240278065204a194c0444065809e099431c829700e200cc05c84a11f3d013e31c82970066013c132806507223f0a032c07101fa026418682e905de08b40c8404f8c720a5c07e8033080e019413280ff0146194c7d8822d0dd2181c027919b1c02009c20e881b01e2034429991811cea20bc11980af092216743c6841315e630842298455023903fe13280b98622026204ec0270839026607e8607008a094c04e40898712131430380b880cb18e414b822d00ca0a6c7e04065845a0b4a021c06d1c8900ce0218033080e19040fe4033808600cc32080fd05aa0c5c19080650a6614ac14b813f080e0264314813902d602241f8836917261ccc0d2858701fe04ea044c0330c8203f416a831706420194295811106162184349829d18ee12ac138822301121e340cf416b97c20aa204cc099008504ee59b813a808702440218639052d010e07e8607008618f408ac1150489010e31c804303ba181c2f883c88087101c87c86072336101c0228073000607f431480430cbe3c22021c04500e60e4c00180fd008622b40b9835b02d6197c803904104ce38a20b5d04302d63ea2021c07301fa0f2402186530922410c7d5904105b606ac37484f106be012c29991810b2e1e34579414581fa0dfa09dc3d517fe14ac13841398ee60a5405981390276051210fc491222507ce145916c83bf023c2cf41dd8ca60c6c81740ff81fa03fa0edc06905450696187869c8113180404440dd89aa037209dc50309fd041613a813a818701b406140f18166232204cc0fd08121904019813f013102262da81dd009501362488510805b18e420381a50962154c155802d0d0e031c12e84d3009a022407840cb87e6018e0ed821f00c607cc3b1406383be076c10f806306820f44171858100e6056411f8329020a3bca031c0b3043e3bdc038819d00060e343f3883d0f4e018c80580cb04ca404a0efc1db043e077c14781f385c60fb41f080b3054e1a640f98c26854f0f840398581078a03d4059800f07dd0a3e0ef82e30166003c10f828f01f201e42c0807302b20a9a147c1df075202cc10f858100e604140ac835083bf076c10f876301f201e403983fb05ee0e3441e87e70f4e018c80580cb0be6404a031c0b3043e018c809818d150a4072031c0b3001e002c003821f220a40740318d6683b7087c104828f043e0ffc0ed821f07bd076e11a80b3043e0fac0ef81db059a0d46132823f8166003c11f428f9ea20a3c10f82e31e9a229c36a83cb020a3d541a88f4e87ff385c059800f01f203d403c8df70b0201cc0ac91051c350fbe8828f9c87db03d47ca43eb846a087c1f582e3059a076c807835120110fae80585ad01f21e0403c807307490f7e1f0807305ee1f9c8808a1683bf08d4059821f01f201e403982f707261f9c3bf8d671b761eb480e844903be404a047c0fb011d00fe09e803e87bb0fac11b421f87e6087c1e8c0f900f1087e039821e8797148c6b387e311350ef61d98c0d074d0d060598340877713c42188078876312a4606843082330e0403c406381b2) (q (ReplayFast.packedGroup 6 0x37e316835681af072c377409f8066063203fd0010093109c006404382fe1252012c04900863bdc04880491dfa027c0218ef700663bd420491611df6194c0128049013e010c03f8ef6804b3bcc22585a9004a3b4a05fc5c70671027e0248efd0ca6181c7708361013e3bcc04d819e813f012432980431dee00cc77a8361105e0d6483a86071dc2161403983a7091603f414283311c8a1464456827f01de1394261866c808701240218ef301ae027c02384f1017e3bd406f87771df5037e02480431de6035c04f804709e21cc43a088690c121c6c722837707022ac40dd404381ae012431580bf1dea027c10d876106ae033477d80430789035e0248ef901ae0cd477940d7809202fc77a8ef9080a18b488283571df6010c15a8ec2817f02fc04fc0491d86027c1e08ef2813f012477e80d70ca6027c3b083b71df5035e04f8049032e3bd204fc0491dfa3b0c77c808389ee15ea024c049013e020c80980bf010601245a586748107027c006808301ae02fc7ff40d7801a020c04f8fff00e23d2c803857f01be035c7fe40dfa00e15fc0388f4b01be1a0c80140dfa00e04ec03886390c62037a041c09f010604640a080710006217c0944141a0323d3c3038fc90ca612a4134848b09e213d48048631084a0ec4224801b002e3a2c70a823504a104a602384f10862137c7e485730702281208cc1970105037e2bf80030282217c4248005062a121a041c09f01be4054041831f1f9219847a740df8c720cac04140bf8c720caa056ca2310be2be2041c083015a012412b40ada0460cd48084083841e02b404d8639204601c47498f570cde000c85a8af9186e14644fe8e1d071211ec23a8082815b027c80c865302e9027e024800d013e400406581aa813f129406f80bf015a003408c90050a3e027a08cc00d017e02b406f8741023210bc0238a6f09e215cc26f885720ea16842fd4119894a086c3b09005019a433206fc0bf001a401c25280710afe194c2448845216a037c7fe89a91e95037e8038657016a401205fc0ad009202fc18f81e0819b15cc2c08079070204a443f40bf817e12940ae8173219902fe3b08071094a091c0c99010815b012400680ad02ae02b40e480ad01be033405f900e819b046419487410c6e1294066866302a63e5208cc5730b02046446740df815a037c024800d02af032c80040df801a037c801800d00e202d40ab900481bf02b406f840506ae188c12640df816a070c05fc0ad0a3e02fc06f41c3815a01248108e910c0e0df403c80630b020bac17782151ea902fe41c90b511360d7204dc62d0036126c456827f085a026c33685bd07361cda056c049015a02d40d580bf094a01c410e902309e6181c2188fd0817f091c80840ad809206ac0ae80bf009202b428f8657042e40420d5cb4b094a01c41d681738c0e09220aec2472049055e15a8f4a817f01242528071017e407481090251eaa15fc3298646817f02b4038862d017e2d2c3298220817f129414080bf03a902b680d8657204501260568049029f024403fc6310812441407e860702b901260488033009240643298033001a01247ff829710de3f22024c00d015a02443168071094a01fc0e8865301fa181c022814f1d2613140ed870f0772212470e84490a320124277848b0ae6120a056c091006602b41079018815b02440564153858e399a0a3c4c5067104ee3299006825b1dc419c411ba2be3a4a056c1d100e2194c0b9901080ff401c07e806f8ca6073a012c0f704a50036037811b001a0092037c0ad00fe003403781f51ded01be037807f015a082408d812d2025046e00681f480df003403f80ad00de07d4805406f815a003403f806f03ea07bc7cc406f801a07d4056800d00fe4074294811b1f9601bc225873e80ff00343e480ad00fe3bec779811b1dc207bc76985231dfa46b442b907515aa01fc05681ef1da604ec77d407f815a051c0a9811b00fd054e80b87c902a640920a3c11b09b21f24056814703de0a940ab81aa828f02b414e806f0f9209240ac4025815a009477b87c91dfa15fc32981c31dea086476980f5064e06d40a3823f1d86054477c4025815a070c0129013203a1f240e241d59c2e005c0ec41c5969607bc08d8f99049214a45564025823602b40e18025202e01fe7e7806f094a1f240f7807e804b046c01241759e9e40542bf8150804b009405681c302ea1f2431d81ab01ea00bc1938147044a089c12a8355025d06ae7cb86571f3d05d601287c9038604342a480ad047618ec14e824902be06ac57d81c507ce0fa419081d4815b00343038175015907d608d81758f9205d20eac2ad0421072e160835e82eb18ec2c980fd00660a940ba861703960d7a0bac03309ca05d412241cb8496072a0e8c0fd039d072e2d881f50b2d01ee23e836b02b211ec03d413b8412046c09d80730b02056208dc2a5137104560358ee4815b0094056811504120a943e489b90236072c0b38f20839707bc3e4800d039637ec7df84a50ca60a020e5c4c5107a212425282dd03724192056c1cb004b00944ac88f505ae0a94190824306ca02b417541cb801a045415281ef13720a740ea81cb076a3b720e5c1ef0f92131441e81d1039630120eac1ef0f9207542ba83b5062d07461238e3c8397148403882d483870be43e481ca822b04540e1800d1e2a1f2478d8f19054a) (ReplayFast.packedGroup 6 0x18dc31d8623148620b485a8a6b002a12148214015806e290c41690b514d63a7426f857310fa20c43d1844b05c6005469581150249005601b8e9d05de0ba41bc82eb16c20ff40d08fdb002a061c2338a90815300dc0d8902b205a3d6481390290dd2318c28f885710aa0eac83a88a310da301449486c517fa1a7c70f830d05de1bf400a912505ce40bc103820506e6056a027c6390c6e042402780a920124114068cf65025a411a027c10902620344027815789fa0c92027c0d109fa18e40ab90130896013c0658b4a82af18e431b814d85ea13f420d85f720b1034631c86370782406c82b90611d66112c11680531f7603d430380d11fe104c631c86370262051e7b88f7d1eee3d4c55c8420826318e431b813102833d447bc8f6f045a1ba4225832f0ca20acc799888905de1dc415b8164826318e431b84f3026204e60ee8f4e826313cc31c8637045a04c47b985f70f2206bc1778f37061a0592098c22d0f9a18e4161844b1cba3dd430380b91e8102a6084863701523d347b38d071a163dac7b4822d0a3e0cbc16c87e91e5e0bbc175816506e20d9418c872e8153042431b80a920a2412c8068ea50f9a414c30381f11fc502a6084863702623a8c805904d05ea08b41978551067e263c18687dd05da02a41bd8fe0826318dc0988e89201e01b415a41318c6e04b617a87cd09ee08b420d833f05e641543ed90a310fa0e1438186a48213181c31c86370c7604247ff8fd5204e40d48198f5b1d2e0bd416841098c7606c431b812d1d2a3ff4084902a825b04b47af8f5d0b5e3d82096c44b082a20c441687a3216a21f4096903f14d640e2096c12d16d2049474e412d85ea3f143ad807e824b2da43868fda822b1c8c8a041099fa626747ac4101885211cc28840ff821a01b40398e9715ba12ba073c4f101c740cc023903680d33a5c0348f0081af168c4d8819504f6039a068c06b017902fe456817d222d02f63b38401032102be07e822d06721f7c0c040ad81c60c8a042c2b10786068a01dc029038200ec0d380850b210276226857f229604c40a1885708e60492049c1c102a502260358342806f230c01b406f8c52003c19b405786c221741d8889b1eca147c7b54037835a019413c87d70c1e015c05780c3006e024c061806f1cfe3d0c7fa80891fe1024e049843109e613d452a80b91efd024e1e08f4902723952037c09d0792194c037403780ae09e43eb80af017a02b430780c3041200dc045838d216a024c32990530bf23db2056c0af017a09e43eb860f0186015c104803701163cfc0568fe2817b015c13c87d70c1e030c10480370942413a01bc62f04f200dc0b140af84f226c2050c3010632059204ece5f01723dea049c36105ee0ecc0398c3880df418c3708eb680af181c0488057003a18d412d8301060a0a7c204827921f2199c049867302220dc44d6405781fa0fcc01980a100de3d047ef81571cfa3fbc02b8e09013a3fac044c4910ca6042202bc06f006602847f78fdf02ae39f4248865300ad01be04880a102ae03f420480af002a41fc04e806f0112112c05e408988960222037c0fd1fce01bc77240af806602bc05081cd02ae02240d680bd9d0201b40a640898d2a022428c843510664234476915f1ca902be0508e0708a202bc0d68fe2815f02847f386950ca608f404440a18122055c01980a101fa1024057801520fe027405e80bf20ba3ab4329837e817f00cc07e8409002a41fc0ab80bf01a202e47ba40d1806613f4248810103323c6a05fceb11c960b3c25040bda092045425040af8066028405e80bf015e06b47b840af81a201ac24881f7006638e471a8653015d03460ab8033035a3ab2057c0af02e102fe05e815700663a847b2904720920c240d28c770f7e0d6c16d40bd82ae00cc05e80bf1cba37bc7ba84570ca6161406840bf82ae02fc03586e0817f13f40198dcf14b6079c4a0830d1d5e39b429d80d6817b3a8471580a90fce07cc50b40a1812202840ab80fd081202f400a907f013a02fc07f81471d9903fe05f80fd025a051c72740bf9e1e414c3298290817b028405e80ff035a055c07e80bf1cc103fe0d680ff025b112c0ae40ff82ae03f46e9812d067205041458785098a0c343d68e4f0dde39c414781fb04b902f605e81ad1ed102f607f806b034a0e943cf87bf20ea02f428c889702fe0b6c1ad8c77032a0c2478740ff82ae06b475240a1812203fc0ab80fd0812028400a907f0d2a022428c81ab033e0d9c0c941ab89fa0b1207fc0fd0812028400a907f02ae045434a80890a320ee41e98f128143055c07f80fd07e61a5407e80a10112146405f819f8662399207fc15701fa0fcc07f8695011214641e9817f82d638c2050c07309fa0f4c0a680a102fd057603581a50e7e042e3cf8519017b061c1af84e509e215cc08580bd0265006600c85fd06f6071c884917b051a05741e3811082af006407e815704ee09741b6830101d1064e1988ed0831b1d0c0214183803a060a0bfc44d1bad05d63298fb882e7194c707411981d204620aec26f04060b2c12c415784ee146c0ff8b3104ba0ba41a481b72341054e35582750345046608c825c825b04b450b4141825a316208ac30f022a392209dc46f0419025624b8094825326e41bd828b04be098c60b40e586b20e1c85a907501c90466130826f06ea0442077c04903a5)))) (q (q (ReplayFast.packedGroup 6 0x22e026807b009e018404580a08087011c28587310a12010c0c6858d14dd028628f80cd01d5022e026807b0a3e013c030836b019a1faa03dc00b01be002c026804f00c218ec31c8e9700f63ffc31b9035019a3a5c03686fb02b23e8c0938fd5011613c407182a91eb5022e036814280f701b431d863900d218dc81a862700f63c040668159210e3e8a03dc6390c763ffc710823900da188c1288449226203340c74069800e0fca030c04f009a002c31c86370c76188c03d90351ffe40dc329865f06c21f7c42e80d51f4615ec7ad806100d2006c00b8e21049e08e408182bc80d315ec2788653085a0a8c24d80ff00d101ee026800b0c6e18ec03d801b002e022c82182d31d39022e28f808b07ae38a2045c51f015101ee026800b0c6e18ec313862300f6028428f808b1c5202a617f836b02d50286713904308a215fc32982470cb215d47838b5f210a3ea203dc04d001618dc31d862300f6410c3298247076203947838b5f072901ee026800b0c76189c311851f01160ee403d8f09210e3eaa045c6530309020e0938ee2809f18ec31b863900160134032804f003a058c083827319e5013e02780610106410481f808b1c49020e0418f611ec637ac045c51f0ca60a62041c4f70af6410c15a836b0ba1018681b8f5b010640ca027c01d000306fc000404d809a002c02781b300fd013e026863b0c7240c40058623009e0434030903d0ca6197c3ef808b1e0626c41318a9b17760e54711408b894a076414080171c450186027810d0c76013454d83f2809f013431d86370c7240c4144804f207a1da41dc8f02809f18e402686370c760a247d2903b2062002c329865f0b5204ac1b083fb08a23c0c8708fd71c460aac0ca8395004206e40bb8ade809b00dc026802500c23d4430382ab032a3f2c124835b026604fa026c6070c42194c3e680b11fe9010607a80bc801718dc020803700160134805904d0f9a413c329865f0f261f7c188898f07f101360058041006e18dc026900f0f9a415430381671fc9013600580410c72013403b8607009d01de01b90090f9a4122027c04d0016010401b804f01964042027c04d001601043e68fe70a3e022c1d1404d8016181c329838706c242d4878851f0bca062200ac653057d002e00580410c72013c026801480a7194c82d404d8f9a0134332905a809b08b4311844b05c2112c544883d106226aa005c04f008200dc31c86370c4e404c012844b00a601840268e8d00162692030c037019501360208037009e18e48098b4b0099014e31b804f008200dc80e86392026385c13680cb16960d62005c037203a00948098053045208d400580ee80a700dc02987628017002c003889300c215bc0c5846315861834062816f0ef1013e050804f008200dc31b80a9004a0aac03b91171d2102a6020838f0143013c02086390c6e00dc80b87cd0cca417a027c2e307e618e4020804f05c60f0401b8f4f026e3dd2027c041002a147c225842117ea20cc27890a310d6013c4c1822d05de194437384d0809f108441c90b510664234225851f008200dc01289b10556013c13f83cf0235013e01b887f113601e2020c6390c7601048138015009e18ec31c81550142078481b40a18c7218ec31180b903323a5c245911704fe0d4a020c0410c6e18ec050902d0a3e181c7e9858100e6226c42b885920ea1ef444b8c051dfe387c155819500420d6c1be816d205e06a456f89928143005402080a10176147c31d844b01520f3c068c6071fb902ee30381128143072405040a9808e13c48c640a18b020b8c31b863b0896059c821851f0cb2226c7d5885504ce423405f915f1d3a0f3c74f404f8c0e0c4a020c63b205218ec31c903108961c3c78189b104fe01dc74c40158c7218dc31d8627002a010402780a1015200dc0a0803709e604e4279822d01763dcc0f38b6f1bde1ca479840bb845a13cc17185f7080206ba054c037028d028601b80a10782406c3e6866520c5028627e80370c7218dc31380a1004a055c80e901303ce02ec70b87631349028627e87cd029a0bd4116841b0bee0bcc2bf905e809f18ec31b8639002a010401b8627009e4114805904d1ece412c197822d0836174c19f898f0fb209b43958e2c809f18ec31b8639002a010401b804f01a24022027c6370c7618e400a8041014200dc313851f009e2ef40548f69045e0cbc2e98ded00461fa440d40a98f9a13dc8298607151229747f140a1806e3dac807812d20a1013e01b851f009e3d347b482130dae37b43f4872b1e5d013e01b8a6b10ae215483790a3009e24dc806404f94d6215443688571146147c01b812d17fa24a4177830d062205947ca40418c4606c4020902b205a3d6481390290152318c7fe885505ea0aba020c325206240ec7ae903908961574414882d10e621f469a8bfd04520bd41f1807e802b18e431b863b0c46013c01b81b1015200547af8f5d1eb63d8452182fd10590056311863b0c6e18e402780a9006e06c400a903f20721ddc81940158c4618ec31b8639009e02a401b81b1002a40c481d86e908961574414882d20ea21cc43e80d90ca22ff47d2822905de0804143828301420c1c0b240158c4618ec31b8639009e02a401b81b10a26005481a8041051200dc81a86e90c4e02843798a2508ce388422b8c0080831ba417187270802010200ac0370c72) (q (ReplayFast.packedGroup 6 0x262001c05b003e000c01b805101260092001c04d007200cc00f800500b6194c2f88003206e008c817401f807203dc2048005004200d44d8908504f209fc00f400380b601342f88039000a008401980031062198c02a902703d63bfa02ac04d004200e40198023043e3a5a01cc0610071011e2788047036101060168a668073013400280390ca601047b183c1205d0106002865300b600dc028843100e6017c7ab84f5202100e6026805b0042017401b8051169601cc1158040805f008c1a380208047008c0104007910e128a002c061004200d4002849b0c5a101402d800700520aac4d8808d02a619742ad80f5220a421c1ec841f0d0a13b40054007800e00dc002849b00b60094061805e800f001c002849b091600bc550803900b6194c7ee403980d6008404481870726098c3c389b10102033c015402f8ca63a7a003c0490c5a00740178287040e0e5c15289ac800b18b4002803900d210b2002c03916ea012402d862d085a006c00282df0892008401a80dd14ca001c012806701422a84015838d216a02140298033052a116c0af805d00aa09c42e28af90e6a3a6c2cc8250810b00e45ba862d085a006c16f80dd000e012401280a10056112438740078c5a10b4003800505be0654155802d13620e6404280c70e5e132c18c8b5504d5028601c805b16ea0266028809380e6017a045c09100f7101403bc00b110500e6030831b001618b42838b710a06141407b8033004200d4348846b024210f429a8005007213ba033c05b004200d404b80c280bf0e7c010402f805e2f840da8111063a017a031c1b10285017e31d81b501da089202dc063004e016c02f406380b6018c02fc05f0049018e02d80490fae098c079827d063e26e41bd80e905560c6401582e505de01c4280405f8fae09fc01080350556024a02ec6532079016e13c87d680a7194c81b402b8ca63c22013c1290041008e22683030675008602980650042008c012802b023e01cc02840238ca601340308027205e18b40298017080a019401080231e12016c8828fab2086029402f9036804f014c0328021004a0184026865300463a7c784840b0922009c1b1903680470184026805300ca00843299117051622b4784805d115a0d6c88b8f09017e0dec0118055013101762048033206e12941bd872900a2019c7d54023804603d40a48319025d014e03080530c0e05ca029c053006e0084058802480a30114005805080b319bc08583b880a701340308052809b2d5c024402180420aac0268059002601843298e6480b3018432991171bad0136010804d00c22cb2029c6531c5101360078395004226c4131802d009201843298f631eae3db47ba84910e0d008632980610042065415589b106b60dec1318e0f222e018c6eb4021801e01240308395005a06544d8835b06f6098c0098021008a01340318e931d5202bc758404d9d3e40bc81b844b021d00860308049004240f402a8e9f03f240ba010c00b00a201840298059009a09240994013832a0dc41bd82ab0042035c00980e101b60c640a4805d069e059202cc06100b2413c1198ea880b301cc02c405380c201dc1e08052801f03f4059800f00df002c3144063826611d4044406181220fcc00580b300dd015e11184ea809b00945668e92804f013401681e5009238a48178f09004e01c4019903d0016101c0018a3f009f07f4820404d805a00cc0f28049006a013481e902f1e1201c408e84b6809b00b4026811f00e211e44a68f1304823792026c02d06c21c040ce8de4807700b4012402b8d6a0cb48bd400b805600dc02b8025032a0d6c313800b009e00ec02686370c0e0df4069824902660a6c8128e910432006c8438f9c80af00ac3e6804d007618dc303811f0c420dac32980f0809f013401d804f0a3e00ac01b8057004a0654303837d01a609241d1405780ae0dac31040578f9a147c02b8607101a3d2202bc57f0789013e31b802b006e3d543e686071f023d1c32982fa807718e401d804f0c0e3d02027c00b005600ec31c804d0c6e188c01b8f4f0f9a3dd420586530e02015c00b8dee807700ac026800b0c7218dc311803b002e013c3e6806120be194c1c483b10fbe27ec1fc40618f9a18e4030862102ea049c11687cd0ca608c407a80730179018631c831100c20c4438587cd0ca63c6c11680710ecd018610589b0809f002c01d8017009a00ac01b86390c6e189c0129017004241fc03190190ca6016c60f8f970156034a01dc63b005600dc127804d001618e4311803b0f9a08b402780611c7215fc32981510cbe15ec71a87df020607b2030c63900160134015803b0c6e0184027822d059a047c3e6806d00e63ac42e583cc809f18e4116863700c2013c03d82cd0f9a199478d8fb900e2010203dc7cd1c72083c6ee40618f9a38dc1df905e809f1f34313804f0cca38e41668fb88077002c0158037009a18e431b8627004a405c70a8235059a3e5c0278639005600dc0268e15046a18dc80b82cd1f2e00943138e8b00da1d9c18680f505da0d6c1198fc9015a00ea027c01b210d00ae027802b00c21da401240438c4623ba015c63b0c6e002c030804d009e01ec06f8043005601b404583b90006147c42f903f019a2be47b0408b801618ec06f8637008600ac045903f1e0e3d8403685e71365010e0058061009a013c02380430775) (ReplayFast.packedGroup 6 0x181c0308fd500b601d2001c0110006181c03b4011802600d4015805d0036012c2728011095a12cc0bc401180960aac4d880b5032a102401d87430e2615dc008808d0846010c3b9403b8e32196c344401b811e0aac0ca85730e2e006c28c84e302d20a9c039803d093e00ea01ec437108200f201dc2ab1362065413f803a80371c5c1af80570592006c256803a80bb01d401390e1002600ac4d8819506b60aac01a845100ba14642728573054209fc39c8ac700771a241d780c7019200a45f64013805610244d8801304ee01e40178dca8027004c6f580030026387c0a780171c2226c4131803b169d004e001807b002600bc74a40038006009a032c27f04f23a1a007c00f00c9015e007805680f7003c1ca4079801e45ca008c00f002101de0108fd28037006c04a40758c0e00847ee400380060bda037c6071fa901b6307800500e601c47ea8f010bfa1ad41bd808713ce0c2c1f28237024501ae03f80331ffd00ae015800680d312443078e9880cf00847eb40658f363962031c0731479000e001810080bf000c053405d80060a6202dc00302e10166001814480ab000c1d840538006078a027c00308510136001807c808f000c2b140458006054201ec003091100c61238006804709dc4d84017809a005c81980311f4e0ed481c80fd004500c607a802382ce0fcc8204017806640e42c0801700e6018a00bc017206600c47af4017802e389401e903900463a6c00d840500e601140039087026a3e9a018c0231d36011c01880f50f35011e0018047002e389401e90390b02101403981551f4e056409e83ad207e127c31e824d0b32093c0af80a313c5005e01e903900463a6c00b90330d9a066a01ec00300463a6c0398033012240cc820803d1c4a004c00384a5098d00f600180231d3602448208585003600cc819840500e6011c8018f5f0726155c3bf8007210e272c7d340239ebe00f4712804f0066008c819404f8006101403990390b02013c8198045073a0f14003849f207e14fc882404f9ebe000c81c8581007a011c03a840500e605540c3862d018240fc0ac8fa701ea166412783ad0afa127c1f98a6502be165201ec0030c5a014c81c804f002f160400b840500e601140039087007a3e9a029cf5f002e101401980fd206641fc02c8006809f045c81940478366183c74d804700ca3892023c047009b181c7ec4047a0561244036804700660cec8194047a05640e40d886b0808b000c252839d048e3f6418f9040807f000c1c4403980062882015c0030ce9003600185d0800f3b140068eff000e3c0c27a802b000e3c0c0068eff09ea0c7c2188ee2805f000c2b4400d801a001c005821a801b00340038f031d8a00bc01c8f01007e18f404f86810c6a009201fc003001a3b140038f0309ee3c1c19982f503660092017c003000e3c0c27b802f1e0e0ccc0a8857b05de16047848b611dc500be0038f0309ee00bc6ed81051daa0bc421880251dc6007431a80f90baa0bbc30f8019147100e67628003000e3c0c1c390b50bf2291401c403ba146000c1c2403981063b52017cddb00063c040038f030532147c05a8f06805715ec784402780060d82006c027001a01cc14b8eea801b000c00685c11e09009e01b8b571e09007e001847c800f009c00f8eff0056001c04d402b800628e41e44027803e1a540108ee301f600cc7808eff15c6141c0bd818316da376c01285190575007e0108ee301f600cc00f8f008043000c2ba4007800e003420486d0800f000c1e4800703bd007e0018264800f00dc3e68024800b0f24001c04d003e101c0038027000a000c03b90288007001c0018005004210c4015831f1fa500ae00f8407004e01da010c01f080e009c03b802700060014023401f800e009c00f800500f6409a003c027003e194c002800720620cd40738324800f009c203802d000e0094317806e800f00b40cb8021004e0014015802f20723c0c038819d096e115c3ee8006805f001419a83c1148d00ae203802700dd000e013801f0ca60014026805300ba101c31c8003205e0cd40274003800a007c02680530042194c016802b006a025c74f80cf1ec6001400f804d00a600bc01d80210ca6000c7d5802d005601c41c9877f047200fa017c04d0042194c00180051f56007c029802d005601c41c9877f071a1e7c13c802f205e07a4550402f800a0134329860f1d3e16cc0104027803e194c0028033004e013481b40278066007c0028021011e01347ea8073004e3ffc1c5848e804f00cc002801f009a000c7d1808f1faa01cc010860f04f23a5c2d9838d0726409c3cf877f03d23d6a00fc02f009a194c002801f09b2009c03d902e804f007c0028003004e02dc3078079076a037c7d04027803e001400180271f423a54290806d069a11ec3f540278c5a101426c806e803f194c002801f205e40f43298003000a3eac3168237208614a4010845107ea034200fc021000a000c00f8fa51f42023c06f8f851e5a39a4011c45102b9007e0108005011640a40478fd300e60fec22884e7107a127c06c83dd205900160028061006e194c7ab801f006e001401282ab005a0084001865313720114039839300c21dfc7cf87ad2031007e01b8005003e01845a5401f806e0014012819506b626c413f82ab005a000c4dc80d300e616041198e8b007a399a002c027006e))) (q (ReplayFast.packedGroup 3 0x101431a800d02c1006600b801509ee001c00c8277144e15ec03a4019804a01944d84015800e396400c8f4a802713cc013882f008e04ec027400783ca001c007c02100a1001e18f801703ca004403a857f0026005400d804500be00840038051003e014c7968029001e3d6200fc49f068a3cb200dc4f30139005603a8017002200c42bf81e50022011c0ca837b00a201dc00a840500f618b48828e268027007c008c011005a00aa008c02100dd000e01980030022053c017806d1d2d00460018033204e004402c8e968023000c01984d900da2dac0358011000e01c401c40118066000c8138003006606541ad80411eb6) (q (ReplayFast.packedGroup 2 0x181c00740078006001c0338017000e000c006807f007e1f7c7ae8ad3169d00360038003036640a4034814b0099001e00680070026004403180230be1004e0108fc4802300540068017002200840098fd2802b003400884050c6a007402a81bd220a3f6a006c02f000e005c008801509ee006474383c11d2a) (ReplayFast.packedGroup 1 0x1006e0032000c00500022cfc2138dc10092030c0eb81188003001c001800d0c6600040058008801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36840 : (runProg 6 (evenMask 217) (s36840,get4 s36840 0) p36840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h52 h57 h69 h74 h85 h89 h117 h118 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s36840 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3542,Z7494,(R u1 Z13 1)⟩,⟨(R Z931 u81 81),Z5014,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5771,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6778,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3793,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1133,Z5140,Z1133,Z1133⟩,⟨(R u37 Z1891 37),Z5976,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u119 Z2833 119),Z6943,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z472,Z4169,Z472,Z472⟩,⟨(R u89 Z1335 89),Z5305,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2162,(R Z6180 u74 74),Z2162,Z2162⟩,⟨Z3109,Z7098,Z3109,Z3109⟩⟩,⟨⟨(R Z669 u69 69),Z4778,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1512 85),Z5577,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u37 Z2313 37),Z6410,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3352,(R Z7292 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7564,(R u65 Z115 65)⟩,⟨(R Z984 u81 81),Z5048,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1757,Z5815,Z1757,Z1757⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6809,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z302,Z3850,Z302,Z302⟩,⟨(R u85 Z1185 85),Z5173,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1978 37),Z6040,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6992,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4449,Z545,Z545⟩,⟨(R u89 Z1397 89),Z5358,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,(R Z6228 u74 74),Z2204,Z2204⟩,⟨(R (R Z3157 u117 117) u121 121),Z7157,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4859,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1557 96),Z5650,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z6566,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,Z7322,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3663,Z7631,(R (R Z164 u2 2) u3 3)⟩,⟨Z1018,Z5070,Z1018,Z1018⟩,⟨Z1812,Z5856,Z1812,Z1812⟩,⟨(R u113 Z2617 113),Z6885,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z346,Z3874,Z346,Z346⟩,⟨(R u32 Z1216 32),Z5203,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6096,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,(R Z7038 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z580,Z4681,Z580,Z580⟩,⟨(R u32 Z1430 32),Z5387,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,Z6290,Z2235,Z2235⟩,⟨(R u119 Z3248 119),(R Z7193 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z761,Z4911,Z761,Z761⟩,⟨(R u96 Z1600 96),Z5704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z6712,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3447,Z7396,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z190,Z3708,Z7830,Z190⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5105,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1853,Z5879,Z1853,Z1853⟩,⟨(R u118 Z2778 118),(R Z6914 u74 74),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z380,Z3981,Z380,Z380⟩,⟨(R u89 Z1286 89),Z5261,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6130,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3048 u121 121),Z7068,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z632,Z4746,Z632,Z632⟩,⟨(R (R Z1487 u21 21) u25 25),Z5417,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2273 112),Z6345,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3319,(R Z7225 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1640 32),Z5742,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2431 112),Z6745,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3498,Z7446,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7522,(R u65 Z23 65)⟩,⟨Z936,Z5018,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5777,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2476 112),Z6784,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z285,Z3800,Z285,Z285⟩,⟨(R u118 Z1140 118),Z5145,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6002,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6949,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4205,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1342 89),Z5311,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2176,(R Z6194 u74 74),Z2176,Z2176⟩,⟨Z3119,Z7106,Z3119,Z3119⟩⟩,⟨⟨Z677,Z4792,Z677,Z677⟩,⟨(R u32 Z1523 32),Z5610,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,Z6422,Z2328,Z2328⟩,⟨Z3375,Z7298,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7590,(R u65 Z125 65)⟩,⟨Z989,Z5056,Z989,Z989⟩,⟨Z1761,Z5827,Z1761,Z1761⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6817,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z310,Z3856,Z310,Z310⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5183,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z2002 u55 55),Z6048,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2985,Z7000,Z2985,Z2985⟩⟩,⟨⟨Z556,Z4512,Z556,Z556⟩,⟨(R u89 Z1401 89),Z5363,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨(R Z3180 u54 54),(R Z7173 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z724,Z4863,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5668,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z6592,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3428,Z7330,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z177,Z3670,Z7740,Z177⟩,⟨Z1029,Z5077,Z1029,Z1029⟩,⟨Z1818,Z5862,Z1818,Z1818⟩,⟨(R u52 Z2648 52),Z6891,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3878,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1229 96),Z5224,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R Z6104 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7044 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z599,Z4705,Z599,Z599⟩,⟨(R u96 Z1444 96),Z5403,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,Z6295,Z2239,Z2239⟩,⟨Z3260,(R Z7201 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z773,Z4921,Z773,Z773⟩,⟨(R u96 Z1604 96),Z5713,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z6717,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,Z7402,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5120,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1868 u116 116),Z5953,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6919,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z400,Z4032,Z400,Z400⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5266,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z6142,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u52 Z3054 52),Z7075,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R Z640 u9 9),Z4755,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1499 89),Z5483,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2280 112),Z6349,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3323,(R Z7254 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R Z905 u50 50),Z4969,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),(R Z6750 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3506,Z7454,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3579,Z7530,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R Z960 u3 3) u51 51),Z5024,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5784,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2480 112),Z6793,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R (R Z1171 u21 21) u55 55),Z5150,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u37 Z1931 37),Z6022,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6957,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z519,Z4229,Z519,Z519⟩,⟨Z1380,Z5342,Z1380,Z1380⟩,⟨(R Z2185 u74 74),(R Z6200 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3131 u57 57),Z7135,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z690,Z4816,Z690,Z690⟩,⟨(R u32 Z1533 32),Z5635,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2342 u101 101),Z6444,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3392,Z7306,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7598,(R u65 Z129 65)⟩,⟨(R u52 Z996 52),Z5062,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5834,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2556 113),Z6847,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3861,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u119 Z1194 119),Z5188,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2022 119),Z6065,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2993 u121 121),Z7008,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z560,Z4577,Z560,Z560⟩,⟨Z1413,Z5371,Z1413,Z1413⟩,⟨Z2224,Z6254,Z2224,Z2224⟩,⟨(R u118 Z3189 118),(R Z7179 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z738,Z4878,Z738,Z738⟩,⟨(R u32 Z1576 32),Z5692,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6600,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z7361,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z182,Z3680,Z7766,Z182⟩,⟨(R Z1039 u116 116),Z5085,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1828 52),Z5866,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6899,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z356,Z3884,Z356,Z356⟩,⟨(R u96 Z1238 96),Z5240,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z6112,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,(R Z7052 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z616,Z4733,Z616,Z616⟩,⟨(R u96 Z1451 96),Z5408,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6314,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7208 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4929,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z5720,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z6724,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,Z7410,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3763,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1124 85),Z5127,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1874 37),Z5958,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u119 Z2819 119),Z6929,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,⟨Z1323,Z5280,Z1323,Z1323⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨(R Z3099 u116 116),Z7082,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z648,Z4761,Z648,Z648⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5505,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2287 112),Z6362,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R Z7262 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4988,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5750,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R Z6757 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3528,Z7471,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3614,Z7538,(R u65 Z67 65)⟩,⟨Z971,Z5039,Z971,Z971⟩,⟨Z1749,Z5788,Z1749,Z1749⟩,⟨(R u112 Z2484 112),Z6803,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3843,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5160,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨Z2959,Z6964,Z2959,Z2959⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4293,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1389 89),Z5353,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2189,(R Z6208 u74 74),Z2189,Z2189⟩,⟨(R (R Z3152 u117 117) u121 121),Z7143,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z695,Z4839,Z695,Z695⟩,⟨(R u96 Z1547 96),Z5643,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2346 u101 101),Z6542,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3397,Z7313,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3647,Z7615,Z159⟩,⟨(R u52 Z1005 52),Z5066,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1796,Z5852,Z1796,Z1796⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6855,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z334,Z3869,Z334,Z334⟩,⟨(R u32 Z1209 32),Z5196,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z6076,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u121 121),Z7034,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z564,Z4617,Z564,Z564⟩,⟨(R u32 Z1420 32),Z5376,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z6268,Z2230,Z2230⟩,⟨Z3211,(R Z7187 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z742,Z4903,Z742,Z742⟩,⟨(R u32 Z1580 32),Z5698,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z6650,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3441,Z7369,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z186,Z3701,Z7780,Z186⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5095,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1845,Z5870,Z1845,Z1845⟩,⟨(R u118 Z2774 118),(R Z6904 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z374,Z3906,Z374,Z374⟩,⟨(R u96 Z1245 96),Z5253,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,Z6116,Z2083,Z2083⟩,⟨Z3044,Z7059,Z3044,Z3044⟩⟩,⟨⟨Z621,Z4741,Z621,Z621⟩,⟨(R u96 Z1458 96),Z5413,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z6338,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7217 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4940,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1632 32),Z5729,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),Z6734,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,Z7420,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z262,Z3769,Z262,Z262⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5133,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1881 37),Z5966,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u119 Z2823 119),Z6933,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4148,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R Z1329 u25 25),Z5293,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2150,(R Z6170 u74 74),Z2150,Z2150⟩,⟨(R Z3104 u116 116),Z7092,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z660,Z4769,Z660,Z660⟩,⟨Z1508,Z5534,Z1508,Z1508⟩,⟨(R u37 Z2306 37),Z6374,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3337,(R Z7276 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z923,Z5004,Z923,Z923⟩,⟨(R u96 Z1653 96),Z5762,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),Z6770,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3536,Z7487,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3564,Z7498,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z932 u81 81),Z5015,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1658 96),Z5774,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z6779,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3794,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u118 Z1134 118),Z5141,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5978,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6944,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z475,Z4172,Z475,Z475⟩,⟨(R u89 Z1337 89),Z5306,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2164,(R Z6182 u74 74),Z2164,Z2164⟩,⟨Z3113,Z7100,Z3113,Z3113⟩⟩,⟨⟨(R Z670 u69 69),Z4779,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1520 32),Z5583,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z6412,Z2314,Z2314⟩,⟨Z3357,Z7293,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7565,(R u65 Z116 65)⟩,⟨(R Z985 u81 81),Z5052,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1758,Z5816,Z1758,Z1758⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z303,Z3852,Z303,Z303⟩,⟨(R u85 Z1186 85),Z5175,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1988 37),Z6042,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6994,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z4489,Z548,Z548⟩,⟨(R u89 Z1398 89),Z5359,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2205,(R Z6230 u74 74),Z2205,Z2205⟩,⟨Z3158,Z7170,Z3158,Z3158⟩⟩,⟨⟨(R Z720 u74 74),Z4860,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1558 96),Z5652,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6568,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,Z7323,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3665,Z7632,(R (R Z165 u2 2) u3 3)⟩,⟨Z1021,Z5071,Z1021,Z1021⟩,⟨Z1814,Z5857,Z1814,Z1814⟩,⟨(R u52 Z2645 52),Z6886,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R Z347 u69 69),Z3875,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1218 32),Z5211,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6098,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,(R Z7039 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z588,Z4693,Z588,Z588⟩,⟨(R u32 Z1431 32),Z5393,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z6292,Z2236,Z2236⟩,⟨(R u119 Z3251 119),(R Z7195 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z765,Z4912,Z765,Z765⟩,⟨(R u96 Z1601 96),Z5706,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z6714 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3449,Z7397,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z191,Z3710,Z7831,Z191⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨(R Z1865 u116 116),(R Z5887 u74 74),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 Z2780 118),(R Z6915 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z382,Z3993,Z382,Z382⟩,⟨(R u89 Z1292 89),Z5263,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2110,Z6132,Z2110,Z2110⟩,⟨(R Z3049 u121 121),Z7069,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z633,Z4751,Z633,Z633⟩,⟨(R Z1489 u25 25),Z5459,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2274 112),Z6346,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3320,(R Z7226 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4947,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z6746,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3500,Z7450,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7524,(R u65 Z25 65)⟩,⟨Z941,Z5019,Z941,Z941⟩,⟨Z1712,Z5778,Z1712,Z1712⟩,⟨(R u112 Z2477 112),Z6786,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,⟨Z1148,Z5146,Z1148,Z1148⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6950,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4212,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1359 u74 74),Z5312,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2179,(R Z6195 u74 74),Z2179,Z2179⟩,⟨Z3120,Z7128,Z3120,Z3120⟩⟩,⟨⟨Z678,Z4794,Z678,Z678⟩,⟨(R u32 Z1530 32),Z5618,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6424,Z2333,Z2333⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7594,(R u65 Z126 65)⟩,⟨Z992,Z5058,Z992,Z992⟩,⟨Z1762,Z5830,Z1762,Z1762⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6839,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z314,Z3857,Z314,Z314⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5184,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2009 119),Z6050,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2986,Z7002,Z2986,Z2986⟩⟩,⟨⟨Z557,Z4533,Z557,Z557⟩,⟨(R u89 Z1402 89),Z5368,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2217,Z6240,Z2217,Z2217⟩,⟨Z3181,(R Z7174 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z735,Z4867,Z735,Z735⟩,⟨(R u32 Z1573 32),Z5669,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6594,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3430,Z7331,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z179,Z3672,Z7751,Z179⟩,⟨Z1036,Z5078,Z1036,Z1036⟩,⟨(R u52 Z1821 52),Z5863,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6892,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3879,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1232 96),Z5229,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6106,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7046 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4720,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1445 96),Z5404,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨Z3264,(R Z7202 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z774,Z4923,Z774,Z774⟩,⟨(R u96 Z1605 96),Z5714,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z6718,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,Z7404,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3760,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5122,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R Z1869 u116 116),Z5954,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6922,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z401,Z4049,Z401,Z401⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5267,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R Z2133 u121 121),Z6144,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u52 Z3060 52),Z7079,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R Z643 u9 9),Z4757,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u85 Z1500 85),Z5499,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),Z6350,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,(R Z7255 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4971,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1646 96),Z5747,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),(R Z6751 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3508,Z7458,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3589,Z7532,(R u65 Z62 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z5029,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5785,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z6796,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3831,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5152,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1950 u54 54),Z6024,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6958,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z522,Z4233,Z522,Z522⟩,⟨(R Z1381 u25 25),Z5345,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2186 u74 74),(R Z6205 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3135,Z7136,Z3135,Z3135⟩⟩,⟨⟨Z692,Z4821,Z692,Z692⟩,⟨(R u32 Z1534 32),Z5636,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2343 u101 101),Z6446,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3393,Z7307,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z7602,(R u65 Z130 65)⟩,⟨(R u52 Z998 52),Z5063,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5836,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),Z6849,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3863,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1201,Z5189,Z1201,Z1201⟩,⟨(R u119 Z2023 119),Z6066,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2994 u121 121),Z7019,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z561,Z4596,Z561,Z561⟩,⟨(R u32 Z1414 32),Z5372,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,Z6258,Z2226,Z2226⟩,⟨(R u118 Z3193 118),(R Z7181 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z739,Z4882,Z739,Z739⟩,⟨(R u32 Z1577 32),Z5693,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),Z6644,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7363,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z183,Z3686,Z7767,Z183⟩,⟨(R Z1040 u116 116),Z5086,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1830 52),Z5867,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z6901 u74 74),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z359,Z3885,Z359,Z359⟩,⟨(R u96 Z1241 96),Z5242,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z6113,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3033,Z7054,Z3033,Z3033⟩⟩,⟨⟨(R Z617 u74 74),Z4734,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1452 96),Z5409,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6316,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7212 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4931,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1627 32),Z5726,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),Z6728,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,Z7413,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3764,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5128,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1875 37),Z5960,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u119 Z2820 119),Z6930,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1326,Z5282,Z1326,Z1326⟩,⟨Z2144,Z6164,Z2144,Z2144⟩,⟨(R Z3100 u116 116),Z7085,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z650,Z4763,Z650,Z650⟩,⟨(R u89 Z1505 89),Z5506,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2295,Z6364,Z2295,Z2295⟩,⟨Z3331,(R Z7263 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z920,Z4989,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5751,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),(R Z6763 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3531,Z7472,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3615,Z7549,(R u65 Z68 65)⟩,⟨Z972,Z5040,Z972,Z972⟩,⟨Z1750,Z5791,Z1750,Z1750⟩,⟨(R u112 Z2485 112),Z6804,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3847,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1180,Z5162,Z1180,Z1180⟩,⟨(R u118 Z1969 118),(R Z6034 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2962,Z6968,Z2962,Z2962⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4349,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1390 89),Z5355,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2197,(R Z6222 u74 74),Z2197,Z2197⟩,⟨(R (R Z3153 u117 117) u121 121),Z7144,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z697,Z4849,Z697,Z697⟩,⟨(R u96 Z1548 96),Z5644,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2347 u101 101),Z6544,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3399,Z7317,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3649,Z7616,Z160⟩,⟨Z1010,Z5067,Z1010,Z1010⟩,⟨Z1797,Z5853,Z1797,Z1797⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6866,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z335,Z3870,Z335,Z335⟩,⟨(R u32 Z1210 32),Z5198,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z6090,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,Z7035,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4629,Z565,Z565⟩,⟨(R u32 Z1424 32),Z5377,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,Z6282,Z2231,Z2231⟩,⟨Z3234,(R Z7188 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z747,Z4904,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5699,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z6652,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3443,Z7380,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3703,Z7781,Z187⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5097,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1846,Z5871,Z1846,Z1846⟩,⟨(R u118 Z2775 118),(R Z6907 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z377,Z3954,Z377,Z377⟩,⟨(R u96 Z1247 96),Z5258,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6118,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3045,Z7065,Z3045,Z3045⟩⟩,⟨⟨Z622,Z4743,Z622,Z622⟩,⟨Z1466,Z5414,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6340,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7218 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4941,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1633 32),Z5733,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),Z6735,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3493,Z7421,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z263,Z3771,Z263,Z263⟩,⟨(R u85 Z1129 85),Z5137,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),Z5968,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 Z2830 119),Z6936,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1330 u25 25),Z5298,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2154,(R Z6172 u74 74),Z2154,Z2154⟩,⟨Z3105,Z7093,Z3105,Z3105⟩⟩,⟨⟨(R Z665 u69 69),Z4773,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5537,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u37 Z2309 37),Z6392,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3339,(R Z7277 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z926,Z5007,Z926,Z926⟩,⟨(R u96 Z1654 96),Z5764,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),Z6772,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3538,Z7488,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7499,(R u65 Z19 65)⟩,⟨(R Z933 u81 81),Z5016,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2474 112),Z6780,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3797,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1138,Z5143,Z1138,Z1138⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5990,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6945,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z478,Z4177,Z478,Z478⟩,⟨(R u89 Z1338 89),Z5309,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2167,(R Z6184 u74 74),Z2167,Z2167⟩,⟨Z3114,Z7104,Z3114,Z3114⟩⟩,⟨⟨Z671,Z4788,Z671,Z671⟩,⟨(R u32 Z1521 32),Z5597,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2315 37),Z6414,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3359,Z7294,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7566,(R u65 Z117 65)⟩,⟨(R Z986 u81 81),Z5053,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1759,Z5823,Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z6815,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5176,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u37 Z1990 37),Z6045,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6998,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z551,Z4493,Z551,Z551⟩,⟨(R u89 Z1399 89),Z5360,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2206,Z6234,Z2206,Z2206⟩,⟨Z3164,Z7171,Z3164,Z3164⟩⟩,⟨⟨Z721,Z4861,Z721,Z721⟩,⟨(R u96 Z1559 96),Z5658,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6574,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3424,Z7325,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z173,Z3666,Z7734,Z173⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨Z1815,Z5859,Z1815,Z1815⟩,⟨(R u52 Z2646 52),Z6887,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R Z348 u69 69),Z3876,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1219 32),Z5213,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6100,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7040 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4697,Z590,Z590⟩,⟨(R u32 Z1432 32),Z5394,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,Z6293,Z2237,Z2237⟩,⟨(R u119 Z3252 119),(R Z7199 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z771,Z4915,Z771,Z771⟩,⟨(R u96 Z1602 96),Z5707,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2399,Z6715,Z2399,Z2399⟩,⟨Z3451,Z7398,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z192,Z3756,Z7832,Z192⟩,⟨(R Z1116 u21 21),Z5116,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1866,Z5895,Z1866,Z1866⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6916 u74 74),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z383,Z4017,Z383,Z383⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5264,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2113,Z6134,Z2113,Z2113⟩,⟨(R Z3051 u121 121),Z7072,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z634,Z4752,Z634,Z634⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5464,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2275 112),Z6347,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3321,(R Z7248 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z883,Z4950,Z883,Z883⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z6747,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3503,Z7451,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,Z7528,(R u65 Z27 65)⟩,⟨(R Z958 u51 51),Z5020,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1723,Z5779,Z1723,Z1723⟩,⟨(R u112 Z2478 112),Z6790,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨(R Z1169 u21 21),Z5147,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1925 37),Z6018,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2840,Z6952,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4221,Z512,Z512⟩,⟨Z1360,Z5322,Z1360,Z1360⟩,⟨Z2183,(R Z6196 u74 74),Z2183,Z2183⟩,⟨Z3121,Z7130,Z3121,Z3121⟩⟩,⟨⟨Z679,Z4803,Z679,Z679⟩,⟨(R u32 Z1531 32),Z5624,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2337,Z6440,Z2337,Z2337⟩,⟨Z3384,Z7304,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7595,(R u65 Z127 65)⟩,⟨(R u52 Z993 52),Z5059,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1763,Z5831,Z1763,Z1763⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6841,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z316,Z3859,Z316,Z316⟩,⟨(R u119 Z1192 119),Z5185,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2013 119),Z6062,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2987,Z7006,Z2987,Z2987⟩⟩,⟨⟨Z558,Z4536,Z558,Z558⟩,⟨Z1403,Z5369,Z1403,Z1403⟩,⟨Z2218,Z6242,Z2218,Z2218⟩,⟨(R Z3182 u54 54),(R Z7175 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z736,Z4873,Z736,Z736⟩,⟨(R u32 Z1574 32),Z5671,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z6596,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,Z7355,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z180,Z3675,Z7752,Z180⟩,⟨(R Z1037 u116 116),Z5080,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1822,Z5864,Z1822,Z1822⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z6894,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨(R u96 Z1235 96),Z5230,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z6108,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3030,(R Z7050 u74 74),Z3030,Z3030⟩⟩,⟨⟨(R Z613 u74 74),Z4725,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1446 96),Z5405,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,Z6300,Z2241,Z2241⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7205 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z775,Z4926,Z775,Z775⟩,⟨(R u96 Z1606 96),Z5715,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z6721,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,Z7408,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3761,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1121 u54 54),Z5124,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1870 u116 116),Z5955,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6923,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5272,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R Z2134 u121 121),Z6158,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R u52 Z3061 52),Z7080,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R Z644 u9 9),Z4758,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1501 85),Z5500,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2285 112),Z6351,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R Z7256 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4981,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1647 96),Z5748,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),(R Z6754 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3510,Z7459,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3591,Z7536,(R u65 Z64 65)⟩,⟨Z967,Z5035,Z967,Z967⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5786,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z6797,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3832,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1175 85),Z5158,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u118 Z1962 118),Z6026,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩,⟨⟨Z531,Z4241,Z531,Z531⟩,⟨(R Z1382 u25 25),Z5347,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2187 u74 74),(R Z6206 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3141,Z7138,Z3141,Z3141⟩⟩,⟨⟨Z693,Z4828,Z693,Z693⟩,⟨(R u32 Z1535 32),Z5637,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨Z3394,Z7310,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7603,Z141⟩,⟨(R u52 Z999 52),Z5064,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5837,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),Z6853,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,⟨(R u32 Z1203 32),Z5190,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u101 101),Z6067,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2995 u121 121),Z7020,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z562,Z4601,Z562,Z562⟩,⟨(R u32 Z1418 32),Z5374,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,Z6260,Z2228,Z2228⟩,⟨(R u118 Z3201 118),(R Z7185 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z740,Z4889,Z740,Z740⟩,⟨(R u32 Z1578 32),Z5694,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z6646,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7367,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3697,Z7768,Z184⟩,⟨(R Z1041 u116 116),Z5091,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1832 52),Z5868,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u118 Z2771 118),(R Z6902 u74 74),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z365,Z3886,Z365,Z365⟩,⟨(R u96 Z1242 96),Z5247,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z6114,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3034,Z7055,Z3034,Z3034⟩⟩,⟨⟨Z618,Z4735,Z618,Z618⟩,⟨(R u96 Z1456 96),Z5410,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6322,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7213 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4932,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5727,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6729,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,Z7414,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R u85 Z1126 85),Z5129,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1879 37),(R Z5962 u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u119 Z2821 119),Z6931,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4121,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1327,Z5287,Z1327,Z1327⟩,⟨Z2145,Z6166,Z2145,Z2145⟩,⟨Z3101,Z7086,Z3101,Z3101⟩⟩,⟨⟨Z651,Z4767,Z651,Z651⟩,⟨(R u85 Z1506 85),Z5508,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u37 Z2303 37),Z6366,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3333,(R Z7264 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z921,Z4992,Z921,Z921⟩,⟨(R u96 Z1651 96),Z5752,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),Z6764,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3533,Z7473,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3616,Z7550,(R u65 Z71 65)⟩,⟨Z980,Z5042,Z980,Z980⟩,⟨Z1753,Z5801,Z1753,Z1753⟩,⟨(R u112 Z2487 112),Z6805,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z299,Z3848,Z299,Z299⟩,⟨(R u119 Z1181 119),Z5165,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1972 u101 101),(R Z6036 u74 74),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2965,Z6969,Z2965,Z2965⟩⟩,⟨⟨Z541,Z4389,Z541,Z541⟩,⟨Z1394,Z5356,Z1394,Z1394⟩,⟨Z2199,(R Z6224 u74 74),Z2199,Z2199⟩,⟨(R Z3155 u117 117),Z7155,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z705,Z4851,Z705,Z705⟩,⟨(R u96 Z1549 96),Z5648,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,Z6560,Z2348,Z2348⟩,⟨Z3412,Z7318,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3651,Z7617,Z161⟩,⟨Z1016,Z5068,Z1016,Z1016⟩,⟨Z1798,Z5854,Z1798,Z1798⟩,⟨(R u113 Z2615 113),Z6883,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z336,Z3871,Z336,Z336⟩,⟨(R u32 Z1212 32),Z5201,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6092,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,Z7036,Z3005,Z3005⟩⟩,⟨⟨Z567,Z4653,Z567,Z567⟩,⟨(R u32 Z1425 32),Z5379,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,Z6286,Z2232,Z2232⟩,⟨(R Z3235 u55 55),(R Z7189 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z748,Z4905,Z748,Z748⟩,⟨(R u32 Z1582 32),Z5700,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z6704,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,Z7381,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z188,Z3704,Z7795,Z188⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5100,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1848,Z5872,Z1848,Z1848⟩,⟨(R u118 Z2776 118),(R Z6908 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z378,Z3973,Z378,Z378⟩,⟨(R u89 Z1281 89),Z5259,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6119,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3046 u121 121),Z7066,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z627,Z4744,Z627,Z627⟩,⟨Z1476,Z5415,Z1476,Z1476⟩,⟨(R u48 Z2261 48),Z6342,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,(R Z7220 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4942,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5738,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z6739,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,Z7422,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z267,Z3773,Z267,Z267⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5138,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1886 37),Z5970,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u119 Z2831 119),Z6937,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4156,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R Z1331 u25 25),Z5303,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2156,(R Z6174 u74 74),Z2156,Z2156⟩,⟨Z3107,Z7094,Z3107,Z3107⟩⟩,⟨⟨(R Z666 u69 69),Z4774,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5561,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u37 Z2310 37),Z6396,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3341,(R Z7290 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z927,Z5012,Z927,Z927⟩,⟨(R u96 Z1655 96),Z5765,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2468 48),Z6776,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3539,Z7491,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z7500,(R u65 Z21 65)⟩,⟨(R Z934 u81 81),Z5017,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5776,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2475 112),Z6783,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z284,Z3799,Z284,Z284⟩,⟨(R u118 Z1139 118),Z5144,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5994,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6946,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4197,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1340 89),Z5310,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2170,(R Z6193 u74 74),Z2170,Z2170⟩,⟨Z3115,Z7105,Z3115,Z3115⟩⟩,⟨⟨Z676,Z4789,Z676,Z676⟩,⟨(R u32 Z1522 32),Z5603,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z6416,Z2327,Z2327⟩,⟨Z3372,Z7297,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7588,(R u65 Z118 65)⟩,⟨(R Z988 u81 81),Z5054,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1760,Z5826,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6816,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z309,Z3855,Z309,Z309⟩,⟨(R u85 Z1188 85),Z5178,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1992 37),Z6046,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2984,Z6999,Z2984,Z2984⟩⟩,⟨⟨Z555,Z4501,Z555,Z555⟩,⟨(R u89 Z1400 89),Z5362,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2208,Z6236,Z2208,Z2208⟩,⟨(R Z3179 u54 54),Z7172,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4862,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),Z5661,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z6576,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,Z7329,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z174,Z3668,Z7738,Z174⟩,⟨Z1027,Z5075,Z1027,Z1027⟩,⟨Z1817,Z5861,Z1817,Z1817⟩,⟨(R u52 Z2647 52),Z6888,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3877,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1221 32),Z5217,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R Z6102 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7043 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z4701,Z591,Z591⟩,⟨(R u96 Z1440 96),Z5400,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,Z6294,Z2238,Z2238⟩,⟨(R u119 Z3254 119),(R Z7200 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z772,Z4916,Z772,Z772⟩,⟨(R u96 Z1603 96),Z5712,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨Z3452,Z7401,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z193,Z3758,Z193,Z193⟩,⟨(R (R Z1117 u21 21) u54 54),Z5117,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z1867 u116 116),Z5951,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6918,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z385,Z4029,Z385,Z385⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5265,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2116,Z6136,Z2116,Z2116⟩,⟨Z3052,Z7073,Z3052,Z3052⟩⟩,⟨⟨(R Z639 u9 9),Z4754,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1498 89),Z5478,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2279 112),Z6348,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3322,(R Z7250 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z894,Z4956,Z894,Z894⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),(R Z6749 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3505,Z7452,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,Z7529,(R u65 Z32 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z5022,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5780,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z6792,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,⟨(R (R Z1170 u21 21) u55 55),Z5148,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1929 37),Z6020,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6956,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z518,Z4225,Z518,Z518⟩,⟨Z1377,Z5325,Z1377,Z1377⟩,⟨(R Z2184 u74 74),(R Z6198 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3130 u57 57),Z7134,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z680,Z4808,Z680,Z680⟩,⟨(R u32 Z1532 32),Z5625,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,Z6442,Z2340,Z2340⟩,⟨Z3385,Z7305,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7596,(R u65 Z128 65)⟩,⟨Z995,Z5060,Z995,Z995⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6845,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨(R u119 Z1193 119),Z5186,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2020 119),Z6064,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2988,Z7007,Z2988,Z2988⟩⟩,⟨⟨Z559,Z4569,Z559,Z559⟩,⟨Z1411,Z5370,Z1411,Z1411⟩,⟨Z2223,Z6244,Z2223,Z2223⟩,⟨(R Z3184 u54 54),(R Z7178 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z737,Z4876,Z737,Z737⟩,⟨(R u32 Z1575 32),Z5687,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z6598,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,Z7359,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z181,Z3677,Z7753,Z181⟩,⟨(R Z1038 u116 116),Z5083,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1824 52),Z5865,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6898,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨(R u96 Z1236 96),Z5237,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6110,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,(R Z7051 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R Z614 u74 74),Z4732,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1450 96),Z5407,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6310,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7206 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨(R u96 Z1607 96),Z5716,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z6722,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,Z7409,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3762,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1122 85),Z5125,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1873 37),Z5956,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u119 Z2818 119),Z6925,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z404,Z4093,Z404,Z404⟩,⟨Z1307,Z5274,Z1307,Z1307⟩,⟨(R Z2135 u121 121),Z6160,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3075,Z7081,Z3075,Z3075⟩⟩,⟨⟨Z645,Z4760,Z645,Z645⟩,⟨Z1502,Z5504,Z1502,Z1502⟩,⟨(R u112 Z2286 112),Z6352,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3327,(R Z7258 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4984,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5749,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),(R Z6755 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3514,Z7460,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3613,Z7537,(R u65 Z65 65)⟩,⟨Z968,Z5036,Z968,Z968⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5787,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z6799,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3842,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1177 85),Z5159,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨Z2958,Z6962,Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4249,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1388 89),Z5350,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2188 u74 74),(R Z6207 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3147,Z7142,Z3147,Z3147⟩⟩,⟨⟨Z694,Z4831,Z694,Z694⟩,⟨(R u96 Z1546 96),Z5638,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u101 101),Z6534,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3395,Z7311,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3645,Z7604,Z158⟩,⟨Z1001,Z5065,Z1001,Z1001⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6854,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,⟨(R u32 Z1206 32),Z5192,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R Z2996 u121 121),Z7021,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z563,Z4604,Z563,Z563⟩,⟨(R u32 Z1419 32),Z5375,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6266,Z2229,Z2229⟩,⟨Z3207,(R Z7186 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z741,Z4900,Z741,Z741⟩,⟨(R u32 Z1579 32),Z5695,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6648,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7368,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3699,Z7779,Z185⟩,⟨(R u85 Z1070 85),Z5092,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u52 Z1834 52),Z5869,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u118 Z2773 118),(R Z6903 u74 74),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z366,Z3902,Z366,Z366⟩,⟨(R u96 Z1244 96),Z5252,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z6115,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,Z7058,Z3035,Z3035⟩⟩,⟨⟨Z620,Z4740,Z620,Z620⟩,⟨(R u96 Z1457 96),Z5411,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6324,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7214 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4939,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5728,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6730,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3488,Z7416,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z261,Z3767,Z261,Z261⟩,⟨(R u85 Z1127 85),Z5132,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1880 37),(R Z5964 u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 Z2822 119),Z6932,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1328 u25 25),Z5292,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2146,Z6168,Z2146,Z2146⟩,⟨(R Z3103 u116 116),Z7088,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z656,Z4768,Z656,Z656⟩,⟨(R u85 Z1507 85),Z5511,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2305,Z6368,Z2305,Z2305⟩,⟨Z3335,(R Z7275 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z922,Z5002,Z922,Z922⟩,⟨(R u96 Z1652 96),Z5760,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),Z6765,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3534,Z7486,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3617,Z7551,(R Z87 u74 74)⟩,⟨(R Z983 u81 81),Z5047,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1756,Z5813,Z1756,Z1756⟩,⟨(R u49 Z2501 49),Z6808,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z300,Z3849,Z300,Z300⟩,⟨(R u119 Z1184 119),Z5167,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),Z6970,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z4401,Z542,Z542⟩,⟨Z1396,Z5357,Z1396,Z1396⟩,⟨Z2203,(R Z6226 u74 74),Z2203,Z2203⟩,⟨(R (R Z3156 u117 117) u121 121),Z7156,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z706,Z4854,Z706,Z706⟩,⟨(R u96 Z1556 96),Z5649,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z6564,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3417,Z7319,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3661,Z7630,(R (R Z162 u2 2) u3 3)⟩,⟨Z1017,Z5069,Z1017,Z1017⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨(R u113 Z2616 113),(R Z6884 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z3873,Z343,Z343⟩,⟨(R u32 Z1215 32),Z5202,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z6094,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,(R Z7037 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z579,Z4673,Z579,Z579⟩,⟨(R u32 Z1426 32),Z5381,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2233,Z6288,Z2233,Z2233⟩,⟨(R Z3236 u55 55),(R Z7192 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z749,Z4910,Z749,Z749⟩,⟨(R u96 Z1599 96),Z5702,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z6708,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3446,Z7382,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z189,Z3706,Z7796,Z189⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5104,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1851,Z5875,Z1851,Z1851⟩,⟨(R u118 Z2777 118),(R Z6910 u74 74),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z379,Z3977,Z379,Z379⟩,⟨(R u89 Z1283 89),Z5260,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6120,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3047 u121 121),Z7067,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z628,Z4745,Z628,Z628⟩,⟨Z1482,Z5416,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z6344,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,(R Z7224 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4945,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1638 32),Z5741,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2430 112),Z6741,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3496,Z7444,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3774,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5139,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1887 37),Z5974,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u119 Z2832 119),Z6939,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,⟨Z1333,Z5304,Z1333,Z1333⟩,⟨Z2159,(R Z6178 u74 74),Z2159,Z2159⟩,⟨Z3108,Z7097,Z3108,Z3108⟩⟩,⟨⟨(R Z668 u69 69),Z4775,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u89 Z1511 89),Z5565,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u37 Z2312 37),Z6400,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3351,(R Z7291 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R Z930 u81 81),Z5013,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),Z5770,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6777,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3540,Z7492,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36840 ok36840)
