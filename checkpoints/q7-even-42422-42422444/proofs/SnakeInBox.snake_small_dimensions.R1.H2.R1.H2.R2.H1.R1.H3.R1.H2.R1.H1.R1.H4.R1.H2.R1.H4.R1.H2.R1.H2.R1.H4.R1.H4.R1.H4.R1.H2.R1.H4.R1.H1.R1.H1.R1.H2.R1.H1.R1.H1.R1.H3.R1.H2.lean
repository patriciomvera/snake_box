import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28108 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7527028270378879615000) (lf 2113540) (lf 2113540)) (node (lf 7583703057) (lf 9002749775282748817420) (lf 7583703057) (lf 7583703057)) (node (lf 16846119123) (lf 738675008666370074) (lf 16846119123) (lf 16846119123)) (lf 3473729)) (node (node (lf 918828892453707914) (lf 8043555121041219354652) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639145) (lf 693632415322816526) (lf 12416639145) (lf 12416639145)) (node (lf 62129722466349) (lf 7453376408669798318116) (lf 62129722466349) (lf 62129722466349)) (lf 3391869)) (node (node (lf 50029859676187) (lf 693629111150739464) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 84665750994964) (lf 17114325151) (lf 17114325151)) (node (lf 136905708437688) (lf 945864778902454322) (lf 136905708437688) (lf 136905708437688)) (lf 1080953531370700830)) (node (node (lf 98967322140834) (lf 9076689871766028861448) (lf 98967322140834) (lf 98967322140834)) (node (lf 113813011087502) (lf 909811792090447894) (lf 113813011087502) (lf 113813011087502)) (lf 3244301) (lf 1080966176089964602))) (node (node (node (lf 13355835527) (lf 7822203197156533583896) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 1107962482066341900) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 84669643505690) (lf 6241820701) (lf 6241820701)) (lf 3342667)) (node (node (lf 7600770206283894702214) (lf 7527109346167288709164) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8254873627) (lf 945833992576614414) (lf 8254873627) (lf 8254873627)) (node (lf 16577896691) (lf 9076743930354720194596) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312)) (node (node (lf 6862900449933387776138) (lf 891787497707847688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 1098968476816801812) (lf 1630279) (lf 1630279)) (node (lf 9298289549712696230074) (lf 1126015363751493682) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 810742501865848876)) (node (node (lf 97318121808009) (lf 1107960283043577864) (lf 97318121808009) (lf 97318121808009)) (node (lf 1089990970819895442) (lf 3355754518) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3375385) (lf 1135023665269669972))) (node (node (node (lf 92919001391241) (lf 7896026202248525037592) (lf 92919001391241) (lf 92919001391241)) (node (lf 134152768102564) (lf 1098955282677874700) (lf 134152768102564) (lf 134152768102564)) (node (lf 1056861) (lf 9224281848650087874586) (lf 1056861) (lf 1056861)) (lf 3539291)) (node (node (lf 14094123155) (lf 90168610816020) (lf 14094123155) (lf 14094123155)) (node (lf 8389107757) (lf 9002902898769591320590) (lf 8389107757) (lf 8389107757)) (node (lf 139104933028021) (lf 134148203626534) (lf 139104933028021) (lf 139104933028021)) (lf 837759151089598488)) (node (node (lf 12617752716) (lf 738665108229881864) (lf 12617752716) (lf 12617752716)) (node (lf 13490512009) (lf 7382384660) (lf 13490512009) (lf 13490512009)) (node (lf 14093889002893577404478) (lf 9224281872839343685702) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 927837191689322542)) (node (node (lf 3020201997) (lf 738667307118788620) (lf 3020201997) (lf 3020201997)) (node (lf 47834326425623) (lf 137447141163030) (lf 47834326425623) (lf 47834326425623)) (lf 3490079) (lf 6420223621556246741008))) (node (node (node (lf 24740957921293) (lf 9150485864056349065240) (lf 24740957921293) (lf 24740957921293)) (node (lf 12752191671) (lf 738668406630432782) (lf 12752191671) (lf 12752191671)) (node (lf 16711999689) (lf 891802890870767652) (lf 16711999689) (lf 16711999689)) (lf 3457393)) (node (node (lf 47832447049751) (lf 630578722004631560) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 1107963581578461198) (lf 8523341883) (lf 8523341883)) (node (lf 140204444672183) (lf 115455969345574) (lf 140204444672183) (lf 140204444672183)) (lf 954852741669879836)) (node (node (lf 270353) (lf 1098953083654029320) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 115455969345556) (lf 1679437) (lf 1679437)) (node (lf 3260675) (lf 111058057265226) (lf 3260675) (lf 3260675)) (lf 1144013272338382900)) (node (node (lf 3154436111) (lf 76973196099596) (lf 3154436111) (lf 3154436111)) (node (lf 5973385241) (lf 7382859798) (lf 5973385241) (lf 5973385241)) (lf 3506477) (lf 7379409281792660979736)))) (node (node (node (node (lf 1204363) (lf 8043537104443686584344) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 891789696731234316) (lf 16174686383) (lf 16174686383)) (node (lf 16846119067) (lf 84665751093274) (lf 16846119067) (lf 16846119067)) (lf 3211591)) (node (node (lf 43432789811215) (lf 6862963501421172195358) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 738668407570071566) (lf 12416622745) (lf 12416622745)) (node (lf 13429788193594314162220) (lf 9002902910864219226148) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3359103)) (node (node (lf 1270064576834289691) (lf 891787497707831304) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564861) (lf 84669643309076) (lf 1564861) (lf 1564861)) (node (lf 68727731871803) (lf 1107994367903711282) (lf 68727731871803) (lf 68727731871803)) (lf 783718705078321192)) (node (node (lf 1324087980348211239) (lf 909801898902110216) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436416017) (lf 1107970178647539734) (lf 5436416017) (lf 5436416017)) (lf 3293455) (lf 963880282359513160))) (node (node (node (lf 22541129293829) (lf 9371729699350954491928) (lf 22541129293829) (lf 22541129293829)) (node (lf 33538661834773) (lf 891789699281633292) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794263) (lf 1125984577425653786) (lf 1794263) (lf 1794263)) (lf 3227987)) (node (node (lf 9346855575561) (lf 6863008549512073887796) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 1107963581577871374) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577880275) (lf 1107975676206350372) (lf 16577880275) (lf 16577880275)) (lf 918823943845543952)) (node (node (lf 8043618171440365453450) (lf 74774172844040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 179225630408775) (lf 108856349081620) (lf 179225630408775) (lf 179225630408775)) (node (lf 114852675792889672658419772) (lf 137447141638194) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 918828892922937388)) (node (node (lf 11342749833) (lf 639588114242846732) (lf 11342749833) (lf 11342749833)) (node (lf 64327135158293) (lf 7248068630) (lf 64327135158293) (lf 64327135158293)) (lf 3244315) (lf 1135024764781297750))) (node (node (node (lf 756688309946753158) (lf 9371765728147973521432) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 31339772796951) (lf 738668406630416398) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990887) (lf 9224317877447106904090) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 46730922074117) (lf 90163309215777) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685107357) (lf 909805197302775822) (lf 12685107357) (lf 12685107357)) (node (lf 1135043461982863540) (lf 945864778902454310) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 963859940656201752)) (node (node (lf 86440483642843358226989070) (lf 7748371176069194350600) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 50033081294923) (lf 945864778902454292) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114816703) (lf 9224317901636362715206) (lf 17114816703) (lf 17114816703)) (lf 1116988376039227438)) (node (node (lf 97318390243469) (lf 909804095509004300) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419557713788950) (lf 1107994367903711254) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227943) (lf 6420169582758764707864))) (node (node (node (lf 9887652997286160605188) (lf 7896134288639582126104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1515577) (lf 909805195020648462) (lf 1515577) (lf 1515577)) (node (lf 16711753897) (lf 90167335764004) (lf 16711753897) (lf 16711753897)) (lf 3211639)) (node (node (lf 1252047979033116695) (lf 6051171642093026263048) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 2550317076) (lf 4228243487) (lf 4228243487)) (node (lf 9372063017957968232630) (lf 1126015363751493670) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144003926019784732)) (node (node (lf 24741763391493) (lf 909801896485994504) (lf 24741763391493) (lf 24741763391493)) (node (lf 13758972044) (lf 134148204101652) (lf 13758972044) (lf 13758972044)) (node (lf 3326211) (lf 9076897073632771997770) (lf 3326211) (lf 3326211)) (lf 927841589735833654)) (node (node (lf 104465417232526) (lf 693631310979350540) (lf 104465417232526) (lf 104465417232526)) (node (lf 1794139) (lf 134148204118038) (lf 1794139) (lf 1794139)) (lf 3277107) (lf 7895918115857467949080)))) (node (node (node (node (lf 872488965) (lf 9371702677753190219800) (lf 872488965) (lf 872488965)) (node (lf 11879653521) (lf 1107962482066243596) (lf 11879653521) (lf 11879653521)) (node (lf 138003407790235) (lf 84669643407386) (lf 138003407790235) (lf 138003407790235)) (lf 3342663)) (node (node (lf 1216014783430656015) (lf 6863008537417445982238) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622809) (lf 738668411462385678) (lf 16711622809) (lf 16711622809)) (node (lf 69826438094895) (lf 909817291930681380) (lf 69826438094895) (lf 69826438094895)) (lf 3473791)) (node (node (lf 120407194837147) (lf 74774172827656) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548465) (lf 1125984577425457172) (lf 1548465) (lf 1548465)) (node (lf 140204713140467) (lf 111058056986674) (lf 140204713140467) (lf 140204713140467)) (lf 900812295390167080)) (node (node (lf 1384489) (lf 945830695786921992) (lf 1384489) (lf 1384489)) (node (lf 1522266157846528083) (lf 891802890870751254) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3227925) (lf 963882481382768716))) (node (node (node (lf 40134925950981) (lf 7600869289869380583448) (lf 40134925950981) (lf 40134925950981)) (node (lf 64324987297813) (lf 9076707888363561631756) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761487) (lf 891797395997245466) (lf 1761487) (lf 1761487)) (lf 3375445)) (node (node (lf 82209907429036952849072140) (lf 9371783759039157452854) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 945833992576712718) (lf 4094124085) (lf 4094124085)) (node (lf 68727597867061) (lf 1125990074984284196) (lf 68727597867061) (lf 68727597867061)) (lf 1144003925214478352)) (node (node (lf 85835946946058649289785356) (lf 6051225685288554807304) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575865450695) (lf 7382286356) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139105067245757) (lf 1108019656671526962) (lf 139105067245757) (lf 139105067245757)) (lf 1080958479508570156)) (node (node (lf 3959808045) (lf 639588116256112652) (lf 3959808045) (lf 3959808045)) (node (lf 102762974726248130400632852) (lf 137447141064726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3391773) (lf 1135039058432458864))) (node (node (node (lf 900812294652559497) (lf 7896044216647034552344) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34638307680295) (lf 909805195020632078) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990819) (lf 1125984577426128922) (lf 1990819) (lf 1990819)) (lf 3342701)) (node (node (lf 46732801122309) (lf 135247849472033) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980091061) (lf 9224281842053018107918) (lf 16980091061) (lf 16980091061)) (node (lf 2023543) (lf 1107994367903711270) (lf 2023543) (lf 2023543)) (lf 1134996726496591896)) (node (node (lf 105014032031887) (lf 9076536749378697986056) (lf 105014032031887) (lf 105014032031887)) (node (lf 129206509478091) (lf 1107994367903711252) (lf 129206509478091) (lf 129206509478091)) (node (lf 1056893) (lf 1098987168515080262) (lf 1056893) (lf 1056893)) (lf 837768497676632116)) (node (node (lf 96768634421388) (lf 1098955282677137420) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804116164807) (lf 111058056986646) (lf 135804116164807) (lf 135804116164807)) (lf 3424553) (lf 7379400274593406222360))) (node (node (node (lf 112711552835723) (lf 7896161310237346398232) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639543) (lf 1107963581577740302) (lf 8120639543) (lf 8120639543)) (node (lf 136354878521512) (lf 891802890870865956) (lf 136354878521512) (lf 136354878521512)) (lf 3424633)) (node (node (lf 84628054252200188107210760) (lf 7453124191697502322696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 115454224023572) (lf 12819325103) (lf 12819325103)) (node (lf 2039929) (lf 137447141638182) (lf 2039929) (lf 2039929)) (lf 810737553727979550)) (node (node (lf 2751766533) (lf 1098953083654127624) (lf 2751766533) (lf 2751766533)) (node (lf 61028197556295) (lf 135247849963540) (lf 61028197556295) (lf 61028197556295)) (node (lf 3482023) (lf 1126015363751706706) (lf 3482023) (lf 3482023)) (lf 1080963977066709046)) (node (node (lf 12752117902) (lf 9224065668171392303116) (lf 12752117902) (lf 12752117902)) (node (lf 67626072694859) (lf 1126034055449444374) (lf 67626072694859) (lf 67626072694859)) (lf 3424565) (lf 9297870665461944008728)))) (node (node (node (node (lf 2483134469) (lf 6715398552731947221016) (lf 2483134469) (lf 2483134469)) (node (lf 1378133375436881971) (lf 945832893065084940) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8389369947) (lf 1125984577425555482) (lf 8389369947) (lf 8389369947)) (lf 3195211)) (node (node (lf 113810124972175) (lf 6862999537914772619308) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341811) (lf 9224110705267177717774) (lf 4228341811) (lf 4228341811)) (node (lf 1974385) (lf 9224281854147646013476) (lf 1974385) (lf 1974385)) (lf 734172510832263184)) (node (node (lf 120407060603019) (lf 693629111150755848) (lf 120407060603019) (lf 120407060603019)) (node (lf 14228750536) (lf 909817289648668692) (lf 14228750536) (lf 14228750536)) (node (lf 139105067032763) (lf 115455969345586) (lf 139105067032763) (lf 139105067032763)) (lf 1080956280485314600)) (node (node (lf 26940786663433) (lf 74774173548552) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410819158163) (lf 90167335747606) (lf 120410819158163) (lf 120410819158163)) (lf 3211543) (lf 1135020366734786638))) (node (node (node (lf 40134926082057) (lf 6863008534118911098904) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702859460773) (lf 9076743917160580661260) (lf 134702859460773) (lf 134702859460773)) (node (lf 1695903) (lf 909811794372542490) (lf 1695903) (lf 1695903)) (lf 3424599)) (node (node (lf 96766755192972) (lf 76974471151628) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094074925) (lf 1107963581577969678) (lf 4094074925) (lf 4094074925)) (node (lf 68727329169461) (lf 111055640870950) (lf 68727329169461) (lf 68727329169461)) (lf 774708756306296856)) (node (node (lf 103914386186381) (lf 7453178234893030866952) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 108856349179924) (lf 1646665) (lf 1646665)) (node (lf 16980541628) (lf 909835983628353606) (lf 16980541628) (lf 16980541628)) (lf 819750800632234030)) (node (node (lf 19998916654) (lf 9076437672385918910476) (lf 19998916654) (lf 19998916654)) (node (lf 1761367) (lf 7248166934) (lf 1761367) (lf 1761367)) (lf 3359007) (lf 1144052854756982908))) (node (node (node (lf 10403045515) (lf 9371783742546483036184) (lf 10403045515) (lf 10403045515)) (node (lf 34638307581975) (lf 1098956382188765198) (lf 34638307581975) (lf 34638307581975)) (node (lf 958501) (lf 9076897047244492931098) (lf 958501) (lf 958501)) (lf 3285391)) (node (node (lf 10182981059645553156100) (lf 630578717172793352) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564735) (lf 78072708431886) (lf 1564735) (lf 1564735)) (node (lf 69826975031351) (lf 111058056986662) (lf 69826975031351) (lf 69826975031351)) (lf 810737553593761820)) (node (node (lf 104464276209806) (lf 909801896485896200) (lf 104464276209806) (lf 104464276209806)) (node (lf 981897982156300426) (lf 111058056986644) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3195139) (lf 945866979670638666) (lf 3195139) (lf 3195139)) (lf 963869287243235380)) (node (node (lf 3288719399) (lf 738667307118805004) (lf 3288719399) (lf 3288719399)) (node (lf 8120901719) (lf 115455969345558) (lf 8120901719) (lf 8120901719)) (lf 3244331) (lf 6420178589958019465240))) (node (node (node (lf 112711552966797) (lf 9298239960631389061144) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 693632411296284686) (lf 3825541145) (lf 3825541145)) (node (lf 7584194637) (lf 90167335862308) (lf 7584194637) (lf 7584194637)) (lf 3219847)) (node (node (lf 1507481) (lf 9002650693891923230728) (lf 1507481) (lf 1507481)) (node (lf 12819292319) (lf 135247849242644) (lf 12819292319) (lf 12819292319)) (node (lf 13872528070710125068344) (lf 1108019656671526950) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 927831144039825438)) (node (node (lf 10773132750418941878276) (lf 7748524298456525225992) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13893198023) (lf 738675003700232214) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 1126035154961088620) (lf 3178761) (lf 3178761)) (lf 927843788759089210)) (node (node (lf 3288703017) (lf 7453223273088327909388) (lf 3288703017) (lf 3288703017)) (node (lf 12765696388745191374922) (lf 7305649328194964455450) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3350935) (lf 6641584554839210524696))))) (node (node (node (node (node (lf 1138823) (lf 7600815246673852039192) (lf 1138823) (lf 1138823)) (node (lf 11879702701) (lf 9076536751577721241612) (lf 11879702701) (lf 11879702701)) (node (lf 14698569883) (lf 9002749782979330211866) (lf 14698569883) (lf 14698569883)) (lf 3506497)) (node (node (lf 918828892453732493) (lf 6863008536317934354460) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 9076491716680959082510) (lf 12416639129) (lf 12416639129)) (node (lf 8389501005) (lf 7748524313849688014884) (lf 8389501005) (lf 8389501005)) (lf 3416479)) (node (node (lf 50031738724379) (lf 738665108095533064) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371806279240076607646) (lf 891797393312530452) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2056315) (lf 108858899480626) (lf 2056315) (lf 2056315)) (lf 1116982328389730334)) (node (node (lf 98967590576290) (lf 9224263824355973709832) (lf 98967590576290) (lf 98967590576290)) (node (lf 5436465229) (lf 945840589646282774) (lf 5436465229) (lf 5436465229)) (lf 3293453) (lf 1116994973108994106))) (node (node (node (lf 108861181722759) (lf 7895990173451506008088) (lf 108861181722759) (lf 108861181722759)) (node (lf 31339638579237) (lf 1125976880844259340) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369933) (lf 84669777723418) (lf 8389369933) (lf 8389369933)) (lf 3490125)) (node (node (lf 7600842263877932630150) (lf 8043618180232095678508) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 78072573640718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846332147) (lf 9224317882944665042980) (lf 16846332147) (lf 16846332147)) (lf 810737552788455440)) (node (node (lf 8043492070650799079562) (lf 909801896485765128) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 47834058006599) (lf 1107975676205760532) (lf 47834058006599) (lf 47834058006599)) (node (lf 9372076526007534436538) (lf 7382859826) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 819749701120606252)) (node (node (lf 11879653541) (lf 1125974681821495304) (lf 11879653541) (lf 11879653541)) (node (lf 1089990970954113170) (lf 108856349081622) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3408153) (lf 981902377450422358))) (node (node (node (lf 110511187435657) (lf 8043600154838469885976) (lf 110511187435657) (lf 110511187435657)) (node (lf 134153036538020) (lf 1107962482066833420) (lf 134153036538020) (lf 134153036538020)) (node (lf 761889) (lf 945840591391571994) (lf 761889) (lf 761889)) (lf 3318163)) (node (node (lf 29139004497941) (lf 8657453076) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 9076689875064563744782) (lf 8389107741) (lf 8389107741)) (node (lf 136905641074869) (lf 135247849472038) (lf 136905641074869) (lf 136905641074869)) (lf 900809545872900120)) (node (node (lf 1302559) (lf 738665109035188232) (lf 1302559) (lf 1302559)) (node (lf 13490512009) (lf 134148203626516) (lf 13490512009) (lf 13490512009)) (node (lf 14093889002893308969022) (lf 945864780647383110) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 963865988708352046)) (node (node (lf 7315234853) (lf 76968364245004) (lf 7315234853) (lf 7315234853)) (node (lf 65426781003799) (lf 909835981346619414) (lf 65426781003799) (lf 65426781003799)) (lf 3522847) (lf 7379481334988652527632))) (node (node (node (lf 42333143965709) (lf 9298059816646293913624) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252682408119) (lf 78067875889166) (lf 135252682408119) (lf 135252682408119)) (node (lf 16712081609) (lf 909817289648685092) (lf 16712081609) (lf 16712081609)) (lf 3482023)) (node (node (lf 1252030385236410391) (lf 9076428662987640897544) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 1125977980356378638) (lf 4228309039) (lf 4228309039)) (node (lf 136905775308983) (lf 115456103563302) (lf 136905775308983) (lf 136905775308983)) (lf 963859940924637212)) (node (node (lf 1351843) (lf 1107960283042988040) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 115456103563284) (lf 59928551710733) (lf 59928551710733)) (node (lf 3285391) (lf 1107996566927278154) (lf 3285391) (lf 3285391)) (lf 837769597188259894)) (node (node (lf 7449468967) (lf 1107962482066112524) (lf 7449468967) (lf 7449468967)) (node (lf 8120901705) (lf 134148204101654) (lf 8120901705) (lf 8120901705)) (lf 3162419) (lf 7526983234382605828120)))) (node (node (node (node (lf 1335435) (lf 8855193843688383250456) (lf 1335435) (lf 1335435)) (node (lf 11879686313) (lf 945832893064986636) (lf 11879686313) (lf 11879686313)) (node (lf 138003407855819) (lf 891797393312628762) (lf 138003407855819) (lf 138003407855819)) (lf 3227975)) (node (node (lf 43433863553039) (lf 8043555122140730982430) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 7305649321597894688782) (lf 16711622837) (lf 16711622837)) (node (lf 69826572574799) (lf 9076689887159191650340) (lf 69826572574799) (lf 69826572574799)) (lf 3383707)) (node (node (lf 87421711769747) (lf 909801896485748744) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 84669777526804) (lf 1564857) (lf 1564857)) (node (lf 69827243499579) (lf 1126008766681628722) (lf 69827243499579) (lf 69827243499579)) (lf 810740302842593320)) (node (node (lf 161631296618535) (lf 9002920909869565952008) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965201) (lf 1125984577425457174) (lf 7583965201) (lf 7583965201)) (lf 3457297) (lf 981894680869027912))) (node (node (node (lf 40133315338245) (lf 6715425574329711493144) (lf 40133315338245) (lf 40133315338245)) (node (lf 29140480991253) (lf 9002902897670079692812) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794255) (lf 7453376403172240179226) (lf 1794255) (lf 1794255)) (lf 3277139)) (node (node (lf 44531361898509) (lf 7896026217641687826484) (lf 44531361898509) (lf 44531361898509)) (node (lf 137451571470490) (lf 1125977980355788814) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846315731) (lf 1125990074984267812) (lf 16846315731) (lf 16846315731)) (lf 927831143100301328)) (node (node (lf 8043618172539877081226) (lf 1098953083653898248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 179226167279687) (lf 111055640772628) (lf 179226167279687) (lf 179226167279687)) (node (lf 114852675792889672658288700) (lf 134148204118066) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927836092177694764)) (node (node (lf 11879653513) (lf 5682236762817187397644) (lf 11879653513) (lf 11879653513)) (node (lf 64327403610133) (lf 7382286358) (lf 64327403610133) (lf 64327403610133)) (lf 3277083) (lf 1144031964036055126))) (node (node (node (lf 900803498022609030) (lf 7379535382582227583000) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 65424767508531) (lf 78067875872782) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892515) (lf 84669778198554) (lf 1892515) (lf 1892515)) (lf 3473761)) (node (node (lf 46732801155093) (lf 1098968476816801825) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 909805197436993550) (lf 16980091067) (lf 16980091067)) (node (lf 1117027414004367540) (lf 108858899480614) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 981874339165716504)) (node (node (lf 10551816850933027127318) (lf 738665112927502344) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 181424653697099) (lf 108858899480596) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114783935) (lf 108859034009670) (lf 17114783935) (lf 17114783935)) (lf 1135002774548742190)) (node (node (lf 103915460010125) (lf 945832893064839180) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104419557713690646) (lf 1126008766681628694) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3260711) (lf 6641530511643681980440))) (node (node (node (lf 9887797121270329483268) (lf 8043708241229526974488) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655861) (lf 945833992576483342) (lf 3825655861) (lf 3825655861)) (node (lf 136355549855944) (lf 1098968476816818212) (lf 136355549855944) (lf 136355549855944)) (lf 3252619)) (node (node (lf 1253401) (lf 639585916427550728) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 3355623444) (lf 8523341871) (lf 8523341871)) (node (lf 9150697582724241866934) (lf 7382859814) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 756694358199435294)) (node (node (lf 3020234789) (lf 945830694041829384) (lf 3020234789) (lf 3020234789)) (node (lf 1695823) (lf 135247849947156) (lf 1695823) (lf 1695823)) (node (lf 3350935) (lf 9224480033421971603530) (lf 3350935) (lf 3350935)) (lf 954863187500105782)) (node (node (lf 12752126127) (lf 693631311784656908) (lf 12752126127) (lf 12752126127)) (node (lf 51133398278219) (lf 135247849963542) (lf 51133398278219) (lf 51133398278219)) (lf 3309875) (lf 8043492068447412797464)))) (node (node (node (node (lf 1409359877) (lf 6420241640352802766872) (lf 1409359877) (lf 1409359877)) (node (lf 16174686377) (lf 1125976880844161036) (lf 16174686377) (lf 16174686377)) (node (lf 1126020317460381850) (lf 84669777625114) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3424585)) (node (node (lf 1216014783430770703) (lf 7379481348182792060968) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1531963) (lf 738668411596603406) (lf 1531963) (lf 1531963)) (node (lf 1648379043718479918) (lf 909817292064899108) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3506559)) (node (node (lf 102814874558611) (lf 1098953083653881864) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515697) (lf 90162503909396) (lf 1515697) (lf 1515697)) (node (lf 140204713140459) (lf 1098989367538040882) (lf 140204713140459) (lf 140204713140459)) (lf 927833893154439208)) (node (node (lf 26940786663461) (lf 945830695921139720) (lf 26940786663461) (lf 26940786663461)) (node (lf 185823237144659) (lf 909817289648668694) (lf 185823237144659) (lf 185823237144659)) (lf 3277077) (lf 963883580894396494))) (node (node (node (lf 22541666230281) (lf 7896017195049270280216) (lf 22541666230281) (lf 22541666230281)) (node (lf 93089501971846011145191444) (lf 9224281840953506480140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2089175) (lf 9076689881661633511450) (lf 2089175) (lf 2089175)) (lf 3391829)) (node (node (lf 82209907429036952849072136) (lf 8855355991966666555450) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 78072573739022) (lf 4094124077) (lf 4094124077)) (node (lf 66528305913909) (lf 9224471005331995918372) (lf 66528305913909) (lf 66528305913909)) (lf 734172511369134104)) (node (node (lf 85837127537679366701088780) (lf 693629111956094984) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035941177416278150) (lf 134148203528212) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16980590836) (lf 1126034055449444402) (lf 16980590836) (lf 16980590836)) (lf 1135001675037114412)) (node (node (lf 163831125229612) (lf 7305550241306580729868) (lf 163831125229612) (lf 163831125229612)) (node (lf 12544308438262711230484) (lf 108856349179926) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3440925) (lf 1144046257687216240))) (node (node (node (lf 9597722763) (lf 8043618169236979400728) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 945833992576466958) (lf 30239992635415) (lf 30239992635415)) (node (lf 133056612319394) (lf 1098962979259269146) (lf 133056612319394) (lf 133056612319394)) (lf 3211631)) (node (node (lf 10182836931263069331460) (lf 630578715964833800) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12684992669) (lf 945833994321805326) (lf 12684992669) (lf 12684992669)) (node (lf 69827109511255) (lf 1126008766681628710) (lf 69827109511255) (lf 69827109511255)) (lf 1144003925751349272)) (node (node (lf 10671579279) (lf 9224110701968642834440) (lf 10671579279) (lf 10671579279)) (node (lf 129207314784459) (lf 1126008766681628692) (lf 129207314784459) (lf 129207314784459)) (node (lf 1056889) (lf 1107994367904038982) (lf 1056889) (lf 1056889)) (lf 900818892459933748)) (node (node (lf 103365905588364) (lf 1107962482066096140) (lf 103365905588364) (lf 103365905588364)) (node (lf 16577650887) (lf 1098989367538040854) (lf 16577650887) (lf 16577650887)) (lf 3506473) (lf 7600761203478323494936))) (node (node (node (lf 95118293082253) (lf 8043744270026546003992) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639465) (lf 1125977980355657742) (lf 3825639465) (lf 3825639465)) (node (lf 136355549610152) (lf 909817289648783396) (lf 136355549610152) (lf 136355549610152)) (lf 3449251)) (node (node (lf 84628054252200188107194376) (lf 7748272096877392019464) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 7247937556) (lf 12819325087) (lf 12819325087)) (node (lf 13872528070710259515448) (lf 134148204118054) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 819744752982736926)) (node (node (lf 3557138469) (lf 1107960283043086344) (lf 3557138469) (lf 3557138469)) (node (lf 43435743043599) (lf 1108019656671526932) (lf 43435743043599) (lf 43435743043599)) (node (lf 3514795) (lf 1108000964973805650) (lf 3514795) (lf 3514795)) (lf 1116992774085738550)) (node (node (lf 1450033) (lf 738667307253137420) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 1126035154961088534) (lf 50033349713947) (lf 50033349713947)) (lf 3424567) (lf 9371657641756916432920)))) (node (node (node (node (lf 2483200005) (lf 6862972505321892069400) (lf 2483200005) (lf 2483200005)) (node (lf 168228903354419) (lf 76973062111244) (lf 168228903354419) (lf 168228903354419)) (node (lf 6241869853) (lf 891797393312727066) (lf 6241869853) (lf 6241869853)) (lf 3244363)) (node (node (lf 113811198713999) (lf 6863008545114027376684) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959840795) (lf 78068681326606) (lf 3959840795) (lf 3959840795)) (node (lf 13577380161132323012656) (lf 945846088949710884) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 734173610343907344)) (node (node (lf 120409073885339) (lf 738665108095549448) (lf 120409073885339) (lf 120409073885339)) (node (lf 1671368) (lf 945846087204503572) (lf 1671368) (lf 1671368)) (node (lf 140204578660539) (lf 115456103563314) (lf 140204578660539) (lf 140204578660539)) (lf 1116985077504344104)) (node (node (lf 31338833174537) (lf 1098953083654602760) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954121427) (lf 1098968476816801814) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3277079) (lf 1144027565989544014))) (node (node (node (lf 9740205143287027277828) (lf 7379517368183718068248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103366442524836) (lf 76973196804108) (lf 103366442524836) (lf 103366442524836)) (node (lf 2089119) (lf 909811794506760218) (lf 2089119) (lf 2089119)) (lf 3539287)) (node (node (lf 96766755192968) (lf 78067875979278) (lf 96766755192968) (lf 96766755192968)) (node (lf 4094074909) (lf 7748524301755060109326) (lf 4094074909) (lf 4094074909)) (node (lf 7852433461) (lf 115454224252966) (lf 7852433461) (lf 7852433461)) (lf 783715955561054232)) (node (node (lf 10537353356) (lf 693629116653715464) (lf 10537353356) (lf 10537353356)) (node (lf 44535120453641) (lf 111055640870932) (lf 44535120453641) (lf 44535120453641)) (node (lf 2089087) (lf 909835983762571334) (lf 2089087) (lf 2089087)) (lf 837765199141748782)) (node (node (lf 1417261) (lf 9224011624975863758860) (lf 1417261) (lf 1417261)) (node (lf 48934106587207) (lf 7382384662) (lf 48934106587207) (lf 48934106587207)) (lf 3408159) (lf 5829855753602429288464))) (node (node (node (lf 13624270987) (lf 7600959361861928157208) (lf 13624270987) (lf 13624270987)) (node (lf 65425170161703) (lf 1107963581577723918) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023655) (lf 9224470999834437779482) (lf 2023655) (lf 2023655)) (lf 3309935)) (node (node (lf 30238650343447) (lf 630578717978099720) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 1098956382189486094) (lf 4228341815) (lf 4228341815)) (node (lf 1684412239320891446) (lf 1098989367538040870) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 819744752848519196)) (node (node (lf 270367) (lf 945830694041731080) (lf 270367) (lf 270367)) (node (lf 1053955576194228362) (lf 1098989367538040852) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 3219847) (lf 945866979804856394) (lf 3219847) (lf 3219847)) (lf 981883685752750132)) (node (node (lf 3288719375) (lf 76968364261388) (lf 3288719375) (lf 3288719375)) (node (lf 5973401625) (lf 115456103563286) (lf 5973401625) (lf 5973401625)) (lf 3260715) (lf 6641539518842936737816))) (node (node (node (lf 774704907479523466) (lf 9372062965723380514840) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639529) (lf 7305604285601620901902) (lf 8120639529) (lf 8120639529)) (node (lf 7584194605) (lf 1098968476816916516) (lf 7584194605) (lf 7584194605)) (lf 3244411)) (node (node (lf 12349284488) (lf 9076437670186895654920) (lf 12349284488) (lf 12349284488)) (node (lf 17114325175) (lf 137447140933652) (lf 17114325175) (lf 17114325175)) (node (lf 16712130805) (lf 1126034055449444390) (lf 16712130805) (lf 16712130805)) (lf 954852741804097566)) (node (node (lf 99517413531813) (lf 891787500258377736) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813078204559) (lf 84664945688598) (lf 113813078204559) (lf 113813078204559)) (node (lf 3211529) (lf 9224480056511715786868) (lf 3211529) (lf 3211529)) (lf 954865386523361338)) (node (node (lf 7583703085) (lf 7748371178268217606156) (lf 7583703085) (lf 7583703085)) (node (lf 12765696388745191374874) (lf 7453223280784909303834) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3375425) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 1204359) (lf 7822176175558769311768) (lf 1204359) (lf 1204359)) (node (lf 11879702697) (lf 9224110704167666089996) (lf 11879702697) (lf 11879702697)) (node (lf 16846119115) (lf 9076536759274302636058) (lf 16846119115) (lf 16846119115)) (lf 3522881)) (node (node (lf 1171471) (lf 6862945487022662680606) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 9224065669270903930894) (lf 16711622839) (lf 16711622839)) (node (lf 7315497005) (lf 891802893421166628) (lf 7315497005) (lf 7315497005)) (lf 3441021)) (node (node (lf 50031738740763) (lf 74769340989448) (lf 50031738740763) (lf 50031738740763)) (node (lf 499769) (lf 909811792090447892) (lf 499769) (lf 499769)) (node (lf 69827377979483) (lf 108859033698354) (lf 69827377979483) (lf 69827377979483)) (lf 1134996726899245086)) (node (node (lf 30239724216359) (lf 7748542312855034740744) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 84669643309078) (lf 7583965263) (lf 7583965263)) (lf 3211535) (lf 1135009371618508858))) (node (node (node (lf 1122313) (lf 8043564126041450856472) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 7453376395475658784780) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241755165) (lf 1098962979258777626) (lf 6241755165) (lf 6241755165)) (lf 3162451)) (node (node (lf 7600842271574514024582) (lf 7600869301964008489006) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 138001528610971) (lf 78072707858446) (lf 138001528610971) (lf 138001528610971)) (node (lf 16443662547) (lf 90167336337444) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816)) (node (node (lf 8043618172539944263826) (lf 945830694041600008) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1468220762757857351) (lf 1125990074983677972) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2072701) (lf 134148204101682) (lf 2072701) (lf 2072701)) (lf 837764099630121004)) (node (node (lf 101716168319113) (lf 9224470989938833129480) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 111055640772630) (lf 1744981) (lf 1744981)) (lf 3424537) (lf 1080981569252753494))) (node (node (node (lf 110512261177481) (lf 9150404799263056248856) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 1125976880844750860) (lf 1499191) (lf 1499191)) (node (lf 12987084339227268874272) (lf 945840591525789722) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3375457)) (node (node (lf 46731190542357) (lf 135247849332758) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 9224263827654508593166) (lf 12685107381) (lf 12685107381)) (node (lf 139104664330421) (lf 137447141163046) (lf 139104664330421) (lf 139104664330421)) (lf 927831143637172248)) (node (node (lf 17044242358287) (lf 7305649318299359805448) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646729) (lf 135247849472020) (lf 1646729) (lf 1646729)) (node (lf 17114816759) (lf 945864780781600838) (lf 17114816759) (lf 17114816759)) (lf 981880387217866798)) (node (node (lf 7315234829) (lf 76969169551372) (lf 7315234829) (lf 7315234829)) (node (lf 65426780905495) (lf 108858899480598) (lf 65426780905495) (lf 65426780905495)) (lf 3309861) (lf 5829873772398985314328))) (node (node (node (lf 42334217707533) (lf 9371846792941266337816) (lf 42334217707533) (lf 42334217707533)) (node (lf 16510288055) (lf 78068681195534) (lf 16510288055) (lf 16510288055)) (node (lf 16712081577) (lf 945846087204519972) (lf 16712081577) (lf 16712081577)) (lf 3506545)) (node (node (lf 1252047977422454807) (lf 639585915219591176) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309023) (lf 9224480000436622770190) (lf 4228309023) (lf 4228309023)) (node (lf 9372063017957968363734) (lf 1098993765584617510) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 981874339434151964)) (node (node (lf 1351717) (lf 1125974681820905480) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504204) (lf 1098993765584617492) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 3293443) (lf 1098989367538335818) (lf 3293443) (lf 3293443)) (lf 900819991971561526)) (node (node (lf 7449468943) (lf 1125976880844029964) (lf 7449468943) (lf 7449468943)) (node (lf 5973286937) (lf 135247849947158) (lf 5973286937) (lf 5973286937)) (lf 3195187) (lf 7600770210677578252312)))) (node (node (node (node (lf 1335443) (lf 9150341748868272947224) (lf 1335443) (lf 1335443)) (node (lf 11879686289) (lf 76973062012940) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 909811792090546202) (lf 120410684874907) (lf 120410684874907)) (lf 3260743)) (node (node (lf 43433863667727) (lf 6715425577628246376478) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 7453223274187839537166) (lf 12416524441) (lf 12416524441)) (node (lf 69826572574767) (lf 9224263839749136498724) (lf 69826572574767) (lf 69826572574767)) (lf 3408255)) (node (node (lf 87421711769739) (lf 945830694041583624) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564849) (lf 1098962979258581012) (lf 1564849) (lf 1564849)) (node (lf 1702428837122097210) (lf 945866977925742642) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 819747502097350696)) (node (node (lf 161631833489447) (lf 9076707886164538376200) (lf 161631833489447) (lf 161631833489447)) (node (lf 1728595) (lf 90162503909398) (lf 1728595) (lf 1728595)) (lf 3490065) (lf 1135017068199903304))) (node (node (node (lf 22541666164741) (lf 7379508360984463310872) (lf 22541666164741) (lf 22541666164741)) (node (lf 64324987412517) (lf 7748542315054057996300) (lf 64324987412517) (lf 64324987412517)) (node (lf 2089179) (lf 7748524308352129875994) (lf 2089179) (lf 2089179)) (lf 3293523)) (node (node (lf 26939175854089) (lf 8043618185729653817398) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705688218) (lf 891790796242960398) (lf 137451705688218) (lf 137451705688218)) (node (lf 2007157) (lf 1098968476817408036) (lf 2007157) (lf 2007157)) (lf 963859940119330832)) (node (node (lf 1286173) (lf 1107960283042856968) (lf 1286173) (lf 1286173)) (node (lf 179226167328839) (lf 115454224154644) (lf 179226167328839) (lf 179226167328839)) (node (lf 114852675792889672121417788) (lf 135247849963570) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 963864889196724268)) (node (node (lf 12416524425) (lf 6051171644292049518604) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045589) (lf 134148203528214) (lf 64327672045589) (lf 64327672045589)) (lf 3293467) (lf 1135026963804553306))) (node (node (node (lf 900812294115631238) (lf 7527109335172172431384) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 31339772698647) (lf 78068681179150) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990891) (lf 1098962979259252762) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 46731190509573) (lf 1098968477689872420) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685058221) (lf 9002920913168100835342) (lf 12685058221) (lf 12685058221)) (node (lf 1135041812513849524) (lf 108859033698342) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1080953530968047640)) (node (node (lf 10551816850933027127310) (lf 738665113061720072) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 181425459003467) (lf 108859033698324) (lf 181425459003467) (lf 181425459003467)) (node (lf 140204511772862) (lf 1098987168515063878) (lf 140204511772862) (lf 140204511772862)) (lf 1144009973803499566)) (node (node (lf 846773498580074636) (lf 76973061865484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134471) (lf 945866977925742614) (lf 14430134471) (lf 14430134471)) (lf 3309863) (lf 6715317487938654404632))) (node (node (node (lf 9887797121271134789636) (lf 9150512885654113337368) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3825655849) (lf 78072573509646) (lf 3825655849) (lf 3825655849)) (node (lf 136355549855912) (lf 1107975676205776932) (lf 136355549855912) (lf 136355549855912)) (lf 3277175)) (node (node (lf 13745439023113) (lf 639585917232857096) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 108856348950548) (lf 8523341855) (lf 8523341855)) (node (lf 9372063017957162926262) (lf 134148204101670) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 774708756708950046)) (node (node (lf 29139809902597) (lf 74774038855688) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535523139655) (lf 137447141638164) (lf 44535523139655) (lf 44535523139655)) (node (lf 3416479) (lf 115456103776338) (lf 3416479) (lf 3416479)) (lf 963870386754863158)) (node (node (lf 11812593806) (lf 693631315676971020) (lf 11812593806) (lf 11812593806)) (node (lf 67626206978131) (lf 137447141654550) (lf 67626206978131) (lf 67626206978131)) (lf 3326259) (lf 8855148807692109463576)))) (node (node (node (node (lf 2483101701) (lf 7600833261072361553944) (lf 2483101701) (lf 2483101701)) (node (lf 16174686353) (lf 891789696731332620) (lf 16174686353) (lf 16174686353)) (node (lf 6241869909) (lf 1098962979258679322) (lf 6241869909) (lf 6241869909)) (lf 3490121)) (node (node (lf 96216999387271) (lf 7600878305864728363048) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094124083) (lf 9002749776382260445198) (lf 4094124083) (lf 4094124083)) (node (lf 13503584177088541343790) (lf 9002920925262728740900) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3539327)) (node (node (lf 120407060603027) (lf 1107960283042840584) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222612656) (lf 90163309215764) (lf 104466222612656) (lf 104466222612656)) (node (lf 140204713140443) (lf 1107996566926999602) (lf 140204713140443) (lf 140204713140443)) (lf 963862690173468712)) (node (node (lf 31338833174565) (lf 9002956938666584981512) (lf 31338833174565) (lf 31338833174565)) (node (lf 185823505580115) (lf 945846087204503574) (lf 185823505580115) (lf 185823505580115)) (lf 3293461) (lf 981897979403911246))) (node (node (node (lf 40133852274697) (lf 8043591147639215128600) (lf 40133852274697) (lf 40133852274697)) (node (lf 93091568025198314593222676) (lf 945832894810177548) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761439) (lf 9224263834251578359834) (lf 1761439) (lf 1761439)) (lf 3424597)) (node (node (lf 79724190736521) (lf 9298077849736501100602) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 78072707956750) (lf 4094124061) (lf 4094124061)) (node (lf 8389566549) (lf 9224480012531250675748) (lf 8389566549) (lf 8389566549)) (lf 734173610880778264)) (node (node (lf 85837127663781805736280076) (lf 693629112761401352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575462789254) (lf 135247849373716) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139105000128700) (lf 1126035154961088562) (lf 139105000128700) (lf 139105000128700)) (lf 1144008874291871788)) (node (node (lf 19998818348) (lf 639588120148426764) (lf 19998818348) (lf 19998818348)) (node (lf 16443416787) (lf 111055640870934) (lf 16443416787) (lf 16443416787)) (lf 3490077) (lf 1135043456478969976))) (node (node (node (lf 10403029131) (lf 9150422813661565763608) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 78072573493262) (lf 65424633258023) (lf 65424633258023)) (node (lf 958573) (lf 1107970178648227866) (lf 958573) (lf 958573)) (lf 3244399)) (node (node (lf 10182981046451145187332) (lf 630578716099051528) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16980091053) (lf 945833994456023054) (lf 16980091053) (lf 16980091053)) (node (lf 69827109511223) (lf 945866977925742630) (lf 69827109511223) (lf 69827109511223)) (lf 774708756574732316)) (node (node (lf 12819095707) (lf 74770146443272) (lf 12819095707) (lf 12819095707)) (node (lf 129207314800843) (lf 945866977925742612) (lf 129207314800843) (lf 129207314800843)) (node (lf 1056881) (lf 9224471024023693590598) (lf 1056881) (lf 1056881)) (lf 927840490224205876)) (node (node (lf 103365704188044) (lf 1125976880844013580) (lf 103365704188044) (lf 103365704188044)) (node (lf 135254360342726) (lf 1107996566926999574) (lf 135254360342726) (lf 135254360342726)) (lf 3522857) (lf 6198817661073102192664))) (node (node (node (lf 112710479126669) (lf 9150548914451132366872) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639449) (lf 6051225688587089690638) (lf 3825639449) (lf 3825639449)) (node (lf 16846250187) (lf 945846087204618276) (lf 16846250187) (lf 16846250187)) (lf 3539321)) (node (node (lf 12349284488) (lf 639585921125171208) (lf 12349284488) (lf 12349284488)) (node (lf 17114325179) (lf 7382155284) (lf 17114325179) (lf 17114325179)) (node (lf 113643749955258445950812216) (lf 135247849963558) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837759151492251678)) (node (node (lf 3020201989) (lf 1125974681821003784) (lf 3020201989) (lf 3020201989)) (node (lf 61028197556239) (lf 1126034055449444372) (lf 61028197556239) (lf 61028197556239)) (node (lf 3547567) (lf 135247849963628) (lf 3547567) (lf 3547567)) (lf 1135007172595253302)) (node (node (lf 3288719401) (lf 738667308058443788) (lf 3288719401) (lf 3288719401)) (node (lf 67626072694811) (lf 738675003834531866) (lf 67626072694811) (lf 67626072694811)) (lf 3359035) (lf 6346436649659320827928)))) (node (node (node (node (lf 9597689991) (lf 7379481339386699038744) (lf 9597689991) (lf 9597689991)) (node (lf 168229171789875) (lf 76973196328972) (lf 168229171789875) (lf 168229171789875)) (node (lf 6241820749) (lf 909811792090644506) (lf 6241820749) (lf 6241820749)) (lf 3260747)) (node (node (lf 113811198828687) (lf 8043600165833586163756) (lf 113811198828687) (lf 113811198828687)) (node (lf 8254873651) (lf 891790796242862094) (lf 8254873651) (lf 8254873651)) (node (lf 13577380161132188794928) (lf 945846089083928612) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 756694357259911184)) (node (node (lf 102815008776331) (lf 74769341005832) (lf 102815008776331) (lf 102815008776331)) (node (lf 1736904) (lf 90167201529876) (lf 1736904) (lf 1736904)) (node (lf 9372081034555501134042) (lf 1098993765584617522) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 1144006675268616232)) (node (node (lf 10920724719606218145800) (lf 1125974681821478920) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 981902380739747986) (lf 1107975676205760534) (lf 981902380739747986) (lf 981902380739747986)) (lf 3293463) (lf 963886879429279828))) (node (node (node (lf 9740205152083120300036) (lf 7600878297068635340824) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1098981675520925860) (lf 1107962482066817036) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1144034166482518174) (lf 9002920919765170602010) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3359067)) (node (node (lf 96766755176584) (lf 78073982926862) (lf 96766755176584) (lf 96766755176584)) (node (lf 8389107765) (lf 891790798793261070) (lf 8389107765) (lf 8389107765)) (node (lf 136905641320661) (lf 7248166950) (lf 136905641320661) (lf 136905641320661)) (lf 810737553325326360)) (node (node (lf 12617752730) (lf 693629116787933192) (lf 12617752730) (lf 12617752730)) (node (lf 1477229061658451976) (lf 115454224252948) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 69827243729007) (lf 9002920943954426413126) (lf 69827243729007) (lf 69827243729007)) (lf 900815593925050414)) (node (node (lf 3288703013) (lf 76967290503180) (lf 3288703013) (lf 3288703013)) (node (lf 48934106587159) (lf 134148203626518) (lf 48934106587159) (lf 48934106587159)) (lf 3440927) (lf 6420151563962208682000))) (node (node (node (lf 13624369291) (lf 7896107267041817853976) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 1125977980355641358) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892551) (lf 9224480007033692536858) (lf 1892551) (lf 1892551)) (lf 3342703)) (node (node (lf 47830836387863) (lf 7305541231908302716936) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 1125977980356362254) (lf 4228341807) (lf 4228341807)) (node (lf 1684415537855774774) (lf 1107996566926999590) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 837759151358033948)) (node (node (lf 270365) (lf 74774038757384) (lf 270365) (lf 270365)) (node (lf 1053962173263995018) (lf 1107996566926999572) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 3227907) (lf 9002956974950468698186) (lf 3227907) (lf 3227907)) (lf 1080962877555081268)) (node (node (lf 7449485359) (lf 76969169567756) (lf 7449485359) (lf 7449485359)) (node (lf 5973385289) (lf 1108000964973576214) (lf 5973385289) (lf 5973385289)) (lf 3309867) (lf 6715326495137909162008))) (node (node (node (lf 918820095555379338) (lf 6346391615862070296604) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639513) (lf 7453178238191565750286) (lf 8120639513) (lf 8120639513)) (node (lf 68727060930637) (lf 1107975676205875236) (lf 68727060930637) (lf 68727060930637)) (lf 3277179)) (node (node (lf 1269787) (lf 9224011622776840503304) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 738675003700232212) (lf 12819226783) (lf 12819226783)) (node (lf 16712130745) (lf 1126035154961088550) (lf 16712130745) (lf 16712130745)) (lf 963859941058854942)) (node (node (lf 810742502202319010) (lf 891787500392595464) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13893197967) (lf 84665750994966) (lf 13893197967) (lf 13893197967)) (lf 3293449) (lf 963872585778118714)) (node (node (lf 3288670225) (lf 738667311950757900) (lf 3288670225) (lf 3288670225)) (node (lf 12765696388745191309338) (lf 7748371185964799000602) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3408193) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 1335431) (lf 7895963151853741735960) (lf 1335431) (lf 1335431)) (node (lf 11879702673) (lf 76969169698828) (lf 11879702673) (lf 11879702673)) (node (lf 14698504347) (lf 9224110711864247484442) (lf 14698504347) (lf 14698504347)) (lf 3547567)) (node (node (lf 25840603766799) (lf 6420241643651337650206) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 738668406764765198) (lf 12416622761) (lf 12416622761)) (node (lf 68726792233005) (lf 891802893555384356) (lf 68726792233005) (lf 68726792233005)) (lf 3539325)) (node (node (lf 1270064576834273307) (lf 74770146295816) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 96718788214909369626001440) (lf 945840589646282772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69827377979451) (lf 1098987168514752562) (lf 69827377979451) (lf 69827377979451)) (lf 1144003926154002462)) (node (node (lf 1324087980348211239) (lf 909801898767892488) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436465169) (lf 84669777526806) (lf 5436465169) (lf 5436465169)) (lf 3244303) (lf 1144016570873266234))) (node (node (node (lf 13745036271621) (lf 9150368770466037219352) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538661834789) (lf 7748524300655548481548) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369885) (lf 1107970178647736346) (lf 8389369885) (lf 8389369885)) (lf 3195219)) (node (node (lf 1187857) (lf 7600878309163263246382) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 1098956382188912654) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846348531) (lf 1098968476817391652) (lf 16846348531) (lf 16846348531)) (lf 900809545336029200)) (node (node (lf 8043618172539944263818) (lf 74774038626312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1468220762757857351) (lf 3355754516) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 114852675792889672658419804) (lf 135247849947186) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 900814494413422636)) (node (node (lf 12416524453) (lf 9224479997138087886856) (lf 12416524453) (lf 12416524453)) (node (lf 51132995624981) (lf 115454224154646) (lf 51132995624981) (lf 51132995624981)) (lf 3522841) (lf 1117010366271782998))) (node (node (node (lf 110512261243017) (lf 9297978751853001097240) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772796967) (lf 693632409685622798) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 9076743924857162055706) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 29138736029701) (lf 135248588226582) (lf 29138736029701) (lf 29138736029701)) (node (lf 12685107373) (lf 7748542316153569624078) (lf 12685107373) (lf 12685107373)) (node (lf 1135043461982863572) (lf 909835981346619430) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 954852741401444376)) (node (node (lf 34636696838159) (lf 7453223270889304653832) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663051) (lf 909835981346619412) (lf 1663051) (lf 1663051)) (node (lf 140204578889919) (lf 9076743949046417866822) (lf 140204578889919) (lf 140204578889919)) (lf 1080959579020197934)) (node (node (lf 90673421238059478307602444) (lf 891789696731086860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12618104419557713788998) (lf 108859033698326) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211559) (lf 6198808653873847435288))) (node (node (node (lf 42334217805837) (lf 7822347312344609701912) (lf 42334217805837) (lf 42334217805837)) (node (lf 16510337207) (lf 891790796242731022) (lf 16510337207) (lf 16510337207)) (node (lf 16174882985) (lf 90167201546276) (lf 16174882985) (lf 16174882985)) (lf 3539313)) (node (node (lf 1252047979033067543) (lf 639585915353808904) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 90162369576980) (lf 8523341879) (lf 8523341879)) (node (lf 9372063017957968363702) (lf 1108000964973576230) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1134996726765027356)) (node (node (lf 29140078370853) (lf 891787497708077064) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 7382859796) (lf 13758980237) (lf 13758980237)) (node (lf 3318163) (lf 1107996566927294538) (lf 3318163) (lf 3318163)) (lf 918834390481076278)) (node (node (lf 61026049777679) (lf 6051225687487578062860) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120901657) (lf 137447141638166) (lf 8120901657) (lf 8120901657)) (lf 3227955) (lf 7822131139562495524888)))) (node (node (node (node (lf 89070240874630) (lf 9297915701458217795608) (lf 89070240874630) (lf 89070240874630)) (node (lf 16174686381) (lf 1098955282677284876) (lf 16174686381) (lf 16174686381)) (node (lf 138003407855771) (lf 945840589646381082) (lf 138003407855771) (lf 138003407855771)) (lf 3293511)) (node (node (lf 1215997190170869775) (lf 7896017198347805163550) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622825) (lf 7748371179367729233934) (lf 16711622825) (lf 16711622825)) (node (lf 62129856700463) (lf 7748542328248197529636) (lf 62129856700463) (lf 62129856700463)) (lf 3441023)) (node (node (lf 102815008792731) (lf 74774038609928) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548473) (lf 1107970178647539732) (lf 1548473) (lf 1548473)) (node (lf 1702429936633724986) (lf 111057922768946) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 837761900606865448)) (node (node (lf 161631833538599) (lf 9224281838754483224584) (lf 161631833538599) (lf 161631833538599)) (node (lf 50033618231379) (lf 90163309215766) (lf 50033618231379) (lf 50033618231379)) (lf 3178773) (lf 1144024267454660680))) (node (node (node (lf 40133852209157) (lf 7527082313574408159256) (lf 40133852209157) (lf 40133852209157)) (node (lf 64324987412501) (lf 909804097925365772) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794207) (lf 891797395863027738) (lf 1794207) (lf 1794207)) (lf 3342675)) (node (node (lf 44531361898505) (lf 9297996782744185028662) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 909805195020877838) (lf 1548349) (lf 1548349)) (node (lf 68727597867093) (lf 1107975676206366756) (lf 68727597867093) (lf 68727597867093)) (lf 1080953530431176720)) (node (node (lf 15944730714125) (lf 1125974681820774408) (lf 15944730714125) (lf 15944730714125)) (node (lf 113812943986823) (lf 7248068628) (lf 113812943986823) (lf 113812943986823)) (node (lf 114852675792886373586534460) (lf 137447141654578) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 981879287706239020)) (node (node (lf 828759099802157192) (lf 639588115450806284) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12544200349672429731860) (lf 135247849373718) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3375389) (lf 1144034163059310682))) (node (node (node (lf 900812294652502150) (lf 7600896311467144855576) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 65424767508519) (lf 891790796242714638) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925283) (lf 1107970178648211482) (lf 1925283) (lf 1925283)) (lf 3539297)) (node (node (lf 46732801187861) (lf 1107975676944629796) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 9076707889463073259534) (lf 12685058205) (lf 12685058205)) (node (lf 1135043461982617780) (lf 1098987168514752550) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 1116982327987077144)) (node (node (lf 10551816850933027094542) (lf 9002749773083725561864) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 181425459019851) (lf 1098987168514752532) (lf 181425459019851) (lf 181425459019851)) (node (lf 1056895) (lf 1126008766681940038) (lf 1056895) (lf 1056895)) (lf 819754099167117364)) (node (node (lf 103365905588388) (lf 76973196083212) (lf 103365905588388) (lf 103365905588388)) (node (lf 16577650899) (lf 111057922768918) (lf 16577650899) (lf 16577650899)) (lf 3326247) (lf 6862891440528599253016))) (node (node (node (lf 112710479093899) (lf 9371873814539030609944) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655833) (lf 78072707727374) (lf 3825655833) (lf 3825655833)) (node (lf 131956832010408) (lf 1125990074983694372) (lf 131956832010408) (lf 131956832010408)) (lf 3309943)) (node (node (lf 84628054252200188107210772) (lf 7305550239107557474312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 111055640641556) (lf 12819325111) (lf 12819325111)) (node (lf 9372058511608756486326) (lf 135247849947174) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 783715955963707422)) (node (node (lf 3557105701) (lf 74774173073416) (lf 3557105701) (lf 3557105701)) (node (lf 61028331806795) (lf 134148204118036) (lf 61028331806795) (lf 61028331806795)) (node (lf 3449251) (lf 1108000964973789266) (lf 3449251) (lf 3449251)) (lf 981884785264377910)) (node (node (lf 104465417232526) (lf 9076491715581447454732) (lf 104465417232526) (lf 104465417232526)) (node (lf 51133398212635) (lf 1108019656671526934) (lf 51133398212635) (lf 51133398212635)) (lf 3391797) (lf 9150296712871999160344)))) (node (node (node (node (lf 1409392645) (lf 6641611576436974796824) (lf 1409392645) (lf 1409392645)) (node (lf 32439284441139) (lf 909804095509250060) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869901) (lf 1107970178647638042) (lf 6241869901) (lf 6241869901)) (lf 3162443)) (node (node (lf 96217938927759) (lf 9371729710346070769708) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124059) (lf 9076536752677232869390) (lf 4094124059) (lf 4094124059)) (node (lf 1648386740299874350) (lf 9076707901557701165092) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 734170311808974864)) (node (node (lf 102814874558603) (lf 1125974681820758024) (lf 102814874558603) (lf 102814874558603)) (node (lf 14295867593) (lf 891802890870751252) (lf 14295867593) (lf 14295867593)) (node (lf 140204713140411) (lf 1126010965704917042) (lf 140204713140411) (lf 140204713140411)) (lf 981877088682983464)) (node (node (lf 22542605918217) (lf 9224317867551502254088) (lf 22542605918217) (lf 22542605918217)) (node (lf 185823505596499) (lf 90167201529878) (lf 185823505596499) (lf 185823505596499)) (lf 3162391) (lf 1080977171206242382))) (node (node (node (lf 40134926016521) (lf 9150395792063801491480) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702591025317) (lf 945832894944395276) (lf 134702591025317) (lf 134702591025317)) (node (lf 2089167) (lf 7748542322750639390746) (lf 2089167) (lf 2089167)) (lf 3359063)) (node (node (lf 97316511015049) (lf 8043735281518988918842) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107771) (lf 1098956382189010958) (lf 8389107771) (lf 8389107771)) (node (lf 8389566517) (lf 108856349179942) (lf 8389566517) (lf 8389566517)) (lf 756694357796782104)) (node (node (lf 85837127663781805736230924) (lf 7305604282303086018568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575865442438) (lf 137447141064724) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980590780) (lf 7748542346939895201862) (lf 16980590780) (lf 16980590780)) (lf 810743601377476654)) (node (node (lf 19998916652) (lf 639588120282644492) (lf 19998916652) (lf 19998916652)) (node (lf 16376307922) (lf 115454224252950) (lf 16376307922) (lf 16376307922)) (lf 3522845) (lf 1144050655733727352))) (node (node (node (lf 13624254603) (lf 9297996766251510611992) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258007) (lf 78072707710990) (lf 65424633258007) (lf 65424633258007)) (node (lf 892965) (lf 1125984577426145306) (lf 892965) (lf 892965)) (lf 3260783)) (node (node (lf 10182981059645284720644) (lf 6051162634893771505672) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16980091037) (lf 9224317870850037137422) (lf 16980091037) (lf 16980091037)) (node (lf 66528440148023) (lf 111057922768934) (lf 66528440148023) (lf 66528440148023)) (lf 783715955829489692)) (node (node (lf 12819095695) (lf 891787497707978760) (lf 12819095695) (lf 12819095695)) (node (lf 1053962173398221003) (lf 111057922768916) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 3162371) (lf 9224480031222948347974) (lf 3162371) (lf 3162371)) (lf 954862087988478004)) (node (node (lf 1433647) (lf 693631310174011404) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 1126010965704917014) (lf 5973401685) (lf 5973401685)) (lf 3195179) (lf 6346391613663047041048))) (node (node (node (lf 112711552868493) (lf 9371909843336049639448) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 693632410490978318) (lf 8120639541) (lf 8120639541)) (node (lf 16779141322) (lf 90167201644580) (lf 16779141322) (lf 16779141322)) (lf 3187075)) (node (node (lf 1253512) (lf 639585921259388936) (lf 1253512) (lf 1253512)) (node (lf 12819292335) (lf 134148203397140) (lf 12819292335) (lf 12819292335)) (node (lf 13872528070710259286072) (lf 137447141654566) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 900809546275553310)) (node (node (lf 3557072901) (lf 7453376393276635529224) (lf 3557072901) (lf 3557072901)) (node (lf 61028197523471) (lf 1126035154961088532) (lf 61028197523471) (lf 61028197523471)) (node (lf 3383707) (lf 1126034055449444460) (lf 3383707) (lf 3383707)) (lf 1144014371850010678)) (node (node (lf 7583703087) (lf 7305649320498383061004) (lf 7583703087) (lf 7583703087)) (node (lf 67626072629275) (lf 738675004639838234) (lf 67626072629275) (lf 67626072629275)) (lf 3506491) (lf 6420223625954293252120)))) (node (node (node (node (lf 13355786375) (lf 7600842268271616311320) (lf 13355786375) (lf 13355786375)) (node (lf 168229171806259) (lf 1098955282677383180) (lf 168229171806259) (lf 168229171806259)) (node (lf 8389369941) (lf 945840589646479386) (lf 8389369941) (lf 8389369941)) (lf 3293515)) (node (node (lf 6420178585566483398790) (lf 9371765739143089799212) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 67623924949019) (lf 909805195020779534) (lf 67623924949019) (lf 67623924949019)) (node (lf 1974448) (lf 9002956954059747770404) (lf 1974448) (lf 1974448)) (lf 774708755769425936)) (node (node (lf 120409073901723) (lf 74770146312200) (lf 120409073901723) (lf 120409073901723)) (node (lf 1736908) (lf 90167335747604) (lf 1736908) (lf 1736908)) (node (lf 9372081034555501134010) (lf 1108000964973576242) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 783720904101576748)) (node (node (lf 10920724719606218129416) (lf 1098953083654619144) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1089988771796639890) (lf 1125990074983677974) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3326231) (lf 981901277938794580))) (node (node (node (lf 9740205152083657170948) (lf 7822239225953552613400) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134153036562613) (lf 1125976880844734476) (lf 134153036562613) (lf 134153036562613)) (node (lf 761945) (lf 9076707896060143026202) (lf 761945) (lf 761945)) (lf 3391835)) (node (node (lf 14161240211) (lf 84671052595220) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 891790798927478798) (lf 4094009373) (lf 4094009373)) (node (lf 139104933028053) (lf 7382384678) (lf 139104933028053) (lf 139104933028053)) (lf 819744752580083736)) (node (node (lf 103364630364300) (lf 9224065665972369047560) (lf 103364630364300) (lf 103364630364300)) (node (lf 1646791) (lf 7248166932) (lf 1646791) (lf 1646791)) (node (lf 14093889002893577470014) (lf 9076707920249398837318) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 918829992434565166)) (node (node (lf 4094009381) (lf 693631310173995020) (lf 4094009381) (lf 4094009381)) (node (lf 65426781003847) (lf 135247849472022) (lf 65426781003847) (lf 65426781003847)) (lf 3473695) (lf 7600743184681767469072))) (node (node (node (lf 1155085) (lf 8043681219631762702360) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 693632409685639182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781959) (lf 90163309232164) (lf 16577781959) (lf 16577781959)) (lf 3441009)) (node (node (lf 47832447000599) (lf 630578721870413832) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 1098956382189502478) (lf 4228341791) (lf 4228341791)) (node (lf 140204444672215) (lf 1126010965704917030) (lf 140204444672215) (lf 140204444672215)) (lf 918823944650850332)) (node (node (lf 270361) (lf 74774172975112) (lf 270361) (lf 270361)) (node (lf 1053962173398212746) (lf 1126010965704917012) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 3252619) (lf 9076743951245441122378) (lf 3252619) (lf 3252619)) (lf 1135006073083625524)) (node (node (lf 4228243495) (lf 76973061881868) (lf 4228243495) (lf 4228243495)) (node (lf 8120901717) (lf 1126015363751493654) (lf 8120901717) (lf 8120901717)) (lf 3326251) (lf 6862900447727854010392))) (node (node (node (lf 918828891648401546) (lf 6862963500321660567580) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639157) (lf 7748326143371455447054) (lf 12416639157) (lf 12416639157)) (node (lf 68727060930605) (lf 1125990074983792676) (lf 68727060930605) (lf 68727060930605)) (lf 3375485)) (node (node (lf 32437673631771) (lf 74768267247624) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 84664945688596) (lf 17114325167) (lf 17114325167)) (node (lf 16712114361) (lf 909835981346619442) (lf 16712114361) (lf 16712114361)) (lf 981874339568369694)) (node (node (lf 94569275629730) (lf 9002902895471056437256) (lf 94569275629730) (lf 94569275629730)) (node (lf 13893165199) (lf 891797393312530454) (lf 13893165199) (lf 13893165199)) (lf 3178765) (lf 981886984287633466)) (node (node (lf 7583703081) (lf 738667312084975628) (lf 7583703081) (lf 7583703081)) (node (lf 14698569931) (lf 738675008532152346) (lf 14698569931) (lf 14698569931)) (lf 3440961) (lf 7379454317788934766616))))))
set_option maxRecDepth 524288 in
private def p28108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106c09883d91ca10b7600a80110026029c722808502b2047405780ad0052009c01583651cb610ec21c842f02860584094800b00aa017471788b9139206ec1058315055e0b541b4882f03d238e472f8131048a16c4071856d0b3217f42ad85d7036a06dc04582dd10da09dc1834e5f82c238f471f8e3904d608cc173863710ad20be41a8831069220ba72dc43b086a10bc0b08e5b0ff21f1c4088809100e0aec098854f083616bc2d883af0aee15b4402863d0c8e0ef41fd85030a1614143fe880f0596397625f85349cb7021421d815902c2029c08e846910ca098472cc54f105b20ec41682331095047608e8e539ca6395e1058e55858e0c52729c07b1c5e058c4e04dc39b86166227bc4f70ce315bc3384e51888a16c43418646875f10541d743c78ae604c21b2c027010a03f40a283c706ca0c2c18781591c8a04f43e242db862e01fa119c2db0465391601280f68fe301e409f43af87ae0e3c22283af0c8e18ce34186328fc70bc43ef82d905ee0bfc3ee87f30c47153c11945e199160f046504365828a009c01280fd078e03d472287c506ca0b3c09e44cf8582071a211c32f00450d9601280150022004c05780ad0052009c01580fd028a0f1c07a8e450fc21f5435a87c50fb604f415782d305ae1f5c3f881c70fc60c5c3f384b903062c8423484ce838f108c24381c706ca178432686229c9f09ac26c8e4d860e150c725c5fb1c931a2c3444e478cf21662722c025004e03f41e380f5010a056417e8309087204f471c4e43903a022c42d4e4189aa136443a4e3599460fcc64c406f9c2201bc18f4233856209ac10b83071c6a08ca71fc829011621ba71ec819011620f2708c163067e384271dc817011620c271cc7c901161f4a71bc235060e38d62f786830bf9119e13b8636878f119c1e380130022270a719c9c1001a060a718c4690fdd38be0c189c09c4f0aec7134e2d88d2131a715c4a708a5389e10b82db0b6716cc119446788ce0f1c009801516253886184830d039d214e166884d84160c52233c3c7028a03f40158027005202b4057808500260094426846706160c3c7104467828a0214713885305b203d40a281611c561f5c3ea87e10fbe0afc17782f10fba387407a8b270492079423385f10fd9389e07e885302b2058c71380f50fbe0b140c14e2b85e60bf421c80fb1c53213c045881a909b0f1c0a280fd004e00a40428013039621341858e21854e05644298885910a0a343ef484d8392072c0a2802700520094426817b062a03d43ea82f3085e1ff40818808909b004c71083c7028a2134429c29b164d21360e580fd004e02b40b08085002600440128e2705b203d4714884d0fbe1f8c3ed82ef05ea109415d87dd0fe604dc135854f0ae716d418385730c052136179842f087221344298349109d38a60dd8361002636941ba8b309c4f0a9c0ac80f50fbd389607d880e9c47330422a8cbc9c430f1c0098e2100ae2caa710c3c7025a029c03e83671c3f004c5954e1d81f61f6270dccb31c3311546554ddf9bbe166270bc5ab1c2b19642ed4e1386c20d32648c455192136961a58da5036d16162c286790c313846011800e9c1f377c2e34e0d869a382e6ee86289c13024c701860a9bc70f046f1832a9c0f0b0c31b4e0581261724701c66b0b0d365e23a835e877b0ef422248c3865219ee304855b0c320d2a331c3d10745150e2a785428c6f15442138307026e17f4300c6830b6117c62aa849b0b370c1c33086630c01158e335867a88830cfc198443f9b4a0d321e3c3c7005210860f08d9703690f1e0148027028a07847008259049a094c05681610026004415f83c7026e16c42b685fd060e004c46143c7828a009c01481e11c02094c12e824d04b2158c07282bf002600440b080ad037604b4053841b084a062c2e385c90ab6157c30c86270b0e0d3404983c706ee166c50e43c78836110418385fb0aee18dc210843f072a0f1a2cdc07b00ae2cea2b1c1e10052166c2b185cb031516ce2f785f10ada15bc2fe85b3060e110409b4e01830e038c6ffc5cb1bfb19642cd4deb9bd60ca2307c6430c1d37ee0f081b88b53005c6ea80011b5616a26fcc611037215ae2b585de9bef17742b2c0010ace15926fac34f1b4a06e26f9c56b0b9d37c62e7832d1bdf15ac3084ded8cf216126decdbd031d36ee12a8dbb1bb537ae30786430b9937a61d2831e9bcf37841964de5865a378e1cb8de18c12377e33c86269bbb19ac30d4ddb84aa087a6ecc33f0669375e1b3831e8b1f19dc2c74dd5825e041a6e9c21d1b8e0e52316c6430c59374632c862a9b9f0cfc2354dcd832206326e5c1e3036937261cb821f1b8f18b432185ea9b8b079c0c74dc38cf217926e0c12f002e03626dfc18d1b7b171c2ad85e5043d36d61298db49b77063c6dccd850bc936d66da82189b6f086c6dac5e50ab6171c0c64db3845a08722bfc6770afd36c632c85e89b5f0d346d6c0010c3636ae335855c9b5302d400e8053014536860298da09b4f368c1a74da58bba368e321861e9b4300840074d9f86e236761a78d9b865a363430c4d9980a602d40514d978bae156c2e3818a9b2b04bc0364d9380a600740074d9180a6003a6c7c5dd0371363633c86088bb319ac2ec4d8b83c636046c4c18f1b0f175c6c2c6790b8d360e1b8832c9b03078c0dc4d7f83c6063a6bec371069d) (q (ReplayFast.packedGroup 6 0xbdc233432780e200241b280a70026004400a8327056b2bf415a89be873b1f94043881e864f157c038800d00120ef408583650056009c01480ad014e004c0088015026606ec4df88bf00fa0d841b38b05064e13b41b5834b086e18642ef855b048a2bfc2e381e1030d0c9e01380ad02c2004c00a81d7036a17742b3861f06960b7604487e30fb509262fe830682632bf42bb89be80e30ef408583650056009c05681610026004400a855f05b20c2403887e1010e2074041c2ff05e20bdc124846680e30d9401580a70026004400a807115fa26fc0bd807b0106015c1b08317160a04c41b5834b085610c430c839d0ab62c1c30482dd067e2c0a16ec3c1064d04c61b28013002201c400a8afd004a157c1de810b004e00a4056813103ae0bdc5808aff057f094c7008089107904c60bd88bf05b2058471c82dd0f8e0afc1778131102a38f2038c071004a02140098365002a2bf47088011137e015c042833f0701177e1b5801306060a4c19f81b7160616662ef8def065101c601283650026005457e855f061a17d400889bf030602142cc831f00e238422ccc0150022004c0568027077a157c3238365014e26fc57e8025061a17d40c181bb117e0c5c03e8057160a13b40eb82f105ee06d42eb85dd1602156c2b385990c3e0d9400988bf004e02b40b080150d120ee421480e501ce20bc0448233109d1a2600983650216009c234843d09d20fa4587834f04ae02243ee45b181c220f2276c2d902c238e471d82bb026216c42b685fd060e09dc276464785fe0bec17a811c8abf0ef4085802b004e02142af87e1010e207430dc20503dd157e1de810b06ca009c05380130022005401286470d120dac4df885300f6020c02b8361160a0d2c30d855f0bce10dc218880e903307840c5480f84422c04234821b048a095c2748b0e8fa31f7404388188d13191c04288530fa2081457f81e10d111f4618a81e9058a1f1e16e8e2903621a2670e8089103d191e57e89bf02c6060c105857783960c521dec02501e90ad60bd807a826701ec0c189e682170d940158027005202b40578161010a004c00880151c8a042c134830b02b210bc21a8439087604cc08782b50ffe204440488070ffa153c170850b077a0a1413f880d0ff2134c158841b8a7e105e7258306877b20442a78807075e201428582e10ff61364119853f0ff21a241458577101a19141ec8317088a105c40042b586260c2c042828705020a3c3e581e902c238ec71e82331c5104ce21d8435085e0c3c0b082b50f8e204440488070a9e106c1d78133100a16bc2d885770ada18f43238445077a0f641fd880d0a06141472e880e856b021421d843904d20a1c140828f0f960ad42d9c3130ae70c2c0f442b582c238fc71c8e3b1c7a0aec17385730b65042e15a810b0612055409e406f80de30122fac163035d0c0659189d302f601fa15ac10b05fa39140138029056a1fdc045843910050ad60858e4506ca00ac01380ad0026004421c830105fa0be417982d9106d09263e88865109620ec2a782b5026216bc2d885770ada17d42fe830704e2092443082a30a06141c43184c10a69215612b8840906f058471e8e431c7e38a471c854f056a04c440ac5b10ada17f4183827109db11a4436808b104d119e72c8864865f0cbc007411d82c238f47148e391c7604361358e26821739140158027005202b40578161014e02140098011002a00940ac842f086a10e421d811d021604340878467059e0c5427687ff1022202440388030a9e0ebc04588050fee080c16d814089db0b3c18a82cf102913a6274844909d920560d1823a8f9f094c59a446782c2119c3fc88110ffa153c11982610ff5119e40a816108ce0984416446782c2021423382051c7638a411987ce88cf0c5409c8e111381047621d8435085e39141b28027005202bc0b080130022047423387c710222024403854f08360ebc09988050b5e16c42bb856d0c7a191c22283bd07b20fec40685030a16141426187fd101e0b1429a446788763914015802708ce20562a787cb08d22192233c8150022004c056802706ca391408e80a7010a0564429884d087610e421a814308ce091407185990ab6179411080130022086c4e2446790a6058441b82051c7e38e416e8e3d057e04c42d785b10aee15b434485fd08cd20de4298315055e029c4268085138a07a42b9c1611c7e38e471e813105ce09242b948158022004c056802700560d94722811d102a029c042815910a6213421d8439086a10bc0a1802902c220dc12284691c86075c70089c2909b015403d483788d221743e8885f10ca212c41d84d908360b8428581330a7e39242d74815887610e421a8161058a0c5410582051c8638fc71c846905ba0afc09885af0b6215dc2b686890bfa119c3e7c2611c791f3625384e488cf0b9c7208543060e0794138882685bb204c0458814823b10ec21a842f1c8a0d940158027005202b405781610026004400a8e5b0f9604743fc87c7101a202440382bb1ca104760138e45010a10ec00a8011002602bc056802900560d9472d87cb086a10bc0ac8161014e047416e826108cd1f2e2a7855310f518de14e821e88cf20d442682af0f960b5431b8233109221143e6884705c2119a31bc7cf10aa20e442c885704ee0b9c31b4835801201ec71947cb906a1f2c41988371ca3) (ReplayFast.packedGroup 6 0x452057c2dd015d044e08b8113001d0456187813c815f0a0407b810d0fa20e74057808701c210c441140af81ee0a043e8828f050e05843f087db0fde154c1198885021a0e7414087d1051e021421884370fd21fcc26c84ec80df01c408583650056009c01480ad015e0584053801300220054012806f01ea1f543ff808701121fdc401811505c60474167813d028210c402a880701c21fec17b831504060b6a08ac7ff05c6045408ec805085610c440483af100d04563ff86b70862201c07087fb05ee045418a820302fa2bf418b81410233015403f41158ffe0abc16982d70fea38940e38317100101be038810b0056009c05681610026005401280f500de1f840438089103a216c08a82cf040a0c5417b883b01c210c442e4115840a119c18a82c905ae218c2a88127105901be01280150022004c0578027021601c407a836503de01bc044814702c2029c08c8205059e0c5417f82f105ee11a408e843110de213c41e886d09aa08d443383df022a10a4435411d859e081418a82ff05e20bdc23487cb057e10ac11a811d108221d443b885110e221cc1ef8e4102290476070883f075e210a08cc08702c2029c0988431104608d4410842b104a0ebc2a98469104d01be0b080a7010a0f1c09387dd040a0b3c18a82d905fe0bc43f987df00de11a43f784d5046a1f9c1ef811508521faa08ac54f082a142c222855b0a7d01be1678205062a0bfc3f9854f024e1f743f484d908d213a418087e7075e1fac08a806f02320472037c2cf00de04fa2adce490c890c06167813d0282015418b8300878f058405383c702610456167811502790f1e21887e908d21fbc2a982350fce0ebc21587ea846b0b3c09e814100aa08ec0bd82da83df009400a8013015a009c085807101ea05840f78147011208d41e342bf90d2049c2d84235840a157c2ad84690862049c11a884110ea154c119885105920afa11ac0e1108a08d418a82ff05e2212441c84d3083610ac421423584ee154c15782d7060e211c2fe84b10ada17bc11a455b840a049c41e856708d221b42a982330ab6213a2b3c2ff05e221bc311884e8abf20c4218883301c2049c41543c7810e04c440b8087028e058423488270862208c07087d107b209dc2a9842b086e209441484d30836206c1e3820b10260ae427bc30709ee17fa20dc2770aa6106a0f7c025002a004c0568027021601c407a81610fb607bc10287e304c21f7471880710216009c0568161002600542a982330fbe156e164831483df058404281311c3a1f6c21887e90ab611a40f787ee8ab710c43f487db0fba11a43f7855309ae08cc3ef84ed859204f40898117086e13a47088b2283df09dc2a9842b086e1fac3f984d305d607bc1e387df08370ac4285841a878f0b241dec2ef062907be17582770aa6082c10987d70fda0ae42468e4c824f0bdc130407180e20c4c185810b004e00a40428025024e03dc3ea808703de1fda171c5530aaa2034231880a824f01c4189830b04d2042c1b28027015a02140098011050e0a04146828f03d2049a16ec0850b65049e0b087d105ba021c17187c50fb6049c3f742dd8fb21f2440b8827028e049e15d8553078d043604580890fb101c6038810b06ca009c01480a7010a004c0088015004a03ec3ea86b7010e02243fb8803021a049c4e0818102fe10ac1668203024a0afe1788314824f0054009802501f61f54401810d057e0bc409342bf909a0ad610181ee8267128c229410d8d6e2bf40c0817f04060b3418a82f70ff6038421888068107080c0e9407182160d940158027015a05840428013002200541de80710fc2021c0a3881d0c360c24041407180e20ef40858027014e004c008810d056a0b7415f842b024a0bc409942bf821a029c03882b505ba0ef40098011004a009c085813105ee075c01482bf13890c9e304832a85bb0c24426817b04750ad6012802702160ef415a813103ae04340088013014e01c4429884d0052271413082bf857e270a098c13107390ad6086822100e2042c01480a70026004415a820b109a10ac4e18125052636d44e242b5862a0b14093c42b024b049c0048124823b081470881ae821b01c41de810b004e02b40b080130022005408e8009056a0b7417882f7024e0c9c044842b02190b7615a80150022004c053811d106a021416e410d8fa620c4427810d10790c9e3e287dd0fbe04343ed42dd841607a215ac025002a004400980a7077a01c408e88350012042c0138131073a0b74193813305690c9e0858071077a04740048025004e04c41ce82b5014e0474004807d021601c41de8025002a00440098835004e04c41ce82dd03760a4c17782f50fa20d9c03e8361002610c423484e91b4a2d7412b8b3a85bb082c72a82b58856049a098c08b0112387208ec3bd00e2042c1b28027015a05840098011002a009408e830d0bea04c40eb82f1024a04841f4805500ba38bc4e481bb036a17742b3861f05ba0d3a098c13100aa22e4276813308560492099c2ef138a1f4412989c28263048c09082f5085613b42a78e3e823b0ef4038810b004e02b404280130022005430d813100160154717820b062a0b1c092842b04c20472098c0a71ca60482038c3bd02160d940158027015a05840538013002200540388009064e1f84043881d056a08140068009026604c4233c2ff05e2))) (q (q (ReplayFast.packedGroup 6 0xb400e8de4805b115c45c8c87077e21d46e18817180200b44238a9300b2228c0e289ff063a0e9458f81530726189c3178d8d0ad20cb4009836b0ff225326e1c3bf005a177431688689147016464383bf036a075c5cc825d063a0e941c986271b1a391c451832c805b0efc19c83450656253430686111b1a37f46f98b9904ba039c0c6802d0ab122e622b88b908ba370c00f8de59732253412e883b163d22e622b83c3173119ae6f2845718d222e43358c611bdf0dc46c1860b10d7377443a834a8cd700845438375067e19ac4354deb83ca06d26f2c45718d23764630884586e20efc43a8844906b183418f8dd11069376622e8dc3867e36ac6dac431066536ae22e8dd8864b0dc41924d9b802a1592530c02114c12c1e12e818e917f11545cd48b987862e323f9c7f306990c1e2e08306914703a4442c36b0286029243dc60f0c5a216c195487784aa2e3a324c3f30c92189c3148d8d1bba0cac339834c90eb0d84421487384aa0cac2e3860d1b623744336821b0726137426d82730a820f7c438c4f90ce21a3a437cda310db19ac1a5486b869618746e88869906a0c72433c1e1031d208e278882290cb1154635486388de11ac430c28f0a01217e22b8c6090bb073c39a485b8726216619c83a50639215e00b856490a70fa41a6485183c206d2427c361109b0d2418f83a50721212e16885388ffb18b46d183f30ff921260c8817e908f0dcc422cd9b0695210e18d831f06720e9441fc32b107b37841c9483b81da004c41cc0e71bfa158241bc5650bd6086a41ac3a5072520c62b4882f8c420d2a416c0130ad120a610d80cb0725209e0098564904b0e4c064c5650192039a411c39304360e9411084ca90430efc1e18b9090370d3c7058648902f0fcc7068648902b160c2ee481385aa14e2408c3a9045e0eba407c191009d20361b58332901702a4008855d0b0201aa404c29b1009201e14d87e1843a06dc345c2210376060a341c3250cf30d2c339c3390cd70d8418d465980260c9e19385588c9f0344064864d8436370c073464b86c60d2a324c3f3072d190e1b9832c8c070b6c30144e985ce393a1cec15b09d1049e1408126821b04341ce461582ba381a303c05d0fc117560af85d48a5b154429644f98aa613e2279c55309e504d60ae8134826f057409b453f8a9e14fa2a0c54f0a8113d62a984f48a53154429440b182c202c2079c15f01e503be0af80ee81e3057c078452b8aa214aa297c5510a5d149e2a885268b6f181c2db45f98c9a18522e0c64d0b8115a62fc85688bdb17e42f6459f8bf2167a2d6c6430b591676321859c8b2b190c2ca45838c86160a2bec6430af918e633986388c2719cc30945f38ce617ca31fc6830c7d18f6345863c8b5719642d545938cb2164a2c0c66b0b0115ee33c857a888b193c22246038c9611122abc64908890c1e30183068003155c00045698ad200022acc5590001052e0ad814a829b056c0a6414982b60522059c1610165053e0ad814e846b155411a402b850e00aa0bfc16302fd060e0b181828fe30b4c3f845ff833a0c1c2ff85d18ce61742402c21f0bd206da401c4571ab117ee2fd83068c0b0c1c30386049003087c0dc85e99c2a17a23ffc053016a01fa3fec34d072a1fee1b08de88ff302d405047f5816a027a3f9ce0b072d07c61df83f11bc907b60f6830d03e11fbe25284528fdb12ac22945618ac200023f5c0a901211fa66c685e48fcf0fd41ca47e5848a0ee433445898c8616223f1c3c5065915762ae80008fc310341af47df865a136c306866d8cb219b233ec6590cf91f761968d8d0bad1f6607380c704351f5e6f5818e8fab36b41a747d387ee0d3a3e8c53d0cab19ac32a84968f97063c3e4c5650b991f1e00081b90bb215723e2c3c10d091a261e28685865a182600086090cf21562193c679064d1a0629e84968cef112c00746538cf2194a334cdf1031d198608088a2887f10fc0db4647828a161e04980011b56161a322c20d017118d6249834b1b46196a315c255053a063c311cd870365187e10a80ba8bfb0b5c29b449b8aaa126a2f7c4c50a69177e10681d28a5b0b0c2964443888603742ea814b0b87119c2d0455b888a156c0a744e982960fec27485c28bab0f6c06e80ee8b9f08b41188b388343015c1ac40b7803a02dc0d0804c8b8f044c0c645b9817e159a2c6c6650c9a16322dac4a10b63116c22945a78c9a16d22d2c341009d166e22e84528b170c5c26345758aea170a24ec59b093915e61a0804c821711740854571854206da2b7c33f063915b6342856f0c6a0eca2b3c055001d157e33985a4805300a4183455b88ce1912276c5710b1513a62ba864088cf1a2c2dc442389ba106e2f283c78cf219a21d7c3931b8e086a1b2c5cb060336c410d42e3835206060b1818085bb0d1418d42db8ae2198215fc5750ba908d6100838b093908ce341868083df15d42d341c780b204aa0bec2a90255051e1cb8131800218ac32c8560823b176431441178cee15e208ac3390635044e2e78def0655042e19f8332815f0a6c056c2531b7901c605f8059001d01be1f883948057082c0bd81ae805319c42ff40278056009c01480ad02c202140098015004a042c038806f01ee02bc3ea87ff028e022440186b7085610dc21888091022201c07087fb050a09fc40687f909a6106c3fe84230226) (ReplayFast.packedGroup 6 0x2de0e280b6909f37dc0db47d98b021572242c4ab1a0a34ac1da831d068a25bc200884d1bca2d02133c02d0106396c13343e383c236f2133c455010612ac01687d901fa099c242834b069a0dac1f4884f07c633ca427c3471c5e0ed418e83a107360d144278009044208e410e8369086a179c09e85d9036e06e40dd81d702fe01ec05281a30175121622a8361090a0b7471781b7133e17744138b6e8fb3376422a81630fb2399425583b5063a0d14427840104420e8405f821d127a2c2c6d88e249cb7115414d87d91cb539e60e280171cd9396e14d81631bb2396c732cd5118a6103c05f80711c522b7c1dc88469cb70a6c25583b5063a0d1420083a1073602fc72d83b9127a39945c3484f830211a426547d988aa058c1b083631c5e1f62424c2f3054d1f6652085b918a519b620780bf1c51190e12b821e84b7097453240c98376212205bc1b7002e37da041c02d0192020c67180b7032206a44c9818b1b0a39e45b140b79cde346a041c0c9010600b44348643032239cc0c585cd0b92172c6d185d90cda06d40dc8485069634141b983bf016e096c17084dc8c8700b4041886902fe06ec0da85d71b1a36140c7825b04aa34141df8643016d020e0168869199a0efc04181a912be2cc465f8e651755020e4348ccd077e05fc0c081bb059a06d42eb85dd1b1a368c31687fd0d06190c1b5884f0fb20d3404183e904062a9460981eb00b20bc417e80a100e6049273cc0130ab139c643681911ce139de0c8886c831309540c44e7584aa086a739c2551ce306242e485cb0bb236c40da868b043539be12a886c9cdb37dc0da4e69845e20da436c18102fe08840dd821b0bd206d2064c0c910da00b46718d451cd2346a722c3c51c8939a612a8bdb16c60f1441d89931ccf06a41a2804f0302366614480f890f7083c24f4873844206021f1c2551c9a0a6c2f288051b0a06ec424818c819300b40eb886d01920efc43a87d903be02de01683bf10f6115433785cd0a0621cc1f18b41177609740c6883b032202dc4b743e3877e0f8a439c3bf0a062ad41f1c25507c621ca3eccaa5077e1f643248c128fb30efc02c8bab166232fc421825706c21f6441d834b12be0dac0d48d99014605fc0c082cd0bbd0326666802d178e0f0c12e80c90b9a17ac0c681911a0a38740c0487590ea211a05bc2dd068a02dc0bf8181009a0b3403b81d28fb3186430e86211c8e36c43ec8568819318b42ce8bc7169a0e4c12e80c89cc70f0c12e80e89cc30efc195486d90d2338c0f08ad506fe042a434c45d1b5621a44364417882e1502722c25d1075069e0d38237030139061b082dd12ae2ca45d18e1187863992530c7fd10e317742f58806901b0714035431986720ee419a42678c4215ac30e8db1100d00b6016826708ae20347308455000a21c423c837106ea0c647088c88863312ac002802114c22a542e6833f076a368c18c4871895600140f181e51c8221c2708c3b51c8921c66358e11076a21c2730ce6308f20dc41ba8c8300422a3a530ce41160e2982720c021150d36b66d686091c81203622a880d1cc2115c1338e6908f20dc464483b51c8a02fc5fc8b911cce31c26e1cdc30c4139a64068e6108ae099c0f18e6918c22e341b8867b0fc538466308c6b06e20ed41a5839f0c320ee47084e6988aa0d847344e6b878a20ea734ce2f18d5399e14d82571001399612b883a901b1154730845704ce203471f8c6a9cc3115c133802d1cc2320c1b884791cc7078c6324de5905a184223ccde508f2121424981b50ad61972730c457005a3194133880d83c639840da84851bca117419f880c9cc317746d1845d10d939061b88d831c720d3a133c45704ce39046438b9918f22c7c1e28257107611544a68cad1cbf0d147214e5d9b621582722c4ab1c89396e05f8b4105362c2a72cc5230a3a395616585389ca70a14280486d867e21b4199467986e619e2728c1b71c9f17a410e4e3d869a21c61b0831e87c7063c0c681df09ba136c1f1854104f621c2426c39b07722132133c4571c790996133830b04c919e633c83289c9b0a6c6ed4e1383ae063a18cc3a106320fa47094e4b85a6073a722c4010741390622b8e409c870ed418e4e419c7a11546568e3f876a15ba71ec02d193938ee12a891e9c730fa41dc8e289c670034229486d86d621b2718c33f063538be1da831e9c5312ac1d14e27838a27d2712c0130ac13876110821a9c2b0dc41a586191c2336346c14835906a1f8a411c6190c3a0f1c6d88dd11046136a706c34f1c0f382c1ca48698c3a374419f83b910d1380622a8a94917315a43178393074a15a4308884d86560ce418e4825874a18d240dc3a907251fe61f9881a8cd7382c1a745898b12177231ac131072500b63358457005a078c3fc88b9109a18d42eb85dd1b0a368c1a583711c0118d60f181b508f618d41b88b9104ba2c5c0c785cd0b3a18b44124e01960e2e42426c1e306c2121423c81b50bae1774329862d109a124a45cc7f91041228e1a2831c8ff3078c3fc88a3117237961a586350c4211ec6e1c56b036922e619f845d06d60dd41998021003e2984474825d10762922451c361090a11e40da85d70bba194c316849306920e441d2833f06311fe61dc83c308ba0cfc6d58331003e0dac18d891b06c20d2c573882d0c4100b622b88b9190e0efc43a88471526)) (q (ReplayFast.packedGroup 6 0x75c6d44f0b87820cb2784c1e31cd9379e1e08de71d6d3c1e1e0832a9e0b04f403d4f03841e085403f4f01858a08f2729cdc7072529ee729807e91570b2409e488f85360872446c43106bd20ae455888d01ba20aa419ca7d15020dc453d47db8fb6223c06d88329dff299414d8a5e8fb7038406f87da9dfb3bf452c822b156d3bf6116823114993bee1f9834c9bbf377c0734ef985423602737c22d1cdd3a361968e8d072d3bde2058ec706bd3bd61f98dae9de70a6c72e8db29de309142774eef88520d7a776c20903d13bae1e086349dd304c41ca44e98a9e13a211ac555046912760b0849c89ef057c27b4edb80ae0c9224dc1f709353a4e13a8e929db3116c76d442788b63b621a1c42706853ae61f38eb89d93015c7644e9788ea3a5a2d2c01f0b4914b6213852c9d9f0b4c76741d588ba0752773c29101f13b9602585f9851a03e22e9c459033e0cf42fc85d28c670ddc0f386688c070c3418982608b470f14195449b891e126a1d9c313062208ea079c0f3076618cc2d1449d84020e2c24e42358716180c11a4ee3877e210a331c4a90cc5137629e84dc9dc3078c31545af8c7a16ba76fc4190a120ff276ec1a902fd3b6e27d846a9db313ec236483d907a0cb26c7c3bf1b1d3b5e1ba81e5112913de13e83e709ed19ee28984528c730b6c2a044f9895a13e21e4c5570c720f22192c3671d6237920aec371063a0c7c19c83610cf60c92034c15d02c201a276ac28901f53b4e0f284929da3013c05d4ecf80f205022c4c589037121a61a088689d9b0dd43ea4607817e181c2068ecb889a0e8a764c36706b1396623a8e589d3b0bbc0c18e9d03013b1e2188e289d8b117419f846e9b930f0c6e44ec38782094c6e44ec18456087275fc2ed02990d0e161852a83ab0d0c00f833283a3074418881d49d7b0dcc3424ebb84020e2c24d4eb984fa13d22bbc367063507260e485768bdf0b442f74eb787820e4a759ceb31d6e0dd41bb8cfe9d6f34441b98d049d6b12c45de4eb3956a2ab41b88aae9d6310ac1ae4e0d87e23832757c183050e05fa0d2c1a503013ab60bf82cd03013aae1f883969d530b3c0c1403f81da00fa753c42b08620e8a752c40b1c513a8e10a849e9d430dd41a74e9f8592046c09e4e9d8502395a74dc36b014e028a74cc59f0c213a5e205835c9d2b094c3fe4e5385a604f2271c4e31ca53a4e06183db01dd3a4616a8536902b0a4407d480d838a203440a81b49d1f112c23642ad810201f410680ba85570a741508b0084870aac18482ac8483090c18782409d1b0fa41b5835e836703240d94e8b9cba087a16dc2db09353a261b382dc9d0f0dec1af48b5838a06d2459c2ed0a81222e7128dfd01c5222645a88b290fb21f4445810311113a1605a804a9d070a840dc4e7d86e2230a73dc3b9048a171a737c253043539ae14e88009c8309142734071803a01c270ec05d081a0d722c4c5890125379602b836706b522d6240847f1169370e19c8da786e6230a6c7c2550cd115e600f8578917b00446fb48bb904e363a439c19110e522566e1834a90db0514049486b83ce062a434c01f066920d63a6848b0e8d208e6d385dc8fe70fc43f947fd8f920632348c0110ac90b6e16d86908ff3016c00747df85a6074a341c209093d185e02385ff851a03ea2b3c4ab081e02fc1d044458c120ca21eec33908dd0f1e05280a1040e02f213dc371069506260f18e7e810700b404181511bb2062465d8d010497078c0eec37108f106266ec81dd032206a412581e308f206241b885cd12f2209c5a4424b9992256c5d38b2d04ae39aa0eec17f030208840ee8e6f19920dc45d382570fc61fa410d41dd88ba0cfc43d846e82a3054401680831cca0774434827b0322092c0f1847906e2306c3fe8e7c8497092c041427b82fe06ec12581e308f206d41b885dd0ffa306a125ccb7077e0dc43fc8c0883bb21a453081dd032239cc70e8c0b0c160efc1b8886a83bb2984434817f030239bc1668a7715fe07741a2804d016a177a0eece1d1bca24ca0a8c02d010621a40a881dd03c611e41b88b3917660f0c12e818f107617344b3859d03520d1407380eb009d077665b8ba1077e0f1a0a8c0831cca1154016824b10d205440c881a91ce6077412b83c304f60f1e1b888350fc60d8433d427b965220ec4ab41dd95d22e8c48e83bf06e2004c342415189a209944348e6508aa05fc0c08e6f1d020b3414982950532077413d825717460dc423c81d702a20f1c5d6823706290f1e004820d02a6027a0a8c00902a2029421b830284f706041108e6f10d221b410d85e50bd60f1c6d1827b1c822e8c1a583c31cf509ee2f58da30bca363434141dd89a209941a3838114c62a7445d88bd1496095c1e1837110da20ec3ef889503ba09ec2ff424b805a020c4348163001e159c02c802d049606440d48e7311d62a744d78011077e0dc4342424b805a05fc0c08e6f1d0206ec1668a9d135e2a9c45d88bd052a0a640e983bf06e20d8c25181f30fe60d2c52583eb0c32185c30e8823002e36342bf8dd104960c9403583930c0a0f741c484449d0305fc0c081bb0442394273fc29b1b7539f62e6818a9ce7078c7394e6f83c639ba73dc49109b939961ba8e5b83ca11e2341c3bf06e21a0a70ecc0b077e360a124c233049112161228e1c84cf06c410e40838106099c22a8dd90909) (ReplayFast.packedGroup 6 0xa0c07c505399e2115467d505184821d42220c45d088136ae0108daaa09f17ac321504d87e2051a825c4ab07353bd60eb87c68ff73bd43fd8ee88fa70dc43e950498b56041a823c3f10699411635281850d41410e1ba834aa0830e946f040d381da38942c980d2a07f0644210503d87e236ba81dc3f71b5d1fae3f5855ca073006c0a3485b90b6398281bc3391c85044e089818e9bf71f240c54da5803207044274893838236923fbc0131f091f0644987c1006a1fda6fbcdf71d05219e4338dfa9d170a6c7455035845620da73fc1e11cfd397672e821ca067005c2b4503186c210fa6c3c85110cf361c433502f82460a9a816c039006e1ef2815c3390889208e41181b4a0531184263489583c60dc444a47f9803a1fe274cce990655409e54f8aa506e22a726a4c2a1053a2fda6a0c30b061208ea616cc2d1856350469b4c2da04e35241fb8c2ca04f0fcc1f88c34a04b015c00750238d82003a810c20d0399407e37b800e8deb1bd4007501d80ea04fa80dc1671c694066167823a8b2316042c847df84161f7a80bc3c30725405675b88591e0d404e174814c877b09fc1de4e4f8536393c78b501183c6062a415c29b0bba17ac78b868182e60872287c6810a7a143a3edc7db105538d671a8c0717fa0fc45fd4e359c6a0fdc1fa8c8e99bf33dc60983f719b1195e32b8ce9181e0fdc66a46578cae0fd41f88c0c8caf337c60c450f8a1e19f432b500f813e10e4051500d8562402e13985faa01312940028fed9fda0e7a803c4a50741401610d85e51b1a168a801c2f704120c52800c0ed0026035a7ffc4a5076a0e7a7fec4c705a208ea7fdc43706bd3fe613f828509913fde12182a905e6048a7fac2c504753fce26184709fe310a44464fef8866148a7f6c42907413fae3a9875506461d627f4c44b10c53f9e090842f02513f960f081e519c51fae70187ea9fc70a7449f4fe19d2a21cc7b245c388ba3e2a11ac5c3029905860b08234893b155424e403f802600fa77bc4751ded3d6e0108f5a89370e1424d4e85803a3a12790c05d1e41136e02e84da9fbf11744344fdd816a00740264fdb80421fe233bc02100b619da71bc19b033238da7ecc1e11edd3f5e203835e9f7f060c7df817e815b07840564fd5858e0a9a7e9c59301a919de33b8f8a9fa30a6c6fd4fcf88ea04ca7dcc43109dd3e2e02d837b00423e2a7accfb907b908de12a8866834b08dc0d2483d86d620f26edc60d0c2236c46f98dcd9cea37346ed43dd9b1a361419483dd03153c8623a8f5889b711d4790441b899a131c11084f10436106c26d4e2b88b638aa311c3bf0c460e4c313862f1b0a17b46e68e749ca7078c0d94dcd8442085c6e64623877e394c6ed41b38c46088410e85e50bce36142ec81b30315188e0c08183032206ec311818a81c7056c0af80e29f13094c7c44fcd88e23f2e109849e9f93128427d84c69f8f1284292cdb10cfa0874292850c9b93095c6e44d4187ea3502435c5cd10d53f161f9834e9f87084405d4fc19cba39321eec19107b93efe11081911b6d381e1b08e069f7b0a041314fbb85363eca7dcc499092537163e48dc49f6f09546e24dcd9b9a06027cdc3c30726094c7cd4fb581da039a7ccc5650b9a17ac7cc4f7d853a3df23e5c25303c61f2a77dc1450211381e1f98e071df53ece1298e8a9f6307940dc4f4b84a63d2a7d7c29d1d153eb6248850e9e970a747a54fab83c637d27b3c29d1ecd3ea60f1829d0f8d3e9e1f88ecc99bf0fcc66f4fa5816a24b27b8c2571ee13e8e129825719cd3e860a28f979f2e15827cfc1c310113e2e7c583369f3b10dc2724f9b8c4e18bc6c285ed1f3306344398e749f2f37f40744f9583ca1f1a403c5610aca201a7c6c4a11f193e4e2a1814f1f2315d434a4f8583c615942e685dd1f093e3e23a8e2a9f1b13ec2654f8b86f63bba7b9c7e70c523dcc3174f89831a21cc10d4f8783c63e160da80c903153e0e27d84e49f0307847354f7f87ee0d327bec8270bba17ac3f04f7b89f6060c74884c89ef30a7460c4f7786f607527bac25d0319201e6d885dd100d3dce2ec85ed100d3dc65c48253182d14962928f708fdb11d43f64f71844213326c5c29b04a6362a7b7c2530f953db665080bf18093dae1178c889ed32e1c05f8bda9ecf37dc6fd4f6584a620da7b1c22f0435191e0f086469ec3070c0da4f5f861e03e27aec7c910d53d6e1e9837f066d3b96772804c9eb310441ae44958a76125278dc5651e353d5e0e18f5583ca39b27a9c36b01253d4614d8d809e9f0bdc0f44f4d84a637127a5c1e31b793d260e18f169e8f0ea41ca4f4586e61f526cec3731b393d0e6c68f0a9e832e5405f8b788fff0d843ff4db3838617a614d8f170bd236ca79fcc8f017e2fea79ec29d03713cee5aa80bf16093ce605f8b1a9e6f2f6405f8b84905f15a41b9882e9e6b188413d4f3384a62bba798c1c500d93cbe0e281b69e5b08c46924de19e0e378475b45e38b1e178a795c56505363c72794c211017107be0f786869e4f08ac4e84f2587523ada447c22f111d382670483289e470ddc0f386469e4310441af4f1f84fe08ea78ec5dd036d3c6e2ee88509e33371c1cb4f17853606da746c6110c5e3a3278ac0eb01ad108e12b84229e270f041934f0f816a00147874ee987e63ba2788c1cf1e093c3e74285f900993c3607c80489b53)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c1d186cb2156148c32b46f789fa0c4c01280bb0d6600d427f828f050a057c01c875308c61d947dc80df01b61e2421a86f69f7321dc3c782e70a9e112c003833308a200340058fb9014a1cf421a842f030a1e241d190ac9f73021400680070016058c134830f0626025c80f8539039e053c3c6872708ce0af40fc85fa90ef001c0058313061610ec865475388a20034003816308961dc435d83370f4a037c86384d90f6610b41d190ad032e21da359c025006a0a2c142829106261af435980390d461d4c05d8fb908c61d727dcc7550d7a1d3c189830b0d761d6406f81eb0e6e06142478baa8d77001c0058313061610d486545a18d461d54003800b0e6e028c0c2808b11d5155e35d80330d410fbe4aa8961045a250201ac28f1f721c4c27e84ff006a0a4435b815f05161c2c142870d0016113c0b1826921ae118c38c8555070a436438a90b507b6431c07884d90b42157c38e84670aae10b421d835f0e2e1bac86a83ef05ca052a86cc7190e261adc3868163086610d438e86eb0916036c5dd8bab04aa431a86bc00702c6013c8304fb985160a3c38584ff050a0a447dc50d597a62e4c1168bb4a1a7246c48f822d125500d6145828f0e160a4435b82850e1a13fc228800d000e058c2258fb909fa00d419b8715216a431c26c871d085a0e8c85690d184aa433e5d983bf176d00d627f84fd051e0a44142828b0e163ee438986b70e1a0c4c185843508661bac38e80db006a1c44231871909162fac5dd90cd84aa2eaa01ac025000e002c2258339006a11bc34e861f219707ac0524fb988a2112c21b8fb90d6e1c340b18437087210c438e90b10e2a432626c90c7977e2e741168beea18b00d438850c384ae094c4b150c1806e1b0a85fc3610016058c0dd816700ca121c03f89fc8d4f00cc01c86a6a17b10cc28e50bb853a259285cc0ff16f942de129825515f11d9638680390ec942d638680df0e2942ce39583230e5942c6858876d01b61bf2858c0dd01be1bca370c0cb01861b82857c09b0b65406e0b1870d2152406c3b750ad97462ebc1df8ba6a1571adc0c286baa1531c8c03986daa1470a6414d829d1bf3052c7c8853e9a8f15540ff85fa84ef12cc13b84f493c7058c11d4109821242722c4c29b053a3172084c109086210e421b842b06d609944f190a3215a2ae4857829303da16243a180e10e71278e228800d021210c421583a3087210dc1b589e31a8e42bc68f8d2d05263c2c0f18df89a8f278c084826508a20034218842b074610e421b8253215a1db40f183c11ae5278e084837f087210dc2158d091aa6078c856410988a20034003844b214e42ac19b90a913c610bc0a983a304ca0424129876d0ed21dbc8588c3307e6351a858c3c106e235ca084d0a713c642ac08449e3a14e278c003800b214e029413281d70142081c854808504a61bcc40082df05360a740a685c10d2614fc3bb82ff03d542a600390a70016058c63e90b321620a4c85480a12126425451080b512e542a6228844f085e10ec0a98523215142ce0f18d2ca163112c00390ab066e34240b18c7d214e06e42eb8d850316063c0c8819712e62efc0dc85d71b1a058c63e8451001a001c00590b11a3e0e8c2018401085e090c3be80e10de942c6783909306723f7451050aba14e001c0058163085210d421980a503ae42ac8568c7d08ae349a857c451001a002c2278523025642a2856c26508a20034005844f04a61dbc379877710020a4c28581050a4604ac62e50aba14e10d44f15067801a002c12182f120cd429e0f690a6a15334d48418c26a14f42a455c8ae103c6429a854c1e10e820dd469690a7a13a0994852c2530e71428e0f081e315c142867c88542a13f08ac6db4d41877237c21d9c3b302c635040f54fa58eda0c8c3b249e3975e058c5ce80070016029405081d7212642547d289e2a13b058c5ce845717c9426e22c8beea13311440068feca12f1144006800708960f3482f8336a12b065c00a8dfaa127070400c8e6c8213050c5df8163173a1144006842f02a60e8c5c48bdd07e60a6c08485ad10551ace01a80330ea611a438540cf819e032c3594ffd88a2058c12082891ff94246006800700161dfc08086f4a11f082c2fa508d8f0e124439d508782c6421a845c22f18ed422658e81c51381421e6a4816318fe0a6c603508584622712841c3f705421dfa840cb0d0456309283fc5dd0b5a041a83ec2d502c6083c0e74f2da0fa08ac796507d967e08b45b4420d8016058c163906d00fa08340e74ff7801a002c7fb463b84620a843a845b78b6e18ea83dc20303d541e60e08a0ca0ef003400582c51fed27c683b8a23053627c283bc2a1053a27aa83ac163203141ce0e081c313d941c602385f480c701840318728a0df112c237506d82c60742835c16304810ece0b183b2a0d32bdc5998253168502ce10080b2847f0c44189823e9c0b0514702506782460b24154506584a6063c6ff80e890531794313882890b70efc2f285eb1b1a18b442d483d9bae37941d2883ca0c70b5c09e5061a0c2250c4a7822f1205418683089710462241a830c22d0456244a82fc42b07454176252905b876a3fb282ccc3908ae2fea82bcc49053a307a450c1e10b11222644488a09f1711d47c54dc3863e0c741b08dc29be337c40c54e0f821611040018eee960f2c1c7078392a0ab) (ReplayFast.packedGroup 6 0x37e627d8538994f112c3e6803508a213bc227851f106b0bbc13047b185da37e2243cf910295120624084870f611cfe0b18f2d163a422c6534615a17e1cfa247c615106a124424787b2a17f1c2439b871f0d4242fc3a54f0182c63c02848d091020603fc37f4eb18016113c7588380a1e70bbc13150f19dfe43c23dfc15f01ba156a20dc25708351ef60a183b92162038435f47bb878609743b6410d821a1efc3dd808d0f7943c65348a6f14c60a4453350ef97922f541b98a709d9b0fcc76650ed935a071454850eb940208bc11689c0a0ff15c4150907ea1d30b741a28edd05c606a403b90e79b320142807c01d00a602d480740d38026034a872c4071d91438e12a818c8c670f1412e8632a1c33f247c690df85a214da64fc00920b92be664f822f18e92bc65768af115f12e6e5cd8b8f045e2b9a578c3bf15e1437611582311779130616884c0a1b71cdc3cbc2e90f2d436606180c50ead3c9e85b8aea882f153c20b4a1f96362d941168b3c940328047938a1e89830a2c260823ca1af0bb429f4f938aee3e4c6eb50d5885610bc052421389f6111c76c8471042606ba869c3771bcd401e1da90069def016c77b50cb94f601f2303c0bf0c0e3c82864c44d09950f8622484ca81e70f840794b0787862c1a274c45f09d1430620184fca16b0e942b750af86f6042a855c3bf072541ce1f48d9ca09f252c22a894e9cb70dcc72d5045853a394280fc97b08aa25fa80dc60f1b4619e21f7c3ef066d402610181ce9d0f016c7434fe984de037c0774e5785e2395a1dec2c507793ee67ef843103a93eb619f845d07a212a419a8331000a417a7d5c0571ded3e0e22d8f829c0f0e947034f9388ea0c5c202835c8bc7086c2f190009d770c2418881e8904f060c0bf82210322400442c803e8fd3209c82747e38fc61fa43214607881a0d9c02e8e3b086a10e43034e3b8256048c16481408b3337ac1bb85988ae708142b981ae9c1b03e40274c0386d6136a431cbd507a22f0a3edc437066d1f3e20583a08f2f02342488f928ea70a340d746f785ca053a0ced0b7033a2ba2369c22b045e300a362c457185d1b0e22b8c4c8d77115c4f646b188b2341a353c1970cf7095484f458d84aa20da1c8c62d072102ce75d858d01651446288867a8d2f0c5c040466785be0532332c04301f5197e269853e8ba312fc28043dfa0e6279c0e28bfe84ef0f7c13b455589b214fa26fc4df0a010e2e2aa82e10916141c20b40b3871602ca2d3c5a1190a07144fb45a18386070451444ff81ba03c227ec4a9079e0e8a212cfe51541108e223886287df10a4764429186e23eaa147c25d078a039a142c3b5201106e62118642806f0fc414e8e0d072a18a42ec85631f5a06e201ac28f05160a14148800d08a213fc01a8037085610e421b843107460fbc27e86bf0eca118c21244fd88a2112c27784fd21621ad407086c889fb058c27e85a100661af436990c90d9116860b186b10d5a432435144fd804a058c18990af01760dfc27e8197030a2e743a684d90e8513f60b190ad171a2e845d6849b845a1d62212c02508a2112c277816306261afc3bb876d0ee242c401986a5215e02ec39c837f091a42b40cb8b9887df13fc1428037086e1144225843109de0a4421c8007051e0a2c3598163084a025c1f787db123910960b186bf0e9e42c4869419f8d4e430434b419d84ae1f3a024ccf3045a32fa01bc03709fe001c0b1828f05160a1414884fd033a0124231804f012e41843a74049833a13f401b84ff084a012404bc5a11c7624b2024c31300920a44142828b09fe00d401b84fd084a02ec134830f0d7e1da40cf80971f7110961a28fe8857f07fc0fc8730833f058c3a787710e7207fc24d86650cce169c15f819f02ce1c8c0e6807700be42a43b382bb0186109409b419d806e00d427f800702c60a3c1458285052209a4189830b0d761d3c3b483ef009e118c3b881ff033a174432f849b03d61ce235dc4fd006e001c14782910aae1ace1a2804e8c2b1d043cb848d0f35155e30a8954809313f401b84ff000e058c147828b050a0a44024855712aa0fbc3a78615a18624722abc6af0aad1686861825d12e5155e01a82850b66411414280350b66155c148828f000e012401b84ff02c60a2c2d0874f0e72022c47c88e9045a23b22d0c16320c216822abc769030a1d02175d0ab0d7d00de01a828f050a0a4417586150d7e1b1434b80370d86118c36686af0b6642ac2ab46af800e002c189830b03d6028a2abc5b30aae123c0458aa48c2b0bac359803509fe0a1414880330d4e1a9435584fd08c61abc30a8433086a1aec358869b0b66122c06d8557030a2eaa30ac0330d4a114400680070016058c22583370d5a037c86384d90d6210b421d83a3014242b42d981850aad13a61e9833685d70c4c01280bb000e002c147828505220c3c18582eb0d7e432c21d875285d70c4c01280bb0dee1aec01a81ff017a1acc27f8451001a002c2278163051e0a14134830f0616057c7dc843b02a610bc04b82a706be0e8c291853510ee0bac30a87950f461d143d7848f09d1185632b81971c690bae02f87770e721dd480d82eb018618527dcc00700160c4c18590ca90ef0ac415e87848def0c4c01280bb000e002c147828505220c3c18586f70d7e21dc865875388a20034005844f086a054c2178097054e)) (q (ReplayFast.packedGroup 6 0x13147c883a306f21ef45dc8bb502a22eda13bc4d309ae1dda12dc7b709b21dca100c265176608043de877709a63b9c3b942019766097465b419381de03c465387ab04ca1db426a87a7006a046c06d8163171e115c5dc416d84b62a6a08dc0f90d9103c60778ca701e2330c5df811b01c20804684816d0326042468a41938016113c0c9868506d6089e202835e8327058c63e80190aee28820b6c16318fa0ce4193801b168904de2d980f8823703c46538df9177e1db408d8c270cda347c1e082011a11046e65380ef01e237e45df811b0eda03f445586db02021dbc2628d090782100468f411b8eda1144227851f0a461d8c2628d090782347c3368c2701fe418c36d40f181de329c078816d03260a4c0068451073e140c132811b0eee1dac3b690d70d26170409b8ebf044e0f041c7876f098a0f8c668422787c6339a09bc50304ca1ddc86b868d0c0208cc3b6811b0ed60034228839f026e339c6c58d72826f0a4c281838f043e1dbc2f585e70a3216b42b285d90eea041c20f82c30a5a033479781368327003422880f1073e03bc653827d213a03841298193028a2aa418f8361102e3374202837d0879064e0778503194e05b4149909d01c21eac86b86930b82058c1298c6d05ca056c75f8193003606720c9c5610f8e36c40f281db03260872112c5651055088e0848bd483ff038414d877c82db329c07880ef02da07fc3be80e1213907fe10b909d01b6038436487591dce3ff20b6cca702da07fc6b1816308ae325a0ffcca701de058c0ff8e8b044615942e685dd0bd6086c10f82b105be09dc4678b23044a089c0d8818e844f056c78d8227036909de2b285eb043608ac22b8b6a844f076418390128447329c0b18c6d08ae33ba0ffc1630212088a0b6c44f08a2148c0788ca7082205b40ff829b04ca1d8a111cc6d00362cd20ffc163180a00646eb89ee82db113c22885230822329c7458c1702da3f645c4416d889e11442918411194e0034078839f188e305c1f480ef0896140c5418f8b186605b433385c10d26435c132877682db1e1c76187b081e303bc228844f0a0603c40b6851f1bf21ddc3b690d70d261a5472485c10ec6428c3de8d990e9e0ac4176854f02b60a6c75f808501f209a414685b30c0a076c0ff416d852603c4077815b194e140c13287770eda153c17690d70d261a542e0811b0f7a36643a7816d1d7e0f8c042816318da305c1118227054a18140f981db03d21ce20b6c0f1194e0994077876d0f7a36643a7816302da09ce636822b166905b60778145194e09943bb82ed02b6140c6c5880103ae07640b641938446089c20b416d84ca087c7d985e51b0a0634003800b02c609cc0b68417152e0abc15d82b9013e1c8c8549020823709943bb90d70d2617041768baf0f62053c07e808503c2064c39c40f181de056c653816305ca0b843d580e1175e091c13b811b01fa13d439a83d9218e03c43b043d982c62e740e181bd118e140c25683d90f720b04124852889eb2ebc003800b02c60b1c7ea830b061a0bc40e6874d030a078438e8a710fea17d21ecc163173a0b2c1538be5061a070c42e411b8f562e240a585bb0b7a08cc33884f5095a046c25f83d90f6d046e228844f0a0614743dc811b06861ba227ac16321362e7213bc451089e058c28f8787042e09dc3b042e188a2113c0b1850321ae1a3c33886fb175e2e7417082472146147c3be845917de12fc3c183d987b213d237dc16301b6038412986c918da366432f875885c3435c34985c105ca058c5d78b9d0f62053c07e808503c203c40c9865f0e6d064e1788ebb054d03c60b182c5054e0c2c11d40ef994e058c28186fd0e0e099437982e709b21554347855f01de0b840c986b521620f6c1378fe901e22ebc5ce819704561bac37882871fe9064e653870701de0b8437e850304ca1bcc17385550d2a13642a78d990de21bec13286f304d6058c4628baf173a089c30281d9037a064c37786ed0dd60a3472b46fb8dfa099437984d902c6094c636865f84560672170c6fd04ca1bcc26c800d177e080468483c105c212be2008e288403330c003844b066e04241bc8d1481df1bf42818707194e099437982e70aaa1a5426c80ef0df6153c228800d000e002c22781630a3e1bd425790b10d6a366437882b104d6085c4688cc318fa18140f981bd03261bb4375907d0ea6010438082010d351316003844b08560cda257c00d0016001c37a82650de6058c5df82170de209de262824081df1c1c37e8ca708a200341d2839f04ee03bc37f838f04ca0b8637e86f309b2347c13ecce704a62f7213bc7070dfa329c228844f0a3e1c1413e803521e61bcc26c8277095a12e478086f084ef0e94228816304ee3fd4266427d8e0a0e9437e8451098e1c0c25784d304ef34c467c826517de094c37940ef801a11441d2839f0dfa0f5c3838ca7000e002c28185190dea0b84845870309a6197c34786710abe09dc37890bf0d6a09948588eb904fa2f741d480eea17f0e947fe508b8e0e1bf4653908b09b20994379508b82c61304378800d0016001c28c86f508a20e941cf86fd194e37e43798217177e347c85883c10d6a34247c8cfdf102937e61328ca788961f3401a845109de329c1848260994f112c3e68df9194d3cb60cb8aa483ff1cdc3848f2d03fe07e43a3907d0e3d3cb639d900d0e11) (ReplayFast.packedGroup 6 0x234813824f04d61eec1e28aba84d70424567426984d2038437c8eb304a6095c7d183c119a109a685690d12139093e21b824e84bf2f7412a8bb6849f1da43798007001615240ed8739014a0234119c1e314dd076e003800b03d607b410380a0837b003425741938f7a42c435a414981de1514132411b85f60982078c0f102362a6a078c1e103ca32fa014c6fd01de1144225819301e2151c130876d09d6076c014411b83c62ad2014c19301de03c42a382610eda1bf4014877d05be058c08d8b8f17422eec0f1874303d641ec102820704121cb438a86ad0f4a070c0df826d0939046e078819301de151c130876d00521df437e82170eb2046c07f90750dc5046e014877d02c6112c22880f1032603bc2a3826109d61db410b87590982113c29084c5001a002c08d907502422e1c0f183b30e85046e1f48b7b17462eac3368411174e2e941cb83710cd503c60c980290efa0034005816304ca1db408d87a7046603c410b8759053607e480c812081e300a408d87a701de03c428a82330efa1ea415b8551098a09943b686fd05be056c0b18bbf171e2e845d9824f029203fc371826904be119c2fd81f3037a392c3964269810a07843a182ff086e07a4103879301121ab212fc2650eda1bdc37e414987d20b7c2818b7d054610442fb8bb50b8236740a4423384ca0c120edc0db058103c6132876d0efa1bf4006800b0f4604ac078825f0465046e132876d00521df437e80ef001a002c0ed811b0a2a1e8c09580f104bf04147b8411b89e209943b6877d08a21ea412f87590992085c258811a84bf1bf4132876d01b6366436441db832600a43be86fd01de003400582330a2a097c0ed9075024242e437141db8f5213c422881db0eb1097e132876d0efa1bf4006800b042e1d6483a81210dc603fc0fc423384ca1db43be86fd001a002c3d1812b01e204140fccb7b04aa2e220c9c6fd00521df416f815b08960c2c1898269006a1e9c0c986c903f21d64143871504be08cc15982b70e5a1ea483e846c84bf07d40f5874284670f9c2a981630c0a19d427c824083f3064c36480350f4e154c189830b0dfa00a43be82df056207e4132828109a21c540f5874303ea13da0fcc22103261b2401a87a700521df4077845108961db485884eb042e03c428a87a903b7132475a4193806a1e9c014877d01de1144225828305121db42758759042e03c428a87a9099212c45de811b9982097469840f18efa1bf4006800b0f4604ac0828c2716fa0974604402981de145c3d480f1005208cc85886c9023600d41448192823703c407785170f5200a411990b1023500a637e80ef05ea146c3d1825f0a2e1ea420c850300521e9c01a82610eda0b940fc8759057a09ac0ed41f9858a278a014c0f10dfa03bc17a851b0f46097c28b87a90832140c014876d21620b9413886c903f2076c15782bd13c61d620edc55102b614ac33f868708ce18140a681f3010a076c17041f98aa2056c144828d0eb21c5415e852b0cfe1a1c2338605029a07d40fc80850e860ad439640298a2e1ea42a882f502b609943018261050213441de81eb04d20a0c38a87590e861b2415e82e903ea00a475c4305a1620b0677386c88467099430184e1077a064e3d384b10eb103c637e80ef05ea146c3d1825f0a2e1ea420c80070a06064c160876d095a0b9407882330739097e07e8101054e0b24371423385ca1064281814b0b7616f4119863f0be614ac29383fd060a054412f42c181de1bf40c9876d01e2058c5c784591779064e28d87a30a2e1ea420c82f502b6114428182650c06098427083bd03d609a43d3875909921d0c25882bd05d20c1c5d640f185ca091428d87a30a2e1ea420c82f502b6140c0788193048e0b048358759057a12dc183c5510a562fa434381e30c0a1d0c0f981ea85831ea420c8293095a0c1c3ac82c5054e03f40a5821d0b76179c11985d90a560b040db4307895a1ea42a8815b08a2088415e84c90a5600d433f868708ce18140a781f303b20214170c3151d761d0a0c9c45108962ebc275803509f6058c5c68bad1e02126a078c25502c609f45c640ef88a200342278163194e03c40c980ef0f5609943b6825504ae13543d3803505c21d64260851f0a3a0a4c78083e909860e7c5d38f1904390b86132876d04ae058c15cc25505c109f622b8ba883df1d34269874881df064c07880ef194e1144006826504ee096c15c830705da13641ec827d095a07bc28c84bf07461dbc3b583d7071e10541fc86310762032c77386be87f3001c2818e490c7a15041fc83fb0312020c67041ef84ca09dc12d830709b20f6413e84ad006a114422785030a3a1dd407c8e9f0f7a1afc36d834303de3a4a1ecc4d904ee096c01a81631fea1d3a183c26504ee096c01a8451001a113c0b1877704aa095c18387611e021304261851d073e1314856430782c60b8632f8b8c857303c4653826504ee096c0c98451089e058c28f84c105721ddc3c382170ec10ae60788ca704ca09dc12d844f08a2148c26281630a3e1304077800d09b209f425f839f1dce0ae215dc46720190ae6132876b0e9e1ef435f80cb15e109f601a850084030804115822d169d08067b58b168327329c078819304020efc1e2800d04ca2edc13b825b006a3ffc2804201832603c40778ca708a20034003844b04ca080419b827704b6))) (q (q (ReplayFast.packedGroup 6 0x10b41fc42038406081c78244c581ce37fc0c7438b90d20d046da42b7856e0e2a105c381041507e67b881f8897f015c7c9446d87b613fa20bc2ed029d0fe62508f82878f12ac3e7438785ce15521c2c45f1eb50d260cb8e36865b13ec25084c705a23e3216dc4eb0866139a10cc29b043101160228fc2857f00146ec42a788b607ee76c84fb1f9900c66c68031065507ce21a84ee805f18bc017856882a3115c5ab40e5800a00241e340bd88ae2952058c22b152500c66c28e4701ce00e40c6402f8c4e391c1e08d8d01623c1c01780e502860cb41bb8d831b0a00c419c836b0022004c01280bd14a215dc4d440bd800a002405280a103ae081c0c580bd0aee2caa058c0150026189c31785ed1b0a2d0458f8f89166102261b1903c80cb1bb439580890d3d00a6014851b016202140fd84170692112c1fc846d00ca187c24d826c80cb228c1a284be8053146c058808502a207ec03283490052140c21981ed0e121bbc3a08747091e1d3415f838505b622ca058c0290862054403283490052001c00580b1086611b40f980a5042b0bc40ed41f382c607b438f848f1526070c56c40b182a201941a48029000e002c0b1843308da1314341849f0e3e1bbc05287410e9a0c340f9821505da0a9c35080fd070e05342df84ed0162017c15a449b85e23bb215ad0ed0382070c4da415180160d240eb80070a3602940a881fb00ca00a4227847d085210cc1fc84c5111a132c24d848f15962b640e1872b056a1ca224dc4c50016127c1868f030282126a265c41700160d240eb8007014a11440b1851d062e1454247849f0626118c11d84ca8a3b112c18e84bf897e11c228dc431005105460f2808500ca00a4003800b089e07842188429111a336428c8ceb07a60f341ec81511fc907ee03283490052001c005844f089607ec0eb8431085210cc052888d1f96123c28a826d042202ec02283330a3312040f08ceb19b233340e183730e55145e22b8aa2890307940b184808a2b11f427cc45715b107ee1a484f90dde019438f80290a0610c421987410e9a0bb47e58747091e07ec1c2863889f308140f582f108d913de14d87c689eb056c0af86b489e30bc430d44d38e46059c3a7449b869200a4006800b0852126a262c3f9059611b2259c75509221cda24dd02f08d907a611781e889030784634447d82c602cc5494417882e11b60148451089e10a47f744179caa0fe2106c7370eaa0234378406580521144227906d00ca01dc039820c87fb095412b8baa85ab1bcc3b4808d0e7108362148433041a148a105ceb301e21d020e7c1e311d502ce0f18a8680cb00a421883f905aa41f41a480070016058c05081ed04da0ff42478a93154a2ad403281cf10260c4c105842704c62b8412a86a50ee202cc38643fd886600a21fcc02908a2113c21490bc84db09b437c86ab010e1d02086c0070016027c0b18269021a0fe4549410d84da043437c80db0ed10fee0f2874087f33cb447b4349886a00a2143c1631282070446c40cf850e033c36c42018402341c2e78c7085471da439c84910eed044612982a2819f0a1c86c86bc80c7132c0674029822200a4228800d000e002c2278163089610e4217843b06920cdc1af83a30a3a0a4c17982cb054e043c18a815304c213bc031825b0a02130425f83b11dce0a1c1f3846306390f9e0f6848f1662295c5a0825510cd018e03181ed091e0f62031c00b042a41f403d83e706d2018a1f3ca11214e28c21ecccf5214e359a0cfc19f0d3a431435b43b382c62dbc69581e9845632b2067c44b08a213ac06781e90d9e1af436386bf09660a1c83441e983d21dcc3a7876b0966032c5b941e982c6037c5d78f27218e436436c40cf8f4e1db43ce87590966033c834411183d20c3c01483b3022221241a443b3887600a21cec6cd0d7211fc3684397889611c21a4c451089e10bc160c43b0a450a1e06786e10d8d0186005807b0e421b64385875d0ebe1a8c030847f058107a60f480350626127c7474277806a11c20f4c0290872058c1878313039e002c0148287072e0e740408281006a0c2c228844f085e10ec2918277054e14e40a984cb03d20c5c24f834887631d643a7839f81de05221cec313035a02f21a4c44b000e0cd422884eb04b6123c1a44397850200a421c800b02c60c3c18981cf00f6113c1cb822706d10e5e225800b02c60c3c18981cf00f6114401a84eb0052113c031835b0876096c508810914610e3e8758a01210a27d213bc30f06161144227851f0a3a047c153406582c63882031c06500c61ca2088c451089e0444087852284b709dc12d87a68693058c6968caf1aa62dc41158fea84ef09dc3d584d50ed90c1e17c8fbc85c342cc393406380ca018c36a406580ca018417040658d32019436f4305a11207040e189cc85d30c4409e42e180c61aa2157c481055d0b060b18a0d13fa065c46f42b586921cba031c06300ce1a7a159c163042201040d74209841207aa157c73108fa1cca059c19701650a8e68483c11a3d09c639c80e10ddd08ce1198a6284db09b4377808b0d3509b604680890d4109a60b18bab1732065c494424f8e1a038437541bd8322427a0a4d0ad029233441e08ce682930f0c1e28cc881df095412e90ce8053001c0a4802901de002c227844b037a1f6c21b8545085a15247fd81db014a09a437987690e72) (ReplayFast.packedGroup 6 0x18ee01481c30d6917be227800b06f20d7a28ec44f00162234062451b818a107c35c80290486306c34c8d0107ea1dfa20fc451001a002c227888d074503160628451001a3a9c014824308261ae420f851d0efe1b3c22b86b4883f00a42098243183a107c28d877e883f1ae41508c1c846300a412187850f1a0c8c34c41478ef21e6c2838798818b00a40068163028e031463986d3082610a47ff86d0818b051c31d86b90052090c003844b0daa104c28e86cf0efe1e5400a80c50f460cdc34c837306da0c8c118841f0f5a418c37285ef0dfe10ec1fc814904ca0424077876e8bdf03fc60f8de316f9107e36686b90a3a1e8c01482430efe154428387af08761bfc16f80f70d960f6c07687bf176e2df420f8ee8818b1ae428e86cd018a1d6c2f786e5027a0c4418782d30bea1cbc0b387168bdf030c07b86ca818b00a4121877f0d72058c2f7879f08661ebc28387ad20c613043728ffd018a1b2a2f7c0290bde1eb428384330f5d1b560a386b90052114400681631fda0ed412086d10d9e1b7c36646d182c6090435c8029048610bc21480f70da21b5437887590d7a03741508b7c8dab1b6435c82a10daa0aaa36cc029210d1b460b18241001a001c00587510dea1df481180dd15d643745c7463b8d7200a4121800d02c624d44b490830542104c2148fff20c241420a3c6b90052090c368863b0da61b8428e81470efd14761f883f7183d051e28e86d10c761b4c37086b90052090c36c90830f2a1b842258c1f028e0ee44348c1b06460d143c546d980521b8a118c6cd0d7200a40b1824104621b643ad86e387e20fdc82b46e18d7200a40068163200e1b3412086df8db208c43ad85090a661d7a118c6cd0d7200a412182312106420236cc6b90052090c3bf875107ee1b561188c248da71ae40148243001a058c60e82a10efe146c8038b3b04821b64689463b8a3a1b4435c8029048600340b18413085e10a484b8fff04821b543698c1d167618ec68946d984621d4236ac163048200a4121869904021d42369c6b90052090c36982a108b23092369c1630482001c00587790ea20dcc77e8ef501491b460148243001a058c84386cf082610a47ff82410da514760148243001a058c28e841308523ffc12086d1210e1b4e63d875108aa1cfa368c01b08b22d0a367c6b90052090c0b18bf7210631ca28ec6b90052090c0b1851d0d9a006c8418bf68d9b1ae4014824321062c0228ec1630a3a31ca363c4571a511ae60148d290052058c22b8c7e8d6b1ad414e829b18a11ad669482a118411ace2b786ab86c20e941a686a99c1601ba351cdb91ec51a7e05f8ecb1c391a760f281e3153d1a6e0f18424879b3f9456a4331879a417c19844498802412a1f0c44907c2437c26342d19d2214dc16881828d331a5414d82a11a151a5660d829d186908fe11f82cd859a074a2d7c3b5094a0e6a20cc2530bc50b0e161841902063b7c2d78134841f083c239468f83424092337c66f0d1b16747da468788ba0cfc23546839b2a2d2233fcc9f1fe119d6014845d026519ae1508e831c2e3bea1abc42908620d5a0f9c43b03e5198600b80190022240a32fc4571469191614e80ac8c7f2c4c00c89c28c7b071478d463990fa03fc330463184622be230dc1e31b12372a302c239062914c62518531099118061db831c8bef05fc0c081bb044241122f9c3770fba3ec22e7c0130b7f0efc1d486348b7709547c045ad877e3a322cfcfff200e0ee4839455583ce38147a64553832e40422a4c3c101d114e6384800e80830a3402080fa8a5b01dc32244ff80b20292276c1e11bf501ee03d807d037640c21f7c37503ca37d2097c363025e005c7984355887610b409541a186ce0d541bc81a086ab001476d844706aa0fba1ccc3bf107d03ae27f8447057e00141cc8b8f162a31c422d8c7918fa317c31983c504ba2a2429589f510ae005c19388391076173419c80eb09da250a295c37d1bc90e662958c65088e00242968dd706ce0e641ae452d857e14ac630845b18da2c4c5c689f304ae0f1442b8017064e17ac19c8f63063a0ed4635452b8a560afc296845b190e0624645452d8a5614b429c8189193914e6296845b0a56112422380090a723fc41ff839a8a730024132825501fa112422383b5073209041af84371cb20dac14d82430fc62e6c454452d88b614ac6578d8b173914ae15f84ff1e8214ac22d80bf18023db45fa8bf717f22bf412e852d0b9a172c3078db10b46086c19c8e430da514b612a8d7e89ff111c15f80050012116c27f8c8b18da2e745918c7d0782094c746859f1be6039c7da818d01d614b44a844ff888e0afc0028009104213fc6388b8f162a317c12e8e8d0b3e37cc1478fb5031a03ac4a1852d83221aca27fc2bf104213fc6438c61162e2e4412a81e3031e13146c2882889ff0afc4108447001213fc5898e8d107a40cc4f944ff857e2084223800904aa3a346f9818f09fe078c5cc44ff8bda167c731828f03c62c7c27f85688a57112422382bf001a3d046418bfd0b6232747b68c6518ea0f1412e8f4b03c6328c60186688a53001427445279052039a290c57b007d147e21a8439066d147600d8b3a8a37146c69083f71a19146e1f983f51a2d14561b38f2089ff031c06d821a89db203c7ba44cb9c4a164c800446b9f9a11aa019c7c1205a1f0c019881c840f)) (q (ReplayFast.packedGroup 6 0xad4056908307ea2b1c73f83e31de2357a056c065011a003400580290486031414d800708721bd421584c10efd0236228800d1d4d0196062808d053601940468029018a0a748438a85183207843a08ebb0b660314014816304762c44115875480cb023401480ad0d320194062829b053a2a141b98c40815b0194003844b212e0cdc21a80ac80cb0194227800b06be02340628029000e112c1ff842d085e10a43cd86f9066e1e4c34c81ed0e820bf434d81ff87820efc8514065889e002c1af808d00ca00a42288007089610a419b83ff085a10bc34c81ff050607b417e848f05c2118c2728263061a127a170c47f092214220ffc0c50052090c228844b09de0fec170876d03f207fc37e42e1818a00a41e081598536415a046c02904861de40ac800b089e0d7c0f6873b0852001c225833707d2031400683ff085a10bc84686f5011a0a1a0acc1ed05c200a42168429082600340058243000e056437a87790e764234046847d08b23ffc56f42e18a0e10cc032802904860034005800702b21bd409b82e08a3b00a4121877f018a114400685410a861414268825509aa1e1432b87830ba20e82283c00d02b211441d180ac82b300a41218779018a1144003844b0a0e0ad428f843502b21df417c876303e6094c07790ee85fb0314014829b053a315a170c02904861de439d908d011a2a04565908315c50196032802904860034003800b05fa141c17090230ef21bd428e877f0852425c3be80dd03da1cec04690f08a3b00a41218779001a002c28380070dea147439d808d07d214cc2f7876301b615cc8418a688bdf00a41218779001a002c28380070dea1cec0468451074609942198663211a20cc8418aca8a671de439d808d00522aac0f18ae28a3b0fa4006800b0052090c28380070dea3aec28e876301b614cc2b9c0c5001a2e040fc8a5f06e6198c5bf4533a12204f436e42e185fa019417083fb0a661474062802905360a746208a851832094c3b48373212e1a62299c3fb07d2141c0628029001a0a6c14e8c41150a306412981e105aa1d04132866306e61a621fdc0c505360314014829d17150b8617e850705c23bfc1fd84290f2a1bfc0f6808d0e890fee77f80c50052001c22583370d3207b428d837707f5146e014829d17d90b8617e80290a36425c214869905fa141c03280c500520a6c14e8c41150a30640f0837305c21d0428ec6031e9d146e17e850700ca031400687950d961bfc06d876f04ca180c3318f4f0e8a023414d88328a0f1144006842f086a0e8a17ec065015a10d40ac82f905fa0d6c15a802904860034003800b20461df43b1873b01be078411940ad856a00a420980c504860034003800b06b61dfc37a80ad09820fdc1fa8bcd0c8a2b1a260c4c107e62b5c0a28bde89832b440a28bd6815b00a412184130efe0ad406284c1171602b454244c1898229fc3228b8289830fc45c080ad14f90d6e15a80c500520a6c14e908717162a147ec801b16210ad60148413018a090c32b877f05363de2032c0c50052090c22880070016113c225835f09823bbc216833700ca13bc15a81490efa1db414d81f8856b0194005844f09823bbc1af842f018a0b8415a406580ca002c22784c11dde001c1af842f08960cdc21683e906b6031422882650c0613947a78463091e0a1c283826c856b001c225800b089e3bbc19b835f07d207b40148243056a078c3a0873b0d320ddc77f42b5818a00a4121828717da0a740f0873a80cb002c227800706b6019415a804b0422141e1b380b885c342c4129819310810ad6032800b089e1304777800706be10bc2258337085a0fa406281630ae63f0c13682871f96123a143c029157e2b8c56a8a6f154a0a747614065800e112c02780650c3e11ba032c007009e002c2278eef06be10bc2258337085a058c0cf847108de00d42bb81d100ca0ad417088ee80cb058c0e8800708960cdc228826d00ca3aec80185a7050e13bc04b82aa8983113c00583ff06bd107e22b897a85573e943b440c5818a03c406281d7083e08c6003800b21a903fe3bd80cb0ea1031620f842b0052090c07f80c50016113c1ad816306ce074439281ef1c4e31da0f7c1c30382286a07fc6b908a2112c28d851d0d9a07bc07f84e504ca096c2f740ff8d7200a407f8463046214cc2fe84fb055508c6003844b066e00a4121814700521a6423f850704621ea223fc7ab06461e3a07fc41f00160314227835b085e0ffc003844b066e1ae4014845102c607b40ed80a106120bdc80e900909de0aac35a80ff0a0e1ecc23f873481ff1ea43ba86e70e0a052407780ff184d0aae01a86b902c613042e88ee7019e0aaa0f7c0290a361b6435c81630e9a07bc283874b1d22130438f81730e6d1b36215841e83df14743a1851b0d72114422584e503de17be1508c268a3b10a420f451b885a107a284c7410e860c8c39e441f8052090c20f877f0db20314227800b0d7218ec3978e910f5a141c7fd87ae883f00a412186b9018a107c227800b06be058c284851b03ae10dc3c385050f0a3a44392851d17ee070c610451d82c60fd47418c751976175c6c2816b0315146e28480c5083e1ae401482430e76146c1fa8cbb03c6346a28dc5090052090c28e877d018a107c2f7851b183e0f045be4509818a113c00586b90db2142c284863b1ff600a43dc8e910e69) (ReplayFast.packedGroup 6 0x419c37e8baf02961d0c0f190a0813700f4006800b0872048a032c0650bf2026a0acc2651dce139204dc3971dce019204cc1091a2a0d748524065827e058c0328099013608440d7803d001a002c215843902460b240ac8e850281056621884390856002c01e800d0246112c04d8065000e0cd479480751d6102b61118bae8137026403280070052012c0ac85f48133019c09f4065830e10c40ad806501320b0c27a809b010a001c027844b066a00f407e802902c6077c0d68127011a00e40a482eb04be03bc13783db118e2f245df8bf3173a094414e81970e221c24375833b03b2156c056844307da0e9c6e940398e2a1b2401c8788835b0b0c48e81ad05d5077e228844b039906b648e803d01fa025c38687390eda1bcc13c81df046a11b2032c15b000e013c218836b00521144005844b033e06b404f82c303ae10dc032891f125e13bc1f48929053a143c49641ad82a600f20adc1ed000e013c0ad819f089610c4014800d0016061c23884390586247c497891d11ce0a7417581e10b76219c137873d0d4214e449683e5071207f42e984fb1255061e04e813e82b700a405d8159861a0c44154813f807a0034005842b087204aa093c7650d7d025e04b8556818b031401490bb053a2ec40768b36818b2e844aa80ed164d0276033883480cb027401e800d00ca071a033c02906160c3c154406580520274833403d80520314032806702b604fc0eb803d06d60fec1298159077219a40934159830e056c062806707f6094c09f803d06d6075c014800708960cd434c8669078202340ac418782b6031403383fb04a604fc032803d06d6075c01483390fae049e1bf8698807b04fc0c382f7089600f4130812704ed061e0ad80670052112c003803d06661a6409f81d700ca0214062800b089e0fec129876905560ee4219842920ca1ddc1af876f05be142c0828667188217041b886930a8100f615a815b007a065c1a282b2807b07fc11e803d035a0aca01ec23d02b60314033813f07f6094c0eb81870b9a15f419c82b500ca005401e80a70d5d08f60ff813f040a0d142fa4209851a41c20ffc23d027e019c17e81db041210ec0ff423d827e056c0338065010a03140b1830906160bdc0ab82ff05fa1c3437581ff042e094c12a82470dee1c2c2de8463047a19c438d84ad09e50ad636c80668567019c062802905363f8a118c1c10c3507fe38c871d09161c4a09fc065000e002c0ff813f014907fe1188067011a056403280c5005204fc218843706fe1bbc3a1874d03fe1a62118c06702b6078c17e4229803620c20fac4b30ec1056e03380c505360b820a7c2b308e104fe032823100ce0314228800d0016113c21a843b08720bf41d183fb08fe0a8c1af8253056902b60ad814f0b7a119c2af85fb04521752033c1f5015a019c014824305da1df403280c508a2003409f8763079a1e1c26c8417085e0e8c3bf81f917e60fd45ee44178052090c176877d015a04fc3b1806503ea0f343c384d9000e1de403380c5001a002c0b186f5173a2fcc3cb87c7082705d40bb9044879b00a4003800b0876153417f80a483eb02b4176806508a2001c005844b027e13bc21d854b03b6029209fc06508fe105a056c2ed08a2112c056813f039b10dc277413f8052090c056876300ce0bb43be8065086e1e1c26c837d011a088c15a40ad85da11fc1768451089602b4132847d1f3902b6014824305da003400580070dea019c032808505b20c2418582fb05ee053c39d84670b821a4c13287870a9e056c014845102c6112c2688f9d0a8612343c0846507f21c3c11e853503ea1d4443b900a80cf00a412182ed0efa01940628451001a001c005816308960f34129876304ca180c209847f015a105c141836b0856417c7ce82610efe205418482f71c6a0dfc39d809f185a078c05a83c1039a04fc51b8d5b0e4a1b74033889288ff0994228844b08760be4272847d806a098220bc0070016105c05244138052090c06283cd04a61d8c032800b089e104c1af842f0462105e17b81da88270df403243cd8052090c176877d00ca0f34006844f0cee1144005844b06fa0d7c1ff842f085a08c40a481db05ee13ba1e6c02904860bb43be806508a20034003800b056a417c1d1842f04621bd40ed80e105ee1d8a176c029048610cc3c3843508620f3439d81db061a1de4176848b093e1e02176c02904860f3439d8431086a076c17b8763061610cc3c3800d0016001c37a82ed08521dfc227888d00ca0214062851d19be1a4c12985c1082d0f360eb8065086a001c005843101490d760f18d6686b71144006905a82b303140148158815b0034003800b015a408a161d0b103261b22056c77d01ba1bd2032c0ad08720192056c1ed06b602b403280c50052104c23e82e1079a1bbc06282990052421c17083470016113c215835d0c761d1438f8e910fe21d2c36b8edf0586190400c85751fb2052a23ec02904861cec0f081e51825104e05680c50052090c5428a77053a11f439d435b815a00a412181ed06b61cec2098a7708fb078c540441383da00a4121835b0e7601940f0808d05690d6e032808d06b50f3614e81e115090b8606280291ef102b6062829b00ca00a4121800b089e10ac21c90910dba02b41ae83670275098e34d83cc815b00a412180c505360194215877f011a10dc21884510896))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ada077c02908a2002c154808706220b2416384cd0d2e02e2062c13f0416011c01e845108960fa42148403050e13bc16182d5219a0f62051c049006a026c023803d001a001c005844f089603141af812b014605540a9843b086a037c130833701fe013c23180ee81ff012406280a3006a003401e800b0256054c0aa8129000e11a40d5804b062a04e405c40a3801603140238049006a001c084846908ca17d484782050422028c2258047089e002c1af80070666082c006803d0256180c21d848f01be0f641fe80fe8213003401e800b018a04ac227804706be012401a809b0052001c225815502a610ec21a80df04c20cdc07784630c3e067c04b87770ede1d8c155850b130503be02381ed0416123c1ec83fd0ed21afc3ba87770ec61c343b8873902be09e40fb82b6818b10bc00580c5009210a401e803504c20b0c00681210896026c2288163027e10b420184ef0a0202b40779019099903fe39c876303621c8a077c007009200d41308451089613bc02381db066e002c052820b0586130c1d881630572064a062c03d000e0124214800b001a0484023844b066e00d404d845106120c3407f80a109fe01cc17b82ff09de0b0c09f84030a0202b408483a5028201d405a849f028e0e7415788890f221d9c07780c4828f00a45f38be1179e2ee401b8bd88213012401a809b08a2058c11d84cc81ff10b40038429008e112c19b81ed061a0c2406e8049006a011c0b1830301fe08ec106849f091e0ecc27d826481ff00f407f8407041503fe01e840706060c3416c803d01fa00a40068007001603fc571829d0dea1e1c0a685c10d26150c268826481ff011c024809b0052001c247846508c6013c768819f11fa23bc4788371028d037602484ad00c6037206fc03d08a2112c0aa826103e5037606e8163095a090404d875f02c612b412084b50ead03760249099006a12b40b180dd008e00a40038a1f08b22c4c5928b15053a1404274813f04022c641f88291163d037625680490136058c120806301ba1e8425b875681bb012425680632132026c0b1824101ba03fc1d683a9075618c40249099006a140404d875f0aa21af402484510896037c214842d09dd037e26880470eaa00d401e8029001a002c06f843509be04ac378876120ce036c86d40df808e1d54227800b06be13440af875901be0f245e6836f17b503fe3a7877509721daa031c035001a018c1db84fd0a0103760b184ad0482012401a8047007a0034003800b0896138c04e826504c20cdc270830905f20bdc090812b014a050403180ff01ba375c10540dd808e058c2568241045e1bc43ac81f50d7a037428d4063807a100c1db40498092018c1328451089610d421d84e481e300a40b18b4312262ccc590801516ea3d9c52c4063809210bc03140658eb212c403240638092018c01e84510896055421d82db010e0422031c04901361144006844b099210ec21a82db0746096c08483b700c501ce0b182d300e64082024c09b008e00f40148451001a001c005844b02b6048c095906700ce0b2405290750552132417a82ef09ce02640238007001602940c380f1032605b412a820d09020794024415b8852056a104c29d198103fe07f86c083ff08ac72e415b885a056a0fec00d00160d52084c265001a00f4005812b089e011c1af843504b6042405641df807a00340058fe6821300f40148451001a04fc21781530746077c13581091a2a19146b541df808e001c2258337005205246618cfd053a1df20e6cbc919a2094c684416d830e05b412b823282b7114422584e504ca056a0d6c03d001a002c21682f50255064e0038047001602940b1874f05460b5405841878e9a1d2426a8738813304fc023816307b202b40fa809904e6330a0adc44b08a20b6c09f82c304b602b2058c0b114ad04fe023803d0016113c7eb409b8052026c29b40fb8896001c0238333012e0aac490409f808e00f4003800b02a6028204dc03d001a002c16b82cb1fcd023618683110551021e01482c5055101960148d31053a35ea023c1870862114422581cd0136021c03284310052001c005843704b610ac21c808d027e00d483380470786064c13880fb0086027c131404780ca10dc218809b04b6118c09f8439005210ac833808d008e021c0ad87710eee1ce4246826917b63f7c1df8bc682b704fc21c80290856419c04684d90e9a1ebc0c2814917622e9c5d5837906fe0fc434e409b827e026c087c06701f1018e01e802908a2047c087907700c5026e218843905864272023c0650862026c3868469086e096c84e8439027e0b0c033804701f5026e21c809a822304440a4409b810e0194218803d00520034005842b086e04fc09182c905520c3404d909d04b61364234871c81370b0c104824e810f10c404384370f55021e03284310eda00a429d842b01361c54043825b08c610e409f87a520ce1d0c0c2848d1756095c65f408780ca10c404d871508561144225853b09de1db40148007001606b40ad813f0872019c83386fd0cca1d0c356809f030a021c55441ad8f4600f4014800d0016058c09490771fee1d6416382cb0e5a1ea40b385051969026e2158065086214ec04d846904b6185c0adc7a308a2112c29d84ef0eda00a40ad877d0a1634d467e825317e5056e228844b0a7613bc3b682e7007a03f4014810f0586) (ReplayFast.packedGroup 6 0xf404dc0ff17e900f601e80c5180900f601e810902b200c40c3809b027e051a0bec019029b006c4df413f827e0efc362413f829a0fc422b816f027e228c1d283910bd639d4610413f926a05f46e38e74813730a461a8255077e04fc49f88a3074a026c58841879f72061c0a68935120208ac73a85eb0c5a3aac1e18918830f04fc49f417d926e0efc755416d86c20b720b1c8a30d560b720afc3bf1171056e09b8b0a82b30424093811f076a228c0a68935120209540a7c01b206905360cb814788ae2c2433d8c20827f065c614867b1621042601e8109180d04e676288611b9d04de1b881f08223007c1c5403d822200f4062c457189d00f60888031007a031409b82dd06c2115c6258c2f16120dc4114413788ae24ec6258c2f032e0dc40f183bf1be103167dc80c4824f116436140c588ae2c2449d8c4b0036065c062403d807a047e22b8c42807b00c401e80ce82370fa41dc8d9e819f116422b8b09185e3134625801b076a0dc40f1868911463cdc49d8fff032e350201ecfb908b2115c5848c4d019e2e1449d82850079044660280dd0061043e0b78836821b0ee4826410997ee09546a4880103c6300201ec197007903de0f180f681ff115c60840fb84aa09745be40f7831e0dc43e885c881e300b460840ef8386225206fc3b91c2903760168bfe81b700b462540cf982209745c24073878601ca051c6250b1e4002039c66f09b900c603980a320b206a401840a39272028c5828013181a30ec062c7c92021028e0c88c39014600c60189059018705fc056c87b084d028e22a8c3c813f0f0412985c68133117c1a0801f013102761e08253075d02661e98334812f001c22d84a109f616d4109847105020b6a018c097013200c46068c3f183a019c7dc8c2a813708ac1d7409997f6025c0188c3f11463ee41d28c2b215618bc2b4801b1609025e61f809720b1019e6ed8066812f24e404b8c3d013230ac58285cf0061026660680310ade37641d2802117022c1c0f08a7c812f30746068031012e064487185cd0c1e18b40338c2b0ade0e9480b8b80812f30340188181044239d42f28d8d00ce30ac19f856f08ba3fca033c62310b23982031c2551f310186003859a809313ec02483f8806300c461b8067011601ca025c0070b6100c60318087181a018c49c8c1d187e0184615825517020f1401885e51f1217342ce804a811b004c734408785ba43a41b4406397f630dc043806700c6022e10385ae810f2fec60e8c3f00c601846158c371c862c1419c822b170201d612b900480cf30340338073987a115461c4067986e019c1e78c3e80cf30dc252806118560ed44518429160a24e4426860d170237f4032c0ed051d01860308c1c80c7116461e4061986e15bc7d68fb9074a0ed449c8b05187a08bc0fc85e31701012e7da8b04809313ac17d81a704c1011e00390248087078445a4041876a38bc18e8361067239f201ec18d0b9a15f42ce803f06323ed201cc4ab06d20ed423a8ffb1cb100d614e8dbe8053006c115800b853a3972003c035000e10ec7af800a800f00a401c844b08a2010401a8ee709d6001c12d80f905120262014c035000e04da006c25504a62f52005c03d0052003400581ad085a05f2020c039006a11442258159008200d201cc035001a00f421a800b0852043c0954007808e00f4014800d000e002c01c8435085213fc833812a807300d401c809f008603da01cc0351dce00d4228844b007213ac27280418506046a01cc0390092099412d8040809307f401e40418136012401c803500821df46cc87a708a213240324041807a00e4023800708960cdc01a800d0016058c09f81df02a6027c05680731b3204ac0208403049e044426985e08093011c003844b066e1e643d4878d0eea1ed419184d7039900e601e8153008e112c01c8067000e00d4005814f014100e677380358146036c0038163009200d401c80a300c206bc234804b007a00340058063085202e421a812300ea0b72031c039009211a40318047000e112c19b80490072119405182ef0189018e0518007009200e4023844b066e119422784f1052600f40148451001a002c15480870592022c08f835f0746082c18e806309f610ec183848f01320ff41f383b10d7e030c36d408b808e112c01e802908a200340058123013a10b416184ef091e2fac5f68bab177616ec53740618052023201cc00700c2013c22580470146012401a80cf21e611bc01c849b0c3e067c04b87690d4a1ce404581cf11ed00e60518049006a033c879813f000e0184027844b008e0ccc01e802902a613fc833842908060b0c07d80ad00720e7c09340cf8146036c024803501be001c030804f0146037402380cf0936187c0cf826d09f623e2067d06f00c3028c06e8049006a011c014834508c6036c03084fb01be07b406782c905520c3417a80bb091e09b456f40cf809200d40518f0101ba03c403180ce81b7011c01e800702a6085427f406181b60124051803521e60d14280835b07aa118c09f809b008e00a42288163018a0aa404380ef1d760b2416384cd062e082c2a680610c2a123c28c80b0818b028c02382f505e60bc424780c50879036e024834508c6028c023803d00520034003800b08960cdc2748435085210cc13290670246123c05282c905520c3405d826d021a29bc375870d01b6)) (q (ReplayFast.packedGroup 6 0x5f404786bb08ea073402d80190ad2115c74683bf189d09de0be808f04d21b12102c1e305e105f60be820505b2136c1b5828708ea073413b81e11b1e0a3a178c253078219a216cc205011e26ac0a6c14d03c215942ee8f6113d9081600c85650bba07041028dcb09f1093e00c82d882fb023c127817d09b60de4127808f02fa08cc26d82f106f2169c78d89b285e3136c1bc85a7040a3c2455f417d82fa0b644eb8fd913550b660e082051e122a02127c2d909b60de412742ed86f2136a127ca150b4e006412742d9811e29e40be820513d5089e0f08586811f0e3416c8227071a0b6403580fd011e0b1c06081de811f0e34047806b053615942ee8f51194a06dc0e289fe85d7073450142d9897e0b62174ce0115210b864a8801316450b6616c806b05c226b4173c01714910b860478e7f05b201ac1598a03002e2c8a16cc08f00d615942ee8f5115263f4404742d7839a2a5a001c0031bb10b5615c8fb9058d0b4e2b282c58bba3d42161c5650bba3f42047c475011e14ac0358c750586023c0358c7713ea01ac16284a308aa31ea162c06b08ea0b4c162894285a701ac23a805b002215a42d681cd18f90b2e45a8ca8859327fc00b8b1e858f198446b801313810b1615b81de8587023c03584750b8631c2047c4bf011e01ac23a8c7513ea073463e82730ad2005c58a42b781d638ca047c06b0586023c15b42c385723ee433089f4857327dc00b8b16811f01ac23a85590ac237b46e88c710cea3ee454489f5162a31e463d894303c23e547a380a9020a023a15bca8f13f607842b285dd116a326a113c05708ea0df411342b5956215940f085dd1ec23462151cab91e4634b2035c4bf00d50a4615682e9017509b60f081b58bba3d82099c01b0ad101ae136806b036a04cc02d8475039a0a8c00d8565052217ac50c8e4d14710a8e4e582910546005446941b5826609b4035805b08ea07340da801b0ad215942d685eb14420a6c76041b580b6274c4e785ad03c615ac18281b480d704cc136806b0032016c23a81cd052200642b285dd018a3f047a48d6e855f08ac2c642918c120a42035c26d026600642b285dd0382372c23a805b0ad216b42ae85810b8a073403582b5055e065c0bc822b1a590ad615a8b4480d70b741a2801d06c201ac0538ee4855f073415742b59de62dbc0cf8b70856711d40e642af8382372c4d042ab80362712148c40b09563a5c01c884c84db11d414881cd04da26c44dc82551f3e26d2136c475052200640e6826c8553115c55942a389560b7401c88a2852311d40e68263050e39fc147c45714790a1e22b8a1a84ff12ac01cc40b04fe002401c428386ee1f746e5428188ae2d8213fc40b200e3a9413cc4331cb109de22b89b484e718bc30882719cc22164855426d8aca17741368fc104df082c55a426d95723d4457040439486010c6ba426b802a115c46f421588be06ba099c4bf042a04cc00a801b00323ee44694133842a09ac7c584750266082c1368adf1de62ad2136c4750266078422c9093148109ae22e821484d311d42028e8684c70064102425b83c23d82127cf1b155908d622c84571a99085625f8215046700640ad4215841603ea102c1c11e35056e22b8a288207040c036413788b225fa08dcf1b02d613b207fcaad019e259a07dc4571a9503de22b8abc81e3115c56940dd8cfe16ba06dc4591aa1033e0cb8d9b10d5031622b8d18807b3ffc08d9006805b00f422e845b0062033c016824f018a305c6098c0b181e04dc60c40c588ba116c0628c5d18aa30cc62383f106e2078c1a78823040a1862062c45d018a036c62b8c4507e20efc81c815a81b708d41df8c4901ee095460f40c588ba08ca016c031007a116c01680f1182d00b6018803d08b603740628031007a116c06780dd005a036c0188457046a0efc621402d806200f4016845d185d033e01e845d08b600c406780ff01f631546198b0f06e2006c22c8c592056390a07dc031007a116c22e80cf01fe03ec6098c0b15fe0dc400d868916f503ee018803d08b6117406780ff01f6315c6118b0b04aa006c7d740fb8062117412d837103c6116410a8e43067203ec3eb425b9862078c34a8dbb183503fe5fa8c07180a2fe460080f704aa2fda067c45b01ba031422d80dd01fe116c22e80dd071a033a06ec0dd1809093e6038c0517fa2fe409b8c0082b72c440ad8b02847b1fcc3398de284531a1471c87d48137095c41b403d807a026a093c5450f9901c60f19094807b00c401e8229024e08a41118457185e01c4625422998022ffc0f18e6508f229d41b58371045108ee0108dd8846b078c1b8820b02e237c2119cc311606006c105422997f2042e010810a84473ee419f8096842b309462d8b0d18a6006c7d44213876a4382106c4a709f60ed41968fc91f1a08ec0f8827f09cd082e2ac8f09040b36140b59010826304c403741fd8456086a09fc5691e6901c61b881e3027e175c6e581750ab1001e003807083ef001c34741f5800e1fba0f9c0071f9d07c6003851083bf001c3fc41db800e36820e7c0071fb507360038e2a8363001c3f641af800e3e3a0d6c0071b2506ae00385b88267001c099419f800e16d20c9c007065d061e0038d90801f001c0074159800e114a0a3c1e306e204fe3298f588213001c71584fb094e0f441fc84eb0a8e144c7fc8260807b) (ReplayFast.packedGroup 6 0x115c53640af857e2ab2055c2c301560afc68240ab8aba380c0f38375019e3d7443680910322247c0ca8bb280d702a40a5803900d602ac00d8a5115de2d6416c8b3a815700e4054814b00d606c425585650bba02ac5da8f231a2101ae057806b00360afc5a340af955e29a46c58aca80d715942ae85cd0bba380c035820504b6033c7a68bc31246218c7ef406b99fe01ac5da80af1a2107561b88fc482db216c73a40dfa0360b1206dc96705063402057c1d5028a079c7a940a981b6037c00a80af015205b40a540df815e02a40a58039041a006c4728a5105ba0d8452b80df095d03be16e836114aa03bc52b420d815202bc0a580db02db36b427c415b88b608320a6cae114ae0abc55a40ff959a115456440db807202a40d840af829602a40578169032e00542b285cd20222afa057c0a9029602bc0b488ee815f02a40a5816911460ed40a640a981b602a400a801b015e052c01c890b08b2167c48940db829602bc054801b002a05a448440a9815e052c01c80a90452056c0cb84ec80d701ac4b440a9815e052c01c80ff02da05a42b486210956036c1dc80a91242033c5e3416d82d205b2102c5591b0a13447db82d682db25dc0678d3a81ff052c07f816988ba12ac19f833081ff02bc07f8d0481b70e8c7ff83e91d42036a087c5591b0a095408790e2815f081400d826302da052c17a801b03c205a422c80af07d2401c57b42f583c202bc7dc8aec85e70dd42aa420584c605b4102814a85e308ac7b24205845215742ec85591b0a3ee41478f4d04090b5e6b382af16b1098e0b6814b00720b5c178855d0bb212ac055c0ab04c6096e12d8d60815702ac73f8d6685af05b401c82d705e3006c14d8f3307c50b5e0b6803905ae08ac7dc8f65178505b6178814b007212ac179801b167605a41f483a3077205b442342f3845215742ec825b1a1d08a61b9822885e3052c7dc88a3076a1ac216bcb4703aa2bbc1b586468297052c16b82ed82ea05dc72742d785ae052c00d8a4c85d7115c4c842e789f60fe43f284e682d30dcc0f0816885cb00540ad42d986ee155216bc14b05ab05d40b88420856f11644c5428788b22f4a0b4c823069e05a430c8d8510310a0e16e8e071145059e7188e070add052e0b3814b01e1089e0f087d5044e04143e3414b829600e40b3880304ff15a4128c6110c4219e20b3c14b02ce00e40d885690c423f141b884f882cf00e40a5825102cd09de22b8d0e84d311646b2426388b6159432d855906ee079c6e2868507ba09141dc8499092a13ba0b3c5650bd6177412d84ed1a1e3c5c14d8167043909461f98f44829709440a580f084a3052c0f084f70189065605385788297052c0ca41bf88ae116456d414b807206fc0a580390aca177412d8d0f1fb22f3a127c01f001d06fe2b287fb037d081612d8d4a837f177412d8d38832b065407b41b188ae2b220cac03908ae052c564417d88ae23d42a98ad882b7115c4c3414d88b22b020a5d0b51dd1023e22c8d1280d7033c6884039811e00e47d581b100d603aa08fc4ab081611d40048e9702b60d7a054c2531f4100e6035808f0956102c23a82b707460e8401c8356811f12fc047806b13f602a44a48011023e32740f18f6f172902a6054811f011e01ac4fd814b17fa32740f181df1e823ce400b8f6e829701ac0478475023e27ec0e68b1b1942005c7e040a980d6023c64e80a9151e11d40e68b950c663282054c06b011e2a3c4fd8c83023e01ac04781e11f72252400880a909ee2ff47908361101a326a08fc06b011e31d2035c06b09b60df40a5406b8296016c23a814d00d6023c08f414d88160df41af414b897e023c0a684db0822052c078808f029a104426d814b04c6197a0a6c06b029a093c4d5414d80d6093c0a6415b84fe10c41cd414b817e3b1a047c4bf011d02ae78d83770386024e0f18f1b044e15a427685591b8a06fc172865d032a37b4769849d0121023e0ad817d011e136c1b580930156052c00b8ae70782094c33481e3163d02ae4fa8c7903c60b62049c36b012602ac0a5c9ff040a2762055c36b0aca1a142ee83c117322e5c0e28dca81271f145c7408f82b6023c4f38287011e056c049805b02fa11d42b48e8d077e09da049c17d02b6023c23a8093135a279c0f084db06d627d46c782ea812705f40ad847504d2136c1b5809305ce1a141df82d6812709a426d836b00ba05f40ad808f08ea078416a801105b2363c1418ca5038a22d46c385d70ad609441298d8d1bda3a34194809101260eec055814b067a184c2de428383c2074426d850303da10dc21c82ed038a361c1418897110e09441298487070d0bb623a81cd19510b6663b88b50bae3d0c5c742d583c20b547b785650bba22d45cb42d58c7a31da134c15b011e09a4143c01715f909a6047815b14ea07841344277839a3012134c5650bba22d45ff417d82b605f41348c8718e2078c5c882b91edd05f60ad817d09b609dc1bc89f684ef056c13b847515162a4422a8675152909de0ad817d05aa07842b285dd116a0bb4642417d82b6023c53a8bf913ce2fdc0be8c011b8a095410a8c0482fb00447dc893082b709dc26d815b06d611d40be81cd050e115c51e8a3b03c6363a0bec36b08ea00640e086850aca0efc1e085dd1b9607345f5415b82fa09a42d3815b04d2006478480fa851f115c5e2427784ee))) (q (q (ReplayFast.packedGroup 6 0x444de42f592ca004450942f385e2238c00b891485e3004400989d285d7246c0098ae685cf09540b8817706ca438a172c94100262c4a16ccb2105af115458e42d387ee19aa162c2551f7d0b0e52c845514a90ade2e685dd1f0d0aae5b3845516dd0a8e2c6887321c5032678d80c909d90a1e0c087df030509fe23b815884ef38fc13b427b977211545de42779f5a04e2136c3a50442132a134c45917c5099e2f585dd053a1f8204dc22b0135098e22b8b8c84b712847bd4231825a18e2101c311040508a6206869e80d70594035413988ba04e4343849f06261402113c45719e1089622b8b2e8433115c65e4145828a0dcc450420d8786081632783af0726031c6ef41d58026250a0e0c60d1b1a37f42934169874a3c520adc1ad12110426306816f060102f6176822481630704727408f8c1e368c0ad40718c5a4052035c071002a006c00c80b1017a01ac047825303a9023e00289bd11fe02d41a28ee480e3023c0588071017a0014004806b00720424112802d017e05a42b482eb0c22188416e815b06c220c41b58f691ede075c0a980a48213023c22b817904162f82047c0bd00d60afc0478019003600540c38205138d023e05e80b1011e3d943e5822b0211023e15f808e816302c403880bd00d608342b486110c42056c10c420d8032006c00a89c5120e08161a28f0e83e30d147ee415b86e209ec339832882a313ec19c83270772049a058c0bd057e2ce400d820c811f082c5e3407180e202f401c80b102a200b405f808e82a30a6c13481e30f8e116400d8b5a811f023c04bc3b7114501c603880b1017a00e40a88803017e00b40ad809682a301c405880bd007209540a881f1005a3cec05f909f032e26120f8c2e51f810546058825500e202f4002806b0072228c1a283b51ab63b9411880b51459025e6b38d8b17a901c601c80bd01620814251822702a201c422d819f09f6025c19c81270772210c19583170c1a43247e48db1044207c4720821a80e300e44c680711acd054601c80bd016208140b6822b02a1089e01c80bd016208144518345074a089c049800500d600e41ae9093146202d4772422782da0954855822b0c4e2d646c28d7e840b0afc0d8410b80b2042a047c08f040a0adc0cb909f04a60a1a102c45916b507560b881771b6d062e0cb80151d2905a600a81971d2a42540f18bda817b05a403580bd00b2042c0a384570316006c487418b921e08ac7b28926828f065c00a85650b8a17342ee85eb031606340a38173042e06da0c3c01b047624220bcc3c1117105a603580bd00b2042c0b4801b002a241a0b4c06b017a016408584570aca17344b68197202208620a3c26702f1003e010800e827f094c2ac8f651b0a04de0b7818c82070dc40f1866881f707042b288370b8a424c0c2817881b7075c0a184fe817b02f400a801b0032036c01c802d00d603ec2558fed076a051c08181ad11fe362c483410388b2274207dc0150036006407d896b124a362c4c940fb835a272a05ec039005a01ac08180fb017a36b41128218817b15942ee80bd044a344205ec1e31ea2425484980bc81f7040c0b4806b027e03ec0f18187026e065c6fd418783c60a140c385a11cd904fe01c802d02d201ac16e88a3035a0d841d283b5040204fc0ea81c11b8216446ca41d588b228aa0d8c4571a7104fe22c8b4e8207075406d8039005a01ac0d882dd035a0d842b48565000218842ee857f040a04fc1a68103146d08165168d0d03823c5a081c1c1020606da0eac039005a01ac06d81d5036308142b285dd036108162b285cd0bba40447a8819712d507567dc82dd035a0d8451381c11a023c5c2ee85830d0506c668d8f491ad9036e01c802d01b60bb406d8039044a00b2085c01d001d036e1c68039005a01ac0858019002a02f411d80db050606c448f410b807200b408585690c4208140ea821988ae348a106c20b1a09042e01c806b005a08141f9820b0faa34141b5810a840b082c68841b1878219220a3c9cf035a244205eca17035a25a2049c345054d01ae0ca80bd032a00e4035802d012602fc0a38ab114a60bc45354147832a00e40498005036237640a38a6705e2293a0d8c00514ca37645568eb30f89065616a811a82fb006400d89ca829b006415540938126053405ec01b0179053616a809382fa046c0498147807206c42ac8457029a116c0a38ad8829b15942e6810f029a0b741b0813f15c105f608d80f71f7215942e6817c829b23ec0cb901115c1052e1da856681270aa401c806b005a024c00a801b00322cec4e2890700aa093c59c901b04da2cfa077c45701dd024e01c814b06423acc15484570126348a0a5c2a90162052c7dc84ed032e115c4b6414b9a06399468240ef88b2349206fc4591a5502c601c8276815f116c17340ab86c2214c42640a988ae2d2a035c03900d602a4055801b002a02bc05880df01de2392058c45716cd02be1908eb3149a2bac5a08907068a0c6c0f3836110da161413d40ab815201ac01c85650bd602ac05780cf14de02c41298218819f0dc409f8673088902be1b98226815715641908eb304fe299455a86890546116c0a340a980d602a40a580ab003602bc067810905e60afc5274109800a37645a640cf800a376457640af800a376459c40ab815602bc06785650bd639bc1698abf029a2b7c22e8108819f) (ReplayFast.packedGroup 6 0xf414b82c9072f008485742c998e23ea46304297991a00848578c8c81570ed40558e2e8207040c4a64259817e4302126cc6f04a62e7a125c4a90095033630e80cd209108f61f689f881670c5c05987c683bb01742088e3a83730a740dc414586ee02be0f283f2807b02bc01e8c9303ba092c05f8c79005a2e6414d824d129a31a4129814510022a4c0eb823d201e0b22126cb99163e31e40028009002603b471284f70ab236c40eb857b111e32b41da8e2f063a0d8419c882f106200ec74d8a928497077401e905d072d08f67dd8c6883bb00f464e8c7917320f040ee894d163e228c63483a504a6081477541dd97320fec58f41d587820fc411e410380262c7a01ec03d015e092c0ea80bf171e31cc4648bf706e2023c2e685dd0cb6317c0f181031afe404477c8d81092e124c1268259052e14fc7248d4683ab02bc0ea803d18e62c54067801713ea06b454481e503ba31da125c24b007a0ff463a4103878a097408141d5849600f40ea43fd87762e3a0eacb1506e207541ce43fb802605e21facc911929092e057803d18e5031e00980ce807b092c05783f5007a00b4063808f008217742f58f51111e31aa063cae71b162c4a01ec3f506e2092c0578321017e103c0038381007a09040f683fd03c622945cd82531e96229c1fd8371019e031c82a881e87fb0904543822d07f9103e05f840f15ce2c4c1298f4b07f70fec081440f807a033c00989411236253c12986a31afd0ff60f288a487f70ee43368b2487eb092c1c680af18c62e4c1298f4b1b1635fc64c802d1e7e172c2078db11632401c7b18c9487e700443f5424b815e092c6478c6506e2078c5ca82531afe1f5c2e6833910dd092e12580af18c6078c5c983c104a613146bf8d8510522c621f6c0171631092e1dd824a87230e444a943bb878237ba125cb8d04962e5a1d9c8bb16310ec61b1801710610e9e009839d888a19cc41842db890a0b6a1c8c01316490d6645e8f2e840f016c1be8d968313071414e86911e3903ae1d28dd6816f0a7c1ce40af872202bc6348c79194a00e4658829d163e02dc02b83671d1215dc6eb894d1c5e0ce41d28013193a0e6441f8f67195e0ee4549820706b102de4ff82c9076102be1c880af18be2c4c63380b718de11d40f981cd097e03ac63689f31cf20e9c0f28c651dee2a1a05bc29d016e27cc1b38e891c5e2504632801310860c5c1dc83bf150e31b41be82071d9102de05b8c66815f0e4401c80af18fe32ac0f18039164a39e450283671d1215dc6eb8e2f12a60ce41d28ca300260eec42184f7196a0ee4603845b094213ec7ce90e4815f0e44057829d03c606246de824504aa32a4165c45b094213ec16d4189872202bc01c82cb03120d9c74485771bae38bc19c83a50765062614e81e30312071431587c7002e19840498b228313078c4f3818909ee280c049826a85973d2c14e81e307220f741f98dbd07da09548728431086e0fe416543f39cf22b9a1f6cf4b13b102be63b81e3162a02bc6a48e790f8e27d474482c6815f078c1ee8c751cf227d42bb8dd706720e941cc8c7d079a02bc5444391872e0e441f3803907e60fb470c43f3807232cc1f6cf4b07b10f9e63d845518ed0f9622a8c6687c7094c78383c1038102be250837703ce0ca4057860b0a7619521eec0bf081a401a1ecc8bf172d0f462bb8dd7067241021d9c3b3164a328c5cf8953078219621d9c3d103c60eca1e8c3d91bc22de457383d112350f6658d8bfd12920f460098df6879b0df487243c9868a024c30043bb8732328a1d9cc651bc22e32165cca118da2c8c65781e30596280c2bb8dd706720e946f08b9c8597005c2b285dd05950ec62b281c51e390ebe1bb8ed2874f0efc1cf43a3802e16fa1cfc01711710e761fa85a8872f329422a8cac86b30df41ac439190ca319a053c0a70231026e1c8809b030e0e5c00a82e6872f3ee448a801b04563d944964391821e026a037c06f07170fc41d28e3c8137026c7dc838b12c5026e04d838b802a0e260c382e78ade0e9471883610ad218d431083b906960dac220407384ae01ca04dcfb9123a026c482410f85ce043a0c3c277030e3ee44a48c65172a0e2c0098388871709dc0c38b1a871309dc3e58c9c830f3ee40c38389032e005413b84571d2a2f621c4c277070f115c670418784ee0c844ad8387124a0a743228fb3030e23ca1c3c95b00d6265a1a0c1e30681010e0218ae08683095473b8e7281730d0400f80b91dc90dfe14e835c86e708ac73a436f84a639c21b2cfc70c390d7e22b8cd686bb094c183435ba086368c15b425f9f46097c5d3435788ae318a1aacbb110762cda19ec21918bd0c2e22b899c845b08b4115830a867706ec413412f8fb204ba0dcc53d03710cde4f4880b12650cd65d6845517510cce6b484551ac50cc608f8ea48137006c04d432f88aa343a191c29b1f290c666398a8d19320c5e14e8f9485fb2e4c0358ba484230844009801711c10bde17e82f686230c44009801711b50c46483801113890b1e0ea8907002a2c520eac01b03a908464e78011122103e64e18011120902e605c8313042203e42d2426b858e1984135430b845e31aa116cb13045a2cca0d9c1e103650c1612a83051b0d0c1e402830583763efa180c1e1053a06ca17fc2ff11d2006c47242ff802a004c52442fd8026005c46a42f791fe)) (q (ReplayFast.packedGroup 6 0x1a40f9808906d238ba044c31101120db650a8a1902be2882044c5591c8e022414c848702be2efa14ccb3d1a3e01945db41f383e609261da82d11f9107ce03481f31446285450c8a1703aa27720f9c0690622159415b80890922346a044cd0b1a02340c0448cfe80d301a417b415188b605441534069831a01a40098011138e272c03382f30422124c4e4845b03e5063682e8e2f023e0da2034c18d00d10766291843b024906362b28063056e063443882b318a906362b282b71fc211d42518be109060174208847506b20a4c7fd852280d312b47f08565056e27842b282b70bba1734000857f0ad219443108fe117c207141ac88b500d20a6414a81d90a062f1c0c6824917a10d0e168858a85ef07040098011048f27541bf82f683833f842b28267056e2fb2038c25307820704038847c83373f842b2826717cd0636123819b031909261b1864b00da0db42f884890aa209241a144838096120c108834105e1120e2b28063056e290a21fc25307821a3423e441d8aca3f841338bca87af1aa4823438384a636fa1a7cfe117b50af62b0855d053a36c42ec87e0836f0fc414e81b71ca210fc2ee85db0c5a19f41ca8eab0a1a10741eb8483057a15b4297421d87e20a7410e8e510bd6179c6d185d90ac6411c1a78f3d0a1a0e0c0ec84ce846f15942e682b717d608dc53744b9839205fa259c5cd1c2512c668a8d0d176a2abc257c1e1160d12a6249849d9a561154691430785360c1a24dcd5d08aa356224ccae100ce2b5221ec32b06520ee41b5843c83670a6c0d980fe88ff11fc69c447988f2340a197c32f1a25042608485c6892f25c422a896c892b264422a89948927023c15b44918922124c24a829d1ca62f444c48487145d12565eb8a33090e263a249cbb5142e121c4b444918922124c14e81d504ce394c2b289e1002224a2249c49307760adc4f28691125d124e5f689a3090e2912248c49303aa2eec15b8da30921124e5e083bb1a5d12461f88d7c891f343c69481d5177112365588d1b06b63432245c61d053e1492243c01102f1121614e8e52803b06a41a2801d1c1912060e2857088ff115469e447d8b9a17ac7c440898022022223cc4551a0d11c622a8bd2882f355c1828d0a85d3060c0c081bb207d0b8600e82e0803f3ddc00f42ad855a413a11ec417047906fe0df82e8885710ac70d420d84ae083215cc2330571026e0b2809a88df040c0198a928207114c1fe810308c700cc634420188ea19d2081c03d0402118c01c80330206324a231c03307de118c63c41039f72040c173446d905a18bc7a3416387e2058a233c3f10d6638c2232c0331959118e7dc81031ecd03761ff80dc88a700f413b820088a300cc5cc433188ae11645b44279881609e4198444f817e4172156c459089d0a461488a7b0559111e2238eda889f115c4cd41738bba17ac10e8173036d112e14e84458aca213c2f58680881b0ed46eb422986ce103411484311d91110e00d80151211040e0198102864b0024192443980662c7a217c015122d10ae22c84571aed108601e8c86882f006400d89c884ff129413f440f803600544864405807a31c2103c405040d0ff60198c9c87df00cc65842fd85fa32321f6c7ff06990ede10e8dd30bd60e946d18e3c876717942f58d8d00e107fe00d81fe823b1f9c08e85708723115c51f438988b235521c2c03d04010d96076888a8633115c5b642fd88ae353a175c3c50d1222147cb42e1816a3c32164c0ed10810a5e22b8d7085070a841ac42018066321a0f3ce991f69029e22b8032806f116422b8be28067029c13b803d006e2a2c0198c61007232041ba838103ce31c40f6828317f202fc82e82410402229201bc0a704ee00f4630803718e2001c5fc828384ee362c5c84037814e09dc01b40af9dee11d4295811e814f029c7dc803d015e32041418a8b1cca3212141c03d015e32046418c71014e0a0c1a28bf918c2042c5c88f0f05721f2a057c03d006600e463040a7852e02bc16380331512250c63a81e50ad215642ae86211bda17646f581bb05923b341ba904317ee0fcc0488361014e27d2164cc730072317a0c3c33f0c0102be0578297006e061c4748e651295061e0c382e700260bfc7328b1c83ef0edc18f40af852e00dc019803d067e02bc164803903ee1a7427b802c85930b94543832317e902be0578c6303ee1f2c17e40af8072136c2bb8a8712820dac05789f2852f08ec01bc03d18e202cc63087cb172100ce01e803304ee31c4646827707d900ce01e8033006e0a5c16383910166061c1f882eb053a3724170838507de0bfa01bcfb9162e31c46468c8307e20a7401b83a50752322418f8b9106c237241a6836519150a5e019829705920e2463a8c7f1f4e2a22164c29700660e2463a8c7f021b04346d54297807a0b246464033807a00cc0fb82970766007c18c43b384d60d9c71880b286333a2415c4297852e3ddc1fe8c8c852f0b1c1c882e51e960baa0fbcc8116323ee4009894681672c5c0098944806700f414b8319076600cc00fc01f03ee02e2019c03d076607b4059894318be2a240f184ed03223b1422e833f0c3e11c440a8032849b0d9c71840b3849a0a74059424d953231bc1268dc4876731c46468c611ece2a2a14bc03d052e32046398c9918c63ee414e81e30766251a1fecc7107db31847a58b90852f) (ReplayFast.packedGroup 6 0x139c0c88245079e054c0cd8f850ab225f42908bc68337004c10289208157048c05580d08297069c0e484b90306068c30240ab80c6124c08a80ab02960d3c009899300ce26820a5c49300c6054415380130672264c1f189288157124c03183b5029602ac2f6882d089224f41e78e4d1341054e4bc87f71a89048e09180631a0a04543fb89668247034403181150926048c4b741159dba06a417188a3068a21ec08a41238926018c009882d02a202ac696815f024503460d282b702a606940cd80630366018c0688983158a004c20b85650942116c27d825b0bd60b6a068c16504ce0af4316801301a225e20d9c4a520ba0ed405f82d1063a131c34c84cd08d208840bf81bb1ca106960a9819b0086018c23b81f5036607c40d281c083eb12941da81f505a240a418e41f19306004c20e41a5802606920a9c1f1056e054a0f8c04302a606ce0d481f082a7066c0a981b3002607020d9c1b3034a0af20d9c99700e224ba0d2c16504ce0dfc31680d11249066e0d9819b1a1606940b18d00834b066c0d98d0b0086018c0d28aad03c2084482e41a5834a06a41704211817e2ecc1698c1a8367066c4b38d0b036604c468041b392ce018c5d9801320ba0dd405f86988337010c8748153036615846fe8063033609640af81311a6a08445e0425980c62edc14c8211a1c209b412d41b38026066e4ba896b03aa247a0a9c063026b12941da82d1063a131c230827e8247124c68d40ab8c42184403184a501550456261847280a306a41718345003a0a2c14484731d46014207fc96f1f72341206cc3670521018e031804301b20d9c0fb40d98086018c02b83670452022406bc2dd052102261be83ff1d91018e13d8063011203fc1c582868113035c0448063050e126c11d847f06da10fc17b40d78112018c138827701ae06cc01880230355035e13b808900c609c41b6847f00a6094c23e8fbf060e183c01880bf04b2100c0a983330246168c767811481130cbc031c27121d20aac0318089058607841b782f081130aac031843b033607841b782ce80c709c404482ab04220b34031823b0505018e02f8013105a3f8413980011f0a018c317829b052a163c5f4822f08aa0bcc1d4846d1036036406b83eb07b604d42db83ca85e708ec6a142cd8476407a108c08905560bcc108801305e211f4307862d202a0b32108c21109090bce24982ab1fc20e8c5f4421189260c8424a8211054624a2155c271055643a424182f308aa25b41bd8ab285e725c41bd8ab6855712a411d84788113022413dd0e904e1022613b80890506124c155408984f60224179801306ba3e141178f65074711545f0435d80263e145f4825306ea20ec14d83b90cda314a179c277203e124c1d1427b84ee12a423c408984f60224179829d06ba0bc2242c90f08aa244a044c48500260222242c48908aa12144d24489933a12161bf82ce84f709ec241cb3f08aa2d0a13dc27708f2125c13d801306ea391424184551a6634c415082591849120e69382590d6911c6009801711b90fce308832a8747266422a899e80fb01f4022831a803b007415b4395921200444e3438b85ee0dee00980c886eb38942ac884f0677164c2bd833a86db11c45e742f7931611544c342f396ea11545b642f195e6115457b4131802620b4098862107150b3e493845512550b361ba8b6481470ea40518f24850f0bdc5ad4141850e0b3c0a0423f88ee092a021c043041f06a476e82e3068a228c11f82cd0986083a056c1a9015a3b7215bc1a91dba0b8c1a282dd0a5a439a026c1a91dba0d1475685df0099034600b821d07e203441ca42a384a60f041024279835217da138c271008509ce72e868b109d09c676e823f05c5010e02182710622159415b896e84e3010c13888d506de078c470427184e2005c47f836f03c62442138cfe10aca0adc49442119fc224842498928833723d422a88f880d3047c82e82788087010c034823b03360dea021c06904e2010c188827304f211d40e684790ad20db41088455167e349c1d18d1884e7010c18880690aca0adc68284a91a21084669882731a39010e034827104220bc40218279895609e2021c2b305e6004c2b285cd0bba0adc151804285e70fcc1798255058a019c0dd8d8714a50bce17980c914b50fce527830516a10bc61388211015e120c15983f300220bc44e380671395120e0098fe10aca173415b82a305662faa21dc01306f7159415b837b0aca0adc064845515b10dee0648ade842301a41bd8013002227244e3849304210fce2b28fe1056e2bd21bdc5651fc20adc5f484550aca0adc7f08be086eb11545b0428385062d3a17bc45516ad0a0e22a8b4a84e30bdc18880690aca0adc24e419b802600444e88455139902260cd85651fc2099c22a8bf080d302241388068811301a4044820105050d3e2b28fe100c60adc5f542838506004c0088211139a2724732823b13510a0e13b85651fc20adc5e882e7069d0226034808904e30c442b282b7019208ec55a41cf86f614a40e74247867e0a9a11bc37507e5022611b8089019208ec4dd8485136d08de00881c083e73f8411b40898026091a034c069062202240c68565056e346c1888565056e34142b4862f0c2209c41888565056e34b40a88d04811301a404483110aca0adc6978a1d1a4634141418c2307ba346c2438bba8113)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea4153801501160ce47898ce0816b059405a80b90a2d02d605a83c88173044405c80c9010a3a241c08377010a07b40b281e5021a06ac142822d04822292086c165005a0bb40864111819202e445180931d120e9401b90d319c2396c66a410d8222304c0868f2a82230c8c0f28565036a3042086c1c319d502d605a8053000e403c10181eb06123c42083c95d08aa258207fc455154d037e66d8fa719f5035e13b818681a3116422b8cec8193115c66540bb97523c2c67040b988ae33aa056c165003618fa03dc0b500a60fdc150807a8043010c7dc80bb0086008406480b90159008601080ad029a046c13740218086008485780ad029a0324056806b0086082c688810d1a5d0326056804304ee2cf400d82b5017708ec02140b9817201ac08d8457067e15dc56e8467159102e601882d505fd02b6018803318f102ae01883ee80e300c4232406382b6293a021c0710062010c03140718062010c154846e80c70654237404380c6010c01880ad058e3a240a640438086018c03580711672342c67f813102c6259a038c04300e2018a021c063008602ac680407b80f604b4083907f0b5606ec30e83ec815b115c1058d2281570314038c45700d6123a031c0310809010e03180b9017e00c402183b51c5e0c7419c80710072037404480c906a607bc0a685af109e15a41dc83f30d3101c60218e2f076a02fc018802d015601c403580ad017502ae18e833906c200c406880ab11460b1a055c0050012115c6938bb90156340a068c031162a31f46388c73171e230c1e2825d1c8a0dac0898da9128501c6018807113e902e682e8042815709742b284b305d5018e068806301ba38bc1a983cf0b5d018e01880390156001c04480d700c502ae0448031058e02e40f18385212602aa06bc031070a424c0f180b881a308fc03580c980620e1205dca1d142e010450a40b98062037c1c240ad80620e146d290930542078c69740ab8416287204ac4b5096e132a038cb1518e631dc00b812e80c7090c12081d113ea0e3c4f881ef1131010e07783e7006300c40318043012a01c2031c0ad015602e404a80630086052c186803100ae12fc1b38e890176035c08c81bb0192034412a8d87157e3b8456240d19aae0c0456140c98086018c018805706ce035c744814b061a02ec08c81bb21ca10dc20381550aee0ce425f843d0c161834308860f0bb236c46f9847d10a212647298dcd053a2fca04ac0b90156018c02180310296015c25f836706fa0f340ab8ec90486432c216826501820c0c04a8046815b010c01880ab017202b40688b39155a0324744801312cd0346031804302960c34018805706ce375c2bb8e8905220e9419c80bb21ca04641b581bb0652182c2ec885115720e6455840ad8172018c021814b061200c40688d01097e375c0568d0b074a06ec08e83cd1835034602180311bae15dc74483a5067203441cc8b3d1a361fdc4b540d1968a25cc3fb8d2c8173018c018819f018611d412d817b0172010c018807f80ae0d9c2bb804500fd02e603180310086030c0cf847504b605ec0a58309015b015c1b3808106fa439409e40ab8062010c206806280e3111c088806780ae0d9c2bb81a10326439414840659eee02e2030c0610ade12f4343403180c600c40328067167608ec5288247060a2d72033c0630086052c0188065168e2cec0388b5500ce2d740cf80d108ed01c6032803100c62cec045812280cb0194018806300e2091c0ce823b1ce207840f18a5680e3010c032803100e202ac5a681e306de2bb2055c063029602ac03380ad01a2124c5b840d180c603440c880c2815b019c02f8063015a2ddc870825b074a088404e8afa815b018c2568165043a1a2c0db40ab89262d8a038c06320ba00c4032808b216e02fc7df81bb00e2202458140718086018c717905d0062022c03290b71f7e01dc05f8c9f076a0a142528dc3026a11242008431086a2134050860f10e2291a032c03100e2019413b8b3d0ade08ec1d28aeb095e2932038c03100c62d14123806580622ce42498b40806300c403884d104ee01942b7823b074a12c412a82c50376361c032803104ee2b1c7cd8a6880e3018c0188065067e08ec153807105d22b3a032c06500623ee4055801300c608ec12381f2815702ac0318e310476091c1b081f3015a083449489271cca239a056c8fb06b62682055c2771322264c732823b11e501c62b784c30d0d019601880651c620d842b783a5047609dc416862f0c420d2c1b5844107720e4c24640659c620d8411d8fb9064223b41ad80fe80970da47184031806202ac0328cff009634fc12a804300c6069c69b8d3f17860f5413290e901ea0f0c1648976806302ac0328cff0086018c82e90e9017e25dc0188bc300263eea032c0ab015a054c038804300ce43a45e6898500ca167423e4071809602b40a980ab1abe01c45ea4153815a02ac025812380c6417405f8031001a0c1a056c0ab00963454055804321d22ed47228968809702ac0258063015a25dc0098f851a75034603184fb08b6034419c846a8097018c02180c30322052c250804b054e0ce423b80d189f6116c250854701a239ec273408b879e022a068c54707f102ae055812301a2010c031811502a60d3c009897d068226020a9c06302960c3424f81150946116c27d82a7024e151c21383390772) (ReplayFast.packedGroup 6 0x3dfa050c01b2075023e0208503076a1294721847702b211841f040778042046203ac0a9162d010609a8075166e397c4b28013008204641ee840d19e2306450981c51e563312020c13500ea09dc669804119ed01d609a8e5f206e38bc1b08075011e01dc6d382770142333203bc0770231028603b811900ea023c821862104ee0104594882d12ad01de1da83c7081a047a03ac18d0266022c14283b51c5e02bc2b38c9f04ee04642248435077210c405280a103ae01dc0c1822100ea2ca44ab8cb71816004c27b4075863a0ce40ae8bab197e01d467a4105846221f443f81051101064e6048b7b03f22bfc0f3893282670ed40c6831d1c5e0d84057813304ee0e1408c800f196e0b1c0678cbe82670ce42528277023204cc3088621069a0fa41cd83b900e60cac064413383262ca40998c608327064c2b4819b803600544824193971a0b9463683c5064d04d613b8031026a01ac1c2413584ee00c417e8213032604d41da88a3122e048c4d382af12e9064e09a8031076a228c4a94135806204d45928b9f0426391465a4135804a0ed40918213026a38bc18e836106720c9c1dc85af07d236bc5af8d6b0d4e345a09ac4a5076a04d430883ff1099061e1a980dc826b00c42f68e5f042600840c38135105a2c9209acdf3032e438c09a41878062245c4d3837312a505ee0768fd31c49054e0108cb68257115400340eb88ba0cfc2b7823b1c6211ac0228361101606ec1bc818302fe110470784c31f960f4c21140df90be332a069c293025204ac096814301a6085c1b240d581a205941114085825a3b3c6f480d4800f33cc0a9807b199e001c08c8ced04760212040c1e5046d001e003807b199e085409c407b80f601444b0407b800e0204672807b023212fc50784871759021673280448103001c034811900f7031c599400799f60204022808519ca09dc667815b02320dc40038961074e2cca003c15b023209dc6678007182a1f4c15083f70c3a16ac5998dd500f6283a042c085023233ec08d8cc0810b02140408045071a2eb40e78ccf00a2258430084870672283c0758de0810b33e467d8bad078606e46604081810a339406f80810231037e13b8ccf06ee2ccc1ce8013002e25848748a0e810b02140288961030e3d5406f81bb02fe01fc0bd418780262cca0a9c15319d9056e034808199f633b40c38a0f00ae0d9c1148c150542056c42781bb038602046358ea90279061e6768cfb1666005c0e28209109d05ee50781c519d9056e5998013002e25847448a0e82a7115c6354151838641e208cc151016f054c4ac80b7033e091c6638e1f02f502de66e8cd706ae02dc66a815312b2059470f81190476057c663415382a6335c22b90e918c5054e1af820f18c502de05b8cd68197083412b83c11dd620dc065883882a3336c22a8cd6829b06a47404119808a318c00081170ac2164c66c8b2b1eaa06ec4138ba4816f0d5c05b8119029a092466e414d9972115c6318277198e046422a8cdb094a0ed41688ba5078a106a08cc119029a2cac00d801318c643a44ac414d816e2e942b4861104ee331c1da831d0672168c0a88cdc8233063405b40ff89f6116c27582fb07f103661ea8854816f115466d4073807a3182030c3c302ad0116525814d11d6004c0228a9f00c22a74813839c80c3292c0a688eb0026011454f80ff05ce2a82022c04514ee018455580ff15422a8c0a680b7074a1f9c31485d9030e03640308a4b008a29dc55580ff00e62a8205bc0611496011453b8aab01fe2a846eb8073935e02dc54d40459536054c0ad806115562a8c22b846f029a23ac0398aa9094213ec06182a704b601141a1802b0232064a039c073029a23ac54e8a9b01fe2a840308aab1dc60d9c0c9c189135d01ce54d815302b6018455580ff15422a94525801f11d6091c554807314c5061e0308aab00ba015c53b8481135d01861598aa901fe2a840308057135e0534475801102be000c54e406180c23e4c4d7406188ea064c0e68475030e018409c4193802205344754187953a03fc550815f039a2aa20a6c2b7029905ee0a88476808736cc0214163878a095c0f3415b837e00c4553415784ae19320aac0110579053628b846e81ff023c55580ff017e2a6c53b8a4b053e07fc23782bd002605342fb40ffa0ba03fc551414d835223aa047c14d095609dc54e81550012298c54d808f08ea102c6cb836b086e148c14987e304962aa2047c14d153e2a940aa80bf029a292c53b8a9b04ee2a7404780410bd6223c5534155829a05545538aa504ee2a741da8041078e2a7a0aac14d02a71154551414d806201ac237413785120a340c04069897e01a201cc031007104c66708607182104be018825308de04dc10d40ab81563ee418580ab026204bc35386c6825f02ac018812f044604d622b8d7882630c6405541238036048a097c0310855048e035842e823b305422a8c10823701bc13341139c222cba088cd4f00d63212086c4bf00d211d405c81cd06422e9c4ed8149073e2ba2037cda30c5a01ba05ccba300a708ec5318053174a09345d589db15d2079473c8ba880a73ee448e8277174e0b9c0098ae8801f02d47dc845719d6257400a800f00a608ec5514053802a09dc670831719e214541738cd6801f304400783231545003e13b80530182003a05ac0c9016a116422b8ced12ba)) (q (ReplayFast.packedGroup 6 0x9847da82ef0b2e049408b858f010a209a004c001003e03140128009009e0f040178eab02320f4405f407580ea0272062c075000a376402780730012013c0008041018a046c08c40c5803e013c0028dd9034e00744ab8001013e02fe0458178801301d40278c6f001202a602889648013013c054801f000200146ec8cd3078200bc40d80070082032c1aa800919f902a60278b3680f700146ec804f019101d60028dd9009e032403a8041053a3694027807b0232027c052c4571419027e00083d1003d01ee000801f03aa01d6113804f8082000403d801f00ea0f8c0028dd904a6027c0fe801b0456115c84f85eb0322065c2ca804f12f5027e018809d800a37641c2407580f600041c6801f01820104129803100ea0f04052809f0656378c30684151bfa36c4071854901ce086c10f82df04ea12ec0b782b101e623041a44075800a3764018807480f700041c6801f018200146ec804104a600c419c831d074a029403d838503fa02a203dc031000a376419c807b00020c741d285eb071a030405285770572159203dc001071a007c060831d074a02940028dd90082094c018807b168e32040fe801b045617ac20c859512ee06f4027407b800a376403d809c814b010400f8253000200141e08eb71bce189c317836b1c8e36142f680e9031e036c097409d86360d8418e83a50002007c018804107ae029404e8179077605dc58f40a580622c5c0358b5280f700146ec8041003e094c018807b010620dc00d80b305723c3c2374083808208ac1c2407b8082000400f82a302f10106010833d000a01047338954808300146ec81530002007c1fd8b26801309141654001808200040188009001a0402020c105000300240528041001201ec13b8001070a02fc041800d020d00060208009001a001c13b822f0002007a05fc00d017e0472000c001099501060208008815b0334665407b80f60374593407b801202fc03d80ef15fd01ee004829b00f602b4222407b853609dc00f807b1e5615940e185eb0c8602d605a8cee80f7006c0068b2f1b66001a024c17510090026004804900f6041415f8cc880f7030459680311e71012606880098092002406082811e7101260828009165a031463240178942116c024400980622cb465d8ce319c2002422a807a8013338c00f80c10012338407c80171f2615dc6748339053a0f3402284250be60ddc73580e11c11005e67080f90182282c0a08017038a0af44278ce9052611d4251841103b103e6671811906e20e741d880f8820b00c4077810507f90436009825306ca3ecc74a866705be066415d41058062114a077c0c501ba00fc006801f04a6427c0cb81910456006c0b2821b0bd6165402782ac81bb031400680ee818b03141c3801f04a6427c0cb81910456006c10d85eb08ae16544c8804f800a0d144518169009d034622b82bf1a85031e744820e814f256c009880681070a6c0a6404d86260c3c0e98eae803f013400f8043801a0cd200fc04d001a00c400f8269172d007e026801f017e00c40168093001a09dc45f81c30086393c1158af6809b020c0268031014d020e02680930062007c5e78bd9172e2bcc035822b17ce0fc414e83b6809b007c08c8ba9018e01340028083175d031e0498ba7003e2e945d48bb10236098a026c01f01722e945d58ae907920132038c2390a610136063891c806f0034003401f803e037401b8455003e037401b800708ae01c201bcbe117c6116401980311751007e0498037009a007c0188ba7176202e45d48baf08aa001c08a891d1dc60d9c0c489da803f024c01b80a7172e2ea45f28bd915e608ac353816d124e007c5e240a788ae1142049cbbb17722e8401880a6809b00e40864037806e013406e8334809b0acc026803701262e3415f8ba3174e2ea44ed832506ce113442183b908aa0344003404d806e024c5c6800500be2e840268bb11752062448e409384fa00de01c810508ae2f8401b8be715e62ee40498927032e0a748088db91d810416018845082030cc416c40f98026282c874895a81a303fc0a54095802638942ac833b1ea900fe00680d0807711546654001812a116422a83ad07560e9425680130002045c712859301da0094039831d104e0ce443d803f007606440b081811daa212c43c408b811603e2072c47107290336006812a814b0034050c007011f1154597408b8026005c46c40419c4600361da80410a06023c06e8e2f06c20034045803120ba10a405f824302322c9c60482a11efe0fdc81d80cd116d022e00680dd00ee0034717836101ba0104227802d0042317c0508b26801b0ed44518e2f06c2037404783b9008212941da8277001a00c482e831d017e0ce408c83cf014a064c605400d9c5e0d8406e808f0082140c25283b5050a03940d58429048600b4045829f086610d413280a502320034456889111620404282888320c622ba052c3f701490396020829d04d6111422940dd9c5e010428180dd07ba103409d808f077212941da827706c20d4c1a883a11c860ce41e78433086a041401882d1099a38b411088a302fe03940dd8045066e393c65b8311064d0416132850304860e140e8811f0042074409981050b4e05d4193413383a20f7c0fc889d1136142c44f411f8a06090c0a881051826302460b81b916f5023e1da85af063e061c04740a58916) (ReplayFast.packedGroup 6 0x760ba81771ca1003e00f801d014a0864002800f008a01940cd8219000a115c0af80b4801f009422b8ebd077e003c6774025803601ec574401d800a003400c856908ae1844675837101750016006801d000a0094010802d053a00e40ff8b4880730a740378172805b0074002806b00422d4c00d822b1eca2f2a002c00507090096016801d81be001600280311995001600e8031000a046200ec00d00623324023802500622984605803906c6071401880c100b2255c008855d06b216046ee829300da00741a64025804a00c45044047806232da012c00d0062332400280310232054c0188025174500e60228e65199900960188a6118162ca402a811b002e43a44ab801304e61024000400582a601340238347004a00c402b89571816004c01882bd04e6001414984bf0071015e023803100ba302a026c0311651011e0a98347004a00c40b28047053603f4740827301ca015c1b3807f00fa072c09e404792ae31840238207002d011e7be8b28805b009401883850042115c016829d009900b6010841f032e0e0c1474025804a018c0598047018201dc030802d190202c41158b4680c70adc23780631d1206c2031c46f0b4e03241198f1b01ed01360188110809301941074047944a01944bb4043815209aa01fc33f03f500e62088141005d007609683e9005d002e0058016801b003401c801d1c4500e600e8020806f008465f402385aa025a00ec04300c6007401180d1007200c413b8c8d00e61082011c01d006200f400e800d0092010a00ec063004600741a3803708de27cc63380af031202cc4a04037871a054401f8017006e115c05140378bd200da01fc29d1b4a029200ec063003a01a400b401d8046018c006815b08aa013400e8a0d02aa2572011c02300ca011c01f846e808f018c01180b704f2005a011c06304ee020c011804681070224031c063010e09dc0564063810e010c129808d013a018c03582771f5e00341c4406380d609dc00a801b00c6020c5a9409d811a00c4043827708de019404f82770062021c02182530aca3ebc2f5809d1ec62c5a046c04304a600c40438277011a15942f58637013a3d8c7378b16813b00c413b809d00d60034644409d84ee00346aa408d806209dc15c40878086021c0068031007a0126129804900d6053c0694049853a01247d74087801a001c062800d000e023422a808712b90236006804301b60234018800708aa02740098031165d027622a8031019e33aa046c0cb04a60274046818b05ae02760c58103119a232c5908253002620dc04e810c81b7010c030811904a600341fa819708b2427c5ad40af823202bc00b404381b600c402140db81b60374070800d07b103860358459001a00a45f840db81b6037601f8b8c81b72b9c0358afb01b30a74209844481a700c45ba84591649034613b800d046903361de8e9c8197001c062c45907c901d603a82508003000406940638002018a060c001021502fe00081dc808f000402340b780023eaa059c00103bd02a600081da80cb00040d640418002071a01dc001024100be0008128803f116422b8007001a338200bc0170013089c6378041003e334a002ccd3000a00240328964801300140128009005e31ba004c397008a0014509801119ee3d5c6784005844e005c6748c6f06ce0c6c19c8cf719e2002401d800519a500ee022803b0b3211ec2eb8653075d028e01c813081433f64010409f888602ca04ecfbb0041025e7b38020811f00c411e4085894203fa041c645004101ce7a5802080c300c408c404f828e0082004c00103b60024669404199d200265d880090082284c8748b3707f62592020c04f008231ba027c4870151010624389650782006441288a2807701140f28599116a06ec509807f02fd007e001801e805f25940758a12803f00041278965000a284c00f80eb0231007e000800504ee33a412782f505cd005e0069052801333c422b8c6e800b2cdc00081db008a3ee44b28bb1044e11bc04a8cf6800301cc0028dd9009e0104000838d003e005c003800902920184017822f1022028c861402f809e005c0504009809e005c0038001071a007c060800908b606bc08c803b078200bc40d807b87762cc201dc04f0076005e03980051bb2013c03d89571652018400b80de80c3007c0278073000a37644ab8b2901da0004020838d04ca052466883d504ae01844208083026e03d203dc001071a007c0608073009e01040178eb7074a0c7419c807b12be2cc4042816319e90216027807b166201cc4af8001003e0e34060802f1d6e0e94165832d1f1a005c78f407b8002007c1c680c1005e3adc1d2831d0672013c783861100f60eec08c407b80e6013c04f8075811615a2017c01f00020f040398009009e189c0178d8d12be360c7858c03023101ce00480051bb2013c000838d003e228c1d2807500f60f0475b86271b1a021403980c11e16115c1b58ceb09b6360c05b408580020d141c6860080f701d40028dd9009e01ec6304075800a399a004c00900020e3404b804f00ea00240834075809e00240038001003e01d41e0802f1036023a03ac04f001200ee00380051bb200ea004c0051bb2013c0208001071a007c062802500ea069c07a8009165203b400b8265029203646684017803e03b40098001071a069c060801705960ee42148435048a))) (q (q (ReplayFast.packedGroup 5 0x116c008801b00020184018801314c2046c00484a708aa001c0d384fb018601c40d18315024e151c1dc84e7019a0be421480411bde304a009c025000a006c0008061006225545938013073a0dc401b4017804a0014008801b000201840188003008a007c00b8455000e052c04283b910e9005e00d82b70062011401280050002018400b8250803f006c0188045004a00140008061056e01d2008c01f0476003400d8031003e38c41b08003174e00444ad800100c201141e9844106d60d2c30c86211bda15a401384250121007e006801b0062004400f895a8023003400d8031002243a4505401f801a006c01880050002018400f8013073a0dc4671401f803e006a008c00d003600c4671805f041e256c008800100c20204022823b019e0012000c001004b000c22f803f01ad000600d80c70001005e00d803112ba20b45974001801a005c002801b006200040228003011600ac15e80248057006c0188037140e05144aa4017801a006c0008003097e0d9c0fb825b018600ac03f4001801a001400080170036375c2bb83a5067200c46f08cbb003e029c1e68c0e802f003400d8dd7074a00c425f8017174e024c7b983cd16f5000600d80310002276c48e800d003600c45d4800301260624012c2b300110006006801b00b600c4045802502f232ec505895b165a201c0c48359181e00040044025801a006c018895d141a121c670401b88c60e14010803308de000c1118fb90086114421c81e91ec9000e00d8005000608ec2374003803600140018139006200141cb80451f72019c04582010172005c15e8955164e025401b4003803600940068031000a3ee4001856f01720e940168ce712b632ec596825700261fa40bd8365100e0a4c09681430076303a016c00d1c620d842b780310476011419f800308ba018423381670012012c235814b0986060c0dd80791dae304c20482a5005d009601880070036001422a80311f72014c012895d19de044c65e4025801a00c4670401b807a014400d401f801a00c4596401b801a00f4018801b003e256c0098b2c803f00c400f896312be3b8c422806106ce022a00fc0310022004c59a80311dc62cc4422806106ce270a00dc00d0062006c65d815f1985006e00680310642006c1108181003e2cb44ad814904ca0f545d3825f0bfe0b2200dc01b003f00c40af8179175d006e006803106422cb44ad8ce702922e9c076815680031044000400f82120caa005c457197a003c005811901aa026a005c457001632f2007c219001e0464005c00b08b2001c05e8457141a30446d28293053a005c23a84a308220b0405f400b844a006c11584bf0015) (ReplayFast.packedGroup 4 0x43c00140058002001c00680050016103c22580010012003400282968017001c0008003001a0014005817d027e003400480070002002c002817d08962f7a007c003032a0002005c00100060024006800500160b5400780a117bd003e00080230005002e000800d00ca03c2002c00300020044009800b00ca3ee4002819508ae00540008003000e094c1e0800f067215dc564401580ca3a24534400b8002001c001800908ae065400a800b13be094c74a8019011e02cc4dd40158002001c001816b02de05c47368185106d004e0018001002600540278016802b00040038003024604fa009c0070006004c002801504a60ecc31b40158002005c00a80070896000200cc007006a000a00bc00108ae249a009c001000e0364001800901550046000800700720044003800100060024091804f027e24ba008c0090002001c0018011007202640328005032a29cc52e82a3027d004600380010022004c14e904502ea1112009c0010012002c1c840118002001c004800b0456004414e89d48023001c00081770889002e00580070002000c00c8445042e05bc3fe400b800e000c000801901f50026001806b0001001e010800380160006008801b000201840188025000a001c0018ba9078237bc6754007802e012400d4003801a005c01280050006)) (q (ReplayFast.packedGroup 1 0x1a006c0030002001c087800d001f001c000801d088900360038009000a00340608588801b002c0078007000200240028a5b00522b92005c001000e) (ReplayFast.packedGroup 0 0x50002013c0014005800e0014005800d0012269a003c00f053a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28108 : (runProg 6 (evenMask 217) (s28108,get4 s28108 0) p28108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h83 h85 h89 h98 h111 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28108 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4943,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1221 32),Z6956,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u111 Z2333 111),(R Z7407 u119 119),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3617⟩,⟨⟨(R Z298 u66 66),Z5097,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1444 96),(R Z7078 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2750,Z7531,Z2750,Z2750⟩,Z3874⟩,⟨⟨Z622,(R Z6749 u74 74),Z622,Z622⟩,⟨(R u96 Z1608 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7698 u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4238⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z6854,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z2026 u104 104) u119 119),(R Z7299 u75 75),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,Z3375,Z4538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4972,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z6990 u89 89),Z1307,Z1307⟩,⟨(R u48 Z2361 48),(R (R Z7439 u89 89) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3670⟩,⟨⟨Z348,Z5455,Z348,Z348⟩,⟨(R u21 Z1486 21),(R Z7100 u83 83),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u113 Z2921 113),Z7550,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3994⟩,⟨⟨Z665,(R Z6770 u75 75),Z665,Z665⟩,⟨Z1765,(R Z7212 u74 74),Z1765,Z1765⟩,⟨Z3156,(R Z7717 u89 89),Z3156,Z3156⟩,Z4318⟩,⟨⟨Z1027,(R Z6879 u119 119),Z1027,Z1027⟩,⟨(R Z2134 u97 97),(R (R (R Z7321 u75 75) u83 83) u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3432,Z4666⟩⟩,⟨⟨⟨Z184,Z4996,Z184,Z184⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z7031 u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2463 48),Z7467,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3741⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R Z6179 u74 74),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1534 32),Z7142,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2985,(R (R Z7585 u83 83) u89 89),Z2985,Z2985⟩,Z4078⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6793 u83 83),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u98 Z1848 98),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z3235 u47 47),Z7775,(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4390⟩,⟨⟨(R u21 Z1101 21),(R Z6903 u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2204,(R (R Z7352 u75 75) u89 89),Z2204,Z2204⟩,Z3465,Z4785⟩⟩,⟨⟨⟨Z261,Z5018,Z261,Z261⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z7054 u75 75),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u116 Z2662 116),(R Z7492 u83 83),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3829⟩,⟨⟨Z531,(R Z6727 u119 119),Z531,Z531⟩,⟨(R u32 Z1576 32),(R Z7168 u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z3032,(R (R Z7613 u83 83) u118 118),Z3032,Z3032⟩,Z4162⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6815 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,(R (R Z7273 u74 74) u118 118),Z1924,Z1924⟩,⟨Z3323,(R (R Z7808 u118 118) u119 119),Z3323,Z3323⟩,Z4466⟩,⟨⟨(R u21 Z1160 21),(R (R Z6928 u75 75) u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2255 48),(R (R (R Z7388 u75 75) u118 118) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3533,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4947,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1236 96),(R Z6962 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u111 Z2337 111),(R (R Z7412 u83 83) u89 89),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3644⟩,⟨⟨Z309,Z5211,Z309,Z309⟩,⟨(R u96 Z1451 96),(R Z7084 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2758 u53 53),Z7536,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3880⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6755 u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z7197 u74 74) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3115,(R Z7703 u89 89),Z3115,Z3115⟩,Z4258⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6859 u119 119),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2048 48),(R Z7305 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3388,Z4566⟩⟩,⟨⟨⟨Z153,Z4978,Z153,Z153⟩,⟨Z1313,(R Z7004 u118 118),Z1313,Z1313⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7443 u89 89),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3701⟩,⟨⟨Z354,Z5587,Z354,Z354⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7105 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2933 113),(R Z7559 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4014⟩,⟨⟨Z669,(R (R Z6775 u75 75) u119 119),Z669,Z669⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7218 u74 74) u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z3180,(R (R Z7726 u89 89) u118 118),Z3180,Z3180⟩,Z4334⟩,⟨⟨(R u116 Z1031 116),(R Z6884 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2146,(R (R (R Z7327 u75 75) u83 83) u118 118),Z2146,Z2146⟩,Z3445,Z4686⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5001,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1363,(R Z7039 u74 74),Z1363,Z1363⟩,⟨(R u113 Z2512 113),Z7473,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩,⟨⟨Z474,(R Z6357 u89 89),Z474,Z474⟩,⟨(R u96 Z1548 96),(R Z7147 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2994 u114 114),(R Z7598 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4098⟩,⟨⟨Z745,Z6799,Z745,Z745⟩,⟨Z1873,(R Z7258 u74 74),Z1873,Z1873⟩,⟨(R u111 Z3253 111),Z7781,(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4410⟩,⟨⟨Z1133,(R Z6909 u74 74),Z1133,Z1133⟩,⟨(R Z2212 u47 47),(R Z7368 u75 75),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3501,Z4907⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5030,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1413,(R Z7060 u75 75),Z1413,Z1413⟩,⟨(R u116 Z2674 116),(R (R Z7497 u83 83) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3852⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6734,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R (R (R Z7175 u74 74) u75 75) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z3048,(R Z7617 u83 83),Z3048,Z3048⟩,Z4186⟩,⟨⟨Z895,(R Z6831 u89 89),Z895,Z895⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z7284 u74 74) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3327,Z7815,Z3327,Z3327⟩,Z4482⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6933 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2295,(R (R Z7392 u75 75) u119 119),Z2295,Z2295⟩,Z3559,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4951,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1244 96),(R Z6969 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2341,(R (R Z7418 u83 83) u118 118),Z2341,Z2341⟩,Z3651⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5247,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),(R Z7090 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2807,(R Z7541 u118 118),Z2807,Z2807⟩,Z3884⟩,⟨⟨Z648,(R (R Z6760 u74 74) u119 119),Z648,Z648⟩,⟨(R u96 Z1649 96),(R Z7201 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z3132,(R (R Z7708 u89 89) u119 119),Z3132,Z3132⟩,Z4274⟩,⟨⟨Z989,(R Z6864 u118 118),Z989,Z989⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7311 u75 75),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3415,Z4598⟩⟩,⟨⟨⟨Z157,Z4983,Z157,Z157⟩,⟨Z1327,Z7014,Z1327,Z1327⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7457 u119 119),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3707⟩,⟨⟨Z377,Z5662,Z377,Z377⟩,⟨(R u32 Z1520 32),(R Z7121 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2959,(R Z7563 u119 119),Z2959,Z2959⟩,Z4046⟩,⟨⟨Z692,Z6779,Z692,Z692⟩,⟨(R Z1812 u97 97),(R (R (R Z7223 u74 74) u83 83) u119 119),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z3191,(R Z7730 u89 89),Z3191,Z3191⟩,Z4354⟩,⟨⟨(R u21 Z1044 21),(R Z6890 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2159,(R (R Z7331 u75 75) u83 83),Z2159,Z2159⟩,Z3452,Z4714⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5006,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1371,(R Z7045 u74 74),Z1371,Z1371⟩,⟨(R u113 Z2519 113),(R Z7482 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3817⟩,⟨⟨Z479,(R Z6525 u89 89),Z479,Z479⟩,⟨(R u96 Z1558 96),Z7151,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2999,(R Z7603 u83 83),Z2999,Z2999⟩,Z4114⟩,⟨⟨Z764,Z6804,Z764,Z764⟩,⟨Z1900,(R Z7263 u74 74),Z1900,Z1900⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7791 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4426⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z6914 u74 74),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2229,(R (R Z7373 u75 75) u119 119),Z2229,Z2229⟩,Z3510,Z4911⟩⟩,⟨⟨⟨Z283,Z5036,Z283,Z283⟩,⟨(R u32 Z1420 32),(R Z7066 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7513 u89 89),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3860⟩,⟨⟨Z590,Z6740,Z590,Z590⟩,⟨(R u96 Z1600 96),(R (R Z7181 u74 74) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z3052,(R (R Z7626 u83 83) u118 118),Z3052,Z3052⟩,Z4202⟩,⟨⟨(R u50 Z899 50),(R Z6836 u89 89),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1989,(R (R Z7288 u74 74) u119 119),Z1989,Z1989⟩,⟨Z3335,(R Z7826 u118 118),Z3335,Z3335⟩,Z4498⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z6945,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2312,(R Z7396 u75 75),Z2312,Z2312⟩,Z3566,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4967,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6985 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2351 48),(R Z7422 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3663⟩,⟨⟨Z335,Z5432,Z335,Z335⟩,⟨(R u21 Z1477 21),Z7094,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2840,Z7545,Z2840,Z2840⟩,Z3978⟩,⟨⟨Z653,(R Z6764 u75 75),Z653,Z653⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7207 u74 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z3141,(R (R Z7713 u89 89) u118 118),Z3141,Z3141⟩,Z4298⟩,⟨⟨Z995,(R (R Z6874 u118 118) u119 119),Z995,Z995⟩,⟨Z2116,(R (R Z7316 u75 75) u119 119),Z2116,Z2116⟩,Z3424,Z4642⟩⟩,⟨⟨⟨Z161,Z4991,Z161,Z161⟩,⟨Z1351,Z7020,Z1351,Z1351⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7463 u118 118),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3719⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6035 u74 74),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1530 32),(R Z7126 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2965,(R (R Z7580 u83 83) u89 89),Z2965,Z2965⟩,Z4062⟩,⟨⟨Z705,Z6785,Z705,Z705⟩,⟨Z1818,(R (R Z7239 u74 74) u89 89),Z1818,Z1818⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z7771 u118 118),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,Z4374⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6899,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2189,(R (R (R Z7348 u75 75) u89 89) u118 118),Z2189,Z2189⟩,Z3460,Z4730⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5011,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1377,(R Z7050 u74 74),Z1377,Z1377⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7486,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3823⟩,⟨⟨(R Z484 u9 9),(R Z6718 u83 83),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1572,(R (R Z7163 u118 118) u119 119),Z1572,Z1572⟩,⟨Z3018,(R (R Z7608 u83 83) u119 119),Z3018,Z3018⟩,Z4138⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R Z6810 u83 83),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R Z1919 u97 97),(R (R Z7268 u74 74) u119 119),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3319,(R Z7798 u118 118),Z3319,Z3319⟩,Z4446⟩,⟨⟨(R u21 Z1149 21),(R Z6918 u75 75),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2248 48),(R (R Z7378 u75 75) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3521,Z4923⟩⟩,⟨⟨⟨Z293,Z5052,Z293,Z293⟩,⟨(R u32 Z1430 32),(R Z7071 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u50 Z2746 50),(R (R Z7518 u89 89) u119 119),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3868⟩,⟨⟨(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),Z6745,(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1604 96),(R (R Z7186 u74 74) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z3078 u52 52),(R Z7630 u83 83),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4222⟩,⟨⟨(R Z904 u17 17),Z6849,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u111 Z2014 111),(R Z7293 u75 75),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3351,(R Z7848 u118 118),Z3351,Z3351⟩,Z4522⟩,⟨⟨(R u32 Z1212 32),Z6951,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2316 u47 47),Z7402,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3613,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4944,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1229 96),Z6957,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2334 111),Z7408,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3618⟩,⟨⟨(R Z299 u66 66),Z5127,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1445 96),Z7080,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u50 Z2751 50),Z7532,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3875⟩,⟨⟨Z628,(R Z6750 u74 74),Z628,Z628⟩,⟨Z1624,(R Z7193 u74 74),Z1624,Z1624⟩,⟨Z3105,(R (R Z7700 u89 89) u118 118),Z3105,Z3105⟩,Z4242⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z6855,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u48 Z2032 48),(R Z7300 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3378,Z4542⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4973,(R (R Z139 u75 75) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨Z1309,(R Z6991 u89 89),Z1309,Z1309⟩,⟨(R u48 Z2362 48),(R (R Z7440 u89 89) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3677⟩,⟨⟨Z349,Z5459,Z349,Z349⟩,⟨Z1489,(R (R Z7102 u83 83) u118 118),Z1489,Z1489⟩,⟨(R u113 Z2924 113),Z7551,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3998⟩,⟨⟨Z666,(R Z6771 u75 75),Z666,Z666⟩,⟨Z1770,(R Z7213 u74 74),Z1770,Z1770⟩,⟨Z3157,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3157,Z3157⟩,Z4322⟩,⟨⟨(R u116 Z1028 116),(R Z6880 u119 119),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2135 u97 97),(R (R Z7323 u75 75) u83 83),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3433,Z4674⟩⟩,⟨⟨⟨Z185,Z4997,Z185,Z185⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7032 u119 119),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2464 48),(R Z7469 u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3756⟩,⟨⟨Z471,(R (R Z6191 u74 74) u89 89),Z471,Z471⟩,⟨(R u32 Z1535 32),Z7143,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2988,(R (R Z7586 u83 83) u89 89),Z2988,Z2988⟩,Z4082⟩,⟨⟨Z724,(R Z6795 u89 89),Z724,Z724⟩,⟨(R u116 Z1854 116),(R (R Z7245 u74 74) u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z3236 u47 47),(R Z7777 u118 118),(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4398⟩,⟨⟨(R u21 Z1102 21),(R (R Z6904 u74 74) u83 83),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2205,(R Z7362 u75 75),Z2205,Z2205⟩,Z3467,Z4816⟩⟩,⟨⟨⟨Z262,Z5019,Z262,Z262⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7055 u75 75) u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u116 Z2671 116),(R Z7493 u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3830⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6729,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z7169 u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z3035,(R (R Z7614 u83 83) u119 119),Z3035,Z3035⟩,Z4166⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6816 u83 83),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1934,(R (R Z7274 u74 74) u119 119),Z1934,Z1934⟩,⟨Z3324,(R Z7810 u118 118),Z3324,Z3324⟩,Z4470⟩,⟨⟨(R u21 Z1161 21),(R Z6930 u75 75),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2259 48),(R (R Z7389 u75 75) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3553,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4948,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1238 96),(R Z6964 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2338,(R Z7414 u83 83),Z2338,Z2338⟩,Z3645⟩,⟨⟨Z310,Z5217,Z310,Z310⟩,⟨(R u96 Z1452 96),Z7086,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2795,Z7537,Z2795,Z2795⟩,Z3881⟩,⟨⟨Z645,(R Z6756 u74 74),Z645,Z645⟩,⟨(R u96 Z1644 96),(R (R Z7198 u74 74) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3121,(R Z7704 u89 89),Z3121,Z3121⟩,Z4262⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6860,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2050 48),(R Z7306 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3395,Z4570⟩⟩,⟨⟨⟨Z154,Z4979,Z154,Z154⟩,⟨Z1315,Z7006,Z1315,Z1315⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7453,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3703⟩,⟨⟨Z357,Z5592,Z357,Z357⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7106 u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2936 113),(R Z7560 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4018⟩,⟨⟨Z670,(R Z6776 u75 75),Z670,Z670⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7219 u74 74) u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z3181,(R (R Z7727 u89 89) u119 119),Z3181,Z3181⟩,Z4338⟩,⟨⟨(R u116 Z1034 116),Z6886,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2152,(R (R (R Z7328 u75 75) u83 83) u119 119),Z2152,Z2152⟩,Z3446,Z4690⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5002,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1364,(R (R Z7040 u74 74) u83 83),Z1364,Z1364⟩,⟨(R u113 Z2514 113),(R (R Z7479 u118 118) u119 119),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3761⟩,⟨⟨Z475,Z6389,Z475,Z475⟩,⟨(R u96 Z1549 96),(R Z7148 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2996 u114 114),(R (R Z7600 u83 83) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4102⟩,⟨⟨(R Z747 u47 47),(R Z6801 u118 118),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7260 u74 74) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u111 Z3256 111),(R (R Z7787 u118 118) u119 119),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4414⟩,⟨⟨Z1138,(R Z6910 u74 74),Z1138,Z1138⟩,⟨(R Z2214 u47 47),(R Z7369 u75 75),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3503,Z4908⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5031,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1414 32),(R Z7061 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7498 u83 83),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3854⟩,⟨⟨Z565,(R Z6735 u83 83),Z565,Z565⟩,⟨(R u32 Z1581 32),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z3049,(R (R (R Z7623 u83 83) u118 118) u119 119),Z3049,Z3049⟩,Z4190⟩,⟨⟨(R u50 Z896 50),(R Z6832 u89 89),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1977,(R (R Z7285 u74 74) u118 118),Z1977,Z1977⟩,⟨Z3328,Z7817,Z3328,Z3328⟩,Z4486⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z6935 u89 89),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2300,(R (R Z7393 u75 75) u119 119),Z2300,Z2300⟩,Z3560,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4952,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1245 96),(R Z6970 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2346 u110 110),(R (R Z7419 u83 83) u119 119),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3654⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5330,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1466,(R Z7091 u119 119),Z1466,Z1466⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7542 u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3885⟩,⟨⟨Z650,(R Z6761 u74 74),Z650,Z650⟩,⟨(R u96 Z1652 96),(R (R Z7202 u74 74) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3133,(R Z7709 u89 89),Z3133,Z3133⟩,Z4282⟩,⟨⟨Z990,(R Z6865 u119 119),Z990,Z990⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7312 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3417,Z4626⟩⟩,⟨⟨⟨Z158,Z4985,Z158,Z158⟩,⟨Z1328,Z7015,Z1328,Z1328⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7459,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3708⟩,⟨⟨Z378,Z5721,Z378,Z378⟩,⟨(R u32 Z1521 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2962,Z7565,Z2962,Z2962⟩,Z4050⟩,⟨⟨Z693,(R Z6780 u83 83),Z693,Z693⟩,⟨(R Z1814 u97 97),(R (R Z7224 u74 74) u83 83),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R Z7731 u89 89),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,Z4362⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6892,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z2162 u34 34),(R (R Z7344 u75 75) u89 89),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3454,Z4718⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5007,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,(R Z7046 u74 74),Z1374,Z1374⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z7483 u119 119),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3820⟩,⟨⟨(R Z480 u9 9),(R Z6714 u74 74),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1559 96),(R Z7153 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z3005,(R Z7604 u83 83),Z3005,Z3005⟩,Z4118⟩,⟨⟨(R u111 Z765 111),Z6805,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1905,(R Z7264 u74 74),Z1905,Z1905⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7792 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4430⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6915 u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u111 Z2232 111),(R Z7374 u75 75),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3514,Z4913⟩⟩,⟨⟨⟨Z287,Z5042,Z287,Z287⟩,⟨(R u32 Z1424 32),(R Z7067 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7514 u89 89),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3861⟩,⟨⟨Z591,Z6741,Z591,Z591⟩,⟨(R u96 Z1601 96),(R (R (R Z7183 u74 74) u75 75) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z3074 u52 52),(R (R Z7627 u83 83) u119 119),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4206⟩,⟨⟨(R u50 Z901 50),(R Z6837 u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1990,(R Z7290 u74 74),Z1990,Z1990⟩,⟨Z3337,(R Z7828 u119 119),Z3337,Z3337⟩,Z4502⟩,⟨⟨Z1201,(R Z6946 u83 83),Z1201,Z1201⟩,⟨Z2313,(R Z7397 u75 75),Z2313,Z2313⟩,Z3575,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4968,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6987 u89 89) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2352 48),(R Z7435 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3665⟩,⟨⟨Z336,Z5443,Z336,Z336⟩,⟨(R u21 Z1483 21),(R (R Z7096 u83 83) u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2865 u52 52),(R Z7547 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3982⟩,⟨⟨Z654,(R Z6765 u75 75),Z654,Z654⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7208 u74 74),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z3147,(R (R Z7714 u89 89) u119 119),Z3147,Z3147⟩,Z4302⟩,⟨⟨Z997,(R Z6875 u118 118),Z997,Z997⟩,⟨(R Z2130 u97 97),(R Z7317 u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3427,Z4646⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4992,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7027 u118 118) u119 119),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7464 u119 119),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3724⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z6117 u83 83),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1531 32),Z7138,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u50 Z2966 50),(R (R Z7581 u83 83) u89 89),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4066⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z6788 u118 118),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1825,(R (R Z7240 u74 74) u89 89),Z1825,Z1825⟩,⟨Z3211,(R Z7772 u119 119),Z3211,Z3211⟩,Z4378⟩,⟨⟨Z1095,Z6900,Z1095,Z1095⟩,⟨Z2191,(R (R (R Z7349 u75 75) u89 89) u119 119),Z2191,Z2191⟩,Z3462,Z4734⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5013,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1378,(R Z7051 u74 74),Z1378,Z1378⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7487,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3824⟩,⟨⟨Z518,(R Z6720 u89 89),Z518,Z518⟩,⟨(R u32 Z1573 32),(R Z7164 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7609 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4142⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6811 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1920 u97 97),(R Z7269 u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z3320,(R Z7799 u119 119),Z3320,Z3320⟩,Z4450⟩,⟨⟨(R u21 Z1151 21),(R (R Z6919 u75 75) u83 83),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2249 48),(R (R Z7379 u75 75) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3522,Z4924⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5055,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1431 32),Z7073,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u50 Z2747 50),(R Z7519 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3869⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z6746,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1605 96),(R (R Z7187 u74 74) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 Z3080 116),(R Z7631 u83 83),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4226⟩,⟨⟨Z920,(R Z6851 u118 118),Z920,Z920⟩,⟨Z2016,(R (R Z7294 u75 75) u83 83),Z2016,Z2016⟩,⟨Z3352,Z7852,Z3352,Z3352⟩,Z4526⟩,⟨⟨(R u32 Z1216 32),Z6952,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2318 u47 47),Z7403,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3614,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4945,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1232 96),Z6958,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u111 Z2335 111),Z7409,(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3619⟩,⟨⟨Z300,Z5197,Z300,Z300⟩,⟨(R u96 Z1446 96),Z7081,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u50 Z2753 50),(R Z7534 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3876⟩,⟨⟨Z634,(R (R Z6751 u74 74) u83 83),Z634,Z634⟩,⟨(R u32 Z1632 32),(R Z7194 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z3108,(R (R Z7701 u89 89) u119 119),Z3108,Z3108⟩,Z4246⟩,⟨⟨Z941,Z6856,Z941,Z941⟩,⟨(R u48 Z2038 48),(R (R Z7302 u75 75) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3384,Z4546⟩⟩,⟨⟨⟨Z141,Z4974,Z141,Z141⟩,⟨Z1310,Z7001,Z1310,Z1310⟩,⟨(R u48 Z2363 48),(R Z7441 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3697⟩,⟨⟨Z352,Z5513,Z352,Z352⟩,⟨Z1508,(R (R Z7103 u83 83) u119 119),Z1508,Z1508⟩,⟨(R u113 Z2927 113),(R (R Z7557 u118 118) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4002⟩,⟨⟨Z667,(R Z6772 u75 75),Z667,Z667⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7214 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z3158,(R (R Z7724 u89 89) u118 118),Z3158,Z3158⟩,Z4326⟩,⟨⟨Z1029,Z6882,Z1029,Z1029⟩,⟨Z2136,(R (R Z7324 u75 75) u83 83),Z2136,Z2136⟩,Z3434,Z4678⟩⟩,⟨⟨⟨Z186,Z4999,Z186,Z186⟩,⟨Z1360,(R Z7033 u119 119),Z1360,Z1360⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z7470 u119 119),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3758⟩,⟨⟨Z472,(R Z6285 u75 75),Z472,Z472⟩,⟨(R u96 Z1546 96),Z7144,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2991,(R (R Z7587 u83 83) u89 89),Z2991,Z2991⟩,Z4090⟩,⟨⟨Z735,Z6797,Z735,Z735⟩,⟨(R u116 (R u98 Z1860 98) 116),(R (R Z7246 u74 74) u89 89),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u111 Z3249 111),(R Z7778 u119 119),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4402⟩,⟨⟨(R u21 Z1105 21),(R (R Z6906 u74 74) u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2209,(R (R Z7365 u75 75) u118 118),Z2209,Z2209⟩,Z3495,Z4904⟩⟩,⟨⟨⟨Z263,Z5020,Z263,Z263⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R Z7057 u75 75) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u116 Z2672 116),(R Z7494 u83 83),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3831⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6731 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z7172,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z3046,(R Z7615 u83 83),Z3046,Z3046⟩,Z4170⟩,⟨⟨Z883,(R Z6817 u83 83),Z883,Z883⟩,⟨(R Z1950 u34 34),(R Z7275 u74 74),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z3325,(R Z7812 u119 119),Z3325,Z3325⟩,Z4474⟩,⟨⟨(R u21 Z1164 21),(R Z6931 u75 75),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2260 48),(R (R Z7390 u75 75) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3555,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4949,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1241 96),(R (R Z6966 u83 83) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2339,(R Z7415 u83 83),Z2339,Z2339⟩,Z3647⟩,⟨⟨Z320,Z5235,Z320,Z320⟩,⟨(R u96 Z1456 96),Z7087,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2796,Z7538,Z2796,Z2796⟩,Z3882⟩,⟨⟨Z646,(R Z6757 u74 74),Z646,Z646⟩,⟨(R u96 Z1645 96),(R Z7199 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7705 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4266⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6861,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2083,(R (R Z7307 u75 75) u83 83),Z2083,Z2083⟩,Z3397,Z4582⟩⟩,⟨⟨⟨Z155,Z4981,Z155,Z155⟩,⟨Z1316,Z7009,Z1316,Z1316⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7454,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3704⟩,⟨⟨Z359,Z5658,Z359,Z359⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7119 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2946,(R Z7561 u119 119),Z2946,Z2946⟩,Z4026⟩,⟨⟨Z671,(R Z6777 u75 75),Z671,Z671⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7220 u74 74) u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z3182,(R (R Z7728 u89 89) u119 119),Z3182,Z3182⟩,Z4346⟩,⟨⟨(R u116 Z1035 116),Z6887,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2155,(R (R Z7329 u75 75) u83 83),Z2155,Z2155⟩,Z3447,Z4702⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5003,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1368,(R (R Z7042 u74 74) u89 89),Z1368,Z1368⟩,⟨(R u113 Z2515 113),(R Z7480 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩,⟨⟨Z477,Z6391,Z477,Z477⟩,⟨(R u96 Z1556 96),Z7149,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2997 u114 114),(R (R Z7601 u83 83) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4106⟩,⟨⟨(R Z748 u47 47),(R Z6802 u119 119),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7261 u74 74) u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7788 u118 118),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4418⟩,⟨⟨(R Z1142 u85 85),(R (R Z6912 u74 74) u118 118),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u111 Z2226 111),(R Z7370 u75 75),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3505,Z4909⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5033,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1418 32),(R (R Z7063 u75 75) u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7499 u83 83),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3855⟩,⟨⟨Z567,(R Z6737 u89 89),Z567,Z567⟩,⟨(R u32 Z1582 32),(R (R Z7179 u74 74) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z3050,(R (R Z7624 u83 83) u118 118),Z3050,Z3050⟩,Z4194⟩,⟨⟨Z897,(R (R Z6834 u89 89) u118 118),Z897,Z897⟩,⟨Z1978,(R (R Z7286 u74 74) u118 118),Z1978,Z1978⟩,⟨Z3331,(R (R Z7823 u118 118) u119 119),Z3331,Z3331⟩,Z4490⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z6941 u118 118),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2301,(R (R Z7394 u75 75) u119 119),Z2301,Z2301⟩,Z3561,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4958,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1247 96),(R Z6983 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2349 48),(R Z7420 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3658⟩,⟨⟨Z332,Z5355,Z332,Z332⟩,⟨(R u21 Z1471 21),Z7092,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2812 u51 51),Z7543,(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3886⟩,⟨⟨Z651,(R Z6762 u74 74),Z651,Z651⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7204 u74 74) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z3134,(R Z7710 u89 89),Z3134,Z3134⟩,Z4290⟩,⟨⟨Z991,Z6866,Z991,Z991⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7313 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3418,Z4630⟩⟩,⟨⟨⟨Z159,Z4986,Z159,Z159⟩,⟨Z1333,(R Z7017 u118 118),Z1333,Z1333⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7460,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3710⟩,⟨⟨Z380,Z5723,Z380,Z380⟩,⟨(R u32 Z1522 32),(R (R Z7124 u89 89) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u50 Z2963 50),Z7566,(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z4054⟩,⟨⟨Z695,(R Z6782 u89 89),Z695,Z695⟩,⟨(R Z1815 u97 97),(R (R Z7225 u74 74) u83 83),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7732 u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4366⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z6896 u118 118),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u98 Z2170 98),(R (R Z7345 u75 75) u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3456,Z4722⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5009,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1375,(R (R Z7048 u74 74) u118 118),Z1375,Z1375⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7484 u119 119),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3821⟩,⟨⟨(R Z481 u9 9),(R Z6715 u75 75),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1560 96),(R Z7154 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z3006,(R Z7605 u83 83),Z3006,Z3006⟩,Z4130⟩,⟨⟨(R u111 Z766 111),(R (R Z6807 u83 83) u89 89),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1911,(R Z7265 u74 74),Z1911,Z1911⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7795,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4438⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z6916 u74 74),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z7375 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3515,Z4921⟩⟩,⟨⟨⟨Z288,Z5044,Z288,Z288⟩,⟨(R u32 Z1425 32),Z7068,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2724 113),(R Z7515 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3864⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R Z6743 u118 118),(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,⟨(R u96 Z1602 96),(R (R (R Z7184 u74 74) u75 75) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z3075,(R (R Z7628 u83 83) u119 119),Z3075,Z3075⟩,Z4210⟩,⟨⟨(R u50 Z902 50),(R Z6838 u89 89),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1993,(R Z7291 u74 74),Z1993,Z1993⟩,⟨Z3339,(R (R Z7844 u118 118) u119 119),Z3339,Z3339⟩,Z4506⟩,⟨⟨(R u32 Z1206 32),(R Z6948 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2314,(R Z7398 u83 83),Z2314,Z2314⟩,Z3589,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4969,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6988 u89 89) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2359 48),(R Z7436 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3666⟩,⟨⟨Z346,Z5449,Z346,Z346⟩,⟨(R u21 Z1484 21),(R Z7098 u83 83),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2866 u52 52),(R Z7548 u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3986⟩,⟨⟨Z658,(R (R Z6766 u75 75) u83 83),Z658,Z658⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7210 u74 74) u118 118),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z3152,(R Z7715 u89 89),Z3152,Z3152⟩,Z4310⟩,⟨⟨(R Z1014 u52 52),(R Z6877 u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2131 u97 97),(R Z7318 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3428,Z4650⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4994,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1355 u89 89),(R Z7029 u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u111 Z2453 111),Z7465,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3733⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z6119 u83 83),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1532 32),(R Z7140 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2975,(R (R (R Z7583 u83 83) u89 89) u118 118),Z2975,Z2975⟩,Z4070⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z6789 u119 119),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z7241 u74 74) u89 89),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z3222,Z7773,Z3222,Z3222⟩,Z4382⟩,⟨⟨(R u21 Z1096 21),(R (R Z6901 u74 74) u75 75),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2193,(R (R Z7350 u75 75) u89 89),Z2193,Z2193⟩,Z3463,Z4737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5015,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1380,(R Z7052 u74 74),Z1380,Z1380⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7488,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3825⟩,⟨⟨Z519,Z6722,Z519,Z519⟩,⟨(R u32 Z1574 32),(R Z7166 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7610 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4146⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6813 u83 83) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1922 u97 97),(R Z7270 u74 74),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z3321,Z7800,Z3321,Z3321⟩,Z4454⟩,⟨⟨(R u21 Z1152 21),(R (R Z6921 u75 75) u89 89),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2253 48),(R Z7381 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3524,Z4925⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5058,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1432 32),Z7074,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2748,(R Z7520 u89 89),Z2748,Z2748⟩,Z3870⟩,⟨⟨Z618,Z6747,Z618,Z618⟩,⟨(R u96 Z1606 96),(R Z7188 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u116 Z3087 116),(R Z7632 u83 83),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4230⟩,⟨⟨(R Z930 u66 66),(R Z6852 u119 119),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u111 Z2018 111),(R (R Z7296 u75 75) u89 89),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3357,Z4530⟩,⟨⟨(R u32 Z1218 32),(R Z6954 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2319 u47 47),Z7404,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3615,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4946,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1235 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u111 Z2336 111),Z7410,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3620⟩,⟨⟨Z308,Z5208,Z308,Z308⟩,⟨(R u96 Z1450 96),(R Z7082 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2754,(R Z7535 u119 119),Z2754,Z2754⟩,Z3879⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6753 u74 74) u89 89),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R Z7195 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z3109,(R Z7702 u89 89),Z3109,Z3109⟩,Z4250⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6858 u118 118),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u48 Z2039 48),(R (R Z7303 u75 75) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3385,Z4550⟩⟩,⟨⟨⟨Z152,Z4976,Z152,Z152⟩,⟨Z1312,Z7002,Z1312,Z1312⟩,⟨(R u48 Z2364 48),(R Z7442 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3699⟩,⟨⟨Z353,Z5524,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7104 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2930 113),(R Z7558 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4010⟩,⟨⟨Z668,(R (R Z6774 u75 75) u118 118),Z668,Z668⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7216 u74 74) u83 83) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z3179,(R (R Z7725 u89 89) u118 118),Z3179,Z3179⟩,Z4330⟩,⟨⟨(R u116 Z1030 116),Z6883,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2143,(R (R Z7325 u75 75) u83 83),Z2143,Z2143⟩,Z3439,Z4682⟩⟩,⟨⟨⟨Z187,Z5000,Z187,Z187⟩,⟨Z1362,(R Z7038 u74 74),Z1362,Z1362⟩,⟨(R u113 Z2511 113),Z7472,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨Z473,(R Z6287 u75 75),Z473,Z473⟩,⟨(R u96 Z1547 96),Z7145,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2993 u114 114),(R Z7597 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4094⟩,⟨⟨Z741,Z6798,Z741,Z741⟩,⟨Z1871,(R Z7257 u74 74),Z1871,Z1871⟩,⟨Z3250,Z7780,Z3250,Z3250⟩,Z4406⟩,⟨⟨Z1121,(R Z6908 u74 74),Z1121,Z1121⟩,⟨(R Z2210 u47 47),(R (R Z7366 u75 75) u119 119),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3500,Z4905⟩⟩,⟨⟨⟨Z267,Z5029,Z267,Z267⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z7059 u75 75),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u116 Z2673 116),(R (R Z7496 u83 83) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3832⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6732 u75 75),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z7174 u74 74) u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z3047,(R Z7616 u83 83),Z3047,Z3047⟩,Z4182⟩,⟨⟨Z894,(R Z6830 u89 89),Z894,Z894⟩,⟨(R u98 Z1957 98),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3326,(R Z7813 u119 119),Z3326,Z3326⟩,Z4478⟩,⟨⟨Z1167,Z6932,Z1167,Z1167⟩,⟨(R u48 Z2261 48),(R (R Z7391 u75 75) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3557,Z4930⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4950,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u96 Z1242 96),(R Z6968 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2340,(R Z7416 u83 83),Z2340,Z2340⟩,Z3649⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5241,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z7088,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2797,Z7539,Z2797,Z2797⟩,Z3883⟩,⟨⟨Z647,(R (R Z6759 u74 74) u118 118),Z647,Z647⟩,⟨(R u96 Z1648 96),(R Z7200 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7707 u89 89) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4270⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6862,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2084,(R (R Z7309 u75 75) u89 89),Z2084,Z2084⟩,Z3412,Z4586⟩⟩,⟨⟨⟨Z156,Z4982,Z156,Z156⟩,⟨Z1317,(R Z7012 u119 119),Z1317,Z1317⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7456 u118 118),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3706⟩,⟨⟨Z360,Z5661,Z360,Z360⟩,⟨Z1519,(R Z7120 u89 89),Z1519,Z1519⟩,⟨Z2958,(R Z7562 u119 119),Z2958,Z2958⟩,Z4034⟩,⟨⟨Z676,(R Z6778 u75 75),Z676,Z676⟩,⟨Z1798,(R (R (R Z7222 u74 74) u83 83) u118 118),Z1798,Z1798⟩,⟨Z3184,(R (R Z7729 u89 89) u119 119),Z3184,Z3184⟩,Z4350⟩,⟨⟨(R Z1036 u83 83),(R Z6888 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z2158 u34 34),(R (R Z7330 u75 75) u83 83),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3451,Z4706⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5004,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1369,(R Z7044 u74 74),Z1369,Z1369⟩,⟨(R u113 Z2517 113),(R Z7481 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3764⟩,⟨⟨Z478,Z6395,Z478,Z478⟩,⟨(R u96 Z1557 96),Z7150,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2998 u114 114),(R Z7602 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4110⟩,⟨⟨(R Z749 u47 47),Z6803,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7262 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7790 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4422⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6913 u74 74) u119 119),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u111 Z2227 111),(R (R Z7372 u75 75) u118 118),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3506,Z4910⟩⟩,⟨⟨⟨Z282,Z5035,Z282,Z282⟩,⟨(R u32 Z1419 32),(R (R Z7064 u75 75) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7500 u83 83),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3856⟩,⟨⟨Z588,Z6739,Z588,Z588⟩,⟨(R u96 Z1599 96),(R (R Z7180 u74 74) u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z3051,(R (R Z7625 u83 83) u118 118),Z3051,Z3051⟩,Z4198⟩,⟨⟨(R u50 Z898 50),(R (R Z6835 u89 89) u119 119),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1980,(R (R Z7287 u74 74) u119 119),Z1980,Z1980⟩,⟨Z3333,(R Z7825 u118 118),Z3333,Z3333⟩,Z4494⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6944,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2304,(R Z7395 u75 75),Z2304,Z2304⟩,Z3564,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4966,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1255,(R Z6984 u89 89),Z1255,Z1255⟩,⟨(R u48 Z2350 48),(R Z7421 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3661⟩,⟨⟨Z334,Z5430,Z334,Z334⟩,⟨(R u21 Z1474 21),Z7093,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7544,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3974⟩,⟨⟨Z652,(R Z6763 u74 74),Z652,Z652⟩,⟨(R u98 Z1749 98),(R Z7206 u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z3135,(R Z7711 u89 89),Z3135,Z3135⟩,Z4294⟩,⟨⟨Z992,Z6868,Z992,Z992⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7315 u75 75) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3422,Z4634⟩⟩,⟨⟨⟨Z160,Z4988,Z160,Z160⟩,⟨Z1348,(R Z7018 u119 119),Z1348,Z1348⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7461,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3716⟩,⟨⟨Z385,Z5733,Z385,Z385⟩,⟨(R u32 Z1523 32),(R Z7125 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u50 Z2964 50),(R (R Z7579 u83 83) u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4058⟩,⟨⟨Z697,Z6784,Z697,Z697⟩,⟨(R Z1817 u97 97),(R (R Z7226 u74 74) u83 83),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),Z7769,(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,Z4370⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z6897 u119 119),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z7346 u75 75) u89 89),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3458,Z4726⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5010,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R (R Z7049 u74 74) u119 119),Z1376,Z1376⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7485 u119 119),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3822⟩,⟨⟨(R Z483 u9 9),Z6717,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1561 96),Z7157,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z3009,(R (R Z7607 u83 83) u118 118),Z3009,Z3009⟩,Z4134⟩,⟨⟨(R u111 Z770 111),(R Z6809 u83 83),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R Z1918 u97 97),(R (R Z7267 u74 74) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z3317,Z7796,Z3317,Z3317⟩,Z4442⟩,⟨⟨Z1148,(R Z6917 u75 75),Z1148,Z1148⟩,⟨(R u48 Z2243 48),(R Z7376 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3519,Z4922⟩⟩,⟨⟨⟨Z289,Z5046,Z289,Z289⟩,⟨(R u32 Z1426 32),(R Z7069 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R Z7517 u89 89) u118 118),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩,Z3866⟩,⟨⟨(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R Z6744 u119 119),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1603 96),(R (R Z7185 u74 74) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z3077 u52 52),(R (R Z7629 u83 83) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4214⟩,⟨⟨(R u50 Z903 50),Z6848,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1996,(R Z7292 u74 74),Z1996,Z1996⟩,⟨Z3341,(R Z7847 u118 118),Z3341,Z3341⟩,Z4510⟩,⟨⟨(R u32 Z1210 32),Z6950,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2315,(R Z7400 u89 89),Z2315,Z2315⟩,Z3595,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4971,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6989 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2360 48),(R Z7437 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3668⟩,⟨⟨Z347,Z5453,Z347,Z347⟩,⟨Z1485,(R Z7099 u83 83),Z1485,Z1485⟩,⟨(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128),Z7549,(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128),(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128)⟩,Z3990⟩,⟨⟨Z660,(R (R Z6768 u75 75) u89 89),Z660,Z660⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7211 u74 74) u119 119),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z3153,(R Z7716 u89 89),Z3153,Z3153⟩,Z4314⟩,⟨⟨(R Z1015 u52 52),(R Z6878 u119 119),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z2133 u97 97),(R Z7319 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3430,Z4654⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4995,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7030 u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2461 48),Z7466,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3735⟩,⟨⟨(R u65 Z450 65),(R Z6175 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1533 32),(R Z7141 u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2984,(R (R (R Z7584 u83 83) u89 89) u119 119),Z2984,Z2984⟩,Z4074⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6792,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R Z3234 u47 47),Z7774,(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4386⟩,⟨⟨(R u21 Z1100 21),(R Z6902 u74 74),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2203,(R (R Z7351 u75 75) u89 89),Z2203,Z2203⟩,Z3464,Z4743⟩⟩,⟨⟨⟨Z247,Z5016,Z247,Z247⟩,⟨Z1383,(R Z7053 u75 75),Z1383,Z1383⟩,⟨(R u113 Z2615 113),(R (R Z7490 u83 83) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3828⟩,⟨⟨Z522,(R Z6726 u118 118),Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z7167 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z3031,(R Z7611 u83 83),Z3031,Z3031⟩,Z4154⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6814 u83 83) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1923 u97 97),(R Z7271 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3322,Z7801,Z3322,Z3322⟩,Z4462⟩,⟨⟨(R u21 Z1159 21),(R (R Z6927 u75 75) u118 118),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2254 48),(R Z7382 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3525,Z4926⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5091,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1440 96),Z7075,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2749,(R Z7521 u89 89),Z2749,Z2749⟩,Z3873⟩,⟨⟨Z621,(R (R Z6748 u74 74) u75 75),Z621,Z621⟩,⟨(R u96 Z1607 96),(R (R Z7189 u74 74) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 Z3093 116),(R Z7697 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4234⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z6853,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u111 Z2021 111),(R Z7298 u75 75),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3372,Z4534⟩,⟨⟨(R u32 Z1219 32),(R Z6955 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2332 111),(R Z7406 u118 118),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3616,Z4942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28108 ok28108)
