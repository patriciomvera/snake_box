import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s32381 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 9076599809669085937690) (lf 90117)) (node (lf 3154436111) (lf 7822176178857304195102) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629963) (lf 7896134305132256542774) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 1107983372787269665) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 7527028265980833103888) (lf 8707664934791293583398) (lf 13892968591)) (node (lf 16443154597) (lf 7527055300772736909352) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 8043735291414593568844) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528305913909) (lf 7748308127873434304524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073885339) (lf 9371657641756916432920) (lf 1108013059601662020) (lf 120409073885339)) (node (lf 103916399648923) (lf 7895990184446622285868) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072629275) (lf 1157507577135939598) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302006923448) (lf 8559982882616152113166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11544101029) (lf 6862963500321660567580) (lf 11544101029) (lf 11544101029)) (node (lf 1564857) (lf 7822320302841473335342) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 945844442769276954) (lf 14966972575) (lf 14966972575)) (node (lf 1056881) (lf 6125057705276382412822) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2751668241) (lf 3375481) (lf 6567788577942053109796) (lf 2751668241)) (node (lf 3288670225) (lf 8043600158137004769310) (lf 3288670225) (lf 3288670225)) (node (lf 12322848423588720623630) (lf 8043681238323460374586) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1135037413930401964) (lf 135247849619489) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 936845490254913676) (lf 6862999522521609830416) (lf 9224281855247157641254) (lf 936845490254913676)) (node (lf 101717107957911) (lf 9150404808059149271080) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470487) (lf 9298122900026426048596) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117027414004367540) (lf 6567788564747913576460) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14832345243) (lf 7379517368183718068248) (lf 9224480033421971603530) (lf 14832345243)) (node (lf 8389107771) (lf 9371765739143089799212) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 1157536164438687758) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578857179) (lf 747675608032788494) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 57727112241189) (lf 7600869292068403839004) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734143692805) (lf 9372026949020989390894) (lf 46734143692805) (lf 46734143692805)) (node (lf 1810649) (lf 90164517175329) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 801723201607843862) (lf 3424537) (lf 3424537)))) (node (node (node (lf 614411) (lf 3441023) (lf 9224173767756588924964) (lf 614411)) (node (lf 3624304691) (lf 9298059819944828796958) (lf 3624304691) (lf 3624304691)) (node (lf 5436448785) (lf 9371909862027747311674) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262452797614) (lf 1157559258746617938) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 47282624118807) (lf 9297996761853464100880) (lf 1044932977064706098) (lf 47282624118807)) (node (lf 3825655849) (lf 9298059825442386935848) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 9372063014101892137072) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672183) (lf 945832893065232396) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798358) (lf 8043681219631762702360) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 8043699245025388494892) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 747686058896179222) (lf 8389369933) (lf 8389369933)) (node (lf 68727329235005) (lf 909805195021025294) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1044936280432255142) (lf 9297996768450533867548) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7047094345) (lf 7822338320538517733428) (lf 7047094345) (lf 7047094345)) (node (lf 15638257831) (lf 801732001794506790) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 8707773012386257649686) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112161729937549) (lf 6862891436130552741904) (lf 9002956954059747770404) (lf 112161729937549)) (node (lf 93091568025198314593337380) (lf 8855419026968287068190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5772050515) (lf 7896161336625625464904) (lf 5772050515) (lf 5772050515)) (node (lf 132507057856689) (lf 1157562559697469558) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972878685320454294) (lf 9298140877041540218896) (lf 8707908135768241799218) (lf 972878685320454294)) (node (lf 12416524441) (lf 9371900844932887904296) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 738678858970333196) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 5682272792713718054926) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 7600770212876601507868) (lf 270353) (lf 270353)) (node (lf 17114325179) (lf 7527082325669036064814) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 1107967979624341526) (lf 8523604059) (lf 8523604059)) (node (lf 14093889002893577470014) (lf 9076743918260092289038) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 59926403915789) (lf 9298086840443081441308) (lf 59926403915789) (lf 59926403915789)) (node (lf 49483258355722) (lf 7527109351664846848054) (lf 49483258355722) (lf 49483258355722)) (node (lf 136905372803241) (lf 1157552658723962918) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440961) (lf 9002749782979330211866) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 565253) (lf 3440993) (lf 1044919782925172762) (lf 565253)) (node (lf 12819226791) (lf 6862963501421172195358) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629901) (lf 9298113876334496874550) (lf 130306960629901) (lf 130306960629901)) (node (lf 68177238007852) (lf 1157562555134066738) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 26939175854093) (lf 9150341744470226436112) (lf 909818389160558630) (lf 26939175854093)) (node (lf 65424767508531) (lf 9150368779262130241576) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206611) (lf 9298276018015710412876) (lf 134705007206611) (lf 134705007206611)) (node (lf 65978550091828) (lf 6051225687487578062860) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 981886983952629915) (lf 6715389545532692463640) (lf 1126029657402867780) (lf 981886983952629915)) (node (lf 138001528610995) (lf 7527082324569524437036) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733439179) (lf 1157515273717448718) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827377979451) (lf 9224065669270903930894) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30239724216359) (lf 7895981168451274506268) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548473) (lf 9371864819434403758126) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 1062938033081122842) (lf 761945) (lf 761945)) (node (lf 2105585) (lf 7748371183765775745046) (lf 2105585) (lf 2105585)))) (node (node (node (lf 39584029343748) (lf 3473785) (lf 8560036937906308562980) (lf 39584029343748)) (node (lf 11879702697) (lf 7896044219945569435678) (lf 11879702697) (lf 11879702697)) (node (lf 14966972619) (lf 9371846811632964010042) (lf 14966972619) (lf 14966972619)) (node (lf 16175161519) (lf 945866981079924810) (lf 16175161519) (lf 16175161519))) (node (node (lf 14295670941) (lf 9371756716550672252944) (lf 9076743931454231822374) (lf 14295670941)) (node (lf 135802505322675) (lf 7527109343968265453608) (lf 135802505322675) (lf 135802505322675)) (node (lf 7986667543) (lf 9372081013107238862932) (lf 7986667543) (lf 7986667543)) (node (lf 69827109511255) (lf 8560036924712169029644) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8117414157133615939724) (lf 8043600154838469885976) (lf 9224435001823744327762) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 7822257251347178405932) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 1044923633766301710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501134042) (lf 8707610878401625505806) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7046766629) (lf 7822239228152575868956) (lf 7046766629) (lf 7046766629)) (node (lf 41786274258948) (lf 7379517383576880857140) (lf 41786274258948) (lf 41786274258948)) (node (lf 1777873) (lf 945846087204503585) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 8707664925995200561174) (lf 3391773) (lf 3391773)))) (node (node (node (lf 24740957921293) (lf 5756068777307456864272) (lf 1062939679261229092) (lf 24740957921293)) (node (lf 133602945179827) (lf 7896134291938117009438) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 9371927876426256826426) (lf 14027448525) (lf 14027448525)) (node (lf 1144042963649282222) (lf 1157559260223012968) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 12282175639) (lf 7896107262643771342864) (lf 1125997771565334578) (lf 12282175639)) (node (lf 3825639449) (lf 7896125290236420390952) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 88521021857818) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421719) (lf 1107962482066489356) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 105014032031895) (lf 9371864807339775852568) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341807) (lf 8043708252224643252268) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1157522970835828758) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792886373586534460) (lf 1098956382189158414) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959791627) (lf 7896107269240841109532) (lf 3959791627) (lf 3959791627)) (node (lf 127557846040777) (lf 7822347327737772490804) (lf 127557846040777) (lf 127557846040777)) (node (lf 1908841) (lf 91268122705958) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 9076743922658138800150) (lf 3424565) (lf 3424565)))) (node (node (node (lf 25840603766799) (lf 7822122127965194256400) (lf 9076843009546522525732) (lf 25840603766799)) (node (lf 12416622771) (lf 9298239963929923944478) (lf 12416622771) (lf 12416622771)) (node (lf 133605361361107) (lf 9371900862525073948744) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 6124958620587021942796) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859676187) (lf 9372080975723843518480) (lf 9224434984231558283314) (lf 50029859676187)) (node (lf 4094124083) (lf 9298122875837170237480) (lf 4094124083) (lf 4094124083)) (node (lf 9150562459341049888920) (lf 141296639967244) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 66528440295513) (lf 7453160223793056235534) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319057) (lf 9297870667660967264284) (lf 1319057) (lf 1319057)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 738678859909857306) (lf 6376054815) (lf 6376054815)) (node (lf 17114816759) (lf 9076861011850404134926) (lf 17114816759) (lf 17114816759))) (node (node (lf 103915460010125) (lf 9371900838335818137628) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656686547147) (lf 8855274924974350483510) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117024664621465768) (lf 1157560355305472038) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3547567) (lf 747682205102555162) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1237135) (lf 3539297) (lf 1125984577425801242) (lf 1237135)) (node (lf 1450033) (lf 7379481342685233922078) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815628) (lf 9371909859828724056118) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127639757) (lf 115459526115396) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5436219409) (lf 7600833256674315042832) (lf 1098969576328691750) (lf 5436219409)) (node (lf 65424633258023) (lf 7527082322370501181480) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482325) (lf 9371909873022863589454) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576181) (lf 738667309266403340) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129237069837) (lf 6862972505321892069400) (lf 8560235117180634153034) (lf 51129237069837)) (node (lf 1126004373065261234) (lf 8043591158634331406380) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733373595) (lf 1157516373229092878) (lf 121510733373595) (lf 121510733373595)) (node (lf 69277555056698) (lf 7453223274187839537166) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 100617059377319) (lf 7527055294175667142684) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 9298113871936450363438) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 1157560354500165658) (lf 729169) (lf 729169)) (node (lf 3514795) (lf 6567788570245471715350) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1812045835) (lf 3391869) (lf 9224119724561060380708) (lf 1812045835)) (node (lf 11879686289) (lf 9297996769550045495326) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 9371864826031473524794) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114734799) (lf 1157554860163170378) (lf 17114734799) (lf 17114734799))) (node (node (lf 14228553884) (lf 7379535378184181071888) (lf 9076843010646034153510) (lf 14228553884)) (node (lf 135802505322663) (lf 9150422822457658785832) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068499) (lf 9372062999808240975958) (lf 135804653068499) (lf 135804653068499)) (node (lf 69277286588502) (lf 7453286323483111211020) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 52228882915351) (lf 8043618169236979400728) (lf 9224480052113669275756) (lf 52228882915351)) (node (lf 12685107373) (lf 7527172396562072010796) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1107963581577830414) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9298289549712696230074) (lf 801718803561332750) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 128104984289447) (lf 9371765730346996776988) (lf 128104984289447) (lf 128104984289447)) (node (lf 5772001352) (lf 7600896326860307644468) (lf 5772001352) (lf 5772001352)) (node (lf 1712289) (lf 1062939682818326564) (lf 1712289) (lf 1712289)) (node (lf 3522845) (lf 909809593067536406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2804103266384421666820) (lf 7600743184681767469072) (lf 7748542328248197529636) (lf 2804103266384421666820)) (node (lf 133053122248883) (lf 7896161313535881281566) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 9298276008120105762874) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132188794928) (lf 1157562558757945448) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14429708439) (lf 9371846788543219826704) (lf 9002920932959310135346) (lf 14429708439)) (node (lf 8120639513) (lf 7896134297435675148328) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 137449759055994) (lf 5973286937) (lf 5973286937)) (node (lf 140204310192311) (lf 9002920912068589207564) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7010483411371519295630) (lf 9371927857734559154200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228309023) (lf 9371900847131911159852) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1157536164975558678) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 8560199055398266290190) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3892674570) (lf 9371846795140289593372) (lf 3892674570) (lf 3892674570)) (node (lf 127557846040777) (lf 8043735278220454035508) (lf 127557846040777) (lf 127557846040777)) (node (lf 66527500509225) (lf 1157536166049300518) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 9003074039953478221846) (lf 3522871) (lf 3522871)))) (node (node (node (lf 207182076607324170) (lf 6346391609265000529936) (lf 9224434976534976888868) (lf 207182076607324170)) (node (lf 134702322573477) (lf 6862963506918730334248) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055538446547) (lf 9298122893429356281928) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880243) (lf 7748272099076415275020) (lf 16577880243) (lf 16577880243))) (node (node (lf 32437673615371) (lf 8043483061248158040088) (lf 1098989367538040900) (lf 32437673615371)) (node (lf 4228341787) (lf 9372026945722454507560) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978123) (lf 1044923633632083980) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 9076473702282449567758) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29140078338053) (lf 7527028272577902870556) (lf 29140078338053) (lf 29140078338053)) (node (lf 516157) (lf 7600896323561772761134) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 1157516374034399258) (lf 14967070935) (lf 14967070935)) (node (lf 17114816703) (lf 9224480000436622770190) (lf 17114816703) (lf 17114816703))) (node (node (lf 846773498580074636) (lf 8855419025868775440412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928820162635) (lf 7896107283534492270646) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941739) (lf 909824992068845618) (lf 1941739) (lf 1941739)) (node (lf 3539279) (lf 8707610884998695272474) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1677860869) (lf 3457393) (lf 9076707896060143026202) (lf 1677860869)) (node (lf 7583703087) (lf 7379517371482252951582) (lf 7583703087) (lf 7583703087)) (node (lf 5436465167) (lf 9372062982216054931510) (lf 5436465167) (lf 5436465167)) (node (lf 139104127393965) (lf 129753177489476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114910844559501) (lf 7379481334988652527632) (lf 8560199068592405823526) (lf 114910844559501)) (node (lf 93696104730989123407855654) (lf 7379517376979811090472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254355) (lf 9372062995410194464846) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641074869) (lf 8707601870102859120652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280076) (lf 7527082313574408159256) (lf 9076843030437243453514) (lf 85837127663781805736280076)) (node (lf 1126004372998078618) (lf 7527091331768779194412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 1157522970298957838) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204713140459) (lf 9002749776382260445198) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12282355879) (lf 8043564128240474112028) (lf 12282355879) (lf 12282355879)) (node (lf 2105521) (lf 9371909855430677545006) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 747687708901818404) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 8560036930209727168534) (lf 3440913) (lf 3440913)))) (node (node (node (lf 122891) (lf 3539325) (lf 8560090981101837107236) (lf 122891)) (node (lf 16174686353) (lf 7896107270340352737310) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 8043735281518988918842) (lf 7583965263) (lf 7583965263)) (node (lf 17114652879) (lf 1157560357721391178) (lf 17114652879) (lf 17114652879))) (node (node (lf 47830836387863) (lf 7896044212248988041232) (lf 9076897053841562697766) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 7822320299542938452008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917878962176150) (lf 9372026973210245202010) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69277219209270) (lf 9002812825677532119052) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 34636696838159) (lf 9371783742546483036184) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 9150485875051465343020) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 725164212468531222) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084797) (lf 8707664921597154050062) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 828759099802173604) (lf 7896044218846057807900) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 704590) (lf 7527172400960118521908) (lf 704590) (lf 704590)) (node (lf 1990891) (lf 1125990077601628196) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 1098960780235669526) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112711552868493) (lf 6198808649475800924176) (lf 9076707901557701165092) (lf 112711552868493)) (node (lf 64325255864371) (lf 8043744273325080887326) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 9150503904843137646664) (lf 14027399313) (lf 14027399313)) (node (lf 16175177937) (lf 1157562559026380908) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 9371864802941729341456) (lf 8707809056576439468082) (lf 1253401)) (node (lf 16711622839) (lf 9371873823335123632168) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1157507577001721868) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968232630) (lf 9003056020057410568204) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1318945) (lf 6346391615862070296604) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1062938032812687382) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 9224281842053018107918) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3020201997) (lf 8043699236229295472668) (lf 3020201997) (lf 3020201997)) (node (lf 50032947060747) (lf 9371927873127721943092) (lf 50032947060747) (lf 50032947060747)) (node (lf 65977744687144) (lf 1157540564095877158) (lf 65977744687144) (lf 65977744687144)) (node (lf 3506491) (lf 6567779565245240213530) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11745239183) (lf 7822131135164449013776) (lf 801731997700866086) (lf 11745239183)) (node (lf 16443187381) (lf 7895981175048344272936) (lf 16443187381) (lf 16443187381)) (node (lf 51132995625029) (lf 9372026963314640552008) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 9224011624975863758860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 405355854179819530) (lf 7822131139562495524888) (lf 1062964968028782660) (lf 405355854179819530)) (node (lf 8254873651) (lf 6641611587432091074604) (lf 8254873651) (lf 8254873651)) (node (lf 67626341195803) (lf 1157559254048997388) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905641238745) (lf 6567734522651896659982) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 28590255415300) (lf 8043537106642709839900) (lf 28590255415300) (lf 28590255415300)) (node (lf 1056829) (lf 9150422825756193669166) (lf 1056829) (lf 1056829)) (node (lf 14967038159) (lf 88521021358106) (lf 14967038159) (lf 14967038159)) (node (lf 2105473) (lf 693636810550755350) (lf 2105473) (lf 2105473))) (node (node (lf 1433647) (lf 9372026939125384740892) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9298059833138968330294) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925323) (lf 1044932980890206258) (lf 1925323) (lf 1925323)) (node (lf 3490133) (lf 7453286331179692605466) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 81924) (lf 3539291) (lf 9224173762259030786074) (lf 81924)) (node (lf 11142112670088899641358) (lf 8043537107742221467678) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849485) (lf 9298086854736732602422) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 1107983375673507890) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837191354318991) (lf 7600815242275805528080) (lf 9002812839971183280166) (lf 927837191354318991)) (node (lf 9002857885867424759972) (lf 7822203205952626606120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230532) (lf 9371900864724097204300) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329169461) (lf 8559964867118130970636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 6715371531134182948888) (lf 1126027458379579460) (lf 120409073901723)) (node (lf 138001394393267) (lf 9371729710346070769708) (lf 138001394393267) (lf 138001394393267)) (node (lf 104575551798932480008470554) (lf 725164211931660302) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854496202495295672) (lf 8707556835206096961550) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12080971941) (lf 7527046286976412385308) (lf 12080971941) (lf 12080971941)) (node (lf 1564849) (lf 8855337970971087274030) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 1157540563290570778) (lf 17114587295) (lf 17114587295)) (node (lf 2105599) (lf 6567779563046216957974) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4899151889) (lf 3408249) (lf 747687702660694052) (lf 4899151889)) (node (lf 7583703081) (lf 9297978755151535980574) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 8855337977568157040698) (lf 14027448523) (lf 14027448523)) (node (lf 1135039063399170220) (lf 141303753916484) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 12147990681) (lf 7527082309176361648144) (lf 8560235097389424853030) (lf 12147990681)) (node (lf 135802102669491) (lf 9297978760649094119464) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667603) (lf 9371909876321398472788) (lf 7986667603) (lf 7986667603)) (node (lf 1135041812513849524) (lf 747674508521160716) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 121506572230797) (lf 7600878297068635340824) (lf 8707908153360427843666) (lf 121506572230797)) (node (lf 4094074925) (lf 7379535393577343860780) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 945833992576573454) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578857147) (lf 7453232281387094294542) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 57727649128487) (lf 8043591149838238384156) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412128261) (lf 9372062977818008420398) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810641) (lf 90170758561828) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 7453286328980669349910) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155085) (lf 3473791) (lf 909817289648930852) (lf 1155085)) (node (lf 3892740147) (lf 9371846796239801221150) (lf 3892740147) (lf 3892740147)) (node (lf 7583965257) (lf 8855419042361449857082) (lf 7583965257) (lf 7583965257)) (node (lf 1080992568866095278) (lf 1157560358258262098) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 10671562903) (lf 9371783738148436525072) (lf 1062947375842623538) (lf 10671562903)) (node (lf 3825655833) (lf 9371846801737359360040) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 9372081028500401651824) (lf 5973401673) (lf 5973401673)) (node (lf 136905775440087) (lf 1044912086343778316) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 86441664369572614550798350) (lf 8855337958876459368472) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9298010295745849426076) (lf 9371864818334892130348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 747680010172940310) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 945833992576860174) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1044936280432255140) (lf 9371783744745506291740) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7047159881) (lf 7896125296833490157620) (lf 7047159881) (lf 7047159881)) (node (lf 2023655) (lf 1157522971909570598) (lf 2023655) (lf 2023655)) (node (lf 3522863) (lf 9002920917566147346454) (lf 3522863) (lf 3522863)))) (node (node (node (lf 112161730035853) (lf 7379400270195359711248) (lf 9076743930354720194596) (lf 112161730035853)) (node (lf 11363716799950966136882) (lf 9150566932148176764958) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6040485971) (lf 8855392028460266979400) (lf 6040485971) (lf 6040485971)) (node (lf 9445818463007429755056) (lf 5534662810227242549260) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269787) (lf 9371927853336512643088) (lf 9003056040948131495986) (lf 1269787)) (node (lf 16711622825) (lf 8043744278822639026216) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 747686058225090572) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 6051207674188580175886) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319071) (lf 7822131141761518780444) (lf 1319071) (lf 1319071)) (node (lf 12819292335) (lf 8043591159733843034158) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 1107974029086474262) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634616894) (lf 9224317870850037137422) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318390243469) (lf 9371873816738053865500) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 7822257256844736544822) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 1157554857747251238) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473729) (lf 9076536759274302636058) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 2483134469) (lf 3473761) (lf 1062934181703090202) (lf 2483134469)) (node (lf 11745419407) (lf 7527046288075924013086) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472298815690) (lf 9371900852629469298742) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 61579966644268) (lf 111061479538756) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 3288473615) (lf 9297915697060171284496) (lf 945847186716393510) (lf 3288473615)) (node (lf 65424767508519) (lf 9297942731852075089960) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804051) (lf 9372062994310682837068) (lf 14832804051) (lf 14832804051)) (node (lf 68177573347380) (lf 6125012663782550487052) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 119859250954395) (lf 6862963498122637312024) (lf 1108019656671526980) (lf 119859250954395)) (node (lf 138001528610971) (lf 7600869300864496861228) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139091) (lf 747675606019481614) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727731871803) (lf 6125057700878335901710) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3087335463) (lf 8043555121041219354652) (lf 3087335463) (lf 3087335463)) (node (lf 1548465) (lf 9298086850338686091310) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 1098966830100152346) (lf 761937) (lf 761937)) (node (lf 3416479) (lf 8560027923010472411158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 39585103085572) (lf 3506553) (lf 8707610890496253411364) (lf 39585103085572)) (node (lf 11879702673) (lf 8043618172535514284062) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 7600977394952135344186) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114734823) (lf 1157540566511796298) (lf 17114734823) (lf 17114734823))) (node (node (lf 12080873624) (lf 6863008529720864587792) (lf 9224317884044176670758) (lf 12080873624)) (node (lf 100617327796375) (lf 7600896320263237877800) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 8855419057754612645974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511223) (lf 8707610877302113878028) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302559) (lf 9297978751853001097240) (lf 9076861061328427384936) (lf 1302559)) (node (lf 8389107757) (lf 7896044227642150830124) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 1157552657113350158) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501134010) (lf 9002758783581515202574) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 97318121824421) (lf 7896026204447548293148) (lf 97318121824421) (lf 97318121824421)) (node (lf 46184320770052) (lf 9371765743541136310324) (lf 46184320770052) (lf 46184320770052)) (node (lf 2105561) (lf 1044925284308811812) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 9002812831175090257942) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42333143965709) (lf 6198790635077291409424) (lf 1098968476817063972) (lf 42333143965709)) (node (lf 133603213615283) (lf 8043708244528061857822) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 9150666026733141884986) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 1108013062487457896) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 8043681215233716191248) (lf 7748542335944778924082) (lf 14429659287)) (node (lf 8120639541) (lf 8043699242826365239336) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 141302814277665) (lf 8120901717) (lf 8120901717)) (node (lf 140204310421687) (lf 1125976880844406796) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122606218076311) (lf 7896134288639582126104) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 9371873825534146887724) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 82467935756310) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 1107963581578117134) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959808011) (lf 8043681221830785957916) (lf 3959808011) (lf 3959808011)) (node (lf 14497218761) (lf 7896134304032744914996) (lf 14497218761) (lf 14497218761)) (node (lf 66528037642313) (lf 909818389160312865) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506485) (lf 9224317875248083648534) (lf 3506485) (lf 3506485)))) (node (node (node (lf 43432789811215) (lf 7895909104260166680592) (lf 9224416962136467374116) (lf 43432789811215)) (node (lf 103915996995749) (lf 9372026940224896368670) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130461395) (lf 8043744296414825070664) (lf 119861130461395) (lf 119861130461395)) (node (lf 16443662515) (lf 6567680478356856487948) (lf 16443662515) (lf 16443662515))) (node (node (lf 32437539397643) (lf 5829873772398985314328) (lf 9224471013028577312818) (lf 32437539397643)) (node (lf 8254890043) (lf 9371909852132142661672) (lf 8254890043) (lf 8254890043)) (node (lf 1794139) (lf 909815644810723340) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 7748308128972945932302) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 9371657643955939688476) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9150404811357684154414) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 747682203089248282) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889951) (lf 9224434964440348983310) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 130304812884133) (lf 8855401011470265925660) (lf 130304812884133) (lf 130304812884133)) (node (lf 128657491853515) (lf 9150422830154240180278) (lf 128657491853515) (lf 128657491853515)) (node (lf 1080992019110232232) (lf 1125991177113255974) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457357) (lf 7453232287984164061210) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1368207) (lf 3375473) (lf 7748542322750639390746) (lf 1368207)) (node (lf 3288719405) (lf 8043564129339985739806) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9371927874227233570870) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 115457378631748) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849072140) (lf 7895981161854204739600) (lf 1107976775717650470) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 8043591156435308150824) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269854716114) (lf 9298140911126400680014) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 134706483601589) (lf 7453223273088327909388) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478020867438799962124) (lf 6715425574329711493144) (lf 9076743951245441122378) (lf 10478020867438799962124)) (node (lf 9224227824150620029082) (lf 9371756731943835041836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139035) (lf 801718802353233934) (lf 138003542139035) (lf 138003542139035)) (node (lf 68177976049722) (lf 7748371179367729233934) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 11745435815) (lf 7600842270470639566876) (lf 11745435815) (lf 11745435815)) (node (lf 1515681) (lf 9371900848231422787630) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 1125988427864424474) (lf 663585) (lf 663585)) (node (lf 3547567) (lf 747680006079299606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3416479) (lf 801730898189238308) (lf 106507)) (node (lf 16174686381) (lf 9371783745845017919518) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 8043708259921224646714) (lf 1712209) (lf 1712209)) (node (lf 17114734767) (lf 1157559258209747018) (lf 17114734767) (lf 17114734767))) (node (node (lf 116560313417880) (lf 7527109330774125920272) (lf 9224416963235979001894) (lf 116560313417880)) (node (lf 135802505322647) (lf 9371783751342576058408) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 9372081014206750490710) (lf 122609976631447) (lf 122609976631447)) (node (lf 69277286588470) (lf 7748434228663000907788) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 34636696870927) (lf 8855274908481676066840) (lf 9224480056511715786868) (lf 34636696870927)) (node (lf 12685107357) (lf 7822320301741961707564) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1107974028549603342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9372076526007534436538) (lf 7453286324582622838798) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 128105521160359) (lf 7379535384781250838556) (lf 128105521160359) (lf 128105521160359)) (node (lf 5772001352) (lf 7896044232040197341236) (lf 5772001352) (lf 5772001352)) (node (lf 9445732885817342951584) (lf 1157554857613033508) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 945838390623371286) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2804103272981491433476) (lf 7895891089861657165840) (lf 8560199067492894195748) (lf 2804103272981491433476)) (node (lf 133053390684339) (lf 8043735266125826129950) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 9372062984415078187066) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161131920359472) (lf 1157559260491448428) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 118209782210711) (lf 7600977371862391160848) (lf 9076707909254282559538) (lf 118209782210711)) (node (lf 12416639157) (lf 8043708250025619996712) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 725157614727577612) (lf 8120901657) (lf 8120901657)) (node (lf 135805189939383) (lf 9076707888363561631756) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140627843104918) (lf 9372026936926361485336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 1157540563022135318) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 8707773007988211138574) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3892690954) (lf 7600977378459460927516) (lf 3892690954) (lf 3892690954)) (node (lf 127557846040777) (lf 9371900851529957670964) (lf 127557846040777) (lf 127557846040777)) (node (lf 65978214719560) (lf 945847186716147745) (lf 65978214719560) (lf 65978214719560)) (node (lf 3359035) (lf 9076897045045469675542) (lf 3359035) (lf 3359035)))) (node (node (node (lf 351306060776202250) (lf 6862900443329807499280) (lf 9076897052742051069988) (lf 351306060776202250)) (node (lf 16443154611) (lf 7379472340983537303592) (lf 16443154611) (lf 16443154611)) (node (lf 1744981) (lf 9371909869724328706120) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 8707502790911056789516) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859659787) (lf 6862900447727854010392) (lf 1107996566926999620) (lf 50029859659787)) (node (lf 8254906427) (lf 9298275998224501112872) (lf 8254906427) (lf 8254906427)) (node (lf 67626206978075) (lf 1157552656979132428) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775554793) (lf 9224047654872394416142) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 28590255439909) (lf 7600815248872875294748) (lf 28590255439909) (lf 28590255439909)) (node (lf 516153) (lf 7896044228741662457902) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 801729254693158938) (lf 14967070927) (lf 14967070927)) (node (lf 17114783967) (lf 6051225692985136201750) (lf 17114783967) (lf 17114783967))) (node (node (lf 1062952877965025444) (lf 9150566931048665137180) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551710789) (lf 8043681236124437119030) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 1157536166854606898) (lf 16846266603) (lf 16846266603)) (node (lf 3375445) (lf 9002758790178584969242) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 4899086341) (lf 3482023) (lf 9224317877447106904090) (lf 4899086341)) (node (lf 3288703017) (lf 7600878300367170224158) (lf 3288703017) (lf 3288703017)) (node (lf 5302214671) (lf 9372080996614564446262) (lf 5302214671) (lf 5302214671)) (node (lf 1135039063399416012) (lf 141303082745924) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 936836693155233932) (lf 7527055287578597376016) (lf 8707773021182350671910) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 7822239234749645635624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 9372081009808703979598) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 9002749775282748817420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020239958028) (lf 7822230218754297856024) (lf 9224434997425697816650) (lf 10478164998020239958028)) (node (lf 4094124085) (lf 7600878308063751618604) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356811) (lf 88520216051726) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067229403) (lf 9076536752677232869390) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1035927981531660455) (lf 9297942725255005323292) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105505) (lf 9150566940944269787182) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 747687706754334756) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 8707610882799672016918) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033287691) (lf 3359103) (lf 8707664933691781955620) (lf 5033287691)) (node (lf 1466419) (lf 8043681222930297585694) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 9371900854828492554298) (lf 5436465169) (lf 5436465169)) (node (lf 17114652847) (lf 1157562556744679498) (lf 17114652847) (lf 17114652847))) (node (node (lf 47832447000599) (lf 8043618164838932889616) (lf 9224480013630762303526) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 7896107275837910876200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 9298276025712291807322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672243) (lf 9076599801972504543244) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52228882882575) (lf 7600959361861928157208) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 9371846803936382615596) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1157509776696098838) (lf 6241820749) (lf 6241820749)) (node (lf 68727732019261) (lf 9002812826777043746830) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8560118009301034123428) (lf 8043618171436002656284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 7896107282434980642868) (lf 1646665) (lf 1646665)) (node (lf 16242262246) (lf 1157562554194542628) (lf 16242262246) (lf 16242262246)) (node (lf 3490079) (lf 1107967979624628246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552966797) (lf 6346382602065745772560) (lf 9224281854147646013476) (lf 112711552966797)) (node (lf 64325524299827) (lf 8855401012569777553438) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948497) (lf 9298077857433082495048) (lf 16174948497) (lf 16174948497)) (node (lf 16175177905) (lf 1108019656671526945) (lf 16175177905) (lf 16175177905))) (node (node (lf 10330573028833030774806) (lf 7896134284241535614992) (lf 9002956961756329164850) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 7896161319033439420456) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 725164211797442572) (lf 14564384921) (lf 14564384921)) (node (lf 9150697582724241866934) (lf 9076842996352382992396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270367) (lf 6715326497336932417564) (lf 270367) (lf 270367)) (node (lf 12819325111) (lf 9298276000423524368428) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 1157554856673509398) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 8560235084195285319694) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7315234853) (lf 9371864809538799108124) (lf 7315234853) (lf 7315234853)) (node (lf 50033081278475) (lf 9372026952319524274228) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 1044926379994693665) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 738675005847797786) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13892722831) (lf 7895918111459421437968) (lf 7453286337776762372134) (lf 13892722831)) (node (lf 12685058213) (lf 8043555127638289121320) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158341) (lf 9298276015816687157320) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 6567716507153875517452) (lf 2007157) (lf 2007157))) (node (node (lf 405355854314037258) (lf 7895918115857467949080) (lf 1098993765584617540) (lf 405355854314037258)) (node (lf 67623924949019) (lf 6862972516317008347180) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694859) (lf 1125988426924900364) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360920) (lf 693632412504244238) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517413531813) (lf 9297915703657241051164) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 9297996778346138517550) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 141297579491354) (lf 17114587351) (lf 17114587351)) (node (lf 1056895) (lf 7453178242589612261398) (lf 1056895) (lf 1056895))) (node (node (lf 3288719399) (lf 9372062967922403770396) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947084) (lf 9371846809433940754486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 1157552659529269298) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 7748434236359582302234) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 106501) (lf 3375457) (lf 909811792090791962) (lf 106501)) (node (lf 11879702695) (lf 9150341752166807830558) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 9371873831031705026614) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 1157560356110778418) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 7895963147455695224848) (lf 9076599816266155704358) (lf 1187857)) (node (lf 1499191) (lf 8043564134837543878696) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 8855419052257054507084) (lf 134704738771155) (lf 134704738771155)) (node (lf 68177774944340) (lf 9076473701182937939980) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 102265185861787) (lf 7895963151853741735960) (lf 1099008059235991620) (lf 102265185861787)) (node (lf 138001394393243) (lf 6862999537914772619308) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961242) (lf 1157509776159227918) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 9002704740385986658318) (lf 2056315) (lf 2056315))) (node (node (lf 12081004709) (lf 7600833263271384809500) (lf 12081004709) (lf 12081004709)) (node (lf 1564833) (lf 9150485876150976970798) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 1044923634571608090) (lf 778333) (lf 778333)) (node (lf 2105597) (lf 738672806824542230) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4899282961) (lf 3424633) (lf 7453232293481722200100) (lf 4899282961)) (node (lf 7583703057) (lf 9371765731446508404766) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 9150485882748046737466) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734827) (lf 137449758998596) (lf 17114734827) (lf 17114734827))) (node (node (lf 14295474329) (lf 7600869285471334072336) (lf 8707809049979369701414) (lf 14295474329)) (node (lf 135802102669479) (lf 9371765736944066543656) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151127) (lf 9372026969911710318676) (lf 5839151127) (lf 5839151127)) (node (lf 1135043461982617780) (lf 7453232280287582666764) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12684861581) (lf 7822239225953552613400) (lf 9076843034835289964626) (lf 12684861581)) (node (lf 4094074909) (lf 7527109346167288709164) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 945844441963970574) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578660539) (lf 7748380186566983991310) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7046766631) (lf 9371756723147742019612) (lf 7046766631) (lf 7046766631)) (node (lf 46184589230149) (lf 9372080992216517935150) (lf 46184589230149) (lf 46184589230149)) (node (lf 2105565) (lf 909817295487451172) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 7748434234160559046678) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217674763) (lf 3506559) (lf 945846087204765732) (lf 42334217674763)) (node (lf 3892756531) (lf 8043699237328807100446) (lf 3892756531) (lf 3892756531)) (node (lf 5436416017) (lf 9150566947541339553850) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262452601006) (lf 1157562557281550418) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 100615985504407) (lf 7600959357463881646096) (lf 1098976173398458418) (lf 100615985504407)) (node (lf 8120639543) (lf 7600977385056530694184) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 9372081032898448162936) (lf 8120901719) (lf 8120901719)) (node (lf 136905775440055) (lf 1062926485121695756) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572614550765582) (lf 9298059816646293913624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 7822347323339725979692) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1157516373765963798) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 1044913185855406094) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959808045) (lf 7600959364060951412764) (lf 3959808045) (lf 3959808045)) (node (lf 860233) (lf 8043699249423435006004) (lf 860233) (lf 860233)) (node (lf 1892519) (lf 91264028819489) (lf 1892519) (lf 1892519)) (node (lf 3375413) (lf 9224281846451064619030) (lf 3375413) (lf 3375413)))) (node (node (node (lf 918828892453732493) (lf 7526974222785304559632) (lf 9224317882944665042980) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 9298140884738121613342) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6040502355) (lf 9150539933640156676168) (lf 6040502355) (lf 6040502355)) (node (lf 16577896691) (lf 5682236762817187397644) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044376608779) (lf 9372026932528314974224) (lf 9003074055346641010738) (lf 17044376608779)) (node (lf 16711622809) (lf 8855401018067335692328) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 801729253753634828) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393817) (lf 6567716508253387145230) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319069) (lf 7895918118056491204636) (lf 1319069) (lf 1319069)) (node (lf 12819292319) (lf 9371756733043346669614) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1157560354231730198) (lf 6376054863) (lf 6376054863)) (node (lf 14093889002893577273406) (lf 9076842997451894620174) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 130304007577765) (lf 7896161312436369653788) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314784459) (lf 7896044233139708969014) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835670185) (lf 1157559255793827878) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506497) (lf 9224110711864247484442) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 4630618117) (lf 3490145) (lf 1098962979258925082) (lf 4630618117)) (node (lf 12819226767) (lf 8043555122140730982430) (lf 12819226767) (lf 12819226767)) (node (lf 990906280989769868) (lf 8043744286519220420662) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68177036410924) (lf 141300800766020) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 5435957263) (lf 6420241635954756255760) (lf 1044926379994939430) (lf 5435957263)) (node (lf 65425170161715) (lf 9371729708147047514152) (lf 65425170161715) (lf 65425170161715)) (node (lf 16443416787) (lf 9372081008709192351820) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028083) (lf 693631312992616460) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119859250970779) (lf 7822194189957278826520) (lf 1126034055449444420) (lf 119859250970779)) (node (lf 138001260109979) (lf 7822230229749414133804) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 747686058359308302) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243499579) (lf 6567779558648170446862) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3624206375) (lf 9371720694350722990108) (lf 3624206375) (lf 3624206375)) (node (lf 1548449) (lf 9371873826633658515502) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 1157559254988521498) (lf 1056861) (lf 1056861)) (node (lf 3449251) (lf 9076536757075279380502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 39585103151108) (lf 3539321) (lf 9002758795676143108132) (lf 39585103151108)) (node (lf 16174686383) (lf 8855274911780210950174) (lf 16174686383) (lf 16174686383)) (node (lf 13893197967) (lf 7896125300132025040954) (lf 13893197967) (lf 13893197967)) (node (lf 16175128783) (lf 1044946175029739594) (lf 16175128783) (lf 16175128783))) (node (node (lf 14228357272) (lf 7896026197850478526480) (lf 8707908129171172032550) (lf 14228357272)) (node (lf 135801968418983) (lf 8043618178033072422952) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 9150666042126304673878) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440148023) (lf 9076545758776975998988) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 17044242358287) (lf 9371765728147973521432) (lf 9076897090125446414440) (lf 17044242358287)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 1157554856136638478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034555501002938) (lf 9076545759876487626766) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 101716168335525) (lf 8043600157037493141532) (lf 101716168335525) (lf 101716168335525)) (node (lf 46184589205508) (lf 7379535397975390371892) (lf 46184589205508) (lf 46184589205508)) (node (lf 1777825) (lf 1157552658589745188) (lf 1777825) (lf 1777825)) (node (lf 3473693) (lf 9076599807470062682134) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217707533) (lf 6862873421732043227152) (lf 1107975676206022692) (lf 42334217707533)) (node (lf 102266796671155) (lf 9298086841542593069086) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 9298239979323086733370) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 1157560359734657128) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782161559) (lf 8855337954478412857360) (lf 8560199075189475590194) (lf 118209782161559)) (node (lf 3825541145) (lf 9371864816135868874792) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 141303082745889) (lf 5973385241) (lf 5973385241)) (node (lf 135805995245751) (lf 7748542315054057996300) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 105014032031887) (lf 7896161310237346398232) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 7896161321232462676012) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 88520752922646) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 1125977980356034574) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3892690988) (lf 8855337961075482624028) (lf 3892690988) (lf 3892690988)) (node (lf 15570960585) (lf 8043708256622689763380) (lf 15570960585) (lf 15570960585)) (node (lf 66528037642281) (lf 909818394999078950) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 9076843001849941131286) (lf 3359031) (lf 3359031)))) (node (node (node (lf 43433863553039) (lf 8043483056850111528976) (lf 9003074047650059616292) (lf 43433863553039)) (node (lf 12685058227) (lf 9372062969021915398174) (lf 12685058227) (lf 12685058227)) (node (lf 133055269994707) (lf 8855401035659521736776) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846348531) (lf 639588117464072204) (lf 16846348531) (lf 16846348531))) (node (node (lf 50029725442059) (lf 6715317487938654404632) (lf 945866977925742660) (lf 50029725442059)) (node (lf 67624059232283) (lf 9371927866530652176424) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278219) (lf 945844441829752844) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 8559964868217642598414) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29140078370853) (lf 6346436651858344083484) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 9297978763947629002798) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 747686059164614682) (lf 6375989279) (lf 6375989279)) (node (lf 140204578889919) (lf 9076897040647423164430) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 130303739076749) (lf 9298122869240100470812) (lf 130303739076749) (lf 130303739076749)) (node (lf 128657491869899) (lf 9371783759039157452854) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117020816129196200) (lf 1157562554328760358) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359055) (lf 7748380193164053757978) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1368215) (lf 3408241) (lf 8560199061995336056858) (lf 1368215)) (node (lf 3288719401) (lf 8043591150937750011934) (lf 3288719401) (lf 3288719401)) (node (lf 5436465227) (lf 9150666024534118629430) (lf 5436465227) (lf 5436465227)) (node (lf 139104396091565) (lf 127554154201156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015053) (lf 8043555114444149587984) (lf 1125991174495567910) (lf 97316511015053)) (node (lf 65425170161703) (lf 9371756729744811786280) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 9371927887421373104206) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 7748371178268217606156) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164982626875817996) (lf 6862999526919656341528) (lf 9224317903835385970762) (lf 10478164982626875817996)) (node (lf 1126004373065261210) (lf 6863008545114027376684) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 801729253887852558) (lf 122610245066955) (lf 122610245066955)) (node (lf 69277487677498) (lf 8560027918612425900046) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 12282306727) (lf 7822203199355556839452) (lf 12282306727) (lf 12282306727)) (node (lf 2105529) (lf 9150548926545760272430) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 1157562553523453978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3383707) (lf 7453232285785140805654) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5033271307) (lf 3473789) (lf 7453286336677250744356) (lf 5033271307)) (node (lf 11879653521) (lf 7600959365160463040542) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 9371873833230728282170) (lf 5436465229) (lf 5436465229)) (node (lf 16174932143) (lf 1107996566926999585) (lf 16174932143) (lf 16174932143))) (node (node (lf 1237015) (lf 7600896307069098344464) (lf 9003074048749571244070) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7527172394363048755240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 9150666044325327929434) (lf 135804116164759) (lf 135804116164759)) (node (lf 567519531733008438) (lf 8560090967907697573900) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 52228882915343) (lf 9150422813661565763608) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 7896107278036934131756) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 1157560353694859278) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 7748434229762512535566) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289445) (lf 7527109337371195686940) (lf 128104984289445) (lf 128104984289445)) (node (lf 639048) (lf 8043618184630142189620) (lf 639048) (lf 639048)) (node (lf 1925351) (lf 1157559255659610148) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1044917583901917206) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95118293082253) (lf 9297843639466133225488) (lf 8707773020082839044132) (lf 95118293082253)) (node (lf 133053390700723) (lf 8855392005370522796062) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 9372080998813587701818) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 1157560360003092588) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429905047) (lf 7896125277042280857616) (lf 9224281861844227407922) (lf 14429905047)) (node (lf 12416639145) (lf 8855364989270316662824) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 1157503178955145228) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957968363734) (lf 9224281840953506480140) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140627843104910) (lf 9372062965723380514840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 8855419034664868462636) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1044923634303172630) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 9002920913168100835342) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1417261) (lf 7822338307344378200092) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8043744285419708792884) (lf 1663051) (lf 1663051)) (node (lf 65978214719528) (lf 945847192018108454) (lf 65978214719528) (lf 65978214719528)) (node (lf 3391803) (lf 9224470997635414523926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 351306061715726346) (lf 7379409277394614468624) (lf 9224471005331995918372) (lf 351306061715726346)) (node (lf 12416622757) (lf 7527046293573482151976) (lf 12416622757) (lf 12416622757)) (node (lf 48933972369477) (lf 9150566955237920948296) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 9002650696090946486284) (lf 16846315699) (lf 16846315699))) (node (node (lf 50031738740763) (lf 7379409281792660979736) (lf 1126010965704917060) (lf 50031738740763)) (node (lf 67624193450011) (lf 9372062974519473537064) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905995) (lf 1062926485121409036) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775554777) (lf 6051225688587089690638) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 24191940468740) (lf 7822176177757792567324) (lf 24191940468740) (lf 24191940468740)) (node (lf 516145) (lf 8043618181331607306286) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 1157522971104264218) (lf 17114587355) (lf 17114587355)) (node (lf 17114783935) (lf 6125012669280108625942) (lf 17114783935) (lf 17114783935))) (node (node (lf 1062952877965025420) (lf 9298140883638609985564) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 42336231399437) (lf 8855337975369133785142) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 945853789087875122) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 9224119719063502241818) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 4899151877) (lf 3506545) (lf 9076843004048964386842) (lf 4899151877)) (node (lf 3288702993) (lf 7822239229252087496734) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534031) (lf 7527172404258653405242) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135039063399415980) (lf 134151224066116) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674638256168252850316) (lf 7600842263873569800208) (lf 9002920926362240368678) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 7896026211044618059816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054867) (lf 8855401042256591503444) (lf 6376054867) (lf 6376054867)) (node (lf 1135043461982863572) (lf 9076536751577721241612) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537361549) (lf 7896017195049270280216) (lf 9076897073632771997770) (lf 10537361549)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 141296774184974) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067229371) (lf 9224110705267177717774) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1384489) (lf 9371729701549977747484) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9371927869829187059758) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 801730896981164065) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 9002758787979561713686) (lf 3490065) (lf 3490065)))) (node (node (node (lf 221195) (lf 3383707) (lf 9002812838871671652388) (lf 221195)) (node (lf 32439284441139) (lf 8855337962174994251806) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 8043744288718243676218) (lf 5436448841) (lf 5436448841)) (node (lf 15503843503) (lf 1157552661676752978) (lf 15503843503) (lf 15503843503))) (node (node (lf 47832447049751) (lf 8855274904083629555728) (lf 909824986230325298) (lf 47832447049751)) (node (lf 1515577) (lf 8043681228427855724584) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101206) (lf 9372063002007264231514) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204444672231) (lf 9224173754562449391628) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52231030431767) (lf 7822320290746845429784) (lf 52231030431767) (lf 52231030431767)) (node (lf 12684992669) (lf 7600977387255553949740) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 738678859641421846) (lf 8389369941) (lf 8389369941)) (node (lf 68727731888189) (lf 9076599803072016171022) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1044931881915957412) (lf 8855274910680699322396) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7047028805) (lf 9371846808334429126708) (lf 7047028805) (lf 7047028805)) (node (lf 1908967) (lf 801731996492808225) (lf 1908967) (lf 1908967)) (node (lf 3522847) (lf 1125982378402545686) (lf 3522847) (lf 3522847)))) (node (node (node (lf 94568470151309) (lf 6420169578360718196752) (lf 8560235096289913225252) (lf 94568470151309)) (node (lf 64324987412517) (lf 9298122870339612098590) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 7822347338732888768584) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 1157560360539963508) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416393367) (lf 8043708236831480463376) (lf 9076743938051301589042) (lf 12416393367)) (node (lf 12416622745) (lf 8043735271623384268840) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 1157509776025010188) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957162926262) (lf 9224416948942327840780) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270365) (lf 6862900449926877265948) (lf 270365) (lf 270365)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 1098966829831716886) (lf 6376087639) (lf 6376087639)) (node (lf 2089087) (lf 8707809036785230168078) (lf 2089087) (lf 2089087))) (node (node (lf 7315365933) (lf 7896134290838605381660) (lf 7315365933) (lf 7315365933)) (node (lf 42886054371338) (lf 9372062981116543303732) (lf 42886054371338) (lf 42886054371338)) (node (lf 128108608430249) (lf 1044926383820439590) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375425) (lf 7453223280784909303834) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11745353871) (lf 8043492064049366286352) (lf 7748434242956652068902) (lf 11745353871)) (node (lf 134702859460773) (lf 9371720700947792756776) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610181) (lf 9372062992111659581512) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 675616914483101708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 8043492068447412797464) (lf 1108000964973576260) (lf 102815008792731)) (node (lf 8254873627) (lf 7527055302971760164908) (lf 8254873627) (lf 8254873627)) (node (lf 50033349713947) (lf 1157562552583929868) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 7453178238191565750286) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 98967590600869) (lf 9371702679952213475356) (lf 98967590600869) (lf 98967590600869)) (node (lf 96718788214909369626001440) (lf 9371783754641110941742) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 909815645750247450) (lf 14967038111) (lf 14967038111)) (node (lf 1056893) (lf 8559982887014198624278) (lf 1056893) (lf 1056893))) (node (node (lf 3288719375) (lf 9372080982320913285148) (lf 3288719375) (lf 3288719375)) (node (lf 130306155323595) (lf 9371864823832450269238) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1157554858552557618) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 8560090975604278968346) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 303109) (lf 3408225) (lf 945840589646626842) (lf 303109)) (node (lf 11879702671) (lf 9297915704756752678942) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323533) (lf 7896161326730020814902) (lf 130306155323533) (lf 130306155323533)) (node (lf 68177238007884) (lf 1125997774183022642) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 1140973581) (lf 8043537100045640073232) (lf 9224173768856100552742) (lf 1140973581)) (node (lf 31339772796967) (lf 8855220874082240544808) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368595) (lf 9372026965513663807564) (lf 14564368595) (lf 14564368595)) (node (lf 68177774944308) (lf 9224047653772882788364) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 119857371906203) (lf 9371702677753190219800) (lf 1108015258624950340) (lf 119857371906203)) (node (lf 105015911276699) (lf 7379508371979579588652) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 738678859104550926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827377979483) (lf 9076491716680959082510) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 2105535) (lf 9371846805035894243374) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 1157552657918656538) (lf 778329) (lf 778329)) (node (lf 2105593) (lf 7453223278585886048278) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4899282969) (lf 3449251) (lf 7748380198661611896868) (lf 4899282969)) (node (lf 11879702701) (lf 7600896314765679738910) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 9298059835337991585850) (lf 14027448463) (lf 14027448463)) (node (lf 16175161551) (lf 141304022384708) (lf 16175161551) (lf 16175161551))) (node (node (lf 14295670937) (lf 8043591143241168617488) (lf 9002956955159259398182) (lf 14295670937)) (node (lf 105015642841255) (lf 7379535391378320605224) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003799) (lf 9372062998708729348180) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 7748380185467472363532) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 7896026202248525037592) (lf 9076861049233799479378) (lf 14832345229)) (node (lf 8389107765) (lf 7600896322462261133356) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 1157540562485264398) (lf 138003407790235) (lf 138003407790235)) (node (lf 138004481663163) (lf 8560036925811680657422) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 57727649128485) (lf 6863008536317934354460) (lf 57727649128485) (lf 57727649128485)) (node (lf 378344154973380612) (lf 6863008549512073887796) (lf 378344154973380612) (lf 378344154973380612)) (node (lf 1810593) (lf 1157536165915082788) (lf 1810593) (lf 1810593)) (node (lf 3375389) (lf 8560090973405255712790) (lf 3375389) (lf 3375389)))) (node (node (node (lf 15944059559941) (lf 3539327) (lf 1044925280483311652) (lf 15944059559941)) (node (lf 102816619602099) (lf 9371864810638310735902) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 9298140900131284402234) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262184165550) (lf 1157554862176436328) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 118208171548823) (lf 7822320286348798918672) (lf 1107983372787417138) (lf 118208171548823)) (node (lf 3825639465) (lf 7822338313941447966760) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 88520082333708) (lf 5973401625) (lf 5973401625)) (node (lf 136905775308983) (lf 1098955282677530636) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 87421577519247) (lf 9371846792941266337816) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 7896134299634698403884) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 801729254424723478) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672121417788) (lf 1062927584633323534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154485259) (lf 7822320292945868685340) (lf 3154485259) (lf 3154485259)) (node (lf 7047028805) (lf 9371864822732938641460) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 91270270189606) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 8560235088593331830806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171471) (lf 7600761199080276983824) (lf 9003056033251550101540) (lf 1171471)) (node (lf 101716973740197) (lf 9371927861033094037534) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953392339) (lf 9298113886230101524552) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 6051171644292049518604) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673631771) (lf 9372062961325334003728) (lf 9076861031641613434930) (lf 32437673631771)) (node (lf 1531963) (lf 9150548923247225389096) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 88520081833996) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393785) (lf 675618013994729486) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319065) (lf 8043492070646436053020) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 7822239238048180518958) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1125988427595989014) (lf 8523604055) (lf 8523604055)) (node (lf 14093889002893308837950) (lf 9003074035555431710734) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 130304007577741) (lf 8043735265026314502172) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860593524939) (lf 8043618185729653817398) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117024664621465800) (lf 1107976778603741222) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522881) (lf 6567788572444494970906) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 1107970178647883802) (lf 4630814725)) (node (lf 855780697969049742) (lf 6862972508620426952734) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898132620) (lf 9298122883533751631926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091627) (lf 115454224400417) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435957261) (lf 6862963493724590800912) (lf 1062940778772856870) (lf 5435957261)) (node (lf 30239992635415) (lf 7379508369780556333096) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443449557) (lf 9298122896727891165262) (lf 16443449557) (lf 16443449557)) (node (lf 136905641320661) (lf 6125057699778824273932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 7895981166252251250712) (lf 1126035154961088580) (lf 1286173)) (node (lf 855787295844221082) (lf 7896017206044386557996) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003542139083) (lf 747675612126429198) (lf 138003542139083) (lf 138003542139083)) (node (lf 69277555056730) (lf 738668408778031118) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 3624255527) (lf 6862972507520915324956) (lf 3624255527) (lf 3624255527)) (node (lf 2105533) (lf 7896161322331974303790) (lf 2105533) (lf 2105533)) (node (lf 761889) (lf 1107974029354909722) (lf 761889) (lf 761889)) (node (lf 3482023) (lf 9224110709665224228886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 3375485) (lf 9076545771971115532324) (lf 1006739467)) (node (lf 11879686313) (lf 9150422816960100646942) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 8043699252721969889338) (lf 14966972559) (lf 14966972559)) (node (lf 16175128751) (lf 1157552661139882058) (lf 16175128751) (lf 16175128751))) (node (node (lf 14228553880) (lf 9371765723749927010320) (lf 9003056034351061729318) (lf 14228553880)) (node (lf 135801968418967) (lf 8855274917277769089064) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 9372026971011221946454) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 801717704049704972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870935) (lf 7896044216647034552344) (lf 9076897092324469669996) (lf 34636696870935)) (node (lf 12685107381) (lf 9371783753541599313964) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1157559254183215118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034554964132026) (lf 9224119712466432475150) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 128104447402149) (lf 9297978754052024352796) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839118409) (lf 7527109350565335220276) (lf 5839118409) (lf 5839118409)) (node (lf 2105553) (lf 1062939679260966945) (lf 2105553) (lf 2105553)) (node (lf 3490077) (lf 9224173760060007530518) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42334217805837) (lf 7379382255796850196496) (lf 1125990074983940132) (lf 42334217805837)) (node (lf 1089973376620331187) (lf 9371873817837565493278) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448465) (lf 9372026955618059157562) (lf 14027448465) (lf 14027448465)) (node (lf 62129722499121) (lf 1126027460996972648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282224791) (lf 9150485859658302554128) (lf 8707773027779420438578) (lf 12282224791)) (node (lf 8120639529) (lf 7822347321140702724136) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 141303619682337) (lf 8120901705) (lf 8120901705)) (node (lf 140204310323383) (lf 8707773006888699510796) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122606218076303) (lf 9298140881439586730008) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 8043735273822407524396) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 909815645481811990) (lf 14832804045) (lf 14832804045)) (node (lf 139105067180221) (lf 7748542316153569624078) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3087368202) (lf 9298059818845317169180) (lf 3087368202) (lf 3087368202)) (node (lf 15571026121) (lf 9371873829932193398836) (lf 15571026121) (lf 15571026121)) (node (lf 62129453998121) (lf 909818392851595302) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 9224416954439885979670) (lf 3424567) (lf 3424567)))) (node (node (node (lf 43433863667727) (lf 9371648630159615164432) (lf 9076861023945032040484) (lf 43433863667727)) (node (lf 12148170917) (lf 9372080983420424912926) (lf 12148170917) (lf 12148170917)) (node (lf 133055538430163) (lf 9150548940839411433544) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880275) (lf 7453124193896525578252) (lf 16577880275) (lf 16577880275))) (node (node (lf 50031738724379) (lf 6862891440528599253016) (lf 1044946171204288580) (lf 50031738724379)) (node (lf 4228341811) (lf 9298239969427482083368) (lf 4228341811) (lf 4228341811)) (node (lf 67626206978131) (lf 1157540562351046668) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445145505848) (lf 9002686725987477143566) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139809902597) (lf 7379454319987958022172) (lf 29139809902597) (lf 29139809902597)) (node (lf 9371806279240076607646) (lf 9371765740242601426990) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 747682209196195866) (lf 8523603999) (lf 8523603999)) (node (lf 17114816735) (lf 9224470993237368012814) (lf 17114816735) (lf 17114816735))) (node (node (lf 130304812884109) (lf 9371909845535072895004) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 7822320307239519846454) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 97867339956274) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457359) (lf 8560036932408750424090) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 11141300366) (lf 3441009) (lf 9002920919765170602010) (lf 11141300366)) (node (lf 3288719377) (lf 6863008537417445982238) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139599) (lf 9372026953419035902006) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057627309) (lf 141302814277700) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059469) (lf 9371720687753653223440) (lf 7748542329347709157414) (lf 114908697059469)) (node (lf 65424633159703) (lf 6863008542915004121128) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401683) (lf 9372026966613175435342) (lf 5973401683) (lf 5973401683)) (node (lf 139104933028021) (lf 8560027917512914272268) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020239958042) (lf 7379508360984463310872) (lf 8707908148962381332554) (lf 10478164998020239958042)) (node (lf 1126003273486450842) (lf 7379517379178834346028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003676356819) (lf 801718807654973454) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140467) (lf 8707601871202370748430) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 15503532199) (lf 7895990175650529263644) (lf 15503532199) (lf 15503532199)) (node (lf 1450145) (lf 9298122879135705120814) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 747687700647411745) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 7748380190965030502422) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1812062219) (lf 3506557) (lf 7748434241857140441124) (lf 1812062219)) (node (lf 16174686377) (lf 7822320294045380313118) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 7896161328929044070458) (lf 5436465225) (lf 5436465225)) (node (lf 17114685615) (lf 1107996567665557578) (lf 17114685615) (lf 17114685615))) (node (node (lf 30238650343447) (lf 7822257235954015617040) (lf 9076861025044543668262) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 7600959370658021179432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621101266) (lf 9298239996915272777818) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 65978684325942) (lf 8707664920497642422284) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 52231030431771) (lf 9297996766251510611992) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 8043681230626878980140) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 1157562552718147598) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084845) (lf 8560090969007209201678) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128105521160357) (lf 7600896313666168111132) (lf 128105521160357) (lf 128105521160357)) (node (lf 704584) (lf 9371783757939645825076) (lf 704584) (lf 704584)) (node (lf 1990887) (lf 1107975676205760545) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1062931982679834646) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112710479126669) (lf 5829873768000938803216) (lf 9002920925262728740900) (lf 112710479126669)) (node (lf 1482805) (lf 9298113863140357341214) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 8855355999663247949896) (lf 16174948553) (lf 16174948553)) (node (lf 16175177961) (lf 1126029660020228204) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870386419859607) (lf 8043699229632225706000) (lf 8560235103986494619698) (lf 963870386419859607)) (node (lf 12416639129) (lf 9298086847040151207976) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 725162012774154252) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363702) (lf 9002956940865608237068) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8191210140627843072142) (lf 9372080980121890029592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 9371927868729675431980) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1157552657650221078) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 9076707889463073259534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7315267629) (lf 7896125283639350624284) (lf 7315267629) (lf 7315267629)) (node (lf 50033081294923) (lf 9371909858729212428340) (lf 50033081294923) (lf 50033081294923)) (node (lf 61579698176040) (lf 945847189870624806) (lf 61579698176040) (lf 61579698176040)) (node (lf 3440955) (lf 6125057707475405668378) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10671497359) (lf 7526983229984559317008) (lf 9224480012531250675748) (lf 10671497359)) (node (lf 134702591025317) (lf 7600833269868454576168) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610195) (lf 9298239987019668127816) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 9076437672385918910476) (lf 16309182643) (lf 16309182643))) (node (node (lf 50031738707979) (lf 7600770210677578252312) (lf 1044950569250865220) (lf 50031738707979)) (node (lf 3959840795) (lf 9372080988917983051816) (lf 3959840795) (lf 3959840795)) (node (lf 67626341195851) (lf 1157554856002420748) (lf 67626341195851) (lf 67626341195851)) (node (lf 136905775456441) (lf 6125012664882062114830) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 28589986979844) (lf 7895963154052764991516) (lf 28589986979844) (lf 28589986979844)) (node (lf 1056831) (lf 8855274920576303972398) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 84666959011866) (lf 14967070879) (lf 14967070879)) (node (lf 9445881521099733975230) (lf 6567734527049943171094) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8707709976289488437388) (lf 9371927859933582409756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 9150485880549023481910) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056427) (lf 1157540564901183538) (lf 2056427) (lf 2056427)) (node (lf 3424597) (lf 801725400631099418) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 4899282949) (lf 3539313) (lf 9224434971037418749978) (lf 4899282949)) (node (lf 7583703085) (lf 7896026205547059920926) (lf 7583703085) (lf 7583703085)) (node (lf 6375989263) (lf 7896107285733515526202) (lf 6375989263) (lf 6375989263)) (node (lf 1080994218401956012) (lf 141303619682372) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 936845490254913678) (lf 7895990169053459496976) (lf 9076707902657212792870) (lf 936845490254913678)) (node (lf 101717107957927) (lf 8855256902879259574312) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907539) (lf 9150548947436481200212) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982863540) (lf 9224110704167666089996) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12684861595) (lf 9371756720948718764056) (lf 9224471026222716846154) (lf 12684861595)) (node (lf 4094124061) (lf 8043600165833586163756) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356763) (lf 909815644944941070) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067032763) (lf 6567788565847425204238) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 2751782949) (lf 7527082315773431414812) (lf 2751782949) (lf 2751782949)) (node (lf 46734412161093) (lf 9150666020136072118318) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 801730902282879012) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 9076545764274534137878) (lf 3408153) (lf 3408153)))) (node (node (node (lf 5033385995) (lf 3408255) (lf 9076599815166644076580) (lf 5033385995)) (node (lf 31889461510195) (lf 9150485867354883948574) (lf 31889461510195) (lf 31889461510195)) (node (lf 7583965261) (lf 8855401027962940342330) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262452797646) (lf 1157554860700041298) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 47282624069655) (lf 9150422809263519252496) (lf 945853783786160178) (lf 47282624069655)) (node (lf 3825655861) (lf 8855337967672552390696) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 9298276037806919712880) (lf 1777753) (lf 1777753)) (node (lf 140204444672215) (lf 909804095509397516) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664234464075638292494) (lf 7896107267041817853976) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 7822338316140471222316) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 747680004065992726) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366109) (lf 9224173755661961019406) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1044936279962468516) (lf 9150422815860589019164) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 598085) (lf 7600977391653600460852) (lf 598085) (lf 598085)) (node (lf 16577798375) (lf 801732003941990438) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 7748542320551616135190) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112160656195725) (lf 6641530507245635469328) (lf 8707809048879858073636) (lf 112160656195725)) (node (lf 11363464596172608782372) (lf 9371909846634584522782) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 50033618231379) (lf 8855365006862502707272) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175145137) (lf 1157562559563251828) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563877015) (lf 7896161305839299887120) (lf 9224317890641246437426) (lf 14563877015)) (node (lf 16711622837) (lf 9298113868637915480104) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 738667307118895116) (lf 16711885013) (lf 16711885013)) (node (lf 9372058511608756486326) (lf 9224470992137856385036) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270361) (lf 7526983236581629083676) (lf 270361) (lf 270361)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 1157559254720086038) (lf 6376087631) (lf 6376087631)) (node (lf 69827243728959) (lf 9002956941965119864846) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 7315234829) (lf 8043708243428550230044) (lf 7315234829) (lf 7315234829)) (node (lf 49483124137994) (lf 7379535399074901999670) (lf 49483124137994) (lf 49483124137994)) (node (lf 136905372803273) (lf 1044926381672955942) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408193) (lf 8560027925209495666714) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13892837519) (lf 7379454313390888255504) (lf 8560090982201348735014) (lf 13892837519)) (node (lf 16443220149) (lf 7379481348182792060968) (lf 16443220149) (lf 16443220149)) (node (lf 12544200349672429731908) (lf 9372081006510169096264) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727597867061) (lf 7453160222693544607756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 9297870665461944008728) (lf 1126015363751493700) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 7600842279266732589100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 725162012908371982) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812229816) (lf 7748326143371455447054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98967590600869) (lf 6641602571436743295004) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 7600959373956556062766) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1157536165243994138) (lf 17114587343) (lf 17114587343)) (node (lf 1056889) (lf 9224065673668950442006) (lf 1056889) (lf 1056889))) (node (node (lf 4228243495) (lf 7379454321087469649950) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 7822347328837284118582) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 1157559256599134258) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359067) (lf 8707664928194223816730) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p32381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eac91c88af0042029c49652398b5e0e6c1cc9238a47b1e0c3c38c190b5e16ac26783cb17f548ee3c18789182e088c3c285f10c36187491a85fd0ef216bc1cd8399104a1e3440b8655088e22bc91cc059014148de33e84cb0a7a1bc48edc48123b6208a918c00f075937fe6ff92278cd2453a6ffc7831bfe1e240ce87850be218740ea9235072a489c5d591bb02f619dc2dd923102e636b2918c7850be21e2430e83950b824842913c7830f0e30643c48785246a306c33f91791c9137fe3c487850be218743c187871832306c1ca838f070e48dc91885dd0b7619dc33991bb175619fc6ff9226a4631e0c2f88785246e48d43c38c191836392433f9231175548de2d785ab0cd216ec2ee83c8a46b1e0c3c48c170f0e30642e58bfb0b9248ce2d785ab07a148c63c4878507320e548f3861c8f4b1e4c3d2522f82f606ea916c5b924571e1c3c2922985021a7a913c31117d94896008919aa447151408d4dff9cbe0be46ff5221801e0ea2323ccf703b236ca322c6470b6a191290fc675061a095290ec03b07b9451e3359146a4371e243c285f10c3548661868104a42f04740a38106a3d31e243c387830b8647a431f5215851e063a909c5e10e054846117817b0371483e22883caa41b2ce408d520b838206fc1178184a33316743c19198a4130e1c2ce8154890714d424151dd8332005a241c59523ba120a902c595240a1d8a903c595231a48168e98804a3eb05942a691f4a4071f1c1325201a3aa1d9a8ffc16506660d6c1ce51fd946a14aa8fdc67504a147e633385baa3ef089c0fa51f58ae616ca8f9c293048947c66738ce9073947be2ce859f0739198e3c48662a3db1f7c1be51eb850a09028f4c5b90da92dfe1f18430946b11ac23686730a5d284651a806d00d6284251aca3500d22dfa8ead1d506f9479e0bd81c2a3cb199436b5199886217e432046dda3321b5236cc6d90b6e1b728f1c67104a547863c98810a3671e344124b398b2a1ea4419880688ff14d423f4113a366044a24dcb3516721dfc24d447f8aba11fa8e8c34723a1477e0b2855700b604a223fc4c108be165423f91dd900e476e41987f4901b1e44406859481f7140407d51d98b3210c28ebc2bf0d5e0df48c691d58fba474e41e883aa3a30c6c15f823d06fa097c3e388330fbd473e2718700a39b17cc31051cb86120a9c33a8254a393179438151c7845e0cdc0bd81f0a38b36e46dd839ca387059c8cd85ab0739470608d82650f5646fe41387c8a37b19b42dd51bb82f646e619b8282a36f17042dd51b58be616ea8d9c7af06fa1e443f251b18b8a08243b88648a35f1dc432051ad86b60c3a8d5c275235306b40c1519f8156467c05851a783064696170919ea34707540e751a184de094a8cfc4e12335467613780aa81c3059c27280e0a337059c070415182c60d7c0a851998b8e005a8cbc2e101c1462e196918a8943170c2dd449b8942126c2ca519584de09428c9c7690b861b7a8c8c83d0fa5463e2fb85ba8ecf1dec2b58766a31b1dec3b3518b8efa15141be811b0fbe462641987a8a30f1e04329917d86fa206440d87e2a2ef1df43c08608a2b719bc23840fb800203ea6bfc6710b751fee41e87fa8fdb20f43f64ab1850206122c6c7c70f921e2c3c687df0f560df42c6811a955f1e243c38ab1154e172c5574d05830e1e243c18399070e17dc682863f0c8202041074d058b7a45dc6c381a522ee17dc3c2878322b619d48be8d7f0e560b9c3c491851a0a10b432281f90315461601c91838402074a8bed15b0bee1e143c186750e560b9c39484eb0f1201048be81d2a30309bc0c151778bee456c33a87850f061cac173878922ee19140fc9138a2ff17441db5177a2ee104c2fb915b0cea1e143c1872909d61cac17385bd030e0e641ca803d03a245fc0ea81c1030145fe3c4878503a20f840ea8da70c3a076c718517d83f219148bdc41307c145de2de85c322b617dc3c287830cea1ca4275917b22c645da6abc0111aad32b63c48787195945de0c387890f060e641c38e4d22ee191410783c5076e12940088d64a2ef104c8bb83b4a2f717dc3c2878322b619d439485210e560b9c3c4803d03a607e41008645085a349a8adc5f70f121e1c3c1915b0cda170c31f86d522eb104c8b9c4950771459609680faa2b70e1c2fb87890f0a1e0c1c7915b22c945be20d83e0a2b70e1c2fb87850f060e3c8b7841322e6061c1c38395056e1e243c3915b0a4245d41da83bb22ee39348bcc5bd0bcd45de1de8e22a2eb0a443c48787031a0ee41da819d09460eec60a85ef1c79456e1c385f70f0a1e0c2d2859d071e456c2954c158f121e1c2e785d1182932b62e785d1195945ce2fb87850f060e3c1c391731bee456e339915aa2e738148b985f70f121e143c1838f070e45968b2863ea2e7104c8b8c4a3077145be187872ea2db003c0bc516b8cea16ea8b4c5bf094639728b3c47b08c545962db915aa2c7128c23251618cfe090a8afc04d19ed457617b9152a2b70c3c3955159834206328abc5af0b560f2c2f75155851e35928a9c2910489454612e8242a29f1e1c3c2848d0d3945360ea81d0a2970fbc8a44ba38d5e2e8a8a4c04107bd451e3c3878504e21a7a8a2c3f307bd450e0ea914184de061289fc2730d3d44f60ef81d0a27701040e95139807a074a89bc6d5055e12e289ac5c70dad) (ReplayFast.packedGroup 6 0x486c51252238f92486c3c1878719161e146468789190e0e641ca8b430c02391c2e681c315991f263e4818124960a04911524ba446075412b87870f06322c3c48c870f922b342e6921b0f0a3234928867d24aa391c39b8e5124ae17dc2dd86750cda19cc6fd8e4d249638f292bc7850f0616d42db872b0e520b9c27581d1229200f471785271b0d49563c387890f924932928c7870f06322c3c48c870f922b342e68e49249b16f42f452238f92060a641c5e7115f16dc34f47c9915e1e0c3c38c8b0f0a32343e4867f0cfa2f1c641817b240702a403147c9915e010c0b587870f06322c3c28c8d0f92236490189db00c61514196817b178e0b2c8e0c15d2381480e457921b0f061e146468789190e015490147c9a4361e0c3c28c8d0f12321c3e4817b168618041408e528f931e243c18c87088e08940b088af008605ac3c38c8b0f0a32343bc8bc7064e0b2c926894904ca1f1c3e4878b0f1a1e5c3ef87ab01260df4928922313b5494603387870f0a1e0c1cd811d014a48243528a4702663632926c7870f06322c26982cb0f0a32341938789190e111c1128161115e010c0b587790b3a0e6c1c382650f8e1e2c3cb879f0fbe024c06d837d00ce02d409c8157148d22be90d8399071e07d445787830f12321c90d8785191a480e5a186011562394a457c7830f0e322c3c48c87249a1734566925111b2486c3c28c8d0cfe19f45e38c8302f62d0c4579202a4a316bc1cd83990141493690d87870f06322c3c28c8d0f12321c9268bc724aa495c0bd92511686276c3008e53015219f46415257a4360e641c781f5030149563c1924d05022f1a928c783249a2f1c90d8785191a1e2464385af07360e640bd8b43014222bc46c524f8f121e1c2e081af0bd14936927921b0f0e1e0c6458785191a1e241ca838704ae19fc9268e53228e1a7c6fe85b70cca17a472a81af24a2378a926c7830f0a323490d8789190e0e641c7924ca4a708ec1ca83870b8216fc6f28e5d24a30adc148813ca49f0e3c90d83990f061e246438785191a391c926c60103ea2d0a925c2410d5a1182920c087002634ba552c7850f122a94311523f8f121e1c3c2869f0b72186a901c0a913b537fe3c788189833134c91e4aa587320e3c0f84a2587320e3c0f948af821e0754300804900ca33da40ac399072a070209ec13d00861e0c512892d24862fec2d7839b0732008c920413d8f061e2460b924317f6110c3c38c190b961e1460d88af164218043bc821f0caa20643c7880b0fc6205c3c687a1102a1e2c3d4923f1bfe394c33f8bab144a24b4168815f154a133c05480db027a26c2457c7830f12305c3c38c1924862fec2e58dff0f0a306c1cc838f240619fc5d588af17fa17fc72381f3246b1e243c3817b0bdd480e3c1923f0f12305c6ff87851836394c2ff8bfd115f1e0c512892d24862fec0119239115d289655287830f12305c3c38c1924862fec2e584cf1bfe1e1460d877907320e3c9259235014e02945d589b1064e0b2c3788a25104607dc3c5816b240548d655287830f0e30643c292351835492e91f8aa50f061e2460b8787183237fc3c28c1b1642180472992358cfe48d291fcaa50f061e2460b87871832490c5fd85cb08861e1460d87790cf648fc2f385b70d3e492c590821f0c020cac32a88150f1620c43a48545015226c2925d23f0f0e1e143c492430bce16dc34f85c10bde0e549084a2580861e0c3c48c170f0e30649218bfb0b96133c3c28c1b0ef248f451285ff115e01645fe523f8cf62a943c18789182e1e1c60c924317f6172c2678dff0f0a306c2d785a51c8e18042ff8b2117fa1044021805900b622bc4d88a2505a20b2c4969235814e2eaa552c7850f06306c3c38c19181619f43c48c1724862fec2e58dff0b5e16ac2d28395248e2ff42088043154a492472986011642016402d88af136248d491f4aa58b4a16bc6ff87830f0a306c3c48c1724862fec9238bfd0822010c3c38c190b960e641ca8e470c022c8402c805b115e26c491f82cf05962a948f38baaa4931e243c387850d3a16dc2f352478bfe0e7c70d52458f061e242d7839b0732027c03c807b0c89490e2d785ab079528963c2878318360cb42a28789182e111c11281610f0e30643bc839b144948fe3c2878318360cb42a28789182e111c11281610f0e30643bc839b0cfa132c512c6f1104620943c5878d0f521e64404811901261654071813500ce4824512413d816a1e143c18c1b0ef216741cd83870a8a0cb42ca811906fa04f40718153144948d616782d105962a944968bab242200548cd4dffa46a17c42fe87830f0e30643c48c170f0a306c3bc85ab0b4a187430d8dff247e16242c884cb09a6302c49684930cf602944d8832d0e9220c43c59239102a22bc1128654a47f37fc3c287830f0e306460d85ab0b4a48fc33d867d0926302a91fd2350bfa1e0c3c38c190f12305c3c28c1b0ef216bc1cd8399247e26c40ae8545065a48f43a4837b106220dc3c58791102a1ebc32a811b088e010c920c0a1115d48fe3c487850be2186c30e92350bfa1e0c3c38c19182e1de491f86f1104a1e3440b9239115e08942238654a47f0b44165892d01462eaa91ec32d0a8a1bc43a48823247720cc4184dff8f061e1c60c8dff154a0b3c22e87890f0a17c430d861d246a306c3bc9237181648ec91e86f10cfe)) (q (ReplayFast.packedGroup 6 0x133c4a48a4711a2008456144cf87320e548f34443843e486c23987890f0e1e0c2d785ab0b4a0e6c1cc8395071e0e1c033801100260f2c8e180ad015e110c20680a10bea133c90889490bde291c4688ac30042251a267c7890f0a1872221c399070e0e3c1ca91c30b5616bc1e587830086016c02b849b128e07044a48a4711a2111c221449b8f121e1c3c285e70b6a1872221c161099619f43c4878305a2110c0498023044a31e2221c1610a7a1e1c3bc85ab0b3a1e5c3cc879b0f161e343c787f510621e8440584810e92036c22e832b004612e424d421fa43614f423987890f0e1e0c2d785ab1982333c2218955099a02b40578d5b1032010c202805b00ae04745ae88e7043e29b400991550796133c40a85b50bcd29b63c387830ef216bc2ce839b241210c45368c990ada01ac2ca80931af6202a40ccd5b0f0e1e0c3bc85af0b4a0e6c1cc838f081a04a42fa80e322aa206404e83ed1932239c07f810114da314c2b6806b069616540a18bdd8f66201240cc7830f0e1e2466087790b3a0e6c1c383e3197a2f7447382250ca220643c7880b0b2a15742b18cb114da03440ab51558f121e141ca8013099e484430e4bdd8b5e0e6c1cc8bdc9ab71e0c3c38789198216bc1cd83990872111c6ad8c9911ce10145eec07b013927ee3d088271011110e66787870f06486c29e8bdd13f60cb422191549af71e3c3cd44438f0e1e0c4fd878919821de42d785ab07320e541c78387241629b41e591c318fa032c2648443196215a4906804322ae35ea905c5ab072a388a8abc5af0b4a10343c387830256482c08383e3193135ee2d785a5081a0f543c3878322ae29b49058c9907c632f407485631af6045c23d87b10a06200e3c98802a4171e1c3c185af0b560e641ca838f070e0f2c8e18c7d01960ebc65851578b3a0e6c1c380c302a545563c3878317ba27ec1968ccf0a7a11cc3c287790b4a16741c783870e9220dc3c887af022e038c8aa8b5f0d3a199c33483130a5a314c0778cbc97bb1e1c3c18c8301462f7434191559c3e16bc2d583cb0f0e1e0c1df8c7c999f1e1c3c1815d02be27ec4aa8c830146333c3418bdca27f204c3d9c83d0f65388e061919a9ab71e0c3c38789198216bc2ce8439088e3264473807b086133361e28e16994f1e243c385af0b561b72646c7870f06199436a849508c1322e71f84a31ca920962d585af07961e243c387850bde179c3a085b724510b3e3c487850f0620941678cc298330be41214b5f8f0e1e1489f4a25814223923e4c5d115e107de0fb8a2519061f245af813907320e5460c8c8b0502070a512c7890f0a186c2dc8a2498331f240fb8c83128e2d7c09c87890f0e1e142d785ab0b3a0e6c1cc8395070e48fc352848d1916070c0e08197032606549168015002616ec8cc813d0972055c33283e91832395471183f31c71322e2d785ab07a61e0c4a484cf0bfe291c7238c878b9a2b0a641c7870f0a029405186a4928f16bc2d583d30f121e1c3c1895312aa291c4a347c983ee16bc2d583cb0f9130663c487831906297c65780b71831320e3c487870f061ab405d8cc1183317fc6ad4b5f8f0a1e0c3c38cc50f12330c2d785ab07961f245238c7e954b1ab46574a258f0e1e1434f80a90d390b3e3018b5e83ef0b3c3c487870f0a16bc2d58399072a07dc140919f0d3e060c00a85b703821b761e585e683ef04e4922805f154a1e143c18789198616bc1cd8399071e02840fb88e916be01343018cf6859f19ec09c87890f0e1e0c2d785ab07360e641ca838f070e0b3c05680b10d260a048e181b90022032c06483cb013e04f4924805f0dba2a946608c7d248e329a167c139059e289405548258f121e0c4124a258d261e243c387850b5e16ac1cd8399072a0e3c1c391c30022032c06483cb013e04f464185ab0b5e0f2c33d87870f060e5490586dd18fa2bd401288e68dbb16ac2d783cb0f121e0c16286dd148e2bc401288e48dbb1e243c1877918f22b0c4e88c730bfe1734262923c8d270e641ca838f070e00548e142cf891a19ec09c87870f0616ac2ce8399072a0e1c1408273014e1a4c1678015002612e436e82b9027a28943a081c2944b16ac2d783cb0f121e1c3c187790bde25242ff84cf058a291c56189d1144a251a523c5cb077e385a267c7870b5616bc1e58783099d0b3e3c487870b5e16ac1cc839503720b3c8ab83d2859f0e541cc81b90f0e1e0c4a485ff059e133e63e8955004e2bd2167c395073206e44a487890f0e17bc3c18779099e2b0c4e88947059e28962e68c18899f0e541cc81b90f061de426785cb1b5a37840cf897d120e0b4491e49498f121e0c4a98af1004e31e2457ce0522aa37a2412c5ff0c0a2d623e4c7890f0e1e1492485e7015222ba3a0c7890f0e16bc2d58399072a06e41e585c10bcd04ee33f832704c61bc43e38833104504e63c18785191a1f2490d8789190e04e43008a25168504e609d8015002604e209dd21b0f9236cc3c18399072a492a09cd2230b921e243c18c870b5e0e641cd809f11b208943bc84470caa20643c7880b0fc6205c3c68825243634b4666878719161e14646859d072a0e3c1c38d5b2386055c4a48a4709a60b4409d81390de216543a0837ca27f19ac89f524b8372378c0cf8acc8c8f0e643e4878324361e146468789190e0e3c0fb8b430c02191a911c7c92446) (ReplayFast.packedGroup 6 0x4f41a8837d028a019c04e88e501161e243c185ab072a0dd4044814514d6031c8cd408b8f061e243c38cc10d26131465785870f3e1f844a982cb0fbe1ed43c28cc3065a057402a877919b2031c0668a6b027a0d441be808b02891a4e3c187870f1233041658785198619fc3bc88230dda1a9c378879f0fc2254c3c287830f12330c3c38cc10cfe095c1ca83870fea357c352848d0f4204f45af869305691fd62e487830f0e1e246608399072a48cc3cd801503811f86165815d09a6036a3e8c7870f0647923d0c7830f0e1e2466085ab0b3a359425d8aa48e83209c3d045418fc20df2193c7890f0616bc8cc864482671e243c3917880ab1e0c3c487d112a61e146618133065a0c9c19589f917b62d6402a88e50046008463c8af1246605ec3a041338f061e243e88785198604cc2a2854113f204e402b88e50f471e0c3c489530b56483c09dc02318f104ce3c187870f1233043e8895305a2134c3bc87f50266004c24d85c902761bbc37886a70cf60d24412413b8f061e1c3c48cc10fa2254c16884d302be010c3c28cc30ef216ac2ce839b072a0e1c411882b0f161e443d487a3074e036c4fc811d02a629ac05c80b7195e04f425c82b508ba08ec91b813b194a02a45ed449b8b5e16ac1cc839503820f444a443498f121e0c2d5859d072a0e1c25e82bb026b32bc05d813c82671fd43c187870f1233043e8895309a6057c02187790b5e16ac2d2859d07360e1c0ab8a6b026a04cc24d80b9195e10c425c84bd192e19bc8a7881911ce119c65c840b02720f5c1a48e311a424834167806b13f2015447248e78fa21e143c1878919861e1c6608ca5015a19f408e8d8d025a34ba40cc7830f121e1466181978bfa065a24dc7830f0e1e2466087d112a60b44269815f00861e1466187790b4a16746a880db104a1e7c33d878b0f5220c41d3874513f21c1408e852f1a76140465c41338f061e242ce87f5070e0e6c0ab8a6b0f0e33043e8895305a2134c0af878519861de44738819195e02e468080db104a1e7c3d0867b0f161e3424d87e113f2047402d80571a762d644728133043a0df240cc7830f1216743c38cc10fa2254c16884d30ef216ac25c84bd08ba1a9c40c867b091a1bb48ed8ca48ff31e443fc48198b3a16ac3c187890fa2254c1c3839b02ae29ac25e85af104a02dc09e88190da6251c8ee9198928f17e41f648e78f061e242ce83870736055c53587d112a607dc41280b9195e2064468c5f907d520963c187870f1233043e8895305a2134c0af80430f0a330c6af80db0cfa19fc3cf8ca517b61e2c05487a9074e27e240cc7830f1216741c3839b02ae29ac3c28cc30f0e33042d584b908ce148c652867d1b1a34bc0968d5e826b1e0c3c4859d070e0e6c0ab8a6b0f0a330c3c38cc10b5e16ac2b1856d0ad232e464b8caf097210c4233852307c632940fb867d1b1a04d469747f58f061e1c3c48cc10fa2254c16884d302be010c3c28cc30ef216bc2d5839b073202d400880db013e1e7c3d088e50f161e343d487e110120e9c4fc811d241229ac3fa85950ada15a464b8caf01aa04f41a8837d0796085c63c8ba104ca18f42f347f58f061e242d783990736027c47285ab088a0f2c63c47d180861e143c1878919861e1c66087790b5e0e6c1cc87992416032406580110f2e29ac09e8caf013e27e40ad82c506a213142b488e50a8a0cb48c5809124191f363c287830f12330c3c38cc10cfa19fc65280a717b51f263c987d08f8f20f43e647978f0a1e0c3c48cc30f0e33040528c83194a19f43cb479987320e541c7838723851e5e3c187870f12330406480cb027a1b6465786ad1cb91e3e59c811889371de42d785a50f5220c41d387490086087e2fe84108387203c3d141978f121e1c2d785ab079645e42d585af0796087c0cb87890f0e1e0c1cd839904ca31e463e8c690386332c724867f177a02a405389d1128e0b4424d8ac30446008446880a1013e010c8c5807700f2290c1aa8b86893709942d585af07961e0c3c38c7d043e070c724867f177a1e243c284cf0be218720e1c21f0b561e0c2d783cb04ca1e1c63e87890f0a0e641ca879b038607042f8861b0c3a48e426781ed11a22ef433f924119f1110e066919a874f0cb408d43498f121e0c21f8435192d087e3c387830b5e16ac1e5882504ca087c63e4265877e333210fc8250b5616bc1e58b5f03ee19ec0cb87890f061de41cc8395071e0e1c63c821f038607040b58281245606145de866724720b2c1938265062223443e38c2902c208943c591d10fbe04f41be819106922e1a10fc5ab0b5e0f2c41281f707de1e6c70b8009074d065e221821f0cfa11cc3c487830b5e16ac2ce839b07320e541c383cb013e1e3c24d87971c9234bc70f83c70f3623440e08197032600548cc815714211e5e3c487870f0a1a742dc861c8f1f16bc1cc839b0886027c2d583cb043e132c33e84730f061de41ca878f0d26466c06580c9027a0b143cb81c10f32028c3cd8e17247a0efc4e8479b8f121e0c3cd85cb0f911e6e3c48783190e31e23ccc395073207042d585af07961e1c3c287830d4a060c7248e1f1bca36d40cf83bd15851e5e265867d08e61e243c387830ef20e542e492490bce17bc91b925322d2484409d8bd68f1f16ac2d783cb0f121e1c057878f0bde48d43a0478f8b5616bc1e58783128e))) (q (q (ReplayFast.packedGroup 6 0x116c11c809e879b0f342d483ce8f3b0d043ac479988922dfa3cbc4510a9216ca329c7810ca51e5610c86508d371a6c2a887568f271e1416f86970dfd1e461ce826703e11e3633884708f170cb43a347798be21922369c59517ba0512366c77f09961652352c15d063e03bc08b46938282141440187bc8cab131c05c80da8237058402585430235191e0ae83290092046a311c669091a11ba2eec2d109a616544fd80da82671e143c185af0b560f2c63f813304c9140e336872a899f207425dc80f0f39126e112844701250e9e25184b719650dee33283498b7e16ea167c1db1b590b162a283a7043e1d22124c545065a1d2408b821f906e07de40787ae832f19942dd40c7818e27dc4e180f512d5031e0638a3301d2312209dc13b05fa0bdc704413f8f261ef209dcd9505f235d209ad17d0ca9031e07780e714cd03160c48de0811f023c437804f112d023e025804d131902266f08e4d052237ea02ac28103e1011e3c187890b5e0e641cd80550142239402387a30111011e3c18789008e27e42d58395011d02263c187890b5e0e641cd80550142239402389f90b560e540448af10042254c047c797233502263c187890b5e0e641cd805501422394044878519861e1c66091c717b619fc0cb805503ee33e409c8e5307f2387a044c13900aa1e243c2878316b2188c167915e808f01543c287830f12330c3c38cc10b5e0e6c1cc8395071e0e1c04480b50142470c4728953008e04e4025802115e207dc67c867f17b6471c31182cf19ed011e2d78055008e1694206408d8f1a04fa023c089018a1e243c1804701c6023c3c38cc107320e1c1c78395011202d48e1895305a2134c0468cb90a46149c3c28cc3065a15140ae87790b56167408b87a90f16208c91985c90de21bbc33d867f0d4e2f6c33c84bb049204d2047c7830f120e641c3838f072a022405a91c312a616bc1cd805501422394023808d1972148c2d5859d018a008457892330bba12e40478caf017229aa062c7830f120e641c3838f072a02d48e189530b5e0e6c02a80a102762392046c089016a1e0c3c4859d07360e1c046855f0ac6325c535807f02ad02362758047021e041c07183d501121e143c1878919860cb42a2815d022e1e9c3ca87ff0a06117404685b50b72023e2ce80b5070e0e6c0ab87890f0e1e0c2d5920b0026254c25c86d5069102362ce8089016a0e1c1cd8047021e041c0ab807f07d9011e1ea8089016a01543c487830b3a0e6c1c3815314d6011c65c80e90ac6337404689530f061e1c3c48cc109a61e14661832d0a8a057402a87790b5e0e6c1cc81170f521e2c4038595011e2892046c7830f120e1c2ce8089016a0e6c0a98a6b0ac603a43c28cc3065a15140ae838f0f9a045c6c687a70f2a1ffc28387050e16313c5af8312808f1e143c1878919860cb42a2815d00aa1de42d785a5008e02344a987cd022e36343d781f70f2220dc10f8748811b011c3c18789070e167404480b50736054c535878519861e1c66085ab0b4a02e405b8caf027a02340628ca508ce14b425d85fb0d9a1caa062c2d109a60cb42a2815d0f0e1e143bc8395070e11cc33e8d8d022e1a9413987a9018e0ae2046c0890f061e241c3859d016a0e6c0a98a6b01721e1c66084d3008e13ac3c28cc3065a15140ae80c5011a329433e81170f561e34232813f8fee1202023c7830f120e1c2ce8089016a0e6c0a98a6b01ce313c0628046811b1e0c3c483870b3a022405a839b02a629ac2d580b9016e32bc09e846709761b4c04640c78f161a9c41186ec818b0e3c1c385fb0629011e3c18789070e167404480b50736054c5358089018a1e243c1808901ca16bc1cc839b00aa0274472812d19aa011c00140c5816a1e243c18399072a0e3c1c380132386254c24d80b9016e0d24657813d0b7e023636685ba81131e0c3c4805507320e3c046808903e22d62044c7850f061e24661854502ba02243c587a9074e01542d7839b07320124512408d81121e2c3d487850f061e24661854502ba01543c38cc10b5e0e6c1cc80a111ca0314652808d0cfe2f6c1d3804916b205ec92180a7129102363c4878301121e2c41887a90f0a330c19685450ef21d242fe87830f1216bc1cc839b00aa02844728785198615140ae85a5011903163c187890b5e0e641cd80550142239441887a90f0a330c196854502ba1e1c66087790b4a19f43a485fd011b0e9c02584110c8d022e196854502ba046a044c7830f1205743c38cc10f3e02244a984d305a2036a044c399072a0e3c1c391c300aa1e0c3c485af07360e6451287830f0e1e2466080c7195e131440387b50f0a330c2a2815d0ef202241b982c5027a031453585690b2a02340a2408990461e0c3c4808917b61e1c66080c7195e131404588070fbe1ed43c28cc3065a15140ae8779071e0e1c1be87cd0dda1ab409e80c514d615a41a58595189e091c18780e3011a04fa045c7890f060dec110821d15e22d643c187870f1233043bc87cd01161bc2063c7830f1202245ed88230fbe1e14661832d02ba01543c38cc10ef216bc1cd8399018e0334535813d058a0d441be87cd014e028465288e50996088410e86f115e22d64045c5c9099d02263ef87b50f3e1e143c1878919860cb40ae80550f0e33043bc85af07360e6416587e112a61a4c2c384c5195e1e6406380cd14d6) (ReplayFast.packedGroup 6 0x1cd42db86090c961902444c29111124174148888922a60b9c17b8fdf0482010412b8003000a3a5c50fc11d0162042c467c473115b13ac231488980821ef60c6824102de000a3d0c03b22dd1e6e33485ba827b02243c387830b56167409e45038f0a1e0c281439b8f0a1e0c293866d0e5104f633891370dad031650f806b1159022655285c5018a0e6c1cc83870112019c10787890f0616f432287bd170a104c557813d22e62ce2355c28505ce09521cdc39b0b920e641c3808900ce083c2e18de9040248cc3d0439b8112019c3de8aaf018a1a9c2e48399070e0224033820f0b5616741cd8b39097a48cc3d088cf01aa03142e492330f36148c53686ab04ca1e1c3c28c7b0e0e31d21cdc5c907320e1c0448067041e0e6c2d7838f24120c5491987a1119e027c44448cf840237b2444c7a10f0e2d7c46785cb0b9e2222467cb5f0f361e1c3c288cf148e17343848ac096b31b8c35b4af58a460fb2557c0c50b6e16d4502c7850f0614843944889940a01a444440c58b8a0312544c06d00de21ea3d0c7870f41291e3c38a47155d25564aa8e60950f104c1dc48e59c9a128c71e40c58b8603140448de904020e641c38067041e1e1c2de8e4d15ea20543d0ca8716b22a242e58a7e818b02242d5859d096e16f457a80c5050a20543d088e5144b08040c748e5894637623d0c7a1011237845c2818e8f431e1c4728b7e818b2bd42de8399070e0224033820f0f422a945c28a6d144a03125c2c2011bc128fe0ed81d092ab128c72248e58f0e23946568954919f28fc5c28069119d28963c3879b0d561abc51240c58f0e1e0c5c3879b018a2b0a5c3c6ab0d5e31ba5bfc8e518de173455d4b6b89d611925b4c7370e252b9e3c2878318e631ac3838c70950f1e243c38a86948f173461240898b8617140444a25995a2b9a472c789144922be02083e0811302245b487830b6e16d43c2872909d61cac457830d1a0a37a4523852111c9291e3c185b70b6a1e14395830d1a0a35c439484eb05ce374402087890f060f8489c89f9882607e432248af8b7a1e0c2db85b50f0a1ca4275872b072a0e3c1c382b7061e14949198815148e29b400889f91a8a22bc1498dc296d31e0c2db85b50f0a02243948d111a0a149c3de4b5f8f361e243c3898d0e122abc62585d1184526363c487870f0a2632512cae5195a31b23cdc7870f06011c3cd8a250b9e31f25aec4a507712d662e685cf17092a1e5cf8a870ba22e0a59cc5b70a4611c2550c4a90771234e0a3810c91371aac12247a989fe1192044c5c50b8616f444d85b50f121e0c3d4842d0c8a0fb40fc84eb0112148c4698de911cb458c6ec48d38b56167425b9233102a23942da83ed09d6234c00887890f0e2a8414b8d530946062c6568c6d0b9a31ba550cd651c862a7e252846491a70e541c388d314db1e243c38a9f182a2fd42e68bf691cb39340c782971aad022604485c50b8616dc1ca838f070e0c54472413d9ca220c46c340898b6a10b41f684eb0b8a170c2de838f070e0c440448523148e00445368d451bda37a46e18293027929b62e285c313f216f42e184eb148e1e243c1864503f22a8409ec5c30b56167425b85c5070e0e5415b8785027a29b417c87091c0a37dc2518c0e954339843cf8e08948f39348b18e3c811317141c385c3072a0adc1c783110f121e0c32281f90b7a04ec0448a6d148e44e46b84a6d8b8a16f43c4878717d22fac2e68815152d291e2e185c5002227e64578291052e3522044cde10112063a3d4c5c50b8616f42da8d371a5634443d4841314da291c2e18d350b8a34442de8d2b0b6e1e1c3c2825505ce06945528af5144a2a7c3558af30e0e27e254fc7890f0e2a7c55085cb15312bd62de9232954b17142de881494db344469a8d370f121e1c1ca838f070e0c4468c82b705220be45f48beb0b9a0632523c285148706940c64a258f0e1e0c3cd8af493f70be44e8c28f0489254e254829318011e863c387830f42254c35586a916d1254e3c187870f4204f43568b9892931aac0c7489b8b7a171444d81f91292254c6e849558b962b9a4a9c9550315252644d81f90f7a170c2e285bd008227ec0e988e72466205402085b50f121e1417382f91292370c6fd818f2292073c1f789d10c36254a4fdc5c51bda170c73080410f3e38244a482e703a525262db8395070e239244dc7bd0b8617142de87890f061914209889b1c7225241dc85b7092a128c2388e2a929338ec71c8dd109d625244aa89f987720634357871492ab069471749498b6e0e541c382e705f237cc472c25511a7004415d489b8f121e0c32284130b8a16f42db8041113623944a48955102a234c1f083dd03a213ec91989d11c7e45cc23849d18f121e1c3c286050c06263665f8aef0ba231da469c8d303a125562da87890f0a1f8430d49539bc639541488dfc929301041f088e78e1a1c2c09948e5808213ac1f048d383aa391c0ed81811b59226e2da87890f0a0f741f7861b1cb221be1f98e2690630bf489c4825834a062a411c04123451f8602087e0903300f40e84803808207423ffc04107b91fde59287f59302012c44747e187de0f723efc89b11a601bc43b47cd80d601b450947bd8b6a16bc2ce84310f511ebe50888c48f531e243c18399070e191431f87a38b8a083a04ec23101391e865b58ba317291e7e148818e879f)) (q (ReplayFast.packedGroup 6 0x10438286b90d6e29b43bd86eb05ce0c340e881d31b7a075c1ab8b5e982b30542324c0fa10619d43df48d380821c14230846509ea13b460a83dd11a61b8c23b86b70d620a4c146877b0eca34fc42284151019234e020846509d630541ee841309da13d42fb841518e63e74149824511a616dc6074c738cce303c637c24303a2095c635c1d50309303e23284eb05ce0ba41778a6d0e621ccc14982890e6a1d746a18d3f181d30561f983d715423e4a469c5f7048a1ae4173875d0e5e18fc39a864b0c0d1f0625180410f822fdc1ee841b00223c7c469921f0dc60a1435b48d39e3e3cac13887d28f8317dc251804117ee0f744698245048607440e9828d05120c8c0eb80110836343c68582030f821f8a469c04107ba119427582e705d20bbc4698c150dc61adc358823d0eba1a1c39a872e982b119427684f509d6106c20a8d0f1a163cac33387310e6629b439a875d0512303e30386b10c9a1ba420b4c01823a018a5fbc46507ae0ee25bfc1df07ee18320fec1a708ba1c140fe8b7f0fae3f5a5bfc6750bee0c3490f828516fd2fa620983dc8c9f069c814864f20fe09bc3e98fef0faf128c5c347d38cea0c34129464f8946193c5c38fee8c9f42b432780410946118423284f51bbe376c3828245051a0a240e8824303ae07743e98aaf0d62211c3b2464fa15a128c23284ed09ea13ac23082e70c9e0a4c7cc88d317463c9a35ac6830485193e17482ef05ce17dc6ef8ddb0e0a09043e986b50eba1d94399872f108a211c3338735215e096423b8aaf101a075c32786088fa7095c23986e10d0242bc33386a0834f1f4c0d390810bee19d42518b871fe21efe186921f069f0a1453641a78fa6010438281db0f7e0a140e781d122ee128c5c38be917d6069c0b9846507720edc1eb85cf0c15069e1a782bf06361f5c17f86e323222ce40d382190ba92fd63ae86b097d736f490f8d6a8faf0c6c17f87d7237e098a5f4d07f243e3fba3dfc1db0082073c0e881f90f7d2f76139825297b719d41294ba184ae094a5c3c4fd08c91f4e3e98b8705263e6c02084a308c2119423984eb09fa3fc45d082e711a63ca45d1c41b07712e860e8824303b2095c7558b9f823a02c25cac6511bfe20225c3c5f7048a0904173825d216a199c5bfc4a314db1ae4232875d09d61cca3e9c7d303b601040e8823d1067001c0bc47d383b601043e981ce904f0d4c8eb469382b61a4a3c8c3370f21206e0ae920c8227057408945dd82be1772162c15d0589204619291c08b1b05742c6424982ba0922407c15d23151e563c087948cab057c32a478b8efa1e2a405c78724251fa63c391c88de31dfc37846ef8efe1bba08cc15d0231045e0ae8116822b057408a47638ef61d8a3b2c77b0ec91d863bd87608ddb1dfc376409382c2024a06dc15f01b51d163be87448e931df43a447438efa1d0a3a3c77d0e8d19463c086508f871fa43e147b18fd21ec23ddc80f0f751fbe40d87ee8fd7206c3f547c190361f023fec8270ff91f3e41387ce900320cc40047d590661f522cac8110b2920264058594900f20242ca4805900e16523f2c8050b290df63f2837c8fc71f8c1be4a478f1202243c1863e8283056c0a0414382b6050a0a2c15b02890e6e2fd839a8f3315cc3cc469b8f0a1a6a41ec787239d1e763c2879c813b05a404e483b866247da24dc16109351a9629c86a4864f022419347e785b648423eec2db237502860b480a0813705a404d409f82d2027a094c1650251055e0b1815682a7058c0a9475b8f0a1d6a381c7870e051c063c387008dff1e1c37f46fd8f0e1bf237dc7870df505560b181548eef1e0c3bb47598f0a1d623abc7850ead1d563c287548ea71e143a943cf82d20f3a3e8c0890fa11f6e19e91de8fa707e40ed82450f7f0b9c53646cd8c96104c321441786fa16548f087e683fb01048149027204240ac0fe81d3039e0b9c17b81df1fae3a3c251846509d60fc608e810a83fb365c6cd80410fa60a3414481fd03ae07741be87dd0fce20f43f4883b0f7e204410184a308c2119429a84f50eca1ac4366841707e20f720fec2931f020a241468d971b3601040e882e705d20bdc7eb87db1e1607f41be87dd0fce20f43f4883b102220e4251846108ca14d427a87650d621b8c366874507e218323edc4a316d6234a3e9c1f90fa6091224cc4990fb6433481a90cf0342076c444c00702e91f6e3cf87db0522454c0e587bc8fb707e4148905120aa454c3e9c2e7038a29b23e2c6b908ca1d742758a468933222424c90e1207606840c582011e72063414b849f80223ea224cc0410932435c81b81db039e456410082971e6a00447d2449980821f1424c81db039d12660208d9d1b3e073c0e981d703ba063c14a828b06fa1f743f3883d0fd21f4c40882ff09fa11942319149093e126429d83f10b291f1602081ff04022dfc0ed81d1170a0a2c14b818902e61f1479b80111f4d1f1618d84a308ca13d427e82ff0fb61f4c3f4883d108e1f1413186e30baa1ac43c08764970b067c0c64b7f840207fc0fd90391e1a128c2328b85052e2dfa5c2c5f71b3e367435c86b70dd61b8c5af866720792dfe0088f8296bf1d7402084eb09ea1ccc3b282e71076074441e81dd16731f741be4aaf86fa1fa43f348898522290c4444aa582560432536d16309d6291c3ae84a30d71291e2fb872f0e66) (ReplayFast.packedGroup 6 0xbc02851e185f209128efc47b075945868e9918c8e7b1c248b0421984321e54409881d103e474c557880d0e7a1d928eec2f903a1476e0028002a3af091c0c251cf89d60b9c39651c98e0e22ba8e1ce27077a3942679c399072a0e3c1c38cf3077a47c28e0c00f232946ee2fa840507d1329e0448ca683fb07640fe4ce999d246be01981ce902b004c40a51a9801a0ea28ccc00d232b0ef41d44de1833e06a46f0519181121e243c185f10c81462e2f8863ea2ff04a419c80aea2f3151c29751778cea46828b4c33d03e9347668d8d1d0b65457e339852508dd456637185d4a2af0eec2f55155833a05f28a7d14d030144de91d91ec9bd308046f450b585220632856c29703193f5e239846c9f3714946824d8d866e089c1ce4cef8e661cac2a58d8c99db33bc676839c9f07360c6c0839c9ee717dc10491ae9c9b0f142ec4e498dc61762721c47b0d1538f614882409c571b8c3434e1783aa357c0c04de99abe37a26f9c4530cc537a602091a3030137961fb83f31d4533e633a826b19f1378e1488ddf831a06745fb81829bb70efc77d4dd9877e3cc26e1c28503192d7e2758b5e9b7b128c1db4cada3aa1d9263fc3c7195909de0db82770305027622a809c80e3303c0388c7f002635446dacd751e1d366e1f983ac9b2f07e40e94d8d86761d6a6c3c2d90dfd35ae339846c9a770fbc69d407198fe01c46078d6a9aeb0efc6564d6b802600547898c991f11357e0ce818a98ff010463f8d5f07e60f7c2758d051acb125463c4d5f98fe303c03883bf1ac931fe6af8c0f1ad617dc6a88f0f00223e1414b84a9031a31fc0d285bd208d35c637183c51adf06942ec4c7f98fe063a6b5cc0f00e241126b2c3b7076a12a420d8f8900223c4a6afcc0f00e20104813867320460fcc1ef84eb08de356e23980090759355e24a83b69aa719cc23746938ac61a4a6a8c41b0f420ee427584951a09352633985f71a8b16f42dd4d438ce6463a285c50b0a2e16ca682c67308e101c60208d0100e11efe04a805c851304741f88107015a02c4182830b02c60a22038c7bf181e01c402080131a0a3c3a69fc04100052fde12b824096bf0b9c1f84123820e059409185b28fb313f41f047c585260eca397c47308c51cb639785b90e591b3605f802703190bfe0ed81ff833e22220d3c6e30ba501c638281a70b7a0bfc3ec86cd03ae07742518071052e063c10081ff1a7d01c603887c518f23e123e2c01118f23c3a038c041040201c48c246cd8fb217dc02081d1039e1b3417381f904020fcc78784a300221f147c247d98bee076c36687bf89462fda17fc1a70b7a17dc2fe83d505fe128c8118b871fae1efc0ea81df1d1e047402e806308aa102c2cb85130a9e042c08380ad06161f5603b80c302ad1efe1f986cc8d630a5c0c7441d8082073a17fc4a30f7d01c65c38b5f031e1074148829505160bfc3ec87d50f7620fc0a0876500e21ac40b0877f23d934fe05f80c10d721adc5c3815f05a215bc0a1877b19071eec1be4c7f83f2320a5afc075031e0f841a88291052e13d417f81410f761f623e2c2970f891b3602086cc8fdf1fbc40447c188c2000c1d083b68f7f16f42fb804103b60ee420987c107ae119224cc3f307b90d3e26c86fe834f17dc22e85fd07aa1c140d38499069e19d40208d3f09462e1c3df8b5f050a487c63f80111ee52d7e251818d22fe1ada3dfc5f70e0a0a5c06080bf16be063a1a7c4a30cea01045c3834f0f7e3f7a1a7c67503b60744173834f04a92d7e35c86b708ca056c1ac82d103f61dec5af45d18d6e17440c64d3f8342076c8ac817303a20a1412b82e7049d34ee27583de9a6f076c0bc4d2f8402073a695c257030934661de83b69a231adc358877b06a6343e63987649a170f141db4d0588360f72680c009000533e61818252999f0c146674cf78cce17dc39987310ee21d341ce4cdd84ee46a266cc1f9039d335622a809e999f0c2c1ce4ccd89ce02ba665c27b030933062239186997f1c5c2dd4cb185ce0742657c36502ad32b61f980090751326620d8aa0992f128c5d14c8784ae090a641c6b90eba2a1c3244c7f97463bd263cc3bf076d31d60048f8498d709cc3e94c1583b606a44444c0f80822fae0038002974307440bc82e7174129b610c85408d9b073c1ee860b03f21b323e0c1cf0c161bae0fc864f8c96190a028c087000a01421d9c25d04810a2616e839c83fb002c0ba41a7834e193c0fe902b09460a245c38ff0851b0bdc63742898512420490f87d3050a09c45ac90b48513010414483dd08363ca40088f9b052602fc001801d076d0a2623283d707660ef484741fd8c9e07f43e0828909462e1c7f38675051a1bac23048d3866207d2375cb8708e61bac7f986e30d6e0a148ca46eb84e21a8c39a8c6b0c19105623d8460851b2e1c46942898f82128c5c3846105123fcc23d8fe885131f042518b8708c2119427a84ed08e635bc6b585f70082199c46983dd082a29b414486e10dd21bac34e86a10b2a1cd412b860d048207741468aae85131c1435b86b1051a0a245af4a6d8c9a075c30548d387e63fa23e0c4a301c6010438285f70f82234c60a914907ba13d4276841508c229b460786e308ee1adc35882850ef60d4c3b28beb18e720344224a6d8f82128c4698c15229217dc333804108c229b4142921f00060edc1d0907894db)))) (q (q (q (ReplayFast.packedGroup 6 0x104c47283b8810304ec444838f0b72291c209808105f237f433b813d077122264448955071e16e43c48783011219040fc8047148e10b40e681d303b600e46844955871e16e43c48783011219040fc8047148e10b40408ab51a59222644481d5008e0e3c2dc87890f0602243208cf303260602444c38f0b721e243c180890c8217fe0fc81cc8b5f0fbc2d5c41307d116962758b6887333194532439581d227021c7c04701121f42167c2cf16f50e1e17c81d2859f2df43838b748277020472c82cf1cbe1e243c285af0b5616947138ca71ca20f248e1813b1c8a124c23d83a518ce17fc631413b9c4e011c2d785ab07320e541c783870b920ef41e488891c120c441db849502760004006800f19fa47141468d950a460fc209dc04707520eac1f7847308da11ac33785230275222602380890cee1f462fc85ba859f1f4472883c5076e489c72282cf12a91f463c38789011217a40ce87d11b7648b444447d18f0e1e2404485e9033a493c8a38ded031a0a143e88e60991719dc2384c8983be46ba539c56f06b24812506c3590ec923b64ad80b911d927e68e9876491cf276452280e7185d21be2928106902b2c944c180e714151eb64ac8a0d01de282236ec1f7022d181608c849b064f35ec3d642cf81121e1c3c28665191906e60e886050e2504ce2fb8a46808f011c09981b904cb07e441141b981121e243c181b90c8217dc02381d5026601040e889f907ba239c43741b98f121e0c674404783721b7402383270301011e36e80470372099404487890f0e0b3c2f4832783260c9a36ec1b907320e1c10783268373099400980470dba02243c4878707320e5416781b90bd11b762d785ab0f1202243c386dd0301099604487890f0e16bc2d582650302322436ec6dd102909961328c8901121e243c38399072a004c02381b90bd236b2132c0890f121e1c2d785ab07320e546448013037217a41e88de104ca29ca644c1330082336419341338266011c717878901121e1c040924f1b4e001c2f4819d1c6231f60ed8174826704cc0fc8c7c826702243c487870f06011c71785e7077604cc3224c7d9ba202243c48787008e38bc6af85e898f70be48c24c698cd616ea632cc4701ce27d262dc501115d21be040886f1cb1316628083de98af003c0bb4c25a366201a611c47b07550b3e04082cf1c8d01ce01c8072983b095c5cf4be9894e11925dcc03722c92cc629183ea95cf07e455ac03903a5285e5148a17017623ca44dc707146504ee09d838f070e0c4404087890f0e1e143c18c23184e30a46128c1d0bfe395444d8dfc8e7b1234236459d88360ed209cc41b243904ce20983b4808f011c39e859d078a172404087870b5e16ac2d2840b0792342c24a81331c3e01041f9813918b21aa472e8be923d104ce2d785a50102102c2d585c9079204cc55a80410f0a1e0c4fc84eb03a20b9c473872d10dd2ad63c487851a4104ce04087890f0e1e141cc838f18ae316c62c8c890cfe1734598813317711cf61e283b70b5616bc2e483c9010216747298047078a02243c387850f06125439e8ab50daa39543718c7d18f616ec6cb85f71cb12ad60408787071e0e1c33786730cee395472c83111bfa1b8c17c8c248e7b12540408e1b1ca602243c387850f0616ac2d28e3f191604f4249847b0daa19b46fe8c6518d2319c39e8e58827b020409e8c8a8b3b2ad41e285c90b5e16ac1e492270102386c3c387850b3a1a74239922b242636ca2cec0810b5616942ce86650cce12dc6458e590a522b9a55ac3c50b9202043c487850b5e16ac2d28ab508160f246448d218c06181463b4c898f121e1462b860118b52d6e2518460956b1e1402380410f121e0c8c881cf03a227e40fc82e709d61914396841310de0f722e9c3f3074904ce5798ab4808f0f140408e31246a104c91b8e390f0e1e141cc838f148e17dc71d80471c661cdc37186870bb2095c0ce818303e6369c0ed8b5a808f0f1491b8e39010238c491a841324721e243c18645008e291c2fb8e3b0f0e1e1434e84730ba604cc2ff83a51c19174e0fc8e39247a174c690820b1ba2063c35783b68ba7020471887870f0a16bc2d2803903a6073c384860308163222023c0470ba648f635483b6a47302243c48783247148de91a8413078a02243c48783246e48e62dc863ea46f02243c387831aae1b5291ac3c507690ec635483b0a4670a4c35b51cf8f0a1e0c0e991cf08c948b60408399072a0e3c1c38e5903b647123c7c04b0f1d48261f78be8a3930fbc1ef486f90de38ea39ec70901021e1c3c2873d0486394c12b86650d3d365e02087090f121e0c8e484131b2e19128c8c041241227e63c487830082073c4fc83e099d3104c3224af382f607ca4c6c3bb0f0e1e144c685cf0b962bca040cce9232216bc2ce922d010210c2916c0890f121e0c8c55229850a095c12852238be216ea90dccbb0e123112909c00f075533ce04487890f060e641c3820f085a18fa281c1d503990e6e1c783870a060e6c1874ce999d2329c2fa919103f21e243c2861b0c3a0fbc20281d5235e33cc0e78001075133a62fa919103f21e243c2861b0c3a10140ea8ce8940b19cc5025211877a0ed2907c0370005483691d8804991b1a742398c8ca41713ec232520991ce07428f8d19b015d39866f68e61052238228f2c3e30a5101460078174805f) (ReplayFast.packedGroup 6 0x564269880d088a10ec1d84c7382b22abc40f8167126205a445d85ad0726111c0aa84170b92134c3808c448ca7058c515856f06b2059c498816911761dec2d6839302b20b3416182d105922ab45f38c45176a49b462184470ca61c0492a86a70d8e30e48c68c3d098231ca329c5c90bca194c610881d09a22032936c5b1072e1784331526b80422ab2934c16302ca1c343848398a4cf058c0b28707072b0e5451852659afa336c1fb8d88a4c7119c6d3518f8b8a19c48c75261855a497e3388254a4bb0b4c15d525b8602094a700c0391a5d36de2b884b88cfb380412e8db68997132c33e86ec81ff03fc92cc54d0251495e67e8776a4ab0b7c34c8702814308c4050525389c2124a928c03d00051f6601f87d8a49f19b42f98732a4970fac22483eca48317cc333874b0e61103e2a4840ea43b00cc89e4e0d801238328fac473016137b62c187769b1b2bd42918d638b7211c26a7c25305a6095268ec35b030a37b40c14d05889219cc3c886731a0a36342374cf1890e12bc2354ced86120aa412a450389d633b42818cf10082004454f8d4e99e348fc281c16902ca140c1f1805f23ea140c1f1816502d2017c0088503082633b41dc84a52439140e28185ad19da117468e859f002212e41cb85f91ac60e4c00981c10b620f446788dc71a9a12941e281a5157533c62fc83e907de4902281c16902c6347404181f90bf2358c0b2803d00663614678810524860b9c281524985ce090a68ec0390bf20fa41f78d1d1ac634a4920c001232948760198cd69ac733b4275921d1ac64874676845d0b5a167c0b18167248e00e49248011248149260b2816302ce149c0829249048e02aa924c38d070a0c42923c4b701ad47d601991f49ac7119425184a51ac548762df921d0b7549161c6839703e6490a68ec5ad0b3e16c42d380391a39487667686710b4e167c22e866d0a5a36960b28163071a0e1443d4d8185ce0412676cda502d2058c0b2803d006633b492181d500be0fbc9228d81020a0b9c90e5245807a00042918e0d1af133b61c9838d072e0e14676852319b5490e0b4816500b9490601e8d029b4b369491fc0410072347a91ec16902ca017a6d2cda502d2059402f922aa473010401e8d7ca46f1bcc34f522d8b8619bc2dd522b808200cc6754da580263692913c7370c1936960b481650b62169c205840d00ba07540f680411b9a07fc6d2521d87260e341cb8385006600e42918ced1a4a17fc0b4816302ca020c1f1805e8e83045c0a087b30f4d150606d87410a810c9e08c8327012548160ea8178a3ff19ac12851f58072334a8f4c4730165473e0f6818482ab0894223865282a30b5411481910381034e33b80d304aa05441af81550966473a069c67706ca034c0aa91cf8aee11c28e2c4ff08c5470e0f581e5011146760f181e9011146463a5872aa2d7171c8de51658bf210b41f45147894a118222cc4730159026e0d785c1079e026c22c85ea9cc306bc2e08181079e078c2f58e5f88b2027a72ec11d0209396620281ed00c139561b6858302a9394e23980ae9ca3152c3ac4e47835e0b7c0c147258aea1c943bb4e458e5a1ccc333875a9c8318fc324822d0cc5135e2b884d69c7f0fd41d44e3ba41a1d1271cc4fb08c538ce0c282db030138c60088d0508de38be26a84bc9c4f0efc8604a0584f6281270fc181066e060a70dc6d70dbe13643814e0d877e0ea2704c4fb07c1381625884709bfb0ef41d54dfb8a42341226bc4d7063137de2a4840c9bdb0b546f040d386ca034c2be81569bc308bc19880889ba306bc2e085ec9b7706bc0c04db382ca059c8ce4dad8072000a43dc311020903160b488db02c621ec037889f1b2e02dc06280b507260e140cc82ba9b4f05940b380ac9b2f05a40b181671296214c03588fa9b2b19dc2364d918c3a187c19d85550ead363626a8d838af204ca69ac5c30ed21b52696c35f0aee040c0a946ad876e1ab40c64d27851e0632690c5fb07d5342626c870099fb17dc2de91f899ef12d4337846c8fd30b8c3f4467f8a8a48ec8c4874705fa0462165c2cb0cfe1bb2679c33f0c321d62667c2390141329e3148c8d8c5e16ea523d1f90eb5281609280aa931b139c38149558a420faa472c66d0941222632b85bd0f2e0dac31f47978b7a195c32147918a92153c237478980c6017c118809e8f0f1684093878589161e0e05880ad05ba466a2d9c6570c3d142e2fc840307d1011e0238d8c8513011c144439d808e33da091c04702450e6e023850a871f011c6674319808e1e5a18bc0470f2104f602391f48277011c8ff4133808e16ca044c0470739020618b837f0631011e04081330826011c21685fb027a04ec1cd808922e234d2044c13b027a011c04085fb073604cc2098039011245c47024089808e02043c287830bf61e24044864103f204ec09e839b03a60b9c396852705ee473c2518d90827b020402385fb140a04ec04487890f0a1e0c6fb81330c8210b40fc8d270072074c17382f70e5a149c6c1413b808e02042fd808922d50206023838f0b721e243c180890c8233cc3c38081032617a2040c88902760be41c785b9148e104c04092351bf502061c785b90cee19c43358a470826020472091711cb9020609d8081027a1cdc1c785b9008e1e243c180890c8233cc5238413076a064c4c6413d871e19c433b85b9148e)) (q (ReplayFast.packedGroup 6 0x30842a284d114e517360b3893102ca26ec0b18a2b02b219ec34c86971872319429f84cd1c750ec6075816314560bb40b2838d0b4e1e043bd877d19a2310c0638c650e3218ac523422181d6059c4988169117649ac07585cd09e608840b488bb05da49b41d88447188517360b18a2b02ca0d641a880c709962f9a279c16501d626ec0b18a2b071a169c192832d176a13cc63243b182ce24c40b289bb02d222ec0b18a2b0b5a05641be91ed038648ec0118c210fd2173461c853f099a0ec420b45cd8cf61a5463285450e8908860b488bb04420894556926d1885172e2d68163059a0b245018a150d321fa2165c5ad0726058c42388390ec61a9c37f867b0d2a0b2a27cc5ad0b3e0e4c1c286bf0e02495c37f44f38d2e1d6a0aac16301ce05a443e831f0b5a0e4c3c987011b0e23f453285c90cf61d1441a8dff02a9132e2d6859f07260e14360870124ae361a165c74514c903ae165816301ce20a40b4887d01d6006600c8002872b05940b391e8859705941c685a702ce0b2c4fa875b072a1a5c34a80b2872b169c1c68165059627d43ad816312ce0d2c0b4886d105216c41cb89f30642198c4f88395063a0c6c4c589a3099600844bc44cb871a0e5c579439582ca05a4436822509a60b443bf867b02b22abc41683950de10c862d3838d0eb233f43ad42f58b3e0e1438c837b24ad0b2e0b1816512ce0d2c0b4886d10521cd419082f513e60b4426982cb0e5a132c2e484f3042e08944cc863313e113ce39a872d05a21df40b2816910da058c4b38159155e0df43f8881f038617dc61291870e6227c433986310c66277c041856d00d6349432a8b870841132e168816502d221b40ac85b1072e198c4f88225088e461c0b283970b62198c4f883958b960e544e543b18262036a1cac5ad0b620f4a165c77d02ca05a4436816312ce0bb42cf81590b620e5c1c28e5705961ddc063856f072a172433189f1044a32b21cac16302ca259c2b7877d02d221b40ac839513e208942238aaf082e20b439f86f0872b058c0b289670ade1df40b4886d02b21d944208845108e46cc55786f1042e1cfc4cc880d0c6a10ec4ef42cb8efa05940b4886d05da058c0ac86a7059617243778821105a474c5578217044a26644f886330ec2031a165c6a705da395c3be816502d221b42d6816302b216c42d383970cc6393c4f882250b9a180455789791316211c41687610dda132c16580c70cf6279c4d187dd092619c412a86d10f190bd6190877d02c605944b3834b02d221b441482ed0b5a0e4c0ac85b1072e0bd406383950cc61c0438189f10d4e19ec1128761107e211c91d8aaf0e8a0b2429e89a30d32279a1cac16502d221b40118021139617944bc42f58e6a16b42cf8393070a0bd43bb86ff0bee199c39842f582c605944b3882905da059c36086bf135a035c05b87691acd0a6e59c87c705350bb62cf83850e0a0ec43bb82ed0d821afc17a82fd02c6059c06b85a7071a1c143ac816902b205942d88397145622ec62389bb126230f45f3877d0a8a0cb405e84c70ad20b0c1a88d590e6e3574379866318860894223841685eb1c142cf83850eee1a9c2d3838d0eb2058c0ac816709e613fc27c82f506ee0e543be865301d2178c50b8a29098e201c3fe84aa8ca71df40b1816701ae05a40ac816512ba21844d389b9016e0b0c1a884c7095635643fd873b167202443f242f582c6059432942ed8762169c1c687050eb2058c0b282ed05ea194e07a80ef0e1625a217ac7050b3e0e143bb86a702d2059440e82f50ca6178c0748861088e10ec4de8631136d194e1bb84d305a2169c1c687050eb20e543be84f909e605a40ac81650b620e5c329880d0b9220ac33186ed0e72105c3d280e910c208944de47a582d2058c439822514590bd62d3838d0e0a1d641ca83770b3e0e143bb86a70f4a0bd240ec16302ca28bc07489be872b058c0b283948f4b05a40b285e301d20d54430898f088e18cc4de45e382d2058c4398447087628b43188a2686ef058c0b2816711de03a447942f586ea0dcc1bb84f909e6058c0ac81650b620e5c2698653101a1724415881d0cc61bb439b8651145a03a44de42ed8e0a167c1c283b10eee1a9c2d3838d0eb205a40b181590b620e5c0b385e30cc649c41768a2b1176311c4988c4518861df419682d109a6089422392670f4a2abc09780da85db05a40b1815905da0bd441480e714c6299443e926f14c149c60b4815902ca059c4dd89f513e621b447889f105da0bd4937c77d05a2134c1128447155e499e416881f0dda1cdc32845e38e0a167c1c283b10eee1a9c2d3838d0eb2172417e85e298e727cc0738a62984b05a40b2886d02aa10ec4f8863113bd23f6073854514c920a60b1816502ce23f407388f08ca71dfc16884d3184a1bba2f1c16902c605640b28167145622ec62389bb126231143be854505a2134c3778829105637fc0aa8c430c6230cc2b6843b10190ec62d3838d0e0a1d640b4816302ca16c41cb8167018e49a493388bb12620ec4112822118862ab433185e3004630821d8c1651376169c1c687050eb2311c2a2832d02c628ac2b7835902ce24c40b488bb0ef605642d883970ca60df45578847231a1a9c6398c430cc60ec462285df184211142688416876305944dd85a7071a1c143ac8c470a8a058c515856f02ce24c40b488bb0ef6) (ReplayFast.packedGroup 6 0x35b46c7870104022e744a48b9a89e7058c0b2810902d2340c0418413085a35f491c83e08977058c0b281091b26045433d80f306fa12ec17c8d7305d60bcc31785410b16019c27985850ade27dc65c8605009246ba2c5c397070a1e8a2a0c16302ca04246c985ad0b3e0e4c1c68397070a04dc53285411f06170c6c784b709462962279c62f0976036c2fe816502861ed491d918909e6162c22084470e92321465b89f10c3204640248b5489e7050c3dc8dff01b617f427984ef197113ce3dd88450f7237fc0b181650212364c06d85fd0b5a167c1c9838d0e1246342e185bd0e0213bc65b8cb50a821aa425b8caa89df089432844bb81b617f40b18a2b189215bc1ac821f1886089422384bb0d82050a25dc163145601ac0348c330c7a2dd210fc1651376036c2fe84bb165a185430b8c47185e1514196804b043d12ee0b289bb01b617f40b1810909e60ca40248613188e151410fc749043e046224dc60f0b750df691180da81e7036c08a816302ca04246c9837d093635cc25d85cd0caa158438384ef0d22488c2da816302ca04242d683931a8a170c6c2870101e513be0b181650212364c1c9838d072e0e1429c84ef138215047c140f382c6059408485c31b1e045466480db0bfa05640b380f3126a24cc374865281e70454079816302ca04246c98cc901b617f42d6839302b20e5c1c285c30b7a363c380875f0d36083c03386bf145e312c0a18225088e1b0689f86508d7f036c2fe85ad0b3e05641c684d30d52194c61f8c4d0a8212da34dcb770d362de2079c0db0be204540b18165021233242fe85ad072605641c68397070a07e407986410b8616f46c7870122e23e0c2a08c51189a1a6e26986528d2317c46b6816902c6323434882011a06020c34cc62d0b751a465bd86150c2613cc57d4655999217f42d6839302c605640b281671466270c49c85630a7217c46a285bb0b861c0462984d30ca6313c316862f186a03cc5be4653844a111c5ca45cd82c605940848d9306fa036c1c9838d072e0e142e68f8309f635f42fa85bb0bea0e141c68393072e3e0c6a285c31b0a363c2518d191af117360b181650212364c385870d097635b424d8d7306fa036c1c9838d072e094c2a082711ad217c46a28d850376068457b44bb82c605940848d9306fa036c0b1816502120e4c1c68397070a12ec2fa85cc897717142dd449b82c605940848d93093612ec300c2f90066074225dc0db02c605940848cdb097617962fa85dd880a0faa25dc393071a0e5c1c285cc8937058c0b281091b260be408a80db07260e341cb838509e6126c2ee8cda8937058c0b2810909e6036c021849b097635f2279c1d502d205940328cdb009a01244da437d82c60594084866b0cca0df46b944bb83aa101466d81d9156235a21bec16302ca04246c791e105260a4469c80151ad904560b181650212364c0b4838d0b4e17941be8757022a1a4433584bb1ae504560b181650212364c2f281150976094c6b944bb82d2058c0b2816705f221cc4268861118622842b1853906b20c943a0843f816e091208ac38d0b4e058c0b281091b2605a42f2837d0eae13cc66480db02b20e5c0b3869b0c0235cc17c8873111e213443088b70ac6186430a8539099a12ec45e843f050220140f8918900860452300c38d0b4e058c0b281091b2605a42f2837d04e61d5a2f2c16302ca04246c98169071a169c45d88e305f21c246b988e10eae178e3358bdc89e707540b181650212364c06d839302d20e342d38397070a0df43ab84f31ad2076466d80650bbb10142e6cd7d09f6188c7c1454184a61a6c23744f3871a169c0b181650212364c0b4837d0eae075455844bb91661c3446c449b8b62169c1ea840c876319a4237437d86fa1c2c38388c286fb230438688e881b7036c0b1816502120df41d88d7d07de23421d8c3ef02d205941ea805f24c90df606d816302ca04247068d78864305a40b182f583f210b404141178286045c3da42ed89f63e0a110c6f30bcd070e37985e8826f04dc385870914cd04de44d8a2a81e707e40b48163082603ca098c6dd06f903ce04180f2822f462408b40f380da340a06dc0db01e603de07a80ef01ee05940b4816310ae059c00c88ea81e7058c07980db06ee05944ae80ed025f05a400c887281e705a40b280db01d203ae43080f300320dda06dc16302ca03ac51580db188604bc1ac8355018e18cc5ba412f82ca03ac4dd8163145616c41cb80db1886198c1908c65065a15140b389310442311426982d1076205a445d82ed02b204bc063856f0eca2114423880d155e10ec10b8c330c6a2dd2097c1691176058c51581590c6618c45ba8c33042e15b421d8416822315bc50640db82ce03ac4988221188a134c16883b102ca26ec0b488bb02c628ac0ac838d0b4e0e5c0978c650eb21d6c08880db064a0ca45da8b2d00422bcc556411182ce24c40b488bb02c628ac0b2835906aa0d440638b7517ce0bd401081511559036e0988447044a105c1be81110976070c24d812d01b504c61128130825f089426982d1065a04bc098c13702621502097c32d0a8a111c11284d305a2105c09785dc84430ec40758167126205944dd81691176058c51582ed0b5a0e4c0ac838d0b4e13cc11082cd05860b245568be7176a49b42658c43018e111c2b785cd0eb61bfc3f48c650d4e))) (q (q (ReplayFast.packedGroup 6 0x394073816302d221f418f80db0bfa16143288117069603cc3a381370c6218cc3e68a4a869705a40b1809101ca039c43e80db02ca185432387ac859f0564072831f23da087c3f18dff1af605a40b1809101ce21f406d85fd02ca024c024804b0f5a239c30b84ef022d087e0b4816301220394073887d063e036c2fe81650882111c47381170c26185c07987ad009219fa0cbc5450e9103960488163145603940b488bb02ce00644984135844a111c09a411782c605944f880e714c1044e04885ad07261c0441481690bc2177c0898021004e232a089c16302ca25e40738a02821317c40cb40c58122031462240f38122058c0b28398818b058c0b28c728123036c0b181650212031466d80f30be6024433687310e6a493c920838d0726362c08b8d69022635cc141825d072a1a2a08bc16902ca07b402e41138cda17cc12a86cf0b75024604880f30ce6036c0b18165021217cc398846f08e61cd49208d8b02ce02ac12b868a81230e141c6816302ca04241c983971f06045c1678d391b1e129c2d680db01e6490437f85f3018a336c2ee8d7d1b1633240b485a708ca35e424984ed09ea087c64f88df14a230dc4f286e70dca0d2c18f881b0122044a167c16302ca04240628cdb01b603cc9208d8b0be605a40b380d7050a017402f81ed0c3235a43988675076635ca08bc5ad0b3e12da062c16302ca042408b82cf01e60df4339866d070a0e341c983971f06363c1d385ad0b3e16c400980151a0610c425b8d39010e03121d3c4a7002a34e21bec0db0be61cc439985c50be632fa176c5c70b75045e08b82cf82c6059408480db01e649046c585f31af2003410f83eb07de0eb210fc393071a0e5c1c2847308f6354c7c1411782c605940848d7d006a045c1ee816302ca04246be8d6d01b603cc9208d8b0be6087c0ea81d91ad20b3c6c282ed1b1e1da492742ed8dc60bb432581a50ba90bb630e87351a5638aa167c4130be6195c2de863f197e187210fc16302ca0424209803502d2058c70081cf1a0607e4041411782c605940848d7d02c6059408483f51af1045644a804b131503ce06d859f070a17c407982cf043d03ce0b181650212045c0798d9301b616b42cf8393071a169c1c287571b1604546c787770dfe050c6c286e3243632f20a1c5f10cae16f432041158b861a9c0b181650212362c1c685a70eae03cc6c9811701b617c466485ad07260bb41be81150c82085c32b87030286058c0ac8167145624c46238c49188a0d642b78739231a0b448ea437d82c60594084875d094235cc17c871485db170c0b181650212036c2f88b7502870be46bf8d7281e70e342d380f30eae050a079c0db0be2167c1c280f3059f1ddc105c5c3032d050e0b181650212364c06d85f10b3e05a41c28167028604543bb85c3094235cc17c88730b761b2436580d7117222ac05e8d388287045c0b181650212364c06d859f072605a41c68397070a050c3bb820b06fa340c041842d059e35f433782ec86fb33242fe843f0ce21aec6b982f902c605640b28167141e24444c7856300d614e45b886310d35082e0b181650212082c167c43f01b5082e1c98163071a0e5c1c281670cde19c436486cb1f0635cc06b84fb05f234e46be8a17064201a46814143859e058c0b281091b16036c2f88cc90b5a0e4c10581430dfe1c0c2e186570c81050e10b816302b2059c1d382f305d61c2c4ab8a6f198a158c034837d02850e9e10b816302b2059c519893918aa314c2b1806906aa050c39c837d85a2320a167c16302ca04246c585ad07261d7438685610e0e0b3c518835700d2050c3dd8845231a1a9c37f84ba84170b3c3858ba4822f0e342d3837d043e1d5c2a0816302ca04246c9811504160e9c386870901b616b41c985f1022e32ec37f87030ce2351208bc38d0b4e0df410f87570a82058c0b281091b26045410583a70e1a059c384894f05d60bcc66480db0bfa05641688117196e0894223917d09dd045e0b1838d0b4e0df410f87570a8205940848d93022a082c1d3870d0e1229946c580db0c6a195c6498d8500d61b8c08b8d8e874f0bac179816302ca04246c580db0b5a0e4c0ac81670942363c37f83a70e16254465e86e305a2361432b8cb9044a33021d3c16302ca04246c780db0b5a167c1c9838d072e0e1466286e30b9a19dc1d38f828b9b36142c5c5f11a8915060b18165021207e45738d0303a648e4279c42d128d12ee0b181650212332406d85fd02b2059c62389c1126e314429c86e309a6361432986571899128606d8671087f17c4250420b82c605940848d931ae60be40b18165021235cc1cb8385041635b41078245051e004469c420b83f2082c55a8d0286fb07e40b181650212364c2cf8397070a1ddc1be8d03041e00e493083871ae50df62cf83850eee0df40b18165021207e42cf83850eee082c6b68d73087e18dc31d85ba887f058c0b386c90d96035c90a8d3886fb18dc31d8d7e822f1a9c0b181650212364c1c685a70eba087c3ab811705e61c24532856f02861eec422918c822f058c0b281091b1628ac4dd8c4706b215bc2a28739022d087e08a816302ca04246c980db0bfa059c33d80f306fa19ac6b982f9145624c4624821f06b215bc621844709de204c3d9843f02810df6079837d09e607e425d44f382c6059408484f30b5a0e4c2e285c30b7a) (ReplayFast.packedGroup 6 0x2bce1478003048a2b9e0e5818e87b30f6400140c181ea030255ac5bf23792ab637085ec94e7128c533c3b707421182532cc871abe060a531c183030a06b48ce4a61885a12da525c4a51496118252cc5f90415294e2fa837a92bb090c4ae871285db19941764a4b874221f2523c5f10c41283e27e803f08c6283c1ef4a4587de188251dc1ed156128ce11a809e945f195c2f54a2d833a455a515cbf7239d289e17b89d09443199c8da4a178e961a8a50ac2911449284e1fa8eaa941f0e8c0014a0d806639ba501c54b0c3527d617c913a93e71cd4310454189f6459a189c3850b4e0e34189854093e313f485049cb851e0a4c85449c38bf242724e0c00d11bd26fe01d80351cd126b633289ac827f46340a2813f108d26f62fd91bc935b1bcc35049a7a3462ac236ac6f30da9266637981850d4204d609a869e931f0a3c6ef498d85be34224b3cd090d41257639a82570d4510260049194880f101c20449578a4e17921ecc00107b20eb24aac38303e5254629383ea929f0cfc39549498dc6129c9194937801e36b249ac35f02a505d60d0817487b712940018b5d07b61192499c495174524c62cc8156922312945c347d988361f623e0c04107e60f7c3e0845f0c6d07260e48242917b04b445e48fd801623a2479c3f903c2014a478c7690e6523be00688e98066000a473c3f90759239627f82fb16d123861fc919491bf00c400148d1a2aa0632465c4a905260302460c1c102f922f625480c0916f06942eb48ab8a4e0fb22d5c3ef0b560ed240cc2fd103122860ed87b89137404417b90c88d7f1afc5ae489585f64542042c3ef010922261df8c228c070efc1da408583aa02140304029810a00a2028c3bd00a2470430185d690fb12941db4873811247bc2d684b888131024099484d822e175a41cc11d015920b62498da69057168c2a78788905308cc11c8060904f017466a806290430cdc0f9481d85be1c0a405c2dd09b6466a3fec10f01f11eb6197821e86730ce419b87ad07160ce419b809f00b91fc6156819a8fd300548a38eee8fc71cdc17e87128f9b1cdc34541278812049c03147b9807a0bdc0e8465587e619523dac40b0f111eb6031845500b91e961ad80888ac70ffc2b147a38dc648ca3cecf110f2f0104680479384ba454400181c902f11e360cc86488f170fb49258d828ec31da4394475f8916049c058474982ce0594055474783f2066a3a2c4ad02651cfe082852e8e7710c42b9857919151ce60f781e701111c9600a8eee8e3b00547714719855a0942384c2e7042d1c1e00486ba8de30fbc70646ef8a8e153c1f546e989be1bea373c03f00051b9612e8e3c895f12bc243846c8da3032c05746cf89b602ba365c42307fe0fa2364c0d900591b061dc86bf88262dac1f646bb877e0eaa356cd571fad1a6e1de8dbc8d2314841e98d0507d919fe23d8b5a838f071c0ba465589fa00fc1ef43d987b2118a329c46d0ca3125468c463d801e000a31dc4a51a3118de1f983ad074a000424c83af0f8118661f78c008c0b3ccc1f98f388bbb0bdc8a845d5877a484a2e6c2f922a1172e37086da8b0b0efc9094563880604ca2a0c52d003114ce2398b9e8a6300f477f44f9807a3402277c4a5082913b6231923109a713ac1f783ea851b00f414644d18ef6209a267c1610ca5132e0ad8a728137398404d439d80320e72162c32d058904be2de812e822f089408b41098b860422263c5f711c909263be824881db1a5c07640e585c60392110c44709dd070e2df8220837f16fc0e141bd837e0e440de44bb8cde33b225bc5f10f2d12862f8888887a717ec4aa43b38cda464a1d3c66d1a690e662e28f72872b19dc8d0437d82ce465a1bbc5450f150d2e171880a85e3137c92a42d186da37b2167c2e513190b2e22d8cce85930d8439242c38aaa33ca10fc67704a9085e33b825282b315643ce41558d5a176209bc0091bf904d619f85510eb104be32b85e8823714ec1fd4117888e024c26784ee822714cc2cb853081ef12a41db40f38ce20abc12840f18cd61a82076c33b05be1d5c2d0870281d7152c3ab40e7844e083a072c4df1015036e19a871d0ead02460f681808033024400c80f70032024406d80e901da0ddc0b1812e81b70064048816302ca25740b480ea818b0034001401982ce059406288f102d221b44dd809102c6259c0788018818f1af42dd40c58122039406380db05e2031206dc16902c6024407280e710fa036c0b287810efa045c53286130c2a2914032804b198d031e0b4816301220394073887d042e089450981170c6605a40b1809101ca039c43e8225022e036c0b2821d0f5a185c522861511fa03cc18f85fd026e1e2c41b81f7023503160b1809101ca039c18f882902b205941c685a70226161c2c484c7099a134c2688a5914a6031451d84f90b96031c55782cb0e0a49a434a87568227058c04880e501ce20a406d85fd02ca04d416182d1059228840628a150996031c10f80f311fa49a43c58837105e474c167856714b21b1c0898155022d0b3e0b4816301220394073887d02b220342238763022e1a9c089421f81b616b41c685a70f261a5c9278756826b05a40b1809101ca039c43e831f1052036c2fe85ad02b205942d887e3155e47b46ff88392312008c51d821f059e0d2c20b88fd0a86239c309811707a6172409a434b8122)) (q (ReplayFast.packedGroup 6 0x63239dc165038a07640248d0723ae26e2207c16902ca265c44f804916010ae615b859f02c605942d382b90a56486429442b980220adc0898677116216c439d8397070a00541078d1f0b62490c44e8ceb0572162c20748b1802222c428184eb22dd22c608984eb1a3622c462a8cd2916305a40b2914b00c90ade458887b056d0c4e2918527062522c645882b789d60adc6fa872f82ca059c39780ac91630e341c2830f056e13ac67f8ce5116237c46728c551bdd22c615b8d730b5a05a40b285b10a42381c17e8def07960efc45889b30092206267fc2b71bde2846508923c97ef044c9214961871a0e14290801910f60c3a15bc961056e058c0b2816719fe0a145fb87489a2b044c0324cff9b5e035a4b0c23b111b0e341c2801913260c3a42ec47b0b090ade11d85ad0b3e058c0b382b7098e08ec18942b7a48e0e4c1c28015056d20b627581068e4f1c9c8fc47df8b5a169c41643139b4a167c189473f87ee0f7a15cc16902c60ae404387de857305a40b182b90e7e2174027887100de223242ec16902c6059442e806f10ad1cfe0b18165009a01ac025895885730ae40258960857305a40b28891009e219a089c1131b4e131c6d9873e8227044c00982b899b314a408342b99bda0ae24a9c5c524450ae60898015247e075466c838507260ae46d381131a5e16b42d883d10b3e12f41c283930572254c67f8d151a6634a414984a9078a2fc24a9c9530836227644e8e2c9a5f06bc2e0819a92a7167c2d884310b5a12f41c28393057222746fc8d5512a6392a44ec5ad0b3e16c41e2843107a21eba439c6e31add0ad61df83c51c29044e44e801103aa044c6f68dbf0e7e0ad43dc8d6c856b35046df8393070a0ad40b18165071a0e5c43d88730766379c1498d810489044e697811302c6059408282e71b99044e7278d2f0b5a167c1c985b10b4e0e5c1c28e310a5617dc33985bb0b7a170c0e083d1057612f46e682e70226363c7018d3905ee351a701c16709520a5c4938a9d004e2fc26c7ce0305ee363a6e6c1d5100534be0b181651a5e000c0048e0a9a5f140c0839238913b075491f889d1a3e34bc6e6489d9b4e0e14073859f0b6210c444e81d510060b9c72b8d0305ee36cc68a4e5782c605940824e4f932600646d38e3f871a0e146ad499382c60594083489d883622743ff896103aa0fbc91e804b1c02338a4b0c16302ca264c0348960913b05a444e82010ffe0fbc91e8ce307ea371a718c59f071a169c1c28e309c770b9c401487b82c605941c6838510de21ea718c3150a5e00626f6cdb31b4d1cfe2cf816302ca0e342d3838506221cfc00c4da79b4e0e5c1c6923d03e136be23380ac9b4f1bc46d180070de234fc70547618cda1d826c5c1a9034a36626c3c2810e911ebe0b481630f5d356e6d9830e94230fbc0b281671ab602b23d7ca110f5e226403788748f5f05a40b187ae8fc3104c3f04d8581be123c0564d838ce209426bec2e31acf08bc0e04267835a099c0c14cb98cee0d7c65c4d5d89c2035a6acc1831bc206123f8c26f19551eb615687ad187116362e387f084bf163412f43b18eaa39441d887589aaf0124408481d89b6138423646df8ce244d436f84d91039354e33887189a6b05ec3514d2b8212198a684c2fd05f23f625edc33b0ead0c0e1818bda845708ac3224cf58b6a186a66fccdf1b5e076467a4d0586b60aea66fc1db03be337a59cc057167112261179168848f091c66480a902150ec624483b08f4b069485642d385a61e92679c5f10cb636422e8c4a3052217446de42a3854609a41284c33805a30cc1d54cd5800a36b2094c0ab015e154c0944cd18cd6094a41dd1c31075110e33b846d230209bc05781b71956136c22141b1840a06c40cd4ccf999e334427e84ff21e9334687f850121d9333e808900709f64012666d09b21120fe475249f193e242ac7f68501212d27c64f884ff09f63faa4f8c9f11fe9332633b846e998f33dc25a82af01e6331605380d68dbf19c415685c70dbd330610f925d042d0a8615082690499044e10f82550cea044a65fc6490c8a32f62de86629977041465cc36504a932de0508082996b425439b908e8f870c6c3e14cab8cee094264fc55902511f263e488469673155c09447c3858e2ce2319c7c3108d09c6335827104a2347412941998de619942e3819903261b5c31981be992706bc0c14629835e1704314819a991b138c37d444f8cce1a8c34e84e305be1c0203dc05f089e01ec3c44c858cae320e30f861b067e15443ab47618bee1d82639c54709aa15c40994c65999a1a8262ac03507ea0f7a629c4570c353146188835f020d313e5258af2989b0a040c14c4b80fe0432623d24b0aae1042622c11d104d13462b384d091c3003447044cf8f02133a621c00d1c7d30fe3398e3089971dec26546918bf61a42162c77d058930e633787188d9717e436542198efa086261bc2dd05052a961738aa4986b04740554c3381b2394a617c41b16b930965fb8184984308bc19f81f497bb0cc418747298e961ca2515c28f14552ed617b8242973b292c92840c1851e129423280c113a12e6e2e085fb23f12e5620984b6970f466c2d0812896fb043c12b80b096f713ac4a34b798cca48da5bbc74b23992dc632b85e6945b0ed4516818a96d70fb4390863e96ab0e0c18749518bf62542455c5fb1155) (q (ReplayFast.packedGroup 6 0x497a050c059014103562f9916a80470f1443e40198032002400c802307de116200cc0230b62169c0b28163000603542758019071a0e140b48ce70a06059a0b4c023080a49140b48db31bdd05a606a84eb00320e341c2823b02cf0c4c1874163807a058c6bc416597ee10320b1c7f701a9044e1f691751915035601180d519ce490c08984051c3207543978e1107de05940b380ad091a38749138e2512c236cc92240d581aa1cbc70885a70b62008c021840d082217d42908dfb092a2a1c1f640d58b4e16c40118043081a1cbc70882b50d520bd406a40b78cee123413986a280470e4c41680b702c62544011838d072e0e14021816909d600646ad81f082d30e4c2cf8def072605a405b816312a235e417b80d48b3f0e4c0b48d1b016e058c4a88d79006e1eba0b4d16502c5008e1c980b702c625446bc80230b3e04b48b28d1a82c71d241c9816902ca044c0328ce70a06382c0b186e71af1167e1c9816902ca01942cf8ce682c702dc3a4816302ca48623a4c1130726215c6738def1c1605a40b18165071a0e1443b87491af20c3c17b87f510291d261c98e0b10ae339c43b80350fbe38743a480028fbf02dc33d87df0a4a32c400c4877872602dc0ef8e1916ee21dc43d87de90ef00d46f7838d070a35e418782f7003213ac1ef804f01f10e4e004839290af05a40b28d14872702dc42b895100460e4c1c68397070a21dc69083d309d62a7c7c1487791be02dc42b923d12a2494466d485782d2059408980652456000a22cc16502ce11641d6459f8b3e05a40b1816510ae257c024887690af05a40b18165009e013442b487189f60f7a190c257240902de19080b7105b48f467340b7864202dc01987af8a06000a39dc4fb17d1167e0b4816302ca282c4ac804b10e1140e005873a85eb00cc0b4816305ea074a190c8ef0b3e02dc0b181650f5e36b45088cd3105a0c840e98503007a041c66d482d82d2058c7188ceb2456264c27581d303f245ec04147af82d20594007805f0f5d1fde0b1816510591ebe6d98ce08e7736cc6d1459f816e0b9c0b18165020a48f46d9859f0d52003c39d88e919b51cee17e88fd19f51aa66bc82fd1c49167e6dc82fd1ad102de1c683850622058c0b281051c621aa42d3838d016e1d5c1c28311003213ac39d8e1d1af238942cf8b691c3217d431081d50f711cee1c6838506221cea354c38d070a0c4400c85031bde031435440b7871a0e14188816302ca041405b4749801a002c5588da2816f0e341c28311016e05a40b2873b00be339a39dc0190a063402354cdef1422339205bc38d070a0c4400c8503016e03146f740b79c620064275859f016e35e46c986a90e6a1c4a354c0190a0645343548d890bea188205bc59f1c620064275873b1c4a1d2405b87130bea27ca3a4c043071a0e5c3d7473b9c62167c021838d072e1cec2fa87490f5f361c0f847498b3e0064275816902ca188439a87130e9207643fb4749956236e239dc043071a0e5c0fa86a90f7207645588db08d530fe40ef8b24816f008c0b181671c32077c1228a09016e242a2cfc2f705f2364a011c0230b3e335c0118a111a9916b60ec81788b3f008c2cf80230b5a34e43a482571b662ed46a345ad80461d2472b82e70b5a321c6a345ad8046264c2818db30b5a34f2189c16302ca0c4c083459f9a7a002c3a482570b3e05e22d6c16302ca041417380e88b3f008c0ec8d3c856f104c57a42b58a46264a06ac0231af2346c5dc8d4c80d311cc6ca4023802a0354034811300460064173924319c646140088cd281ab0044034804324560354011801905ce0ad40748d06856b035400a8069008648ac011801905ce03a48c28d9881d307640e840d58046058c0b28107004638fc00c406981aa36cc2d685b1002203540118019070a0e340b18165020e0c5433a85fb1a8a0f441c98015072e070410782b500d20adc6c58ddc80d3058c0b289ff12de2af403480e91a0501a60b4816314fe27fc034887e85732a2c56b806f140d0ade0cf81a51b550356446802380220ae415b838d070a008c33b85230a420c5412a859f01aa1aa22cfc59f0046005415c85210a460e141c68315072e083c6868d6d1bd60bf4931816902c62dcc51480691171167e15b80150572008c0b18cc70a42148c1c2838d062a085c24a86a90b3e379a354cd9508e619dc2918385071a148418a8255050a28946d98d070b0a346a2cfc385071a0c542cf87771a1a35b46f582fd0d52338c5088dc68d5316b41c98169010e230c35482730dfe22fa011c2b7002a058c0b38023092a035c157873b1baa128c6f3473b82ce058c15b8023092a035c15782850e761ebc2518d328f5f059c0b1849501ae0a14512473b944a34920ffc1d903fd008e15b82b902ce16b42cf816300460a141f19246881f162c74b4023856e0ae401183e38bf2170c6bf4023872e0e1400a820f057216b42cf816902c605942d88167248e103c02f8a1107c603546e38d1b0796365c10087af0046227a207c397056e0e342078db303e1103e0b385ad0b3e058c9238397070a005410782b902d2059439d8d0d19c6103c1f180d5010e21ac449804f11a9103e0b4816301aa103c0438a8911b51cee0b385ad0b3e058c9238397070a0adc00a820f01aa05a45128cd3081e1cec44981c503b222e48eb8d068e77059c39d890f0042) (ReplayFast.packedGroup 6 0x241c49c816d047a3672109c90d0a86163c109847f0d5e19f472d447f82be240c492892902da117c6d442138646159c3bd8213043613442c98be717c22f8c21e839f08fd164e3bd834d13f21f0a109c77b0b261d944228847155e084c31a88150a6e14ec56e4815959614d456346358ef620344b0843d158a18d45404593869a0d4c54b458f8ace1dec40a8765108a163c4828a93152214dc21e880c8b1f057c2c785931226246448d839f1649241610d8567102a1d94423877b155e0c740138914902b0d341a98ba68a871dec2a1821b122e2f545e1891d1766158429b843d02be0d3418e84168a871dec54e8ac9102a24145718353087a057c2a149178646086c0b6891717ca3034493834d0ac2057c4f949178ef60d4c48b8c3d185a24bc2b08537087a057c20b4917847a40cc81e8415206d24363bd890d17e22eec49f8c1f1576057c10d816d23a124363bd8567121a2ea45d68a8f122e0d4c18e821b02be32b2486c90d154e2a6455c8b1d15792436191821b02da25044868bef14f224f24a0cbf3128229e60af84d0921b159c22f90631b521abc5ef834d13e524264848b2116262d5c5a98b43165e2cec5a8823d08be0e7c85f490992122c5c5998b07166a2c8c58e8b3692132424487802714f124263bd8567163210f4486843d0ef60e7c29d8b2512122c7c0af847e964b159c3bd83530d5e38849034b19967e2d0458c8b2516122c7622f86af047a4372486cb1d121a2d3c1a986af02be14dc90346118eae1d6434692228aab1554308875886b30d643b14cbd88b608e465e4d698b3616a425c4d5b806a0f7a50bc667142d35668bb826f063247ea6aac5c30db51ca633385f30e510f9e28a859b0b2e2bd41f385f50821227e2de889e94630a045588c4d1afa1a82181c26d060521de39b8a308a431484311471f8cd21c7c43b4d4d8b721a82473c5b70d410f4655a83d08ec3003447346b58e6a17dc33687690ec21cac27582e70d6a118a6a3c3bd17b634626a0c47308d50dd62be83749a7b167c2384d39835e31322a9c553092534ce13991fe9a5309bc8f14cd184e6334417391849a4b45a48cf4d218eea0ac470d4967891a259c39e4d1f84e6354a096c7dd033503ee09680fa917b0a4c45e4d1d84de354a22cd1ab08b1346e20d9210946304b4518478d8b8e17dc3b4878d0765345617c8b689a1f15c42974d0d86b60d94082436991720da40824d078952346222cc4591a0709ec0444cff8526090267dc00123b933ae2e381ad054a066a673c5f1237610140f68e59085a0f3c30f4193836a06020c8c19106d6099c1028089066222e40c9817c83230dac1338205011209ac67381910499339e1338205011209ac0c14ce58b52476264fc3330202327a169c32f05a51e3e220878e99c715cc224813299c3138c37f46d58b7e1b524ffc5c313fd336e337846f08da1424256813299af12943d44cd38afa16046c64c8187f23832639d1bb080a01ea0e7c1d9039d315e15282b1071d2fde17081c090e70f1c4394be9820e0dd408546878e6a1a1a5edc4951fae0eaa5dcc38b07220a0a5dac3f323292dce1f98138960b068462b4b01876a16bc1d44a8b882622aa544c2f9037129fe04b805e94db12348af4a63a2fe02b2405c80b015928be26d80ac80a306a4028407b823a01ea514c41b1e8528462fc816787d619bc3c8816694171d240698cc694130fdc913437186da0dc246ac56711a918ce0758bdb068202c218fc5610ef6057418f8632869708dc1a585e11a5527fe3b485f70c810a761608189053927ce3bd831b0c671c34656413f8ade01bc09f4203a31a18cc10149e78022160a4dcc3510ada05124d9c36b0eed0c5e1ad8316932715d4294473d8cd21cf20cbc32d032d25862b584371019257e0ae8545241a0dda41ec5df107908ae11c822a9037012c40d45438ac2343a29cc5390a86275429a89d88a8714dc29d89e68a7314fc2a18539190125660ad843b00d6242e2b686d28b070b94273919a86eb0d7c0ab43718b06054a193c37506e20c9a478c54f08a204ca46fc4550141236e27382e50dfd2356357876291871e0453647418ad202f43a048bf8cde38120dec703037a07041178ab091730cbc1ae80889163090c23186830e25227e32b918a913b05dc1d582571ca5224e0ef8b7f0e171c2c0e8488d8b7a28ba444c71503a61d740fc877890f7138c225813290ef119c3514857878a389a41dcf9f09463e5a416c31f06520c94582481182da204240acadb0a762b2208bc201022d201e22f8e1308fd1fde17b8fe48feb10d41eb84208fbf076475547af8232077c0ec9070811b157422f84c1011a201a3c5c4df0165091e292921f048e1f4a3a4ccc7096a058c0818c8a8e8b041c19983108e7301040198ea48e5f15dc2be8c8a8d5319b42fb88f08d2319cc8da45b1a0360be47fd43a5877a0e922d3c03b0a1f106c70442718d96143c0994019803209c22cfc0190f15158e00c8c728a07006441d42d380320b4a26bc0191ab1116600c8a62880f0064203439b80321a421cbc0190ac50e4e00c8738871f00648ce438d8032470a1c2c01909ad0c6600c8d1c862f00646f040478032011a189c01907350bd600c838e856b006418c416980320c5a099c0190265022600c808882cf006433783ed249611c4214874482cb00244444163855e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae22984bf0a9204cc28d85710aee147c67185910b1219ec38284c9099a036c3a18835106e35ec0fb840d0086022c08880a31672243c47d894b10a601ac10e8092822327242ef83c881b70b7c63883d11079013e50b827304fe08f450b828104fe2ddc2f9874b0c3a114c333869d05be17f433d870504be152409986f909ce136423685bb04c21cac131852b080a171432d862f24b2013c044834506be036c08882998a7e14f44f641118222120206dcb8f01b632845288ca315b625345a68215065615bc166806c82231fcc3fc91d3106e1d0c52e81111965098e08080ac84c317cc3a5862b0c39097e50b827f0be61d2c30e86670d3a0b7c394924106c2093e32d8088847b08f43b78728847b16645bb85f30e96187422986670d3a285c16f851f0aea1cac2dd85db0e022d54695423783be00ba116c5190265084e286848b08d5084608f83010209080e405846c838b09cc24680ae83770ef42d5919482eb0a0405840b38b3617e4059416d823a0172016c009005a036444e41598e96187208cc3d3022b0fbc8ca40ef8cde10fa076c053075a043c8fa40e5925a02f4480408d8b3216848f24049846e198c02480e5011a0b8c34784df087e1c02046c6a30cca0232072c2cf01ca02ba06dc15b02be23e2059c4291c81023e1aa813e809f08dc0dd4049809e0122032d047034a408a027c5c300ca013c046c04d015d01b63bd8cac80cb1a54374404f85be1a5c37e404d89ce0b94380404ba0460ef481440498092131c06d404981b603b40248665059e012c1c483410f161c0a025c2cf01da1d5c2a8855901650126024849b0cc60e2c3aa404981da036c35387350c9619ec37a86951a560d2c2dd838304220e2c119822d0472183c2aa817f02b239443128a590c4e0194046877b0096012457e8b09130629d459e835702ba0c94163920080931dec29c86a7009e158402683150622038c11d82510d8e01244c889d510ca274c4eb835702c203ba024c15d0652045403688810092023a08ac77b16c22f0c5e088a3177e0d5c077c4c10876481a036c329058e05b413086dd0f950136026806c809f14e44ec8bc515960b6446b404d809e0132036cbaf155226d416c88b2809f1dec1a6870d0ece20fc8e99189009e25c40ba899e809b2b144e98bbf18560b1c1a6831e8097019429c817f0d4e012c08a806d009a0f5c07788b5176226dc0e28aaa81df0f5c2b0877b069a1c348c6883f23a64624027811902ea2682027c31d01de1eba026c25f009e0134430885f10b21c340b6905a80db080c036834d06ae2dd2036c77b0ece20fc03691891376191c45d420391ba277c5e68ad3038b013415e406d908635ec8e98435038a05d44bc888700da2a120e2c4351346229c5b1806d809e01b4049417599be1f0a08ac77b0d4e04544c58b2d162229ec5a4815d069a15ac8b087c2822b1a9c2b081750d8e080c08a81c48407223c5938b1514e22bec03683530312080a0e2c561069a1c348c6883f108220043e7850707ae2c2c53b8aff16360b1c0c4823d053105d62b0877b02ea0d343868115231a20fc40085070a0a0f5c5a3845f168905d6595888f13022ca42608441105a206a08ac5610e1a03bc4bf896d10b605842c9404b80ca14e40bf86a705ce0c5418880e30e3208ec66482510d8e071402581750ac204544c38989130a117c1eb8ecc822b1dec0ae811515f22c2c5878b0d06ae10d4260920682eb262c5888115864a023a025c04b022a0f5c0ba404b930a012c44841758426002c304909b02ea445a109c60920a907160e2804f009a21a4435886d10be2164433845f02da0f5c82841c58ef6097c0e28213049e268c5e88bd5114e057419484c10ace1e3a127c77b0ac20f5c4d08bcb179222940ae832909821e3a109c32302da023c08c41c59d3e3a6474a804109f606e208cc97907ae25ca047c1190f4e1eac8e991bf04c60dcc163918d0ece159c568408d80ca14e410986c708d6023c127808c811f2b344ed8327178d0236047808d038a097c15f83d713ee0af457641c5976e07145b2424f8a720c5418880e30476093c5898bc717b22f4c5eb88a9134a2f3c260845f0aba058419483d71c521e3a127c0650a72093c56689db064f23645a182d9858e05b46ab424f811e02341278a8d058e0b62046c89716ae2d4c5a88b4b02c2110422f83d71c520232127c24f04be0f5c15fc9e315b20af6163881084bf3b3c0ed8e92849f0c8c64a89f715da238c21a82c702da01b4193825e8427066c10982510621084e109824f057a2fb459081c516dd0af615e8a7d1566071454642bd80ca14e415e8c31168607145c442bd857e023c16c81891d423a3c15e823d02da2cb216ccb031022267215ecea51d1e0f5c0b68b4a8427019454a8bc717b22eac5b28bcf011e06241eb8ea481b7036c38086fd0b421a342dd860f0cc60e2c2fb861081b70e441c482bd05ca0b7c17182d90cc6183c30986150b7605fc3468c8d0df6168425f84d909be1d5c06d87050e2e19cc33a871b1212084c23f84d1176e2a545de8bc717b22eac5e98bd7063a0d1c10d843d0a6e0e7c2ae845f1c26105a268c58f09a22fec5fe8c131816150c608458f959a2bb45708ac315d6150e21e839f100d134610d816d09a230ec6148c49188230c422f839f2089134611e8d9f23a111fe0af892d123e) (ReplayFast.packedGroup 6 0x22c380804d131a113c2d484bf00aa04fc0478093080a22ac3ed80a10042471c0354025845e479a010c7db0042009c01280ac80431f6c01080ad127a251449f894312760584051402182be1f6c05a802106e2004472a40218042318c4638c6118ba319c5c08a370f02151403740218a7e00844668c6d18ee317c5c18a3d0efa01be1aa80b912b100863c080211132231443a843906aa01bc464815f0aca02e436940b590c627344e289c9139e271c051c4470aca028a035c0db00d621fc5608abb157e2adc2a280b480d701ac06384450efa065c4af88351bfe0884572856515a901ae442888300d6222a06dc97312de21644ba897712f6159421b816103ed031e56f8ae915ae2bbc29f80b58aca133a056c85310922144427806b10a9024e027824f00b602b2047c0550cce18e491140558e9617cc333872b0e521a7450b82df01161c042d485a1131a186c02780550706079c11e8527081901563a585f30cce1cac39485990b42285c34e82df05ea0154202846d0a55015650b804f066e0152045c74b0be6186c50b804f066e199c34e86f5018e022c047840700a9023e50b86670e961a7416f804f0be60bb430d86f5018e022c917833701121db4395830b0fb61ca42a48ce306be22e416983450d4e17f433d87050ab615c406d80e30282023c0818093016a160a049c4c10126057429f8219028a29bc5d28cc300de1e0421c890a828b1dec3b188450f76203420c8439028a29a210ccc0319362e2c3b187c90539040e2608263105e474c3d987c70ec60864081815b017a05140fb829d08322e32081c77d12d629ac0818a4e84331df460289b10206305a047c33705be02241a2867b0b0602d40478263105e474c3d987631922297c5cc806f0289023e5cb8a5d1966023c6474141866e0b7c04483450cf608640a08a511942327460389e502b61df40cb822305820cb489b421984320b0410e876313d22e4c6548ca5065a0a743e7815d1185087641f884124761f3c14e899506ee2e4210ccc0b143a2d9c0478bfe82830cdc16f8089068a19ec14081f1008601640a089a9058a30220a0c0bd058221e44b18a5714aa089440740e382822b6c54d8a01017a038a0a0c1410ec620fc422923b0f76098c5748aa3140e0ae456b80bd137105065758af715b22bc44be84c10efa040e21c895e81c72b845008a83011e2b3a06dca170cce1d2c34e804f066e0b7c2f9861b0dea031c04580890eda285c333874b0d3a0b7c2f9872b009e0cdc044830b0fb602b2063c3fd080204cc28d876b0e51022e333874b0d3a17cc04580c70e55028e26081f68117199c2f985bb01b6022c027822f044e079c333874b0d3a1bd435385f30c3617f433d87050d7a1b14361872901460874289810119c6038c2068433020632846388cb305321324265410382b609244bb89c913ba26ac4f289eb132e27bc16084c90ada0d4410c40db8116013c0f386670e961a7437a85f30c3617f43828a210d7a1b0c39480a3043a144c081810119c6103452d8a4912ca297c51c8a5d14a210cc3c0856b0992257a045c6670e961a742f9861b092a0874063804f0cce1d2c34e915f01c608bc11386f50be61a9c30d85fd0cf61c1439480db0a26147c080813319c60ad4219808b0d8a16ea045c25f0982050415e826104fe022a15ec4c102b615a405e81f717f20ebc601414189820504045815b0ad207dc6018b6d011e306a045c08b12b505060a0826104ff0d4c46a883f2476098c52083af1499098e29e874284c329bc124896a828313040ad856906a207dc0a080930f6614fc3a083790fc9097e12f856904c202f41a881410f6e1eec3e7884511aa2b8414e8b9284c326a41248c0884bf258c1248a5683ef1df429e81f6843b013c0f383830cce1d2c34e85f317ba36546bf821d0d7a1ca2127c5a10b521032051c0a308a2314a11ec27317b908762a4852b0b3610320fbc80524761d0a09fc36b008d04462f9874b0cce08cc17a808901cb1dc439540db8be61d2c333872b0e5215242bb81030a5502ee2a485710265028e27183c8809f17cc3a5861d0cce1a7402785db2369013e027874b0cce1a7450b82df098e1c02049c9e113fa25a44cd89af06a604fa027c6670e961a745bb80930e5217cc395804f08ba17cc30e845309ce16642a480a30a56101453140938be61d2c30e86670d3a285c16f8092809f17cc333804f0b75028e28f81010266139c05640938ee2196c13f8088809f17cc3a58667009e0984395404f8cce1d2c34e85f30c3a176c5bb8453142e0cbc139804f09ce013435e8d2b0e520e0c2a481330a3e0c3a027c04f092a199c2368a1705020cbc3a5869d0be618742ed8b7708a60b7c12b85fd0e0a028c1c1836106160d7c695862d0e52171438085490b3214ac202925906b6125406b80931f123f1c7cb8b051f65028e50b832f0cce1d2c34e85f30c3a0b7c1274093897e138c04980bd017623dc47a88eb00d623fa049c8ed011615a405c80e51242248c495877b086e257a045ca1b1432288c035c565086e1df44af404f8be61d2c30e86670d3a285c16f827f009e12fc035872924820d840448661018e1c02035c04f0b12161c25f8a1704fe2ddc2f9874b0c3a114c333869d05be17f433d87050a9204cc2ba85770ae201ac6508a5119461d0c2dd882f0bb6474c38086a706b1)) (q (ReplayFast.packedGroup 6 0x1a362548b588d130be40b8467d833a1632331c1db000e2e82315c6630c563f6a0b8c00302e20742331c79701a519866838f768c8f106c301456d808207640e8856d22d918e63b485f7031a062c14281f9076645d432443a3808221c400183a31c7118d633786248c67076c5d0462f84ae03ca316c6e10d09133e25a84ce8c57303c0694627894a482a312c19f000e2e1491481768c2300d4001460f85fe402a2efc1db0bb71c2c30645b38946482a2c8c2f91005162617c85888b1f07e40ce8143025e1d7437086b28b1327d40e881f903aa0b922b1c04107e6003c2b1456d84ae1c222b1c3ad07be156e23984eb199114e62518dbd07760ee420985388ab319d41944545833a0eec44640d3a00a156c0698545202e13bc2ac45458ada158c2a290150ab6034c31d85588adb15b480245878e6a1c422b6cfdd0ab6004c49b8efc82c70b9c0b1456b8946342a2add0050ab6405c0b280d28ab715b42b590050cca151480a855b026d151600486bb08e615122b6c0d3200a3f742b6885d202d15b67ee8feb0ad640142b690150cca0d022b6c19f0ada06322b7c389233d15b637985bf0cca0a146b286da8ad740142b1c0d304be40622adc4731461097e2518c7881a7156c7f5825f1ef6034c4c7856284bf4014809825f19ee15a623987068ac300241d5455184ae33fa12fd019200a0efc2b480152032158c7f582910ad640141df800904be11cc1d5425f81a615848098feb0ac640642a8846d08d616dc2b6825f033a42d212fc18304ea1bfc12f456d8b4216648fe456b948640522b4c0f71ef5158e8098ff90a7a034e06990130cde154423684731fba161480244cf991636541578cc70766133a069cfdd0ac640642b090170f8a3dec00a80d284bf097c2f445639fba401400390130aa23fe46ca84730d75034e80c8fdd01a63faa2b0d0130aa21cf2069c19f031a15448098285052e0a447bd80d31ff1156e0098efd007234048024341877a003c1a0824907561b8412b84730d41156600a8f7a8aab34bc0138dba8aa335948024545850226b22a1c19d155a1ada29ec26f0a7914fe0d791808a7b32ac18c82168a73058444f86e117e914c624284ca8a37104c2154049889a012206dc57101b5143602088708a0f1d14086450587060e2c1884503865e0c421aac3552111136e27d85011ff510ee2e2843a89b3136417c82f7203d136687482fd1ffd134623d8688899f1cbc8bc44cd983242f2227c44f1661132e3378cdb0a2a11ba211cd63166109fe211827e884b13ac4ae429d884a0a7219fc61f0c360cfc07544bf8bf20fa41f5842304c5126e2db85b90c85120686a8737219d0cee2db88e706761a7223fc083002232e40a9433b86761d6222bc33703e9113e2dc846e888f08bc469444582661bbc66d44418ffa02c221fc3fd07d110ee3349222873f1ce48ee406580ca0e7c0d4908c838f071c0c5443384aa0cbc128442b904a1bac45b440183be1ee2131c51504c50ff620083fd02650f4e1e98e40881b226c17e82f91fed0f4e4d987770c860e0c6f943d1800a001c74843c9807200f477d43af807214c21cfc19f00c90de60c9808886ef47dc0fa82330c850dce0d581ad011109f613e808886e313546ae436b8cce1d3434f417182e2090a1b4c18103aa33ea1acc1d510310d5e7ee9051173a3e1a1aad09509f6422a1a9c50116d10d4626f8d9486971cd47214345895231e21a0c1a91c990cb61008824865711cc09b4329a30a1aac512432789461ea2192c26d24b507260078003039245b2191c527021902ee26d80ba85b70b6c45c409d80b2027218fc2d723350c5e17c8f38861f3dac20d911a836716d40d986f70bd216e46538cea860300dc5f542e5896e1f8416cc5f10b650b3e2029164859b104c5bd42c5801236b215fc083002224d407e805e857b1b8c35942b985a20414086854d13250ad692583eb080204ca14ec42b02650a662fa8d7e846f0fdc11b427f885204ca138c4eb09e5080e10180b084c714240994155878a06940aa42618cbe49320a2c26f1a5246046c18145030906fe37985bf037e097e2f684570795093e1de86ad074909260d4800702ed08f62a58632844f0e0c1b44225891e3192069c0d31955088e3378d54837b0b8c0de4221855a1b7a10ec5f1190904462db8110843300fc62c41f78a3609c20f8c307197506c61ae8502804b0b6c012408d811a0502024c5e10091066633286d4832f0a0418c41618b7a2dc20afc5c10361051616a831682831524671413f89ba23c2088c5f916d5040e2df81990335034e0088d9501a63312072cd690ac5038e36683b681b7136409940bf803a02fa063c03510e1015e02b841081730bdc89c40b58af215ec32440ad889a1922051c4d50d9d028626a8a2e80d7157c0354093891e0082047c74b0d3d022e21688aa80df2ee48cf406b8fea14dc3f74055801e2bca027c83b09521294854404d9f920a447d240218cce17cc0108699009e008450b83370cce1d2c34e82df0466022403583610e5217cc02a8111009a285c02783370cce1d2c34e82df004208cc044806b06c21ca42ed872680d717cc3a5866701c901561b5835d0e5501363bc85c30e0226342d08599066e0a0423681f1237614aa010c6670b160082013c35d008d00863a585f30c36285c02786670d3a0b7c2fe867b0e0a) (ReplayFast.packedGroup 6 0x170c07982af0db6095c13986e109a240b228dc42b0bf21f0c28d85ab208d146e2fc81550e2a170c4129211077a146a412c5f91e1e10b442147c3906a1f0c251815518f2411a3e1c32d20d11c5678d80111f1a0b362528b5d059a1192215c42b207240cc1de85f90f162c02322c7c3077114c62fc86cb02ce14c4131442b88564174814803720d61c6478a84f30a2a13ac21685f902263f7c17e88310e2a07e43ae847f0c8a192465e82cf059510ae2fc842b204e012c8118677104a0ed241ec263090e132a412c5af049d10ae41285f9107a41141e2921102aa104c2159062907b17e433b8719107a21048b2842d07de093c421c3c502aa4134215c5c30855210601e883f8d7a000a41ecef51fb6459400481149077146c1da48258bf2044c41282011e2600447c487a507c6418a41bc0111f0d20d63388328905f00447c243358da60cd221fc5f5053a10fa416c1d51c0101a61db849500d20eaa30cc1d50c311d061408740904708041c3481b840229923f9c28f0fe520560088fba9023003469f4553815e154c055480f93a23eca026c9cb009a3e5a2c9c2150b252036007800d1d1d202e6f28a128a870eec2a1480783be2822402c2fd2439200624c902a8ffb076c40c455b87ea00341d6855b1ab5150e14b854321591fe617c82f71efd1fd625b89b3113d1fce4118c248fdf010401e80d28fcb10748d78eb08fc301040198ed28fb702a424447cf8c3e186c0f580ea8f9709d404447c980122bca3e3d04f001a3a7a089c52302251f1619490248f87125423547bd8a46188a2f4cce10bd11eee79186c11e211ede7c386c11f291ed611a882685771b4c15d476580121d923d9d02300163a8a3d7c00718e91eae0028ec28f4f001c827479f800a3a323c7c009000a3a8a3c5c009000e40ca3a4c0070e911e160048f308f0300240028e6c8efb3c2c0078f208d7b001c35e477b80123eea3bbc29118491dbe00480051cf91dae00490c68ecf002483c4765800a3aba3b1c00500123b2a3adc6690eb312345184755800a00247644751a1260034756416f852205ba3a6c00920991d2600490228e8b0be48a947438306359c0c24741816212260c1848903091c9e13a818285770cd42f18d33038a0c1c16b82ba8e3f0cd438dc6770c4602dc1928e508e3319dc19446b1891a2e7a2c7c2970d62163c85647179f762d647dc46c59a0606122efc4131111159e334828104ee123411291f089cb104c62d44cf836a3112035c43500d5119e3328998857b168415e4423801a23ca1a6c5c70699089e1c08226834300040d042b58bea0ad202bc55700ad0f1e3a484ce863f148c21140c981920c7a0acc5f302b1039623380e485b7139471140cf8d8a033a114c22905b50a8e33882a281db0034076415d801230ca098c15d02610d361c08d20857b04843c2425b8c8626cc31f425980820fcc2ef91448347166c3da4117834a0f1c63f8117104901b61488241048a2d6415e818d04b609641a68567034601b2388c6c10f2e411231cc089040e196c4ff41c78cea18e20d0c1a1038d1c360088fa08e1700447d14709898e431a383c28f0f791c0e72e86fd80ee05b237dc0111f651be60f886f787261efc04446f58a3e053c08346ef88e63072375c0111f7d1ba625184a51f7509961f784b704ca0b62292c2e30dad0dd608e85251f3621bc1f880d106e91b7e0f882ba8d7f2e7c9298c34870b17dc3368769129e1afa0e1c41b0cae16f41008a2c833317cc3a581990e52070c1c2861a8dbb34dc7a946d59aca1cf2369c6230e7a178c139871e815b17dc3b485c3015a27fa367c7a109d624cc23846bf8ed219b42fb86a90a971cac2a5875a8c5b18b41d346b383b61b0a31cccef04a500de1cd8639006e1aca31cc63901161afa31cc39b0c7200dc35190068d7f0e6c31c80370d7e3bfc4a883ef1c1a3d0a35fc0370c721afc49b90068d7f22ac293841300721afa01bc03701161b0401b80cf0d9e3c3c81982010f3e131c82646cf8c1e00da363cb5d1f41183e378895089d3488491883bb08e613a201bc60f006e1a8c7ed460f806e1b1c36786a3059e183a367c0070d9e0f2400146cf806e17ec6d68ddb16011b1e363808b0d9d0f4600483d08d9f00dc3608e89000a1b0401b88e91d111b3601991da8d8f1b043638e67058a3a42363c033000600341e846bf8402074c55286be82df09040b7818c8d8b149c455830d18951b065f58001033e071a067c527115617ec06786c08d8719d45d046c18cea0c34360857f0e651b0690f830d195e043235fc039040201d2067c527243e0c34067810c818300cc732403788ba00dc31c85fb0d7e03042d58f848d7f117400880370c72494435e82f70002460a35ec0091e1d1ade826800d1d3900de31c80370d671a8c8224037806e1a8c31c85fb00221ab47c246af89d62a7a356c4a50d7d1aae25186c08d4717ec2d540378c7200dc27c8f0e806f18e401b8559206500de01b8d008d43335474a45ab877e16ac7064171807a05c2220c47308be1102016c19f077e00b234ec67519d9045e2eb811700551a661df8b0082e30bdc0b84639807a2faa25cc5c30c71028e05184b88d2f17147f7469583f2192c3ae8ce883fb001c0d483c5182a00ac0fe859d10990cd605b86230bc61a5419a8e508d2b02dc311873d0ea2343a347c1d91741))) (q (q (ReplayFast.packedGroup 6 0x3ec0af879d05e218f41f38f41008219dc0bb8f470b1607f47a2463d8cee20ea1f3c6770a46322c664801509aa0f9c2be42f181f61e7435e815f0cee494441d8efa82ef19dc33140e582ee039408082028447365411182df0f4e0bc20bbc17719910f9e08e83e6807f0bf401f43db80161a3a0cac2a7053e0654130808882ef02a45f4415f8fd205dc0af8f4f008218f20bbc3db001e34fc3f483db02be03ec0bb8f5702ca347c7aa417784be0f6a0afc3db001e03ec42e87e910da3d8433882ad04aa10cc1288257049205dc7ad830702be0a8c044486d877e03dc33e463d8c7a0f6a0bbc671055a09541738d8304ae0ebc0bb485d87b61fa4166825f002a03ec1f18ef08fd324dc1edc0fb0fd20f6c7a190ed10ba19c41568d5304aa095c1738007007605da42ec85f10ba43f242fc0151f65217664c90ec87b71fa43ce8f410d7a00541ed8ee6907b2d7477347e98fd21e747a147e98f3a0b3442f47a782be02223cec0071b591bbe2fc86aa8cfb005477544cb8cd618ca222c57702ad05de0e9817703f219f21f6c5770a51040e173824c81f703ec00483ec81f7040c07d903287db040c07d8dad1e1903ee222810301f60fb43ce4445820603ec78743ed81f61af408185f901f600547718f0f07da3c4c1cd8f1d05f247cc78d884724a23bd21f6c5f902ca18ec78c8f1506f6097c78d40fb82060fb437784451b5a000400a8c7500121e9c1e8904305f203ec315811d10ca01bc8a68826888b1bbc2fc84450a462bd42148dad002a20f41e84445820617e43778dad10ba1fa450883d10a2a1b2c2658487088921760048fda8fd3005463a88bd0e991d1e90890688ddf0b1408183ed209e411437785a720851bbe08185f90d5a1d1a1f6c2c50dde040c1f686730f7b1b3c82146ef87360fb608187bd208a002408183ed0dde1ef469f90508f7b0b1408183ed0dde410c6178747802a3e12377c2c5208a1bbc7ed88ab08261d1c8b8904c8e8f17dc55a46efa41e17dc35584c70e990fb61f681031b5a002482390430dbb0f142ce40f985ee03e45be824287db040c2fb80390006002482286ad002a31d20fbc5fb03ee0fac1f68429072d16164748eae889f3eb434d8fa6839318ec27790e2818300f40604103800e34fc0e48dad1e66040c0e48dad0b0a113c7984585839236b479a8dd910fa005477242ed8cde20ea0e6c5f90d31066632b8198839334fc36e81c90cd2040c6d687bd104a3d020e4cdad0dba040c0e68f41077e000c90981c90dde1ea20e6c2ed1e8616147b182f90d3247842da85f5050a07347ae42ed8b0a1d1c2fa82ed0fd11d1e001803310da16d442e82f923c2090c1428257039a3d1c2998e72839b076c63e81cd033a1d1a42ecf4d077e21f442e486d8d5a1a6442fc0151dcd1fa634c886c8f270f1487745858cce21a2299c5330b091b766d687e90f2634fc36e485d802a3bca36ecf5504ba1b742e68f588dbb09247a886910db91fa63c98dad1a7e3d547a7885d1e811e4e0818793073636b442f844f0fd1217e7a4844f877e148c2c2922108e60fbc227483d823a2fa23c9c1031b5a20f43c987e910ba17347b147e98b9a3d323c9cf5f1ede214c73a879304ae2e7c23987e8907b217c12e81c90bf63d0c41e886d8d563d2a42fc95107de38347a4483d8bf645aa3c9cc191edd040e003810282cf20f40b34103820614869288dad1df10d0600a8fa0835316e441d4103800e040a08cc9330e79040e6d692510c5606a477f81190cd2148478481031e0617d477d885f06823c02290c5211dfd04663158f05023221b2075c2d90c3607bc07541198f263c0c3488efb02323c023c9cf0504ba34da0d4c7931e0a21e478481031e0617d41768ddb10e9040e8f08c7d002a0a140ce81a91dc23c0414981031e0d21e62fd8b9b1e020f148b588759b7a3c1a436c5cd1e1121ae3f7800290d317143e8435f86be213a433c839186e2e7a432c669091a080a431c523063e04740838cd317d115be0f988210add01be1c8806e8f5301045064441a38a11043d44087973e138461a402b810e00aa430c5fb0a4e2544623810a90bf17043cd44e58a4e22ac083858117d100fe01f850109c9216e0a381048cc319847fb48598b8a350a330c6611ff9023e13c808e8abf1fbc0e844838abe120a42ac08905ea047c08543338666467a272c4e51111214e17c80e8818f0fd40634851829e14a2427c311065e15ba074c03301d11a3e019868e8bd317a42f5484da1ae465485f461f871a187a09dc10d0276041a424c009209d211e2918166908b41443889026908716842cc8528908319cc41d40cd9a661cf406681c490770024412c3bf0fc72f6c1db46918b821a4238fccc91c5e322a1f3c52308de11c426a84bd0af20f9a378c6f116610c7e291811d19e2041c66980d1072e0c7a14cc5bf05311b6e2098602896b12d48ad457d81ca12f42be81068da72d747c64609806a476a268c03303be4772215c7370c110cae27f87e2855f19dc40e848704d202ba079c42b206a414c195905120860ef46de90590ce2170c68c863b092a3e1c07982af04ae1b6c37084d104e6415a195d0532086346424a832b1b29146e369871e885710ac81c90210bf2146c81f87c38b861c561e2883a8a3740e40aa90208857146c814842b0096408c31d8f811b7a0edc81784950ce2) (ReplayFast.packedGroup 6 0x467a178ce391032034a175c0111ec50ade14285c3034a0f146858715056e1762172c26f060e0732160cdc304990aee86d90cb1ff60bf426d8b68856f12542dc85ca856b17e46a24103831a2da414281028403080470b8e008537133c0c04295905a061201ac0350e7d023e333808e8517033415d404d84760132015c0050055088e07d877c843700243cf420b901a1eca0eec2470e3507360db84d6838f00e43d4405788aa015a0e1c15b204d06de0db87268137026c07d40e582d603920adc01301f501c601988928097071c02581c31e2601c4339858b1e2a03ec78580ef02aa3c6a038c04b03863c4c038866905e101c602580fb03863c4c0e3815b1e2201c4786804b038e17c478786bd039a06ec78a41cd8096070c78985f101f63c2c0778f1b216a45740ce8ef504462bd2038c23b0cee01c20adc0fb00963c2c0e18f131e3a3c647878041038e056c78682f9070e07440fc81d505ca3c5407788731e35056e02581c31e263c6478781c70be219dc2c58f151a32093c1de849507de36540778c8302b63c6a0e3c04b038e012c6da8f168387012c0e180fb1e1600dc3dd8041107d070e0258f0f039a3c442fc81c2839b012c78e84fb039a458c78d41cd80963c740208f0f09f6451478b81cd03ba170c27d80410bbe38220eec04b05ce0be42f18f0c839b012c7878f190a82071e78885f900963c3c0e1c6bd0d3103e623980f883470be427d88b082bf165c0d140f5a28a2d7c0e940eb85f222c205ec23b0179021600483d880e70c340e3404b809603ec0758073204e0774813808519a240da05ec0f30b7a31a2039c0fb02be02f40e180eb017a073403985a719a24102039c3d500e502f607580f5006e086c07a8037017a03d407581cd8bee082a07ac0eb01f60a2c07a80f3039a40d433587c4839b16f40e6428b81d60a2c52c821a85172964039421b99a240d20e6c5f918d21aac81f40eb809603ec07581cd204e077601b871120a107360e680fb02bd073607581cd098e070e0e1803b0836086c64b84992099070e0e181dc8437325c83741dd8836325c3a3904c839b03ac01b81cd0ab240d20e6c0eb006e415c821847b039a075e5ad9058839b00dc82b847b034f118435a84950c5903ae07d80eb02bf00e43a4800280e700e4411800300e61f1a075c0eb0072208c4248dac810b31ec83240738072208c82d82011c02106c09c808500e502ce2e18773016503ae02580fb01d61a9c0d3815f07aa03cc0e690212066367c6ce903d2082080401c818b03a6380417582f3043613bc51282c10535073614c8671039a0ca48119031205613bc39b8f810c5e390a0e6c3292059057e0af9041206a13ec81991672079069e8138835206d057e33887c5083600ec7048329206103ae02580fb034e03ac0e686ef02bd07361ea80f30b9217e481390451b524184832906320be1cdc5128e010c060a2c14a81d703ba104c20c918707d20fbc30340eb81f6069c1ea80f30bf2012c07582b5205e413435b820103990ad629c86a082bf17e40af904c844710a432b85f9025e2234271887b07fa280c15a41cd8bf2062c2a28b00834f03ec02582b7034e07341a3831c839b088c813904520a2106c0e1921103990d1e2518c97082a410a18ed04520a22dcc82f42238a72088a15bd06320b2169c83b41a7834e415a0e6cc9720b9069e64b906082ef17e491640eb8cae101407585e482bf1d3434c40758952150c07b40718b1603ca025c0fb0096131c07d804b0b8619bc01c807100ea057c1008177070e1f4482d41778fa240d20afc04b0cde0f9a03ac0fb009619bc194807100960f8c812407180e200e420d807502be08040bb8387209e12648384177883600e40d34075883601c401c817680e303bc025c4a7009601d403880371aa202f481a4071a05e40ac03884b080eb012c253807501ea40cc81d8b73206a1e2c0e641a7a066126481d40758096408c8158b73204a17e43a486988097012c339858b00ea00dc6a880f3017b285482c4075a04640a49088d19083612546fd90248097129c03a804b0cae16f42f88039017a080407a9185145a410481a82b71a1102f632b85f12062408417c838703a207e40ea81430c3a1d742c3404b80ea03cc2f8803901ea40c4817804b205202f41c383b50b6e19a40fc84130c8640b40adc64b034d03d601c8201142a0e1c83b40bda046012c81283b5082646ec40687e280eb129c01c8075038640c42c4902080eb106c01c845d17460f741f0855d0a6e1674025843d098608040c58e01230a063c03a82c104360c741a3815b01ea02f420b869318f6367a258c39b2049129e33b832907cf20ec81141778e32057e4009022822717e408940fb81ca05dc07d815f1e2619dc178c83b1e1d05de0af80e501f60b14822867710d21ef20afc0e501f6057c0bb8f0f02ca347c78c4177a31e05dc162904f00720b34287904282ef463c00a8f8f0b4e0f8c7c3415f81ca057c7878f1b02ee129c07280fb149610540018f19008219ac4348f1082ef039438e815f81ca057c00a8f8d02ee0b3482c415f8dde03940af82f1192e410a178ca4b1b59088e64b8dbd20860ef482941fd8952342a0bbc41b002a1b4a0afc015192e3e1a072c0fb02be05dc61c87ad055a087c1788307044605dc0af80fb1872282c17884b1055a087c33b80e482ef)) (q (ReplayFast.packedGroup 6 0x13407a804d05de04443e090e10c76127a088c2ef009a283c0db8041018a1f047ff8eb702222ac462681e3071e067417a814d0ee2138a088c7c107aa0d1c0b090e50cfe439a07ac0f50082044420d8f3903123cda088d2110932438207ac1b7141e01046f480c51e723be47359145093203d4275841303f204421d3c20111de39aa159c19d05650cb64468ce1025d050e19682ef009a050c35183a5a19a0e8631d870a82870cb417786a3009a0e840a1825f21a50e86868839d89de1c2a196c2ef009a0cb41008f37077a36f42638f3c83ef0a0411281f6865b01341008f330bf62ad479e8dd91b790bbe177832d0cea09bc8bb82e704a20a14020836383a20754468432d85de01341968363070a430426383a086c701341b190c1073a0e862b590c6873b17dc3e190c086c701341b190c70946004424d8fa086c706dc1ea8143068e0582177c32d009a3564177432d809a356417442efa17a17ec00886ad1f410ba61008f30850f08047a7424580723ba2120c0390066398a0fdc039006639b20c5c38f030106261de8bb51a3200041b14067a1e635c4878404d80ce01340c48245065a0a34100898f04ae17f46f18243048223bc17382e905de0a1c1ce9211077a062c0ce80911d0a004473b418b831617642eb81fb0efe10e43ca881f155e34c40088d60873b3b6c7e68f65203a051c72e432d8bfa060c0c2819d03aa38044c7818d03160a1c148832d24220ef468c85650bb2175c26284390f2a204c40b87ed0ff646cc21084ab06d61bb20e5c667189a0a043a580210d3e123c0de418980ce17cc026866d0312072c12b828104ea263c10084b9033a02440c0838d24921db43958735034a095c1ce8f5b00223f1a1cece4311de3b620e5c1cb03050626033898f040212e40ce8091030207546ef8189235e39b40e6c0111cf9019e033804d03990ace0c682850ca20eca0e6cc4d033a2ac40ea8281056638040e6818d131e0a4419683bd02b90cb62538f64856731340ce8ab103aa38040e690b5041f177c7a541cd989a072e0ce84b880cf07342fb82450b56083c033804d039a09140e582b302aa448c6ba91108567444c6ba91268397072c1599211077a346424b832d00820d8c897836ba2ce11ec1eb83a486c7174c22f9144865b38d471b911d08f6459c03583a4856744ac896857f2231083e02681cd048a0acc2bc832d142a45747ad820f1dfd0cb67b0832d22490ace02681cd048a1c142ac82b3142a14e2159cf6122262dcc89342458b12135a11fc6e908c908a613a80dd1869072e14891531b7a2d6c0c781cb0742000a107ca8b24210736336804d0b861da411482e70486091412b82850306149470d41978a961cca0c9c14710b63974244404d99fa01320a1cc4d036a0a0433381b70b7e26b4379848f074e0dac3b480890dae0acc0cb8db7073904462de85f70c86192432f877110a901362de85f7036e061c0e68143070a064c8b2842d09e626f42dd801102221524390804c83270e142de85f7036e263c1a3816103260a4485a819d0306060470f8257047e0b9c1078413085e0ed41dd85eb0bda197c31888db0dfe137c0fa85a1107214ac722420f8bee0ddc3248771071d064e0088fc882c308a44ff84b905ce197c0ce82f50a6e06020a1c1cd0b7a050c4de8de304023d820a1c1cd06c606dc0c384c7041e050c0c984a119ca1bfc0b0844b0795083e1008f5d1aea3d3a0e6c3630b7a083c0e68c4f22ca26f40088de307de3f4c3bd91de839b083c1b1823b039a378c0db83470db616f42fb81b70c86192432f8771011209ec0c2838f0fc21d5400141cd870a16f42fb81b70ed208a428781cd13fe192432f841305ea46b48b983b2841f0d8c10785bd137a15e66f1820102ca3db2107c5bd036e061c2bc8657028607e40c984a1082628b20c9c38d0326083a2bcc363047615e42accde304023da42ac857f1ed915e62de85f7036e1da4114850f039a27fc05686490cbe10c417a8579235a0eca1b1c5bd06c617242e54385836e0e143b8838d030206140da8d028b97172c2c445df931e20522e5c5bd036e08ec3368769070a08a4173850f039a27fc32f82f50fde46b436b85e1229d0d8e2de8363137a135a1b1c36309af08042c343638bee06dc3b484d70cae050c44f81cd0826339435481410772187c24a83630765135e0db822905ce073440d89ff0cbe0a3417a8efa809b013432e8649184a1044106838e8287195c2fb814309ae12dc3b884310892187a1c2c5a7028508a63b4866d0bee33bc1c28184839b06dc1ae81cd0452009c0c045c9937a16222d3c1b7041a081c1c686c48b1300446f1898f1f75161e6f18f4a8ab33d3c7ab8f550ab22d6a2bfc47b0c6d157e0db838f053515761008f548ab33d3c23d8f4089370a5c07143f7a43a0b9c64481f90bee077c1fb8d5b0ffe2dfc30584eb08261cd4325849b0e61151602080331d99150e0f1838f05ea052472e45399eb63d7c691806c8a6f07542af4379871a0de2287c37f04f60732271c18d03160a140fc836e89b7061c00b40b58b8602d436c44d7896e15fc0a144cf91d23b52261c0111cfd12c60088e86894f00447e6443d84a23414129442984023cca20bc307049910561008f3487fb071c0e843e78022012a1a3c1f9041a081c0448d5f1c3d09c61388b6886530b8461a431d8912) (ReplayFast.packedGroup 6 0x2141438ab103aa3804063804d0326065c76e8e790c7612c20cbcab103aa010414080ed87ea03b20c9c085189a067455881d51c02349c0e540c7850e021455881d51c020b0427d85910326031c7358a9f002239ea0c9c08505022ac40ea8287058216446268e01036e08bc79888191fee068c2238193032d0b061438041009a0b0475e80c521910b0602680850ec60a1c55881d51c022bcc30482ee839701340e58f4c850f021455881d5009a0a1c76690cb0c02445215dd0cd07423cca143c085189a2ac40ea804d050e0aec70082c11e660efc43e870a858306740ea82f907fa074401980111a4e39fa081c2f902050aee0268ab103aa0a1c00484ce850f3afc85e860121e9049e0f488c082071fbc22080d281f303e423140f5973e30d427084930a8e153c10781e91801021607a8103024e09bc0a28183010a0a1c020826f030a07540c1819d03a20b9c1604287833a444c14390ad0dd5021615d80850082013413791cf030606740a2829505b213ec8a2912f1ece1cec0088fd085b344cc7b790ad07090aee1378183033a051415d911d215a0ca42ae42bb84de06140c18145009a11ec15d847b03aa09bc8b382f109d630d41f882e1060e0e3a15dcb5b2241049e1d2810306c6010417582d901ea070402682bb21b207b40938757074e0dac7fd43a784320fbc52342bba28a0acc15d43a586c60b641cec041072b0be4637436b841e34ec600436385d60d1e1b190ca85d7040c16c83a302060b6407a82eb239e095c1a38c1921a10d1e8e78257183208041ce8f3285d70bac2ae90d1131e0ca60088fc285d7040c16c80f5009a11ec8e280d305d612042148e4304ae0e941a3818485d708040e0804d131e0ca47e080111ea50b6607a8103009a0dac88a90df05b244a402690df145637a41758fca85b30104026898f051a37a48a28fcb20360b647b1436b81ea040c1b5804d010a43ac6f4898f0729021623d808486d7013488f804d21aa01341468201131e459c0698f5905b23f12194c8e508c6034c159c4eb041f047462883f0838309ec0f481848207083c02680f5030e0dac08182b303da473c0488e3319e60702159c04102d60acc87d8e0f1c2643dc87c8737082a42fc13781450306061487e819d03aa4564715818d03a219348e842b3809a0804020818709f621c4159826f030606140ea81d105ce093416a874285670fbc1eb80eb074e430c13a8b6903060ca4206410386d603d4081842121f2473c13790bf05f228ac8c282b31f65108687d82011e86105485f826f030a07541a38819200d10561008f4305f2263c1468b691f66401c16cc4eb242d040e1b5820f008203d408181ed10e20fbc16c4103841e0dac27d80f5082a09bc8c08185033a075471c881908e62e7c806810320151056107836b09f606dc020804d01ea080443883ef074e0f5e8628a8922090e9e07590c31e622da4173840d1cba30040a6838e86d701341008f4d06d6013413781450306443c0ce90ad03950dae1008f4d2192263c0e5420f81ea013487a818704023d041078183030a075440c80d3186a0d1c0f18bf6868f2e7c61a811d036e0e3c0a6919f01be124c2a38106841f095c13784cc839b11ec09b40f581ea010468081cc81eb03d41378183033a05141a38ed3215a0a54107434791de073607a826f030606740a281cd21fa0d1c8568fb2868f073407a826f052a0ace0088f42839b013407a826f028a0acc1a38ecb1d920a54736873b03990d1e30482b38d9a3afa07ac2b301ea0d1c86888111d710d1e026820106d6432c86f8eb31e6a00341fa8d5b109a1ffc03881b7082643641a384b686d711ec8a3836b008215040628ebc86d71c2c79942b381ea0acc1b588ef1dad0dae02682b301ea0dac47783a31dbd0e567b7838580223f521b5c8ef1da10ace07a82b30402263c4778e7100223a021b1c98f0dd60a1a159c04d08f60acc0208e391bd2263c06282ef896239e2159c04d11de3b5463d898f041f130c73740f5809a03d488690c521f643c427d82f9153e206c7dc80111e9103d602680f5219242f485f82e903eb00443138fa0834742fc0088fa103ea2d7207ac04d01ea3afc76081a31d9503d60268201041e03d402690ff13f61bea07ac04d0402083c01980f5034601343b1800281eb013487a89fb01e9083e7a68f4103463d0a0fac4130b4e12da0e5c0111f7907265c3919e832f471c6924067845e07d4610838916f20702026c04d0736019a0bac2011e6e0a347804067809a019c123826f0fde32ac142839505ce0d8a0a1c48d02e901b63b8819680cf0134339883b00ce01346a4870902aa4302033c06d009a352426381870ce61d648af8f9b0ad212540338143052228940e48b591e9200443d287168393121c7a280111f6a12f42be87f30b3610bc0a7811d0eee07e465b41439bd2083a033c06721dd01b602686731a92131c382883b030e1d640a1915d201240346bb806c82870a3480740f580223ec2026cd59009a03d485f84c721ba050c00883451f49050e07a804d0829045e004811682231d9400140f59ab203d40a182ef009a061c0208de9141e031408882b3039607241b58091033a12e4008844e86d73ad475c836b24210ace79b83a70d3602441598f3c82230e1408843b381120bd40b0c14d1cb9044677c8e6b03da0a6a07ac14305de)))) (q (q (q (ReplayFast.packedGroup 6 0xefc08b41278a46083a08bcd7518863ada070c5670eb503660c3805b01c21d6c06c898f02ea3ed47dc8d7114860adc7dd40d982ea03840c98043131e0364146815d1efa16ac08b80d281b3016c026818701c2064c093820f00530474004883b077e11a41d4883907de0364014805e832701ac02d81a5107619bc0c940fd808200cc75f40e181c2013402d81750ace06dc035898f1f7a0a3417c8f7922a63eec07681a30382083c08e8519032e467a070c05b00d603f400885670f0e070402680e1010206dc0d2815d01da002441d83bf0b6e0eac63c83a908e612541f78a3508d6166c2cc85750aee1bfc1e585e70bda20a40ce84e3011103f607080fd034b05742d54175802201aa07ec7ef051a086c00140e1809a016c07e806b02ea070410781b7002204748cf800910760efc2db8469075220e41f789e701c230043ee85ec832f047400882bd0b6a16e410184870266025c0b6805f0fba114422985ea82eb016c0358011057a05740768175032700444c7876f0006378c3f041758a462bd4209829d090e19120aec1a900b5050e8678c811d610346259814b01ad01ae03582e900b601ac0a181870eb608047a28f491ae203447a5414380d601341008f4d05f2050c8a98f4a8287016c07e806b04023d24068c05b009a3d3417c898f1dce12d42758b6901de3d1a035c18700b601ac3ad815d04023cdc6ec8f3b034a392441d866f1e7901ae026805b01a2050c0ae82011df21e1479f8dd9007a0bf40354143891a2ac462686230e7a050c3348d35067a15c492c854d1ca2339c297406b9e7e344c68b8f3b0756074c301847d03f2104c1d484b700d62da479c415d82ba034402d81870eb605d414682011e0a21cc41d866f1e0d0576068815d008201346f4828d1e120e1c6ba860303f22e54781415d81a2016c14680d3025306a42d540ed8cde0d22068c0ed01a2016c0268187024e083c2918129008201340c380ed01a2049c10784eb228a010402d804d041e148c275820106d60f840ea81ed061e0c5c0e8412980b608047a881a9107616dc38a40ed80b601340c380fd01a20a6c2af81c1041e07540f684eb0a46005c0a48e5d05ce200c026855d1c023d645b48f5281a3016c0c380d101d903f6075856681db071c10080c681d7123414086d10e790346291801719e2251c25f827f0157084c2ab80d1020d0216238846f01a21f6c0834067839204a202dc19300ce09bc04280ab052a3d0c0088fb3028a43f43d2805b21ed02ae05580670326051426d80eb0dd209bc07680fd215a05547da40fd833a060a076cd0b220103ae042806704de016a055c067032601340c380ab0022051413782951e9601347a69181033a09bc193818d1df60a14172824c80b717e402d40c78f02000a055c01904de060c3a1838107120b8416a82a1062a154c05580af01fa0dc202dc011036e06148cf833d22ca10b406385bd00b60dda033c067032642fc02690ff05f203ac008880e81d742fc02690ff18f63d0a033c08501d60574626819d050201340c38067052a3cc40088fa101ea473c07690ad218d019e626819d050201340c38067239e0a540cb801101da42d46938fba832f29642c34067809a065c626819d030e004403390b51f761d54579415d81d6040e626819d05020efc0ae406795623134140866500ce294c11285f5146206f4248869f002e0a7416183e881db0a046268ab10cca119c08140eb832603ac0768fa1009a03d40e090c919ae12947fb82b308c903d63b2858481db064c075801105d103ae0768193009a072c075898f1f7903ae02682f923c2090c14782571f7203ac27f80f51ef1072e0d1828f15e647843b141a38d9a39f20cbc1fb032e0e547a6419790360be466a8eca81db01340c980850022065c0d18ce704023d347a382f911ca090c0768efa834707ec001876318f61e020cbd10d18f63d220c9c085026b17e42d5412787160e2413d812681db095c07a40c78b4e2982042c085003203b402680851562031c0f681d5026a432c85f90df21b201041f985db228904d6076804d010a2ac406381c103aa0a0409a8041051a074417381970b6104d6076834682071d0c51882e3026903b602680851562031c0f681c103aa0a040768e010206064c02081d105ce065c20684d907e619542869002832f2e7c1078e5d09220fb20c9c2bb2179040e0268ab103da075414081030082064c2c8828d03a20b9c50f87c1203d064e0208ab103aa0a042c8828d202207441738a1e820701340e0828d01a62e7c467820e81db01340428ab1018e07b40ea828108ce380407681030082064c0cb84fb228a3ce4873873b093d065e6ba90e883272ac40ea8e01009a432486381971e61040e869825f217903b602680851562031c0f6828108ce075407685910206378c6ba9130820701346f1910e81db031c0428ab1036e01340f6828108ce07040768103023a2e7c107919f092214a4008815e81db378c89040c7818e0a1c042804101da3acc85f800d07ea21344d381f91aea43645ca83dc81db021455881d5050e01048ee82c0818f0a1c0638085156207540c380ed09f6064c2c88c4d05021d0c17080af08e6315409b8eb4832703b4042828715620754700859103263cc20cbc73b0e19064e0fa828681db0a1c020808515620754140804d03263af407690c88327) (ReplayFast.packedGroup 6 0x454a045ca730005013e08a85c30b8a022c84984a30b7a42346e28dc9009e19ec0d483c307822d6c2328483077106a608a85c30b8a022c6de909281170454045825f0012170c2e285bd21620ef41d48dad07de3cb48b283a3213d022e08a81a9036a013c2e185bd0b8a16dc04590b1037a00340078ead03ee40ba0dec5b50375022e34d81bd0b7a17149288dad0d2e022c79341bd8b7a17142db800d001e3aa40fb9028836b170c2de85c521761a6c85941a9822a170c2de85c50f2e427c34d9098822b171484580090b8a422c0d485bd214636b4792811522c906a60d485c51a7e425a0d4c5c50012422a027c5c30b7a17140d481bd2116428c0da90971a3634647928011009d06d62e281a9037a06d484541bd8b8a16f40d485c3037a424c2b5908c837b16f42e281bd215e0ef42e185c51b7a42e20dec5c30b7a171423d81cd16b642c20d4c1a9005206f4360904a837b06a40de85bd0052411c2e191010dca01ca0dec5c3035206f401486c10ad641320dec02903731b0482241a9805206a40dc86c120c106e60d480290b8616f40dc83bd0d8236f483941b980521b0483341a9835206e423d85d50052012c2e183bd076e21f425180111f1906e601481a90b861b046b89062834306843448072835300a42de81a9005a41720dac5b50b5506a62de85c300521b0412f9068834b076c001804102f2422412b8532833f20ec7904167a4a23fb208bc47b022d058e85088952139042675492111d4503c6611905681c710b41038642816334cc13985e306b62e7c0588125062901ce06d802d01b604d4014807301b61e5c81a40e1823a004443240cd8a620332039c073026a036a039c6c100e5031603b8097045a041a05bc5e304e602dc2468623193e02c205ec2730d620cd2039c0db0052061c03985f1018a02f40c380e1021201040b180030052059a070c0ef0515031606d863d018a00a40789050818b036c039863d01c200a4025818d0cea01040c3819f141e031431580e30fa6487c008811d04d21b7a0cfc0290e21063618182a30d3a18e2070c63d005203840b1818d20e6150483b418d8cfe16cc83a416794ce128c3a641638052418c0148009077e180c0aa83a90826099482e40e18096170c408816301c218ac507803f20c90386338811d03e203820b1ce9b1d2a150474f40e39d363a7433f8e9480e700a406d818700e619ac28d80e320a203cc6998273050a06340ce8225037e097c82c40e3805235d482f8a0f0c56178c63582e720e2010406281d110e2186474c40738052036c071807320a200a4078c04b20ae13bc41b4073805235d482f906d141e19fc2a0862b20de01cc83840e38c7a036e01a80ad80521b0402540358d8200d40149032806b1b0401a407583e620841988252806b00d403a8011005241148268f85052e128c0714075805200d4822818700ea02b41ea8037059e17e4279904f209202f4275904b059a2da40b18f84815b00a48218011005241147c280410052189c827869d0ed217dc2e183030546022410389ff0c92482441440758ce202b40148e910c12410a039c5f70ed201ca01ac03500521b04819403580ea00d2066c6690bf213cc2169165056a0b3c36585150a120e5c1e9848508da036c19d4075891a09cc0e280cd0b0603c201ac035005201d48639033033e42b43864075806a19dc3128029209a412c6b890470b7a004403a8f8481b3103c74c4035806a01340b3407d854619bc29180d9064a047464583f1117e022408384ad012a01f403f8397057d01362fc804c82cf00d433780ad07c607fc75740ad80520f540c382b501e500d601480350d8240cc01486c1078e410c25d81670f0e0a8c1818089040e27fc056865b081620a20b3c0290082476c74840358b8619bc911803481c30a8c192811d0ded00d601a80e10052059c3f7851b218640cc2068a3e82cf00a40ee81a481c300a433781a902ce18ac3f786250052410c82480e1209d06a601481a5a1860bfc8194167802218d40b341a380ee017a0b3c66f0052412c824904f054604748cf820304ae059a01ac0ef034642f475790c3006a43220d1c51b0cde00a407e83d10346069482786332211069634780292086412c4039048834700a474886331d89065e39483612481064e17c8fce82eb09dc1c7818b030a06d413e416788e61f320aec04118dd030601c80c080db19d403641438b7a06d4130865f19c217aa036c3090bee01b2093c76d1c35045e1d684d308c503d621380eb840e08ac04140d98cee0aa406c40e185fa14040dc821881b30c1c12a405b885a1fd2014c05b0a7a00a2035c0eb091a0a046268669044a0df4057404d8d96059a014c0d900b605d40148fa1009a03bc86380f70b1e215a026c0d9030e016c0ba80e10052431402690c921861cdc03590bd16fe3abc0e080f51fee10341a940f580821cdc107836b09d60754457870f083a1a54215406b81b2061c02d817501c200a4862804d2192430c03580f50382049c206827081eb036401480f480e300241df81a9148a0ea2014c071034a016c00483bf18f20eac24a847308d600a4435407181b20694026818700b605d407080710eca01ac30183bf107606a463c841307560ea42db866f092a11cc1f7846b0f9e08f4165862103aa1f940fc808305a21de2038c117028500d60388034822f)) (q (ReplayFast.packedGroup 6 0x4427986af1f3904ee004909080d3424403484f91fe501a6848879700d23e7402289c315ea05dc2098aa1217101a60349091027601144e186f08277191c84841379a7e0112090c39b0089046e09c80c6822b076c3ef40bd80720e52038d08902d602f2034c011018d011684483bf0012373c6e58045212e02f468092130c060ea423c8475086a0edc24e8739101200cc3f787eb034a0fea022c3bf0012373c6e580712426180c1d484730a7610d41db84950aca13046ca880920f61fac36a909d04ba45b46b590a100d2046c0228d0080e301c436a909c817b409405e909d00e2425c1df80bd213a002461140bd877e0024001925101a631341408739033a1b2461a4071908219ec1df8009204a42841db883b075601a424a867708e6426c83d846b047a01c40ea81ed073d02de05e80b6820b36b40634101823a09bc0c18c35030a0b841c783071a1a093207fc039018d01a68448069213203fc028902480d3040484480690ac104061df908880d3422423983bf211217f40348ea5199a46a2034d0890cf604048129221001e0fbc03480d3173e0c846004069a112003c382816300d241ea080c44320f60edc24a846b09d6345207fd0890e6e42641de88e11d4a03fc23981011c56427c3378652820311cc12b8681173e1764069819d06b205f207fd089026e4262060c10b088a041205ad09707e64292016c1650059028e1e292350826193c2eb404981f6062407d85c5235605d42f88383041201240488181033631343c082b1054e0d9c1b2835b0ef21904911844d0c2e19e4051810502762cc4672813c81470304001404984120dfc07d91ab002a05d42e285f1033a06bc0cb81ed02f601243cd80ef233e019c016812103321d5c325861b0c82190c3cc836106da0432024c0fb0b8a065c0f68209002a17c4024864308261e04001824100662d74738404981f606bc2e2820900920d9c3bc841304360ed2024c1970c2e03ec8d5801502f601240f6837f02ea17c403380a306c218c41f482b8814703ec104837f032e05ec8d5801503da019c8cf86170f0217c405183eb022a000a051c37f01fe04041b74049841217c42e282b10eea1de43208049016a028c36c419781f606bc0ce801502ea17c40c28ab11b2200b4325819901de065c1a64199833245642eb83bf1e9506667a28eed068a3d920cbc0fb02ea2ac40c281af04de00b410485c5002a19e43ba87790826065c7ad8f4509de3bb20cbd211107a3d0a0c4d1ab071a06620bac5f101f605bc0ff81751eb603547b081fd0cf905d606a85f101f605bc0c4821b02ea3d2a0c4c21b1b7905d62b0847308f6008401640c7833e3c9479082251e3e08b479780c7005a11ec5ad81a71e59031e1168f2f04560084239819f1e4a031c4568196818f088c0c481cd1e4605d44df80c6844708b4797822b004211cc0cf8f251e420734791822307b106261168f2f045600842398f211e4e06242ea804a845b067c79281cd1e460e8c79042259e420734791819f1e4a0894016822d0a823cba116cd590446073469f8f22844b07341128f2284573ca479081cd1aea3c8a10fc11d173e30d427084930b2e168c288812301862fa20e6c21f1e410626793819f1e4a06240e6802c83130ef40cf8f25043e3c8c0c48c431e5228ec73442259a7e0064111421f8bf2002410f81bb1e4d087e112837b043d0896016819f02ca3c9210fcf2d033e097c7924195843e0e740ca421f832235d4798419583fe35d47a64191844a065410f80fb035e06420cac195043f08840cf4195844a19dc07d8267043e17040d791b70bd208ac649862904d60652115c34f06a21bfa112c221033e03ec3f88221033e087c016828505560ab431e8f451dce1a347a54221847601ca10fc23b043e01cc0cf421f803203ea10dc3bf078a3d120d4c033072900b67a481a91ebe00b479583bf10fa1c92016cf49005200b4025405580aa01ca0d4c1a91dde3d241df80f7043506a60d48029002a3caa0d4c0fb1e5607fc7b78f490352086e1768f6c842714f4025419f833e04a4790419f833e3c82100c1c1041d067e7918213107616e40ff8201033e3bdc7918d75077e002463c8f2907520eac24a811d07de11cc235878900be116c19f4213902239a2100c6d51e41067e1008f1f0cee067a100cf2303fe3cbc17d850104023cac334848d12b9080617d9151073a012a0c8c267055a30e42c68019043e06442aa822083ff21640568673033d07de140896683eb0a9c20b41dd8cee254a0e9c3bf078a40220ccc1990301072e06f80ae83933cc42ce90bc838b06ac0c0411f8e9e07ac13d811f068506fe1b99180837319dc2c541b5805200da02dc17709e6145402d412f835e04ba0b7d1b70cda05ba0ccc373071a332a0c7d1ab071a06120b7d1b7035e199c097c12f1c8e0cb20aac7690331045600981c681b70a448b184a322a642d471e818f09ea164c35c404f91d23a9a01ac04f005205540dc8155009e170c0df8035022a05bc06d4035809e05542e181b5037e00a402585d1006906fe01486c1209906d60aa804f005216f4360904682ab013c360815483531d1403941558b8606a4027802920c616f40aa905c8353013c01485c304be06a4007874c8353097c02785c30b7a16d40d4802920d200a40dd8d3f20b106a6360804e822b01cc148800315ce) (ReplayFast.packedGroup 6 0xeca02ec09d0142047402e805f03da1524205409d80fa01ec08e85a30b52025c02f801108921e0c04e8493186a469462640a180fa047406b851d01420ffc53f40a18142035e03e8027023a041c10080bb80fe22aa050c07d0026009c6738029023a13ac29385110266021c12b828100d202ec050805e817701f40098029010e0a040348527004e01ec12b84eb19ce023404e80a180ee397417380fe813b047402e807d04ea0e3c0a68227010501f603d8027023a040404e805d00be07a4107807d0a92166c1ff852880fb047404e805f004e040402e81e9041e15240f181ed081614741cb80a100fa037c0918c351cba0b4c06b407d823a027402e8027020207a400b807d0702467c14080ba813b04b404e8455027904b6080807b004e30040b281e9041e027c2d1859b0d9614a207fc24301fd040608e8101025a16842d48789027e2fa4293840b03da02443da816c827f04b42d482290a8605b409eca33030104b6080811d025a08a42a18c01019604cc2a785491072067c083412d80f604743c18be90a8e124c1408c4d186a0b848cf410180f604742cb85990a3e041c0a585810f0622ac2498a3b02bd03fe8408b69210d031603d83f11cba151c42840998b42153c3c1407b804e047403d839b0a460c7c1f8835f020d01ee013811d0132122c243807b018a017407f814f02020fc4198820f098e30fa080c11d0132122c243807b018a017c07f814f080e0fbc02e8013002212342758027023a01bc01480a680df01bc2b740ff823a0264245848700f6031402f8011004e397443781070282020c1ae884e81c30fc4197820e80f7038404c84870916047400b807b02be04cc06581d5020200a40f181e901fe048c6588e5c8247030c0a487cb1869040604c848709160474070807b02be04cc06581d5002e0dd40808c3504ae20cc0254101804e030c72e833112aa0c4203dc01706ea1234243848b004e047408081ef03ce083c3ab8519080e017c03d83cf1cbe33d409181491cba0d848c5412383da012c0f381ef03aa009c04480dd186a095c3ee82df00cb17bc8b6806502e504061ba80271802311420383830a32052c28340e181f603840c481ed01e70e0c62240e1802a0dd404c848d090e122c08e815f026602ec065c16d08aa300205dc0fb0b8a009c08e81e900fa0e046868209025a467a04ccb9f10720b748af8027023a02640b68c01033e0fbc22a8e5d020e02ec281832f09d61cf41c18867104e00a4064c013014f45240224099973e20e416e802703aa026400980e1005201141c7814d1c76397204ccb9f10720b7408e809901f600540bd838f0406343411385b7033502660138b9f066e075441c80170186032c72e873d05ce219c014815680fb0c440604027847604f404c8197004e148c03e8cc8804f009c6398198804f026409e823b032e08ec039813d020203cc72e821105ce0c1c013804b018e0324053821f00d209a4044816507de048c3a481db211e477c85240a784e6029a013c11d020e14440678011004e30d48cf86bf05ae34ca013ce5d060e0474083821104d202240b287bf012a0234013808281e704740798b9f186a138409f821f092601dc201805e827f19ac05340f3819e04f4080825704e601a40d2883908e603cc0b68c0100ee0fbc0259231196a1a2a079c1a5107204f4139826d04ae0264080823b03aa07cc0ba8165045e08cc2888577092604fc26f80f2834b04f4080826d04d2095c04c823b023a030c16d819f03aa07cc0ba8383045e08cc69680c113ce03ce3a485ef02f203ca0cfc0c3023a05b403b882723360e0c4984199813204f41108044832f01cc022417589e60fc40ea82e7027a055e063812380720742064c66b0496087a04cc3d50132048c064409982ae026461a811d0cee32ac19281f105ae02220abc391013204740ab81638022467a0abc099027a088461a8391023a031c01c815709d6041c061919e82af47240b240c98132029e1288b9f186a1384064409987aa0474134826d02ea029c0f8808901320592053c6750496058a04cc38302ea02641ea811d014e16842d4859901be065c0ab87bf03ce102a0cbc5990b42486466c40a78132029c0cb811d020e030c08e8782832f0fbc2758099014e04f4110811d0f0600440bec0c700720f7a0bac099014e047433b8d950196080a04cc26d04d2047441c81750cee121c0f8808902ca0264203872f0a32041a04cc26d04d204740ba867703e202240b28839091611cc09e822104ae0f54080840b013201740ea874902f2408c6cd902a82eb20e41ea817504da09a4080811d0a9e048c600816503e20e4c0f94175907209b413483d5023a05d409186f904e609b4134811d0246124c0f885a9011205de205816482eb20e41398493027a0884080804b07aa20e4136826904ae04742d484df09ba1e2409183ef081607c41c9808902da08d411c85ef02ea092484641759072137c26a810109d2012a0b2c11d00be08c46004123823a19d4335816304960c1c5cf8c3509c2124c2cb85a30a8e153c09187d500bd058e08e83f11cba15dc29485a10a8e20e40618782827b04040ad407d890e04742918863063e322c03e857c81c32e7c41c82dd01c2219c8dc813b865e1c0a07fc01101fd0486373812080d301a409d8d3e80d3011403490a7212200240018039018e))) (q (q (ReplayFast.packedGroup 6 0x17c81980372086368406d407780521b0401b8797001201941df80f10042055423981d680cb019403b839b012601dc8af8f9b092a19cc1cd80290d82009c0418d0b208d020e23985fd005200246fe83ad20a60fd406c407780ca01dc04988ab0826020c043d2352119020e03b80650126255c04188ef1d51020e4a883ef1156104c8cc810880ff009c75040778be600d403b80290d82411c01a871480ef17cc38a80290d8200dc8298811004e3a5a02ccfb321fa43ec02c90f680cb0194293895102b602548d5818905ea0c8c1b6872d0c260e62032c15b00ca2ac40f2807701050196043815b2356056c03281eb012a01fc044408782b6025403b406590b2035404c8d0101aa056c04c802700061d5404387ab030a062437182570d0e019204cc0270fc2151412f80fc812b07940e24093804e1ce4046408f80223e4a046c78f0005021e0028ec6810746ac0c485f30cce00843a58281091e46dc34f872b0eda1c0203fc30b0be61dc48d883990c2a1964396851f002610c203ec66d0b8e0ac409340658be601943b8872c80f70c14185837880ef46ac17a406f8026012202fc23b00e60c348bb815b004e1f4c12b820b00de017c123830d22ee056c6358069019e011403b80270fa6487c12b83f51d4e0d2c33a85f30e621cac032861b06ce08cc0b4405f848e0c348bb815b004e31ac03487d304ae17cc02f815b041601ba03bc247061a45dc0ad8c6b004e1f4c12b823b0be60fbc03980690416017c037d0230b5a3a8a02fc15b0416033c39c80450fa6095c33a830d07be13ac398805f0e6a043c72181c31d4e076402940658c4218742298df680bf0c34085405989521e8a023d02301d23a8a013c027008e05b4065805900ca01bc61a805f1cba141404f80770702489203bc06f008e05b408e805f0196009c02c8e5d0a0a027c008884e80df011c0328c0100f6032c2a481330aee397402e851d05ce13ac12b83ef02b6452403b4065808e0174013808700de019441c848f17723112032c07d1cba011c032808680fb01bc02c8047010e009c079850280df021c037807b80b2009c070406f810e01ec013811d008e1efc02c80cb180205b40468843080a0f9438180790a060d8465f405980ba01ec0238c0100b2149c27583ef00de11cc0ad808f0d82029a037c05d004e011c0658c0100b2152428f81330a4e102c049806f010e04ec433406f808e30041f7805d02b6016429380ad008a13ac0be4059823a041c02c805f808e032c600816d173e30d4043854f0266053c0a5809f0722466a02cc11d020e011c02c805f1072019616e819e80bf0fc41858305023a041c02380cb180205b402e80270a9e017c04482830472123c0ac813308161604455405f808e0e446224059823a041c37e8047804e011c1bf805907e20c2c107405980be01740ea815b00ca15dc72e82e7012a01bc02e81d500be01942bb8e5d05ce01f41f7804706ba15cc02c8083173e11cc0258803000e48c46d68f4080fb011c03285771cba0b9c2cc859b00be017408e838100fa30d4912878880fb075412b815b100601de022824300e5019603285a10b46151c2a4811d0f0600443c4406f990e01ca032c05f00ba011c1bf838303e601dc18585f31cba0db40328667232101961c0837f00ba01ec01382830d7d017e02e804706fe0e0c63981f2808f009c08e804700ca0304198831109ca019408e804700ba056c0ea80c105ce017a032c04700de019419c807c80cb0174023804b03aa01ec0ad811d0132095c3f3807f0722037416f827903e620e441584930b5213743c4861700c901fe02e815b013201bc02380e7004e047414180891b0a0594119814b072e047403f81331056030c41c407f80f6168c224807f00ef01ec0138076813301bc03ec0c3186901de294820e80df01740ad804703aa009c08e8e5d020e0b9c19883110a4e017e0568094808f004408e806f020e009c72e884f0a2601ec03e825703aa011c4198076808f16a404b878300be124c2248279008e020a03bc11d00de041c0138e5d109e144c37a852709d601ec02e807d066e04cc03b809310ce11cc047406f823a01bc04c81a280df053c03d807d023a01bc04e87830266025c249805f04f21124229804700ff17dc03f409d80de02ec02e802700fa0cdc12b811d0b5201dc049886708e6068c2f980bb03aa01ec02e8617006a027427583f10142190439185ba814301ec02e80bb013a13ac1f882e70bfd0276419808f82b6118c422407f806a190a03bc05d02ee2082037c14f00f60174013807d066e0474107852900ee01fc02f91bb072e0f940378821091e08cc41c84e70676038a03ec05d004e04745cf8c35010e01f42488011233e160c1c8838903e6023c1888e5d018a053c21f407d802201ec08e807d01321afa03ec11d00be2e7c03d80870926151c03b810680bb009c08e807d00ba0fc4083814d028e213c04e81e3071e0a2413a91a71869027602e83f1023a01f4083814d004e051c427830500f630043df8ab10132022413a86be80bb028403e802909d6017460083ef0191017602e85771cba0b9c050807d0052075400980959006011202ec07d023a01742d0854700221e0a02ec0d7180201f402e8095013a028403d85290266021c13a82f502c20e3a06bc07d00ba0254050807b0a92237c29481c11c66) (ReplayFast.packedGroup 6 0x19cc2dd85c5006e3fa429e8116808f011c360815b006e026c3a49250808f011c0ad804b204602960408072808f056c01b8705073618ac052804700e61d2437380d0814b0f9c0ad86c1001e00dc090809b873618aa048cc0f00890206008800080ab0054000c04702b6000400d8055035e36ec07681b318ae062c1048d2e80ab006c3378047000200741a6815b038246ac00fc3730315007629880548037007c052804700360324009821b01ed006e00d8d49008e056c00d81af0306095c009801f18323dc200dc0470036004c00f8f651e96007469f83bd0b722c047ab401f803636b200ecf651a8e3d2a00dc04702b6000400980a50012006c67391cf0122012412b81af19fe43cc36e91008037029405580470012056c009808107760f1400e801b003e44040d7809b1ba2160c425408180120204023815b035e0da46a4910e8103011c0ad80810cd233740fb4081808e00240098081073607fc2ce90f281030024000823b079a441c885910f05f2009c3c3873701021d4c61340ab89520a4c05f80f6800302ac023800102b6033442c8046819b0e543b140c982b606bc2a881828157000c01980aa818734bc6dd81f9234502ae00180470072004c0e381291cd9011e05280c3008e02ac06481b500521c1c4fd87f713a1032601485230e0e016a055c047014a0004064405b89e6012a023c0c3014a033408f812b0bea082c02d80ab04160be40748047024e19bc0768d471d51016e2fa804b20460e6c02d81bb205104ae1ea812b1d1e40ac26880d0825702ac08a82f901d2173403486230a461ee4745411f819a0294061811f0bea04ac0d480aa825702ac17c91f31d5a211c095411f819a029408f80c282570a34745411f81560be408f803311de44f4847411f81563a8c176811e824f47841498ead0ea223a208fd1e105263ab426890b680ef01dc8474119891a109431140cd818603343a48027023201a43349251104a3fa208cc0270252408c2ee8fe8819b009c066800902190336013812924a23fa2061c0c30082000c05280c3019a0014004802900e204361468fe8819b0334083c7491a7d033606489d105ee046405d40c3814a028402287c9023d029605280cd018603340528013048a34047d840cd8252041c0668016820f041c1cd8fbc820f056c06680bd1dcd03360098107005203341cd916507de17e42168af51c1a1fe47dc91511f09041e8b283ef1c1a3e4a066c66907360ad48b280cd07de041c08684091f790436334824f1f2600a40d08f84820f3e647418193005203a47c540d1808a02ae1cd80ca814b010468080ab014a00a47c940c19f6a0f142ce80131dcd02ae0528041072a21647de40a5808234040ad8f930d823e12042c39b0a4633c40428b31249602ac2cf813308d6334c08681070a0a03c405280d08157148c0554085804e148c2dc85f50109015603580c1023a0152091c07320f1047602080030233009c1e8405580d6030408c804500e6047414791e1023e29b402a905a823f1b04821411d81860466035815a818301ac0604117851a41e2060c62b0182012c07d811700e6494400780b720f1045e0b8804a8183004c31580c10e9203fe3738044818318ac92880c101fd043e1109022821708ec039856d0ac63aaa084c0271cf904060c88f3081ff00a43d740fd95ea2cc4291841307de0ee41d684951a8103ce00781e107f21d840bc86830c1903c6169831881cf3e8c86681fd21a5038e0ca8f3881c33a8c6ba8eaa8077106c01d86cf0932046420d803b0ce60f743d08ba32422032c1f783f509d61254280846b01be08747f880271015037e75480271fdd017e02f8ea281bb20ec83c40db895e098c69e40d9822e01a4355908506f606ec83f40d79fda03560138ea68197425406580cf8f2e0112065c13521290326579807280fb0e0403e40c58722050a036c37f00d9030e05087b68183289c03940bb805218aa050c0290089027e0138ff0813b09fc4a34099806e3fa204ac25723d5024e0398f9081073ed43748d0a80e3009c7514065804e082a018d02320f201c40188065211e179427591bb082648d48b1908d0532424a018cea3204607640188819212900c683c820b1d46408c0ec80310d8501ee032908e80e341e481180710602031a038c04500e242548118065211e1f5c0c6909280e31174811803500ca00fc847405d80ba0064038405d80ba01c603d820a80bb01c47f4805d0f1d01c6038908b00d23564195909480f7408c032805e80ef487475140718a7a1d22032c03d03b6228483c806510321acc84a406582d61d2202fc0271fd1013e01e80331d1500de01b805f012622ac20985f300ca2ad4027860f22e2424a02fc05f00ca17cc0ad8027156a06bc0388755002a060c2a8876e80e336b4037405f80ca17cc02f816f02b5017e027803700ca017c83c80271d420034038895107de477c67e908280e3017c01b9079004e3a8400686110089013e027803700ca017c03b807b07361a4402e807120f22044750407b80ee013c01b806500be17cc0b7907c80ef013c03285f302de00dc04985f300ca2ad41cd90a9009e06dc03d8323023e04ac1bc88cb02923e5a027c03702b6024c1cd89570416013a01bc0290d8200dc03b818700ca352442240778d8200a403285f300ee020c55a904c810700a436080770e0a)) (q (ReplayFast.packedGroup 6 0x1c201dc12302d61d246e08c0f0062011406c85fb0bea032c84087fd03b631f47f3916d058e01fc019876101d2073c211847906360bcc10a8130806300ec018404d9142035a01dc001008605ac3a480d502cd00c600088fd1d4d007e2658068803b34740ad401b800200e401683ae802f00dc430400f8002422c018805e80030004056800f000e006c0008104801f000402580290036003c00b8045003a009c6f2801b000200a408d401d8a7a00a400d8017008a007400f810c803b006c00080c7007641e200bc01b0002005c29e8085003600a41cd80cb0a7a013412b8057009e306400e404f8bf20fac201804e80af006c014853d00aa01ac03485a5001d015617c82fd1fcd01362fc804d0d961d7c06d804f04c611a40e5404f99e20272026c0290a7a0154146801c801f006c014800f211e007e00d80010052002e16280c680030294000801b001e007c0278eab205600cc0058115009a032c339808117424202026c04d003e003c00d804f20560004755908f0216214c840404d8036013c000804509e6148c026404f80360004040801d003e015c087804f006619dc030c7490c65015e477804f8002020400e86770036007c3a4800f1d463a3c08580450226013c319405580363a2c4778fe8803f020400f404d8036003c755908f13823fc200ec01b003a41e200fc0010036003c00f804501a213cc291804d211e3a8c4028fe8809b006c00f804522ca003c00084f30a12104422a84530a4614541cd842d0bf2013400e80010cee11fc023820d040e26cc044863f04d610cc2de821702a206c40bf404d8036007c0229165001e000427985090822114c1f78523085a17e4068878f0cde170c1a4864303f2006c8ca88311fdd007e000801b001e007c8408eab0ab6423a00fc01b00d601a4000801f1d46077c50483f70195007e00d800f11de038200ec01b11de3a82000c01b003a015402680290022000400f8092809b0154026801b014a01140408c0f2041015600880550cee003c02b859b0e5e10bc0368cc9191615ec07580610a7a01d2030c0270cee007400d800f00c601840548079087a32fc2fb804680db10bc39780270cee007400d800f0ae215d428b8d9501d6011c29e843d00ea480a02bc787004e013405b801d0036003c38f852f00da0c0c0a98cc10592015c51a8495097a0abc0448a8701d5015e00e871f0036013405b800f0f0e009c297806d19820b24173815300aa19dc2438313012e03d403081d500ea200c0504055809a19dc00e801b001e0fbc3c8840b0b361c7c2758221014d013600e801b001e13cc8b2842d0d96145429182630022121c0268677055e080c21e805708fe083410388b9198101360088001003a006c0498073003f006c842834520f10076026801d003602840088029004e0514000801b0ece1b9c7f3401d804e006c008801d003e08843a4401f80220004315801b00e603fa00ec0010f1621aa00dc0130036015400a866f01f6007415282b1010e281400f401d81f6006c00a8055003a19bc04781af035a06ac1a68089010e2812047c05501f617140cd8209040a116202ac01300360054000866f011e015408086cf10d242f202ac0150002023c4778e6b0036005404788ef000219bc36788691d61006e047815b00d6006c6a481af002603140078055002a387c06e8001076234bc22c802701e20d9406680090a410336000800f1f423fdc20681012192430c43b90c480ab023c00980cd00aa07ec08840cd811e0efc02a88ef1d7603dc00a80cc8037023c071839b0026005400080e50035038e00a8013011e056c035800101c6039c07680390ed6000a076c00101de03b40fe8faa81df00047d3885701ed03b600780010dc607f47d48faf1a161cdc24a8d410d09039e7728f3d03fa3cda072c00f011e0f5442b81c90b3a002430283a881c7023c0ad800f09d6039400980150002006c3d080e281cb023c28a85c5002a0394000841310ae0ed2072c5f9001e0fa41e9845304b50376102820902b6003c0c08e1f08b247da047c15b011e0a7c153801504de085c19981be819b000473d40ab81ca031a007c0ef001d023e655826f02b5021e40e919a808f0e041c483151a9d003e02380cd001e0884043819101ba02ac0dc908d03fa023a06ec00f044202ac8494087801e088433b86cf01560112023c0cd001e088402380e72376037420981b9010d039e00782210cee254c751404781ce23a4005804681cf00cc021800f0442000c009878e81bb339c0ad40cd8c7a003a055c1dd001d026e1c683730301011e109800f801e015404d400f8136000400780ab008e0f9a05fc1070089011e0508029008e0e7406540ab8102012c0148ce70102031c01c808c813701cc04d9079015604a402240ab80e6026c055908520f202fc06383bf01ee004404940bf817e19a40238073013641e420d87a1174604e490884eb092a0fbc83f821d08d502fe039809b01b902ae039809b05da41e204dc0ab09f2026a055c15b015619a433780bf200204bc00a8660817f02ac337866902b604bc00980ab0cde16e404d8009009203f43238015003502ae41d809b82b610ec07790c7025e43040fe8340801f1b040b5815b013641e4007813702d6056c04d812920f1026e02380cb05f2454403486690231006e00d80e6808f210402380290be6) (q (ReplayFast.packedGroup 6 0x337418e802700260ebc6804003802600240018001006600e400d80271ce10016005800f000a003400b8019002206bc00a918100263e846178f30803300340208011192602540614011802a005c006801112220302008c0410006006401180110edd006680491db004e3b0a00bc0010032005c85f401980020074137801521fa324c7d981fd21ed005e0008013001a43e47a182371d82009c1469006801b003400b801921de0074879801503fa3ec200cc00d002e006400e8015059a020a00cc001001a005c00e90f721fa07f442f4017802e007c00c80010d9a17e452c828d00421aac7608027200d008680780271d91006600680150031005e00b801f801a00547d090c10002008c85f4017802a003400b80199f620004876879310f9005e0008019001a17e405980170d5a43dc00082cd0d9a342c91a8ec1092a104c28580270f1a14b44a340179f6e3ee400b84c71f790066000800d003217e400980590dd2118411f8535003e3ed47db8d4b1f723eec77386e3002e11dc8b8841f0832344200fc0010d5a016200cc00121da43bc87990f112923ec200bc0011f66239426881091ef1003629f800d003234e400b4019802600542638fa11dce02f47de40178a7e00340628dbb03aa324c00a84571f421ee4008c0271ef100360d791810002003485f82cd21790036009800d03f6009c1e4400d801a03240d78dbb03aa17048a787b9004e103480789bd01a500360d7818304ae387c6dd91f723d634ba002c00b001e004400980490072001400a8dbb03aa07b429f800d072a1ee48ed8020801b42f4757800d0bea16bc01740058016003c00891ab000a07ac00a81ed0026012401c801f004a019c01b80170031009600081890412005401a802503360ac41b386e9150e1de2002c013009200e40c28181033a062400a826f041200a4002802b0032494401b81d2805300042f88035014643bc6738ec280433a3401b8eca803f0004876800119ce1b3476040118016003c01080010022401c00f828d217d007e000801100820f5400f8ccf07c2004c5144021801e002c00880211b76004c0f6804900821f648ed8e8c8043003c00580290022008414690090ad6403a014c011004246ac0c4837f005228ec140801500cd00a611d807d081a0572010c021003a00a40188a3b0ec900c60088021003a3fdc907806e8053008400e80111fee171c0c4807d007e4322010c011235606241bf802104de00548e7806680433fdc3eb90c6803f099c8e58cf9013500660008019072a42fc7d080232181006600090ff2206008c7de4011802209bc00bc1f5031d00460008013009200dc20d8015001a0e7487f8b5d1f79003600086c7217d002e007800b001a00448e7801704de048a00bc0290022473c12b824305f20bdc04c9094802300a4751803301190036005800f001a0284014908f0032017483c80111d46134403b8401212a0b9c00b4019805200644748ea2803300a4021925100bd0046014802702190036005800f0052423c006812300ba34fa006c00107aa002c0078029211e00347518de522920fdc1aa400d800200a48458041004e3fa427e80f88017003c005800d0052033a006c0290d46032a005c00f00160004014800d11de0352006c00100523fb440c81d5051a450483e400b801e00a400691c5228e00647ba801100150066007802700521e3c35d400d801e0034050802908e611ec0348019004e011c3a04019805211ec0348ab103aa11cc14080af003201540e880390b56031c4f38d4c801b000401483a31bae374c020801f01aa00341fa8c5518860eb41ee84f109ee132421b85950f62008417c86a520fa450c0294021800200a402081d103aa0614137839d20f9007e00083a307aa1c140148fed13e2086417e881907de02d438981d50e6a291a007c00f02b6408c09a80be801f00040079045000204d43cb9050801f008400f90430096016c275800e804304d400f802111de009c74940218002012c00f8021006200441ab4031800200d4039804b036a016c2fc842d22ca152429685750c9207e405c40218176016c275916722c63f8452c8fe2803f0f54025811d017613f43cb800f953e20ba003c03b0122003c003801f0bca13ac2fa803122ce01a42768473004202c2007c007008608ec0b5800e803f2fac00f8007007a027a003c01f000e3aac022801f000e3aac019908f0062022c85b4007800e013447480311d46097c756404d8bea001c14c80451d523a8c0de8d7e808f17d42d540458ce20f6a00fc16b0bfa007c0318065009d007e01d816b0e92007c065867500ae18ca00fc1db22da095c0b5874918fa011401d804d003e1c1440c8e8b00a201a433585e31a6618cc023835b00720c54055812502c5014640c819d08f61cdc2158c230d0a192c2e783bb0dc217bc06f4045807601340ed801f02d61d240138c7d22da067412b87d301960114034847b0e6e10ac61186850c96173c1dd86e10bde3aa2022c03b03b645b412b87d3019609640228027003e19ac02882b51d510136000801f00c241f4000804c80c3000400f80610cea032c06a87fd1fd90186000801f00c200f406b406182d6018200fc16b0e9200ec01980f3003d018e03d8fe880af01043518044807700ec6078045026a05ac3a48056802f005c7f4405782e23fa4027c0030066) (ReplayFast.packedGroup 1 0x30d820002001c003000e0002001c15b02d60006005800f000a000400982c5009100060818001002600246d6802c8003005400080030502)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32381 : (runProg 6 (evenMask 217) (s32381,get4 s32381 0) p32381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h98 h99 h114 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s32381 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7442,(R u1 Z4 1)⟩,⟨(R u21 Z1160 21),Z5201,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1958,Z5681,Z1958,Z1958⟩,⟨Z2749,Z6525,Z2749,Z2749⟩⟩,⟨⟨(R u67 Z345 67),Z4790,Z7583,(R u67 Z345 67)⟩,⟨(R u74 Z1353 74),Z5331,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),Z5797,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2962,Z6925,Z2962,Z2962⟩⟩,⟨⟨Z654,Z4936,(R Z7757 u98 98),Z654⟩,⟨Z1498,Z5425,Z1498,Z1498⟩,⟨Z2315,Z6108,Z2315,Z2315⟩,⟨Z3103,Z7076,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5091,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5544,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6322,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7307,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,Z7490,(R u4 Z158 4)⟩,⟨(R u32 Z1218 32),Z5253,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2001 u55 55),Z5712,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2785 u114 114),(R Z6561 u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z405 u68 68),Z4827,Z7611,(R Z405 u68 68)⟩,⟨Z1389,Z5360,Z1389,Z1389⟩,⟨Z2202,Z5841,Z2202,Z2202⟩,⟨(R Z2996 u114 114),Z6960,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z704 74),Z4992,Z7817,(R u74 Z704 74)⟩,⟨(R u32 Z1523 32),Z5453,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z6140,Z2338,Z2338⟩,⟨Z3143,(R Z7097 u98 98),Z3143,Z3143⟩⟩,⟨⟨Z993,Z5119,Z993,Z993⟩,⟨Z1727,Z5583,Z1727,Z1727⟩,⟨(R u112 Z2477 112),(R Z6361 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R Z7343 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3883,Z7521,(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5275,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2045 48),Z5742,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2835 119),Z6644,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4857,(R Z7691 u98 98),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1418 32),Z5380,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),Z5870,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3032,(R Z6994 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z747,Z5016,Z747,Z747⟩,⟨(R u96 Z1561 96),Z5476,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z6242,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3177,(R Z7129 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z1040 u68 68),Z5146,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u35 Z1824 35),Z5618,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2605 113),Z6407,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,Z7372,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4757,Z7549,(R (R Z296 u66 66) u69 69)⟩,⟨Z1329,Z5303,Z1329,Z1329⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5768,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2879,Z6712,Z2879,Z2879⟩⟩,⟨⟨(R Z616 u68 68),Z4896,Z7718,(R Z616 u68 68)⟩,⟨(R u96 Z1456 96),Z5402,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z6046,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3052,Z7053,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5065,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1602 96),Z5512,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z6285,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3233 u55 55),Z7156,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1114,Z5170,Z1114,Z1114⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z5654,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨Z2672,Z6428,Z2672,Z2672⟩,⟨Z3616,Z7408,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3760,(R Z7447 u98 98),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u119 Z1192 119),Z5211,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1970,Z5691,Z1970,Z1970⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6532,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z356,Z4796,(R Z7589 u98 98),Z356⟩,⟨Z1364,Z5337,Z1364,Z1364⟩,⟨Z2168,Z5814,Z2168,Z2168⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6932,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z668 u69 69),Z4954,(R Z7762 u98 98),(R Z668 u69 69)⟩,⟨Z1505,Z5434,Z1505,Z1505⟩,⟨Z2326,Z6116,Z2326,Z2326⟩,⟨Z3109,Z7081,Z3109,Z3109⟩⟩,⟨⟨Z941,Z5096,Z941,Z941⟩,⟨(R u96 Z1648 96),Z5558,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z6330,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7313,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u132 132),Z3862,Z7495,(R (R u4 (R Z163 u3 3) 4) u132 132)⟩,⟨(R u96 Z1232 96),Z5262,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2017 119),Z5716,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2817 119),Z6603,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R u74 Z504 74),Z4837,Z7616,(R u74 Z504 74)⟩,⟨Z1399,Z5364,Z1399,Z1399⟩,⟨(R u35 Z2209 35),Z5852,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3005,Z6965,Z3005,Z3005⟩⟩,⟨⟨Z721,Z4997,Z7826,Z721⟩,⟨(R u32 Z1533 32),Z5457,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,Z6146,Z2342,Z2342⟩,⟨Z3152,Z7102,Z3152,Z3152⟩⟩,⟨⟨(R u4 Z1005 4),Z5131,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z5588,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2481 112),Z6373,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,Z7348,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z261,Z4733,(R Z7526 u98 98),Z261⟩,⟨Z1284,Z5286,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z5746,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2839 119),Z6664,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u67 Z546 67),Z4862,(R Z7696 u98 98),(R u67 Z546 67)⟩,⟨(R u32 Z1425 32),Z5384,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z5895,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3037,(R Z6999 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z762,Z5028,Z762,Z762⟩,⟨(R u32 Z1574 32),Z5483,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),Z6252,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3184,(R Z7134 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u21 Z1050 21),Z5151,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z1865 u98 98) u99 99),Z5625,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2628,(R Z6411 u98 98),Z2628,Z2628⟩,⟨Z3566,Z7381,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z308,Z4761,Z7555,Z308⟩,⟨(R u74 Z1336 74),Z5308,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2115,Z5773,Z2115,Z2115⟩,⟨(R u113 Z2927 113),Z6888,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z622,Z4903,Z7726,Z622⟩,⟨(R u21 Z1471 21),Z5406,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2292,(R Z6064 u98 98),Z2292,Z2292⟩,⟨Z3060,Z7060,Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5071,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z5526,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6294,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u119 Z3248 119),Z7165,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1138,Z5177,Z1138,Z1138⟩,⟨(R (R Z1920 u69 69) u97 97),Z5659,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2676 u114 114),Z6444,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3620,(R Z7413 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3764,(R Z7452 u98 98),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1201,Z5225,Z1201,Z1201⟩,⟨(R Z1976 u98 98),Z5697,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2768,(R Z6542 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u4 Z372 4),Z4805,(R Z7594 u98 98),(R u4 Z372 4)⟩,⟨Z1375,Z5343,Z1375,Z1375⟩,⟨(R u74 Z2181 74),Z5827,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2979,(R Z6949 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z680,Z4968,Z7797,Z680⟩,⟨(R Z1514 u85 85),Z5438,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2330,Z6120,Z2330,Z2330⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7087,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z967,Z5106,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5570,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z6344,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3337,Z7321,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3874,Z7500,(R u1 Z199 1)⟩,⟨(R u96 Z1241 96),Z5266,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2025 u99 99),Z5724,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 Z2821 119),Z6612,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4849,Z7621,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1404,Z5370,Z1404,Z1404⟩,⟨Z2227,Z5861,Z2227,Z2227⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6984,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z737,Z5007,Z7848,Z737⟩,⟨(R u96 Z1547 96),Z5464,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2346,Z6161,Z2346,Z2346⟩,⟨Z3156,(R Z7118 u98 98),Z3156,Z3156⟩⟩,⟨⟨Z1022,Z5137,Z1022,Z1022⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z5600,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2485 112),Z6382,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3458,(R Z7354 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z270 u134 134),Z4743,Z7539,(R Z270 u134 134)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5292,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z5750,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2864 u55 55),Z6672,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u67 Z556 67),Z4867,Z7709,(R u67 Z556 67)⟩,⟨(R u32 Z1432 32),Z5391,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z5951,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3044,Z7013,Z3044,Z3044⟩⟩,⟨⟨Z771,Z5050,Z771,Z771⟩,⟨(R u32 Z1578 32),Z5493,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6264,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3201,Z7146,Z3201,Z3201⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5156,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1869 u68 68) u99 99),Z5633,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨Z2648,Z6420,Z2648,Z2648⟩,⟨Z3579,Z7389,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u135 135),Z4769,Z7560,(R (R Z321 u3 3) u135 135)⟩,⟨Z1342,Z5316,Z1342,Z1342⟩,⟨(R (R Z2135 u73 73) u97 97),Z5777,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),Z6894,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z632,Z4916,(R Z7745 u98 98),Z632⟩,⟨(R u21 Z1480 21),Z5414,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2303,Z6078,Z2303,Z2303⟩,⟨Z3078,Z7066,Z3078,Z3078⟩⟩,⟨⟨Z900,Z5079,Z900,Z900⟩,⟨(R u32 Z1627 32),Z5534,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),Z6300,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u119 Z3252 119),Z7172,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z1142 u85 85),Z5183,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1927,Z5666,Z1927,Z1927⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6502,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3688,Z7418,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3829,Z7466,(R u4 Z152 4)⟩,⟨(R u32 Z1210 32),Z5248,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u35 Z1984 35),Z5706,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2780,(R Z6550 u98 98),Z2780,Z2780⟩⟩,⟨⟨Z395,Z4816,Z7606,Z395⟩,⟨Z1382,Z5353,Z1382,Z1382⟩,⟨Z2192,Z5836,Z2192,Z2192⟩,⟨Z2988,Z6954,Z2988,Z2988⟩⟩,⟨⟨Z695,Z4982,Z7806,Z695⟩,⟨(R Z1518 u85 85),Z5445,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2334,Z6128,Z2334,Z2334⟩,⟨Z3133,Z7092,Z3133,Z3133⟩⟩,⟨⟨(R u67 Z979 67),Z5110,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1656 96),Z5576,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6350,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,Z7326,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3879,Z7516,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1247 96),Z5271,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z5733,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2830 119),Z6624,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z519,Z4853,Z7630,Z519⟩,⟨Z1409,Z5375,Z1409,Z1409⟩,⟨(R Z2237 u99 99),Z5865,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6989,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z741,Z5011,Z741,Z741⟩,⟨(R u96 Z1557 96),Z5470,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z6234,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3165,Z7123,Z3165,Z3165⟩⟩,⟨⟨(R Z1036 u68 68),Z5142,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z5608,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2515 113),Z6398,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R Z7359 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z289,Z4752,Z7544,Z289⟩,⟨Z1311,Z5298,Z1311,Z1311⟩,⟨(R u112 Z2074 112),Z5758,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2869 119),Z6688,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z565,Z4875,Z7713,Z565⟩,⟨(R u96 Z1446 96),Z5396,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z6040,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3048,Z7024,Z3048,Z3048⟩⟩,⟨⟨Z777,Z5058,Z777,Z777⟩,⟨(R u32 Z1582 32),Z5505,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z6274,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3208,Z7151,Z3208,Z3208⟩⟩,⟨⟨(R u21 Z1101 21),Z5160,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1880,Z5646,Z1880,Z1880⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6424,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3595,Z7400,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4777,(R Z7578 u98 98),(R u67 Z332 67)⟩,⟨(R u74 Z1349 74),Z5321,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2141,Z5785,Z2141,Z2141⟩,⟨Z2942,Z6900,Z2942,Z2942⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z4930,(R Z7749 u98 98),(R (R Z643 u9 9) u141 141)⟩,⟨(R u21 Z1484 21),Z5418,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2311,Z6092,Z2311,Z2311⟩,⟨Z3092,Z7071,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5083,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1635 32),Z5539,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2432 112),(R Z6310 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3264,(R Z7297 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z1148,Z5189,Z1148,Z1148⟩,⟨Z1943,Z5670,Z1943,Z1943⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6510,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3713,Z7436,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3741,Z7443,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R Z1173 u55 55),Z5203,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1959,Z5685,Z1959,Z1959⟩,⟨Z2750,Z6526,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u69 69),Z4791,Z7585,(R Z350 u69 69)⟩,⟨Z1355,Z5333,Z1355,Z1355⟩,⟨(R Z2162 u10 10),Z5801,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2965,Z6926,Z2965,Z2965⟩⟩,⟨⟨Z660,Z4940,(R Z7758 u98 98),Z660⟩,⟨Z1499,Z5430,Z1499,Z1499⟩,⟨Z2317,Z6110,Z2317,Z2317⟩,⟨Z3104,Z7077,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5093,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5547,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z6324,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7309,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3859,(R Z7491 u98 98),(R u4 Z159 4)⟩,⟨(R u32 Z1219 32),Z5256,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z5713,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2786 u114 114),(R Z6564 u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 Z497 74),Z4829,Z7612,(R u74 Z497 74)⟩,⟨Z1390,Z5361,Z1390,Z1390⟩,⟨(R u35 Z2203 35),Z5842,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z2997 u114 114),(R Z6961 u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z706,Z4994,Z7818,Z706⟩,⟨(R u32 Z1530 32),Z5454,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,Z6141,Z2339,Z2339⟩,⟨Z3144,Z7099,Z3144,Z3144⟩⟩,⟨⟨Z996,Z5122,Z996,Z996⟩,⟨Z1730,Z5585,Z1730,Z1730⟩,⟨(R u112 Z2478 112),(R Z6362 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,Z7345,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z247,Z3884,(R Z7523 u98 98),Z247⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5276,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),Z5743,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2836 119),Z6648,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u67 Z543 67),Z4858,(R Z7692 u98 98),(R u67 Z543 67)⟩,⟨(R u32 Z1419 32),Z5381,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z5871,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3033,(R Z6995 u98 98),Z3033,Z3033⟩⟩,⟨⟨Z748,Z5017,Z748,Z748⟩,⟨Z1570,Z5480,Z1570,Z1570⟩,⟨(R u48 Z2363 48),Z6243,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3179,(R Z7130 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R Z1041 u68 68),Z5147,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u35 Z1826 35),Z5619,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6408,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3543,Z7374,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4758,Z7550,(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1330 u10 10),Z5304,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5770,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2892,Z6885,Z2892,Z2892⟩⟩,⟨⟨Z618,Z4897,Z7720,Z618⟩,⟨(R u96 Z1457 96),Z5403,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6050,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3054,Z7054,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5066,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1603 96),Z5516,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),Z6286,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3234,Z7157,Z3234,Z3234⟩⟩,⟨⟨Z1133,Z5171,Z1133,Z1133⟩,⟨Z1899,Z5656,Z1899,Z1899⟩,⟨Z2673,Z6432,Z2673,Z2673⟩,⟨Z3617,Z7409,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7448 u98 98),(R u1 Z41 1)⟩,⟨(R u119 Z1193 119),Z5213,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1971 u98 98),Z5692,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6538 u98 98),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u4 Z359 4),Z4797,(R Z7590 u98 98),(R u4 Z359 4)⟩,⟨Z1369,Z5338,Z1369,Z1369⟩,⟨(R u74 Z2169 74),Z5815,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6933,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4955,(R Z7766 u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨Z1508,Z5435,Z1508,Z1508⟩,⟨Z2327,Z6117,Z2327,Z2327⟩,⟨Z3115,Z7082,Z3115,Z3115⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5097,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1649 96),Z5564,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z6338,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3331,Z7314,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u132 132),Z3863,Z7496,(R (R u4 (R Z164 u3 3) 4) u132 132)⟩,⟨(R u96 Z1235 96),Z5263,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z5717,Z2018,Z2018⟩,⟨(R u119 Z2818 119),Z6604,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4838,Z7617,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1400,Z5365,Z1400,Z1400⟩,⟨Z2212,Z5853,Z2212,Z2212⟩,⟨Z3006,Z6966,Z3006,Z3006⟩⟩,⟨⟨Z724,Z5000,Z7835,Z724⟩,⟨(R u32 Z1534 32),Z5458,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,Z6148,Z2343,Z2343⟩,⟨Z3153,Z7104,Z3153,Z3153⟩⟩,⟨⟨Z1016,Z5132,Z1016,Z1016⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z5597,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),Z6378,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,Z7350,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z262,Z4735,(R Z7528 u98 98),Z262⟩,⟨Z1287,Z5287,Z1287,Z1287⟩,⟨(R u112 Z2061 112),Z5747,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,Z6666,Z2840,Z2840⟩⟩,⟨⟨(R u67 Z547 67),Z4863,Z7705,(R u67 Z547 67)⟩,⟨(R u32 Z1426 32),Z5385,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z5930,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3038,(R Z7000 u98 98),Z3038,Z3038⟩⟩,⟨⟨Z763,Z5030,Z763,Z763⟩,⟨(R u32 Z1575 32),Z5487,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z6253 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3189,(R Z7135 u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u21 Z1056 21),Z5152,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),Z5626,(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,⟨Z2645,Z6417,Z2645,Z2645⟩,⟨Z3569,Z7382,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z309,Z4762,Z7556,Z309⟩,⟨Z1338,Z5309,Z1338,Z1338⟩,⟨(R (R Z2131 u73 73) u97 97),Z5774,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),Z6890,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z626,Z4904,Z7731,Z626⟩,⟨(R u21 Z1475 21),Z5407,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3061,Z7061,Z3061,Z3061⟩⟩,⟨⟨Z883,Z5072,Z883,Z883⟩,⟨(R u96 Z1607 96),Z5529,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z6297,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3249,Z7166,Z3249,Z3249⟩⟩,⟨⟨Z1139,Z5179,Z1139,Z1139⟩,⟨(R (R Z1922 u69 69) u97 97),Z5660,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2677 u114 114),Z6446,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3675,Z7415,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3826,Z7461,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1203 32),Z5230,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5701,Z1977,Z1977⟩,⟨Z2774,(R Z6543 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z377,Z4807,(R Z7595 u98 98),Z377⟩,⟨Z1376,Z5347,Z1376,Z1376⟩,⟨(R Z2183 u98 98),Z5830,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2982,Z6951,Z2982,Z2982⟩⟩,⟨⟨(R Z692 u10 10),Z4979,Z7801,(R Z692 u10 10)⟩,⟨Z1515,Z5442,Z1515,Z1515⟩,⟨Z2331,Z6125,Z2331,Z2331⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7088,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u67 Z968 67),Z5107,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1653 96),Z5571,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),Z6346,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3339,(R Z7322 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3875,(R Z7512 u98 98),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1242 96),Z5267,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5727,Z2030,Z2030⟩,⟨(R u119 Z2822 119),Z6620,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4850,Z7622,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1405,Z5372,Z1405,Z1405⟩,⟨Z2228,Z5862,Z2228,Z2228⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6985,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z738,Z5008,Z7852,Z738⟩,⟨(R u96 Z1548 96),Z5466,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨Z3157,Z7120,Z3157,Z3157⟩⟩,⟨⟨Z1024,Z5138,Z1024,Z1024⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z5602,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2487 112),Z6384,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,(R Z7355 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4745,Z7540,(R Z272 u134 134)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5293,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z5751,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2865 u55 55),Z6680,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z557,Z4868,Z7710,Z557⟩,⟨(R u96 Z1440 96),Z5392,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6030,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3045,Z7014,Z3045,Z3045⟩⟩,⟨⟨Z773,Z5053,Z773,Z773⟩,⟨(R u32 Z1579 32),Z5498,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z6268,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3205,Z7147,Z3205,Z3205⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5157,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5637,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6421,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3589,Z7395,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z4773,Z7564,(R (R Z323 u3 3) u135 135)⟩,⟨(R u74 Z1343 74),Z5317,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2136,Z5778,Z2136,Z2136⟩,⟨(R u113 Z2936 113),Z6896,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z633,Z4926,(R Z7746 u98 98),Z633⟩,⟨(R u21 Z1481 21),Z5415,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2305,Z6080,Z2305,Z2305⟩,⟨Z3080,Z7067,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5080,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1628 32),Z5536,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),Z6306,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u119 Z3254 119),Z7293,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z1143 u85 85),Z5184,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1930,Z5667,Z1930,Z1930⟩,⟨(R u113 Z2712 113),Z6504,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3707,Z7420,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3830,Z7473,(R u4 Z154 4)⟩,⟨(R u32 Z1212 32),Z5250,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u35 Z1990 35),Z5707,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R Z2781 u114 114),(R Z6552 u98 98),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z401 u68 68),Z4817,Z7607,(R Z401 u68 68)⟩,⟨Z1383,Z5356,Z1383,Z1383⟩,⟨Z2193,Z5837,Z2193,Z2193⟩,⟨Z2991,Z6956,Z2991,Z2991⟩⟩,⟨⟨(R Z697 u10 10),Z4984,Z7811,(R Z697 u10 10)⟩,⟨(R u32 Z1520 32),Z5446,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2335,(R Z6130 u98 98),Z2335,Z2335⟩,⟨Z3137,Z7093,Z3137,Z3137⟩⟩,⟨⟨(R Z984 u81 81),Z5113,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1657 96),Z5578,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6351,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,Z7327,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,Z7517,(R u1 Z207 1)⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z5737,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2831 119),Z6628,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z522,Z4854,Z7632,Z522⟩,⟨Z1411,Z5376,Z1411,Z1411⟩,⟨Z2238,Z5866,Z2238,Z2238⟩,⟨Z3026,Z6990,Z3026,Z3026⟩⟩,⟨⟨Z742,Z5013,Z742,Z742⟩,⟨(R u96 Z1558 96),Z5472,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z6236,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3167,Z7125,Z3167,Z3167⟩⟩,⟨⟨Z1037,Z5143,Z1037,Z1037⟩,⟨Z1818,Z5611,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6400,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3465,(R Z7360 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z293,Z4753,Z7545,Z293⟩,⟨Z1314,Z5299,Z1314,Z1314⟩,⟨(R u112 Z2076 112),Z5759,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2870 119),Z6701,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z588 u10 10),Z4877,Z7715,(R Z588 u10 10)⟩,⟨(R u96 Z1450 96),Z5397,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z6042,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3049,Z7025,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5061,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z5506,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z6276,Z2401,Z2401⟩,⟨Z3210,Z7152,Z3210,Z3210⟩⟩,⟨⟨(R u21 Z1102 21),Z5164,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1886,Z5649,Z1886,Z1886⟩,⟨Z2659,Z6425,Z2659,Z2659⟩,⟨Z3596,(R Z7401 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4778,Z7580,(R u67 Z333 67)⟩,⟨(R u74 Z1350 74),Z5322,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2144,Z5786,Z2144,Z2144⟩,⟨Z2946,Z6921,Z2946,Z2946⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z4931,(R Z7751 u98 98),(R (R Z644 u9 9) u141 141)⟩,⟨Z1485,Z5420,Z1485,Z1485⟩,⟨Z2312,Z6098,Z2312,Z2312⟩,⟨Z3099,(R Z7072 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z920,Z5086,Z920,Z920⟩,⟨(R u32 Z1636 32),Z5540,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),(R Z6312 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7299,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1149 21),Z5191,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1948,Z5671,Z1948,Z1948⟩,⟨(R u113 Z2724 113),Z6512,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3716,Z7437,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R Z7445 u98 98),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u119 Z1181 119),Z5205,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1960,Z5686,Z1960,Z1960⟩,⟨Z2754,Z6528,Z2754,Z2754⟩⟩,⟨⟨Z353,Z4793,Z7586,Z353⟩,⟨Z1360,Z5335,Z1360,Z1360⟩,⟨Z2165,Z5807,Z2165,Z2165⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6930,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4946,(R Z7760 u98 98),(R (R Z665 u69 69) u73 73)⟩,⟨Z1502,Z5432,Z1502,Z1502⟩,⟨Z2318,Z6112,Z2318,Z2318⟩,⟨Z3105,Z7079,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5094,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5548,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z6326,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7310 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3860,Z7493,(R u4 Z160 4)⟩,⟨(R u32 Z1221 32),Z5257,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z5714,Z2007,Z2007⟩,⟨(R u119 Z2815 119),(R Z6566 u98 98),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4830,Z7613,(R u74 Z498 74)⟩,⟨Z1395,Z5362,Z1395,Z1395⟩,⟨(R u35 Z2204 35),Z5849,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R Z2998 u114 114),Z6963,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z714 74),Z4995,Z7821,(R u74 Z714 74)⟩,⟨(R u32 Z1531 32),Z5455,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z6142,Z2340,Z2340⟩,⟨Z3147,Z7100,Z3147,Z3147⟩⟩,⟨⟨(R u4 Z999 4),Z5126,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5586,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2479 112),Z6370,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,Z7346,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z257,Z3885,(R Z7524 u98 98),Z257⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5280,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),Z5744,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2837 119),Z6652,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z544,Z4860,(R Z7694 u98 98),Z544⟩,⟨(R u32 Z1420 32),Z5382,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z5872,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3034,(R Z6996 u98 98),Z3034,Z3034⟩⟩,⟨⟨Z749,Z5019,Z749,Z749⟩,⟨Z1572,Z5481,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z6244,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3181,(R Z7131 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1044 21),Z5149,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u35 (R u4 Z1828 4) 35),Z5620,(R u35 (R u4 Z1828 4) 35),(R u35 (R u4 Z1828 4) 35)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6409 u98 98),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3563,Z7376,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4759,Z7551,(R Z299 u66 66)⟩,⟨(R Z1333 u10 10),Z5305,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5771,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2921 113),Z6886,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z620,Z4900,Z7724,Z620⟩,⟨(R u96 Z1458 96),Z5404,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z6058,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3055,Z7057,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5067,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),Z5520,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),Z6288,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3235 u55 55),Z7161,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1134,Z5172,Z1134,Z1134⟩,⟨Z1905,Z5657,Z1905,Z1905⟩,⟨Z2674,Z6440,Z2674,Z2674⟩,⟨Z3618,Z7410,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7450 u98 98),(R u1 Z42 1)⟩,⟨(R u119 Z1194 119),Z5217,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1972 u98 98),Z5693,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6540 u98 98),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u4 Z360 4),Z4799,(R Z7591 u98 98),(R u4 Z360 4)⟩,⟨Z1373,Z5339,Z1373,Z1373⟩,⟨(R u74 Z2172 74),Z5816,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2973,(R Z6936 u98 98),Z2973,Z2973⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4959,(R Z7767 u98 98),(R (R Z670 u69 69) u73 73)⟩,⟨Z1511,Z5436,Z1511,Z1511⟩,⟨Z2328,Z6118,Z2328,Z2328⟩,⟨Z3121,Z7084,Z3121,Z3121⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5101,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1650 96),Z5565,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),Z6340,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3333,Z7318,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u132 132),Z3864,Z7498,(R (R u4 (R Z165 u3 3) 4) u132 132)⟩,⟨(R u96 Z1236 96),Z5264,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2019 119),Z5719,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2819 119),Z6606,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4843,Z7618,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨Z2218,Z5857,Z2218,Z2218⟩,⟨Z3009,Z6969,Z3009,Z3009⟩⟩,⟨⟨Z735,Z5001,Z7840,Z735⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z6152,Z2344,Z2344⟩,⟨Z3154,Z7105,Z3154,Z3154⟩⟩,⟨⟨Z1017,Z5133,Z1017,Z1017⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z5598,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2483 112),Z6380,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3455,Z7351,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z263,Z4740,(R Z7529 u98 98),Z263⟩,⟨(R (R Z1301 u73 73) u81 81),Z5290,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z5748,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2853,Z6668,Z2853,Z2853⟩⟩,⟨⟨Z548,Z4864,Z7706,Z548⟩,⟨(R u32 Z1430 32),Z5389,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z5934,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3041,Z7009,Z3041,Z3041⟩⟩,⟨⟨Z764,Z5036,Z764,Z764⟩,⟨(R u32 Z1576 32),Z5488,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z6254 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3191,(R Z7136 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5153,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),Z5627,(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,⟨Z2646,Z6418,Z2646,Z2646⟩,⟨Z3572,Z7386,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z310,Z4763,Z7558,Z310⟩,⟨(R u74 Z1339 74),Z5311,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5775,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R Z6891 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z627,Z4909,(R Z7741 u98 98),Z627⟩,⟨Z1476,Z5411,Z1476,Z1476⟩,⟨Z2300,Z6074,Z2300,Z2300⟩,⟨Z3075,Z7062,Z3075,Z3075⟩⟩,⟨⟨Z894,Z5073,Z894,Z894⟩,⟨(R u96 Z1608 96),Z5530,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z6298,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3250,Z7170,Z3250,Z3250⟩⟩,⟨⟨Z1140,Z5181,Z1140,Z1140⟩,⟨(R (R Z1923 u69 69) u97 97),Z5662,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2678 u114 114),Z6448,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3680,Z7416,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3827,Z7462,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1206 32),Z5242,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u35 Z1978 35),Z5702,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2775,(R Z6546 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z382,Z4808,(R Z7596 u98 98),Z382⟩,⟨Z1378,Z5351,Z1378,Z1378⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨Z2984,Z6952,Z2984,Z2984⟩⟩,⟨⟨(R Z693 u10 10),Z4980,Z7802,(R Z693 u10 10)⟩,⟨(R Z1516 u85 85),Z5443,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2332,Z6126,Z2332,Z2332⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7089,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u67 Z970 67),Z5108,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1654 96),Z5574,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z6348,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3341,Z7324,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3877,Z7514,(R u1 Z201 1)⟩,⟨(R u96 Z1244 96),Z5269,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z5731,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2823 119),Z6621,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z512,Z4851,Z7624,Z512⟩,⟨Z1407,Z5373,Z1407,Z1407⟩,⟨Z2231,Z5863,Z2231,Z2231⟩,⟨(R (R Z3022 u57 57) u187 187),Z6986,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z739,Z5009,Z739,Z739⟩,⟨(R u96 Z1549 96),Z5467,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),Z6164,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3158,Z7121,Z3158,Z3158⟩⟩,⟨⟨Z1028,Z5139,Z1028,Z1028⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z5603,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7356 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z287,Z4749,Z7541,Z287⟩,⟨(R (R Z1306 u73 73) u81 81),Z5294,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z5752,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,Z6684,Z2866,Z2866⟩⟩,⟨⟨(R u67 Z558 67),Z4870,Z7711,(R u67 Z558 67)⟩,⟨(R u96 Z1444 96),Z5393,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z6032,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3046,Z7015,Z3046,Z3046⟩⟩,⟨⟨Z774,Z5055,Z774,Z774⟩,⟨(R u32 Z1580 32),Z5499,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6270,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3206,Z7149,Z3206,Z3206⟩⟩,⟨⟨Z1095,Z5158,Z1095,Z1095⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6422,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3591,Z7396,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z4774,Z7565,(R (R Z326 u3 3) u135 135)⟩,⟨(R u74 Z1347 74),Z5318,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2138,Z5780,Z2138,Z2138⟩,⟨(R u113 Z2937 113),Z6898,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z634,Z4927,(R Z7747 u98 98),Z634⟩,⟨Z1482,Z5416,Z1482,Z1482⟩,⟨Z2306,Z6081,Z2306,Z2306⟩,⟨Z3081,Z7068,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5081,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1629 32),Z5537,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z6308,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u119 Z3255 119),Z7294,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z1145 u85 85),Z5185,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1931,Z5668,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z6506,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,Z7422,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z3831,Z7477,(R u4 Z156 4)⟩,⟨(R u32 Z1215 32),Z5251,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1992,Z5708,Z1992,Z1992⟩,⟨(R Z2782 u114 114),(R Z6558 u98 98),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z403,Z4818,Z7609,Z403⟩,⟨Z1385,Z5357,Z1385,Z1385⟩,⟨(R u35 Z2200 35),Z5839,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R Z2993 u114 114),Z6957,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z702 74),Z4985,Z7815,(R u74 Z702 74)⟩,⟨(R u32 Z1521 32),Z5447,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2336,(R Z6132 u98 98),Z2336,Z2336⟩,⟨Z3138,Z7094,Z3138,Z3138⟩⟩,⟨⟨Z989,Z5114,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5580,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6357,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,Z7329,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3881,Z7519,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1255,Z5273,Z1255,Z1255⟩,⟨(R u48 Z2041 48),Z5738,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2832 119),Z6632,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z531,Z4855,(R Z7689 u98 98),Z531⟩,⟨Z1413,Z5377,Z1413,Z1413⟩,⟨(R Z2240 u99 99),Z5867,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3030,Z6991,Z3030,Z3030⟩⟩,⟨⟨Z743,Z5014,Z743,Z743⟩,⟨(R u96 Z1559 96),Z5473,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z6238,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3168,Z7126,Z3168,Z3168⟩⟩,⟨⟨(R Z1038 u68 68),Z5144,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u35 Z1821 35),Z5616,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6405,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3467,(R Z7361 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4754,Z7546,(R (R Z294 u66 66) u69 69)⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨(R u119 Z2872 119),Z6704,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 Z594 74),Z4878,Z7716,(R u74 Z594 74)⟩,⟨(R u96 Z1451 96),Z5398,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z6044,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3050,Z7026,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5062,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z5507,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6282,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3211,Z7153,Z3211,Z3211⟩⟩,⟨⟨(R u21 Z1104 21),Z5166,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z5651,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨Z2664,Z6426,Z2664,Z2664⟩,⟨Z3614,Z7403,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4779,Z7581,(R u67 Z343 67)⟩,⟨Z1351,Z5326,Z1351,Z1351⟩,⟨Z2150,Z5787,Z2150,Z2150⟩,⟨Z2958,(R Z6922 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z647,Z4932,(R Z7752 u98 98),Z647⟩,⟨(R u21 Z1486 21),Z5422,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2313,Z6100,Z2313,Z2313⟩,⟨Z3100,Z7074,Z3100,Z3100⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5087,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),Z5541,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6318,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7301,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1151 21),Z5192,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1953,Z5679,Z1953,Z1953⟩,⟨Z2734,Z6516,Z2734,Z2734⟩,⟨Z3719,Z7438,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3759,(R Z7446 u98 98),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u119 Z1184 119),Z5206,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1966,Z5687,Z1966,Z1966⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6530,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u4 Z354 4),Z4794,Z7587,(R u4 Z354 4)⟩,⟨Z1362,Z5336,Z1362,Z1362⟩,⟨(R u74 Z2166 74),Z5813,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6931,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4951,(R Z7761 u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨Z1504,Z5433,Z1504,Z1504⟩,⟨Z2319,Z6114,Z2319,Z2319⟩,⟨Z3108,Z7080,Z3108,Z3108⟩⟩,⟨⟨Z936,Z5095,Z936,Z936⟩,⟨(R u96 Z1647 96),Z5550,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z6328,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7312,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3861,Z7494,(R u4 Z161 4)⟩,⟨(R u96 Z1229 96),Z5260,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2013 119),Z5715,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2816 119),(R Z6568 u98 98),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R u74 Z501 74),Z4833,Z7615,(R u74 Z501 74)⟩,⟨Z1397,Z5363,Z1397,Z1397⟩,⟨Z2205,Z5851,Z2205,Z2205⟩,⟨Z2999,Z6964,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z715 74),Z4996,Z7825,(R u74 Z715 74)⟩,⟨(R u32 Z1532 32),Z5456,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,Z6144,Z2341,Z2341⟩,⟨Z3151,Z7101,Z3151,Z3151⟩⟩,⟨⟨Z1002,Z5127,Z1002,Z1002⟩,⟨(R (R Z1734 u33 33) u162 162),Z5587,(R (R Z1734 u33 33) u162 162),(R (R Z1734 u33 33) u162 162)⟩,⟨(R u112 Z2480 112),Z6372,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3451,Z7347,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z258,Z3886,(R Z7525 u98 98),Z258⟩,⟨Z1281,Z5284,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z5745,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2838 119),Z6656,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨Z545,Z4861,(R Z7695 u98 98),Z545⟩,⟨(R u32 Z1424 32),Z5383,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),Z5879,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3035,(R Z6998 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z761,Z5020,Z761,Z761⟩,⟨(R u32 Z1573 32),Z5482,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z6250,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3182,(R Z7132 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u21 Z1045 21),Z5150,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u4 Z1834 4),Z5624,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2616 113),(R Z6410 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3564,Z7377,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z300,Z4760,Z7554,Z300⟩,⟨Z1335,Z5306,Z1335,Z1335⟩,⟨Z2110,Z5772,Z2110,Z2110⟩,⟨(R u113 Z2924 113),Z6887,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z621,Z4902,Z7725,Z621⟩,⟨Z1466,Z5405,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R Z6062 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3056,(R Z7058 u98 98),Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5068,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),Z5525,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z6290,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3236 u55 55),Z7164,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1137,Z5173,Z1137,Z1137⟩,⟨(R (R Z1919 u69 69) u97 97),Z5658,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2675 u114 114),Z6442,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3619,Z7412,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7451 u98 98),(R u1 Z45 1)⟩,⟨(R Z1195 u85 85),Z5224,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1974,Z5696,Z1974,Z1974⟩,⟨Z2762,(R Z6541 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u4 Z366 4),Z4802,(R Z7592 u98 98),(R u4 Z366 4)⟩,⟨Z1374,Z5342,Z1374,Z1374⟩,⟨(R u74 Z2178 74),Z5826,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2975,Z6946,Z2975,Z2975⟩⟩,⟨⟨Z671,Z4960,(R Z7768 u98 98),Z671⟩,⟨(R Z1513 u85 85),Z5437,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2329,Z6119,Z2329,Z2329⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7085 u98 98),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5104,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1651 96),Z5566,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2464 48),Z6342,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3335,Z7319,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3873,Z7499,(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z5265,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2023 119),Z5720,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2820 119),Z6608,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4848,Z7620,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1402,Z5369,Z1402,Z1402⟩,⟨Z2219,Z5859,Z2219,Z2219⟩,⟨Z3018,(R Z6982 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z736,Z5006,Z7846,Z736⟩,⟨(R u96 Z1546 96),Z5463,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,Z6160,Z2345,Z2345⟩,⟨Z3155,Z7106,Z3155,Z3155⟩⟩,⟨⟨Z1019,Z5136,Z1019,Z1019⟩,⟨(R u35 Z1770 35),Z5599,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2484 112),Z6381,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,Z7352,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z267,Z4741,(R Z7530 u98 98),Z267⟩,⟨(R Z1302 u81 81),Z5291,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2065 112),Z5749,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2856,Z6670,Z2856,Z2856⟩⟩,⟨⟨(R u67 Z555 67),Z4865,Z7707,(R u67 Z555 67)⟩,⟨(R u32 Z1431 32),Z5390,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z5942,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3043,Z7011,Z3043,Z3043⟩⟩,⟨⟨Z765,Z5049,Z765,Z765⟩,⟨(R u32 Z1577 32),Z5489,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z6262,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3193,Z7145,Z3193,Z3193⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5155,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),Z5631,(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,⟨Z2647,Z6419,Z2647,Z2647⟩,⟨Z3575,Z7387,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z320,Z4767,Z7559,Z320⟩,⟨(R u74 Z1341 74),Z5312,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5776,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),Z6893,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z628,Z4910,(R Z7742 u98 98),Z628⟩,⟨(R u21 Z1477 21),Z5413,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2301,Z6076,Z2301,Z2301⟩,⟨Z3077,Z7065,Z3077,Z3077⟩⟩,⟨⟨Z897,Z5078,Z897,Z897⟩,⟨Z1624,Z5531,Z1624,Z1624⟩,⟨(R u48 Z2411 48),Z6299,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u119 Z3251 119),Z7171,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1141,Z5182,Z1141,Z1141⟩,⟨Z1924,Z5665,Z1924,Z1924⟩,⟨(R Z2680 u114 114),(R Z6494 u98 98),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3684,Z7417,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z3828,Z7465,(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u32 Z1209 32),Z5247,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1981,Z5704,Z1981,Z1981⟩,⟨Z2776,(R Z6548 u98 98),Z2776,Z2776⟩⟩,⟨⟨Z383,Z4812,Z7605,Z383⟩,⟨Z1380,Z5352,Z1380,Z1380⟩,⟨(R u35 Z2191 35),Z5834,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2985,Z6953,Z2985,Z2985⟩⟩,⟨⟨(R Z694 u10 10),Z4981,Z7803,(R Z694 u10 10)⟩,⟨(R Z1517 u85 85),Z5444,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2333,Z6127,Z2333,Z2333⟩,⟨Z3132,Z7090,Z3132,Z3132⟩⟩,⟨⟨(R u67 Z972 67),Z5109,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u96 Z1655 96),Z5575,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6349,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,Z7325,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3878,Z7515,(R u1 Z205 1)⟩,⟨(R u96 Z1245 96),Z5270,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z5732,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2828 119),Z6623,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z518,Z4852,Z7625,Z518⟩,⟨Z1408,Z5374,Z1408,Z1408⟩,⟨(R Z2236 u99 99),Z5864,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6987,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z740,Z5010,Z740,Z740⟩,⟨(R u96 Z1556 96),Z5468,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),Z6168,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3163,Z7122,Z3163,Z3163⟩⟩,⟨⟨Z1030,Z5140,Z1030,Z1030⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z5607,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2512 113),Z6393,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7357 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z288,Z4751,Z7543,Z288⟩,⟨Z1307,Z5296,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5757,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2867 119),Z6686,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R Z561 u73 73),Z4871,Z7712,(R Z561 u73 73)⟩,⟨(R u96 Z1445 96),Z5395,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z6038,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3047,Z7019,Z3047,Z3047⟩⟩,⟨⟨Z775,Z5056,Z775,Z775⟩,⟨(R u32 Z1581 32),Z5502,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6272,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3207,Z7150,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1099 21),Z5159,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1873,Z5642,Z1873,Z1873⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6423,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3593,Z7398,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4775,Z7566,(R u67 Z331 67)⟩,⟨Z1348,Z5319,Z1348,Z1348⟩,⟨Z2139,Z5784,Z2139,Z2139⟩,⟨(R u113 Z2939 113),Z6899,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z638,Z4929,(R Z7748 u98 98),Z638⟩,⟨(R u21 Z1483 21),Z5417,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2309,Z6084,Z2309,Z2309⟩,⟨Z3087,Z7069,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5082,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1631 32),Z5538,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),(R Z6309 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3260,Z7296,Z3260,Z3260⟩⟩,⟨⟨Z1147,Z5186,Z1147,Z1147⟩,⟨Z1934,Z5669,Z1934,Z1934⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6508,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3710,(R Z7434 u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z3832,Z7482,(R u4 Z157 4)⟩,⟨(R u32 Z1216 32),Z5252,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u35 Z1995 35),Z5711,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R Z2783 u114 114),(R Z6560 u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z404 u68 68),Z4820,Z7610,(R Z404 u68 68)⟩,⟨Z1388,Z5359,Z1388,Z1388⟩,⟨Z2201,Z5840,Z2201,Z2201⟩,⟨(R Z2994 u114 114),Z6958,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z703 74),Z4990,Z7816,(R u74 Z703 74)⟩,⟨(R u32 Z1522 32),Z5449,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2337,Z6138,Z2337,Z2337⟩,⟨Z3141,Z7096,Z3141,Z3141⟩⟩,⟨⟨(R u4 Z992 4),Z5118,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1723,Z5581,Z1723,Z1723⟩,⟨(R u112 Z2476 112),Z6359,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,Z7330,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3882,Z7520,(R u1 Z212 1)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5274,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2044 48),Z5739,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2834 119),Z6636,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4856,(R Z7690 u98 98),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1414 32),Z5378,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,Z5869,Z2242,Z2242⟩,⟨Z3031,(R Z6993 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z746,Z5015,Z746,Z746⟩,⟨(R u96 Z1560 96),Z5474,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z6241,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3175,Z7127,Z3175,Z3175⟩⟩,⟨⟨(R Z1039 u68 68),Z5145,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u35 (R u4 Z1822 4) 35),Z5617,(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z7370,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4755,Z7547,(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1328 u10 10),Z5302,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2084,Z5764,Z2084,Z2084⟩,⟨(R u119 Z2873 119),Z6708,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u74 Z595 74),Z4883,Z7717,(R u74 Z595 74)⟩,⟨(R u96 Z1452 96),Z5401,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z6045,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3051,Z7035,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5064,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1601 96),Z5508,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),Z6284,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3224,Z7155,Z3224,Z3224⟩⟩,⟨⟨(R u21 Z1105 21),Z5167,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z5653,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨Z2671,Z6427,Z2671,Z2671⟩,⟨Z3615,Z7405,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4789,Z7582,(R u67 Z344 67)⟩,⟨(R u74 Z1352 74),Z5330,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2158 u10 10),Z5788,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2959,Z6924,Z2959,Z2959⟩⟩,⟨⟨Z648,Z4935,(R Z7753 u98 98),Z648⟩,⟨Z1489,Z5423,Z1489,Z1489⟩,⟨Z2314,Z6106,Z2314,Z2314⟩,⟨Z3101,Z7075,Z3101,Z3101⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5089,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5543,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6320,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7306,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1159 21),Z5198,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1954,Z5680,Z1954,Z1954⟩,⟨Z2748,Z6524,Z2748,Z2748⟩,⟨Z3733,Z7439,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32381 ok32381)
