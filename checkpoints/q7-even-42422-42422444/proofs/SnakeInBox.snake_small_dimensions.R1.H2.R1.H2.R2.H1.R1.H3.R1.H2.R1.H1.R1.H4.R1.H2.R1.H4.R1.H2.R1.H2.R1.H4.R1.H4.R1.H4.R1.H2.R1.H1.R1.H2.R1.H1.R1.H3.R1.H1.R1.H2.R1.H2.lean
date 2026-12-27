import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s25262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715317487938654404632) (lf 57349) (lf 57349)) (node (lf 3288703017) (lf 8707809035685718540300) (lf 3288703017) (lf 3288703017)) (node (lf 8120901717) (lf 9224470999834437779482) (lf 8120901717) (lf 8120901717)) (lf 3309867)) (node (node (lf 13624270987) (lf 1125984577896005658) (lf 13624270987) (lf 13624270987)) (node (lf 12416524441) (lf 9224254820455253835790) (lf 12416524441) (lf 12416524441)) (node (lf 15906676933) (lf 1107994367903711270) (lf 15906676933) (lf 15906676933)) (lf 3178861)) (node (node (lf 100615985504407) (lf 9076536749378697986056) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548473) (lf 13288128562) (lf 1548473) (lf 1548473)) (node (lf 139104933028021) (lf 9224317900536851087428) (lf 139104933028021) (lf 139104933028021)) (lf 981874339165716504)) (node (node (lf 8412526037914533249156) (lf 9396142092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871749) (lf 7305793441184017317910) (lf 130305886871749) (lf 130305886871749)) (lf 17114808510) (lf 900818892459933748))) (node (node (node (lf 4630585349) (lf 7895918118056491204636) (lf 4630585349) (lf 4630585349)) (node (lf 168229171789875) (lf 129751902421006) (lf 168229171789875) (lf 168229171789875)) (node (lf 12765696389844702937114) (lf 1062939679261081636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3408193)) (node (node (lf 7526974222789667537028) (lf 630578717978099720) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104466222637210) (lf 1098956382189502478) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711753897) (lf 134148204118054) (lf 16711753897) (lf 16711753897)) (lf 3449251)) (node (node (lf 32437673615371) (lf 1062924286098292744) (lf 32437673615371) (lf 32437673615371)) (node (lf 1459212463857246212) (lf 111063962566726) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1144050661371822294) (lf 1062958371093446726) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 963877533110681628)) (node (node (lf 22542605918217) (lf 8707556834106585333772) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893189830) (lf 9076861016248450646038) (lf 13893189830) (lf 13893189830)) (lf 3449251) (lf 1135014320695902262))) (node (node (node (lf 4764852231) (lf 9297978755151535980574) (lf 4764852231) (lf 4764852231)) (node (lf 31339772796967) (lf 7305604285601620901902) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745101) (lf 909817292064899108) (lf 1745101) (lf 1745101)) (lf 3162443)) (node (node (lf 113811198713999) (lf 639585921259388936) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107373) (lf 10335076378) (lf 12685107373) (lf 12685107373)) (node (lf 139104396091565) (lf 108859033698354) (lf 139104396091565) (lf 139104396091565)) (lf 3383707)) (node (node (lf 10478020867438799962124) (lf 909801898902110216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117661570228418) (lf 135254024044626) (lf 117661570228418) (lf 117661570228418)) (node (lf 68727731871803) (lf 9076897073632771997770) (lf 68727731871803) (lf 68727731871803)) (lf 981874339568369694)) (node (node (lf 3288703013) (lf 945832893064986636) (lf 3288703013) (lf 3288703013)) (node (lf 185823505596499) (lf 84669777625114) (lf 185823505596499) (lf 185823505596499)) (lf 3326231) (lf 963880284506996808))) (node (node (node (lf 900812294652502148) (lf 7896044232040197341236) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1515577) (lf 1098956382188912654) (lf 1515577) (lf 1515577)) (node (lf 729169) (lf 115454224252966) (lf 729169) (lf 729169)) (lf 3359063)) (node (node (lf 96766755176584) (lf 137448081276936) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341855) (lf 129753378816036) (lf 8523341855) (lf 8523341855)) (node (lf 16175169712) (lf 135247849963570) (lf 16175169712) (lf 16175169712)) (lf 954852740864573456)) (node (node (lf 87421510402190) (lf 7453124193896525578252) (lf 87421510402190) (lf 87421510402190)) (node (lf 120410416439435) (lf 738672805616582678) (lf 120410416439435) (lf 120410416439435)) (lf 14020102025499227553852) (lf 954857689941966892)) (node (node (lf 1062952877763625100) (lf 7453367388276404027404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232641470487) (lf 9224254827052323602458) (lf 52232641470487) (lf 52232641470487)) (lf 3522845) (lf 1117009266760155220)))) (node (node (node (node (lf 1204357) (lf 7379409281792660979736) (lf 1204357) (lf 1204357)) (node (lf 7583703057) (lf 9224434963340837355532) (lf 7583703057) (lf 7583703057)) (node (lf 8120901657) (lf 891802890870767652) (lf 8120901657) (lf 8120901657)) (lf 3162419)) (node (node (lf 42333143965709) (lf 108860308766758) (lf 42333143965709) (lf 42333143965709)) (node (lf 33539064487963) (lf 891790798927478798) (lf 33539064487963) (lf 33539064487963)) (node (lf 15369543845) (lf 111058056986662) (lf 15369543845) (lf 15369543845)) (lf 3285391)) (node (node (lf 10330428900450345598984) (lf 891787497707978760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1614019) (lf 901170) (lf 1614019) (lf 1614019)) (node (lf 9150688575524852891828) (lf 1107993268392411204) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 734173611149213724)) (node (node (lf 3154452519) (lf 675616913275142156) (lf 3154452519) (lf 3154452519)) (node (lf 130305886871693) (lf 9076680872263355498518) (lf 130305886871693) (lf 130305886871693)) (lf 1056889) (lf 963869287243235380))) (node (node (node (lf 9463472261) (lf 8043591149838238384156) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864371) (lf 137448483930126) (lf 64325255864371) (lf 64325255864371)) (node (lf 16846119115) (lf 7748515306650433257508) (lf 16846119115) (lf 16846119115)) (lf 3522881)) (node (node (lf 7527046286980976582788) (lf 630578722004631560) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1548349) (lf 10066640918) (lf 1548349) (lf 1548349)) (node (lf 136354744303784) (lf 1126034055449444390) (lf 136354744303784) (lf 136354744303784)) (lf 3244411)) (node (node (lf 10404224882845128286218) (lf 7305793433487435923464) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8412634141899923931268) (lf 134153707094086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13872528070710259515448) (lf 1098987168515080262) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1134996726765027356)) (node (node (lf 11879653541) (lf 738667308058443788) (lf 11879653541) (lf 11879653541)) (node (lf 5436465225) (lf 738675003834531866) (lf 5436465225) (lf 5436465225)) (lf 3178761) (lf 927848738104918074))) (node (node (node (lf 1122313) (lf 9371783745845017919518) (lf 1122313) (lf 1122313)) (node (lf 65425170161715) (lf 738668407570071566) (lf 65425170161715) (lf 65425170161715)) (node (lf 1679517) (lf 8707809048879858073636) (lf 1679517) (lf 1679517)) (lf 3293515)) (node (node (lf 927837190414786698) (lf 84671522357256) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091061) (lf 111061009776666) (lf 16980091061) (lf 16980091061)) (node (lf 8855504637150434525356) (lf 1062960569982206002) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878285499884830736)) (node (node (lf 12684861581) (lf 9224317867551502254088) (lf 12684861581) (lf 12684861581)) (node (lf 13490512069) (lf 137454792163436) (lf 13490512069) (lf 13490512069)) (node (lf 1702429936633724986) (lf 9224435001823744327762) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 810740302842593320)) (node (node (lf 59926403915789) (lf 1107962482066243596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 909811792090644506) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3473689) (lf 954875282128011340))) (node (node (node (lf 106507) (lf 7527172402059630149686) (lf 106507) (lf 106507)) (node (lf 3825639449) (lf 891790796242960398) (lf 3825639449) (lf 3825639449)) (node (lf 1990885) (lf 137447141163046) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 115459056910483) (lf 7305586267904576503816) (lf 115459056910483) (lf 115459056910483)) (node (lf 17114325179) (lf 137449960325156) (lf 17114325179) (lf 17114325179)) (node (lf 16846348531) (lf 7748524331441874059332) (lf 16846348531) (lf 16846348531)) (lf 1116982327450206224)) (node (node (lf 270367) (lf 9002650696090946486284) (lf 270367) (lf 270367)) (node (lf 8634058123378647646346) (lf 9224110709665224228886) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980599021) (lf 1135001675037114412)) (node (node (lf 3154436111) (lf 9002893890470824935436) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215052822) (lf 9224263834251578359834) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227941) (lf 1135024766928781398)))) (node (node (node (node (lf 1335435) (lf 6862972505321892069400) (lf 1335435) (lf 1335435)) (node (lf 11879686313) (lf 84671925010446) (lf 11879686313) (lf 11879686313)) (node (lf 67626341195859) (lf 90167335764004) (lf 67626341195859) (lf 67626341195859)) (lf 3309875)) (node (node (lf 81000834017453136196747268) (lf 137447141163041) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8254906427) (lf 8707773007988211138574) (lf 8254906427) (lf 8254906427)) (node (lf 974919) (lf 1062964968028782630) (lf 974919) (lf 974919)) (lf 3482023)) (node (node (lf 10268885128) (lf 74774172975112) (lf 10268885128) (lf 10268885128)) (node (lf 1613893) (lf 108864805060676) (lf 1613893) (lf 1613893)) (node (lf 8523800663) (lf 7748542346939895201862) (lf 8523800663) (lf 8523800663)) (lf 810737553593761820)) (node (node (lf 30239724199943) (lf 9224047653772882788364) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906480269) (lf 9002902903167637831702) (lf 15906480269) (lf 15906480269)) (lf 3227907) (lf 1135006073083625524))) (node (node (node (lf 13221601413) (lf 9371927859933582409756) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950966136868) (lf 7231799294908138962958) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410684874907) (lf 7453376408669798318116) (lf 120410684874907) (lf 120410684874907)) (lf 3227973)) (node (node (lf 43433863553039) (lf 5682236760618164142088) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107771) (lf 111060741341206) (lf 8389107771) (lf 8389107771)) (node (lf 137454793089226) (lf 945863679390810162) (lf 137454793089226) (lf 137454793089226)) (lf 3375485)) (node (node (lf 87421711769747) (lf 9076680864566774104072) (lf 87421711769747) (lf 87421711769747)) (node (lf 5839069255) (lf 129755928952906) (lf 5839069255) (lf 5839069255)) (node (lf 16712130805) (lf 8707809069770579001418) (lf 16712130805) (lf 16712130805)) (lf 783715955963707422)) (node (node (lf 828759099802157192) (lf 7748371178268217606156) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436448785) (lf 8707601877799440515098) (lf 5436448785) (lf 5436448785)) (lf 3211535) (lf 981886984287633466))) (node (node (node (lf 40134926082057) (lf 7527109346167288709164) (lf 40134926082057) (lf 40134926082057)) (node (lf 65425170161703) (lf 9076536752677232869390) (lf 65425170161703) (lf 65425170161703)) (node (lf 8523604059) (lf 1062939679395774500) (lf 8523604059) (lf 8523604059)) (lf 3490125)) (node (node (lf 82208726765350394861289480) (lf 107761266884616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341815) (lf 134150754304026) (lf 4228341815) (lf 4228341815)) (node (lf 62129856700463) (lf 1062964968028782642) (lf 62129856700463) (lf 62129856700463)) (lf 756694357259911184)) (node (node (lf 34636696870935) (lf 1125974681821495304) (lf 34636696870935) (lf 34636696870935)) (node (lf 110514207752328) (lf 135256305746036) (lf 110514207752328) (lf 110514207752328)) (node (lf 9372081034555501134042) (lf 9224480037820018114642) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 981877088682983464)) (node (node (lf 103915460010125) (lf 909804095509250060) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135158341) (lf 1098962979258777626) (lf 64327135158341) (lf 64327135158341)) (lf 3277083) (lf 1117004868713644108))) (node (node (node (lf 5033287691) (lf 74775448633352) (lf 5033287691) (lf 5033287691)) (node (lf 8120639513) (lf 78072707956750) (lf 8120639513) (lf 8120639513)) (node (lf 1925283) (lf 107759522054182) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 47832447000599) (lf 693629111956094984) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 13556596774) (lf 12819226783) (lf 12819226783)) (node (lf 2007157) (lf 9076689904751377694788) (lf 2007157) (lf 2007157)) (lf 810737553325326360)) (node (node (lf 1351843) (lf 90169349013516) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 945838390623125526) (lf 59928551710789) (lf 59928551710789)) (lf 2089087) (lf 918829992434565166)) (node (node (lf 61026049777679) (lf 8707754992490189996044) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164759) (lf 945840591525789722) (lf 135804116164759) (lf 135804116164759)) (lf 3211559) (lf 1144034163059310682)))) (node (node (node (node (lf 873787397950750852) (lf 9297978751853001097240) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16174686377) (lf 107761669537806) (lf 16174686377) (lf 16174686377)) (node (lf 50033349713947) (lf 882795691481907236) (lf 50033349713947) (lf 50033349713947)) (lf 3506487)) (node (node (lf 112710479126669) (lf 5239505895649074839560) (lf 112710479126669) (lf 112710479126669)) (node (lf 8254873627) (lf 8707809036785230168078) (lf 8254873627) (lf 8254873627)) (node (lf 16711983305) (lf 129749754937382) (lf 16711983305) (lf 16711983305)) (lf 3342709)) (node (node (lf 1269787) (lf 882780298319118344) (lf 1269787) (lf 1269787)) (node (lf 46734412128261) (lf 13154238532) (lf 46734412128261) (lf 46734412128261)) (node (lf 140204444672215) (lf 9076707920249398837318) (lf 140204444672215) (lf 140204444672215)) (lf 900809546141335580)) (node (node (lf 10846928735012546469894) (lf 7231817308207136849932) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 61028197556239) (lf 9076707893861119770646) (lf 61028197556239) (lf 61028197556239)) (lf 3293443) (lf 954863187500105782))) (node (node (node (lf 2617319431) (lf 8043591150937750011934) (lf 2617319431) (lf 2617319431)) (node (lf 134153036562613) (lf 675618016813301774) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794261) (lf 9076689887159191650340) (lf 1794261) (lf 1794261)) (lf 3342663)) (node (node (lf 81605370723245044522893318) (lf 7231763262812585050120) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094009373) (lf 134150485868566) (lf 4094009373) (lf 4094009373)) (node (lf 68726792233005) (lf 1126007667169984562) (lf 68726792233005) (lf 68726792233005)) (lf 3473789)) (node (node (lf 8043618172539877081226) (lf 891787500392595464) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027664488512367419398) (lf 137452510462026) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136905708437688) (lf 9224434997425697816650) (lf 136905708437688) (lf 136905708437688)) (lf 878304192522305566)) (node (node (lf 163830319906826) (lf 76969169698828) (lf 163830319906826) (lf 163830319906826)) (node (lf 50033618231379) (lf 882790193923670042) (lf 50033618231379) (lf 50033618231379)) (lf 3457297) (lf 1144016570873266234))) (node (node (node (lf 110512261177481) (lf 7896044228741662457902) (lf 110512261177481) (lf 110512261177481)) (node (lf 104465954168982) (lf 909805195020779534) (lf 104465954168982) (lf 104465954168982)) (node (lf 6376054815) (lf 1125990074984284196) (lf 6376054815) (lf 6376054815)) (lf 3227987)) (node (node (lf 79724190736521) (lf 129751499767816) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 107763145932836) (lf 4228309023) (lf 4228309023)) (node (lf 1974385) (lf 1126015363751493682) (lf 1974385) (lf 1974385)) (lf 878301992559493136)) (node (node (lf 86441664369572614550765582) (lf 5682236762817187397644) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486237360156401674) (lf 7305604289999667413014) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 2072701) (lf 1108019656671527022) (lf 2072701) (lf 2072701)) (lf 810742501865848876)) (node (node (lf 846773498580074636) (lf 1098955282677383180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416773) (lf 8707745992987516633114) (lf 16443416773) (lf 16443416773)) (lf 3391773) (lf 1135020366734786638))) (node (node (node (lf 9597722763) (lf 16375513121) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 7748515294555805351950) (lf 16711622839) (lf 16711622839)) (node (lf 2007269) (lf 909835981346619430) (lf 2007269) (lf 2007269)) (lf 3514795)) (node (node (lf 10256632915856673923078) (lf 738665109035188232) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96718788214909369626001440) (lf 16375513126) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68727329169461) (lf 9224281871739832057924) (lf 68727329169461) (lf 68727329169461)) (lf 900827138058944536)) (node (node (lf 1315079681179164676) (lf 108861046964236) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 59928551661581) (lf 1125982378402299926) (lf 59928551661581) (lf 59928551661581)) (lf 115457138711701987074490430) (lf 1135002774548742190)) (node (node (lf 12752117902) (lf 9224263826554996965388) (lf 12752117902) (lf 12752117902)) (node (lf 5973401685) (lf 9224434971037418749978) (lf 5973401685) (lf 5973401685)) (lf 3162411) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 90117) (lf 7895909108658213191704) (lf 90117) (lf 90117)) (node (lf 3288702993) (lf 945832894944395276) (lf 3288702993) (lf 3288702993)) (node (lf 5973385241) (lf 9224480007033692536858) (lf 5973385241) (lf 5973385241)) (lf 3326251)) (node (node (lf 13624369291) (lf 90162503909409) (lf 13624369291) (lf 13624369291)) (node (lf 16711622825) (lf 7453376396575170412558) (lf 16711622825) (lf 16711622825)) (node (lf 15906676901) (lf 1126008766681628710) (lf 15906676901) (lf 15906676901)) (lf 3195245)) (node (node (lf 963857191877664914) (lf 9224110701968642834440) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548465) (lf 13556596786) (lf 1548465) (lf 1548465)) (node (lf 136905641074869) (lf 1062957271581818948) (lf 136905641074869) (lf 136905641074869)) (lf 1116982327987077144)) (node (node (lf 8412526040113556504708) (lf 134149814779916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 7453367393773962166294) (lf 112713566560397) (lf 112713566560397)) (lf 17114775742) (lf 918833290969448500))) (node (node (node (lf 2483134469) (lf 9371657643955939688476) (lf 2483134469) (lf 2483134469)) (node (lf 168229171806259) (lf 9530359822) (lf 168229171806259) (lf 168229171806259)) (node (lf 14698569931) (lf 90167335862308) (lf 14698569931) (lf 14698569931)) (lf 3440961)) (node (node (lf 7527046280383705464964) (lf 7231754255613330292744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 137451705696443) (lf 1107963581578461198) (lf 137451705696443) (lf 137451705696443)) (node (lf 136355549839560) (lf 135247849963558) (lf 136355549839560) (lf 136355549839560)) (lf 3506553)) (node (node (lf 50029859659787) (lf 74774173073416) (lf 50029859659787) (lf 50029859659787)) (node (lf 117111747289221) (lf 115462009143366) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144050661371822262) (lf 9003074066341757288518) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 981874339434151964)) (node (node (lf 10920724719606218145800) (lf 693631315811188748) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893189774) (lf 1107967979624972310) (lf 13893189774) (lf 13893189774)) (lf 3482023) (lf 900827140340645946))) (node (node (node (lf 2617434119) (lf 7896044219945569435678) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796951) (lf 7748326143371455447054) (lf 31339772796951) (lf 31339772796951)) (node (lf 2072789) (lf 9002920925262728740900) (lf 2072789) (lf 2072789)) (lf 3195211)) (node (node (lf 113811198828687) (lf 9002650693891923230728) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091067) (lf 10335174682) (lf 16980091067) (lf 16980091067)) (node (lf 132507057627309) (lf 1098987168514752562) (lf 132507057627309) (lf 132507057627309)) (lf 3408255)) (node (node (lf 1279055281669775372) (lf 9002920909869565952008) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1646665) (lf 137453047332946) (lf 1646665) (lf 1646665)) (node (lf 69827243499579) (lf 9224471026222716846154) (lf 69827243499579) (lf 69827243499579)) (lf 1134996726899245086)) (node (node (lf 3020201997) (lf 1062926485121449996) (lf 3020201997) (lf 3020201997)) (node (lf 8929206034056162730178) (lf 1107970178647638042) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3375385) (lf 1117002669690388552))) (node (node (node (lf 1138699) (lf 8043618184630142189620) (lf 1138699) (lf 1138699)) (node (lf 3825655849) (lf 1107963581577871374) (lf 3825655849) (lf 3825655849)) (node (lf 1056857) (lf 129749620244518) (lf 1056857) (lf 1056857)) (lf 3490135)) (node (node (lf 10403111059) (lf 6051207670890045292552) (lf 10403111059) (lf 10403111059)) (node (lf 12819325111) (lf 11006754852) (lf 12819325111) (lf 12819325111)) (node (lf 16577896691) (lf 137447141654578) (lf 16577896691) (lf 16577896691)) (lf 954870333050617872)) (node (node (lf 104464276209814) (lf 7748272099076415275020) (lf 104464276209814) (lf 104464276209814)) (node (lf 8634058124478226456770) (lf 7453223278585886048278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 14020102025498824900668) (lf 981879287706239020)) (node (node (lf 3288719399) (lf 7748515293456293724172) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 7453376403172240179226) (lf 47834326425623) (lf 47834326425623)) (lf 3359007) (lf 1135023665269669972)))) (node (node (node (node (lf 1335429) (lf 7600770210677578252312) (lf 1335429) (lf 1335429)) (node (lf 11879702701) (lf 1107962482066833420) (lf 11879702701) (lf 11879702701)) (node (lf 103972048106303450790821912) (lf 909817289648685092) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195187)) (node (node (lf 42334217805837) (lf 8657944614) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341811) (lf 9002902898769591320590) (lf 4228341811) (lf 4228341811)) (node (lf 974959) (lf 1098989367538040870) (lf 974959) (lf 974959)) (lf 3375473)) (node (node (lf 10330573028833030774806) (lf 909801896485896200) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1630403) (lf 16375513138) (lf 1630403) (lf 1630403)) (node (lf 9298262528114529304756) (lf 1126007667170328644) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 756694358065217564)) (node (node (lf 30239321546759) (lf 7231799293808627335180) (lf 30239321546759) (lf 30239321546759)) (node (lf 15906480325) (lf 7748524306153106620438) (lf 15906480325) (lf 15906480325)) (lf 1056881) (lf 981883685752750132))) (node (node (node (lf 11074084997) (lf 7896026204447548293148) (lf 11074084997) (lf 11074084997)) (node (lf 33538661834789) (lf 5682272792713718054926) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698504347) (lf 8707745998485074772004) (lf 14698504347) (lf 14698504347)) (lf 3547567)) (node (node (lf 1171471) (lf 9076428662987640897544) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 10066739222) (lf 4094124085) (lf 4094124085)) (node (lf 16846266603) (lf 1126035154961088550) (lf 16846266603) (lf 16846266603)) (lf 3277179)) (node (node (lf 10404369013426501156891) (lf 7748515291257270468616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8412670170696942895236) (lf 135253218738246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 113643749955258445950812216) (lf 1107994367904038982) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1144003926019784732)) (node (node (lf 101716168319113) (lf 7231862344203410636812) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965263) (lf 738675004639838234) (lf 7583965263) (lf 7583965263)) (lf 3211529) (lf 954865386523361338))) (node (node (node (lf 22541666230281) (lf 9371927861033094037534) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239992635415) (lf 7231862345302922264590) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072733) (lf 945846089083928612) (lf 2072733) (lf 2072733)) (lf 3342667)) (node (node (lf 927837191354310794) (lf 90169080578056) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12684992669) (lf 115459056353306) (lf 12684992669) (lf 12684992669)) (node (lf 9298240007368015970476) (lf 111058056986674) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 734172510832263184)) (node (node (lf 103364630364300) (lf 1062924286232985608) (lf 103364630364300) (lf 103364630364300)) (node (lf 110514274869385) (lf 16375513198) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204713140467) (lf 1108000964973805650) (lf 140204713140467) (lf 140204713140467)) (lf 837761900606865448)) (node (node (lf 90673421238059478307602444) (lf 1125976880844161036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8929206034056095482002) (lf 945840589646479386) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3490073) (lf 963882483530252364))) (node (node (node (lf 5033271307) (lf 8043735281518988918842) (lf 5033271307) (lf 5033271307)) (node (lf 8120639541) (lf 909805195020877838) (lf 8120639541) (lf 8120639541)) (node (lf 1876131) (lf 909834881834975270) (lf 1876131) (lf 1876131)) (lf 3391835)) (node (node (lf 1237015) (lf 7748308125674411048968) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 409638) (lf 12819292335) (lf 12819292335)) (node (lf 16577880275) (lf 8707755023276515573828) (lf 16577880275) (lf 16577880275)) (lf 1134996725959720976)) (node (node (lf 270365) (lf 9076437672385918910476) (lf 270365) (lf 270365)) (node (lf 8634058124478159274122) (lf 82466727837718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549869) (lf 1144008874291871788)) (node (node (lf 7449468967) (lf 9076680866765797359628) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038389123694614) (lf 8707773014585280905242) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3260709) (lf 1144031966183538774)))) (node (node (node (node (lf 1597579) (lf 7600842268271616311320) (lf 1597579) (lf 1597579)) (node (lf 11879686289) (lf 90169483231246) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 1098968476816818212) (lf 52232909905947) (lf 52232909905947)) (lf 3326259)) (node (node (lf 95117487743115) (lf 1062958370958917665) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840795) (lf 909805197436993550) (lf 3959840795) (lf 3959840795)) (node (lf 974887) (lf 115456103563302) (lf 974887) (lf 974887)) (lf 3178869)) (node (node (lf 12349284502) (lf 1098953083654029320) (lf 12349284502) (lf 12349284502)) (node (lf 46734412161093) (lf 111063828348996) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523800631) (lf 8707773038774536716358) (lf 8523800631) (lf 8523800631)) (lf 819744752848519196)) (node (node (lf 3691372583) (lf 6051225687487578062860) (lf 3691372583) (lf 3691372583)) (node (lf 1695823) (lf 9076689879462610255894) (lf 1695823) (lf 1695823)) (lf 3252619) (lf 1144013272338382900))) (node (node (node (lf 13221798021) (lf 6715398556030482104350) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025317) (lf 7305586271203111387150) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855771) (lf 8707755005684329529380) (lf 138003407855771) (lf 138003407855771)) (lf 3260741)) (node (node (lf 25840603750407) (lf 6051171642093026263048) (lf 25840603750407) (lf 25840603750407)) (node (lf 4094074925) (lf 115458787917846) (lf 4094074925) (lf 4094074925)) (node (lf 1941613) (lf 1062957271447273522) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 6862900449933387776138) (lf 7453376393276635529224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4899528711) (lf 13556891722) (lf 4899528711) (lf 4899528711)) (node (lf 136905775554745) (lf 945866979804856394) (lf 136905775554745) (lf 136905775554745)) (lf 810737553727979550)) (node (node (lf 3959808045) (lf 8707601870102859120652) (lf 3959808045) (lf 3959808045)) (node (lf 5436416017) (lf 738675008666370074) (lf 5436416017) (lf 5436416017)) (lf 3244303) (lf 1116994973108994106))) (node (node (node (lf 79791760605864921497911300) (lf 6862999539014284247086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633159703) (lf 9224110705267177717774) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087583) (lf 9224434976534976888868) (lf 6376087583) (lf 6376087583)) (lf 3359055)) (node (node (lf 82209907356971112272592904) (lf 108860778528776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341807) (lf 137449289236506) (lf 4228341807) (lf 4228341807)) (node (lf 8523735119) (lf 115456103563314) (lf 8523735119) (lf 8523735119)) (lf 878294295977984016)) (node (node (lf 52228882915351) (lf 9224470989938833129480) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663051) (lf 137455329034356) (lf 1663051) (lf 1663051)) (node (lf 9372081034555501134010) (lf 1099008059236008044) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1134999476013858856)) (node (node (lf 130304812884133) (lf 945832893065084940) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916741) (lf 1125984577425653786) (lf 14295916741) (lf 14295916741)) (lf 3293467) (lf 1135019267223158860))) (node (node (node (lf 221195) (lf 13153894433) (lf 221195) (lf 221195)) (node (lf 12416639157) (lf 1107963581577969678) (lf 12416639157) (lf 12416639157)) (node (lf 1990819) (lf 1098986069003108390) (lf 1990819) (lf 1990819)) (lf 3440993)) (node (node (lf 30238650327047) (lf 7453178234893030866952) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325167) (lf 14093533222) (lf 17114325167) (lf 17114325167)) (node (lf 68727597867093) (lf 7748542345840383574084) (lf 68727597867093) (lf 68727597867093)) (lf 837759151089598488)) (node (node (lf 1351717) (lf 9395552268) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1062931982679588886) (lf 42336231399437) (lf 42336231399437)) (lf 69827243729007) (lf 927848737299611694)) (node (node (lf 104465417232526) (lf 891789699415851020) (lf 104465417232526) (lf 104465417232526)) (node (lf 135804116066455) (lf 9002956948562189631514) (lf 135804116066455) (lf 135804116066455)) (lf 3309863) (lf 1135043456478969976)))) (node (node (node (node (lf 1089541) (lf 9371765728147973521432) (lf 1089541) (lf 1089541)) (node (lf 16174686353) (lf 108861181181966) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694811) (lf 891802890870865956) (lf 67626072694811) (lf 67626072694811)) (lf 3359035)) (node (node (lf 112711552868493) (lf 76974940848136) (lf 112711552868493) (lf 112711552868493)) (node (lf 94905178124558541550665754) (lf 945833994456023054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16712081609) (lf 1099008059235991590) (lf 16712081609) (lf 16712081609)) (lf 3252619)) (node (node (lf 32437673631771) (lf 891787497708077064) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459212463857270853) (lf 134153572876356) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 140204444672183) (lf 9224281872839343685702) (lf 140204444672183) (lf 140204444672183)) (lf 918823944650850332)) (node (node (lf 1384489) (lf 7305604284502109274124) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 945838392502534166) (lf 61028197523471) (lf 61028197523471)) (lf 3318163) (lf 963877534855512118))) (node (node (node (lf 4764803079) (lf 6863008537417445982238) (lf 4764803079) (lf 4764803079)) (node (lf 134152768102564) (lf 6051225688587089690638) (lf 134152768102564) (lf 134152768102564)) (node (lf 1794253) (lf 9224263839749136498724) (lf 1794253) (lf 1794253)) (lf 3424585)) (node (node (lf 113809185431691) (lf 7305550239107557474312) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389107757) (lf 135249997512726) (lf 8389107757) (lf 8389107757)) (node (lf 1639378441600868428) (lf 909835981346619442) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3506557)) (node (node (lf 1286173) (lf 9002902895471056437256) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 129756465823826) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056315) (lf 1098989367538335818) (lf 2056315) (lf 2056315)) (lf 918823944785068062)) (node (node (lf 163831125213194) (lf 882782497342275596) (lf 163831125213194) (lf 163831125213194)) (node (lf 1522266157846528083) (lf 909811792090546202) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3211543) (lf 918844286085726280))) (node (node (node (lf 110512261243017) (lf 8043618181331607306286) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252682408119) (lf 945833992576614414) (lf 135252682408119) (lf 135252682408119)) (node (lf 8523604047) (lf 9224480012531250675748) (lf 8523604047) (lf 8523604047)) (lf 3277139)) (node (node (lf 97316511015053) (lf 9127706632) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341879) (lf 108862657576996) (lf 8523341879) (lf 8523341879)) (node (lf 111225898279995991998988336) (lf 129749754937394) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 900809545336029200)) (node (node (lf 87421577519247) (lf 6051171644292049518604) (lf 87421577519247) (lf 87421577519247)) (node (lf 1486237360290619402) (lf 693636813369327638) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68727732084845) (lf 1126034055449444462) (lf 68727732084845) (lf 68727732084845)) (lf 837764099630121004)) (node (node (lf 1062952877965025444) (lf 1107962482066341900) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 134154714497220) (lf 882790196742488090) (lf 134154714497220) (lf 134154714497220)) (lf 3440925) (lf 963886881576763476))) (node (node (node (lf 10403029131) (lf 16375619700) (lf 10403029131) (lf 10403029131)) (node (lf 12416622761) (lf 8707745986390446866446) (lf 12416622761) (lf 12416622761)) (node (lf 1876165) (lf 1062958370958917670) (lf 1876165) (lf 1876165)) (lf 3539297)) (node (node (lf 10256777044238889312262) (lf 7231862342004387381256) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564861) (lf 16509747238) (lf 1564861) (lf 1564861)) (node (lf 1675407239156768852) (lf 945863681269973060) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 918823944382414872)) (node (node (lf 1315079681447600132) (lf 111060070252556) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12249124497688531386380) (lf 882787994900512790) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 140204578889919) (lf 1135014320159031342)) (node (node (lf 3288719405) (lf 7748542315054057996300) (lf 3288719405) (lf 3288719405)) (node (lf 5973401673) (lf 1098962979259269146) (lf 5973401673) (lf 5973401673)) (lf 3195179) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 141837671120900) (lf 6420178589958019465240) (lf 141837671120900) (lf 141837671120900)) (node (lf 7583703085) (lf 9076743917160580661260) (lf 7583703085) (lf 7583703085)) (node (lf 8120901705) (lf 90163309232164) (lf 8120901705) (lf 8120901705)) (lf 3457325)) (node (node (lf 1155085) (lf 90168610832420) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 7748524301755060109326) (lf 16711622809) (lf 16711622809)) (node (lf 16443547845) (lf 945866977925742630) (lf 16443547845) (lf 16443547845)) (lf 3244397)) (node (node (lf 963870386017198226) (lf 74770146443272) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515697) (lf 14093533234) (lf 1515697) (lf 1515697)) (node (lf 9298276040563618513108) (lf 9224434994127162933316) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1134996726496591896)) (node (node (lf 30239724216359) (lf 135249326424076) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480331) (lf 8707745990788493377558) (lf 15906480331) (lf 15906480331)) (lf 1056895) (lf 927840490224205876))) (node (node (node (lf 4630618117) (lf 6420241642551826022428) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 134149948997646) (lf 1482805) (lf 1482805)) (node (lf 16846119123) (lf 1125990074983792676) (lf 16846119123) (lf 16846119123)) (lf 3473729)) (node (node (lf 7527046286980976582794) (lf 7305541231908302716936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 137451571470490) (lf 84672461881366) (lf 137451571470490) (lf 137451571470490)) (node (lf 136355549839528) (lf 137447141654566) (lf 136355549839528) (lf 136355549839528)) (lf 3187075)) (node (node (lf 50031738740763) (lf 1107960283043086344) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172896167502018) (lf 129755660517446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117028513516011702) (lf 9076861042636729712710) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1080953531236483100)) (node (node (lf 10920724719606218129416) (lf 9224065668171392303116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113813011087502) (lf 1125982378402889750) (lf 113813011087502) (lf 113813011087502)) (lf 3514795) (lf 918836589504331834))) (node (node (node (lf 4764917767) (lf 8043618172535514284062) (lf 4764917767) (lf 4764917767)) (node (lf 34638307680295) (lf 693632415322816526) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745053) (lf 9076707901557701165092) (lf 1745053) (lf 1745053)) (lf 3244363)) (node (node (lf 783713206245908618) (lf 9076437670186895654920) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685058221) (lf 107762474844186) (lf 12685058221) (lf 12685058221)) (node (lf 9298240007368016167116) (lf 1107994367903711282) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506559)) (node (node (lf 10537361549) (lf 8707809033486695284744) (lf 10537361549) (lf 10537361549)) (node (lf 12101460473106039095304) (lf 15838593132) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13946306041455445753914) (lf 9224480033421971603530) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 774711505823563816)) (node (node (lf 7315234853) (lf 76973196230668) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 1125984577425555482) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3408153) (lf 1135017068199903304))) (node (node (node (lf 1006739467) (lf 9371783757939645825076) (lf 1006739467) (lf 1006739467)) (node (lf 3825655833) (lf 1125977980355788814) (lf 3825655833) (lf 3825655833)) (node (lf 12987084340326780502048) (lf 7382384678) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3539287)) (node (node (lf 14161207443) (lf 675614713446580232) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 134151425392676) (lf 12819325103) (lf 12819325103)) (node (lf 16846332147) (lf 1126034055449444402) (lf 16846332147) (lf 16846332147)) (lf 963877532305375248)) (node (node (lf 104464276209806) (lf 8707502790911056789516) (lf 104464276209806) (lf 104464276209806)) (node (lf 8043708269824413548682) (lf 7748371183765775745046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139105067245805) (lf 1080958479508570156)) (node (node (lf 3288719375) (lf 8707745985290935238668) (lf 3288719375) (lf 3288719375)) (node (lf 65426781003799) (lf 7748524308352129875994) (lf 65426781003799) (lf 65426781003799)) (lf 3178789) (lf 981902377450422358)))) (node (node (node (node (lf 1597573) (lf 9297870665461944008728) (lf 1597573) (lf 1597573)) (node (lf 11879702697) (lf 9076897039547911536652) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 945846087204519972) (lf 1794139) (lf 1794139)) (lf 3227955)) (node (node (lf 80999653353768227677749252) (lf 7382384673) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576115739) (lf 9076689875064563744782) (lf 34638576115739) (lf 34638576115739)) (node (lf 909383) (lf 1107996566926999590) (lf 909383) (lf 909383)) (lf 3408241)) (node (node (lf 84628054252200188107210760) (lf 945830694041731080) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 16509747250) (lf 1663171) (lf 1663171)) (node (lf 2023543) (lf 9224471022924181962820) (lf 2023543) (lf 2023543)) (lf 774708756574732316)) (node (node (lf 3691323431) (lf 8707538819708075819020) (lf 3691323431) (lf 3691323431)) (node (lf 13758931085) (lf 8707754997987748134934) (lf 13758931085) (lf 13758931085)) (lf 3162371) (lf 1080962877555081268))) (node (node (node (lf 13221568645) (lf 9297996768450533867548) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 6051207674188580175886) (lf 64324987412517) (lf 64324987412517)) (node (lf 16846119067) (lf 882795694300626980) (lf 16846119067) (lf 16846119067)) (lf 3178821)) (node (node (lf 25840603766799) (lf 78074452492296) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124077) (lf 107762206408726) (lf 4094124077) (lf 4094124077)) (node (lf 15906726091) (lf 891820483057057842) (lf 15906726091) (lf 15906726091)) (lf 3309947)) (node (node (lf 10404369013426366930954) (lf 882780301137838088) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8412670172895966150788) (lf 137452242026566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13872528070710259286072) (lf 9076897071433748742214) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 878294296917508126)) (node (node (lf 12416524453) (lf 7305649320498383061004) (lf 12416524453) (lf 12416524453)) (node (lf 5436448841) (lf 7453223280784909303834) (lf 5436448841) (lf 5436448841)) (lf 3244301) (lf 963872585778118714))) (node (node (node (lf 40133852274697) (lf 9297942734051098345516) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 7748371179367729233934) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135026967093543068) (lf 9076743930354720194596) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3391821)) (node (node (lf 1187857) (lf 9127116808) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 129752707727386) (lf 16980091053) (lf 16980091053)) (node (lf 9298226494919463764140) (lf 1098989367538040882) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878287698908119056)) (node (node (lf 1302559) (lf 9076861008551869251592) (lf 1302559) (lf 1302559)) (node (lf 13490512009) (lf 16509747310) (lf 13490512009) (lf 13490512009)) (node (lf 140204713140459) (lf 1126015363751723090) (lf 140204713140459) (lf 140204713140459)) (lf 900827139132686376)) (node (node (lf 130304007577765) (lf 882782497342373900) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1062934181702942746) (lf 1744981) (lf 1744981)) (lf 3522841) (lf 981896879892283468))) (node (node (node (lf 1812062219) (lf 9298140900131284402234) (lf 1812062219) (lf 1812062219)) (node (lf 3825541145) (lf 945833992576712718) (lf 3825541145) (lf 3825541145)) (node (lf 1990891) (lf 945863679390810150) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 30238650343447) (lf 9002686722688942260232) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 13153894438) (lf 12819292319) (lf 12819292319)) (node (lf 16846315731) (lf 891820485741428804) (lf 16846315731) (lf 16846315731)) (lf 1135014318145765392)) (node (node (lf 270361) (lf 82472767504396) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 882787994900414486) (lf 1679437) (lf 1679437)) (lf 16980549821) (lf 810743601377476654)) (node (node (lf 4228243471) (lf 7453376395475658784780) (lf 4228243471) (lf 4228243471)) (node (lf 135804116164807) (lf 9002920919765170602010) (lf 135804116164807) (lf 135804116164807)) (lf 3309861) (lf 1117012565295038554)))) (node (node (node (node (lf 1335443) (lf 7379517368183718068248) (lf 1335443) (lf 1335443)) (node (lf 16174686381) (lf 9529769998) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 1107975676205776932) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 86321394720901) (lf 1126034055449444385) (lf 86321394720901) (lf 86321394720901)) (node (lf 8254873651) (lf 9002920913168100835342) (lf 8254873651) (lf 8254873651)) (node (lf 581671) (lf 1108000964973576230) (lf 581671) (lf 581671)) (lf 3277173)) (node (node (lf 101165338640520) (lf 1107960283042988040) (lf 101165338640520) (lf 101165338640520)) (node (lf 42336097181701) (lf 115461874925636) (lf 42336097181701) (lf 42336097181701)) (node (lf 69826975031351) (lf 909835983762571334) (lf 69826975031351) (lf 69826975031351)) (lf 837759151358033948)) (node (node (lf 3154436103) (lf 693631310979350540) (lf 3154436103) (lf 3154436103)) (node (lf 61028197556295) (lf 8707773012386257649686) (lf 61028197556295) (lf 61028197556295)) (lf 3260675) (lf 837769597188259894))) (node (node (node (lf 1006706695) (lf 6862972508620426952734) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460773) (lf 7453160223793056235534) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003407790235) (lf 891802893555384356) (lf 138003407790235) (lf 138003407790235)) (lf 3293509)) (node (node (lf 43433863667727) (lf 639585916427550728) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 129752439291926) (lf 4094074909) (lf 4094074909)) (node (lf 68727060930637) (lf 107759522054194) (lf 68727060930637) (lf 68727060930637)) (lf 3416479)) (node (node (lf 8043492070650799079562) (lf 7748524298456525225992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5302181895) (lf 134153975529546) (lf 5302181895) (lf 5302181895)) (node (lf 16712130745) (lf 1062960570116702282) (lf 16712130745) (lf 16712130745)) (lf 819744752982736926)) (node (node (lf 3959791627) (lf 738667312084975628) (lf 3959791627) (lf 3959791627)) (node (lf 7583965201) (lf 9224110711864247484442) (lf 7583965201) (lf 7583965201)) (lf 3293455) (lf 1135009371618508858))) (node (node (node (lf 79791760605869319544422404) (lf 7822230230848925761582) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93696104730989123407757334) (lf 78068681326606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054863) (lf 1098968476817408036) (lf 6376054863) (lf 6376054863)) (lf 3162451)) (node (node (lf 82209907429036952849072140) (lf 111059801817096) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 11006165028) (lf 4228341791) (lf 4228341791)) (node (lf 8523735087) (lf 1098993765584617522) (lf 8523735087) (lf 8523735087)) (lf 774708755769425936)) (node (node (lf 52228882915343) (lf 9224479997138087886856) (lf 52228882915343) (lf 52228882915343)) (node (lf 50033081294923) (lf 137455463252086) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298289549712696230074) (lf 1108015258624966764) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1135014319756378152)) (node (node (lf 130303739076749) (lf 1062926485121548300) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416787) (lf 7453367395972985421850) (lf 16443416787) (lf 16443416787)) (lf 3326235) (lf 1144026466477916236))) (node (node (node (lf 5033385995) (lf 14093533217) (lf 5033385995) (lf 5033385995)) (node (lf 12416639145) (lf 7305793436785970806798) (lf 12416639145) (lf 12416639145)) (node (lf 1089999767986520226) (lf 1107993268392067110) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3473761)) (node (node (lf 47832447049751) (lf 9076491713382424199176) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 15838576678) (lf 17114325151) (lf 17114325151)) (node (lf 68727597867061) (lf 8707773037675025088580) (lf 68727597867061) (lf 68727597867061)) (lf 878304192119652376)) (node (node (lf 29140078370853) (lf 9395650572) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710733) (lf 82470754369558) (lf 59928551710733) (lf 59928551710733)) (lf 115457138711704186634616894) (lf 954858789453594670)) (node (node (lf 12752126127) (lf 9002902897670079692812) (lf 12752126127) (lf 12752126127)) (node (lf 135254360342726) (lf 9224317877447106904090) (lf 135254360342726) (lf 135254360342726)) (lf 3424553) (lf 1144052854756982908)))) (node (node (node (node (lf 872488965) (lf 6641539521041959993372) (lf 872488965) (lf 872488965)) (node (lf 32439284441139) (lf 111060204470286) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072629275) (lf 909817289648783396) (lf 67626072629275) (lf 67626072629275)) (lf 3350935)) (node (node (lf 112711552966797) (lf 6051162634893771505672) (lf 112711552966797) (lf 112711552966797)) (node (lf 138001394393243) (lf 9076743918260092289038) (lf 138001394393243) (lf 138001394393243)) (node (lf 16712081577) (lf 1108015258624950310) (lf 16712081577) (lf 16712081577)) (lf 3408249)) (node (node (lf 50029859676187) (lf 909801896485994504) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459208065542299652) (lf 135253084520516) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 136905775308983) (lf 945864780781600838) (lf 136905775308983) (lf 136905775308983)) (lf 927831143905607708)) (node (node (lf 26940786663461) (lf 7453178237092054122508) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 1062931982814380054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3326211) (lf 981884785264377910))) (node (node (node (lf 1543626759) (lf 7379517371482252951582) (lf 1543626759) (lf 1543626759)) (node (lf 134153036538020) (lf 693632410490978318) (lf 134153036538020) (lf 134153036538020)) (node (lf 2072795) (lf 7748542328248197529636) (lf 2072795) (lf 2072795)) (lf 3457353)) (node (node (lf 96217938927759) (lf 7453124191697502322696) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107741) (lf 137449020801046) (lf 8389107741) (lf 8389107741)) (node (lf 1639371844329504812) (lf 945864778902454322) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3539325)) (node (node (lf 10478020867438799962124) (lf 9076689871766028861448) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 113263121064130) (lf 14093762642) (lf 113263121064130) (lf 113263121064130)) (node (lf 69827377979483) (lf 1107996566927294538) (lf 69827377979483) (lf 69827377979483)) (lf 927848736225869854)) (node (node (lf 163831125229578) (lf 891789696731234316) (lf 163831125229578) (lf 163831125229578)) (node (lf 185823237144659) (lf 945840589646381082) (lf 185823237144659) (lf 185823237144659)) (lf 3277079) (lf 954873083104755784))) (node (node (node (lf 900803498022609028) (lf 9371783754641110941742) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 135252279746710) (lf 1062927584633077774) (lf 135252279746710) (lf 135252279746710)) (node (lf 6375989279) (lf 107756703334438) (lf 6375989279) (lf 6375989279)) (lf 3293523)) (node (node (lf 96766755192972) (lf 134149546344456) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228243487) (lf 111061680865316) (lf 4228243487) (lf 4228243487)) (node (lf 13577380161132323012656) (lf 1126029657402867762) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 900827137522073616)) (node (node (lf 105014032031895) (lf 639588115450806284) (lf 105014032031895) (lf 105014032031895)) (node (lf 113813212455051) (lf 9076491721079005593622) (lf 113813212455051) (lf 113813212455051)) (node (lf 14020102025499227619436) (lf 1126035154961088622) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 918828892922937388)) (node (node (lf 1062946280693858444) (lf 1125976880844259340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 9002893898167406329882) (lf 1761367) (lf 1761367)) (lf 3473693) (lf 981901277938794580))) (node (node (node (lf 13624254603) (lf 84671052791834) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 882783599672721422) (lf 12416622745) (lf 12416622745)) (node (lf 1876133) (lf 108859033698342) (lf 1876133) (lf 1876133)) (lf 3359079)) (node (node (lf 10256777044239291965446) (lf 7453223270889304653832) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564857) (lf 16778215462) (lf 1564857) (lf 1564857)) (node (lf 1675405039931916340) (lf 9002956971651933814852) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 954852741401444376)) (node (node (lf 8412526040113757855906) (lf 115458116829196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124497688531337228) (lf 82470754467862) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 17114808566) (lf 819754099167117364)) (node (node (lf 3288719401) (lf 8707773006888699510796) (lf 3288719401) (lf 3288719401)) (node (lf 5973401625) (lf 1107970178648227866) (lf 5973401625) (lf 5973401625)) (lf 3244331) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 1138821) (lf 6862900447727854010392) (lf 1138821) (lf 1138821)) (node (lf 3288670225) (lf 9224317869750525509644) (lf 3288670225) (lf 3288670225)) (node (lf 5973286937) (lf 882795691481808932) (lf 5973286937) (lf 5973286937)) (lf 3506477)) (node (node (lf 24740957921293) (lf 108856349081633) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 8707754993589701623822) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 1062960569982205990) (lf 16443547813) (lf 16443547813)) (lf 3309933)) (node (node (lf 963870386419851410) (lf 882780298319020040) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 104466222612656) (lf 15838576690) (lf 104466222612656) (lf 104466222612656)) (node (lf 9298276040563618513076) (lf 1098986069003452484) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1135014318682636312)) (node (node (lf 25841275035655) (lf 137448349712396) (lf 25841275035655) (lf 25841275035655)) (node (lf 13758980237) (lf 882787997719232534) (lf 13758980237) (lf 13758980237)) (lf 1056893) (lf 954862087988478004))) (node (node (node (lf 4630814725) (lf 6862999529118679597084) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 135249460641806) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569883) (lf 7453367401470543560740) (lf 14698569883) (lf 14698569883)) (lf 3506497)) (node (node (lf 7527046286980775231620) (lf 7453115184498247565320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 137451705688218) (lf 90170020102166) (lf 137451705688218) (lf 137451705688218)) (node (lf 131956697792680) (lf 1108019656671526950) (lf 131956697792680) (lf 131956697792680)) (lf 3219847)) (node (node (lf 50031738707979) (lf 1125974681821003784) (lf 50031738707979) (lf 50031738707979)) (node (lf 7822338331541218279556) (lf 13288456262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144050111280234678) (lf 9224434995226674561094) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1116982328255512604)) (node (node (lf 97318121808009) (lf 738667307253137420) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465229) (lf 9224470997635414523926) (lf 5436465229) (lf 5436465229)) (lf 3547567) (lf 918841538850160698))) (node (node (node (lf 4765048839) (lf 9297996769550045495326) (lf 4765048839) (lf 4765048839)) (node (lf 34638307680279) (lf 738668406764765198) (lf 34638307680279) (lf 34638307680279)) (node (lf 2072781) (lf 9224281854147646013476) (lf 2072781) (lf 2072781)) (lf 3260747)) (node (node (lf 927828394321764490) (lf 82472499068936) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058205) (lf 108861986488346) (lf 12685058205) (lf 12685058205)) (node (lf 9298240007368016167084) (lf 945866977925742642) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 734170311808974864)) (node (node (lf 12684861595) (lf 945830695921139720) (lf 12684861595) (lf 12684861595)) (node (lf 12101460473106039078920) (lf 134156257230956) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1702428837122097210) (lf 1062964968163213394) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 878297596123529256)) (node (node (lf 7315234829) (lf 1098955282677284876) (lf 7315234829) (lf 7315234829)) (node (lf 8929188018558074372242) (lf 882790193923768346) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3424537) (lf 1135017070347386952))) (node (node (node (lf 1812045835) (lf 8043618185729653817398) (lf 1812045835) (lf 1812045835)) (node (lf 3825639465) (lf 882783596854001678) (lf 3825639465) (lf 3825639465)) (node (lf 1925349) (lf 135247849472038) (lf 1925349) (lf 1925349)) (lf 3178841)) (node (node (lf 14161240211) (lf 675614714251886600) (lf 14161240211) (lf 14161240211)) (node (lf 12819325087) (lf 135250937036836) (lf 12819325087) (lf 12819325087)) (node (lf 16443662547) (lf 1126035154961088562) (lf 16443662547) (lf 16443662547)) (lf 981874338628845584)) (node (node (lf 104464276177038) (lf 639588120282644492) (lf 104464276177038) (lf 104464276177038)) (node (lf 8634004080183119200394) (lf 738672809643114518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980599029) (lf 1116987276527599660)) (node (node (lf 4228243495) (lf 882782500161093644) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 891797395997245466) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195173) (lf 1135024764781297750)))) (node (node (node (node (lf 1204363) (lf 9371657641756916432920) (lf 1204363) (lf 1204363)) (node (lf 11879702673) (lf 82472901722126) (lf 11879702673) (lf 11879702673)) (node (lf 52232909905995) (lf 1062939679260983332) (lf 52232909905995) (lf 52232909905995)) (lf 3277107)) (node (node (lf 81000834017446539126980612) (lf 8657944626) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228341787) (lf 7748542316153569624078) (lf 4228341787) (lf 4228341787)) (node (lf 909351) (lf 1126010965704917030) (lf 909351) (lf 909351)) (lf 3457393)) (node (node (lf 10330573028833030774792) (lf 1062924286098194440) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1728707) (lf 16778215474) (lf 1728707) (lf 1728707)) (node (lf 66528440148023) (lf 9224480030123436720196) (lf 66528440148023) (lf 66528440148023)) (lf 783715955829489692)) (node (node (lf 2751782919) (lf 675616917301673996) (lf 2751782919) (lf 2751782919)) (node (lf 130305886822541) (lf 891795196973989910) (lf 130305886822541) (lf 130305886822541)) (lf 3195139) (lf 1116991674574110772))) (node (node (node (lf 11074117765) (lf 9371783744745506291740) (lf 11074117765) (lf 11074117765)) (node (lf 64325524299813) (lf 675618011981463566) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 9076680879959936892964) (lf 138003407855819) (lf 138003407855819)) (lf 3195205)) (node (node (lf 43432789811215) (lf 5534662808028219293704) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124061) (lf 108861718052886) (lf 4094124061) (lf 4094124061)) (node (lf 16846250187) (lf 909834881834975282) (lf 16846250187) (lf 16846250187)) (lf 3342715)) (node (node (lf 10404369013426501148682) (lf 9002893888271801679880) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1630279) (lf 115462277578826) (lf 1630279) (lf 1630279)) (node (lf 13872528070710125068344) (lf 9224471024023693590598) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 774708756708950046)) (node (node (lf 11342749833) (lf 7453223273088327909388) (lf 11342749833) (lf 11342749833)) (node (lf 7583965261) (lf 7748371185964799000602) (lf 7583965261) (lf 7583965261)) (lf 3293453) (lf 963877535123947578))) (node (node (node (lf 40134926016521) (lf 7822230229749414133804) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633258007) (lf 738668411596603406) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376087631) (lf 9224317882944665042980) (lf 6376087631) (lf 6376087631)) (lf 3457357)) (node (node (lf 9346855575561) (lf 9127215112) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564735) (lf 10335666202) (lf 1564735) (lf 1564735)) (node (lf 9298240007367613317292) (lf 1126010965704917042) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 878288798419763216)) (node (node (lf 17044242358287) (lf 1107960283043577864) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490495625) (lf 16778215534) (lf 13490495625) (lf 13490495625)) (node (lf 140204578791643) (lf 9076897078030818508882) (lf 140204578791643) (lf 140204578791643)) (lf 954855490918711336)) (node (node (lf 130304007577741) (lf 891789696731332620) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369477) (lf 84669777723418) (lf 48933972369477) (lf 48933972369477)) (lf 3244315) (lf 1080976071694614604))) (node (node (node (lf 122891) (lf 9371927876426256826426) (lf 122891) (lf 122891)) (node (lf 8120639529) (lf 1062927584633176078) (lf 8120639529) (lf 8120639529)) (node (lf 1925315) (lf 1062957271447273510) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 47830836387863) (lf 9076473698983914684424) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 13288128550) (lf 17114325175) (lf 17114325175)) (node (lf 1126035163149394130) (lf 9002902928456405270596) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 734172511369134104)) (node (node (lf 270353) (lf 84671790792716) (lf 270353) (lf 270353)) (node (lf 44535388921925) (lf 909809593067290646) (lf 44535388921925) (lf 44535388921925)) (lf 16980484285) (lf 837765199141748782)) (node (node (lf 7449468943) (lf 7748524300655548481548) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 9224281848650087874586) (lf 118211661586583) (lf 118211661586583)) (lf 3326245) (lf 1135026963804553306)))) (node (node (node (node (lf 1597587) (lf 7600878297068635340824) (lf 1597587) (lf 1597587)) (node (lf 11879653521) (lf 9529868302) (lf 11879653521) (lf 11879653521)) (node (lf 67626072694859) (lf 1125990074983694372) (lf 67626072694859) (lf 67626072694859)) (lf 3359031)) (node (node (lf 95118293082253) (lf 1126034055919255668) (lf 95118293082253) (lf 95118293082253)) (node (lf 67623924949019) (lf 9076707889463073259534) (lf 67623924949019) (lf 67623924949019)) (node (lf 1612353545167224870) (lf 1126015363751493670) (lf 1612353545167224870) (lf 1612353545167224870)) (lf 3309941)) (node (node (lf 12349284488) (lf 1125974681820905480) (lf 12349284488) (lf 12349284488)) (node (lf 46734143692805) (lf 129755526299716) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986667575) (lf 9002920943954426413126) (lf 7986667575) (lf 7986667575)) (lf 878304192388087836)) (node (node (lf 3691307015) (lf 693631311784656908) (lf 3691307015) (lf 3691307015)) (node (lf 43435743043599) (lf 909809595483504662) (lf 43435743043599) (lf 43435743043599)) (lf 3285391) (lf 900827140072210486))) (node (node (node (lf 1543577607) (lf 6862999530218191224862) (lf 1543577607) (lf 1543577607)) (node (lf 103366442524836) (lf 7748308128972945932302) (lf 103366442524836) (lf 103366442524836)) (node (lf 1126020317460381850) (lf 9002902910864219226148) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342661)) (node (node (lf 81605370723237347941498886) (lf 639585917232857096) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8389107765) (lf 10067230742) (lf 8389107765) (lf 8389107765)) (node (lf 68727060930605) (lf 1107993268392067122) (lf 68727060930605) (lf 68727060930605)) (lf 3441021)) (node (node (lf 8043618171440365453450) (lf 8707754990291166740488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5839052807) (lf 135253487173706) (lf 5839052807) (lf 5839052807)) (node (lf 16712114361) (lf 9076861044835752968266) (lf 16712114361) (lf 16712114361)) (lf 837759151492251678)) (node (node (lf 1342104577880981514) (lf 9224110704167666089996) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1728595) (lf 84665751093274) (lf 1728595) (lf 1728595)) (lf 3408145) (lf 1135014320964337722))) (node (node (node (lf 92919001391241) (lf 6863008546213539004462) (lf 92919001391241) (lf 92919001391241)) (node (lf 135802505322647) (lf 882783596853903374) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523604055) (lf 1107975676206366756) (lf 8523604055) (lf 8523604055)) (lf 3195219)) (node (node (lf 82209907429036952849055752) (lf 115457848393736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341883) (lf 11006263332) (lf 8523341883) (lf 8523341883)) (node (lf 69826438094895) (lf 1108000964973576242) (lf 69826438094895) (lf 69826438094895)) (lf 810737552788455440)) (node (node (lf 86441664369572614550798358) (lf 78074720927756) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1486230763086635018) (lf 693636808537489430) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9372076526007534436538) (lf 9076897092324469669996) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 783720904101576748)) (node (node (lf 130304812884109) (lf 76973196328972) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470319301) (lf 7748515301152875118618) (lf 134704470319301) (lf 134704470319301)) (lf 3375389) (lf 963883583041880142))) (node (node (node (lf 614411) (lf 1056878) (lf 614411) (lf 614411)) (node (lf 12416639129) (lf 7453367389375915655182) (lf 12416639129) (lf 12416639129)) (node (lf 1941733) (lf 1126007667169984550) (lf 1941733) (lf 1941733)) (lf 3490145)) (node (node (lf 47832446984199) (lf 738665108229881864) (lf 47832446984199) (lf 47832446984199)) (node (lf 1056817) (lf 901158) (lf 1056817) (lf 1056817)) (node (lf 66528305913909) (lf 909834884250943556) (lf 66528305913909) (lf 66528305913909)) (lf 900809545872900120)) (node (node (lf 1315075283132653572) (lf 107761535320076) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 44535388872717) (lf 1107967979624382486) (lf 44535388872717) (lf 44535388872717)) (lf 115457138711704186097745982) (lf 963877534318641198)) (node (node (lf 11812593806) (lf 9076689873965052117004) (lf 11812593806) (lf 11812593806)) (node (lf 135254360342678) (lf 1062934181837635610) (lf 135254360342678) (lf 135254360342678)) (lf 3457321) (lf 1144052856904466556)))) (node (node (node (node (lf 2483101701) (lf 6715326497336932417564) (lf 2483101701) (lf 2483101701)) (node (lf 168228903354419) (lf 115458251046926) (lf 168228903354419) (lf 168228903354419)) (node (lf 12765696389844703002698) (lf 945846087204618276) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3375425)) (node (node (lf 6346382602072256233604) (lf 630578717172793352) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 138001528610971) (lf 1062927584767868942) (lf 138001528610971) (lf 138001528610971)) (node (lf 16174882985) (lf 1126029657402867750) (lf 16174882985) (lf 16174882985)) (lf 3424633)) (node (node (lf 50031738724379) (lf 945830694041829384) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463588810756) (lf 137452107808836) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 135805995245751) (lf 9224317901636362715206) (lf 135805995245751) (lf 135805995245751)) (lf 954852741669879836)) (node (node (lf 31338833174565) (lf 7748326142271943819276) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 9003074039953478221846) (lf 113813078204559) (lf 113813078204559)) (lf 3350935) (lf 1135007172595253302))) (node (node (node (lf 2617368583) (lf 7600878300367170224158) (lf 2617368583) (lf 2617368583)) (node (lf 1499191) (lf 7231817309306648477710) (lf 1499191) (lf 1499191)) (node (lf 1794205) (lf 8707773020082839044132) (lf 1794205) (lf 1794205)) (lf 3539273)) (node (node (lf 113810124972175) (lf 7748272096877392019464) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107381) (lf 90170288537626) (lf 12685107381) (lf 12685107381)) (node (lf 1639378441399271468) (lf 1062958370958917682) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3359103)) (node (node (lf 1279055281669775386) (lf 8707773004689676255240) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 117661167575234) (lf 134154512400466) (lf 117661167575234) (lf 117661167575234)) (node (lf 69827377979451) (lf 1126010965705211978) (lf 69827377979451) (lf 69827377979451)) (lf 963877533244899358)) (node (node (lf 1417261) (lf 909804095509151756) (lf 1417261) (lf 1417261)) (node (lf 185823505580115) (lf 1062934181702844442) (lf 185823505580115) (lf 185823505580115)) (lf 3293463) (lf 954873085252239432))) (node (node (node (lf 900812294115631236) (lf 7822239241346715402292) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 135252682399894) (lf 78072707858446) (lf 135252682399894) (lf 135252682399894)) (node (lf 8523603999) (lf 111055640870950) (lf 8523603999) (lf 8523603999)) (lf 3342675)) (node (node (lf 96766755192968) (lf 135249057988616) (lf 96766755192968) (lf 96766755192968)) (node (lf 8523341871) (lf 115459727441956) (lf 8523341871) (lf 8523341871)) (node (lf 13577380161132188794928) (lf 134148204118066) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 918823943845543952)) (node (node (lf 855771350710796430) (lf 7231763265011608305676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 129207314800843) (lf 738672804811276310) (lf 129207314800843) (lf 129207314800843)) (lf 14020102025499227619388) (lf 927836092177694764)) (node (node (lf 1062952877965025420) (lf 7305793435686459179020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106587159) (lf 9076680874462378754074) (lf 48934106587159) (lf 48934106587159)) (lf 3490077) (lf 1080980469741125716))) (node (node (node (lf 10403045515) (lf 1125984577425514522) (lf 10403045515) (lf 10403045515)) (node (lf 16711622837) (lf 9076680867865308987406) (lf 16711622837) (lf 16711622837)) (node (lf 16443613413) (lf 1098987168514752550) (lf 16443613413) (lf 16443613413)) (lf 3424615)) (node (node (lf 118207768879251) (lf 738665113061720072) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564849) (lf 13153894450) (lf 1564849) (lf 1564849)) (node (lf 1675407238955171892) (lf 9076743947946906239044) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 963877532842246168)) (node (node (lf 8412490009117514285188) (lf 129751768203276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980293) (lf 1107967979624480790) (lf 13758980293) (lf 13758980293)) (lf 140204511772862) (lf 837768497676632116)) (node (node (lf 7583703087) (lf 909804097925365772) (lf 7583703087) (lf 7583703087)) (node (lf 5973385289) (lf 1125984577426145306) (lf 5973385289) (lf 5973385289)) (lf 3260715) (lf 5829873772398985314328))))))
set_option maxRecDepth 524288 in
private def p25262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157e2c3855e8ac7161c2b1455d8b0e15722b0c5870ac1178631585e08c3b19e4331458f8c3a163a309c61d0c25175630e85d48b8318742e045d38cde174a2dfc66f0b7d16be33785ae8c9f1a4432746058d221812333c6a10ccd18ee350863a8cd71ad4335464d8d6a193224bc6c1092d19a636086688ceb1a2434a45d18d121742339c69b0d0916b634d85ac8b571a9c2d5440b8d4a102a338c6a50d25125e33e84968ccf19fc24b44658cf61192313c67508c9189633984648b3b19c4232440b8cce102a17cc62705f1163631282f8800b1634002458f8b3a0012228c58f0009107e2c384510a7a107a301c3090c05055e0b4815682b305a40ac4e25861238ca6edc30d1c49374e15b8e268d1f0c2471840d582de0352314c3091ba50ca6184832886cf0c341b3432786120c9a196c30906590f1e18783c6878b0c3c1e243c3861e0f0a192c30906490cfe185833e867b0c2c19e43c9861e0f221e5c30f07950d8e186836286d70c341b54365861a0d921b4c30d06d105fe0b8817e88df0394237418182e206020bec17102f9060e0b881828c470c2434741a383460be431185f58d4217d230fc2230c1e06ea30dc2f908ca376c314429b85f20a6c30d861e9c7f187c17c4dc585f218ac3144d83844606f4307cdc50c1d07e603c80d9014507de0fb82ff03f11ab60368d828c93152435686488b2b165400246ab805238522dac66f0b6919b634486aa883f107c2ba866d0cf21b1271ec0751c7710741ad4da780ee369a71cc5490d160f0271bc0e302b6041a098c0a1026203126e1c0771b85360e0a7803d0b6702e40028d830b6518fe0b5826d021d173608783450c7e173226ec58b09b9136e0ff84da9c6b0af42b0468f805a11ec3474e3389020ca2718c481065938be18983ad06f938b60b582af023e04fa715c16f0112050a714c16b0572021c0a14e278b0e13e42b14d8f845a2c02094c0051b1e04a2712c07d06c91aa60f386a88c7f18ac31f40d584120ed406a4e0380f6380a711c4e31c4311e423a486f9c1620c42b1484b861600b41a5832890930af42b1813f10631aec2efc6790bbd20be242847490472124418882f024a208a424c84b109204744374e1f861611d26b0c30b01ca139c6b046978d2e137a425c11f0236212a70ec2971b2538660b58e189c3710040b582711c33043c2ec813e9c0301fc7004e1784d605ac204810a8b9317242fbc6910bed38260b68e089c2b038c6f54e1385f2043431185c78d42171a30bc6c10c2d194632881409c231a8c2e5c6790b95383e0ff84de9c1b020400c4e0b857a050a6fdc4f51bf516e623280d50cea168e2d185b88bc71b042f14e09821e17640a14e07890e141a6f9c4171be538160b8848703011a3e1a78328846305ac11845d98bb21ad42e244cf8b461a3a049c0930031132e26784670995380e07380188c7b1a4431e4e0181c600626ffc07d003137f604180189bf70adc2b14df98d3a1ace35a86b29bef009c19086370bde05ea31ac66f0c69169e2d385cc9beb01c41ab4df3852a364a6f8c3c10cb7001432d86890b2937be0ad81349bdb0a5443545a98d4a16a2402c3ef06811a7e073807f0031168620b83be8a5b19440a140b185f2188c2d0869f0a5902be05880af100937ae03d80189bd30c2421c843b0659204e40580ad1025188631082f89bcf1254563432b86120caa6f2c1710361378e4b98493130937862498b1c9bbf01ec04f4ddd89d214826edc5a70cf537660b889708cef168434f465188ca176435a8670827b372c09e45a58b4a19dc2324607857612e40e5837d0c0e19e432846bf8d821afa2ddc6a70b75313e6278419188d375e1df8dd5825e19642e7c69b0b9d374e23d832a8c8712ac26646158c8616ea118c1430462176c35086149ba313a423a4dcf895611dc23a4dcd895611d26e5c5df05f216943134dc985c60a82322c3c10c8a16ea6e3c5d11b8b1a242ff4dc386ae37066bc81ba9b7f120423a4dbd86120062321c6a70c8536ee1ac8db98bfa1962356c66f0d5936de24789809b670af46d94db58d3616ca30dc6c10c3515e62c285789b67161c17c81430c4236c635a85d88d53162c26e869785f21a3c34886248b2f000c09785d10b2e191c1ad468b8cb2198634d86a88cbb121c23a46538d8219822cdc68b0d82194a1a0c30b068113fe32e84ff0b361a5a340c6a50d0116f634485bc9b5f36141ad45918b2200126d6c07706b635e40de4dab80de07a40de4d8f9b06173a301c0791b1d167e2cf86029b5318042ccc0050b3616626d3c35b1af2359a2d8c6a70b6136961f781068c8b1a9c32b45fd8d3619122c9c5fd02ee164c2f445ef8b3e17ba6d1c30d00620e0c1964da18bca17e26cfc62d0ca935ae0028d6b02f536761108d9b9b220efa6ccc66f0cb9365e344865a9b2b0d242514d938782088c6c8c65d0cde18426c7c0310031363612682228c1318242f2c6a50bc9362e11682209b131a243074d8786b2361600286451b071a6c2c84d8180f203226bfc07706b135f601381769af735cc18e4d798c0235de33786489aeb0dc41ac4d738c8218b6352862c9ae301e406c80c89adf05e46b6c0051ad71794352858c9ad301e400c4d6780e606f26b2c0730c0206f26b1c69b0bf911be237846d1ac30fbc1e545f18d4e17c26afc07303d606f21ddc3dd0775) (q (ReplayFast.packedGroup 6 0x1c6f74e35806238d27c0c38306c93dfe2768f349efb0fb41a04f7b805235a2345c3bf0d16151a253c34908f6129a7bcc3e51b253dde0018f5a8c13000c30482209eeb14c42834ec582823b142ed4f73857a157a7b8c02f03aa060a7b7c41b078107861a6833c83bb077418181e09e9f01041cb8f4f0b21116e185830d07410b7622e845b0e7e0bd43f54159815a0b740ac462586de18927b6c2710a553dae20d83be839b074c0e683069ed30ef46cfcd9f063d3d9e163809e9ecb02041cf83669ec712bc6e84f6187c60ef27afcf5f07320e6c65d4f5f99960e5c6604f5d85ea0592060c20f018203727adc3d11e953d660c1827b02fd3b3e0bf82c50301274676789d09eab105c7aa4e81885e3a027abc39906b53d561ad8f539b720f027a8c6311e9f17f46fa4f4d84220b041834f4b9e8a0c827a4c65f07793d1e037858e9e8b367c1df4f43885e0da27a0c3711df1147628e8e989e7f022c25c8f3d828220c42b041018202044a79dc21b01c13ce61f983408bb317640854f3788fa05f2743c38f1d0d3cd621d844107913cce05380a10426037a153c03d0b6216ec05c8e2701f90a9614a8299158508f615282fb054d08ee11e8301047520863098220903f071c77a457785c215da401c82101da200a400c81f01de200202ec0d900b93cc635d85df027d03560a080d50b461772797c03302fd3cb66cc83be9e570a640de4f298496087a793c3ef07953c9620e82991b4d3c8e0e38e6883f300a40fc4f218bca05e278fc419077d3c762fe8f1b80ea0d6a78cc02706393c5e1e8831e9e2b362410f4dc180ee37046bf4e1d88363872789c08308620da2421c5b50171201e421883b01e2201a707c0751c1d194615e80890ca13c4601383209e1f18b42fc4f0d9b3e0ef2734c0771cd13c2e0138d7a9e13184c6c54f0788fe11d2734ce6906ad3c1618e8d731df13c0e6d481bc9e03053c05c4eff8cda152277ec171090611d277dc6b30b39025603f8133012a0312342c6850c013be603b8356811f0194047435d86ba00626cdcd9b043d204e0e185e510253bde255865c9deb01a40dc4ef380d20a5430f4ef180660ca2777c05b0502045a776c4ed0866039c1e44eeb841e0382774c039008623a272cc2931cb13b9e35986209dcb0dc41908359079a10341e44ee39b5206ea770c47d035e3adc763817e9dbf03945be4edd88fa11d276dc43301ce3a0276cc3931009380e1878e028d3f0c3c34f4ed782c6032a76ac2c504160c1a769cda903713b46126821e9d9f0dd41b889cc9d9b0f4457c4eb986ea0dc44dd4e7d9d7218c42fe8357072639f41a04ecb800a18b47554ec9830205fc11281bf043e183c0dc4ec7842a1382762c6770a5d3b0e0df817e9ce30f947384e43805e06bc1a68e429d8317f41ac4ebf835a3af61198e049d7700bc6b44eb986360d0c19f8e7d87ba39f275bc47d035e0d342534eb5877a3ace1a183dd067d39a6734864a9d63008447b4eaf91e20a4c4824e61869e3982754c3ef1d513ab601080370b213aae1b883209d5310947404ea7806e3a962c88e7b0bfa37ea751c2231d4336242ca40a99196008456c40a58152001c0524e9f89da10941e44e9d8aa60bbc2c14e9b8526088a74cc2790a713a5e12782229d2b358c0dd425f8376183c110425d84be0bf412e4e9385263632748c0a104160b2c0ed4e8f88f60d241944e499c920c82746c6010c6a35dc745c31d1bf737ec1ab4e899d060f22743c03106513a161e38e8380120cb2740c4ed079539fe316831c9cfb0ef432c86550bfa18b41ab8dfb063539ee724831c9cf3089410f4e7786b639d66dc83be9c43139471045b58b6a1802725c24f1c9539ce1e683be9ce3094c02180fc9cdf124c736c48b15ed39ae1a0833f07260d0c6bd83569cd3167c0dc4e6786920cf2719c1a11c6539960f781b89cc7122c5ba4e61805a18a201dc03b11c9397e1ab84d1097939761ee8e569cb716ec07e4e59849a360a72bc349067d395625384a31ca70a0c29c4e51861211ec23a4e4f9ae60d5a726c027003e241a725c22d043d392631680049c8f07140bd4e4583d206e2721c0d900bd18f607d85bd0b29189e2cc8611043d0a7e14e829e868b189c31e8344853f0a7c1834e418d3a1acc2af4e35871a0cb2047c0cf011d38ce00f81769c630d6c713c3dd1c2b0e4c1a04e0f88320cf419f839307ba0d6c6dc86889c1700dc2cc4dfb86860e4c19e4dbd89ca159c2aa4db3845a21be10f86098c1205ea34ac0770d292126149861e905f18c433984be9027008c0bb46c180f600c46de46b58612139441746a7852608840dd8225037e060a26cc3d1077912ee2ac84d909751a4618581710d211a961de8d9f064119760b884e50cb91a861858e148d370dd41ab469588320a4c1ad82230d27184c3254691805e3852344c41907811a166bb835a8b9b101c2e6452d82d614b209ec16b027919fe0b5886e84630ad411844038806382233ec16b109102be05788128cf705ac6d9463f880618fa26dc58b09b519e62c38e348cdf16246fd46638b16383a315c16b1c1514be2c4852e8a531624294414182d6050209fc16b027d050e0b581428aeb16142ba45778b0a15da068c16f01a1034e0b780d28a57162429540d782de035a26fc58b09bd043e0b6810e821705b4085410982da0422086c16d0219) (ReplayFast.packedGroup 6 0x42be23e90ad88ee2b82855c47d154d42a614a81bc988711f462150a788fa4242852c47d15b940ee039903aa14711dc55a50a1965e0394558509f9592039c5974aa7954e039456f4ab59676039455a509d81ce2b7a84dcb3b01ce2b32559d09b15660394552509b8232039c559509988ee2b3284bc47708f22d1a84acac901c62ac26ddc075083236ec78fc3d11e3d16be2d785eca12701ac7244c4388f2310a848c47915c9423e23c8ad0a11b0f44199508b88f22cd2844d0731355421e0128970a10b071c0dd508381ca2aaa83fd07701ca41fa840c02300d2070c6b5507f88f22ae2559cab301c62b2a4b6c97d01ca25b283ec47b13c541ee23b8b06a0f3039c4e9507788f22cfa83ac479161502461b4836d012141ce0118ad8a0e30f44585506f87a23d82836c3791c9119a6033858e866f19a42b04333866e0ccc7b4506b92fe009458b506987a22d1a833c3d1130541060a79040a0cb11f45535063881a0da2830c0e31581417e57a847f15f141760bd905b845a2be282cc0670b3119a635886690841415e0328598a0ab04bc2e98610a0a701cc1498836a0a311f456b504f84fe08e2826c02715ad412e0138ad4a093009c5725047886a0daa2f4c5590bd141160e28d6a9c8b1804722482185262082821cbe1052632e272dc24b0445182e72d860aa0830a5c6ea45c58cd6171281fc0d9013d40f655580e3158540ee14981baa0732a9c81bc0e3157d40d655c80e315a13c367868f10a0672b340718ab4a063038c567436787a20d9a76fcedf19a54066246849515ed13fe1e884fe9e8b0f447a246578cae364c2dd812101f90266004800f2032026479950198012003c0519019014140be61a848f181140b66c48f289d2312345a546af8c261aba02ec0d90012017230bc41900ea3e7a02ec05d0c2e017a0fcc0d90012003c74881f8a057123459e5029964e122c595502580864092813c01f11a140960f58ed2a0470f445945021891a2c6280fc3d11e914076178816286cf003c233836b06ce10341b68f4aa0371234571465b808a196c7b04ec19d8218c280cc09d2031026604c9019887e3ec280bc09f0892028a80ac5ed1bf718d46bb8dfb1e31404e0e2817b0bda404631a8d99201f3ad418f500d87de0cfa805c3dd1f9140262499007891e2a8a802c48f153d400e10a821b0145400653083d114b53ffe2458a5e80c300241a680609ffb0b140ed4ffb86060b1c16280df013d19ce02285988bd305ec25f86730bd136466c883bc9ff312545424e15887e029a431c2930c263e3407b82229073385478d48379d420882414c2931b41209e1718306903b209c414881d023e20e2414c1251051209e4138863023a20da7fbc637063d3c561e38439079517ae0bc8f150bd5073e0eb81cf060d3fd62b885229fe7106470783bf0686367a7a2cf45063d3fc620c82931b393fbe20c835889ff08b401383bd09fe19542f2862d02f612e478843318cbe18dc1de8331063d3fb67f48a609fd7124c5514fd580863f527f4c48f15413f9e1168a709fcb28547f1c48f14453f8624a8fdf891e2a227eeca15091e293a7edc48b14c53f6621c844106d13f5e7ea865f0d113f5603a858e9fa7106478d4a8d89262a32768c22d1da13f462068fb09f9f0e4c0f04f439efe3d0a7e5c077000a16642f286011f953f361a18e129d1b3a340ca81b89f8b3f1410f4fcb80ee07140dc818902ed3f261a6833e9b0f106403a8d869e5308b47944fc7852a36827c7c07305263a846c54da1838a36847c74fc5847e14927e1c2931b153f06308840d0c6a0da41b68f109f7f088c2a4823f0ae2149a7dec22d1f770a5c20d8d9c9f6f10347db4fb988760daa7a4c04507c63e347a44fb786da0da27cfc65b077d1a9e03986a684e305b4138420982de0822103c16f040d02c60b680b09e9f01c47a74f8980de3e222e6c16d0b990ff613183fc9cb301cc72c467f80fa3e7a26ec2bd0cfd07fe0ff84dc9f2f008c7cb4f8382e23e0a047c01d011d3cfe15d8f3e80bb00a402e467d8b0e19f27c8c4ad1f210b7622a82dc9edb10247b64fb581ca3c9a7c0c07d1f01040613b81009e8712bc7a145c38906170a7b8c4831ee13ece17a857e9f430bd40b34e8789023a1a089c28502253bc62448ef08c2f0a0408941f3841607ca2e1c02f03aa05fa26ec4d109b911961828303046d0ff616f83fd01e214540c2810d04aa185c2e1404d809a0ecc7d084649c270fcc19f4697804a3922138c40904e2384a1dac4ed08e9082610483b50d2d081e103804b04da17de2c685f7034920a608d882889ff08b427f83bc9f6301f41b4454b8a9639427d7c03d1b5d3eb627583ed07953eae256807d07120da27d4cda91de93e9e0d7817e9f4b11e429884a29f4711e429884a49ea73d4c1ac40b184e210240584fa18b4e043a2bbc45f0aed3906720852e9cb307ac72c4f9f870600c46f483689c7701d414b841d1c7615cc3244f9d887636f27cdc33d06820d0c1ee8f689f333e645724f1d9e3a19627ccc3d115b13e5e0e181769c8b01bc722408d82d605bc034808c9f2b09f408b437d8046009c1be4f9380da163a7c8c38106d13e3e0e2860903753e36039858e9b4336840bd4f8b858a08da783c4e31e0d3e2642181bc9bab3dbc20d8dd49f0f01dc7654f85895613942b285549f0707743ae4def8012))) (q (ReplayFast.packedGroup 6 0x38c0988ab317e2423a5cdc13106362e6c23b903297372e6c013813106362acc23c8ab917e30f441169012973704c483246418c82038c0728bf08c832d6c0738b9a86370c6c3208efd045a41fc1e88ff0a0ff04c48518efd0c8204c485f4efd8636190477e90c9215d3bf609890aa8c830c6c85380271dfa190484b4efd826241fa6afc29300e6167c6af913c9887122c573431b9886424488183d11dfa0c6c30982931b1642ba77ed09122060f44621846908ce005c5988efd15ba009c88bc22d104243aa881cc43212d424662181312145310e621912f08fa424218dc467001e197c31b83bf06360ef2848d1172122009c039829321aa42cc0e286010c3e16640cb9102a1232b8c0398293091e42441e8913d0cbe43ac1de802107ba3f24465513d8b3e06f40f78a46a25f04c48978173215544be0988aa7217e41fa896cda91b55310e62180272149310e09890a100e60a4c8968c4307a243ac899859f0c2606f4111819115e144b61498073038a435430f8af10c0242b60cb8598a13b039455b4f9388f2304a7a0c03f1f25284612586268bf700944d842a7891e312a098ca11203244bc508847d215a44f4508813108fa42742fd8abf052601cc896824b09260a9c5738a1307da445c1a08add07262b8c7a08d791abd17ee23e8a1102622b7a153c1e9029e36ac15385faa27b2844828513b80e60a4c89cc24b1d451ab60f486aca25f11f456d512d942211f456a5125867e12842924d658b3207bc6b2510b879a0c7a876c14f05263e22862c373140141d684e8baea08b07140dc4db3891e2cf2508d0c5008641d48228db31422009c50b80751d4a0dc483d50c594222baa50bca17222e2c0a83ac0271b6601b45088b09222641ea822ca112215391e7a08d731d5536ce50881312189284683a80271b6641145088e46a117009c7c7504580863e3a790c19b1e41391e23b8af49b67284409884772135284683a80271b6641d487680e721664114845822d004e391c892807702622842892d125226e2eea892d117147943b683a90b3026241d4822908b21da3f9488b8077213d43b60139075045a391c84590ed226e04c484f50eda0ea4114845813106a6445c8768a429b67092c0e28db2a08b00f4116802700de411287ccb3d01ce2b3a845d0b302624064563901901ce2c8a83bc1ef0d5941d683a9077211601cc0219097004e44b2845d09720ee43e48978a15222e422a78cc42507aa0f0a727ce4f1e31422e845807506e237ec892513786e237ea89ac1ef037944be84b806d004e00f4896c599224b180486a5123891e334a83bd08f0262039c83b4a11a13e445c50850ed81ce2cbc88b8a1e826311dc0984f1d8686383a760d05504452fde7608320826311f40988027225d04c623e813090733c7478f43678832197c325868907ba20e20fcc48f17ed04c689190ed224a0d9c1db80eb01d244b487580771cfa163c1b68373006e00240078a2112fe23640fc80d9026144ce2c790eaa1db43b4891512588fa4492418c8310cf144c621a8368a24b44940139130a24b4494899913508ee0d9c5985135a22e0d9c23b8a20a2674494876d12d007a43b2898c477225f0d9c570512d87a20d9c84b512b88ee2c92894c24b18f5449e23b8d12a24b11dc891c36720322c92890c06712c1447e620848f181544762478c8a8777197c31b8e49063e0db41a18369067e10341dd4e458b32391288dc48f13e544660218e4886cf11f41b3511788ce44560078fb886370f74206833f06d20d0c1b6831a8c830dc43205113838a3b4a888c0d9014144162af88310c553e8621490f09da700f40f78ed286cf0d9c1b88fa12216441483a510f891e2b3a886c48f16110d9e7d0904d1f42442c581907506ce0f441cf90eb21a2285a885d019160105de23c8b2907a240642338adb16422b1c01390e1038a01cc2f6860102ee06e40c48aeea213123c5754c05891e301262fcc5f220f123c66550cd891e2b527e5c48f19813e8623e8fa1219a0dc47e5910587a201dc73e4fcba19a429c013910300863f2a881c47915f13e8686690191f4244060218aee9f43406456d90f7004e08b47d050ff825e03d41114e7f8ba204ba320cfef1c1e19041a18e7ea1fb383c01b834d122543ee2478b4aa1f3406487bc479165143d61a68e0ea19b11f486650f38526357a878c38706d1438e0a78dd69f6f3edc19050cda1c64332877c0eb046143b67a390eb8cbe18dc8074c35891e30d2871d0e321cd43a62478bb2a1cf2b54872c48f15c5438e1e8901908ce009c27f83dd21c618d4870831f06860cfc59050e3845a391e2f68e46a1c3003c31a8d9921bf3c447dbcfb7077d08c608c80e88253053c01e829300e6166409486010c2240ec1118221038e08c286ec03d1f25436e09183c0a1b311e468b4231848608c286bc479186d43560e2903aa1a711e465050d1807a3d1a867c2ef0b01433623c8b4b091e2be27dccf65073e3ee26bac075083235d27f7c0751fdd432e1e89096a1930dc46dd5083a1062c12863c02312ed431658280e715852f265e48cc6a18711e464550c188f234ea5e4c0e7179142fe8598ab2a17b2ab40728b14a1772aa40728af2a0c3418455450b988f611dc58b50b787c61a2285acaf301ce2b02859c1c521630a4c81d860f8c1e362a7d0c1c500ee35aa2abcfa10aad) (q (ReplayFast.packedGroup 6 0x19028b2c1c500e63b4a0c1c18322c7443457550db89162c22809c48b161914262848b369d1b123c64244bfa02643e20c1d0db097e060c8b29163049e3a3424590f8a2cf2d0c0738ad2a2cb12fc0c18027215a123c87c5163a1b612fc0c18027216a046486a80730c02166489b803d15e228541cf8afb02ee0d028b0c39f0681427684e8b3ca1c3122c55b50db897e2acc0c18027215a42ea82ed0db1ce13a9e036803d029e3a9c2ca4e8d838a01cc42444bf897e124c7464fc789162d2a746ce6d097d14262458b32897f3a3425f850922793a3625f8afb0a13060c0e280150262005c23a84e309d2009c0078509091e2fc47468fc71f72288a284c183038a0054098801708ea138c27480270a123f1c8b090e10bda41728b0c0150262005c23a84e31d993f1e59c8b35045a3f1a284c37100ee3b3473e44bf897e44f4284515d891e34f289ec48f1699142657d84bf8306009c25f8509215b071486a807305261804856861e8a13060c01381c5227a123c8ae8f9b17e214245994bf180de2fc28aec183004e07142478131079a0f442368ef3049621bc11291531695456e1129152a27b060c746c1c5004e0dc403b8e8d1d4912fe89e84be9cff01b401e814f1cfe165289ec183004e04c441490b321aa089430086351b3244f41e6900ea27b11b48a98af8919311b42988ddd0a9a141a25fc183004e12fc7cd83931c8e2bc41cf88c921d514261cf8a22897f11b40c1802702620f341e884bf15f22bc425785310a1208947e38afc8bd308942f4512f8a623e94343c4a90432138225fc183038a11b4013813106e201dc6fd8af90bda1a1c0bd9037097d416601290589e670f3c30d4ec9891630520c1cec903062b52753c5bd01f902661c380989acb0a6420d8f6f1c7219646b184d51acd310e2228f328307310c7648ea709660024770912f03062bdc0398aeb0526285446680211ac941fe010907ea25f060c1cf8af722b63ce48ae507f806e04c4004907e9acb00d46b24ffb8c0244f20c1d12f15ee2bac83084b30262005c00a8009001e285403781ef1dc223340108ead1da6358c0df81c7091606f40c18f5912e62bec14a8ffb04722bf42578e22a25f04c483080eb073e44bc7cd802122bf44fc466512f801e04c457b83cd07a22be4560912f22bb122c57d512f873e3ee423685310a0a10ac2238364919341848688a14918f231c07188c89d4f310c764912f15e23a9c8308131001235d4323864b1b12167c3538aea9d4f2bc41b880eb026244fc75388cca2b70edc118515987ca364474b515580e201ac4ae512f9d922b52753c07700423a9a881c4e322a5439614b82229dfb43d447b4ec99886440c764848f1de6123c08c90e51dfa12bc0fb8ab7047a2c245a78a230526124c20d81e9169a216c1af8f389dfb123c0988017002a11d48978b4f1dfa2d2c27191549dfb0f4477e512f89d24552872c39f156e3ce48aa5031863a10341b683649de740c455b4ec9826243946219103091e0edc0758043096600240748b09225e092c0108ef3144601bc0f485991d9217cc8abc19b03313bce007839f1f72450c2578981169e071c779515589262d328a9c5310a1140f632c903d0cbd45462498b0ca207453c1b884b3091e01dc881912ea29f123c59948ff87ba3f2447f514d89c614c4290514b891e3102621d14b18862bca83fc07320fd452e6218db2a27f06bc1a6913f00c145267e481771681451e2458c94a28b14c428484430a0d450e1c3842b06c945061a6805ca27f044c2544c4381ca310c55b848f2175310e0738c43159e404e24790b49887310c259913f15ee44bc010849320262d3289fc0090966439c770848f119a0084466807315d604c401b800920fd44f630886a69887310c85a80e7221d310e07284b30012310c5538ab106e201d485d91031dc2231a881c02100723a92621c4b31886440c010912f80122b8c77088daa207310c881512b89262cda881c4b300122b8c5998ee106e201d475388da9887310c01084b300124334770848f1199310e259800921ee0dc403a8e6b1d4a0fb401b804318863b8446650f7891e2bc2809c015002e04c400484eb07da11d419f834120260d0c1cf835f07860f3418f86310c6e358c30990dd0d4e293a5aec49316b9435e2498bc09d170dc403a8e8aa19f060476782388d271a4c74b50bf852a2f12857c39f03c142ae03b8ea4a14f123c5ab4bc3891e122c5e140f3825e03cc11150a3806e010c485509985de0962848c525219e1482847c021006e41fe75685951ac63624353507b8aa241c61748582846b08d40c15065873237d2828c4af1f41404e2369012a07b358c30986a69cd70dc403a8e6aa06f156481b43b5895e0ed281bc2250a15404e19f834106860e7c1af8a71078643441e68ff686370e6483b417787e60fb40744131a0320c6c895901902620c6c5c5901301c611f40bb901920260c6c0988b8b01c62b1c86490f6a027406418d8131155d2e2e55780e516452d665ac80e301ca2f925accb5901ce2e2a77ec41b0ab60a643454a17891e34721ddc47d21ad0c6e098831b207a0c6c83d831b0262420c23c8b0b20e243245818a1700da0eec01f8aea9c8b122c4914b9b972e123c5b743bb9736009c233800f0b1e0eea5f8c03f1c892e6e828831b86362e6c071909917360c6c23e9037004e) (ReplayFast.packedGroup 6 0x124c89e469586e6270a07fc41905261a547138d9280c344fc7e481af01fe0182486ce6d15f5217e27191448463123c4a5419180ea01b45474065832203ac1188064897f00847054065897e217c73a84ad222a005400b81311ec601940c89167143e41d414a803d00de009c2cc90f90c0244d225fc0650322143425f811920fe243273ac06503062cea486d149121a38c624789469bdb053c0974aa786e63a9242fc85f00ca06440758131154e009c0109075227e235a553c0650262060c84d8dcd22ce427c0c8829500ee147c85a4a29883239d47f748eb808600f452e485fa1de0642320c61306cd147e021913889af010c89d41f9806e3ab42ca8df10b9e362487f40e9a2b6088204cc4190c3501960c884d7002a04c400b81f908ea138c18883db032203ac07480650a3e217c6f68aa70132123c320485f80860264320451f94520054098801708ea138c07588eb00ee23545788b351f9244fc12583d10a3e08ec56e822d10bd23ae475804315e23b346d3ce771f3501960c880eb01d20054098801703f211d42718049006e369c6f680650133003c6a44065a22a060c5108065013225fa6f6c183001e163c8758d4920d1369e6d390f71665369e00a8131002e07e423a84e3032203ac0748a29006e01dc475c8eb0b1e2cd46cfc3d121d528a600a8131002e11d427184e901d6060c0078b4916a60f446a48b3921d601dc73e858f06e600f401b8987145245044704d49870a2ace2158368954f4454463496d86e639f2475c4170c37163c30d48c780de288a0fcc19103f2135e013802109ad186e6f8864b1c6107e60fc8191026209546e684ad118e08a414a848f0c362bc2463c8db169e2ccc7e4841700ee2bdc1ee80431be1186e20b807709a60f741a0839306b636b432384d51dfd18661b7861a89af03ac09884d7091e457c56a44d795c644fc46d425787a2403a0fcc18303f2064401b8255095a095c125848f16660b6603b82951d45095e5788af7052a105c03b8ead1ac617f433084d684ab060c6a441f983f22d3c114c48f15f907e6255886b15e906460c18131002e0054004800f03220094013802103f22a9c4b68ab503aa170c7b88f5904aa3c1c1148e1311ae08e402c8f6684ab04c40c8818303f22ad46e68ab3004e2a9c01084ad04523ce45a183931e8242ea114c131227e23aa0fcc1f90322095c00a8131002e11d427484e3000600941148e13004235320fcc1910006009400a8131002e095c23a84e909c608a40108027091e2b8c0fc88da845314348308af907a22bf414b841b1f763dac6eb82290cb2197c2e78613025a088c16c82550c32177c315868a84af06440108027118e095c1188e131a9b123c1a688da918f060c09890392066231c6e684ad212a3bcc83081eb03f2038c79c8ad30726105c14a8dac83f304c489f4191832242ec247909c832307e40988017002a064423a84e909c63fdc8b68e130686353441c90fb1e8935361a18d4d1bda44546d34d4d86863d1241cc3d11f7906460c1846d1a9a3fdc8b68f391c260fcc1a18257032212b484885311b3d06461c98ff71a9a20e40c8914e9073123c5a74257a2da3ce41f98ff7023235340c1883904ad45b61188ff6a06b14c48484ff7a2ea4182269c417078238e432c85fd09a60d6a6a6c18309563526320886b891e2d12320c18315e907e68b68131002e00548bc8f39072607e4320847509d22acc5a1886b222a45dc50f486b83224282320c1f922f23ce48b6818310d61904256839f1a9245dc54c4641a2da45e479c839303f221ac3208f411a99064671e864b0b3e06427a0d0a1213a07ac7924d4d891e3532435c1f922da060c255885b891e351a0fcd1791c260d0c79c839322da04c400b801503f211d427484e310d644548ba8da710b645dc5124da796a628a41e88f411fed367e8348b491b3e3daa435c31107b6038c21b8da71bda106c14b9035166a0f4411e886aa06b04c400491711c7a2b94323864b1b12167c3534ded967245c45a94da781c62b4c0718ac9206a105c1e8823d1bd907e68bc8f3922da060c0fc8da7095a0e7c5a491771441369e8b6917903f23ce41c980e31b4e453c098800908323c6c325859f0322192c2cf86471b121a9c5744da78726369a8c0c48f17fd369e5698ac91b4e105c325917f80ee0d6a6d3c59f15a6064456441f99e720e4c07181830262005c00a8f63095607e40c1829316622d1420c81eb1b4d45f60c982229b9b005c00a84e91b9945e61189178a2f73c748b85179a2ea45b28bbc03f052a01bc8965175891e3bca0c8c61300ee0a542c78223032206f25cec48f173945ce1ee82251f8945b68b6917320c242ec709834307e63ce407181830262005c00a8257107211d42718f4595fa2be442dc41b1e8920e61cf84ad06be327c64c8a5d047a07dc14981ef0836216a12bc3930262005c00a825708ea138c41c4257872611b441c85310a4a148412b8580a2e708c4830517187a2367c78f44d7837a152426b835aa2df1064647483995fa2bc457c841b107139de20b83931ced45b60c18131002e0054274847509562bd27fec2131ff945ae0f581c500e606e2795c0731e5545a62458c64a23b447469d51478926123c6a550d7a28e324a745c6370c963a2a69fc48f1a7d2f0e2478d3296bb2f0c86b8bfc96af2d745ab4641891e)))) (q (q (ReplayFast.packedGroup 6 0x44748a0856510522502485c30b09d2302c48581711b9e3b82623c2930496123c11186111b320ef41ee8fc9128130c626b8af0982706bc015818090530d34897461f804e20a423c861f07a2445a414c02709d2304c87583cd07a2187c8a99141044a159426b8829190d304e013861318263f0c30f4c138c260a4c11082252289187e0398f45191514b61ef80f30a5a11f486c9127216630c2296c3df01e614b46188c79049601cc14984d70036008430f89328a5b0f7c079802709ae31e227fc48f1a2904a63098e9a81e713fc094852d01e51cc632f86371f6d03ce23c847d08d612bc8bc8c1307a203cc03e9087188d175624789b481e70c3483f8019003603ca296c02709fe04a423b8479095e45e429680630baa43ac1e884d721a629848898c9a8bab43742c7804311d642cc530452d895e45e4013852d07a2135c5308c9b22ca434a094c4ff095e0c346e881710022218c39884f10baa350c1e691410aca04a40128d1b091e315268dc4af1a3504a626b8a470252303a2eac4af061a3744431801109d2009c07983cd22a64504112856500e60a4c414822111d63a82079c4af21d61754309807305261a947c6836d20c603ca398c1710e62304c1e88d43895e218c0088171188e009462a848f1a373e844d34c55895e3e844da4c47a1d6135c6af8c109827304c2478c548e63046407584af10c6058400883b7004e14b41e881f709ae3284800814f03de1cc2296c027095e43ac623852c90c700447dc452da1ba12bc26b86a506da411a27fc30d095e13fc32e902f09fe11e427480270a5a0f348a99141044a159426b882918f514b6013830d095e13fc71080110d4a0db4214836889ff14b423e84fe8d4b0c8435288630c6d311e149822d1b3a3f046c545458cbe18dc86f452d895e0c346e8817109ff40dc1e884ff181208b414990b31b3a42c463d840d03863eac4de44ff8086422c81744998a62138c14b841b1ed63eec32c865f044a19843098f750446156411f8ff50a89019e14b841b1ed63eec32c865f044a173c3098f710446092c4de806701e619a21efc3df169e0f7c296847708f211f48208d1b1a86311c69c84ff07ba1262820c47908fa119c820449988d20cfc24c9090a08346146b28549004e45e48ba803d1f1d0f7e296847d07be410486088391881410623c850d22760f448c48d2887bf14b423e848f07be4102861c3d116694106861883918150f7e23b847908fa119c1ef4fed8c1a088a1efc48f230e45e414b848f08360edc7f683df20020f7403690409fdb0a5c20d90e30d163fb42ad8a5ca30f302441c8c7e8a5b14b45a7852d16660a5c20d850d22760f341e891870d5e462614b8ca10086092c0398d8302a207a41ee91611541461e3578d28a2770a5c20d8f6b0cbe184c111824b18fa438c52f839f03c22444039913aa1c70a5c20d806d21c514b62968228a2eb123c5324d65891e32a2296c52d07a20f3420d82971aca2cd4357c4e322a64504112855904421abc2a34e0d861a38326b2c297091e106c1e680eb1aca0f741ef84e3213314c48a985250a4209cc84c43df87a20edc63f8fc922c2244c800802100da07e2095ca65073e320a07bc3e107be106c14b8f6b1f761a2c32c86550cbe161c15b85cf0c5a184c11180f701ea19a4095452d8a5a45d2353c01b0d4d46162478c828a93123c60b452d87ba123c2968c831f92245c010886321d514b620d82971ed619646b186610a921354795412b9bae04ac0018321063e0eb42964c3b990630ec7948d2ea3070e7c19e517981023ee28bac48f1aca2bf2898c29701e53dd62718f74a08f31fc7b28a608c87159432143898012003c1c44f69804e3da232bc4af2261182e2579046824701141f1824f1ece195c09381230c163a5a32bc04507c6195c1e040f982d205b407c5171891e34828b6c9c718263dc464d50ff892243fa8b3c41706e237028afc48f164d45262468c64a0ff452483f915b891a2bda8a4c49520fd3b0e2568e228cd3009433445178a2e144483082228c3f187c0d78ec2a27700840fc507fa0fe44ea8a0c4e30a62141289fc4d718fd44a68948b8c9ef336243368f79044144ee593848f15dd40de81b8d28a07303d47b75037891e31fa7bcd0370a8d37561278f788d8740e411145799a52388c695415180e6106c14c8f6f1baa38e432c865f02a2054c2e78d631f1a15e409681bb004a1b0c15c8db1028544e60d785c2a22b34542478c78a213106c68d50ff891a2d3287bc493092a2caa83fc3b720fd16fe02185bf0b3143be2478c6698472b9c2458c22a177123c52a4e1587a2369a1c4cfab0712075470a4d49895a352285ac4e32069427e63290958916319a790cf210ca941fe0328b0900ca442283dc06503062c1a83ac48f19b541863578548a0bb01c42cc50398a261522626cc4d0916312a819c4931c9516fe1f285bea01f0bd42c145bf8b7e366482e4ff780da3ef614b851e9e8b0a4c28f40659e8a124c7a280652279392e2478c569b230f941e88d911c953e6e707834d12293d9e1f2824f0b2a37c42de8d8901fa049474b4f4580ca24327a0c295007a3c1e0f7806f1e053bfe14a803d00de3bce7508e969d5b005c00a8ea389ca373a73bc5510aaa0ba41504e758aca41ec7c24e278aca142a0f8c14f03e220ca705c03f1e8d364e2478d54951f) (q (ReplayFast.packedGroup 6 0x54207bcf611042197a079c48d182103a603380f308f2138c0398f49052619cc1e6861101d103ce033901f1d21019e03380eb04ba03dc23c80f30036009c0109029061604841f2824f1c3a124c093812b01fe3bdc770848b122103fe07f8c0a824f0c2c08c80eb15fa1394257865d08ea218c0b0828d148d0486075825d15f60c2c01080270036092c090835d0526123c0938ef71dc2253a093c119076e08f421b8867083610646a2412184960084013801b20fe08c47258319062e05c4094848f129d03ce07b806701e607e409382930242375420c848b191104ae08c83b7047a10dc64782930832219a093c12107ca093c753830b024e12bc71088631ffd049e09083e5049e3a9c70e812b00e607847b38037122d04861f280430b7e3d9c3088e970242049c32241f989ae01cc1498315191a10640fc8f9a862b0a4c039830b062a103420d8cab095e3884008886306d6298c1c9907719450c5673f81f914c642bc48a428d829e1cd20fdc48f1ab9054e6b68e3281ef019c0fd83d102a603dc010831507a20a321ddc47d20790d7607f8c44851b2bec118c24b0526123c11186111b320ef4805894e81ef054c0fd83d101ee019c7f98231062a135c646423187a20c541e884af09ae01cc14986a506da3d94531803d029e08c46eb8fd113910a2611683d11e52242c30980630a8908c633490ea82a707ec1e880670462000c00d802700420c546408c39127a092c23e8152846307ec1e88067062a135c6404121808639c40908f6683f7019c7e38b5082530c2c0f0834d06ba21a207bc06701e604a400d8025004e008407b83d103f60a24118847d062a351481e8f1e85130094013802103f6006c18583b709de08c40b8847d08ea12b47708b4f09162552118c29322b2316a0fdc41b052e438c7b58dd50cbe184c111824b14c630544e48e43122903de0338b5107ca093c70e80f6825303cc18583b700ce13bc0fd812907a245ec118817108fa11d428483d100ce12b4144828d062b0a4c8ac428d9aba123c655428987a2019c20d829722761a2c8ac848f0ab63272118c29322b2135c60a41fb80ce04a441c8d9109ae32aa094c06702520f941278e1d09ae32a2094c4d7194d03de6b28d5a81e740a4033c06709d203cc07b8027004204a423c8531051a07ec11883711aea28a432383cd1b12365c8a991730d1108c623c82311052243a118c30b1dee3bf20fdc47909d2092c1448419049607ec2b28479105208c2146c28d04962bba146c47909d210640fd8565164a0a261b88d751452191c1e68d891cf2454a0fdc47922823dd41e682251b3504a607b8021004e006c079812903f60a2423e84771f2643246074289883201d41ef8f1f0cb236642fe8ffb06b63f3c47b41fb849603fa094c0f70042009c01280f303f604a463f89bd1812242486481af0b8631ea0fdc47d08ee0eec8648c328253092c0108027003603cc0fd8f1f0252197a0fdc075186e24ec0a9c1af02fe06fc42440f780ce03cc07b847902a63fcc1e685672281054e07580f300ce03dc880853108f213a47eb861707ba0f346ee852522a615ec139825881ef03cc07b917b083201d40a98fd707ba3f240fd829303f109be0b88dce83f7135c4894153808643f207bc0f301ee44fc1e890c91e3e185c32a8043006e18b46048c7b12120c840d783730b8626f207bc41900ea03dc1e88f1f045a185c32a8d9d121600dc2f28671051a0a24443888902f205ec27e826f0402068a07bcc7f0086408c30b406780ce03cc0fd83150042054c07b84790932102c24c868907ba3f24470440b8cb2197c6b185fd0c261064205449988f21064296415381e6019c18a81fb083214348648f1f0cb2197c6b185fd0c26054c205847d08ee314a205c02100ea0d6c1c981e10d4e240a0a9cf1f0cbe184c14b8e5b02a503de5a98025083201d414b80f706323fbc32385d11b12365c0979039044503de07b8fbb145238741128371049645b218ac41900ea45ec18a847909c612641e691530d5e08944858afc862b102c5a941fb883201d4013831503f611e4271853109320f348a986af044a242c2698917006e12fc5088fd689a73f241a683dd09523c84344449988f2126430b8043006e43d448b4315804e45ea0fdc02700ea0c541e7840b112e225465480430496147c4858fd70b320a34144822707ba0f842f685f31f92254c0d08e33033207ec30c8d868817106403a82970a3e07e41efd0f512250c5620c8075077e185c32c865f0086173c30991311951019e079861f00cd054e20c829700ea0f4478f8dbb0d1603dc7dd8dd70caa0c542c384f51c3a134c0b4815301da102c333862480cf10641ef806708f22cb4296c499079a1aba033c02500ce0eec296406787a2432478f865f0c26019c111821f052e089461d8d271ee227e2033c0eb049644a46418067181114b60108025003630dc4fa8d2f12760a5c0d7817f0b8606fc8b38d2287bf106403a852d07be0f4478f86170cb2197c02185cf0c2644c4641461f8c3e03ca357c4790d5d28461ee86111f89187e01380750c3e0f7c296c47909c6106403a852d079a454c112890b19061abe14b86ae9217010c508452d893214b230fc02707a220e4296c6170086320a1efcd2f1f7a31fa079c3df01e614b430f90a50c3e30c400d80211216123c62383cd07a2) (ReplayFast.packedGroup 6 0x361477c464588f612a231ec37317ed085e10b80e08c4b0a6414a8baa8c3f11f47d3461989561382305c2fb046d0416176810502c1173615c82af10a117162e28be3221234422e2c5c51a3e10745f245c58832105c5f445c1861a37f2210c3550b3a19ac21045bf848e160a2dec6f30dea00622ddc2cb03b116c639b8739003116b66fc852e8af321d443983d110f1155e16382368a8b00fc82b452d88fa304a1efc3d507bd136e26781eb09b513be139882689bb3a4c0398ea089a734fc64744bf80da37b224cc499097e106420d8cf8897f340420e8cf289332f845eb841717a910de21b8bb5175e105c5d64437989e107420d8c3c881732945e0841d19110f961f28c97177a107464243e587ca106c20b8bba87cb45bc5e243e395da0f867668af281bb086c06e43df89ce0f221e0c06b06e60d621ddc2e7054509e613982790a0d0ed611e82a305ce04d21b5c2bf046d08c61e88f6882fb0cac220832882a305c411d413983d207bc649412b83862fc2046d07f011a04ac238848f003600941868138825704ac0468025003641fc0b8830d091e04e66ff89808257019c0468025004e123c4da8231176504861e88730811b1254046848f02422c9c1e88043025644ca090c121095e11b4233808d0272123c249890b0a3e089414a8d5b228a357209cc48f025705c483f830d00c601a400c802f1301048e0f48bf1033206fc0cd817c8243457c021812107a244cc8bc812a824302340b8824b00860dac03781e917e2242c2cc81bf044a17cc0cc819b1e6d023624a8067011a048461a84af091e05445d98c59073e0a5428f806906ba26d2090c08d027230d2046c08d091e2c9c24780b9000e092c1da81230242197c31b8a2322c20e7c1ee833d07820d0c81843b5891e288c1cf8d4d06790dae1868493091e15e48bc836a8173092c02180b886d72a847118aa2811b1254046435d80f6450a18bc4ed1e3108c603d8230862b11e4414428d81063522104c58b04110256004809485130c341da4247861a3d8a113d0491635088e2c384dc83ff11e47ba41f988f245020dec02520e506d61d581fe8347020c32b41298106182a026c16f0099023683f808d025204e423884af1c1a05462478fdd22ee316209cd07f22f2019c12580eb0926123c7ee8c57176607a403791771b0631641438435010613a42ab8138825340bc046c08d22be0c3483f812908e2054400c412982520546031812282530c3483f801910c6123c46381238342092c01b84bf0a3e17b42f98e3303660662090c5ef0c2638cc0da822281f7123c46040b980de114448585f103d206640ba8bf08123123c49c408d80ce02340088063010601f40408091175228f44ca81c31da62f02048c06721d2242c112851f06a60c340338227045a123c14a809107ba0f945fe8bfb17fe388c23c88c88123010c2ca85bd0b1e197c12580671be218f41de80fd079e114c21085c5021d023683f8067024202340488c09148e2ea447b803d00de43440f08fc9182211442c8865f07260f740f785b11ac60f040de80b9081a03e6143814d027102460468121061a41fc00c8067205e03e424788ff012103e6238806900de28ec118895a8123019c83f8128811b0484186907f003211c4033812301f202341ee809100d2070c7e488b51da62442048cfc911e208c444f408d81f239b4186907f00320234186907f003211c404883d108d6019c1db8289007a01bc6f8840d21e2265444f89c903f2271a048c06721d63c34868836d156628f2046c46b011a070c437822b044e0894034847100ce03ac1db8151079e03ec01e85911be2024431e40fb879a400407d88b4811b019c1db824f02a20a241238243038601a401e90810b220014115821d0b5a358c2f281b7011a3e5c0f781e51116068a144ca3d200222d453181f99a9220a20a8c06900ce43ac786858f21a20de451e8d4911d503e6186907f003211c403380f902a20f740fc806f1f9222c444c8231885643c20fcc51f091e0a547e488a91f4225420a8d07f00ce04a4095c06f1fc504a612580430a3e11442478df1050e16ec20680fd029a04e45674127891e259a07dcfc908e611ac8a983f681f3092c02180fb07ba0f8419f834300d2420428f858f08a200142478e7b044e08ac14590eb0b7617941bb80f91f2e06747998fc910e103ee186907f003211c4125804300ce03ec1e78069038642042c88df10c7a089c11580918b5a103470c809082472bbc23880430512049c1ee83e5025215141e680eb024504a67a38a1a824f019c83f812700de286a093c24b0086147c2288df1050e16ec20680fd029a04e4563412396522cac239846b213103ee2a28f691e1a170430983ad01f6087c13485cc82430c3483f801908e245e48af917915dd03de1858d6881e707a46c140e98aca1542033c067092a03a407980f708fa008424a8121035e124448a4121803606040bf8225037e03fa07bc02709223052079c0e900ce12540918afa81d3019c074801b092a03dc079847d15e240f485b40ff852608843068d63207503de03380e9092a006c1f1830d01ee11e407981711ec61234652903d1edd03ce24a802701e503de03380e9092a0084013801b01ee244c47b83bb20dd03de186806701d2125400d850d008a0f8c825817108fa06bc7b18181044a03dc1e88ca9091a))) (q (q (ReplayFast.packedGroup 6 0x46c1574577802a004409982bb0972100c2b186b10d761afc2ef862b0e561c2438a845f05ae14fc2bb8575193e396466e462b8116050a0b1c2bf016203040b8847308d6058c0a845cd880627544e189fd14021254110864113e1155e23980b1018211ac0a8850504fe05c42ab45c5838a0a544d445bd82e207144db45039a0a0a54659450194120a544ea440382e209845d842ad823e0ab41e8889685a312542e242af82e22fe40e28bb4855b047c600829517a109f65f68bf3082e3002058c171047610f422380c108960b2412481710a0215ac2b380b1046d09ce38f83130e3509860e181c51341016e02d8de48163002c00880a708e20da4235832d08e600541e482fd060a098413d827d04e60a8c09b80b10ec61f34391808b12f625fc138c37112ed02c60058011014e05c421b83e5055e1c34393870b0dde1c4c38a85890402068416882ad0162094c13842af88d6002c19684990806038402482af0842140c3e886fb0b9a1e9408f8e1a8a070dcc1bc8b3088431d8404587c888070f940b8843708421b5436f86e10d8e1b4415c808b0342100a210c2af010f021c044875c855f25ec4c3841d12dd09260b881510492111c225856b055d092616280c108e611ac0b881638a0a09fc11b415d88d611c40b8816303b90306235847102e21104221872f02ba021406081dd058a058e262821503b1057621084390ebe1114221844108e200447ec800b08d605c40ae8151099a131427885031f160b1410a82fd04c209ec13e827303b202840b187230e521bbc3938249081216b42ae416389e216f431581630fe518ae27882228b7b005400580110e021c1415e85630d76177c0a08119023e0a842de4421888a11040b884b3127e0abe4a181dc82c705ac2398015002211c42c4840902c61f4c3f78753055e14ec2aa82a1023204d421089510fb10abe3f78015002205c415181370f6a10dc1f282af034238220b1c01500220af43158e090bb6177c2e386bb021619e4075853b054604dc0b189530f3a03b43a049538a7605c42a0843707ca06843a54951817e0e8a210c44f074e1082124c53b0a820a8c38a415d888a11040b8894303ba0574124870c9287002c008817101423ff4053415d88721d7c3978445088611c40088fd9079a05c40ee82490ed20af40ae475f802a05c41ef823a8e5f05c41ec823a81830924222870d08821d7404486d5127e10e43b1847108d6110c266800b0022029c00a894306e60d54637875f01821d5c0f48a7b017e1cbc09a811d17b1250e238846b0886110426680111fb22cc449fc24908861da4220875d08e211ac266891d896a1d94232c46509c1242624789e6849305c4124823a920705c40e1883198560dcc61f42518832105c418813e82bb089400a801102e227f44e189e5140226cc4ea890900ee3fc4013890b0bbe26844c686bb026a057409b8679057e14ec151424988e211ac2218441099a002c0088445014e10e47ec83cd044a005427883d51206092415482bf1b7a04dc128891d0fa61fbc3da808b023e268248ec1710ac61aec2ef890901161f34489c1c3086d094639187290e2a15045a442499206140c278847108d6110c22084cd088a05c411b826104f609f413989130e521c9c38586ef0e26161c15d8563040205b435b86bd1b8a19dc7b682510492318a489c171046e09cc13d890307aa140c278847108d6110c22084cd0016004422280a708723f641e682250572244c2b186bb0bbe242404587cd123a1f42489c7d30ea61e7c045818d1385240e281890309e2110c220800b00221114053817112260ae449f87d30fe6022c4a182bf046e0bf4130827d05421c1408c84091d89250e21c84430fde11043e983d5088a11c40088fd9002a36f409b87b50932047c1b8899c927f1104221844512260ae41ea850309e211c40058011014e10e47ec801502e212e43e687d1123a0afc6de81370f4a10dc2a0811f0392269248ec171046e0bf4130827d0df61024720853b0a820a8c3d2446582e21192489c72909721c6a484c9fd140227547f88140920711cc005846b07b20cb4223850491ff0c0c182823890cf040c433810691fb056c08148f380ee01a44df48c7918e232a464c8f3127e23f44a190b31239231e467822d11b922c62b5850a8b27164c0dd4849861e2122049c30b005205c430f847d035e0184049805f869a017a44fc49317bd225e5fa82951795225601f81e91f11222e2579178911311a4443cfb507de21ca43acf7707a22fda439c439078d20ae1c084811055172620b8f528097098c078804b021617240d24871805237aa434c15b1c6e040c433c277022d16be1a5900c811f16bc047448989123cba431c3ed1db520a62c7864b10520d6a415c3490649200e401882a8c2b13b41e1432380120c8a07ec61501f921461f68e56909313b46e74667861e199a321c47f0c85187e015861e809b101c0264839883a39fa414c0b51e05209e0f78f0290430e4c6d74739838642c239ac3cd17ed1cc60e181b88de712ac1848dbe8d3701ac34d46af87323f4a353c3cd1e2105e601381788d4b0e04712432386460f22345c01f034235ba342cd8b003e3a82314c3490c5119ce1a48e128ce30dd40f48f2284df13a4137466b86da3702333c4ed04dd197634281b8801b002c00684748caf00e40a9465580ee) (ReplayFast.packedGroup 6 0x10e422080b10e22005400882c102ba02140eb813505760eea1b5c00b08d6004423880a7099a1d6416ac1c313850aee05887830f220af429d829d1e7e19e43ac86bb02ba177c0428140857315543bf81370a822f12157c0b108e611ac285800b065a113421383e283af08f4239800b08d6004423884410872154417482a10582029c26689c282a302c40a881630492075c575424988e611ac2858af883af058c57a846b002211c41e68fd9088213340df8af915e20f54579903b08323cb4300416395ea11ac2388249099a2bac0abc1bf01620a4c11681570efe02140604151816211cc00a801108e205c40a8816303ae0774124815d05820abc21c8555026e2f145db8295045a1dfa157c4f10162002c235832d089a2b045758aed084e08b41f08786849313c40588473002a110479a838b07c62bac116878683af02c4235847112e6070c3ac8769045a13e46318761088213320b1caf5010a002c0088391014e06fc5758157816208b43c88711057a050c2ef86bb0cf20a54304860f03750546005846b002211c457a81510722029c0eb8157200613120abc0b108e60054235801115f22b042858507087204d409b82e70a6e0c1a0a8c0b108e60054235801108e22be4560850b088210e4266813701830b040ae40bd8ea619f438540b18aae005400880bd087611c40a881571f3a0afc05884730aa20ba41508135018207e4807415782c602f421d85570852055c12482bb055e0ae416a85410e460f9c08d836b0e810f9e05e843b04920ae416a85410aae1c8c0ab8011002a10a409b816302a213c41f384b30cf90f9e04283f685ab155c05e843b02c610a40ab824905760abc0428011002a04dc2398f350f621c5416a83e7070a0fde0e3840287cf05c448942d58f6200540058011023a0dac2d842af8022005409b872b0fe21ee408f8541055d0aee1248557017a10ec21482b90a7e14f43d842b982c6055c00880150aae02f421d8429026e11cc79a8171055e0ae43d881c7038610dc1c28c52857305c40e1829318490abe0b882ae8493055c00880150aae02f421d8429026e058c05881710e521ed43f7811f04921fd42a182af83862ed2124c0b101821f8c05e843b0fde004400a8557085204dc2398f350f6a1ca408f889707721f9c23581510a0a09fc0b885190c1615fa0abc011002a155c05e843b085204dc0b184731e6a02c4060846b02a2141412487290fc61ed43f782b9023e050444b82af0bae10441dc85430bc61f9c3fa851907ee15fc7d980eb059e055c3a142498aae02f421d842901820aec12487ab0fba047c2a082ae8577004400a8557017a10ec214813702c611cc79a81710e2a1c8c2a082af04c20e441c384370526071466e42af802200542ab80bd087610a409b8163055e0e444d2424982c60aec05e843b08e602c4060846b02a2141413f81710492140c11b82fb07ce150429f87410fe20b5408d857f0282146428d85d70fca1e742f1845901ea055a1f3c17108e602c4060846b02a2141413f82490a0608dc17d81630576155c05e843b08521ec439b853d08a604743dc81410afe175c28685190a36194c3d68795077203d41fc83e68a07092405e843b0a06150429f836b0fe1140e2ab80bd087610a43d8853d0f720dae17a85808493058c15d815109e244120b1c0bd0876155c0a884f1016209243b4836b02c510a600a801108510dae05880bd08e6030423581510a0a09fc238817106d63e720b1c0150022058c3ad8429857e0ed20b1c7630e1a15047b986bb0bbe38b205ec55701620924060800b08d611c4196844d099a058c05e875d0ed21c343ad855f01121b5421484b503661d92214c4290a060dcc2b88cdd19920a642158bcc8ae30a541498bf9085634e2214c429085a15c42bb829317b20dcc5f5457799660dcc664457186f20dd4657829317a9157e12480b1017a1da42ab870d057a058c3ad80c10eba11c423584cd00160044053844d065a0544278855f0a763dcc35d85df028224742e6455f857a14041308119085605042ef86bb0abe0a544e842618436277414989a484370a6414a8996817b058c238846b049202c4266800b0022155c05380c1089a0cb405e87290fa61ed4045821b08ca10ac2148261053216f2232c171038a26ac1b889ae84c305c41308992843714042e6842d080502f60b1847108d6092405884cd001600442ab80a702e215c43d280bd0436140431582950386308210dc0bd02c615c42ab800b0022092405381c70f4a05c42e285bc817b058c2b887a50aae1c6c11280c101620544278800b00220924053847108d61334226840d0aee10b405e84b708ca1f3a0d9c21b09c102f6201811b0e763d742e680870dbe02f40d987708b9b0a4c4ea457188e211ac12480b1099a002c0088557014e0304226832d044a12e42b88425085210b448189a113aa0a4c2e6457182a213c425c8225018202c42ab800b00220924053847108d61334226840d02c615dc2b8832d0d7e190438a808b13aa418411046418a02240c2158299080515de15d847308e2154c2bb814d0c8212e42b186bb0bbe1afc363872b0f72022c28046c789720aec29f8715011605044ea822100e6415235fc62b1412022c38a46418f4a1f5429f862b038e16f2315c1710a02070c6294577802a004409985770e361e943ea873b0a7e)) (q (ReplayFast.packedGroup 6 0x4f439482b70e4a02f4008847104123f6422084390e36073c39183af05f60c0c1808de50c46083434686b30ac2158c2a0822d0e2a15dc1608244841b198c0fa870e841311cc235850b0521073e392871b075e02c4388813d0e520adc05e8473001611ac0088471052213c428585070ac610e414186b9039e15542a882e91e9a0c1c053870d041a070c38784db1385073e21c847100223f6400a81ce827b02c438880bd002a0044238843d088e0da415d813d052215b40e7c28f020304dc080413d88d6002c2218447065a1c7c0588015087a1c8c238801106d211cc1e48711033605c42b7856b09920a3c1f181bf042204dc0ec84990142009c1398d7d019a1c642f380590b56231c01c8052817b02c42398015001611ac008847102e202f421e8443088e0f241b4832d01a21c4438f870b0e361c8c15d817504ce1c34166828f026e1c541f282ab033a04f414587250b1608240e786cb099e084c2c681db0ad615e2145c2cd02e213040f3c21503b5073e1d784de827b0a2c0e740d188d6002c2218447065a02c400a8473087a0f240f3878701a20c0c09e85670ad20b0e58b9069167504f621e80b10f16110c3c3846b0016111c196801508e200441b4847307920a3c09b877f0932047c09e41e7887a0aec0f382c3051d079e00a82bb087a004409b81e68577159c2b48291960e08b45a341e788d6002c2218447065a11c4008843d06d211cc00a83c9020215ac0cf82a502a21eac3d8827d158a0f44565419f961e08b45a94151854a1ec420e841b165d04065668b311692107415287b081a311ac0058443088e0cb4058801508e2004421e836908e60f243c3878b01a204dc3bf811f0202126409ec2ad0ad62b32080c56915990346058800b087a111c008817105860a3c2b481db014e1d640e1897e817b02c400a800b08d60044238815102023f642208439027a0a1c05e87910e221d243c1878b057a05ac0ce819f03420a440f3823d051e046409a82c1029a13340538759038627f40a083550bba22543c285a301a2259405f86d683cf02c43c8858708e611c429d85510ac20ba435e8dc503ce07d43b6429181621c4417f8303051e03061508119057502f609e810108721104238815108d602f40ce819f02ea030426687690e1a1d742c382b702d60dac174829106060a3c150853b0232158435d86bd0bbe37140a081e701121d5c10786d486d71d8c3b4847308e21dac2a8853d047a337408c822d0cf90a4615b82e909c207d43b28757075e07ac35440c188e60054005801108e20b040ae828f010a028429d855104260ba418382a1023204d4060822d04560a440a082230bb619dc807850d0a6a14a43f942918e52158435b8677201e143429a85290e4d030606087290b0e0adc2b086b303ea1c3c0f581e7111a1882060c16b056a05042ef8db10d7619e40fa877903d6079c4478620817b11cc23887530e160adc05e80c1048a0b04147853b0aa2158417486bb0542177c08c8140851f005400883b4848b002c235801108e2133405389d4818302140e180c10e8904f6080843902a202c42398015002211c42aa8137027a1d243a9870b0e961d4408f854117a602f611680bc827b004421c847108e6155422080b1001611ac0ce819f027a1334053824502ea0a443ad42458efe1d640e18500827b067c0ce8439016204f43c887110efe0af4147828b048904f62208439033a067c09e829103e606243b742918022005421c813708e211cc2aa82ab048a0a4c14a8ad2848b004400a813708e211cc2aa81cf048a161c14787230a8215844488ee6851f161c0b586210d6636c433c8299027d091639487ef02d6047c716887d1b95073e147829117a504f616782fb02ba02140088015026e11c423985550162073c3c887290f6a1fbc15a811f027a220414a887c839f004400a81370162161c33d87110e2a1c8c15b85410ac21af46e28891052621fa080c1510162073c0808787045a44320c2cdc905421e6417281850ee904060e780b1002a11cc0808b0703162bfc1e88b050792109c212823d161e0a943da84f90efd062e005846b07160cb2080c1cf0162002c239846b0a1605440088471045a1e4438887490b0e0af4279819d033e06843c7818b0efa147474c851b0f1214343c983f908ae040408c82930efe372411e8551087637a412282c1099a029c8354245845a3e3c26b886f008e070c1f481430bc21992080c16b016204fc70c85df0de20be408082e10e65062e0cf819d02d60af42c38245031619ec17c80230bbe3e3c09f41f3841607d20e7c0b1001611cc235850b02a200440b88879168e2c2c43d80bd033a067c0d088dd039e1c44394871f02ea08ac6e9870d0d7a371416781e705161c3c38a81f304160b040ec83912221073e058847308d6142c0d088dd1cc22c6c0cf819d10f62c2c5a3887902e20dac3c887e302ea08ac3b483bb027e176c2ef85c705f218fc167824503ce0a2c382879f0ef21ed413b820b0582073c0ec43bb82320a4c3da82c105423724172879f030a1de21b5c87b10f219f411182bd00e60a4c0e185630d7a37140f381b70c0217fc82c8d89092a010c6c68b2915722d4415cc34d1c2502f60b887530e1602f41118119052602140e1874b0e8a0b0415082ff03b1075e058879108e600540088471088210e43c5836b0572) (ReplayFast.packedGroup 6 0x1124220809b071a062c2858787050e0b041f181bb1b86076c30085f90726082c6bb86811b021db472f81e914e106760b884b303ba02c4005846b0f0603441b88791096a1e3410a81db05960b040c58de915fd062e3bf87110f2211cc00a801108e21e2c09b8555023e15045e9413d80ae04f40c58975033712cc0e483751f05062e09e80570966034406b410f883a043a068c00b002205c422580a701420b34068413d888e035a087c2990f61035e058847308d6043c2858057096605c458581c5027a156c27c819f0ec2077471a8aff02c62c0c06b837108761f220b1c01108e23e8209ec0b108e611ac2858b0b096600540b887e30ed2077471a8aff07a22c1479a83c90fa6108c1b88b02821f015c0088471079a3f642208439021e2c0c0ab8aff07a604f4582855b082e1fba0abc077038a0dc408087d30f9a18c42a08e94821f11c40088fd9021e2c0c09e8439079a015c06bc47308e22c3c57f81c501ad04f61ec8b0a821f10e4220847100223f641e6805708e605c427881c515d62c0c0cf80770aaa0a1c0dd86010bf218d42f28e33118e04043118afe8203009c75540d78aaa01dc013828703763c3c75540d38142034610981da812f123c65a4059816211cc23588b080af02c4239801508d60044238817100ae04ec2228449087e112c28583c906d2016426284cd042a06fc2dd8085012e0514068878b01a6035c59a80ff88322b4206bccd501fe2fca069c057089202c409d8445087e112c239846b0a1611c402c84cd037e05c426282150b76021404b814501a21e0c36b83b100160cb400a83c90f0e0f8c3c884f30f1e12743a4819d0342035c2db864d1c5e126c3c040d188e200441b48473002a0f24235800b065a03441168b0515fe2c0c561841907a21f72068c47100220da4239801507922cd45688b3f08321fbc3e686e7056e158c1d886b90c9e0dec03b8b0b15a240ec14980bd8c02174c096405980ae11cc222846b0162112c285829100ae112421f8473088a00541e4846b00160cb4058844b0a160b0c3c340578162002c235801102e202f409e80d100ae034c087878702ae08440ee81db1c6a0c041608de5020210ec3c180a100b21e041898b1682af02c402b810f002a11cc235813d01a2142c0698791017a1d640e181571e6a2d1c3c3800b08d613cc3c784a106560b0a0abc00b0022029c4bf410f81a604f406880b100ae1e4415e844108721e2c08080c10eb2070c0a185df0d7619e429d853d051e1e4c17d858082031e2c3c88473002a0044238877f0aaa04dc08f854117f1034e02b813d01a211ac23880d3088210e42668101018311cc23882c1051e154417480c0820302c402b813d01a211c406984390f1600443c88473002a1dfc2aa8137023e15048c081d681a704f406880b100ae1e4405e847308d611c40b8850b03161e1c08782110202076406982fb02ae13143c1849d093e1e3c3c081f509e60c4c3b68c7303d6341a0abc0b108e6005479a843b070a016a080c0b10f0e11ac3c88471010a0e44262849d0201043e05880570f0e11ac09e80d10f2202f423884c70eb212740e181018f1e13cc11140d382e2084416081d880b71e2c2398015002211c43bf8555026e0ab424c4057827a034405e80b108e611ac238805701a61314220850b00b5034e0058015016204f406880bd002211c40b8820905223f64220843907b2034c053821103b60b046de810081a72c5c598897f03860dcc7c1405b88e60054235801108e205c426284c708823cd421d8391070a08440ec82c10aaa04dc0cf82a502a21ed43d587b109f209f202bc13d01a202f410c80d3021e0a0402d8de50f8a015c24e87f3080a09ac37582b502e2055c297869d1b62050c7158e29010a1f4c3b484c303b9055e375800b002208b427b87e308821f4c050808912e9043e09e80d101a602f410c82b5016211cc235870504d2066c6f28049093a1fcc2838409052238640878e090b96070c35187690a5e130c0ab910d02c5066e09e80d301a21c1413480b1017a11cc235827505061e7c3f985070812066c5858af90496093470b8e110a55066e116916281a7161c05e8219027a0ad406880b1093a127c0e787c301a6066c35b86b90d76171c32785df04061f44220820909861d9c0e181428407177c15a816b075a1694101837b028238bc20a87e108721fb2101c08501121ba410b804900ae1c0c134810e83370ad4005846b002211c46e986790ac61f8429d822d1fb2110421c83290fa21fb42a087b3051e0b0426685770489034e09e82b501a202f40cd846107fe101c3f087030872110414087ed0fa2379402480570dd2022406986790ac614ec2a0822d0f660914160828e81a7022435c86bb0b46193c2ef80d301ae0df40a0806f0406047c2c941cf856a19bc0e786bb080a102420085df0dee1ef414084411bca1eec02b8e2b0db504f605e80b10e2204f41068729093a127c3938719080a073a106c0bd027a08340588711002a002c008843d088e0a2c053870d0576070c147813704c21c52106c0b10e22127424f87270e3210140e787290ade15b414841cf84d619bc27a85ac827b02c438880bd08e60054235801108e205c409e8729039e131426384411e6a10ec1c283910422142c38f872303b213e41608555026e1c5413e8541052633920e7c0b10e22))))) (q (q (q (ReplayFast.packedGroup 6 0x514044844d070e016c1c880b1029205c4239846b0a1638d407f87e308e210dc2a882e905420c0c160876109c207d43ef8775096e07ac6284157816205c402b80d708e611ac28580891c6a03fc0ab87ab030a2b5c1498abe830b05c402b80d7016211cc235850b011238d407f81570f5610ec3e4842d085606140c5829515d1062e0b88c1d18420dc460c4185818205c402b80d7016204f4239846b0a16022471a80ff0fc60adc38f8085023205042ef86bb02ae1eac2598679052a2b5a0abc00b0022035c044813d0876029c058814902e2015c239846b0a1638d407f80c10fc613d43f0871f02d60adc2c3808508e20b0404384c5093a1d3c1338185023210b40a082a30bbe0b3c17282f903c61dd20a4c05702e22b5206bc0c100ae11cc00a83c9084e109411e80d70f6a13e43d540d782e2035a044c0b1001604f40b1847308d6142c060805708e205c40a4843b1bd203fc3f1871f0f9210840ab8587056e13d40b5808902ba13143f086e105f60b0424e8f3b0f561d3c024826703e61dd416981fd0bed0526058813d08e611ac28580c100ae05c4226814502921f8c38f82b702ae12cc1c28adf04a22b720abc05702e207740a187608293030402b817109f203fc1c581dd02861da20a2c7ef09f21f7209ec46b00ae002c0b88449065a2b642398015087e0f24235800b08920cb4058850b00ae05c40ab80ff0f921f741b9816308e2004421f844906d2015c23981710292051409e416380ae37620abc471002210fc224836902a3015c0b88adc8183030402b80b108e60054005846b002211c40b88447087a110c225832d06d21e2c1e4878701fe159c2b680d3886e0a3c09b40c180ae02c42398015001611ac0b880c10a161e1c0698449087e0cb41e480fe827b39dc21b40d3816203043c3847308d6142c02b800b02e2034c09e81511bd2109407f4151818202c400a878708e611ac285805702e20f2422680ff07160e340ee875902872b840e38970827b02c400a878708e611ac285879100ae05c411e813d0792113407f838b15d2015c0b88ae50ab62b8209ec057001611ac0b88de9084e03fa069c0b1001603043c3847308d6142c02b81710efe034c6f480ff084a109c06bc62501ad03fe7cc8ade81af05c461282931769034e058877f0e221e4402b8473002a004423881710f1604dc2aa811f0a822ed2060c057016211cc00a801108e205c421c844501821dfc0c581370aaa0a4c14a8bb4818302c42228711088210e43c8846b08e2034c25980c10999034e05884450e2211043c18057001600440b880870eb2029c25c808b1365021e005801102e2077416080d280b711cc00a801108e205c409b8555086d015e0588473002a002c235801108e205c402b84b301ae021c07f81c50eb2077402d8439088211147ec878b0f06028410981db05821dfc09b855505260a545f78bc506e22f8419483d306920b4202dc17100ae12cc04380b101fe07143ac81dd010a1e44239801508d6142c3c38e35027a1e0c21d8f350892026c1c383e30e221b5c15e805b0582076c17f820b042a0a843b6878d023207a406a413d88d605c402b84b3010e02c407f81c50eb2077471a8787010a1e4406b836d096a1e3410a81db05520b2c16087110efe0a4c14a81410bb6177c31d86bb1ee613cc3c7849d09361d243c0831307fe0eb41a381a1055e2ee207fc08700ae12cc058800b08d600442388171088e10f422180d10f060da419681dd0eb20724232408781ae08b4058847308d6021c22384410492142c87d408780ae071406b822d096602c4239800b08d6021c068813d02860cb42858b1b06e203fc2068dc105260a54568842d033d03fe02b80d7045a11cc25980d1016211ac285800b065a2c6c1b88015089a0f243e6814501fe2cfa0a1c13d00ae12cc04380d1010a035c115822d08e6002c008847102e20f3421c8445014e028410981db058215540a1837102ae1f4c882871a8287004400a8445087204dc1a9814307b20f5458f81511589050e0088015088a10e409b835301ae08b40a183d316a6054456841439a1a043c5ee413d80ae12cc04380d101ae08b4239800b002211c40b8813d087211147ec80a70142084c0ed82c10aaa2cd40088015088a10e409b84711fb20f545648151167104f602b84b3010e034406b822d016211cc005846b08e205c4196850b166a089c57c8fb1085642b4568408780ae071406b822d096602c4239800b08d605c40ee8f8302c61da425a87650286021c196850b13060de458d408782e212cc0ee84450e1a11c40088fd91f0625ec04386d51e76188c09e414382e2015c25981dd038a3e0c06b81630ed208ac11680b103360dc40ce8439088a1d8c38681430bbe1aec7b9853b052a14f43ad876b05d216020cec473001611ac196850b13d1058e02b800b08d60044238843d08860da4196813d033609c209ec97b06f22c4a06bc01108e204f40b180d7088e10f41b48b0282c704f402b84b3016205c40b181c50eb207741c38b0282c7015c25980b102e2058c06881dd038a1d620b1c0b10f0604f402b84b308e6002c23581710f2212d425c878d0eb208540ee81db05960b040c584391bd2142c3c38b0315fe2c2c0b184230ab60f4466c413d827a015c25980b108e60054235817100ee07143ac81dd033a0db421d8f35088e) (q (ReplayFast.packedGroup 6 0xb7422c873c815b022c3a682070df1022e0b783fb0551014639f87cb0fd21f6c3eb86e50f821ebc390816908ba046c1ff820c809f0b840ec8565013a086416284e508fe141424e85c3029609fc10a8307093607e425984f10a760ba4173821305ca03a42068287061e005c185830d04fe0e841fa80d1020e0374089804f0aba1ac435b85e30b8e014439f87770f361b943f586ff08be03b40ac405180a21efc3cb86f907f2042a028c30b061a0fec077808b015e02b4028826d0219013e3e387f70ef61d543d087e90e0e013c1fe41d98aca12ac23f82ab0989027610c82e1058a139423f85650a0a09fc25582f9098a0c0c0ec809d03f2160a179c2f31da9076600b8013039a112417482f50265027600b801305fe0ba417a81d9013a04ca181c43b01d10be6255856509ca085414f842d0aa9034600980cb018e083c06842e18c8612ac2b282ab89ca07e421d8e74816b28f452a8a2f00ce295a057c0af0ffa1fe405a87fa811728d451c8a2f011628ca078c803100203d407887fe81df03bc07a80f1101620243ff82e1101903be40082f908b203bc1558815102e20642c283a902790be641f883d10820b8622a83a90b0e04f211bcef7046d0b7e0fc84bb1f4908c62c786390c9608c419842d7805203da168d0611d2d0b364cd89f5139e27c485989ac8597260c1168970857f15342a542bb8c6a366412b417180fa00bc0b8838900310ade1b98874856b412c57642af8862020c789846d0792111408742ad80de4112141c34905050326063901d01910aae40d80f5101d0aa61d9859c854b208c16b82e105be20d2027c04f00a21b22056c72d0da602b43a342a3960a2c2c1e88afe8433139423f8e26836314c42338fa5095208640d840e989ca12ac07442a189d60a0214ec3050a72119c058821909510a3e0408f4285170dc47858358850b0f64195428388f605f2140c0e5110d09f624283d709ce0c94191832a84e7163c6cf427182e23b72052c0a508961332135c021119a09a624788da84cb0c346ff425184a20094010889a84a3234400e897684932c5401088d6848b01c47ab423186720ee41ad422b8012086a113c4eb04370fb478a410b84ca03c4085421780fa4142109c2bf09dd08362c383a70ca1082627084a4840b11ec73084411095080e1e88027046208b418f90eb0c66184c33a821f0a1e13f2100c4af0d6907ce1b98e4e83cf0e3c31141d780de44d20e7c18301ed072e2248134836b08b401181c310dd06ce0f58ef4834b0e641b98df4833b17b40bc410f826a043c09b419b878e103439a418b88d23c520c2c42f079104fe5558293027d035e22b80d6827f176409f416b875613440da859b0739059e1a483d906fe0c920b1c39900e23eba0abc3d302ba055c19d8167065a3a24003846d02c5059e1e9815702ba0cec23384690792003c0b1c369074105761938325001211a41e4415787860f142348e8282a30d8c1b28467000e0cb20a4c47b1b2a394c2534145804a424a0a0c283060d04f60b58efb0cf104e623d8324822b0a1408a410f85ce059a082cdef1c01035e28a857481ab035461981c7135903560e281c313e1034e09c8a5a81a30afc1728306818336246cb866d04420efc27c85468163119c72a409b9b4610e47c0408b872a07ac6d640898042009444e408787de3f641e2405b994208b46324059892a331202bcb77091e2e8a00ac1c300463ea2008c10502c9002e005847100b2110c2358441002a016c266805702e22b8400a805b08e2004402c8fd90882015c0b881c70eba0dd456e400b8016004402c8441088a005402d8088802b016421c8015010e043c02c847100223f640a8408780b210e423984710886155402b817115d1005600a805908720044222813700ae05c455f405b88e2004402c8fd9088a110c2208439018211cc00a800b010e0b0414784b302ba14ec2a8808501420ba41508119026a016c4a8808b0e3a1ca438d8355089e0adc19b408b80b60164221844101820ad40a085dd0bbe193c35d86790fa61f641aa83a706f5016e02c8445088610e406087ef0e460adc79e405980ae11cc00a800b08d60044238817100b6111c21e844b065a0da41e4805901fe1f740458761059a026c2b480d103b9026e00a801102e2034a045c05b088e05c402b846b00160cb400a844b08e610f41e4805901fe1f2438f8011037e022c044c0a702c50166239801500b610f41e484710022111c1b4846b00160cb4225805702e2159c02c856d01a20a3c0ee8137086e1c8c3e687630f62022c232821b0d7d016e02b80b108e611ac0b8850b15ca02c409e847308d6142c060805702e2035c04480851c6a03fc3f1871f056e055c2268145070e016c0c2811902821774302809b051e0b043b080d50fbe12dc10281ca81ab11cc058846b0a1605c402b80d7027a022471a80ff01821f8c27a87e102ae0514226838700b6026c147830105821d8415b871f010a061408c81410bb617d424e849b0e9e1ef41338201034a012402881170df9026e060817100ae035c058800b027a11cc235850b011238d407f87e3056e1c7c0428185023205042ef86bb02ae0514226838700b60e440a480110a760a742b0809b0fbe03540d9809e81ab05c40f3409b810a05c425b87610136076c370820b01aa07a43ba418580ae035c09e80c102ae) (ReplayFast.packedGroup 6 0x128e0058e00893f002c350449d8016388a23ac00b0c050066005801882b3002c23a4101820218d40ac43f1838a07e21e5c18f032e17aa0c6c0271ade063431343ab86e64462155c62f0d060aaa0fcc371004e07e41e683ab1bee15641d4c22503fd0c961f880e507520f2a13cc00b08f20c3c6e8853109d2084c1f6914d0a4a15ec2a6827904b109f61a4847b07ae09f421d8324889f002c379416b889e05aa24cc0651795124624a8be488ff0fbc23f4489807239ea0acc07702b1121601f905c857f0dcc34b4275879a012a0d8c00b1d4506761e88027045a40440ce40dd845a11c205dc00b0612138c2988e230362191417e827504f6148c0ff82bf0b01024e0e28bf080bf00ac0d781e101263adc02f80bb01b90ea6005830f0752388c2a7914c88ff139c07288731ac111ce019828288e3007c0d0824b0bd511ae005830d1d85111e21283de8713002c1c44369888e0da2234c0770036186a1e2c3ef01ca0f12233cf790b29119626a8ca288c7124c6014461892a32b2081c495160100460088102833713ac0cd445f88be0a541498bf888bf337414c8bcc86b318a41b683cd06b236e42d0445d9cae399c22cc3dd07263d5222ac3ef01ca219a229c117022209dc21e444d852e0882225c2ef0b7e160221fc1ef03d629621b2c1eb01a509b604184311e260d94237826c887b03946d24363887a0d8c2118156887b0544233846d07a63a1219dc0e706750e1e2128614867710ec22083c4858b15cc16841df8ae60a5c168415d91fe0b140ef415182a20dfc19d83d3084605720a8c37f07a6108c0a8436388460d8a05ac0b51402070c62440b5838e02d204dc09b00620992064c08108460d941c38f3501ce032221cc02f04c909b61cf826c85ef00c41e982f6886f0d2423d811a84fb0d2413e40c98192038477582ff1dad10ae0058e2088530a647958dc7097d1086005884888370fb48384415895a20ac1c084391f220d8c003833b0d4910461eb804a86f7192c1bd419b87da066c7d64409803e195a203c0f5178d1016011801d1195100e2498a7e88030094010889887ff009c2fd43fd89262a721fcc49319ad0fde423882d023a21b21fad04305320a545e340f5852a03d21f4c3e90046007447d43e99356007c45143e789262ee21f2ca6703d231721e3c8b703d224120bcc1a102f1054e00f8152842b204c2fc41f9842a17a40fc43bb882e0a5428b8295082e37cc2898e388773180420686350d4e0f22198d08d0423163c1984141842205021dac02b02fd0ece60e8bad187a019c5b143b193d6122c4f342198c6a366475a8218875f11dc4bf43ad849a0a4c02743ab82020dc441743a989d640d20c5c13103150e762198fac83170fb40c543958b0e162427d423184620c4c198438d80ee0dcc80a8f96871300a413241538386054a1c2c02715c10df62c8858f0bfa0dee31b8ee486d701bc485409f813e02840df866a813704c4004800f0706368c04d8ddb10960e7c621409b826219fc1af809a826311ec0984355853212fa1a3c07300d2266a19cc1e9055a16d4036803d1e010cde00f802311410cae51e807514b10c0e18182f980860be2181c303145e00e44574303807e00f41814329808600fc51a4327891e3182191c32319b2107466343238832106c66742f583de0bd2181c03511c90be601e803711690bde1c6832685eb00f487642f3852612fa173c48f180d0b96685848b1a1d0b862478cfa85bf123c5c342dd8046257a16dc48f14ad04c60988b1902620b4e2478aec8287092c0a142cf891e2c62164c48f18590af611d884e85630db451442af80ee42a2083c2af020e295a157c1e903de31c2155c3711d560c741e6834305bd083e4b181c31499082e105820f202d00560348014810f039404342a988f2217a14dc06f1da505a6012816884db039c15741f380d607ca133c0e310d102b615e80ac84c701dc822416788f6059a11bc06b0e6105c61868170830b13b40c2422f80de3992044c027011108ae07188fc81af0b6c06b41b980ee06e210cc027063d018623e8060842b11e4881421381ca3aa2106c4eb0455081e072888883fb14c427184790a0a0b2488141d980ee36ba0b7c38f03aa1224019868f1de2110c24f84ca82d301a48364159804e07142f686011afa05ec0dd81b904ce07f4116822f05a60a6a0a5c0090505050e1278c74827f124463a413d839238ca08dc687094502f60398293017a359a086c2931e05042e460848f1169041e0f58a7c81eb092c02740f3849a093c5ba40ef80ee1972076cfeb14bd03460138bf0819701446618d8f183502d60e289b0815f050c0e181c512fd02b67988f72813b125445d408b96fe124c5b5405195b608b4594404f80de03ca026c0b514b5012e2b2847f09ca1414025821905c20b1413f82368097086417084e50aca11fc282827f1f16086417082c509ca11fc2b2850504fe076410a8307059e126c24e84c303f2004c04e830f002e0c2c25584b309e214ec0b985c30296013c2a98e9d08b60bcc1fa900f0196041c06e811300a202bc02586f50f6e1ea43d187170f4e101c2c383a70279012e02586ed0dc61b6436486cf0da61b7436682b107fe098c07a813e809701342c382f708c61d543d0804b0e0d013604586b30aba1f1c3aa87a10e0e098c026408b815a022c15887c6815f))) (q (q (ReplayFast.packedGroup 6 0x163c32585951b2e2c8459189791e3e35d41b98b29164a09d40a240f980ea01b48904081807e286a03ec4950102033c03e8c34819f13b425784c9019704c40c24081810201f415340ad891e280a03ec07d0252068c09a80ad073e020424a8a1680fb02b403e80cb051d01f6056807d010212bc8bc8490815b085c06781a3026a03e404080ad06fe29e207cc081015a033c0d18135095e0c3428a849320fa1304502408f8392023c09e40cf815a01f40678a3f12b2150c023853e819f01f405680cf1332125429f40cf807e150a056c495010202b406781b7004e068c09a80f9041e258c51b8069204a2a6a07cc129034610d409a83930106009c037812b13de019407c41b78346448c09ac0e71efd033e056807d004e033c4ac8a2b038601a48128a44819f04ac28e40cb82620a22056c495004e01f404084af0a76032c09481a3086a020c07183931efe033c0e580b503ba0da42248137026a0a1c0a681b71532368454d81f7045a0d9442680ad104906de01f81e900de210c0db41cb851a032a067c0e303463dfc89140cb80fa020406780cb045e06140e540cb9486032c52041cb804e04ac4cf40cf81d6039424c8b58819710bc2768f268103085c24a808109b2032c29e8412819702042ea81f70102104c0948435034614ac1c9854d00d2020c1db851904763e641ed8a13007e07a4705852f0b22215432f814d1b6a032c1de81cb016e0f7403280cf1f9223ea295c0690726020c5248c19004a41fc07cc1e9007e3c0c07c852e8827104c8748081810214ac44584af0a0a43da040c4950a9614ac094839f2236008c295854b02520e7c21a81a30102153c67681c300d240945c080e302b6072a2a7c54b03460db42958129073e070c2a680cb204637da2a6c4af061a10aa2a5c4130a5612bc8bc8de68a57125429545438046070c034812b0b3218040d98a448a5714ac209853d0a7f08bc29f854180360a0a29fc51d0256146a117c99b1482008c2a28601038608bc5f3453d86fe068a294c06f007e02e42cc898b170e1804294452b8a56242429bc515068914ae209852b0106443a295c52b0252068c21a839320fe072c0a680271fc614be037803f03d216ca295c413221d147624789a28a37123c5224519a10e422226cc88b205d12a6525802512b5104e247807d15c503fe07f8ae085fb10144b840ff879a012c07f416585fa05921fdc027204d0e562608d4e87072d2c24e8b4c8703130465b407d892a01f21a3c94722d62512166c5990c020b3426e848f14e10b3653990f315450ab62498d0882a7124c4b540d1838a102203ec21700fa034400f802302a6081444d41538046009c48440d180fa222c068815302f700e401f80fa82a701f444580730b320344257830d0856123c0a98aa11f1e29c20a9c2ad1f1e275c0a9892281a301f444580d1095e0c3410282cd007e10ac0bd8345891e29f20bdc03f068a0aec2f6848f12ce070c7f3817a868b00fc7f442cd81a201f444580730b323e3431b865f095e0c3421582cd020e0d147c78096868b00544f442cd861a12bc21586011116095c1568aa10a5225a2156c30d095e10ac30081e9055a425c123848f1ab20eb466f420183d20ab203ec07d004e080425783830241080603e801f0046009c08c89df114a080431183810599093611684d0830f00e445d4121891e33b203ec18700fa0c34257842b01a243dc27484a9048e12e4098824d097e0d1c1a28073007213442c7822d024232b21a2c519123509360398395049a0d121cacd23038a0e521c1c03107063ec423d8de886f332fc0e28376849b01f483f8121049a163a1a3cd23127607140398408868b33ac0e28344849b00e428e4187891e0c34257842b01a20d1c12684e9095212e406a818706f2146c6564187868e03542048119072a0d140c382cc872b2fc4545424d891e09321bcc0811a5204842f7858f031e35f21bbcbf114d10d165f88a74830f0f440c3865f0c6e1a6426c83bf1e223c5c1ca841306ee0de41fd88930689061e2f7859f0cd235f401f8187103e2a1a126c30d095e10ac4f98d291a5633040dac24d03690d1e08c83468a53070c0d94523892634b228ec03f071222ea28dd0ad19d5146685689368a2f42b45434515804604aa287c02715fd141e67f8e5919f5106e6608d2b075a2a22068c48f01a106160c28e8109da10bc257841a81a3141c68e888b153603441238d4b075a334a068c47b08ee33ec6a381c501a1141e18684af085610bc2768421051204c474081850a0e106e221855508361542283cd211a5242cc660402d805a0062282c4e909510a7614e86188a07192c1e0450189d20c2c25c44fd89d212e227dc029003113e601e837c89ef122c56744f5849e0b62279c64922fd13be8878ac089bf0a5434244db87da42d226ac1c90811134601c868a899f070c20440bb840a0d2405d44398a62138c21c445983c211647e444cd845a0f446ce443987e64242031c0631d490cc61e883308017002c21c444b8016112a04dc00b01350806005820084cb002c13242d780160b5a0e7c00b039d13260058e1e820b002c08244c7801621c2262c00b0b81130e0058eba81ef002c07b44c180163742144c00b0511091e0058246897f002c7bd44bb80161aaa25cc00b1b9d12de0058e02896b002c34f44a980163942253c00b0d81) (ReplayFast.packedGroup 6 0x299a068c0970406020427780d11f96040410c9122820301c483a8201038a17e42cf85e51c66040448f891909da0dea080c2010c020c2c03881e1098e0e4c89b867113990346040853b22a20de40388321020208142478cdb01a2248a080c48f111a223c66d8cb519be0f4408043218176123c66d83f119690a2e14583f8859b3be46b9832084071254101402d861200b2145c477095613a426484211979080e23b84ab22a213a42648fca815b01ec10b409780fa441a040c4950406025c04080ad004e0a2a056cfe3015a01d401f858f091e33040a58421196a3a2c66d420380fa025c040849501ca0ca41478203004e2c840a58b12840701b42cc8601091e108410142a790420782146d0f512590a2e8af814b059d059683f8d1100ca331a08bc4931189025e24a8096813b059408b4097812e02042768a1b0436402204bc081012e02740138219204d080e1008d3482a725341be8930813b1254040807d02a60274101821987a63a7a101c081092600fc03685911ac61084101848f0402340a101c06d007e13b41be8421044e364a04ec09d0101054e27f84ed09263c541f68b36824b13b41408ab0815b01b401f80ac812f125404b81250102006c2768283050210840f08393004e2ab419c8b16824b025c011802701022c444bc834f05ed0276036803f0b22358c210848f036d025e03e8081012e457c0f08393013903be2478b7c813b01b401f81e90a5e3c0c0928dae812f01b401f84ed0b22358c27f8281084207841c9820102a50206040801f012e027445f802714f208147fc409d812e020400f807d040622f404e8027003e03bc45c4203892a020404b807d004e080c07c82051505080e53b90f514e9064624a8ce8812f12540408097027a007c718848f040a347209ec02705c1025e24a809681df006c07740f98c460a2c73040ef9d1e0a2c31440978102025c274801f004e01f409e848f01de03e42558477089e1324676413d803e008c013801b023205140c884ff040a02ec46440978102007c0118027003601f48958419012e123c20d813d1d1e081407c838f1151025e013820321ea007c0138931075a025a101c41b19e23964656419183223a3c102838f114d06464f681e7126503be20c801f004e006c0f48201038a18040778d7707263fbc1b6819103c23a3c496419199da188c49c4145891e33da09ec1e9038a03bc1c98e6f1a5607844a740f99a06252c1028d2081031254040408f99963e3c69d4081811e020403e8a8501f22a640c881c50812051445f40f9861612e427483fc811f01f4040808f027a03e20e5c59f1d1505161d181e0827b00fc82e86010402216a07cc0931a61023e03e8081095600fc0c88477142e0c2c26081e9021a0fe2040c08f010201f407c813d05620d140a280391c1e123c1a688c0828b361c2478371153d04f654381c50a2e0dda07cca83152201cc0e28409117a3f2407c85990c0240ec53540f986520fcc0a2408f80fa020423b84ab011e3f7c185842b09820ac407c80391c1e0d0c1a688b9116e231410188c281f311dc25584c100ee0b32047c47709562a0c185842b098229ac1538a95152e29dc1e88ed104321842040c081011e01f409e80f9039500c6018828284af332405c8b94839701f40e54217861613ea0e5c06d007e166430081ca82a71ab45ca413d80da00fc2cc813d006211ec0a9820f8c2e0f34196836d1b0d06de1008d2082a718041008d12827b01b401f858f0c9613fc3578d211aea33b2056c2932259023e03e806d007e16546cb85990c22023c056828d045d02b625584770616130421580ad01f301b410740ad80da00fc2ca8d97000a18b42cc8611015a3a4c7c78d40815b32bc12b8ccc811f13fc20c806d007e163c32581e922fe04347af408180fa03e40408153027a023c5428a99015a081445f40ad89aa258a047c13d02a6020403e8a17040a216c0568bc306ea023c718413d82a6020409e8a1b00fa08141a481b70072383c45e41b781f216546cb81b7051a25820dbc5951b2e085c0db828f891e2a4a10bc28d1521068e1028039060619cc73788c4827b054c040807d01f2068c01f85951b2e16642f6848f027a0a344ff413d840a0a3469a813d1281068e0a9807d007e123c4f98d15036e34820a9c153010209d48a34153810201f407c8217034609d40a941a3807e16542c78d970c960a3c14681a2851f27b435789f2842f020403e8217051e0a9c158c3491c1d0a9e13a8144851f085c04084ab0a0a2a32145c3cd0561085e040807d01f200fc2ca8d97042e0a2c146ce5d0d110a2e2a28611045d09d6274844e845f12042558309085613042478ccb1a7a3b4469d421781f213fc01f858f0c961abc2a28611090212ac18484c10c2e0f34730804b0a463304768822d09a224f2040c07d01022c5407c853713c2277c4af820f807e02620dbc3751b0d068e24789fe828b124c54b4135861610aa040c081026a00fc50f803f00fa03e44ab803f028a0dcc20c8f5b144a3d2c1e6804b14423c741454145807e287209ac135015a04d40a2807d01f2163c3258a1f034a2cf20a2c07d165d04d603e80f9026a068c0a28db6834703e450e85951b2e166430081b70346072e1008b30836f430c1df41a39ce6012a0c2c4ab099105162c78502826b1064094c07d229d0206040807d01f2)) (q (ReplayFast.packedGroup 6 0x2660f083930179014609480d10256016404c80510795026604c8077031a01462478493044a260416b805105522caa095c059025625d206ec48b196d03460358215002b16642f6801481332c4416b8976811f0264011802700360164047828301a1023e02c808f0132037400f8023004e12541878175097e25da06ec01f0046006c06e83090506125449a84bf13dd037601180270036278c07b8190816b34a42088d208133026410c849500fa13bc0478099178602d424780dd0072251a06eccd3024201d42cc860109ba027e04f80dd1a3902d61028b228133125404c409f99a643546a34099816a04ec22384ed1e2a0fb42108213013e13bc04c8153091e32d40908d0682a7054c01c807509a20df414841538312010c0a9418991ce0484476415380ea054c1be84dd124104ee05a809f09de026403a808f027624ac01c8cb1021a07ac67d413b811e13bc185813b0072062425584770982451a0c4c0750b32163c3008e8b1a8e43cc668413b923e04ec090849301b904ee4a281cb068d02d604f84ef013201d47e5848f127200e40c2409f811e027c05a834d1f920b84058c4ed07da3a7c21283df0886035414e80b081ab15448388554816b040404fc05909de0264047809f01aa07847e482d7072602d421083ed1d3e10941ef83cd0242391c2498d56816b0a4c090849301ba02d46e183712189037618584ab08ee06c41ca40d589de01d40478059142e0c3c27684bf0242124c21080d5207618042cf859906f6010c5c68d25064a348a04fc09900fa016404f81e105ae0e4c06e84211d3e0f3472382cd0aee275206ec1e10726016416b808f017b334c4e981eb06e6070c734409f80b2026404f830f09da12fc66089cf03d60dcc0e180dd07723bd204fc08f142d026603e808f09fe123c69984ed04361422047c4ef00b2023c04c809f092a006c141801f004603e423a88a4813f125427780990832023c00f8023004e006c001910d00b205d414990f513be01e406c809f027604b405e85cf03263fb20bac01b07d203dc4944099811e008c013807d01320162047d10d09de05d404780750312048424a80f9030a00e4158893a831313bc047807502ea443427290ad092a03e40c280390562113c49b418585261664086861122f905d624a808f221a024c27741219f1e08b41e54093a15a0a4c20c8175030a048487a83671e12024a0c2c4cd091e124c84b8d291aa606146ac4175a15a05d4080830b06ce06c42cf90f31a0505d627290ad091e124c0ba830b21ea0d9c25c894b00723e320bac1751a4234ac1e585650751024e03a8cef012624ba0bac0750c2e163c1e6864b009635d48b8408f892a443403e84ef215a05d424784ff061634d44a081b10072023a0bac07d09de443485684d700b2123c27f834d05ae27fc185848f1a6a2e5c0d88e131a7606d469e412b85ae2c0206ec1c3078235e40d940d1892a2c4423a897881332c4c23a897a812700e404c405980b2020427780d101ce287c02c80d1001241fc50c82831fc1016606e808109de034402c801f004e02140048093024e0a0c24a88d3091e0622093c027059d024e0048aff0506040a02cc07d010213bc06880e7001201640498493024e0a0c24a8174824f453c0cc82e081f7039c679849502c9024e01f80e702622f2482e86010402124c6688dcd19ad0166037807d010213bc068805920fe00fc07181310b3218042498201024e02e45c28dcd17110166037907f007e04c400b80090b32180410080fb0506124c02c8dcd012503ee659849309560e0206ec0dd01a2002414180fb004612544bc40fb80fa020427780d101ba03ec093c495037103ee0048283092a14544e740dd807e01f404084ef01a2039c06e80fb024e009c01189e2824f039c06e812b13f606644f140fb89de039c5e490791962143c038858f0c96069466940dd81c641fc06e90c720fe14a206ec5151399034604084ef01ba034407d84a700f6007c01388b9042e0c8207dc0d1024e0372068c49501ba007c011801b01a2020427780fb091e06241418938831311ec184834f040a080c0f384bb036e0a145c785ff205a34a207dc0dd003e008c013808109de123c49680ad93ce02b467640dd892a062411780d109263f7c06e8077034608142cc85ed200e09d480281c51c6603ea06ec20500fa2a5c45e8673017628d406e8a94845f12540c480d1010201f40dc84ee82eb07a4037803f025616645f88f03091e17cc0e2817506d60ca411b41b983d201bc01f80b9025616642f986010926080411781b91b5605d4194848f046e08141a4825704ea19cc5ce4257929a3a1c4554237861208dc274844f1a4108de5c989f7097624f2117c03f0b32184423d8309043a08bc69b867304ad087668c82631a25062610e8fe2802b00540c48f96842b06540c78215046d0c8624a8a74843b125403e914f043a2fc40e2849306410ca603784d0864342e458e8b11162e0616274818484c712ac260421d81a206660f4806f007e12145f88f030be606340bac175043a0662068c08109de034413184a7066e008c1028495139d098e00f8023004e24644e6807b042e1182093c023024d080e454820513e50406247849519d9034624a80d08127024c83a40d18406025c0688a7114d229bc03b81eb038a098c30085f90bca38cc45b8205226e) (ReplayFast.packedGroup 6 0x16c04f8a5501f22edc0738c651f5a10340b1409fa13e016e02d805f013e084c0c683030146041c638810d1772218c09240a380b6017c1098303084213b403b858f0b2204f43258db516e6297464c819b03de0a6c1cc9065034a2efc05b81bf06da270c066807b005e028a04fc05b013e03cc1a980b308e62db2079c05b01e6017c07d40f3813e03cc1508b79145e0a547838b7481e7016c04f81270b1e18dc079900d100a0d0c1c981d9081a04be88583c481e72de45178b77052a0b6478380f281f703ec181412786a601ac038895d145e1a4419540b1900a0e4c71e409f80b6017c17c80770b3211f4058809f041a049c7fd8a3c824f01dc2ca85d10b1e192c1a9812708160c6c85f8f06824f0bcc1228bc080c300bc25b405f80c2017a058c05b01ce017c113809f81d60c0c04f824f01d60c0c16c8afc813f32ac0938ca280bf0c2c015805f0031016e058821300b62dac0588421031a13b403b812f01620634109842100b604ec27784ed0336027c52b817518e1027e03b8183013e0df20cdcc990636297209dceed079a027c62e8f8718c5016e0588421031a084c03b805b16da2dcc1b88183033639bc5bb405b80ee02c4210818d09da016c097cc0f180e291c0c184f880b702c4210818d09da04ec277805b04f239bc097405b852601dc210818d042613b402d812f07da3f2418185911f1e358c65081d714c104ee058842110c639bc64e8a6302ea328a097c07518ea327409d8a6280b7093c02d8627043e00f44758613025e295a02dc48b00b505460a88096805b00b4841419986220a8a0c8c001066506360a58218831309ac50c4179804e421a044c08907d105de0988dcc802f05cc00b417580de444a086c073021905260a4843709c20c1429c416d94a629445278297083a0b120abca6714fa29fc0ef8a30827b060c1be413ba1ba04be0c1837a82530e8c7be4125891631d2082c48b18e102d61f7833b020902c607d80b081670e8c40240b18162049427782930166291c60b883916bd02ce1498077016a0c0c7e481e107da0e4c0948b79145e2ddc20e8f2509e602cc2898ec0825300f45328a630d2638f205ac29300ee16442e780b516f228bc20e8829025d02d67c780b5063604ec26d8a60816b329405a8a5e824b02c40928077065e291c60b8b5f110a220c14a803d1e06166441382d903da079430086110486093c0dd82210566125c71f41258162049407381291f923c5418184eb027504a61f68129027600f47ed413b8252049c095c48b195504a62458b76824f0a5403b882705b2093c53141258162039c03b81251f923c5418184e7194a244426f8ca0824b0fb45ba8ca514be328c01e84f4816302c407dc0fb10090416213815681f70d4c1d140b1816213bc07cca5516d631a405ac299107102c60738b09044e404a04fca55007a2daa04bc3a31ccd024e18781b080bb251c16b8a0280b3049402c402d9716052c01640599646019458a402da17a2e2c0c1806508422ad200bc495005a0414016801709de039c0588059164601941704059805a41fc16740178162025c01680590126005c072809f029602d4011801f025201744bc40b580ea048405a8039008623a45c883d71cc102d62cc810d0c0207ac86a80b4813f049c07280750242027c21080f9008642f40c180fb04f22e7a07dc18309262e8207cc4210b321374086860103d643546aa82791aa5027e04f80431715027e2cc810d0c0207ac86a8d291d5a348200bc02d012e02c404980170296285a00bc093027a285c00b812100ca33f40d8809f0072141c18a892a813f01d42cc860109ba0484879809e8127024c0a580fb003e03e446940fb829604c4004820f007242b409080f912763ab449b4093a0fe024c00f848f051a0402058c495005a02c407d405d869e017207dcaff005a03ec0958fcb03061084583412b997a0a2c83d412582962c8a06ec0dd196903ee24a80fa820b052c8af40fb805a02b4058c14b160102b683f8afe812f00b403e812b015a00b403e809701f613ba04bc495023201f409d8493015a025c0168131002e04140b6915d02ee3f24058829300e6147c092416d9a2e42cc10e4165997604142108cc9030632ba09dc4950275054e0138b12827700b403e813b02962c8209dc0ad005a01f408284ff04f21422095c14b015504160b28cf28163007c46a40ad892a00b403e80ad029613fa056c07d005a41fc0a2408f892a457a028cec71f4500b60168219092a01f402c808f005a02c402882cf004e01dc0478eed079a02b408280430b323e1c21084470bda23641488178820b2abc1ce80bd89262aea056c21322bd014677683cd1db610cc18784bf00a212d4056801b162201dc4bc83ab155d02c624a8b21073a44aa056c445020901461a680b0805b014424a808f00b201f4056802d00aa123c2538980805b01fc01680bd0253006c14188d2817b034424789390062080a056c0ad00aa123c25389fe815b01fc01688d48157125488a405180b201440568027003e02aa056c495011e01440118027015902ae24a817480ab01a426740519b660b3c24a8051025201dc02c808f00fe02ac068915f061600641348039034210242c7845108d23a940e0848f21d616ac207836f079e0c4c02a805302da21dc2dc40ad891e02b200ac04300d20052028c49500a1)))) (q (q (ReplayFast.packedGroup 6 0x8c003848f041a4252003c007019e008c10680ec800f033c011820d0012001c00d80030166310462b80b902a62d9a05cc00318823d0c77f8c588167008c06780b90166054c55b40b3800602cc5cb40b98046006c05c80cf004604bc1068ca2825f008c00d8eff00460024003812f1e86033c652412f819e000c59940cf819e008c245820d144d033e2478023019e04bc106848b16ee054e003828108da108c043412f819e008c1068003091602cc5cc41238c6a04ba067c023041a0024003801b000600f42848f430916058c6554023876e033c0a98023024632d4632816d1dbe089c8a8416d861605b4098818319b6124c25681a519c105b66718a7102da2f3c2188fad22a105b62498ce11f5a10340f484288247008c85d8023180a008c0a980cf091e048a0a1c4231f59048e0918c5d02862dac07282272129050e18581430262060c63184ad091606946334143804e050c5db84311f5a42520a1c03d00da165424585d118ce3eb420683548247123c634402382a6033c0118ae31fba152424782e70616048c09880e701ca060c5d48b5f181e06cc0a14123844e3b22011c153019e008c0b68a2301ca039c1db81231632009c57b909d076e3fdc87c4123994a342c5ff8ba5004e048a0b6c16d14be089c804416d82da06dc013917715ed06de63881b717b610c47d682ac836f31c411383ad1a1105b6652816d17fe10c47d684931ab905b611383ad1ab9048e01f806d0b2a36247948d5b09b6048a011c153004604c40b682db0306123c1858a5d095a122c0d28a6282db008c067822905a6123c072816d155106ce25681a589d60562011c023044e04ae2478fda8047054c0958023098a0994113816d091e378c2458b5d0e722ddc23f8ca682db009c7a040238256054c011917715d9008e0118265044e378a095c153019e05b401384c5044e04ac2318bc4825707bc086803f025505b62478c7682af0a64781414380da0a5c0a1816d15cd050e0ab8143070a15cc7d5840d05a105e6149816c82a7033c001817901ce03942778c5f1736069488f806d02a6134c14b851f15e106961478a5882f3000c0bbc2270a1105b601e8ef282c70a5478340cf819e000c88f801715e105465c181831729000e1a981290005016e467801d12e9000e001818d00b505364c0801d11b502c617e8405003e226a04ed05b15a9016e02d809d0162053402f904c829b2bfc058c09d00b602c402f81568163000c02d801b096e02c41098abb141e2aa41d68aa48163016c00d84b71fca02c45a6848f15f502c627b83ad01622bda0a1cb1d004e2b9a09eccb7178e32d462e825303e104ee28d8a3c816b050c0a7883281630e6417a40a9980e008c4dd409d80b609ac7378b1c800702d4001408984d62bb2030c3fb0151000e03083ef1f92018404e800300b6006c0308207036e07040e5869104d62a040588a3e80070184001809d00be000c02d806101120694348813b027a2f1c1f28cb91db23c9209ec001113d04ee02d8061000602240d2869103660084000849311e90226001805b0036018410380fb02760224348813d004202c45dc413d840e23c4058cffb1aee02c2044c26b02a2241a001c13d011100060f4800300020a4c6c1823f087a053476c8f8882af06f40bc8976827b018408bc3ef1f910226030809d00b6006c0308089093e13bc08b8157027a009c01088f882af055c1d68c2f003e24c20abc02700420eb4480413d9832007c48c41179c9a058a030c13d00be018408b805b003622bc0108283146104f6030811700b604f4516802702da28c208bc17702ae017c030805b022e06e20e5ca67004222da08bc4030042045a0e0c40112be007445c41b9916a008452b4157827a055c0b6c34b06a60e8c19e415780b6006c03081b9096e13bc0ab816d1491055e030805b004e2a0420e8156837312a401382dc827b018409e805a836f06dc4598027117106de00f8021149504f6456801f1425018609e805f00c2016c00d81b70506124c5c4802111dd06de5548061827a017c03041b5996e00944ed41b3892632dc010892480c3018402d801b0506016c0bac26b15fd03ee482802118b9018609e805f00c2016c07d81b3092605d20d9c0211bc1069624981a3834624c401288aa8347007401089ea80c305dc030419b91be00744c241778a82016a030c13d00c2017c09dc05b04d631da030c13d00be04f402d8061027605d613589308277016c0108b1c80c3016c001824f0276018402d826b120d018602d802102ea0184562417580b600840a8c01d137504f609e90e1157504f60a88c2302a22c3402d815102ea04f400f8e4506960bda0bacc23004e03720a8c05b02a20d4c04b415182a22ba400d80030a3212dc277814f052e107409d8597049e0e6462b41639d62301a0a8c02705ca009c00d800302a212dc277814f052e107409d8597049e0e646844151804e008c1d8413d804625d209dc14f052e1074760412787260d0c78241258686122202dc0b500b5048e24980f51ab903e601f812280b7016c07c913c816b0d4c094409d900a03941f785af016a004404e845281f7054472b40f98926016a079cd09027a355205bc41d1c7a0a5c3238d890cda3efa051cf510639027e276813d18c605dc113405b80b6027c0c680a318b9027e04f805b06a602cc5b5409f81d6) (q (ReplayFast.packedGroup 6 0x1844010824b21ca2ce2010cc8f013a1132007c01b09d60c2c000818b02b2089c00783ed041a12ac18b8021070e00b42228441013d008600d83ed000213ac185818b02b20c5c2558227041a12d48b0800315920cfc1a183b7065e21447e4816502a20e1c03088c900e60f3401b858f0b3218dc300831f207633d40e28c2680231284094400380360fb419f818b041a13ac010909109b614d425090cf0002006c1f6833f1efa13ac01084db1f9221441a1820d096a0e4c03084ef00a6000c05a80a1155a02cc0f98b608007014c000801b07da458410684b509de01d47e4885100c20cfc7be84eb0042424424d830b03160564258839300063f54021864b1b5e166471e8357081a18041b683c30886132c0df903b002232e2029c00100360fb410684b509de3f24113885100c23df4275802109b60e4c1db80530142420c059c0b716d204845d340a196f202dc5b540538002006c7be820d096a089c00783ed09d6008419f91610616062c0ac84b1072213bc03a84db04763f244288061047a0d0c1c980031faa010c3258daf000a38f420685a90786111405080cd017e2074463805303422ba2001caeb0002006c1f6820d096a13bc7e4885100c2008426d84eb1efa0e4c05b8917182e000c654402180360fb40008227001e062c10684eb08420e1c18b844508820084016809f8302027c0ae817e813f060405080a701b607448278208805b0cfc89281ad094209642bd85208043006c1f68001070e0f342108fc910a20cfc1a1820d096a3df41c9916100c213bc03a802d002e027c059858f1faa0082059c64b0c6e02cc18f89aa813f00b4000801b07da083425a84ef00ea089c18b823b1f9221440308f7d070e110422284250842044400783930142029c05f80db03b60b0417d8301103a096446380b901e200e46d7811d023e201a016c01b044e0edc197802d017a000400d83ed041a12d4277807510a210847e48061070e0f3419f83431efa0e4c04f80c9006e241448788f71d5e3682064c58f0caa18dc75c831f18dd027e00083ed041a12d427780751f9221440308317118e027401b809f18b902f6000801b07da083425a84ef00ea089c18b823b10a210847e480611efa0e1c2208445079a109419f8343001e028405380bf01b6076c160881d118e02e401b858f0c6e0c7c57640b98036089c1db832f005902d64c480b71321022e275853307aa15ac1e1850b08763e2c04540b38d3620c41ab408b8936132a043c147026d013e0128006804300e4471401b8042006c07a4021892645a400dc90d017a021c486804f0002022c01084b5003614241258043091e0b646ae402180ae123c5fe8d0909ae009c0108c5700be253a045c04f0a12063421084ed008601dc24780011a1203cc6aa801b004a073c50540878926243202bc27d06920f4c02b813880e701dc0398ac88107009431e406d834e0ed202bc38b0291013e000839f22f2078423680c8804712b48bc4011924e277401b8aa6800f0dcc6bd83c0800700dc7c740018002033c011820701ca0fbc003805f02a640340088f951dde0602000c001021e04ec0008a23000242ec00080cf000602cc106800708fa017c027810b091e295c039908e809f123c5174003800203b40958001819e02cc0018001009e13ac140810f214e2d6a027c0010006033c027802316b9013e0878b56804710c4041846f010d000600180cb023208f405a800109d60a0401180ef16d5008e275828102320fb405c850d00da07dc00383b7065e0a4c554803f03d2360c0868859106a08fc120802102aa14941f586650b4e0424408805f0229000603680cb019e001c02b80e5001600040278c6719ce06d401f8022809f436c000c057019e001c072800b07de02d40658119047a07dc00183b7065e0a4c04580eb03d2013c42c823f087a3ecc42e845707d61874362800101ad03ae65189c903de0094086803500be2452045c3ad0916033c00380e500162714012820707de0c2c0a98341067e00647fd834306c2048a02bc0030116015c1d68e62816b000c06580b509d60a0416f8b6c816b02d406e80eb1a1e31d4000c00122ed03ae1d68104816b2db45c483ad16f5000e06580cf01d6043c05a800301f613ac1db830b028604c40c18159095a426a07dcbb9080e2f82001c0eb021e02d41f684eb0172032c0fb814f01f6089c075810f07da13ac05c850d047a033c00183b7061604c40c190910682056408984ad06be117c42283c3100e1114221844b10460a9420f83f681f707dc11e810707ea20d205ccf5d02be0bb429340b5819602d405c80f5a1de338205ccafb01ea2d5205ac0eb019e043c0658007016a03ec0c18b5d007a02e4012812f160e05c44ba412f849e04bc0b88261009e25ca097c3ad15e903ee075810f16ba00f406580fb017304bc2498c65017231a2097c06d02f103ee0a780cf019603ac08780b504ba07dc11e8021004a04bc07d8389092626e207dc92701f60f1c129829910ad04be075825d021e08f4127829302c220ea087c0cf0106039c13684310892043a05ac0eb04ba058405a40cb819e032c14440b583ee041c286813d016a0f9a065c0cb019d04a60c08ecf0a6a08e2067c00302521422003c0070166025c00340b386fe0d8a011c1e902ad001e0038023041a02cc8a88c64817301b40f781568167) (ReplayFast.packedGroup 6 0x358c2fe84bd017a207a078c25112fa226c4bb897f0072419c76540c3892a03c402680c31a0103c60268a0681df274c4ee89d91c2a2732076c48f011e11cc58c40eb882e0ada048c03904d1011e0238039012103960238ee881c703746d940e1892a11cc8af406d89060c1c0e6806c81bb125404fc48f013d036e4bc80251621035e30f852d02ba03560d780510c3d03462208642803b00744c3400d89ca12ac00640cf861e0692066c0010155032e0008cc081930e5c1cc8cec8173105c14a82211b3a18446bb80b906320132062c41700ee0a54110825f0c2218346bb8d630cc202e48bf82af0a8e0e9c0f186068187009403b80c3009b01dc14a804d052a01dc16c81931e05030e1b980251a3e003c7528039129103061e88039057d02fe1c4800e81533b1c252403f807e02a205ec16b1afd02e620b8d7e8153011c0c340878602021a041c06b0105022e071808a8037006c054400386a6000a032c00100c902de8668c10816b12bc09a40b39b0a4192056c41706b23a3a02bc29500ad02860f482ae813f0004593409980e20e5c020858f04623d3a04ac91f20fe2462045c15b0265021e216829f010d02068668c58809f01a4027404980d2012203fc295169d01d620a8e56806b00d4783407384760f6c04e885480c3395c0b38673082a052202ec4ab09da0f2422180d480af03042ff405380d2014c00e8da880a701a4842402d8b1e197c32583491cae399c1ee83930059013e0e1825e805b0ef41ab83cd06da04e2013ca8f121900861e8896c802b00547094007800236cc003400f801e317c001c20500be000a00ac1271e71000e0078003015a003c00a80012245000e0078015000613bc01080271f9207841ee839315ae01ac00b8f55161d009e18584c712e9008618584c7000232c404c8c1e802b2bac007c05f040a003c010914b001e000c564802100020c2c0168065004e131c249915d1f920fcc4bd8015156100b60078b1280432bc4007c20500be003a008c30b04dd003e01080770022003c027802d004a0dcc0688fc907ba1724574402d809e000c0088021005a01dc7e481e107ba0e4c7aa8986809f000c0078011004200b4027802506e63f240f083dd07263be432a86470c96365c2cf83bd002e00040ca881f01fd013e00b85d4805b0004032830b098e13ba010c00f000236ca008c021002201dc7e481e107ba0e4c7aa8b1e8043003c00b805f0591003e000830b00422bb40328077009e131c4868007005a01dc18584e902b212ac0078e7d07a20c5457c402d805a01dc22c89ca805b00b457e404f800613ba024c1c3037500b620b8373009e3acc2e44021800604c4003802d05ae008475c8aed02620b5c000897300d6012473e4021826200b416b8020809311e41f0402d89de00b40988aed0616131c8aa8eb9000239f423c83e2805b0c2c09884c700430ebc035802106e6432c73e402188ee31ba003c00115e5000e102800318be000c01680070042124c024805f0006046400082b90765012602f8c44804300b40018020805b00b40248027023201cc1498185009b065c0ca8d828093000c0a2802d80062bc2010c05f184d001e003800318d6019c5b78fc907e61422003c00300023a346994003840a43d40018001064e334a001d0f500be000c008800100ca0b5c1ff807500420dcc7528007091e063c1c68c4a800f00040038c0c80430b5c024800100ba123c4e0400786e601d40e18dfb0c0240ea001c05f0002000c0108007064643d40008c1f18c229b4013803f00ea0a9a003c021000643d40008adf00ea009c016804d083a0a5c0298f391c260fcc1c983431cd63c6c00386470ba23624336812d1b16088c2a34053852e009c03a800100a6296c28f8a3680a710740138075000220e45b8803f054d01360008b42805b0004016804d07fa296a026c297083a009c03a800103c20e4c78d8daf0c8e00fc6c4866d0d863252016c001192e124c6a84021a1ea00460008b14800743d400884e900ea00041858fc903c212e41ee83f30726000c0108c1f149a31245b28c0d06e2053c01e824b01fa0d5a010c00100060464040802719222dc402690dd1d15004687a801100023132008c0810002435a001cc6d002e30a2000c00307de00048b0800301ca05dc008800301ca089c8a8800301ca089c010805716ba008401683110022000400180e5044e0c2c03a80530986123c2498de3201a253c0d183730249014e03a800301ca089c01080530022123c24990331ab209344a740578002000c072822707de0c2c0ad807f094608ac71b827704b60bfc17582e3018a0254070402d80060fbc72b8011000603941138de08023000c0728227005a004484f402d80060394000830b098600b4010826b000603941138de3100a40341b981268023000c008800101ca089c010805307de099c27788050afa08f4149845504760274061886510c2214c288846480a711fc001402d80420044000800301ca089c1f78057100a0e4c13384ef01ba31dc6388e3b18e9008608b80028037009c01289a68023084c001400f9d721a52001c01b07da13ac106818b067e003c848800309b60042001c00100360fb48b08003044e0edc850800100360fb4275800f21220cfc185818b041a12d48b081590962022c4288fc90006317c85180611592008403985988043))) (q (q (ReplayFast.packedGroup 6 0x4402583cd0026064400c8089003701dc10840138022024c579401180ee0064017842d002612ac03f8eed0052004415a809d050e111441b80e7061e0cbc02084b7098e28546f7803a80272be403b8331056a44e4135400d801a00f2008c3db09da039c0368554801b00fc00c8013003600444798483005e199c579833115f213942b2802b008e074c0e682331c0e05040068e04807f0064009801b11e62bc4206843300f2020c00c843300f210340178c6d1f3e0efc32c85fd066a0d6a00dc02515d9004e03e802e802300bc03e8af1003200bc01f801115f24084578806b00360cc424684211925004623b801900360114024804b079a1594035802f003231b432d8b6d00a213f40ff8013044a11140408011009d014600c813f005d012625580e7019e0172022c04b079a0dcc78880830c6210346b18f85050e012201fd01b005d00f600c8aec805f009c2808aee80570344025402981ce120c03d802f03aa3dc40498f5911fe021c11c401984ea009a00ac311056a0054554890d15aa0004188801912e607240fc803e80330dc418882b503060064466803706e20c4415a90aa80330b5c00c803d00c500160c18311121a00140128089017e25ca00ac371002a009a002c00b00020dc40028a1500522bda002c30b06e2002c579907f0622130c4b9806b000a00ac466801500d23a92014c05b07322aa47e680a2800b002c5768af3007e002c1a9806b15ee00942468aef001e23344b683cd09c60dc42598ebf03fa01440d4830700520fcc554803700b6001201fcaed004a01ac5798af907c60cc401f8aee80770394022803a803f007c466407f891a324a03ec48d1389010e0e282d4805314c429282ef22990066014801900fe07dc021800b010a2854185830d074a0c2c186807d0ee50216021800b142a07bc57b407f88b60212021c30b061a0e8403f8309056a0c2c1868085142a07dc0218080810b004c01480d91ae2031c178820b03e9010e03e80430ee6021404c81ef18f9021621f8c8880fb021403e8c78810b0e6c1cb8c88810307dc185830d074a28541848c6b020e03243b9407f8616023a03ec39918f9010e187830b061a0e940698772807b00f40218a148073011c01c404d809a443203cc3cd00960f8a02ec43300b901c6005807c80db13b422183c88043005c010405580d626d200ec4930016007405d81fa803b081400e88e100aa05243398abd161e067c23840558692007410288e11d0e01544c34069806e2aa2032c39f06b9016e038803d0165015e57b848d15dd008600590e6803b002c0404011850e022a005d10d01da0084008800b0039008687b8057003a0084243801102e20c4406a853106a2046a02bc02100220074243810107b2368a019d07f1631002e032800a802300740088032808f03a41748f84807300ac023848700ad00ce886801d011e0c3401084f10926123c5a283831302017c03481c7095e02440a6807f1dc500768a7806d004200740b78f71044a023c18580010362443401c848f00662d3a01cc08502e62c7c0628b14806702e459e401d811e0c2c010806d0362003c000832f00ee123c0488b3d003a00e4584805b154e260200ec033005a02b400e88e080db453c43580e100da4434047800f005e0b3c0e7826b02f6124c2478b4d06e2008400a82ab0be2288c55b805103d2092c8ab406d90d6023c19780e10072003c247898101220dd40358ea51631016e0268d0a80a3121c028817e80af073411a806c808f06ac75e403f80d625b201cc251001e036a010c021007200460b8808f0926123c0118b09169a017c5118011029a45dc5a7403988fa03b406e803f091e124c010808f00ca2cf45a58b4d168a017c04683d1048e09ac46d8ab7169e00e479c917702d20e7c0058956807f0084023803f020609540054047891e1254065803f0332123c8a889d719b6035c0b48039124500fe2478cb5006611f424a848f196a33041a4817c8043123c59980e100b6123c010807701ba015c01f8003221a05ec58c826b08fa00bc2cc85f31ff62b3c24f8ab70496242c11280f9144500fe017847d007e06bc30f852d0b863b3c11c827f015100fe081847d092a123c017803f008e3dc42e181d50956089447f81ad01be08e405282c706da377c05e8be680af0374247808f000601e45a7804d0492062413584170142015c58d4079800605d403b848f196a334c66f8e1519c5016e2478021005e030c02d80cd015603dc03c80c119ed01e6657907f198d016e061848f004200bc02d808f01822c62023c49500ee011c5948b2516462c441b883d104d6392202dc07700f21254247802f01d603bc7b885c303aa09ec11c82c700b6029c0ba836d1f9603dc04a80391d4a32d2077c48f005e040c07b8255196903ae24a848f0195030e010802f0506023a060c06501ed02f67fd90531aee3fbc124405b80f240fa010d14f017a01dc04780010006124c2478021002211cc02d88df163a2d440608b4080b7066c0008a0513ce22ac506803904e50086001800100ee016c2398251018601344c38b5300422c7a02dc003000201dc02d847301de2c3c5858aff01d62c12078c4e904e102f62478b3301ba01dc047800308e6094407880bd162e2cec161896c817b071c0018495091e2fc4002803911b500160e3837500ee00142c886550d02) (ReplayFast.packedGroup 4 0x2418a805f03ba02bc1f183db013a0af2007c26b004a00244b9400d80022bcc0038afd052a015c0068af100462bdc50a848b03ae2bec235860105762be2006c00109662bcc0038afd052a015c00183bb082e01dc4668afb1c2a369c57c905f079a138c0148466800f015c185801f00562bc40078089000e005400281b1001a2be48bd8ac0802b007c5764005800a0052003c00700ad00ae000801f00ae2bb401580b507c100ae02b888b03ee2854257802b0002015c185801f15ee122c0f78afb093a01ca015c057095e0c2c57b848b01e22bea00fd01915de00ac578807708e6001c00780b7004e007c0168673155200dc466402b805611cc04e80b7040a0d24030809b003e460c1818a1500de35ac03a8042805740645778af70916004457d4029806e10e4554400181ba000200dc19d1695005600a8af48013002405f4019a2ee4432009c00908e9004623980ba800b001457a400980120044141801300ad004600980110031004e009848f0066006600d84950036027c00c401ba2b6006a000c00100ad006e00c800115dd0066582902b00b1004e0a5808e802341fc576400d8042004c00684ab08ee0c3426090ff0021004e010914900230084017400d805e0064578800d007a10b4008804b079a004c0c8802900720ad400d4029805e)) (q (ReplayFast.packedGroup 3 0x404780010016439c0008005000e005c001826b091e01345a74007891e038c599800b21ce02340038493091e2adc15c8b4c800f02340388493091e2adc46d8b4d0872068400d40058002038c000848f000a2c64003914f0001001e000800b00e2007410283490136460c05880191fc60002002c001000a123c58c8353012e009c0088017003a19cc247800b2032004c22e806b04060b2c238898e800b123c0058021000a30b4018805508b900160058c588003007c5768001000e2bf402b801f15e60a54007800d000a2bd45788af709162bec00488cd006a28541cf8f39155200dc0338053158201944b940098002) (ReplayFast.packedGroup 0 0x22c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25262 : (runProg 6 (evenMask 217) (s25262,get4 s25262 0) p25262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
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
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s25262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4909,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1212 32),Z7017,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2254 48),Z7487,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3524⟩,⟨⟨(R u65 Z233 65),Z6347,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1456 96),Z7136,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2554 113),(R Z7603 u83 83),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3810⟩,⟨⟨Z544,Z6804,Z544,Z544⟩,⟨(R u96 Z1648 96),(R (R (R Z7239 u10 10) u74 74) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2985,Z7753,Z2985,Z2985⟩,Z4102⟩,⟨⟨Z933,(R (R (R Z6913 u10 10) u74 74) u119 119),Z933,Z933⟩,⟨Z1956,Z7353,Z1956,Z1956⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5067,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7048 u10 10) u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2319 u46 46),(R Z7517 u89 89),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3615⟩,⟨⟨Z295,(R Z6720 u89 89),Z295,Z295⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7167 u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u116 Z2674 116),(R (R Z7627 u83 83) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3861⟩,⟨⟨Z632,(R Z6834 u89 89),Z632,Z632⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7257 u10 10) u74 74),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z3046 u115 115),(R Z7787 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4168⟩,⟨⟨Z992,Z6941,Z992,Z992⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z7390,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,Z3333,Z4508⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5256,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1362,Z7073,Z1362,Z1362⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z7542 u119 119),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3661⟩,⟨⟨Z336,(R Z6744 u119 119),Z336,Z336⟩,⟨(R u96 Z1547 96),(R (R (R Z7189 u10 10) u74 74) u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2775,(R (R Z7701 u89 89) u119 119),Z2775,Z2775⟩,Z3881⟩,⟨⟨(R Z695 u46 46),(R Z6859 u119 119),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7276 u10 10) u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3115,Z7815,Z3115,Z3115⟩,Z4234⟩,⟨⟨(R u21 Z1096 21),(R Z6964 u83 83),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7419 u83 83) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3430,Z4568⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5602,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1413,(R Z7104 u83 83),Z1413,Z1413⟩,⟨(R u48 Z2465 48),(R (R Z7581 u83 83) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3716⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6763 u10 10) u74 74),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1582 32),(R (R Z7210 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R Z7728 u89 89) u119 119),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z4022⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6893,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1912,(R Z7309 u89 89),Z1912,Z1912⟩,(R Z3182 u46 46),Z4342⟩,⟨⟨(R Z1146 u85 85),Z6993,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2202,Z7452,Z2202,Z2202⟩,Z3458,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4927,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1221 32),Z7030,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2261 48),(R Z7492 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3553⟩,⟨⟨Z262,(R Z6415 u83 83),Z262,Z262⟩,⟨Z1472,(R Z7141 u119 119),Z1472,Z1472⟩,⟨(R u113 Z2558 113),(R (R Z7608 u83 83) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩,⟨⟨(R Z586 u10 10),(R Z6809 u83 83),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2996,(R Z7764 u119 119),Z2996,Z2996⟩,Z4122⟩,⟨⟨(R u51 Z943 51),(R Z6921 u89 89),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1960,Z7360,Z1960,Z1960⟩,(R u48 (R u32 Z3283 32) 48),Z4446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5122,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1311,(R (R Z7052 u10 10) u74 74),Z1311,Z1311⟩,⟨(R u110 Z2329 110),Z7524,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3619⟩,⟨⟨Z299,(R Z6727 u119 119),Z299,Z299⟩,⟨Z1519,(R (R (R Z7175 u10 10) u74 74) u83 83),Z1519,Z1519⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7631 u83 83),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3869⟩,⟨⟨(R Z639 u9 9),Z6839,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1761,(R (R Z7262 u10 10) u74 74),Z1761,Z1761⟩,⟨(R Z3074 u52 52),(R Z7791 u119 119),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4182⟩,⟨⟨(R u116 Z1028 116),(R Z6948 u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2035 48),(R Z7398 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3351,Z4524⟩⟩,⟨⟨⟨Z141,Z5267,Z141,Z141⟩,⟨Z1373,(R Z7084 u89 89),Z1373,Z1373⟩,⟨(R u112 (R u110 Z2389 110) 112),Z7547,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3668⟩,⟨⟨(R Z349 u67 67),(R (R Z6749 u10 10) u74 74),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z7194 u10 10) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2783,(R Z7707 u89 89),Z2783,Z2783⟩,Z3976⟩,⟨⟨(R u110 Z717 110),Z6868,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u116 Z1847 116),(R (R Z7286 u10 10) u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7826,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4262⟩,⟨⟨Z1114,(R Z6969 u83 83),Z1114,Z1114⟩,⟨Z2134,(R Z7436 u89 89),Z2134,Z2134⟩,Z3436,Z4594⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5663,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1425 32),(R Z7119 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2508 113),(R (R Z7587 u83 83) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6770,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1602 96),(R (R Z7214 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2930 113),Z7734,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4038⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6898,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1922,Z7319,Z1922,Z1922⟩,(R u110 Z3192 110),Z4362⟩,⟨⟨(R u21 Z1160 21),Z6998,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2214,Z7460,Z2214,Z2214⟩,Z3491,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4968,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1238 96),(R (R Z7038 u10 10) u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2307,(R (R Z7497 u83 83) u119 119),Z2307,Z2307⟩,Z3560⟩,⟨⟨Z272,(R Z6529 u89 89),Z272,Z272⟩,⟨(R u21 Z1481 21),Z7147,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7613 u83 83),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3830⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z6814 u83 83) u119 119),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1712,(R (R Z7248 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u51 Z3016 51),Z7769,(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4138⟩,⟨⟨Z953,Z6931,Z953,Z953⟩,⟨(R u110 Z1970 110),Z7367,(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3321,Z4462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5186,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1333 u10 10),Z7058,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2339,Z7531,Z2339,Z2339⟩,Z3635⟩,⟨⟨Z310,Z6733,Z310,Z310⟩,⟨(R u32 Z1523 32),(R (R Z7180 u10 10) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7690 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3873⟩,⟨⟨Z645,Z6846,Z645,Z645⟩,⟨(R u51 Z1773 51),(R (R Z7267 u10 10) u74 74),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u116 Z3080 116),Z7798,(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4198⟩,⟨⟨(R Z1036 u83 83),Z6952,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2045 48),Z7406,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3384,Z4534⟩⟩,⟨⟨⟨Z161,Z5455,Z161,Z161⟩,⟨Z1378,Z7093,Z1378,Z1378⟩,⟨(R u48 Z2404 48),(R Z7557 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3677⟩,⟨⟨Z374,(R (R Z6754 u10 10) u74 74),Z374,Z374⟩,⟨(R u32 Z1573 32),(R (R Z7199 u10 10) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2797,(R Z7713 u89 89),Z2797,Z2797⟩,Z3986⟩,⟨⟨Z736,(R Z6880 u119 119),Z736,Z736⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7290 u10 10) u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3152,Z7832,Z3152,Z3152⟩,Z4294⟩,⟨⟨Z1138,(R Z6984 u89 89),Z1138,Z1138⟩,⟨Z2144,(R Z7441 u89 89),Z2144,Z2144⟩,Z3446,Z4610⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6015 u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1432 32),(R (R Z7124 u89 89) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2517 113),(R (R Z7593 u83 83) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨Z522,(R Z6780 u83 83),Z522,Z522⟩,⟨(R u96 Z1606 96),(R (R (R Z7219 u10 10) u74 74) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2946,Z7739,Z2946,Z2946⟩,Z4070⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6903 u10 10) u74 74),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1930,(R Z7325 u83 83),Z1930,Z1930⟩,Z3211,Z4386⟩,⟨⟨Z1167,Z7004,Z1167,Z1167⟩,⟨Z2231,(R Z7470 u119 119),Z2231,Z2231⟩,Z3500,Z4706⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5000,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u96 Z1245 96),(R (R Z7043 u10 10) u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2313,(R Z7512 u89 89),Z2313,Z2313⟩,Z3578⟩,⟨⟨Z288,Z6713,Z288,Z288⟩,⟨(R u21 Z1486 21),Z7153,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u116 Z2668 116),(R (R Z7623 u83 83) u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3849⟩,⟨⟨Z618,(R Z6829 u89 89),Z618,Z618⟩,⟨Z1730,(R (R (R Z7253 u10 10) u74 74) u119 119),Z1730,Z1730⟩,⟨Z3031,Z7774,Z3031,Z3031⟩,Z4150⟩,⟨⟨(R Z957 u17 17),Z6936,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1993,Z7375,Z1993,Z1993⟩,Z3325,Z4486⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5242,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7064 u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7537,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3651⟩,⟨⟨Z326,Z6738,Z326,Z326⟩,⟨(R u32 Z1533 32),(R (R Z7185 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2754,(R Z7696 u89 89),Z2754,Z2754⟩,Z3877⟩,⟨⟨Z670,(R Z6852 u119 119),Z670,Z670⟩,⟨(R Z1787 u33 33),(R (R Z7271 u10 10) u74 74),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7811,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4212⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z6960 u83 83) u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2084,(R Z7413 u83 83),Z2084,Z2084⟩,Z3395,Z4550⟩⟩,⟨⟨⟨Z186,Z5536,Z186,Z186⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7099 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2408 48),(R Z7563 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3701⟩,⟨⟨Z380,(R (R Z6759 u10 10) u74 74),Z380,Z380⟩,⟨(R u32 Z1578 32),(R (R Z7205 u10 10) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2840,(R Z7717 u89 89),Z2840,Z2840⟩,Z4004⟩,⟨⟨Z749,Z6886,Z749,Z749⟩,⟨(R (R Z1896 u33 33) u53 53),Z7298,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3158,(R Z7849 u119 119),Z3158,Z3158⟩,Z4318⟩,⟨⟨(R Z1142 u85 85),(R Z6989 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u110 Z2179 110),Z7448,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3452,Z4642⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6221 u10 10) u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1446 96),Z7130,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7597 u83 83),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3763⟩,⟨⟨(R Z533 u9 9),(R Z6795 u89 89),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1642 32),(R (R (R Z7224 u10 10) u74 74) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2965,Z7747,Z2965,Z2965⟩,Z4084⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z6908 u10 10) u74 74),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1943,(R Z7331 u83 83),Z1943,Z1943⟩,Z3236,Z4414⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z7008,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2243 48),Z7482,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3517,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4915,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1215 32),(R Z7018 u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2255 48),Z7488,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3525⟩,⟨⟨(R u65 Z238 65),(R Z6349 u83 83),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1457 96),Z7137,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2555 113),(R Z7604 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3811⟩,⟨⟨(R Z560 u67 67),Z6805,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1649 96),(R (R (R Z7240 u10 10) u74 74) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2988,(R Z7759 u119 119),Z2988,Z2988⟩,Z4110⟩,⟨⟨Z934,(R (R Z6914 u10 10) u74 74),Z934,Z934⟩,⟨Z1957,Z7354,Z1957,Z1957⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z4434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5072,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7049 u10 10) u74 74) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u110 Z2326 110),(R (R Z7518 u89 89) u119 119),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3616⟩,⟨⟨Z296,Z6721,Z296,Z296⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7168 u119 119),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7628 u83 83) u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3863⟩,⟨⟨Z633,(R (R Z6835 u89 89) u119 119),Z633,Z633⟩,⟨Z1756,(R (R Z7258 u10 10) u74 74),Z1756,Z1756⟩,⟨(R Z3047 u115 115),Z7788,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4170⟩,⟨⟨(R Z1014 u52 52),(R Z6942 u119 119),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z7393 u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3335,Z4516⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5262,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1363,Z7075,Z1363,Z1363⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7543,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3663⟩,⟨⟨Z346,Z6745,Z346,Z346⟩,⟨(R u96 Z1549 96),(R (R (R Z7191 u10 10) u74 74) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2776,(R Z7702 u89 89),Z2776,Z2776⟩,Z3882⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z6860,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1818,(R (R Z7277 u10 10) u74 74),Z1818,Z1818⟩,⟨Z3121,Z7816,Z3121,Z3121⟩,Z4246⟩,⟨⟨(R u21 Z1101 21),(R Z6966 u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2130,(R Z7421 u83 83),Z2130,Z2130⟩,Z3432,Z4578⟩⟩,⟨⟨⟨Z194,Z5603,Z194,Z194⟩,⟨(R u32 Z1418 32),(R Z7105 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2466 48),(R (R Z7583 u83 83) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3722⟩,⟨⟨(R u65 Z443 65),Z6765,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1599 96),(R (R (R Z7211 u10 10) u74 74) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2921 113),(R (R Z7729 u89 89) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4024⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6894,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1918,Z7312,Z1918,Z1918⟩,(R Z3184 u46 46),Z4350⟩,⟨⟨(R u21 Z1149 21),Z6994,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2204,Z7453,Z2204,Z2204⟩,Z3460,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4929,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1229 96),(R Z7032 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2266,(R Z7493 u83 83),Z2266,Z2266⟩,Z3555⟩,⟨⟨Z267,(R (R Z6435 u83 83) u119 119),Z267,Z267⟩,⟨(R u21 Z1477 21),Z7142,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7609 u83 83),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3826⟩,⟨⟨(R Z588 u10 10),(R Z6810 u83 83),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7245 u10 10) u74 74) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2997,(R Z7765 u119 119),Z2997,Z2997⟩,Z4126⟩,⟨⟨Z944,Z6922,Z944,Z944⟩,⟨(R u110 Z1967 110),Z7363,(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u48 (R u32 Z3284 32) 48),Z4450⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5132,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1312,Z7053,Z1312,Z1312⟩,⟨(R u110 Z2330 110),Z7526,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3620⟩,⟨⟨Z300,Z6729,Z300,Z300⟩,⟨(R u32 Z1520 32),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2712 113),(R Z7632 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3870⟩,⟨⟨(R Z641 u9 9),Z6841,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1762,(R (R Z7263 u10 10) u74 74),Z1762,Z1762⟩,⟨Z3075,(R Z7792 u119 119),Z3075,Z3075⟩,Z4186⟩,⟨⟨Z1029,Z6949,Z1029,Z1029⟩,⟨(R u48 Z2038 48),(R Z7400 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3352,Z4526⟩⟩,⟨⟨⟨Z158,Z5306,Z158,Z158⟩,⟨Z1374,Z7085,Z1374,Z1374⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7548 u119 119),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3670⟩,⟨⟨(R Z352 u67 67),(R (R Z6750 u10 10) u74 74),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z7195 u10 10) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2784,(R (R Z7708 u89 89) u119 119),Z2784,Z2784⟩,Z3978⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z6874 u119 119),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1848,(R (R (R Z7287 u10 10) u74 74) u119 119),Z1848,Z1848⟩,⟨Z3132,(R Z7828 u119 119),Z3132,Z3132⟩,Z4270⟩,⟨⟨Z1121,(R Z6970 u83 83),Z1121,Z1121⟩,⟨Z2135,(R Z7437 u89 89),Z2135,Z2135⟩,Z3437,Z4600⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5733,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1426 32),(R Z7120 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2510 113),(R Z7589 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩,⟨⟨Z512,Z6772,Z512,Z512⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7216 u10 10) u74 74) u83 83) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2933 113),Z7736,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4042⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6899,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1923,(R (R Z7321 u83 83) u89 89),Z1923,Z1923⟩,(R u110 Z3201 110),Z4366⟩,⟨⟨(R u21 Z1161 21),Z6999,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2215,Z7463,Z2215,Z2215⟩,Z3493,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4971,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1241 96),(R (R Z7039 u10 10) u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2308,(R Z7498 u83 83),Z2308,Z2308⟩,Z3561⟩,⟨⟨Z276,Z6581,Z276,Z276⟩,⟨(R u21 Z1483 21),(R Z7148 u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7614 u83 83) u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3842⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6815 u83 83),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1723,(R (R Z7249 u10 10) u74 74),Z1723,Z1723⟩,⟨(R u51 Z3017 51),Z7771,(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4142⟩,⟨⟨(R u51 Z954 51),Z6932,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1977,Z7368,Z1977,Z1977⟩,Z3322,Z4466⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5223,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1348,Z7059,Z1348,Z1348⟩,⟨Z2340,Z7534,Z2340,Z2340⟩,Z3637⟩,⟨⟨Z317,Z6734,Z317,Z317⟩,⟨(R u32 Z1530 32),(R (R Z7181 u10 10) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2734,(R Z7692 u89 89),Z2734,Z2734⟩,Z3874⟩,⟨⟨Z665,Z6848,Z665,Z665⟩,⟨(R u51 Z1775 51),(R (R (R Z7268 u10 10) u74 74) u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z3082,(R Z7799 u119 119),Z3082,Z3082⟩,Z4202⟩,⟨⟨(R u21 Z1044 21),Z6954,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2048 48),(R Z7407 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3385,Z4542⟩⟩,⟨⟨⟨Z164,Z5510,Z164,Z164⟩,⟨Z1380,Z7094,Z1380,Z1380⟩,⟨(R u48 Z2405 48),Z7560,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3680⟩,⟨⟨Z375,(R (R Z6755 u10 10) u74 74),Z375,Z375⟩,⟨(R u32 Z1574 32),(R (R Z7201 u10 10) u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u51 Z2804 51),(R (R Z7714 u89 89) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3988⟩,⟨⟨Z737,Z6882,Z737,Z737⟩,⟨Z1871,(R (R Z7291 u10 10) u74 74),Z1871,Z1871⟩,⟨Z3153,(R Z7843 u119 119),Z3153,Z3153⟩,Z4306⟩,⟨⟨Z1139,(R Z6985 u89 89),Z1139,Z1139⟩,⟨(R u110 Z2167 110),(R Z7443 u89 89),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3447,Z4614⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6193 u10 10) u74 74),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1440 96),(R Z7126 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2519 113),(R Z7594 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3760⟩,⟨⟨Z529,Z6785,Z529,Z529⟩,⟨(R u96 Z1607 96),(R (R (R Z7220 u10 10) u74 74) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2958,Z7741,Z2958,Z2958⟩,Z4078⟩,⟨⟨Z883,(R (R (R Z6904 u10 10) u74 74) u83 83),Z883,Z883⟩,⟨Z1931,(R Z7327 u83 83),Z1931,Z1931⟩,Z3222,Z4392⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7005 u119 119),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2235,Z7471,Z2235,Z2235⟩,Z3505,Z4722⟩⟩⟩,⟨⟨⟨⟨Z35,Z5001,Z35,Z35⟩,⟨(R u96 Z1247 96),(R (R Z7044 u10 10) u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2314,(R Z7513 u89 89),Z2314,Z2314⟩,Z3589⟩,⟨⟨Z289,(R (R Z6714 u10 10) u74 74),Z289,Z289⟩,⟨Z1489,(R Z7154 u119 119),Z1489,Z1489⟩,⟨(R u116 Z2671 116),(R Z7624 u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3854⟩,⟨⟨Z621,(R Z6830 u89 89),Z621,Z621⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7254 u10 10) u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z3032,Z7775,Z3032,Z3032⟩,Z4154⟩,⟨⟨Z989,Z6937,Z989,Z989⟩,⟨Z1996,(R Z7379 u119 119),Z1996,Z1996⟩,Z3326,Z4492⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5247,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7068,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2376 110) 112),Z7538,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3654⟩,⟨⟨Z330,Z6739,Z330,Z330⟩,⟨(R u32 Z1534 32),(R (R Z7186 u10 10) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7697 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3878⟩,⟨⟨Z671,Z6853,Z671,Z671⟩,⟨Z1796,(R (R Z7273 u10 10) u74 74),Z1796,Z1796⟩,⟨Z3105,(R Z7812 u119 119),Z3105,Z3105⟩,Z4218⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6961 u83 83),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7415 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3424,Z4554⟩⟩,⟨⟨⟨Z187,Z5537,Z187,Z187⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7100 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2409 48),Z7566,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3703⟩,⟨⟨Z382,(R (R (R Z6760 u10 10) u74 74) u119 119),Z382,Z382⟩,⟨(R u32 Z1579 32),(R (R Z7206 u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2864,(R (R Z7723 u89 89) u119 119),Z2864,Z2864⟩,Z4010⟩,⟨⟨Z761,Z6887,Z761,Z761⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7303 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3163,(R Z7850 u119 119),Z3163,Z3163⟩,Z4326⟩,⟨⟨(R Z1143 u85 85),(R Z6990 u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7449 u119 119),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3454,Z4652⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6223 u10 10) u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1450 96),Z7132,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7600 u83 83),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3764⟩,⟨⟨(R Z536 u9 9),Z6796,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1643 96),(R (R (R Z7225 u10 10) u74 74) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7750 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4086⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z6909 u10 10) u74 74),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1948 u46 46),(R Z7343 u89 89),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3250,Z4416⟩,⟨⟨(R u32 Z1203 32),Z7009,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2247 48),(R Z7483 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3519,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4923,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1216 32),Z7020,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2259 48),(R (R Z7490 u83 83) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3531⟩,⟨⟨Z247,(R Z6351 u83 83),Z247,Z247⟩,⟨(R u96 Z1458 96),Z7138,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2556 113),(R Z7605 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3813⟩,⟨⟨(R Z562 u67 67),(R (R Z6807 u83 83) u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1652 96),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2993,Z7762,Z2993,Z2993⟩,Z4114⟩,⟨⟨Z941,(R (R Z6915 u10 10) u74 74),Z941,Z941⟩,⟨(R u110 Z1958 110),Z7357,(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4438⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R (R Z7050 u10 10) u74 74),Z1307,Z1307⟩,⟨(R u110 Z2327 110),(R Z7521 u89 89),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3617⟩,⟨⟨Z297,Z6722,Z297,Z297⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7173 u10 10) u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7629 u83 83) u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3866⟩,⟨⟨Z634,(R Z6837 u89 89),Z634,Z634⟩,⟨Z1759,(R (R Z7260 u10 10) u74 74),Z1759,Z1759⟩,⟨(R Z3049 u115 115),Z7789,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4174⟩,⟨⟨(R Z1015 u52 52),Z6945,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7394 u119 119),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3337,Z4518⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5263,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1371,(R Z7078 u119 119),Z1371,Z1371⟩,⟨(R u112 (R u110 Z2387 110) 112),Z7544,(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3665⟩,⟨⟨(R Z347 u67 67),Z6746,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z7192 u10 10) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2781,(R Z7703 u89 89),Z2781,Z2781⟩,Z3885⟩,⟨⟨(R u110 Z706 110),Z6864,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1843 u52 52),(R (R (R Z7283 u10 10) u74 74) u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z3128 u57 57),Z7817,(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4254⟩,⟨⟨(R u21 Z1102 21),(R (R Z6967 u83 83) u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2131,(R Z7422 u83 83),Z2131,Z2131⟩,Z3433,Z4582⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5607,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1419 32),(R Z7106 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 (R Z2471 u46 46) 48),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3724⟩,⟨⟨(R u65 Z447 65),(R Z6766 u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1600 96),(R (R Z7212 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2924 113),(R Z7731 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4028⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6896,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1919,Z7313,Z1919,Z1919⟩,Z3189,Z4354⟩,⟨⟨(R u21 Z1151 21),Z6996,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2205,Z7454,Z2205,Z2205⟩,Z3488,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4935,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1232 96),Z7034,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2295,(R Z7494 u83 83),Z2295,Z2295⟩,Z3557⟩,⟨⟨Z268,(R (R Z6517 u89 89) u119 119),Z268,Z268⟩,⟨Z1478,Z7143,Z1478,Z1478⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7610 u83 83),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3827⟩,⟨⟨Z590,(R Z6811 u83 83),Z590,Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7246 u10 10) u74 74) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2999,Z7767,Z2999,Z2999⟩,Z4130⟩,⟨⟨(R u51 Z945 51),Z6927,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u110 Z1968 110),Z7365,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3317,Z4454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5146,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z7054,Z1316,Z1316⟩,⟨(R u110 Z2331 110),(R Z7527 u119 119),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3632⟩,⟨⟨Z308,(R (R Z6731 u10 10) u74 74),Z308,Z308⟩,⟨(R u32 Z1521 32),(R (R Z7178 u10 10) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2713 113),(R Z7688 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3871⟩,⟨⟨(R Z643 u9 9),(R Z6844 u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1763,(R (R Z7264 u10 10) u74 74),Z1763,Z1763⟩,⟨(R Z3077 u52 52),Z7794,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4192⟩,⟨⟨(R u116 Z1030 116),Z6950,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2041 48),Z7403,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3375,Z4530⟩⟩,⟨⟨⟨Z159,Z5429,Z159,Z159⟩,⟨Z1375,Z7088,Z1375,Z1375⟩,⟨(R u110 Z2399 110),Z7550,(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3672⟩,⟨⟨Z353,(R (R (R Z6751 u10 10) u74 74) u83 83),Z353,Z353⟩,⟨(R u96 Z1560 96),(R (R Z7197 u10 10) u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2785,(R Z7709 u89 89),Z2785,Z2785⟩,Z3980⟩,⟨⟨Z724,Z6876,Z724,Z724⟩,⟨(R u116 Z1854 116),(R (R (R Z7288 u10 10) u74 74) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3133,(R Z7829 u119 119),Z3133,Z3133⟩,Z4276⟩,⟨⟨Z1134,(R Z6982 u89 89),Z1134,Z1134⟩,⟨Z2136,(R Z7439 u89 89),Z2136,Z2136⟩,Z3439,Z4602⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5745,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1430 32),(R Z7121 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2515 113),(R Z7590 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨Z518,Z6776,Z518,Z518⟩,⟨(R u96 Z1604 96),(R (R (R Z7217 u10 10) u74 74) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2936 113),(R Z7737 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4044⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6901 u10 10) u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R Z7322 u83 83),Z1924,Z1924⟩,(R u110 Z3203 110),Z4370⟩,⟨⟨(R u21 Z1162 21),Z7001,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2229,Z7465,Z2229,Z2229⟩,Z3495,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4992,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z7040 u10 10) u74 74) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2310,(R Z7499 u83 83),Z2310,Z2310⟩,Z3566⟩,⟨⟨Z284,Z6705,Z284,Z284⟩,⟨(R u21 Z1484 21),Z7149,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7616 u83 83),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3847⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6816 u83 83),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1725,(R (R Z7250 u10 10) u74 74),Z1725,Z1725⟩,⟨Z3018,(R Z7772 u119 119),Z3018,Z3018⟩,Z4146⟩,⟨⟨(R u51 Z955 51),(R Z6933 u83 83),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1989,Z7372,Z1989,Z1989⟩,Z3323,Z4470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1351,Z7060,Z1351,Z1351⟩,⟨Z2341,(R Z7535 u119 119),Z2341,Z2341⟩,Z3639⟩,⟨⟨Z320,(R Z6735 u83 83),Z320,Z320⟩,⟨(R u32 Z1531 32),(R (R Z7183 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2748,(R (R Z7693 u89 89) u119 119),Z2748,Z2748⟩,Z3875⟩,⟨⟨Z666,Z6849,Z666,Z666⟩,⟨(R u51 Z1784 51),(R (R Z7269 u10 10) u74 74),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 Z3087 116),(R Z7808 u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4206⟩,⟨⟨(R u21 Z1050 21),(R Z6955 u119 119),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2050 48),Z7410,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3388,Z4546⟩⟩,⟨⟨⟨Z165,Z5514,Z165,Z165⟩,⟨Z1385,(R (R Z7096 u83 83) u89 89),Z1385,Z1385⟩,⟨(R u48 Z2406 48),(R Z7561 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3697⟩,⟨⟨Z377,(R (R Z6756 u10 10) u74 74),Z377,Z377⟩,⟨(R u32 Z1575 32),(R (R (R Z7202 u10 10) u74 74) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u51 Z2805 51),(R Z7715 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3990⟩,⟨⟨Z739,Z6883,Z739,Z739⟩,⟨Z1873,(R (R Z7292 u10 10) u74 74),Z1873,Z1873⟩,⟨Z3156,(R Z7844 u119 119),Z3156,Z3156⟩,Z4308⟩,⟨⟨Z1140,(R Z6987 u89 89),Z1140,Z1140⟩,⟨(R u110 Z2168 110),Z7445,(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3449,Z4618⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6205 u10 10) u74 74),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1444 96),Z7128,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7595 u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3761⟩,⟨⟨Z531,Z6791,Z531,Z531⟩,⟨(R u96 Z1608 96),(R (R (R Z7222 u10 10) u74 74) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2959,Z7743,Z2959,Z2959⟩,Z4080⟩,⟨⟨Z894,(R (R (R Z6906 u10 10) u74 74) u89 89),Z894,Z894⟩,⟨Z1934,(R (R Z7328 u83 83) u119 119),Z1934,Z1934⟩,Z3234,Z4394⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z7006,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7473,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3510,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5060,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1255,(R (R Z7045 u10 10) u74 74),Z1255,Z1255⟩,⟨Z2315,(R Z7514 u89 89),Z2315,Z2315⟩,Z3613⟩,⟨⟨Z293,Z6717,Z293,Z293⟩,⟨Z1502,Z7156,Z1502,Z1502⟩,⟨(R u116 Z2672 116),(R Z7625 u83 83),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3859⟩,⟨⟨Z622,(R Z6831 u89 89),Z622,Z622⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7255 u10 10) u74 74),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z3035,(R Z7778 u119 119),Z3035,Z3035⟩,Z4158⟩,⟨⟨Z990,Z6938,Z990,Z990⟩,⟨Z2002,(R Z7388 u119 119),Z2002,Z2002⟩,Z3327,Z4494⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5248,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7069 u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7539,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3656⟩,⟨⟨Z334,Z6740,Z334,Z334⟩,⟨(R u32 Z1535 32),(R (R Z7187 u10 10) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7698 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3879⟩,⟨⟨(R Z692 u10 10),Z6854,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z7274 u10 10) u74 74) u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3108,(R Z7813 u119 119),Z3108,Z3108⟩,Z4224⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z6962 u83 83),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7416 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3427,Z4562⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5541,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7102 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2410 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3704⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z6761 u10 10) u74 74),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1580 32),(R (R Z7207 u10 10) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2865 u52 52),(R Z7726 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4012⟩,⟨⟨Z762,(R Z6888 u83 83),Z762,Z762⟩,⟨Z1901,Z7305,Z1901,Z1901⟩,⟨(R Z3179 u46 46),(R Z7851 u119 119),(R Z3179 u46 46),(R Z3179 u46 46)⟩,Z4334⟩,⟨⟨(R Z1144 u85 85),(R Z6991 u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2189,Z7450,Z2189,Z2189⟩,Z3455,Z4654⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6307 u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1451 96),(R Z7133 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7601 u83 83) u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3784⟩,⟨⟨(R Z538 u9 9),Z6798,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1644 96),(R (R (R Z7226 u10 10) u74 74) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7751,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4094⟩,⟨⟨Z931,(R (R Z6910 u10 10) u74 74),Z931,Z931⟩,⟨(R Z1950 u46 46),(R (R Z7349 u89 89) u119 119),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),Z4422⟩,⟨⟨(R u32 Z1206 32),Z7011,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2249 48),(R Z7484 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3521,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4926,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1218 32),Z7021,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2260 48),(R Z7491 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3533⟩,⟨⟨Z261,(R Z6413 u83 83),Z261,Z261⟩,⟨Z1466,Z7140,Z1466,Z1466⟩,⟨(R u113 Z2557 113),(R Z7607 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3816⟩,⟨⟨(R Z564 u67 67),(R Z6808 u83 83),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7243 u10 10) u74 74) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2994,(R Z7763 u119 119),Z2994,Z2994⟩,Z4116⟩,⟨⟨Z942,(R (R Z6916 u10 10) u74 74),Z942,Z942⟩,⟨(R u110 Z1959 110),(R Z7358 u119 119),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4442⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5116,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,(R (R Z7051 u10 10) u74 74),Z1309,Z1309⟩,⟨(R u110 Z2328 110),Z7523,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3618⟩,⟨⟨Z298,Z6723,Z298,Z298⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7174 u10 10) u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7630 u83 83),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3868⟩,⟨⟨Z638,(R Z6838 u89 89),Z638,Z638⟩,⟨Z1760,(R (R (R Z7261 u10 10) u74 74) u119 119),Z1760,Z1760⟩,⟨(R Z3051 u115 115),Z7790,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4178⟩,⟨⟨Z1027,(R Z6946 u83 83),Z1027,Z1027⟩,⟨(R u48 Z2032 48),Z7396,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3339,Z4520⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5266,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1372,(R Z7082 u83 83),Z1372,Z1372⟩,⟨(R u112 (R u110 Z2388 110) 112),Z7545,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3666⟩,⟨⟨(R Z348 u67 67),(R (R Z6748 u10 10) u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z7193 u10 10) u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2782,(R Z7705 u89 89),Z2782,Z2782⟩,Z3974⟩,⟨⟨(R u110 Z707 110),(R Z6865 u119 119),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1844 u52 52),(R (R Z7284 u10 10) u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7823 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4260⟩,⟨⟨(R u21 Z1105 21),(R Z6968 u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2133,(R Z7434 u89 89),Z2133,Z2133⟩,Z3434,Z4584⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5658,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1424 32),(R Z7118 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2507 113),(R (R Z7586 u83 83) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3725⟩,⟨⟨(R u65 Z450 65),(R Z6768 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1601 96),(R (R Z7213 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2927 113),(R Z7732 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4030⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6897 u119 119),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1920,(R Z7316 u119 119),Z1920,Z1920⟩,(R u110 Z3190 110),Z4358⟩,⟨⟨(R u21 Z1159 21),(R Z6997 u119 119),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2212,(R Z7457 u119 119),Z2212,Z2212⟩,Z3489,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4936,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1235 96),(R (R Z7037 u10 10) u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2306,(R Z7496 u83 83),Z2306,Z2306⟩,Z3559⟩,⟨⟨Z270,(R (R Z6519 u89 89) u119 119),Z270,Z270⟩,⟨(R u21 Z1480 21),Z7145,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7611 u83 83),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3829⟩,⟨⟨(R Z591 u10 10),(R Z6813 u83 83),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7247 u10 10) u74 74) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3009,Z7768,Z3009,Z3009⟩,Z4134⟩,⟨⟨(R u51 Z946 51),(R Z6928 u119 119),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1969,(R Z7366 u119 119),Z1969,Z1969⟩,Z3319,Z4458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5147,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1325,(R Z7055 u83 83),Z1325,Z1325⟩,⟨Z2338,Z7529,Z2338,Z2338⟩,Z3633⟩,⟨⟨Z309,Z6732,Z309,Z309⟩,⟨(R u32 Z1522 32),(R (R Z7179 u10 10) u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2724 113),(R Z7689 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3872⟩,⟨⟨(R Z644 u9 9),Z6845,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1765,(R (R Z7265 u10 10) u74 74),Z1765,Z1765⟩,⟨(R Z3078 u52 52),Z7795,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4194⟩,⟨⟨(R u116 Z1031 116),Z6951,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2044 48),Z7404,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3378,Z4532⟩⟩,⟨⟨⟨Z160,Z5436,Z160,Z160⟩,⟨Z1376,(R Z7091 u119 119),Z1376,Z1376⟩,⟨(R u48 Z2403 48),Z7551,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3675⟩,⟨⟨Z354,(R (R (R Z6753 u10 10) u74 74) u89 89),Z354,Z354⟩,⟨Z1572,(R (R (R Z7198 u10 10) u74 74) u119 119),Z1572,Z1572⟩,⟨Z2786,(R Z7711 u89 89),Z2786,Z2786⟩,Z3984⟩,⟨⟨Z735,(R Z6879 u119 119),Z735,Z735⟩,⟨(R u116 Z1860 116),(R (R (R Z7289 u10 10) u74 74) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3145,Z7830,Z3145,Z3145⟩,Z4286⟩,⟨⟨Z1137,(R Z6983 u89 89),Z1137,Z1137⟩,⟨Z2138,(R (R Z7440 u89 89) u119 119),Z2138,Z2138⟩,Z3445,Z4606⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5746,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1431 32),(R Z7123 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2516 113),(R Z7592 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩,⟨⟨Z519,Z6777,Z519,Z519⟩,⟨(R u96 Z1605 96),(R (R (R Z7218 u10 10) u74 74) u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2942 u89 89),Z7738,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4050⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6902 u10 10) u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1925,(R Z7324 u83 83),Z1925,Z1925⟩,(R u110 Z3204 110),Z4378⟩,⟨⟨(R u21 Z1164 21),Z7002,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2230,Z7467,Z2230,Z2230⟩,Z3496,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4994,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1244 96),(R (R (R Z7042 u10 10) u74 74) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2312,(R Z7500 u83 83),Z2312,Z2312⟩,Z3572⟩,⟨⟨Z287,Z6707,Z287,Z287⟩,⟨Z1485,Z7150,Z1485,Z1485⟩,⟨(R (R u51 Z2600 51) u52 52),(R Z7617 u83 83),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩,Z3848⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6817 u83 83),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1727,(R (R Z7252 u10 10) u74 74),Z1727,Z1727⟩,⟨(R u51 Z3019 51),Z7773,(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4148⟩,⟨⟨(R u51 Z956 51),(R Z6935 u89 89),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1990,(R Z7373 u119 119),Z1990,Z1990⟩,Z3324,Z4476⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5236,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7061,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2347 u111 111),Z7536,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3641⟩,⟨⟨Z323,(R Z6737 u89 89),Z323,Z323⟩,⟨(R u32 Z1532 32),(R (R (R Z7184 u10 10) u74 74) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2749,(R Z7695 u89 89),Z2749,Z2749⟩,Z3876⟩,⟨⟨Z669,Z6851,Z669,Z669⟩,⟨(R u51 Z1785 51),(R (R Z7270 u10 10) u74 74),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u116 Z3093 116),Z7810,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4210⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6958,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2083,(R (R Z7412 u83 83) u89 89),Z2083,Z2083⟩,Z3393,Z4548⟩⟩,⟨⟨⟨Z184,Z5521,Z184,Z184⟩,⟨Z1405,(R Z7097 u83 83),Z1405,Z1405⟩,⟨(R u48 Z2407 48),(R Z7562 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3699⟩,⟨⟨Z379,(R (R Z6757 u10 10) u74 74),Z379,Z379⟩,⟨(R u32 Z1576 32),(R (R (R Z7204 u10 10) u74 74) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2807,(R Z7716 u89 89),Z2807,Z2807⟩,Z3998⟩,⟨⟨Z747,(R (R Z6884 u10 10) u74 74),Z747,Z747⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7294 u83 83),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3157,Z7846,Z3157,Z3157⟩,Z4314⟩,⟨⟨Z1141,(R (R Z6988 u89 89) u119 119),Z1141,Z1141⟩,⟨Z2170,Z7446,Z2170,Z2170⟩,Z3451,Z4628⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R (R Z6219 u10 10) u74 74) u119 119),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1445 96),Z7129,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7596 u83 83),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3762⟩,⟨⟨Z532,(R Z6793 u83 83),Z532,Z532⟩,⟨(R u32 Z1640 32),(R (R (R (R Z7223 u10 10) u74 74) u83 83) u119 119),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2962,(R Z7744 u119 119),Z2962,Z2962⟩,Z4082⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6907 u10 10) u74 74),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1937,(R Z7330 u83 83),Z1937,Z1937⟩,Z3235,Z4400⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z7007,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7479 u119 119),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3512,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5061,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7046 u10 10) u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2316 u46 46),(R Z7515 u89 89),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3614⟩,⟨⟨Z294,(R Z6718 u83 83),Z294,Z294⟩,⟨Z1508,(R Z7163 u119 119),Z1508,Z1508⟩,⟨(R u116 Z2673 116),(R Z7626 u83 83),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3860⟩,⟨⟨Z628,(R Z6832 u89 89),Z628,Z628⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7256 u10 10) u74 74),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z3041,Z7781,Z3041,Z3041⟩,Z4162⟩,⟨⟨Z991,Z6939,Z991,Z991⟩,⟨Z2016,Z7389,Z2016,Z2016⟩,Z3328,Z4506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5250,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1360,Z7072,Z1360,Z1360⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7541,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3660⟩,⟨⟨Z335,Z6741,Z335,Z335⟩,⟨(R u96 Z1546 96),(R (R Z7188 u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7700 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3880⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z6858,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7275 u10 10) u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3109,(R Z7814 u119 119),Z3109,Z3109⟩,Z4232⟩,⟨⟨Z1095,(R Z6963 u83 83),Z1095,Z1095⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7418 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3428,Z4564⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5591,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7103 u83 83) u119 119),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2411 48),(R (R Z7580 u83 83) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3706⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z6762 u10 10) u74 74),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1581 32),(R (R Z7208 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2866 u52 52),(R (R Z7727 u89 89) u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4014⟩,⟨⟨(R Z771 u80 80),Z6891,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1911,(R Z7307 u83 83),Z1911,Z1911⟩,(R Z3181 u46 46),Z4338⟩,⟨⟨(R Z1145 u85 85),Z6992,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2193,Z7451,Z2193,Z2193⟩,Z3456,Z4658⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6345,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1452 96),Z7135,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2553 113),(R Z7602 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3787⟩,⟨⟨Z542,(R Z6802 u119 119),Z542,Z542⟩,⟨(R u96 Z1645 96),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7752,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4100⟩,⟨⟨Z932,(R (R Z6912 u10 10) u74 74),Z932,Z932⟩,⟨(R u110 Z1955 110),(R Z7351 u89 89),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R (R Z3260 u111 111) u128 128),Z4426⟩,⟨⟨(R u32 Z1210 32),(R Z7012 u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2253 48),(R Z7485 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3522,Z4904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25262 ok25262)
