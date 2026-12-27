import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30437 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 16174686377) (lf 7896161336625625464904) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 909804095509020684) (lf 5436416017) (lf 5436416017)) (lf 140204444672215)) (node (node (lf 9961593105864873607183) (lf 9297933718055750565916) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 16778772667) (lf 1157516373229092878) (lf 16778772667) (lf 16778772667)) (node (lf 6376087579) (lf 9002893891570336563214) (lf 6376087579) (lf 6376087579)) (lf 140204578824383)) (node (node (lf 10404369013426366930954) (lf 9371864810638310735902) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 46734143692805) (lf 13153894433) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194915959185433296928) (lf 130849266090010) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359007)) (node (node (lf 101716168335525) (lf 9298122879135705120814) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 1157559260625666158) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 111063962566726) (lf 69826572574767) (lf 69826572574767)) (lf 3162451))) (node (node (node (lf 9740205152083657170948) (lf 8043618164838932889616) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16443154597) (lf 9371927891819419615318) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 107761535320076) (lf 1744981) (lf 1744981)) (lf 136905775554793)) (node (node (lf 82209907429036952849072136) (lf 8043618171436002656284) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 141298384551958) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 135247849275414) (lf 6241869909) (lf 6241869909)) (lf 3162371)) (node (node (lf 34636696838159) (lf 7896026211044618059816) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661570236615) (lf 16375619700) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908841) (lf 111061680865316) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 33538124849165) (lf 9298140896832749518900) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 7305550239107557474312) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722695761) (lf 135255500439656) (lf 62129722695761) (lf 62129722695761)) (lf 3490145))) (node (node (node (lf 5033385995) (lf 8855148807692109463576) (lf 5033385995) (lf 5033385995)) (node (lf 135252682408119) (lf 134151224172660) (lf 135252682408119) (lf 135252682408119)) (node (lf 7986667543) (lf 9002920912068589207564) (lf 7986667543) (lf 7986667543)) (lf 17114833147)) (node (node (lf 14295474329) (lf 9372080982320913285148) (lf 14295474329) (lf 14295474329)) (node (lf 12819292319) (lf 141304022384662) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 107756703334422) (lf 16980353229) (lf 16980353229)) (lf 3178761)) (node (node (lf 1319065) (lf 6862999539014284247086) (lf 1319065) (lf 1319065)) (node (lf 119310502125765) (lf 135250735710258) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355079848104) (lf 9224434976534976888868) (lf 136355079848104) (lf 136355079848104)) (lf 3350935)) (node (node (lf 26941189316623) (lf 9150548930943806783542) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556239) (lf 9224110701968642834440) (lf 61028197556239) (lf 61028197556239)) (node (lf 16779231476) (lf 1062958370958917682) (lf 16779231476) (lf 16779231476)) (lf 3539313))) (node (node (node (lf 94568470151309) (lf 6715326497336932417564) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416622761) (lf 1098966828892192776) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 129751902421006) (lf 5973385241) (lf 5973385241)) (lf 114852675792886373586534460)) (node (node (lf 10330573028833030774792) (lf 8855256897381701435422) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564857) (lf 11141390374) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 909817289648668698) (lf 14967070879) (lf 14967070879)) (lf 3293463)) (node (node (lf 161631833489447) (lf 8855274920576303972398) (lf 161631833489447) (lf 161631833489447)) (node (lf 1663051) (lf 1157560357452955718) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 13288128562) (lf 62129722466349) (lf 62129722466349)) (lf 3260743)) (node (node (lf 1071961176664227982) (lf 8043744288718243676218) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 1107960283043086344) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104933028021) (lf 9076861041537218084932) (lf 139104933028021) (lf 139104933028021)) (lf 3506553)))) (node (node (node (node (lf 4630585349) (lf 7895891089861657165840) (lf 4630585349) (lf 4630585349)) (node (lf 168229171806259) (lf 9372081006510169096264) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 882782497342177292) (lf 16174948559) (lf 16174948559)) (lf 17114783927)) (node (node (lf 113811198828687) (lf 9371729701549977747484) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 141296774037518) (lf 8389107771) (lf 8389107771)) (node (lf 6107521051) (lf 9076689875064563744782) (lf 6107521051) (lf 6107521051)) (lf 9445881521099733975230)) (node (node (lf 51129237069837) (lf 8855401012569777553438) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857246212) (lf 13288128545) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105567) (lf 1098989367538040858) (lf 2105567) (lf 2105567)) (lf 3260709)) (node (node (lf 101716168335497) (lf 9298140893534214635566) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 1157560360539963508) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 134153707094086) (lf 7449731119) (lf 7449731119)) (lf 3293523))) (node (node (node (lf 110512261243017) (lf 9150548910053085855760) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772698647) (lf 9372081014206750490710) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433477) (lf 129751768203276) (lf 7852433477) (lf 7852433477)) (lf 9445854496202495295672)) (node (node (lf 6493974569610265067656) (lf 9371783744745506291740) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341791) (lf 17247387670) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1107975676205760534) (lf 6241820749) (lf 6241820749)) (lf 3227907)) (node (node (lf 104464343359630) (lf 9371783751342576058408) (lf 104464343359630) (lf 104464343359630)) (node (lf 1646665) (lf 16778215457) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 134151425392676) (lf 66527500509225) (lf 66527500509225)) (lf 3457327)) (node (node (lf 97318390243469) (lf 9297996782744185028662) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 9126985736) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279994892218925104) (lf 135255768875116) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3211625))) (node (node (node (lf 24740152582149) (lf 8855256894083166552088) (lf 24740152582149) (lf 24740152582149)) (node (lf 3825655861) (lf 88519813021704) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 909805195020648462) (lf 135804653068487) (lf 135804653068487)) (lf 1144052860663316666)) (node (node (lf 30238650343447) (lf 6862963501421172195358) (lf 30238650343447) (lf 30238650343447)) (node (lf 9371806279240076607646) (lf 130852689133594) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 135247849472022) (lf 6376087639) (lf 6376087639)) (lf 3244301)) (node (node (lf 1315079681447624741) (lf 9371756733043346669614) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119310502125705) (lf 1157536168062566468) (lf 119310502125705) (lf 119310502125705)) (node (lf 893003) (lf 111061815083046) (lf 893003) (lf 893003)) (lf 3473729)) (node (node (lf 91277957943850287122137102) (lf 9371927874227233570870) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 107761266884616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528305913909) (lf 1098989367538040882) (lf 66528305913909) (lf 66528305913909)) (lf 3342709))) (node (node (node (lf 918828892453732493) (lf 7600770212876601507868) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622809) (lf 725157614727577612) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 137448483930126) (lf 14564384981) (lf 14564384981)) (lf 9445872513899808129212)) (node (node (lf 17044376608779) (lf 7527109338470707314718) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548473) (lf 891803996489564198) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 1107976775717404698) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 12215189671) (lf 7600959373956556062766) (lf 12215189671) (lf 12215189671)) (node (lf 6107553867) (lf 1157560357721391178) (lf 6107553867) (lf 6107553867)) (node (lf 132507057627309) (lf 15972810802) (lf 132507057627309) (lf 132507057627309)) (lf 3457353)) (node (node (lf 7583703085) (lf 9150566947541339553850) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 9002902895471056437256) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 9076707920249398837318) (lf 2023543) (lf 2023543)) (lf 3375485)))) (node (node (node (node (lf 1122313) (lf 6420178585559972954128) (lf 1122313) (lf 1122313)) (node (lf 64325524299827) (lf 9372081008709192351820) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 1125976880844062732) (lf 14027432081) (lf 14027432081)) (lf 2039929)) (node (node (lf 927837191354318991) (lf 7896026204447548293148) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094009373) (lf 1157555955648282638) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139083) (lf 9076842997451894620174) (lf 138003542139083) (lf 138003542139083)) (lf 1056895)) (node (node (lf 990895282853224588) (lf 9298140884738121613342) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13691846853) (lf 15570108449) (lf 13691846853) (lf 13691846853)) (node (lf 2105565) (lf 1126030756914511898) (lf 2105565) (lf 2105565)) (lf 3227943)) (node (node (lf 128105521160357) (lf 9372026949020989390894) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 630578716367486984) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191861423) (lf 129755928952906) (lf 132507191861423) (lf 132507191861423)) (lf 3539285))) (node (node (node (lf 109962438312073) (lf 6862891440528599253016) (lf 109962438312073) (lf 109962438312073)) (node (lf 65424633258007) (lf 9372063002007264231514) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804037) (lf 137448349712396) (lf 14832804037) (lf 14832804037)) (lf 69827377979451)) (node (node (lf 7674638256168252833928) (lf 8043708243428550230044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 141302814277654) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 13288128534) (lf 6241755165) (lf 6241755165)) (lf 3326211)) (node (node (lf 999903581619609742) (lf 9298140890235679752232) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729796874311) (lf 141300398063666) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598065704) (lf 8560172045895129923620) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277107)) (node (node (lf 130303739076749) (lf 7822347328837284118582) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 9127018504) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507191877809) (lf 137454926381166) (lf 132507191877809) (lf 132507191877809)) (lf 3457387))) (node (node (node (lf 42334217707533) (lf 9371864807339775852568) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639541) (lf 17248092168) (lf 8120639541) (lf 8120639541)) (node (lf 135254427492550) (lf 90169483231246) (lf 135254427492550) (lf 135254427492550)) (lf 68727732084797)) (node (node (lf 1252030385236410391) (lf 6862972508620426952734) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1056831) (lf 11006148641) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 1107993268392067094) (lf 8523604055) (lf 8523604055)) (lf 3408145)) (node (node (lf 99517413531813) (lf 7822239238048180518958) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 1157560357318737988) (lf 128107668906181) (lf 128107668906181)) (node (lf 1630370142700273738) (lf 134151559610406) (lf 1630370142700273738) (lf 1630370142700273738)) (lf 3178821)) (node (node (lf 131404458746023) (lf 8043681238323460374586) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300615) (lf 129751499767816) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675405039931916340) (lf 7453376426261984362564) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3277175))) (node (node (node (lf 43433863553039) (lf 8855148809891132719132) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624193450011) (lf 1157554856002420748) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 1044913185855258638) (lf 14564368585) (lf 14564368585)) (lf 69827243663423)) (node (node (lf 50029725442059) (lf 8043618172535514284062) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515681) (lf 1157559255793827878) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 13556596762) (lf 778333) (lf 778333)) (lf 3244315)) (node (node (lf 22542605918217) (lf 7822347324439237607470) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1108013062487457896) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957301805228) (lf 108864805060676) (lf 131957301805228) (lf 131957301805228)) (lf 3391821)) (node (node (lf 11879702701) (lf 9372026955618059157562) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 9003083039456151584776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826975031351) (lf 9076843030437243453514) (lf 69826975031351) (lf 69826975031351)) (lf 3473789)))) (node (node (node (node (lf 22541666230281) (lf 7895918111459421437968) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416622757) (lf 9150666041026793046100) (lf 12416622757) (lf 12416622757)) (node (lf 185823505596500) (lf 9224110704167666089996) (lf 185823505596500) (lf 185823505596500)) (lf 66528306077753)) (node (node (lf 26939175854089) (lf 7527109337371195686940) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058221) (lf 1157560353694859278) (lf 12685058221) (lf 12685058221)) (node (lf 137453853442267) (lf 91262015455254) (lf 137453853442267) (lf 137453853442267)) (lf 2105599)) (node (node (lf 52228882915351) (lf 7379481348182792060968) (lf 52228882915351) (lf 52228882915351)) (node (lf 179225630408775) (lf 17248911468) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 7453232293481722200100) (lf 1777825) (lf 1777825)) (lf 3424553)) (node (node (lf 8560118009301034123428) (lf 9371765743541136310324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 9002641686692668473352) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436039342) (lf 137452510462026) (lf 131957436039342) (lf 131957436039342)) (lf 3375457))) (node (node (node (lf 1812045835) (lf 6862900447727854010392) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855638) (lf 88520082333708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986733143) (lf 1107962482066341900) (lf 7986733143) (lf 7986733143)) (lf 8523833435)) (node (node (lf 1482909) (lf 9150566931048665137180) (lf 1482909) (lf 1482909)) (node (lf 12819325111) (lf 134151224066070) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 15972810774) (lf 16980353243) (lf 16980353243)) (lf 3482023)) (node (node (lf 270361) (lf 8043618180232095678508) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877828) (lf 141300800766002) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 8560199067492894195748) (lf 136904835670185) (lf 136904835670185)) (lf 3424565)) (node (node (lf 1062952877965025420) (lf 9150539923744552026166) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556295) (lf 1125974681820807176) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818463007429755056) (lf 891820483057057842) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3441009))) (node (node (node (lf 81000834017453136196747268) (lf 6198817663272125448220) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416639157) (lf 1044923633363648520) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 107761669537806) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658419804)) (node (node (lf 1253401) (lf 8043591150937750011934) (lf 1253401) (lf 1253401)) (node (lf 1056825) (lf 1157533966891794468) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 1107996566926999574) (lf 8523603999) (lf 8523603999)) (lf 3522833)) (node (node (lf 1368103) (lf 9297978763947629002798) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1157554859894734918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 8707745999584586399782) (lf 8389500973) (lf 8389500973)) (lf 3342661)) (node (node (lf 1071961176731410598) (lf 8043708259921224646714) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 137448081276936) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549845) (lf 8560199085085080240196) (lf 16980549845) (lf 16980549845)) (lf 3408249))) (node (node (node (lf 43433863667727) (lf 6862945485923151052828) (lf 43433863667727) (lf 43433863667727)) (node (lf 12752224443) (lf 1157559254048997388) (lf 12752224443) (lf 12752224443)) (node (lf 16711884953) (lf 1107963581577969678) (lf 16711884953) (lf 16711884953)) (lf 115457138711704186634616894)) (node (node (lf 50031738740763) (lf 9371783745845017919518) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105505) (lf 1157562554328760358) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 16375513114) (lf 761937) (lf 761937)) (lf 3391773)) (node (node (lf 57727112224777) (lf 9150539919346505515054) (lf 57727112224777) (lf 57727112224777)) (node (lf 14631403723) (lf 1157559260491448428) (lf 14631403723) (lf 14631403723)) (node (lf 8523751535) (lf 130855037943876) (lf 8523751535) (lf 8523751535)) (lf 3359055)) (node (node (lf 11879686313) (lf 9371864833728054919240) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 78074720927756) (lf 5436465169) (lf 5436465169)) (lf 1684415537855774774) (lf 3383707))))) (node (node (node (node (node (lf 17314168836) (lf 3539327) (lf 17314168836) (lf 17314168836)) (node (lf 32439284441139) (lf 9150539933640156676168) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 1107962482066112524) (lf 7583965201) (lf 7583965201)) (lf 140204444672183)) (node (node (lf 9961593105864873598986) (lf 6715398554930970476572) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124085) (lf 9529729038) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 9076680867865308987406) (lf 52232909840411) (lf 52232909840411)) (lf 140204578693311)) (node (node (lf 10404369013426501148682) (lf 8043708244528061857822) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11953868503918762827780) (lf 13154656324) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827037) (lf 134148203626522) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 92919941079177) (lf 9371909855430677545006) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 1108016361022341230) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856700463) (lf 127556637229126) (lf 62129856700463) (lf 62129856700463)) (lf 3195219))) (node (node (node (lf 9740205152083657228297) (lf 9371783738148436525072) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1098981675520925860) (lf 9150666042126304673878) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385285) (lf 108861046964236) (lf 5973385285) (lf 5973385285)) (lf 9445854497302812360888)) (node (node (lf 82209907429036952849055752) (lf 8855274910680699322396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 270358) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 11006148630) (lf 6241869901) (lf 6241869901)) (lf 3187075)) (node (node (lf 52231030431767) (lf 9371765736944066543656) (lf 52231030431767) (lf 52231030431767)) (node (lf 13826064583) (lf 17248977012) (lf 13826064583) (lf 13826064583)) (node (lf 66528037642313) (lf 127554355527716) (lf 66528037642313) (lf 66528037642313)) (lf 3506477)) (node (node (lf 59926403915789) (lf 9371927873127721943092) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 7453124191697502322696) (lf 114912724033677) (lf 114912724033677)) (node (lf 111225898279995991999184944) (lf 137454523727976) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3514795))) (node (node (node (lf 1155085) (lf 6715371531134182948888) (lf 1155085) (lf 1155085)) (node (lf 135252279746726) (lf 137449759055994) (lf 135252279746726) (lf 135252279746726)) (node (lf 65427317907479) (lf 9076707888363561631756) (lf 65427317907479) (lf 65427317907479)) (lf 16980599003)) (node (node (lf 14295670937) (lf 6862945487022662680606) (lf 14295670937) (lf 14295670937)) (node (lf 17114325175) (lf 90170758299674) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 108856349179926) (lf 14832738461) (lf 14832738461)) (lf 3211529)) (node (node (lf 1319057) (lf 7822230230848925761582) (lf 1319057) (lf 1319057)) (node (lf 128106595147973) (lf 141303753916466) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621220008) (lf 11140481062) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375425)) (node (node (lf 34637770711055) (lf 9298122883533751631926) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 91268592222216) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 1098987168514752562) (lf 2007157) (lf 2007157)) (lf 3178869))) (node (node (node (lf 112160656195725) (lf 6862900449926877265948) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622837) (lf 1157559253780561928) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 130851414065166) (lf 8120901705) (lf 8120901705)) (lf 139105067180221)) (node (node (lf 12416393353) (lf 9150404802561591132190) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 17248337958) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 1071946878649925658) (lf 14967038159) (lf 14967038159)) (lf 3326231)) (node (node (lf 161631833538599) (lf 9150422825756193669166) (lf 161631833538599) (lf 161631833538599)) (node (lf 5302231115) (lf 1157562556476244038) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 13556596786) (lf 68726792233005) (lf 68726792233005)) (lf 3293511)) (node (node (lf 3288719405) (lf 9298122885732774887482) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 7453367386077380771848) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641074869) (lf 9076870048736472842308) (lf 136905641074869) (lf 136905641074869)) (lf 3539321)))) (node (node (node (node (lf 2483134469) (lf 5829873768000938803216) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 9371900864724097204300) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1044912086343434252) (lf 14027448465) (lf 14027448465)) (lf 16577650871)) (node (node (lf 95668115996815) (lf 6862999529118679597084) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094074925) (lf 891801246435426318) (lf 4094074925) (lf 4094074925)) (node (lf 8255135771) (lf 8560199055398266290190) (lf 8255135771) (lf 8255135771)) (lf 9445881521099197104318)) (node (node (lf 10478164998020239958042) (lf 9371909846634584522782) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111747322053) (lf 13288874054) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 1126010965704917018) (lf 1826977) (lf 1826977)) (lf 3309861)) (node (node (lf 128104447402121) (lf 9371927869829187059758) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 1126035157578367094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438094895) (lf 135253218738246) (lf 69826438094895) (lf 69826438094895)) (lf 3342675))) (node (node (node (lf 92369178460297) (lf 9372026932528314974224) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424767508503) (lf 9298239996915272777818) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262711230532) (lf 130851279847436) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 2056315)) (node (node (lf 7674566190327676371080) (lf 8043681221830785957916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341883) (lf 141300532297750) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 11140382742) (lf 8389369941) (lf 8389369941)) (lf 3260675)) (node (node (lf 122056529404046) (lf 9371846801737359360040) (lf 122056529404046) (lf 122056529404046)) (node (lf 48933166964805) (lf 16778535034) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361844068098120) (lf 135250937036836) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506479)) (node (node (lf 130304007577765) (lf 7822320307239519846454) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 74770146312200) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107241) (lf 137454792163436) (lf 132507192107241) (lf 132507192107241)) (lf 3260777))) (node (node (node (lf 42332338626565) (lf 9150404799263056248856) (lf 42332338626565) (lf 42332338626565)) (node (lf 3825655833) (lf 738678858701897736) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101254) (lf 1107963581577740302) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2072701)) (node (node (lf 47830836387863) (lf 7895981169550786134046) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 141303619682330) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 891820483057057814) (lf 6376087631) (lf 6376087631)) (lf 3211535)) (node (node (lf 1315075283132653572) (lf 6863008546213539004462) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128106595147913) (lf 1157552660737228868) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007727) (lf 127554489745446) (lf 1007727) (lf 1007727)) (lf 3506497)) (node (node (lf 131403519221927) (lf 9372026953419035902006) (lf 131403519221927) (lf 131403519221927)) (node (lf 100948774286038799349235726) (lf 108860778528776) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 1107996566926999602) (lf 68727329169461) (lf 68727329169461)) (lf 3162487))) (node (node (node (lf 1171471) (lf 7822131141761518780444) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 738678858970333196) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 882783596854001678) (lf 14564384969) (lf 14564384969)) (lf 9445872510601273245884)) (node (node (lf 32437673631771) (lf 7600896314765679738910) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 1157536166049300518) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 409626) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 12215238823) (lf 8855337970971087274030) (lf 12215238823) (lf 12215238823)) (node (lf 5302214667) (lf 1157554862176436328) (lf 5302214667) (lf 5302214667)) (node (lf 139104127393965) (lf 16375513138) (lf 139104127393965) (lf 139104127393965)) (lf 3490121)) (node (node (lf 3288670225) (lf 9298140900131284402234) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491791) (lf 9076689871766028861448) (lf 131406606491791) (lf 131406606491791)) (node (lf 69827109511255) (lf 9076843028238220197958) (lf 69827109511255) (lf 69827109511255)) (lf 3391869)))) (node (node (node (node (lf 13745036271621) (lf 6862900443329807499280) (lf 13745036271621) (lf 13745036271621)) (node (lf 64324987412517) (lf 9150539936938691559502) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 90169349013516) (lf 16174948553) (lf 16174948553)) (lf 66528440393833)) (node (node (lf 113261375897743) (lf 8043600157037493141532) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107757) (lf 1098966829294845966) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 8781713106670514438158) (lf 138003676356811) (lf 138003676356811)) (lf 1056893)) (node (node (lf 1302559) (lf 9371927861033094037534) (lf 1302559) (lf 1302559)) (node (lf 14228717765) (lf 15570575464) (lf 14228717765) (lf 14228717765)) (node (lf 1810593) (lf 1126034055449444378) (lf 1810593) (lf 1810593)) (lf 3260711)) (node (node (lf 128104447385737) (lf 9298276001523035996206) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 6051162634893771505672) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 130855440597066) (lf 140203773255855) (lf 140203773255855)) (lf 3359067))) (node (node (node (lf 900812294652559497) (lf 7895909108658213191704) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65425170161687) (lf 9372063014101892137072) (lf 65425170161687) (lf 65425170161687)) (node (lf 16443416773) (lf 891789696731332620) (lf 16443416773) (lf 16443416773)) (lf 8389615707)) (node (node (lf 1286297) (lf 8043735265026314502172) (lf 1286297) (lf 1286297)) (node (lf 4228243487) (lf 129753177489430) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 13556596758) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 1318945) (lf 9371927866530652176424) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 108862456250418) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803273) (lf 8707745998485074772004) (lf 136905372803273) (lf 136905372803273)) (lf 3309875)) (node (node (lf 846773498580074636) (lf 8855364996966898057270) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8707854109071898083468) (lf 74770146344968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107210014896) (lf 135256305746036) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3285391))) (node (node (node (lf 42333143932933) (lf 8855401009271242670104) (lf 42333143932933) (lf 42333143932933)) (node (lf 3825541145) (lf 88519813251080) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 7231862345302922264590) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 68727732019293)) (node (node (lf 1252047977422454807) (lf 7895990176750040891422) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 499769) (lf 11007172644) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 909835981346619414) (lf 6376054815) (lf 6376054815)) (lf 3440913)) (node (node (lf 11544101029) (lf 7896026214343152943150) (lf 11544101029) (lf 11544101029)) (node (lf 119310502109321) (lf 1126007669787672644) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 135251071254566) (lf 1941613) (lf 1941613)) (lf 3195205)) (node (node (lf 131403384938639) (lf 9298059835337991585850) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 130851011411976) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675407238955171892) (lf 8560181070686570725444) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3309943))) (node (node (node (lf 25840603750411) (lf 9150296715071022415900) (lf 25840603750411) (lf 25840603750411)) (node (lf 67623924949019) (lf 1071945231396356108) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 1062927584633176078) (lf 16711885013) (lf 16711885013)) (lf 69826975227999)) (node (node (lf 50031738724379) (lf 8855274911780210950174) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105529) (lf 1107976778603741222) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 15570108442) (lf 778329) (lf 778329)) (lf 3277083)) (node (node (lf 57727112241189) (lf 9298086850338686091310) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 1157560359734657128) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554371571884) (lf 111063828348996) (lf 138554371571884) (lf 138554371571884)) (lf 3457357)) (node (node (lf 11879702697) (lf 9298276008120105762874) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 9076870015751124008968) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1684415537923154006) (lf 9076897073632771997770) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3506557)))) (node (node (node (node (lf 40133852274697) (lf 8043492064049366286352) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702591025317) (lf 9372026969911710318676) (lf 134702591025317) (lf 134702591025317)) (node (lf 22683500628) (lf 91268860657676) (lf 22683500628) (lf 22683500628)) (lf 113643749955258445950812216)) (node (node (lf 26939175837705) (lf 7600896313666168111132) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058205) (lf 1125988427059118094) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051466) (lf 213014) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105597)) (node (node (lf 34636696870927) (lf 8855220874082240544808) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167279687) (lf 15973228654) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 11006263332) (lf 2105553) (lf 2105553)) (lf 3457321)) (node (node (lf 8560118009301034123400) (lf 8043618184630142189620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629963) (lf 9224002615577585745928) (lf 130306960629963) (lf 130306960629963)) (node (lf 139654017433774) (lf 129757942218856) (lf 139654017433774) (lf 139654017433774)) (lf 3408225))) (node (node (node (lf 5033271307) (lf 7379409281792660979736) (lf 5033271307) (lf 5033271307)) (node (lf 135802505322663) (lf 88520216551438) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054807) (lf 9224254819355742208012) (lf 6376054807) (lf 6376054807)) (lf 8523833403)) (node (node (lf 1745053) (lf 9298140883638609985564) (lf 1745053) (lf 1745053)) (node (lf 12819325103) (lf 141303619682326) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 16375513110) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 270353) (lf 9371864818334892130348) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 141302814277682) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355549880520) (lf 9002920925262728740900) (lf 136355549880520) (lf 136355549880520)) (lf 3359031)) (node (node (lf 1062952877763625100) (lf 9371900852629469298742) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 6125057697579801018376) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023669) (lf 909834881834975282) (lf 2023669) (lf 2023669)) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 6346391615862070296604) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639145) (lf 1157552656710696968) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 108861181181966) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658419772)) (node (node (lf 10330428900450345598984) (lf 6863008537417445982238) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1056817) (lf 1157554857613033508) (lf 1056817) (lf 1056817)) (node (lf 14967070935) (lf 1126010965704917014) (lf 14967070935) (lf 14967070935)) (lf 3211543)) (node (node (lf 30239724216359) (lf 7600896323561772761134) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 1157555959406379078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315497005) (lf 9224281855247157641254) (lf 7315497005) (lf 7315497005)) (lf 3162439)) (node (node (lf 1071953480082833550) (lf 8855364999165921312826) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439695047) (lf 891787497708077064) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980549813) (lf 9002920942854914785348) (lf 16980549813) (lf 16980549813)) (lf 3424633))) (node (node (node (lf 9961448981879765196810) (lf 8043537106642709839900) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 137451705696443) (lf 1107974028415385612) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 7305793436785970806798) (lf 1794139) (lf 1794139)) (lf 115457138711704186097745982)) (node (node (lf 50031738707979) (lf 8043681222930297585694) (lf 50031738707979) (lf 50031738707979)) (node (lf 9445588753034933305504) (lf 409633) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 16509747226) (lf 1056857) (lf 1056857)) (lf 3440925)) (node (node (lf 89464347826477860678582280) (lf 9298113871936450363438) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14631420107) (lf 1108015261510713452) (lf 14631420107) (lf 14631420107)) (node (lf 7584211023) (lf 134153572876356) (lf 7584211023) (lf 7584211023)) (lf 3408207)) (node (node (lf 11879686289) (lf 7896134315027861192776) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 76967558955020) (lf 7583965261) (lf 7583965261)) (lf 17114800375) (lf 3408255))))) (node (node (node (node (node (lf 872488965) (lf 5829855753602429288464) (lf 872488965) (lf 872488965)) (node (lf 168228903354419) (lf 9371909869724328706120) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 738667307118837772) (lf 14027448525) (lf 14027448525)) (lf 136905775308983)) (node (node (lf 96217938927759) (lf 6862972507520915324956) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 10805690382) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 7453376396575170412558) (lf 67626341195803) (lf 67626341195803)) (lf 140204310388959)) (node (node (lf 1286173) (lf 8043735266125826129950) (lf 1286173) (lf 1286173)) (node (lf 1459208065542299652) (lf 13154394180) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827033) (lf 1098987168514752538) (lf 1827033) (lf 1827033)) (lf 3178789)) (node (node (lf 128104447402149) (lf 8855419035764380090414) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 1157560360137310318) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 129755660517446) (lf 8523735119) (lf 8523735119)) (lf 3227987))) (node (node (node (lf 110511187435657) (lf 8043681215233716191248) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 9372026971011221946454) (lf 1499191) (lf 1499191)) (node (lf 7852466261) (lf 111060070252556) (lf 7852466261) (lf 7852466261)) (lf 9445854497302812229816)) (node (node (lf 79724190736521) (lf 9150422815860589019164) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 1318934) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 909817289648668694) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 86441664369572614550798350) (lf 8043618178033072422952) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14362935495) (lf 16509837430) (lf 14362935495) (lf 14362935495)) (node (lf 66528037642281) (lf 129753378816036) (lf 66528037642281) (lf 66528037642281)) (lf 3522861)) (node (node (lf 11068316686594672459788) (lf 9372026952319524274228) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323533) (lf 8559928836122088685576) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991998988336) (lf 130857722298476) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539297))) (node (node (node (lf 42334217674763) (lf 7895990173451506008088) (lf 42334217674763) (lf 42334217674763)) (node (lf 1107989974287311014) (lf 725156514947497992) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 9224281840953506480140) (lf 65426780905495) (lf 65426780905495)) (lf 16980598971)) (node (node (lf 14295670941) (lf 8043537107742221467678) (lf 14295670941) (lf 14295670941)) (node (lf 12819226783) (lf 1318938) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 111055640870934) (lf 16980353181) (lf 16980353181)) (lf 3227913)) (node (node (lf 1351717) (lf 9150395804158429397038) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 141304022384690) (lf 110514274869385) (lf 110514274869385)) (node (lf 909421) (lf 107763280150566) (lf 909421) (lf 909421)) (lf 3408193)) (node (node (lf 61026049777679) (lf 9371909859828724056118) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 7231871349203642138632) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 1107994367903711282) (lf 68727597867093) (lf 68727597867093)) (lf 3277173))) (node (node (node (lf 112161729937549) (lf 7379409283991684235292) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416524441) (lf 1107974028146950152) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 134149948997646) (lf 5973286937) (lf 5973286937)) (lf 139104664527037)) (node (node (lf 14563877001) (lf 9371765731446508404766) (lf 14563877001) (lf 14563877001)) (node (lf 1564833) (lf 141298384650278) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 1125990074983677978) (lf 17114587351) (lf 17114587351)) (lf 3375385)) (node (node (lf 100617059377319) (lf 9297996778346138517550) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107537483) (lf 1044946175029739594) (lf 6107537483) (lf 6107537483)) (node (lf 139104396091597) (lf 15570108466) (lf 139104396091597) (lf 139104396091597)) (lf 3342663)) (node (node (lf 3288719377) (lf 9371909862027747311674) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 9224254817156718952456) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664330421) (lf 9076897070334237114436) (lf 139104664330421) (lf 139104664330421)) (lf 3187075)))) (node (node (node (node (lf 4630618117) (lf 6862891436130552741904) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 9372026965513663807564) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 1071933684510310412) (lf 14027432137) (lf 14027432137)) (lf 140204310192311)) (node (node (lf 113260302041231) (lf 8043591149838238384156) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094074909) (lf 1062938032275816462) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 9002920913168100835342) (lf 67626072629275) (lf 67626072629275)) (lf 9445881518900173848766)) (node (node (lf 85837127663781805736280076) (lf 8855419026968287068190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924391109) (lf 17248600134) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810649) (lf 1071986461069115418) (lf 1810649) (lf 1810649)) (lf 3326245)) (node (node (lf 128104984289445) (lf 9150666020136072118318) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 1157562559697469558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735759) (lf 137452242026566) (lf 140203907735759) (lf 140203907735759)) (lf 3391829))) (node (node (node (lf 109961364504713) (lf 5829873772398985314328) (lf 109961364504713) (lf 109961364504713)) (node (lf 30239992635415) (lf 9372026973210245202010) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368581) (lf 134149814779916) (lf 14564368581) (lf 14564368581)) (lf 8523849851)) (node (node (lf 7674638256168252850316) (lf 8043699236229295472668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 141300800765974) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 409622) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 122058542678175) (lf 9371864816135868874792) (lf 122058542678175) (lf 122058542678175)) (node (lf 57729259987013) (lf 16778272890) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361844068098088) (lf 137449960325156) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162419)) (node (node (lf 103915460010125) (lf 9371846809433940754486) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 891787497707847688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107217) (lf 134156391448686) (lf 132507192107217) (lf 132507192107217)) (lf 3309929))) (node (node (node (lf 24740957921293) (lf 9371765728147973521432) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639465) (lf 9127075848) (lf 3825639465) (lf 3825639465)) (node (lf 122060287959238) (lf 738668406630465550) (lf 122060287959238) (lf 122060287959238)) (lf 68727732084845)) (node (node (lf 47832447000599) (lf 8043555122140730982430) (lf 47832447000599) (lf 47832447000599)) (node (lf 516153) (lf 141304022384666) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 909834881834975254) (lf 8523604059) (lf 8523604059)) (lf 3244303)) (node (node (lf 1315079681179164676) (lf 7379517380278345973806) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128107132035269) (lf 1157554859760517188) (lf 128107132035269) (lf 128107132035269)) (node (lf 909387) (lf 129753513033766) (lf 909387) (lf 909387)) (lf 3522881)) (node (node (lf 131403519221903) (lf 9372062982216054931510) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 111059801817096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675407239156768852) (lf 1108013059601662002) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3211639))) (node (node (node (lf 25840603766799) (lf 7895918118056491204636) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232283) (lf 10805673996) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885015) (lf 891790796242960398) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 50029859676187) (lf 7822257243650597011486) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 1157552658723962918) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 13153894426) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 1384489) (lf 9150485876150976970798) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 1071984265468428392) (lf 6107521035) (lf 6107521035)) (node (lf 138554573168844) (lf 16509747250) (lf 138554573168844) (lf 138554573168844)) (lf 3539273)) (node (node (lf 7583703081) (lf 9371927876426256826426) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 8560199052099731406856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827109511223) (lf 9076861042636729712710) (lf 69827109511223) (lf 69827109511223)) (lf 3416479)))) (node (node (node (node (lf 40133315338245) (lf 7379409277394614468624) (lf 40133315338245) (lf 40133315338245)) (node (lf 11363716799950966136882) (lf 9372026966613175435342) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 7231862344203410636812) (lf 14027399313) (lf 14027399313)) (lf 66528440393817)) (node (node (lf 1187857) (lf 9371765730346996776988) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 1157559254183215118) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 9224434964440348983310) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 1056889)) (node (node (lf 17044242358287) (lf 9372026940224896368670) (lf 17044242358287) (lf 17044242358287)) (node (lf 14228750533) (lf 17248878696) (lf 14228750533) (lf 14228750533)) (node (lf 1777873) (lf 91270471270436) (lf 1777873) (lf 1777873)) (lf 3309863)) (node (node (lf 128105521160329) (lf 9372062977818008420398) (lf 128105521160329) (lf 128105521160329)) (node (lf 121509793849541) (lf 76974940848136) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084813006) (lf 134153975529546) (lf 139654084813006) (lf 139654084813006)) (lf 3391835))) (node (node (node (lf 900812294652559497) (lf 8043483061248158040088) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633159703) (lf 9372081028500401651824) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716100) (lf 909804095509250060) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 8389615675)) (node (node (lf 1482905) (lf 8043744272225569259548) (lf 1482905) (lf 1482905)) (node (lf 8523341871) (lf 141303082745878) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 15570108438) (lf 14832853205) (lf 14832853205)) (lf 3416479)) (node (node (lf 270367) (lf 9372026945722454507560) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 141300532297778) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 9076680879959936892964) (lf 136905372803241) (lf 136905372803241)) (lf 3326259)) (node (node (lf 1062952877965025444) (lf 9371873831031705026614) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 1071931485487054856) (lf 1695823) (lf 1695823)) (node (lf 9445818464107209818288) (lf 137455329034356) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 9371909843336049639448) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 1157532865501102088) (lf 8120639529) (lf 8120639529)) (node (lf 135254830145734) (lf 91268994875406) (lf 135254830145734) (lf 135254830145734)) (lf 68727329366109)) (node (node (lf 1252047979033067543) (lf 8043564129339985739806) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 499761) (lf 17248321572) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 1044946171204288534) (lf 8523604047) (lf 8523604047)) (lf 3457297)) (node (node (lf 12080971941) (lf 8855256906177794457646) (lf 12080971941) (lf 12080971941)) (node (lf 128106595131529) (lf 1157562556342026308) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 137450094542886) (lf 8389533805) (lf 8389533805)) (lf 3260741)) (node (node (lf 131404458745999) (lf 9371846811632964010042) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 134149546344456) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980582645) (lf 9002902928456405270596) (lf 16980582645) (lf 16980582645)) (lf 3342711))) (node (node (node (lf 43432789794827) (lf 9297870667660967264284) (lf 43432789794827) (lf 43432789794827)) (node (lf 11585104751533025091634) (lf 1071933685786066956) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885001) (lf 1071934784022134798) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634747998)) (node (node (lf 32437673615371) (lf 9150422816960100646942) (lf 32437673615371) (lf 32437673615371)) (node (lf 1450145) (lf 1157560355305472038) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 15838576666) (lf 778321) (lf 778321)) (lf 3293467)) (node (node (lf 57727649128487) (lf 9371873826633658515502) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860593524939) (lf 1126027460996972648) (lf 119860593524939) (lf 119860593524939)) (node (lf 1135039063399170220) (lf 127556503011396) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3490125)) (node (node (lf 11879702673) (lf 9372062984415078187066) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 639588114645499916) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923153974) (lf 9003083092232709718120) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3539325)))) (node (node (node (node (lf 40134926082057) (lf 7896026197850478526480) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058213) (lf 9372062998708729348180) (lf 12685058213) (lf 12685058213)) (node (lf 22683533396) (lf 7453232280287582666764) (lf 22683533396) (lf 22683533396)) (lf 113643749955258445145505848)) (node (node (lf 44533509398537) (lf 7822257242551085383708) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980091061) (lf 1157562552718147598) (lf 16980091061) (lf 16980091061)) (node (lf 137453719216330) (lf 108856348983318) (lf 137453719216330) (lf 137453719216330)) (lf 2105593)) (node (node (lf 52228882915343) (lf 9150368779262130241576) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167328839) (lf 17248927854) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 107763145932836) (lf 1712289) (lf 1712289)) (lf 3506473)) (node (node (lf 8560118009301034107016) (lf 9371864822732938641460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849485) (lf 78074452492296) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 130857453863016) (lf 1974385) (lf 1974385)) (lf 3440993))) (node (node (node (lf 1812062219) (lf 7895918115857467949080) (lf 1812062219) (lf 1812062219)) (node (lf 104465954168998) (lf 141303082745889) (lf 104465954168998) (lf 104465954168998)) (node (lf 7986667591) (lf 9076689873965052117004) (lf 7986667591) (lf 7986667591)) (lf 69827243499579)) (node (node (lf 1745077) (lf 9371927859933582409756) (lf 1745077) (lf 1745077)) (node (lf 12819325087) (lf 141303753916438) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 16509747222) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 1319071) (lf 9372026947921477763116) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 141303082745906) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355549880488) (lf 9076707901557701165092) (lf 136355549880488) (lf 136355549880488)) (lf 3359035)) (node (node (lf 8707709976289488437388) (lf 8043744286519220420662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271330891) (lf 90169080578056) (lf 61029271330891) (lf 61029271330891)) (node (lf 2056437) (lf 1107993268392067122) (lf 2056437) (lf 2056437)) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 6420178592157042720796) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 1157554855733985288) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 111060204470286) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658288700)) (node (node (lf 10330573028833030774806) (lf 7896026205547059920926) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 96718788214909369626001440) (lf 1098968479837356068) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 1108015258624950294) (lf 14967070927) (lf 14967070927)) (lf 3227927)) (node (node (lf 1324087980348211239) (lf 7822257252446690033710) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8560262142083443769480) (lf 1157559257941311558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 9003056034351061729318) (lf 68727060930637) (lf 68727060930637)) (lf 3211591)) (node (node (lf 1071961176731410574) (lf 9371873833230728282170) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 909801896485994504) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443416757) (lf 9076707919149887209540) (lf 16443416757) (lf 16443416757)) (lf 3449251))) (node (node (node (lf 9961593097067841052682) (lf 6862963500321660567580) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 137451705696443) (lf 1157562552583929868) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869851) (lf 7453367389375915655182) (lf 6241869851) (lf 6241869851)) (lf 140204578889967)) (node (node (lf 10404224882845128286218) (lf 7896125284738862252062) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1613893) (lf 1318962) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 16778215450) (lf 729121) (lf 729121)) (lf 3473693)) (node (node (lf 89464347826477860678565896) (lf 9371900848231422787630) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 1157560360003092588) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 135253084520516) (lf 7584210991) (lf 7584210991)) (lf 3440975)) (node (node (lf 16174686381) (lf 8855365006862502707272) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 9395421196) (lf 5436448785) (lf 5436448785)) (lf 16712130775) (lf 3441023))))) (node (node (node (node (node (lf 2483101701) (lf 6715299469142098378768) (lf 2483101701) (lf 2483101701)) (node (lf 168229171789875) (lf 9372026963314640552008) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 9395453964) (lf 14027448521) (lf 14027448521)) (lf 17114783959)) (node (node (lf 113811198713999) (lf 8043564128240474112028) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 17248141326) (lf 4094124061) (lf 4094124061)) (node (lf 8255135819) (lf 8560181040999756775438) (lf 8255135819) (lf 8255135819)) (lf 140204310388927)) (node (node (lf 33537051025421) (lf 8043744273325080887326) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463588810756) (lf 17248583748) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827025) (lf 1071967769371164698) (lf 1827025) (lf 1827025)) (lf 3195173)) (node (node (lf 97318121824393) (lf 9150566940944269787182) (lf 97318121824393) (lf 97318121824393)) (node (lf 59929625468997) (lf 1126030759531855982) (lf 59929625468997) (lf 59929625468997)) (node (lf 8523735087) (lf 130855172161606) (lf 8523735087) (lf 8523735087)) (lf 3277139))) (node (node (node (lf 110512261177481) (lf 9371864802941729341456) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339772796951) (lf 9298276023513268551766) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820741) (lf 127552744914956) (lf 6241820741) (lf 6241820741)) (lf 9445854497302006923448)) (node (node (lf 114908697043081) (lf 9297996768450533867548) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341807) (lf 2105366) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1071946878649925654) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 86441664369572614550765582) (lf 9297996775047603634216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14362984647) (lf 17248993398) (lf 14362984647) (lf 14362984647)) (node (lf 62129453998121) (lf 130852890460196) (lf 62129453998121) (lf 62129453998121)) (lf 3359023)) (node (node (lf 11068532865974057410572) (lf 8043618185729653817398) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629957) (lf 9076437670186895654920) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991730552880) (lf 134156257230956) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178857))) (node (node (node (lf 15944059559941) (lf 7896026202248525037592) (lf 15944059559941) (lf 15944059559941)) (node (lf 135252682399910) (lf 1157502079175065608) (lf 135252682399910) (lf 135252682399910)) (node (lf 135804250415303) (lf 9529638926) (lf 135804250415303) (lf 135804250415303)) (lf 17114816731)) (node (node (lf 116560313417880) (lf 6420241643651337650206) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325167) (lf 2105370) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 127550328553494) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 29139809902597) (lf 9297969756748374245422) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 1157533969039278148) (lf 128107668906183) (lf 128107668906183)) (node (lf 1007725) (lf 108862791794726) (lf 1007725) (lf 1007725)) (lf 3440961)) (node (node (lf 11142328850567662002190) (lf 9298140897932261146678) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61029271330831) (lf 9127215112) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867061) (lf 1044946171204288562) (lf 68727597867061) (lf 68727597867061)) (lf 3309941))) (node (node (node (lf 112161730035853) (lf 7526983236581629083676) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711622825) (lf 1125988426656464904) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 135249460641806) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345000124)) (node (node (lf 972878685320454280) (lf 7379535385880762466334) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105535) (lf 1157532867514368038) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 11140382746) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 11678318759) (lf 9371783754641110941742) (lf 11678318759) (lf 11678318759)) (node (lf 5167996939) (lf 1157552661139882058) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091565) (lf 15838576690) (lf 139104396091565) (lf 139104396091565)) (lf 3408201)) (node (node (lf 3288702993) (lf 8855419042361449857082) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 8781541966586139164680) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135043461982617780) (lf 8560199086184591867974) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3219847)))) (node (node (node (node (lf 4630814725) (lf 8043483056850111528976) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 9372062994310682837068) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948557) (lf 1098955282677186572) (lf 16174948557) (lf 16174948557)) (lf 1144050661371592886)) (node (node (lf 113261375783055) (lf 6863008536317934354460) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107765) (lf 1071945231530573838) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 9003056021156922195982) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105473)) (node (node (lf 10478164998020239958028) (lf 9150566932148176764958) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 116561924391109) (lf 17248632906) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810641) (lf 1126029657402867738) (lf 1810641) (lf 1810641)) (lf 3211559)) (node (node (lf 101716168319113) (lf 9298239972726016966702) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114897932) (lf 5239505895649074839560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735727) (lf 127556905664586) (lf 140203907735727) (lf 140203907735727)) (lf 3424597))) (node (node (node (lf 109962438246537) (lf 6715317487938654404632) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633258023) (lf 9298276025712291807322) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 135249326424076) (lf 134705007206597) (lf 134705007206597)) (lf 69827377979483)) (node (node (lf 7674638256168252850312) (lf 9371864809538799108124) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 127554154201110) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 13153894422) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 999903581619609742) (lf 9150539916047970631720) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 40136939708425) (lf 17249026170) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 1044925280483164196) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195187)) (node (node (lf 130304812884133) (lf 9371864823832450269238) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 1107960283042856968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192074449) (lf 135255903092846) (lf 132507192074449) (lf 132507192074449)) (lf 3342697))) (node (node (node (lf 42333143965709) (lf 8043618169236979400728) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639449) (lf 10805641224) (lf 3825639449) (lf 3825639449)) (node (lf 135254830153943) (lf 9529671694) (lf 135254830153943) (lf 135254830153943)) (lf 68727732084829)) (node (node (lf 47832447049751) (lf 6715398556030482104350) (lf 47832447049751) (lf 47832447049751)) (node (lf 516145) (lf 1157516374705487908) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1098986069003108374) (lf 6376087583) (lf 6376087583)) (lf 3375377)) (node (node (lf 1315079681447600132) (lf 7600878309163263246382) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 114912455598217) (lf 1157559257807093828) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007691) (lf 130853024677926) (lf 1007691) (lf 1007691)) (lf 3547567)) (node (node (lf 105015105872015) (lf 9372080996614564446262) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 127552476479496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675407239156768820) (lf 1108016358136594482) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3252619))) (node (node (node (lf 43432789811215) (lf 8043492070646436053020) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638576115739) (lf 17248124940) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384921) (lf 909805195020877838) (lf 14564384921) (lf 14564384921)) (lf 69827243729007)) (node (node (lf 32437539397643) (lf 7896044219945569435678) (lf 32437539397643) (lf 32437539397643)) (node (lf 2105533) (lf 1157554857747251238) (lf 2105533) (lf 2105533)) (node (lf 9371950412022486253726) (lf 13288128538) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522841)) (node (node (lf 26940786663461) (lf 9371846805035894243374) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500821782538) (lf 1157559260223012968) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 138554573168812) (lf 16778215474) (lf 138554573168812) (lf 138554573168812)) (lf 3342667)) (node (node (lf 7583703057) (lf 9298239979323086733370) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 9076842994153359736840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440148023) (lf 9076897071433748742214) (lf 66528440148023) (lf 66528440148023)) (lf 3441021)))) (node (node (node (node (lf 40133852209157) (lf 7526983229984559317008) (lf 40133852209157) (lf 40133852209157)) (node (lf 11363716799950966136868) (lf 9150548947436481200212) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6107619413) (lf 9076536751577721241612) (lf 6107619413) (lf 6107619413)) (lf 66528440393785)) (node (node (lf 9346855575561) (lf 7379535384781250838556) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 1107974028549603342) (lf 12685107373) (lf 12685107373)) (node (lf 122060556427466) (lf 9076897040647423164430) (lf 122060556427466) (lf 122060556427466)) (lf 1056881)) (node (node (lf 34636696870935) (lf 9372080983420424912926) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 15839010924) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 7231871364596804927524) (lf 2105561) (lf 2105561)) (lf 3326247)) (node (node (lf 6789194545579406164104) (lf 9372080992216517935150) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 7231754255613330292744) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654084812974) (lf 135253487173706) (lf 139654084812974) (lf 139654084812974)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 6420178589958019465240) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 9372081032898448162936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1044912086343630860) (lf 1761367) (lf 1761367)) (lf 68727731871803)) (node (node (lf 1745049) (lf 8855419025868775440412) (lf 1745049) (lf 1745049)) (node (lf 8523341855) (lf 130852689133590) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 15838576662) (lf 14832853197) (lf 14832853197)) (lf 3449251)) (node (node (lf 270365) (lf 9371765739143089799212) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 111061479538738) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 9076689887159191650340) (lf 132506789159081) (lf 132506789159081)) (lf 3391797)) (node (node (lf 1062946280693858444) (lf 8855392018564662329398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523106831) (lf 1098953083653931016) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464106941382832) (lf 137455463252086) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3408241))) (node (node (node (lf 81000834017446539126980612) (lf 9372026936926361485336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639513) (lf 1157533965012746248) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 9529868302) (lf 1777753) (lf 1777753)) (lf 68727329366077)) (node (node (lf 1252047979033116695) (lf 6862999530218191224862) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 466993) (lf 1157532867380150308) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 1098989367538040854) (lf 6375989279) (lf 6375989279)) (lf 3490065)) (node (node (lf 12081004709) (lf 9150404811357684154414) (lf 12081004709) (lf 12081004709)) (node (lf 128107668906121) (lf 1157552660871446598) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389501005) (lf 1044926379994791974) (lf 8389501005) (lf 8389501005)) (lf 3293509)) (node (node (lf 855780697969049742) (lf 8043699252721969889338) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967751) (lf 135249057988616) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114357) (lf 9076689904751377694788) (lf 16712114357) (lf 16712114357)) (lf 3375481))) (node (node (node (lf 43433863536651) (lf 9371657643955939688476) (lf 43433863536651) (lf 43433863536651)) (node (lf 11585104751533025091610) (lf 1098966829160628236) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564270233) (lf 1098956382189010958) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186634747966)) (node (node (lf 50029859659787) (lf 9297996769550045495326) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105521) (lf 1125991177113255974) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 15972810778) (lf 761945) (lf 761945)) (lf 3375389)) (node (node (lf 57727112241161) (lf 8855392014166615818286) (lf 57727112241161) (lf 57727112241161)) (node (lf 13826097355) (lf 1157562558757945448) (lf 13826097355) (lf 13826097355)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999)) (lf 3539277)) (node (node (lf 16174686383) (lf 9372080998813587701818) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 6051171644292049518604) (lf 7583965263) (lf 7583965263)) (node (lf 1684412239320891446) (lf 9076897090125446414440) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3359103)))) (node (node (node (node (lf 9740205152083120300036) (lf 9371765723749927010320) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 134702859460773) (lf 9298140915524447191126) (lf 134702859460773) (lf 134702859460773)) (node (lf 22683533398) (lf 9395650572) (lf 22683533398) (lf 22683533398)) (lf 113643749955257345633878072)) (node (node (lf 82209907429036952849072140) (lf 7896044218846057807900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 90170758299670) (lf 12684992669) (lf 12684992669)) (node (lf 137453853434058) (lf 111055640674326) (lf 137453853434058) (lf 137453853434058)) (lf 2105585)) (node (node (lf 52231030431771) (lf 9371729708147047514152) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 16375881844) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 108862657576996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522857)) (node (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 639585917232857096) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 134155988795496) (lf 62129856946281) (lf 62129856946281)) (lf 3473761))) (node (node (node (lf 5033287691) (lf 8043492068447412797464) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974287311014) (lf 141303619682337) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5839052823) (lf 8560199054298754662412) (lf 5839052823) (lf 5839052823)) (lf 8255135803)) (node (node (lf 12147990681) (lf 9372026939125384740892) (lf 12147990681) (lf 12147990681)) (node (lf 12819292335) (lf 137449758998550) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 16778215446) (lf 16980353237) (lf 16980353237)) (lf 3383707)) (node (node (lf 1319069) (lf 9372080991117006307372) (lf 1319069) (lf 1319069)) (node (lf 114912455614661) (lf 141303619682354) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033337000) (lf 9224416962136467374116) (lf 131957033337000) (lf 131957033337000)) (lf 3506491)) (node (node (lf 1433647) (lf 8855401025763917086774) (lf 1433647) (lf 1433647)) (node (lf 52232104534031) (lf 7231862342004387381256) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056439) (lf 909835981346619442) (lf 2056439) (lf 2056439)) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 6641539521041959993372) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 1071945231127920648) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 127552879132686) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672121417788)) (node (node (lf 84628054252200188107210760) (lf 8043600158137004769310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 11140382753) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 11006148634) (lf 17114587355) (lf 17114587355)) (lf 3277079)) (node (node (lf 161631296618535) (lf 8043618181331607306286) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443753096) (lf 1107994370789785670) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 13153894450) (lf 68727060930605) (lf 68727060930605)) (lf 3227975)) (node (node (lf 8781505959783715618958) (lf 8043735281518988918842) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 1044909887320375304) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 9076843027138708570180) (lf 139104933028053) (lf 139104933028053)) (lf 3473785))) (node (node (node (lf 9961593105863934074890) (lf 8043555121041219354652) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16778756283) (lf 141296773840910) (lf 16778756283) (lf 16778756283)) (node (lf 67626206978075) (lf 8560172033800502018062) (lf 67626206978075) (lf 67626206978075)) (lf 140204578824415)) (node (node (lf 10404368998033204142090) (lf 8043699237328807100446) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 46734412161093) (lf 2105394) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056849) (lf 107756703334426) (lf 1056849) (lf 1056849)) (lf 3490077)) (node (node (lf 97318121824421) (lf 9150548926545760272430) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 1126029660020228204) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 137452107808836) (lf 69826572574799) (lf 69826572574799)) (lf 3457359)) (node (node (lf 11879653521) (lf 9371873840927309676616) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 882782497342144524) (lf 7583965257) (lf 7583965257)) (lf 16712130743) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p30437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad437c87eb0216197c24b848b13910ce634c869f13960ffc34e89cd04ae04e434785170a121b9c3b387d901ba0ce430e84450bd2113c4e240bf8872154c34c869d139a1a7c4e5869b139e1a3c28d82f905ee02fc44a813709660a54766866105ae095412b87eb0fe6248c42686b50d761edc37f85a9021e0ffc2018043135a207c01480b0817f1a7c34d856d0ade10e42a986990d3a27344e5868f1d9e187c3ec87db0fc21ad435b86bb0fd61ee437680bf109a04e407080111d8a207c769c1ef080616a205fc69b0d32273c34780c1017e26ec4cc84ab1da30a3c3304ecf84ae094442680bf13313b3614a84b30c3e1984765c7d91d931fb43f54ec781862132762c51b05f20bdc02e80b09d871a7434f853c9d831c2c3abc7970ead3a562d2806b1d29113634d8699139e1a744e689bb0b8a1a7c4e58523135a0d1422646ef8d7a1bba21cc4390d321a7c4e5869d139a148c4d685251246154c34d89cf0d1e0bcc2b7856d1cf626642e3828f1d820bf418589bb08be12ac33087ef0d6e1e3c2154ec18d321a744e6869f1396148c4d685251246148428d85170a2210d41af8029018e017c5ae44398d3e154c34d856d06fa3b0434c869d139a1a7c4e58523135a1494491851b0a42145c1af8029109a119c12b8027103e100c0f7813b0022170c34d89cf0d1e144417c82ef087217744cc828f01c21b9c37486b50d6e1fac3698661014612cc0218111112910e634c869d139a119c12b869f1396100c0f7813b0b86148c34d89cf0d1e26ec25580e10dce1ba437686b50d6e1aec3c686d30f3a1f8421580a30a02186c0068305087217e43a887e50f953b0634f869b0ada15bc34c89cb0d3a273429189ad0a4a248c29085170a22142417b82f3072e0c2c2f389bb0b7616f40a88495033a27241a2844b082e27125b3cb77090e2d9a566c0f30c6e2b3275fc6990d3a273434d89cf0b8a171c4dd8ebd817a266275dc9b509ae239275cc4b3021d2d7628882f905de0442226cabb0d32145c2848b5d089a10fc4e24eb7952a1a6428d82f905ee298c0578097103d3ad634f869b0ad92cd620f878780061e1c3d986aa8d831f9436047178e2e2cd418d4eb38a6a18a2440ceb305120a144404eb390fa0a4c4534eab881a3aaa748ce91021d04be1738509025d3a3e2808e8f08553ac628086790fee1e62754c13f09763aa2757c737042d3ab60f881b89d570c2c1ad4ea989ba147a74dc40709ba3a8474d851f06e23a9e23883148b731a7c20985b89d4b0c2c25e83ae9d471a7c2dc4ea1896a12dc18a4e9f8e8a0b7274dc4071d36147a745ce8b05b93a760a8819c825704f40954e9b86820fba74cc6bd0f493a5e0b2823c9d2b15dc0ee4e938d6e1f6a748c5010df21fb43cd41a585ba06943a287218fda1c82261c13f0986017c0884e8f8f363a363f6878c8f431aec3d085009a6f10fc69b47758f461dd2745c7430fef1fe43fb46db8fce1b6a744c1030f0a1bc63e786f09d0f09cc6af4e8588be10aa741c5390c513a060fc829902a206ca73fc1411ce6145c17d4e7d821e085c37d87dd0e7139ee0a88299044504a609e81289cf32bfc57e82fa9cef1a042cb4ae195c22b8c17d4e758432392e0c0815488ef392c36d40e7828211dc0734e738282039a387ce4b0e1d39c604187118e2239be3e786cc8e7b1fe439e4e6d8d2612cc16e810f0e8a39ae3f686f89cd31a5c2d3878985ba1eec3de87488ef31fe43bc46af8f12174c35787c69ccf08840ab4e658e261b7e3d986de9cc707145434e618a22142424c4e5f8a360be417b805d01591d8e3cb87628d531aa40014e5d80061ab635786ac8d671acc38b4e5b8e2e0c7459ac6b30ec926c62df89b08d4f1a9c3ae831c8d971f9c36549b193621a7c34c8b350b2939667108162966b0b9c34d869905de2cd47234e578d3e1a7429d853d065205b418c815f17131d8c3cb8714966b0ed459a89b10d3e1a7423d8e0707ba0dc45868e5717121a9c3ae83190652396429d8b729cb30ca4196831116a12e263c1841d08420c545a884290b7a2e2272bc69f0d3208bc2cb81bf02c61c5435787631c9310f418e4b35968626c472a8e490a22142423d8b35092d395634f86990b292cd61da83dd166a394e21e8e51863a393e20f8e4d8eba392e3f387829c931a6c34c82ef05ce391a4d8c69b0d320bbc17389b11c8f09e43244e458072390e1848e418ea21a8c350c6a100051c36359870c936326c457f4e3f8d3e1a6c7174e3d87320c5271dce050f0138060018e01029d26ce2c58581136538e6117843d1c5938de2e385c51c6b081c714841c9c671e5c3c44e318f661e1a4d8c5bd0b7e26c2712c3430a7526c659185110a12125c712815905ce0bcc11f8b1d02b21a7c34d85170a220bdc17381d91bf615b41b88397086a2c1c21489b09c5f0e5c2b64e2d883e38ae1048e298f121e5c3994e27838a058a712c22f1c2d388e0b981609c431c3c353872f041126c64d889510b0626da70fcdfd0e5d38761028e1b8e5e3866353870f02c1385e1168abc9c2b08bc1044e138e5a38463f287049c1f084c10347318f661cc2706c7cf0d51382e052808e9c1317c44ca4e078a22142424b4e058fca1d42701c2ef05ce09e2700c7050fca1a826ffc7e70eb937f63f3870e9bf7151458c419985ee0bcc0b281989bf3146c28b831f06b1) (ReplayFast.packedGroup 6 0x118c34d89cf0d1e3b34086855d103e01744d7444d8b860ef434c869f13961a744e68085135a148c23180bf0d36273c28d851116d6157c2ae8937135e11341d9804300ba017c40f8895021a095c128884d08b3030c4cc444d88660ef604283130d3226ec04284430a22146c05f86990d36273c34f89cb010a26b41de89af0766010c34e89cd0a462dac2af893700ba017c40f8895089a095c128884d016a2662221c69f0d3a14ea1dec55d05fe2d32042c0bf0d321a744e6869f13961a6c4e7851b0a2e0ef40088443135e157404289bb0b8a2de418a835f169a14f400485e702da082c59e82050e5a08843518adb0e0a0532042c51b077a004428b80850ea20d72042c9b505fa02fc34c869f13961a6c4e78443135e157451e83fb095e0ef4008869d139a1a3c17b82f305ce0d0c5b585251246066c0b5876700860e3c22c87710d6a1b443cd87b70a02021440f81ef1d2a027a042c6990a360be417b80af010e021475d47678d32110c4d783bd0022146c17c82f701621d9c40f49b5877a004428b851b06be1d4629086990d3e272c34d89cf088626bc2ae869d139a26d452e4443877a004434f869d0a36145c2218751061614f41af47518d321a7c4e5844312460ef4008869b139e145c17987510abe24dc762881f003227223a8c69b0d32273c34e89cd1376171434f89cb0886248c292837d017e2dac3a88b7888870ef400880bf0d3a1a6c28d851705ee0bcc2218ebf16f22a54290835f033a0c2c11085e6952b110c05f8ebf16f20df45b58a950ea30ef419480bf0d321a7434d85170a12179c10585bb16fa2cf4102872d0d461d445c08b4d06862d64225843d13892e060048304952b110c75f8a5d8d321a744e6869b139e1a3c22c80bd0176266444a82511d99110e1de8011017e1a6434e89cd0d3e272c34d89cf0a36145c288855f1db224dc762881f08860ecc1af804300be148444a844d1376116408689b58b8e3af222cc6990d3a273423380b71099043634d8699139e0a54259869f1396100c0f7813b0d3a273434782f90219113634d8699139e0a54259869f1396100c0f7813b0d3a273434782f90b8a117c086c61f0fb21f6c35a86b70df21b4c3ce810d013e140408e806b025e2392221c6990d36273c76c869d139a1a3c17e830b1376171422f84ab0886148430f87d90d6a1e3421544438d361a644e7830b137612ac34e89cd08be171434f89cb077a00442af89371d8a207c201813b017e1a3c17c82f705e60bbc0ce819b02a205ac4cc85e7051e2dbc2cf8b8103a606e454a8eb700be2254565812f1d22047447243bd817e1a6434e89cd0d3e272c34d89cf0a36145c17b82f308b214842928923077a29741af819d0abe157449b89af02a20c2c4cc85e70b8e298a1dec6990d3e272c34e89cd08b214944918521017e1a6c4e7868f1d9e3b1c0148027109a207c09c8467080611344d784af0aba1d9c02180a30da21b4c36a86d70d6a1adc35c86bb0ee21ba43cf87bf071e0e3406f85010b4a0bf41de89b51bf22714307844316f91d9e34c869f13961a6c4e7855d017e0bdc1778a7100a206e449b444d8d321a7c4e5869d139a11642928923004e207c014884d1d8e3b3c05f851b0a221d9c1d9830b1db6113449b804d16ba2252226c6990d3e272c34e89cd0a4a248c05f869b05ee0bbc0de844d02a2179a76dc69b0d32273c34e89cd1376171405f869f13960bdc1778a7114f2157c2f3893702a206f23b3c6990d3e272c201869d139a119c09c80430b47028c36986b70dd20382091c69b0d32273c347850905f20b9c25982950a020b74091812d11c9116605f86990d3e272c34d89cf0a36144422c855f0aba24dc4d78ed90b461d9c1d9804300ba017c40f8895027607bc259829508721b4435a86f9021d3b6634c869d139a145c17982571d8e2726739884c8b471a6434e89cd1376117c34d89cf0b8a1a7c4e584590aba26bc2af8937017e1a3c17b82ef0c3e1f6c35b86d30b46296c7628a63103e07bc2f38439037a054429e45a38d321a744e689bb08be1a6c4e785c50d1e187c3ef86b90e361f6c35b86d30d3e272c22c855d135e157c49b80bf0a36144417b82ef1d9e10e41d981bd06aa05145b7817d0bce054449144398086017440f813b0871116605f86990d3a273434f89cb0d36273c3478a5d16d60d2c1aa8ecf0b461ee435b87db1d8e11644dd85c508be187a22cc6990d3a273405f8a5d1d8e2dac1a583550d3e272c76785a30f721adc38c8b4d16b20ca421089c908b2119c4268029124605f4007831b1daf0c1c76ace050eb53b1e12a8257124600a442649c9817e29745b5834b06aa1a6434f89cb1d9e168c3dc86b70fb61ba451e869d139a1a6c4e7868f0c3e18742e389c91332037c76345a3817e1a6434f89cb0d1e146c28885090b52168c1fd83f7080615dc4d789b5103e0ecc05283f29d9f07b40f78923004e207a4e4c5e9017e1a6428b850916d60d2c5ac8453088a27123b3c0bf0d321a7c4e5869b139e0c2c4d7855d14ba0d545b544398806028a05fc6990d3a273434f869b0a2e1444284856d017e116422f8463138a26ec4d6830b086a0ce62dd844e817f1a7c34d856d0872154c34c869d139a273c34785170a22142405f85c30b8a171c4dd8999086a030c06282fd072e0c2c4268895135a04e425982950672)) (q (ReplayFast.packedGroup 6 0x1be445788be92771a6c34c869f146a1a7451985c50b8e286c06189a48e771fe439d493780860be434d86990d3e28d434e8a330d1e144428482e7016e02d4059812d143626942f388bf122a12ac2e2828f147e22bc56586ff01da1aec51687f3125b1264315865c9257095c30d80e10fc21bb63d186ec92472c1c586832d1629240634f869903a6165a457c295021d1da62e38ed0817f1da405f8b47066a2d2a44ac6bb02721bb4070481f8d3e1a6c2b747db8d3e1a643ed8523103d1f6e34f86990fb6281a428c2f705e63a723e6c7010f311db628086d58dd21f743ce46b98d721b52380c7f90e011c1607083ff021d17762fc837f8e5e0ce63f387cc82471a6c34f85bb0ada1c1434f869b02461a742b685e704421db409841239d6a04c435e833906fe21443a885dd0246060c0aa48518b761c12355c6ab00051c1655a8b3d05e60b9c1208b7d046202121bfc1310d3e1a6c3dc80850b7615b438285170a12113c1bf87668f730bcc173823c86ff1a7c34e86990f710ce609883390db221443b48eb50a2e146c1ad85bb06fd1da605f83370ed10dfe284851708961a641bf8a0516b210f45be485186721b6428b851b06b604c452a8b4716960cd41bf8eb516990dfe34f869b0d3228242ae8a06867304c417982e706723ad4428837f0b762d4444a871f047e1a8c5734895969a1db609187518d3e1a6c34c87510eda28d21bfc1310b7616f458c837f0a22142417982e7093209041bc808516d208c45564851826214442848b3d16620dfc59c8379104f16f424c4705967a2df417982e70e09207e29489348673146c28b835f0a120ce419247db8a4a24aa3dcc7b90aba28cc3ddc5ef14491ee634e869b0d3228dc2f78a288edb158449f47518d3e1a643a84769865e2d5a3b3cb431c2e2bd23a8c55d0ac624f23a2c69d0d3602ec05c85e68db31a7c34e851b0a2e0d6c29d46bd88660c5222cc3550621113634f869d031614f2086c6bd0db1016e17b805b0d323ad434d8a110d3e283417781bd021904c602d81311d6a048a098ceb50d321a6c508869f141a043649d855f1631016e34e8699141e1a7c506805b125a149458a869d0d3e14f402dc10d0d321a74507869b1422016c2e385c5133a282c0a88121818a019a02dc10d0086051434e8699141e1a6c5088121104e016c457806709660a540a8899d04a204dc73e405b821a3ad434c869b14221a7c506805b0899048675a86990d36284434f8a0d0242054449d855f04422de2090c69f0d32283420181ef0276043402181450d3a283c34d8a110d1e267414782510242214410b87370e721ad435b86d10e8a1bec04f82dd02623ae4457413180d61a7434d869905f2030409785e71202046c56541218d3a1a64507846704a21a6c508828f0d3e283420181ef0276043402181450d1e142417c82e7042e1cdc35a86d10dce1d1404f80dd05ba01ac09081311201043675a82f705de06e408686990d3e283475a869b1422113649d855f1cce2de2086c6990d3a283c34f8a0d08b2148c4fc8525125a150c4138eb50d3628442e385c5133a282c0a8893b021a11322a1c51b05f20bdc01380b088b33ad434e8699141e1a6c508869f141a11644ce87510ece05442a1893b115e157c5bc80c50b8a282a3b3ceb505ee0bbc0dc81528ea31a6422c82211339150e34c8459133a150c75a869b14221a7c506851b05f20bdc0a88193127602c408688268e3f1a7c34e81850a7911662a18eb50d3a1a64507869b14221a7c17982e70b8e11645bc8b3d0b7614f45be81850e0b1c1457744598d321a6c5088eb50d3e283417b82ef08b11c1611f86a3845e02122a1c2ef1d6a0bdc34c869f141a1a6c5088b6b08b3157c0dc893a889b0314457443985e60bbc11143ff8df21fb437343bd8d721eea0f6c2f705de06ca091c2f705de06d2086c105033e157c026806914e102fe52b8a55065a296a042c6990d3e272c04289ad07fe1a744e685230d36273c0f689370abe1a3c0f485a90f761ae43cf87490f721adc374844d017e2de42e38999021a213412b8139077a118c06280dd024622520f6c6990d3e272c34e89cd010a26b429180bf0d36273c17b82ef0d46171c4cc81ed135e15745b581b50d3e1a740a8854283db1a6434e89cd021a213412b8139010a26b4231869f13960ffc22c81ed00be017444a881f03de10e436986d50d6e1ae437487490f3e048c06f41ed88b21a6434e89cd0d36273c35185c71332043442682570d3e272c04289ad0a46118c1ff80bf0a36144417b82ef076606f417e814502a20cf4491876d03da05f435e871e8d471a6434e89cd021a213412b844d0d3e272c04289ad0a46118c1ff80bf0d36273c347851b0a222de430f855d0fbe26bc35c876908b20cf435182fd0765116634c810d109a02144d6801100363b1440f410d877a1a6434f89cb0d3a273404289ad0a46118c05f869b139e1a3c17b82ef0e0a116406180c11332225414782510c3e04343ec81bd0d6a05147574459877a1a6434e89cd0d3611644e74705889a0ef434c869f13961a744e680bf0d36273c49b855f16f211662e38458889b1a7c34e80850a761132351c0430d321a7c4e5869d139a02144d6852308c60ffc34782570c3e1f6c35b810d02721b4c44a805b103e07bc051410d80861a6434f89cb0d3a273404289ad0a46) (ReplayFast.packedGroup 6 0x9cc57f44398d361a6446088bd115218dc59743ff8d361a6432443858f1216a210bc345005d0856012869d0d3227d42928928834b03cc075891282631a64444869b0d32265c4c58acd12cd048e5768b73045e2cea085c69d0d36146c28882f705de048c1d883af0866179c40f82210365009634f8699034a00945ae88be80ab0d140164025834a1a6c34c869f146a1a74519851b05f20bdc17982ef05ce042c0588e7f1056215c0128131009e291c00c8935024629e42e389a51d0215d43a88a70804b1a6434e869f14660bdc17382ef05e6042c73f885704ae119c28d82f9034a02c441580250d3628d414a84b300aa171450d84391d4a281c00d821480ab015428d81a5004a14441d885530d321a7434f8a3305ee0b9c17782f3021639fc42b825708ce0be4058882b020a1a6c51a868f14c63b3453c801b003214840268a07126a24f47528851018d015628d81a5004a14441d885530d321a7434f8a3305ee0b9c17782f300aa042c73f885704ae119c34d8a35052a12cc34785170a12170c33087eb0d6a1f6430d85e9089e1104512410b8d361a6434f8a35052a12cc34e8a3300220ffc50d84390216215c2338384842b04dc10a410b8872009434d86990d3e28d414a84b3026e069434e8a330d1e146c28882f705de24ec06189a502161bec37f86b70d761ce43f982170cc205142a981bd126d10e6012869f0d32144428482f905ce10e21ffc0250d321a7c288850905f20b9c1ff8439825a2454076849714590ffe34c869d0d3e28cc22f869b146a17140128295096604dc0d2868f0a36144408586fb0dfe1adc35d878f0fe610ac33082fd075e04c4091838914f10e1609b8257042b03841ff810a804b0d8434f8699004a28b434c869f05ce142417c812d122a133c076869b146a0a54259813705de042c37b86bf0f26123c3158637135d009634d86990d3e28d414a84b3026e00941c288571276042c56586ff0d761fcc10a43858d321a7c173850900aa0be409689150a2e032c0648a25010a0bfe305844e80b70a54259865d1d96186a012c6990d3e0b9c284805505f204b448a80eb13e2046434d8a35052a12cc34e8a330d1e145c177827d0c56009450d80bd016e269442b85c704a2119c065865d144a1fac22786b50bd21f6430d40258d361a6434f8a35052a12cc09b81a50d3a28cc347851b05f20bdc2e2845f0cba1fac3f787f30d6a1adc35d86e70f361e3c37f8501085622bc1c2805b06e228541fc83f51056281c0588543004a004449a885704aa038210ac29509661a3c28885090b8624b202ac69b0d321a7c51a84b3042a1ad402a868f0d3a28cc3f582ff0aa61da44d282950cc2170c21c42ff842a1ad437c87db16321a6434f81a505de0bdc02a81bd127a068c56a40558d3e1a6434d8a350d3a28cc14a82150d6a1fac259868f00aa154c33085c514361da4495405585fe085435a878d0d361a6434f8a350966069434e8a330a36144402a83b305fa0c2c50d85c51d09015634c869f0d3628d410a86b502621be42598137034a0bdc17788af00aa06e449e42ff842a1ad43f5878d0d361a6434f8a35052a12cc0d2869d14661a3c28d8511140e118c39b8a1b0b8a19842a98313076604c417f842a926f0ec43a881308e6f051410a86b50e6e1a6c34c869f146a0a5434e8a33042e24ae05e89a4842f171c1288216806b030c01a47db8d321a7c34d8a350f770a543a2c4b3052704dc08742158d321a7c09b869d14661b9c10a885708ce095c06e42158d321a7c10a80b51349085634c869d0d3e28cc373821510ae1a6c34c869f146a1a7451985c704162aec05b85e6842b094409b846701b9069634d86990d3e28d434e8a33008624dc42b813908ce095c10a89c9042a1a6c34c869f146a1a7451981a5134a171c3a28aba842b1a6c34c869f146a1a7451981a5134a171c4da8915126e215c12b846700861a3c17982e70192021412085e90c361f6435a86f90446085445f4223827212cc45742158d321a7434f8a33126e215c12b84670d1e1a6c51a81a5134a171c4da89150192021417982e7048217a430d87d90d6a1fac39b828f05de08543a280bb1596286c255865d0c5609cc4d741a58d3e1a740d2853d0d321a7c0d289b5122a24dc42b869d14660bcc17787bb0446054c14989908f7726740d2816905e60b9c3dd471b8f7a1c6a382c1390e090a4e4ce869f0d3217a438f89350d3a28cc49b885708ce04e434d8a350d1e146c28b80bd143617145b7892b0fb6004400c835f1056017418a41a58d321a7c17982931cf624f41778223028a26d448a893710ae1a6c51a80bd143612ac49f81a51359264617982e7048202140648abb1562184c55e47bb8b760902149c6990d3e26d448a893710ae0bcc17385bb0482021406486990d3a1a7c51985170a122af422787ba834b1a6c34c869f146a0a4c4da8915133a1a74519893710ae095c09c80430d1e05944c882b303c606923a3c2dd01be1d1c374c7dd0dd1272645f84b3115e0ffc06e49bb8e8e0b724dac50905f20b9c09649af84fa27c24cec6990d3e24dc42b8aa70d3e1a6428482f905e60b9c096899c935b0324042499d922a032411e80848b4704e42d149998dd21f74369493f8d321a7434f8a33126e215c12b84670272010c34d8a35157603742e285c70dce286c4d286b5018a))) (q (q (ReplayFast.packedGroup 6 0xd0c1884a9d84ce18920cac1950c492a667208304952b082c1024a9180121aa2544c329061929fe1188a2494f308d406b4a7184ae1d32531c33f064529761a1832293b705c44ed4a5b800e397252bc23502c5291e3c18a3f8db6035a4d4c213000e26a251ece31083d28de38182dc93cb0ed44f248af915e1f4a39fc7030e7d28d61a1832494670df42108314946311b43124a2d88f6107a515c6110a7528a6007800717892896109820494430ca450fc4210625286e2fb852902c128161948a05062528564c1867a94230cd418d4a0f844a05b40b445d18c261742506c311062a0ca42108a0b86362826726841a940f39743998204940b108420d49ff84b6090210dc21b1c9527f610e815693f319fc2ca49f78fb23b2432e49f5839605fc0b349f187520c524f6c32f0635278e20489e293cb19b42cd49e384023a8a4eec17913b7001c0a549cf844a05aa4e6c1d302cd272e150866a9393106c4e3ce29040926d60df859d0b3126be04b80050d521b2402b49ad842626a61028e13029d2696005814a933b0ce42fb4997852e06e24c8c4290835260e3d0880092ff08c449b48af9c66106a3f6cdff06351fae20d8e3b06111f9e33685f28fcb122420f47db87760c723e7c5a50f8b0ef43cd44b7896e12623e1c1371d211ef620087da80b71a4c02d46b582721ad221cc13708711ece3498ecc8f6304dc73647a988c21faa39bc6930e6d1da634a87688f4704dc45747978d3a3aca3b5c25b1d2d1d3e34e8e828c3f1a5430f461d8d2a187233cc6910cf119ee348867a8ceb1a4433a46778d2219da30dc6950c35196e349865a814704ec051409f8276027a2d4c6970b51038609c80e081bb04e406e40db8272036a06fc13901bd1976349865c8cc31a4c33046598d26196232fc6930cbd169634b85a48e4b1d3c39247418f461daa381c7a30e05000e3a080028e6b1d0439a46e38e821b8a37ac7970de91b863cb86e08aa31ef42a8477f8f7a1dfa3b9c7bd0ee51ca63de87288f2b1fb43ca47718fda1dc23d3c7b30f891bce3d986f28d931f3c36447a58fce1ea2361c7e70d851e7e3f287c28f3b1f943d345518f621542280c7a50a011e6e3cf85008f331e74280474b8f3614023a4c7990a010b763a582dc8d631d2416e40038d62000a352c6a50005049609a8124814304ec0504127826a049a0f0c54b03c11d4634d875085471a6c15147cd82861f323c6c1430f191aee09d86ba92eb1a5c769497388e23aaa206c40d1d491f761308e7a8163050c05840ab828602aa054c143015102be0a180ae815b050c0564111827e0442096c13d025916de34f85b68b6b1a7c2da45b38d3e16ca335c69b0cd518a634e86288d1b1a6434646278d3a189a312c69d0c49188e34e86228d171a6434546898d321a22334c69b0cd1199e34d866689870a7c26147198fba1c623a6c2dd0a023a643a647438e860b724b6c2dd0e9e1d324b4c3e9064d1fe62a785471b211b66052808a83c315146d541db83b60b8c0f046cd807a1b32226c44d0db11c9e3fc872692cf0e640de495b9bfe1c1a2bdc5850af6009249fc3c51ca524f66ff872e92771a6c34c895b12ea25cc4a78631117f22fc57c49378c2617da49ac5c512f924ce18e892b8bee24763b087d18f661f4248cc92b1709222634e888891532d5c21e8b7291132224454891d0a462462496cae3038a2c72495c43d16b524a634e8699004a28c4292893289371444284849a90ef21dc54e4827904e162c34d8085104e18c44e3491b8d3e1a6c0128a2b0c62279a48bce5b02c5207e34f8699103d20ae34d86991056162c4f2862f13c524562448e52918337f43a9482b8d361a6441589e091131a7c34e88888d5b000c3568714917f2d141168ac0917b18c472c4793917a1e4c5b048bd887a22f23c9c44115551d9e3c98aa10ece08c457248bd887e2af2454c5250a4e25b2444c98d123614a44b5487785ce0bcc11f8a9115022a64544866f0d45215e2c1869f0d32276c2c089dc90a30c743aec0030eba1f9c35246358c6a18ec17c47938ece08bc11a8aa88bdf1a7434c87930bde17b42f589528bdf1a6434e8793010a17bc4c1412385e60b9c11f8123010920ae50f86311441209e34d8085134e18bc4d4458b8c7a18dc17c45838b16160c012482380de01c446a481f92d227fc2c089fc8d9b045404180031c1a1b323f5c13704a603823edc01b03ce01342d147cd83f602b23c9c9571c1225fa151c2a30cd11e3e20684b70a3d169e34b85a68f1b105405647518bca12fc33347398d36098c2f086248e6f0a5432f47178a021f3409346ff8ad60c52087c13b009e12c408746d5826e0a44026810e8d6b095c23385010daa037217cc69b0d320be428482ef05ce09e409689f7122e118c2df86b48df31c5c0b043ff9c0e0ffa37bc69f0d3a389212ac25502f91b5e1cc80628d7f1e8c36b46bb83de100c04f46b788660c4a35ac69b0d321a7451b85170a120bcc173844f048228a404285ef019e2af221cc4b3115e10e4330468f868a0c4221cc7f3034b1e8c37f410b9c06042a097c12f117a22a407c8876825f069447c80ed13d9042e2888509104e16f428882ef05f2044434c851b05ee0b9c21c846313da1a3c056812f104623e40768a7f00de01b44ee813103ba0f74085468f82160f7c1bd457586160eca231cac7165e) (ReplayFast.packedGroup 6 0x14c2012ce9500b6161c2be802480b71a7c34d856f0ada207c34e869900be059c02d83ab01160be44ca810b02622c8a045c1231d2a2c8c2de85bb0115048e02d881f00be059c0b5869f0d3615bc2b6869d0b86117c30587dd064a0c2c0918993128e17244bd4123824608f222fc7b900bd08f642b8978824717142c1405b903e017c0b5822502ce016c74a869f0d3615bc0cf856d0d3a145c2888123047a2d3c2a18b5108be264c21a87dd12f2160e2e589448a872d3c34d85170a2216fc305843516aa2cc4193854306e2261c3178981082e25ea22fc23d169e1a7c34e8613169614ec38f834b16622b5c4d48a54847b16f42dd8b550cde2d42091c05f02ce05ac02d869f0d3615bc17982e702460902098c5c30b8e1f744a441238d3a1a644ca82f90b761f740988b4e80bf016c34d869f0ada1a7434c85170a22017c17c8995047a048c2dd8583103e1a642888509072e1bdc24a898b16ce1bdc34e8699132a009417b82f30bdd048e34e869900be2654012805b103e0bdc179812316a21bdc2f78b7282471a7434c805f132a009402d881f05ee0bcc22f86f7024617be2928523123e2de44b74583969e10d449a445f95ce0bcc173823f0d462cc211ec05f00b60bcc17385bf08be08fc5738b310d462d4202fc05b1d2a1a7c34e869b0a2e144417982e7047a16f42df823f08be2b9c5988b51086a2d3c117805f12ae17144ac445f8d361a7c2b683971d2a26c42a68aea847b0bcc173823d08bd150e288850916921254243898688bf016c74a869b0d3e15b440f869d0d321444284845f0b76183c2c185ef117e15e44c7898d0c5e150c4c28b31072e12522f7cb3f157608b457845838d3e1a7434d895712aa25642bf894f063e14ec4a6852316ee2dbc59d85438c5e38da22fc69b0a2e14243b3895908be113c2f7445f8ece2e345a188bd15e90ebe42480cb11c102162148b6e80bf26dc2c0895080b71a7c34d856d0d320bbc173805f00b602141b88e46810b0ebc0428e950a220bf428b843508be10a4591445f8d3e1a644be89770afe25c202dc3af0d361a7c2b6805f073e021417e8e950ade207c28b851105de0b9c13d85430fba17042f4843500b60c9c305816b0af624ea098c5c71291016e17782e704f61a7434d837116ba04c4231895f128225744b28963110a09442e4845f0c5e016a2a1c2ef05ce09ec1d7869b0d3e15b402f8085103e3b0c2e081670a860c9419188890c160dc45768b7716762ac411688268a87059c34e86990a120bcc17384b70a8608f43074543863e0dea1d7c69b0d3e15b402f839f05fa3a542b7881f0b06150c28d851705ee0bbc0d983af03061c7c0b5835f064a182c75d4671801e052a2a1c3df011e150c19145839d2a160c02f8085103e19c4761816710ee16fc49689b10a220bf428b84350d3a2bb457a8af11502184c21483df142521de0b3887700bd250e01b89ae90ef3a5440f83af07be39841bd48578b8e250a1d7c2f705e60bbc1738e6315c1022e597866f164d017e338881f05fa1a6c34f856d0a3614441d7856f00ba017c74a850905de0b9c43b85bf092a09ec04583f1064e182c231816b10ae24ec098857f12c1022e28482e7011521de17e8671103e1a6c34f856d0a3614441d7856f00ba145c28482e710ed022e096808a810b0bf434f869b0ade15b440f86710a36145c288850905ce16ec04283af00ba21de227812d064e022c1f840858b7616f474a881f0ce21ee43b380848f730bcc173824102d5021617782e704f61a6c3dc808510ee252c4ac8631165d21de042869f125a26cc1ef8876930f1a7434d86991316261c4c48e378c6238da75dc2f305ce090270cce190e0d3ae635681609d6f0bdc17982ef05ce395c570481f903e2c3c3388eb38a9a2c72757c3bd0ffd3aae0c181669d4b1b4c74ec6e901c1225644a82dc9d2b19c458e496b873e0dda40fce991d2a145c28d8e3f06b219c458e89230d3e1a6440f858312d615fc4b74e999c7e1a7c34e869b0a36145c17b82ef0a7615bc2b6853d06b60e7c0c981b29d2b1a7c34d856d073e38fc74a83b5161a248c74c8b07001a29ba74cc3190eb638141828b069d2f3b5418c4e958d3e1a6c1be856c8ce31a7c34c8596816702cc031461983de100c14a84b3026e1fcc3df865f0cc216942d486190ce20b72748c5930d193a2e12f8626853f0a7c0dc4e8583b607740f981689d071d7418c4e818c2614b273fc3290a7d39f6049808d016307d40584e7b9c66107a4e7c1bf139d24f649e82049cef061457f816902aa096415f8240955f2ac455782fa9cdb197472ccec91d3d392e11281689c2f08bc0b04e13846a0582706c2310411382614c81f105f5381e0e88e769bf3184c2984bc58852174a5ddc22f0409173e30985ce970b05b40af4b8195ca08041888b7d881e3a8a5bcc34503352dae0fe85b496d3082c0aa4b5b845e2a560b0816d15292d663e88712952b2a540aa4b4d8cae12943a64a79888229e25a2c43d06352cf620483229673139c2274aff830a059a57cce8b0cf52bbe21b832095cb16e410081fd02a51f3620887cc95c7106c56dc329086e0c92566c00917752b2e1aa8312958f1cc43554ac187ae298a55ec4a106112ad614e866a955b097c3124aab9556018a123c3051d82052a121c24705c2090a555c29f03692aa60bb81609543)) (q (ReplayFast.packedGroup 6 0x97e0c2825f02d125ee23a8473062525e6444864892ef0b0c34449718b2a166c4b7c1f71d45259e18a8379062211c426e84b5080e0bba4b2c323064e0bee26d82fa92c7017c32e496182ae09840a9418f8432063a3e3c41d0f8e17420c7c18f02a9257619b830492b3104c2db4957830625424aac1d302d525460a9829902a9253e1cb8966929b0cbc182494b89d23a42493c613124e14c23d5c7d10f550bee23582fa929317fc7454947872a0d0417744ed89d613b42cd429783f20a5c1404945828605040c1802a92830c2471d841c927710fc7284935828605040154751853a15943a88314926315bc2b8829d125f1304333492d881216440fb85b692530cb42978319124f1d8c3d64923800a1a9248fc4e70255246e06b831d0dc61d9248cc5970b36278c0b34901845a3ae247cc5ff155923863028aac89fb13dc27d84fd0c620aac736474f84ce1d3a466c721034d094612885c70c3523261cb8376917f0a842b58668917b05dc298857b02c122a633488898b7a19aa3c9c0e506a600b23c7c3ab06211a6e2d58699058e165234cc5ab0b3107ee033806303f602ba28fc5ab0ae100960128e0885f700943c742f7804a3a6a179c0251d510bbe012851e8503009417d427f84fe0b7c14042e7822a08c446e402585e61a6c34c82ef05ce009423d8e46804b009458c888905ee1e4c5868545163a39541da8e5085ef009417b8dfb163922262df82f3965e151c179487786fa0ed41bb485b8be2244242bc0ed114d212601b8e5c8f8f38cc3e342f9801e0c1c760814c85ef0be417b483387321162417c16d02a920ae26c82b71d61209e15b867a903f10a43f547b990da0324419476790c2032c417471f8fee19ea37bc8ad11fe03ac4eb46a390b6233407988c88d3f05b4298469d8f4a0ce42988a0f0bed18d60bb815e8c1f111411a86f88be708b410245f193d603ac45d42ff807a0bfa03fc6cb00fd162e244841c8a4f003c182451b9d261e6228bc429060d144639882048a13044c0df809288c723bc46d80cd1071113631788f888870e641bb41b5836a01821ffc6570e990fbe2f4867887db060c01842f785e6152458742f3804a2c62042c151036900960428025161d091e2df844e842b003c18441ed82e6057a012c02503da0ca419280850a12091c28b851105ee0bcc17782e7092e113c13c83ff08c62c5410a8e7884f7060c0a94025804a09ec72a8eb284f7021428d850907da24041f74025848e07b4194802505ee0b9c0ec81d71caa021c4918b15161a0cd45288313016e00b2123c1ed0652110a0f6c025037e1a7c34d82f705de0b9c12381ed0dee15bc2b683ab03661c7c0ec8e55076a3adc58641ed83da2c52123c1ed162a00940df869f0d3a1a6c28d851705ee0b9c29e853b02da09ec226835b03b2064c72a8eb50ade0ed41be819f0a4e091c5678e5715b1149e2268b471cae2b9a13dceb506fa09ec38f869f0d3a14ec1a5853d02da1a6c2b7819f0a4e2c1a123c00f048d149e5288ad50012091a24dce3b083507b60428b0f03da149c24d858b042b380c2df85bb0d3e1a6c2b78b2f042a1f74591869d0d36121c2f889e90b8e27aa2f8c69d0d361a644cf89a11c6e268a2c5c1ed0b7e118a24dc1ed0b7e021424d452785ee0bcc17782e71cf1085e1da891683db07b42de852703da148434e851b0a2e14445938b230c26153458e8e55042e10d4583842914060d6418f8a1708822a9a10bce55004a1a7c34d82f705e60bbc173856f0ada0eac537803b042e074c4d88ae0842f0bbc17b83ab036629bc1be819f010a009428d850905ce075c54383ef1cbe26bc5288183042d15ee35987ae8a87110449b41ed83da2cba293c085161d08f60b68b68842b08f410a427b804a1a7c34c82f705ce07640eb83e90b29085610a858b125108f634f869d0d3608f42c5862f13de27cc2928926847b1a6c48d823d0a4a24c43188924847b1a7434d8a2f0c6227a20f6c0850a9e2c3a0ccc37d060902fe75785a4810b021413d81ed0a2e146c71f8e9906b208f42e185110a1210d422580bf0f26280205fc23d0852150a042c27b004a07b42f985431d3208f42e18e3f0d3e1a7434c85170a22142405f8435089602145ab8b610852184c50c8a1d142e149c2f8892f1372060c0cc40859c7e08f40f68e990a8609ec2bd85c3076a0cb445480850bdf282418e457b8a2e146c1ac89231caa170c28b85110a1210d4225857b123217ba2bdc5090a2e112c2bd879313f509ee0f68e991c7e248c13d8e550c1d09ee0f682ef05ce16fc13d85170a3638fc74c83590d361a64351863513aa18b44e946a3876a07b42df854316c60c643ad8e051d6a0df41cf8305001a29f2307c60f0a962c72307c5bf165d17ce34f869905ee0b9c0ec81d707ca16522f7c4291401160e30985f28a8738fc58342ff822a020a0f6c02505f238fc28d85170a120bdc17381ed03ba07641ef871f06460c9c1af818305fe05a20f6c69f0d3615bc2b6839f03d9117e10989c685f31a7c34c83dd0b2908f611e8b230c56144428482f909320dea17cc02505ee0b9c17c83dd07be077217cc69b0d3e15b41b8862b05de0b9c13d85bb0a2e14242258793105508f659185bd165d04c651e8754824707140af410b807a3972045ce330eae10a40458adb060d022e214841880bf3b243a5405b95b6) (ReplayFast.packedGroup 6 0x50c40781330fae22dc0f7840312da1d343f186550c3d1f5e09e813f10de13643498143101e04cc28e82f50b6a15dc33d87fd1002200c749896d0c3e079432a88870f4216441fc88b08cef1a4c09f8143101e08e409e81330a3a17a44f085210c3a1f5c3f187f712da079c0f281ef10fe221c45b8b6b0b1e15dc33b812e93c317a411c8b7f0d2604fc0a1880f0266147417a8ea316ea22dc0f785250abe25b443d887f0fc6186c12885c30fba2232269c2890d26192c09e813f10de0aa40a1880f107e08e428c82f10266147417a84d30c9204bc5bf89e11d46189c3148b75116e17a42e1859f03de19dc3fd88031d9225b432e824f0956223456dc5e31165278611c813f0286203c3288a6700360064455853910f519460a18141121614e4015464d8066006453344d38a32142c17882e509a618b634485bd0c49134e09e813f10de20fc301889301922a9211cc50b027e0b94315862d0d1208e430186010916134c41f864d01d622d444980cf1549193609e88df120e033455244d3827a050428982ed0c5619a40a18133027e147417a88f1104227ac450884f13c2269c34984b3052a033c22d84d304960abc559864d1572188475189e703de100c3a6426d827a04fc32842398c5a144c176862b0cd204f409f823904da194607c80f30c6e21d2136c62b0a160b9434485e90d16050c09f888304da194432980ed101a100c1fc88a30b1a226a328c2d108ce095c28982ed0c5619a442b8693090a11fc0a18133027e147417a851b0f4214843f08ea30c3619443a6883101da20340f788a29063050c09e881303de23ca136c51305da18ac334885705a2142c172868b0aee1a242f4883104d9220e09e813f11ea03b44524857827a04fc42b4831828604fc32980ed0566203444284030b1e228a329c143027a204c20183f911e6163447542d1827a04fc0a0883101da20e2136c2cf059a0b44242847f027a04cc09f851d05ea119c28d87a10a421f843df8ea30c3619342d288f301da228a11cc62b0a160b94316868b0aee1a242f4851305da19a40a1813d0266147417a814104723a8c56a826d11e220844f5884f13d2279c349829504ae119c0f784030ca61bbc4b6811701b909b60a1813d026609b4138883f01d6243c488881b1106243256ac143026604fc0a088a1117622e44078835116e09b413888838d26095c23381ef080625b4329c7e30f82186c32685a4847318ac28582e50c5a1a242f4868b0a260bb4334813d027e148456a827304da09c432982390fbf22e4075890e847320fc2f48143026604fc34a825708ce18743eb87df0fc61cec1de896d15b6146c57380eb09ae134c08c880f116222d411c81e50b2618344414ae78aee050c09e881b13320794486858f11a92b6e2bb8143027a2b64075881b13320fe4486858d12052b662bb8143027e203c4cc83f9116e163445846538a260bb43158669027a04fc56b88bb0ca62c5a56bc0eb0966244241fc13d027e050441f80eb1069146e34a825708ce146c30e4ad58aee050c09e8133027e0504478882113d6228442789e90d2612cc12b84670c3a1f7c3f083bd1332279c2c689d909ae0fe43d0462d8a260bb43158669027a04fc0978ab1154e144c176862b0cd218b44f54acf8a3a0bd429a8ea29577028435c86b0946f03241258a37024d2ac609e813f0c7a18c442d4aa7827a04fc317885790ae23da543c39908860de44c982f7062106d617a82ed027e050c0da49a186460c9c194843713412a1637880fe897712ec0884a818b7a1a2253ec4e70259098e13185e30c5129be01e800294ab0e5c1bc45d3864a101c19345598ab2174a528c11501a128f615081b383e206ca517c9d509163a22383c7a50e0d286620485b6942706c44f183ab0ea315c43a8857294070d14192494d8012253239fc341062509de46484dd06f1049615482770e7e0492484c5130a16242424b4a01868614fa4e2c51d0a260eb450046a78d4e1e0a4d2c1a3134924264e28909076a11ec728843f15492716585890906e2264c5008a189213284c48449bf8cfa1652485c143028200b2484ca031509214e09e8141137e2424064885290ab04f40a089c51216032442a4a1d888238b250cca6d006e2a1250bc43f045a38b2509c143027a0232507c143027a0f7c0464a03807a2b12500c143027e018a4fdc0dd0dd226ea4f9c2950cb927be563820884c31084063425984c209624f1c1b102ad183e197860e93ab122c20f480986960c8a0ddc819019220220dbc1b705d606ea4e9c031005611ac20a82ee933307bc20185a688ab095c23380df13320282228c4550a0a11424e3c46b089526e603682b3024d26de12d81f302ca066a4d9c2570c3526c6245841c935f11c4234832493530de41e883db03f6268e25d8498835b06bc0d58280835306a40d682809343106c71d8306933f0e5c18883150ada15c41a0833f097e17640d782ef0cce0f6c3218372932b1d5c3d640b98172019a4c9c3df06ed263e4ac8b3d0b6d16e62dc8b3d1d452636191832708d60d7a0fbc1f7125a2564191425984b205a237fc4331cce088437f85e6931716f46b5498987ca0dda4c3c96b1acd2616360801e930310fc20d40a993ea02a21f6c18304f63aac4fa815503a20fb4012497d82d20afc12c802487db0fb412ec25d02d10fb6015878d07d9)))) (q (q (q (ReplayFast.packedGroup 6 0x45c15982af025e221444782610c06228c441840308aa00640098e5d10f21c540b2815d13062bdc33e8ae681df04f409f80ef11e220ac4f381c7056e0acc097826112bd071e09f80ef114204f4478851d05ea20ac4f385b509a617c414a84b30aee050442781c713d2119c12b86550286208411c8133121e04bc26c867b1002200c3d0896d07f207944ec859112bd243e28e82f50b6a050c410813d11e204cc130858d12be27640f284d707f21d32413c4d9104d22264fb861e90570504077884f038e27a423382570caa04fc4508143104204f4478813305da144c17a81ef08061ea42f8866b1056047c1468291020e266c49c85a300320214492482b827a23c409f82b7075a04ba08fc11f080607bc3a682dd02121afc37686bb022a037208fc1ef023d1ea60f7846704ae0a543d4811f823e04644fd47a9852a12cc20181ef08ce095c3a681170d69071e32a80ef0282213c09f88a10286208409e88f104721464178813305da144c54081c704a6092c1278925134e266c567860313ce04bc20184d90f5219ac312874f0be217a44e884b308ca20aa3d4c141109e04fc450813d11e204cc2e185e30bc2277c2f884ad08c2258a32ac0ef027a23c411c813f05da144c3498a43111217c20e3c0ef15762a040e38141109e04fc4508143104204f447882390a320bc409982ed0a260bd416e8e9f13761afc3768a3b1d921c644e88655124a00643d489df121e19ac31485f10a4214cc259873702fa279c0a284030abe028c49c8043037919560778abb1502071c0a1882104722b3c32a840313cd2aee09e88f1027e0adc157812f0c06269a540c13f01de228409e88f105da144c146829513362a042f846558282213c09f88a10286208409e88f10a3204cc16e8e9f0dda3b2451d89d10e9e243c4ef84ad08c219543a64a3b8dda119445d490f8b86177c2f884b30cb9071e0a1882103d607bc4928acf13cd03be11c8143027a04cc09f883f038e03ac143881b01de13cc27d84f708c2116c2328467120a241c47d890f06061804097871b0f2225b40f581ef118a26cc48647918a3204f4129824f118a23642f1874e8e371464178813d10061fd433c85e90c4a170c2ef87908c03146428582f105ca18043164303827a04fc15282ab11be0956301812e81df04f40e380eb0286206c143883f026604fc07788c5003207ac1298303025e28ec486869708061f5c15288df0c06243c29285a304a607ac00c813d027e0bb417a8043009a1a8c07081bd0dd6051438d82548faf094c3eb4a3b828604f440d81330a3a0bd42da858d04c2240c04888d507f2208c1538a3b15750c0e41f8253028604f4075881b050e04cc34882ab0fad03be09e81c701d6050c40d883f047204cc09f82ed0a260c0c07782cd0496095c12788df121e2364567890d0806180c09789e10bd2181448384d10cf220043d08ad71503178433549e1827a04fc0758603025e050c40d8403050e146417881330e72189c5568ad71222192429085c3171619743f887f3077a1e8433989988c07146428582e50c062a0455640ef838e03ac09e8239027e03bc15382a50556235446f812f02ca260c4f08ae785e20b9411f49e18cfa2caa4c1c2f505ca0762130c51d05ea163c2da40ef838e03ac1818143027a206c11c8133027e0bb428e851305ea03bc0f281ef11aa24342da89b30aee16442c788fb120604bc4bc840109aa19a433d8ad7130503be0e380eb0606050c09e881b050e20fc11c8519026625b44dd87f50dd222ec47d826111b203bc487874f0b86178456b87918cba2442077c1c701d604f413088d9107e050c40d813306060a1c4dd86e905ba22ec47d89b3121a06944b687910fea03bc176851313c219ac2e185e5120a12b456c42618266071c0758303050e26ec374883f04c2038256cc0e1021e10ac0098a9893c3071c14380eb047204f409f82ed05ea2b5c48887370cba171c2af88d9010a1a8a4d9c51d05ea14dc75148bb80360382181c13d0d2e1a544868acf121d098609e81c701d60bb428982610d2622a44884261838e04f4075883f0286206c077801300061d6400d88fb04160a1c11c8519026604fc28982dd034a043c37b8261120a0c0c1858b530b7a10d2130c13f0282098245cc43f083d22562f085df018d1f5e00c81eb11291c9e008835c838f04fc0e384d3117519de58d8b130b3e2c5a269c51305da22a21d6c50b05ca16ec54041c7827a04fc43782a90286203c41f851d0c960a2426988b904ae119c33b8649075a14840e381e703ca07bc43f8887116e163c5b541c78c96192423382570d2604fc0a1880f027a21bc285813305ca25b43a187e30f821c9c30e85e90d1a15dc56c8e69116e16342c788b1110e01bc0e343ad8c96095c23386770c921a4c09f8143101e142c099851d05ea0b9475188b703de100c4b682dd0fc61bb41d6861d1cd217a42bb868c875b1fd4325864904720eb432d86130b7e2dea1d6c13f05ea147475188b70a4622ac3f18143101e100c23382570d2604f443781330aba1bdc1d685010cab046406e43ad88ce1464285813f0a3a144c1728655095626cc45985e906161a341d6835907ba0dea33bc693027e050c407813d10de08e428581330a3a0bd41728b7f0cee1a2409784d90fae148475188b703de167c57c47d7827a04fc43784d90d26) (ReplayFast.packedGroup 6 0x2160778239028604f4099813f05da147428982f505a202144318813075a0244441825702ba13d420183f911e623ac2da81c70b2222a42bb812f11a2215c15a81e5052a2be20aec0ef05a20244441846704ae0eb409e813f010a218c2538143102604cc0de812f099a1404377815d1176157447380191366230a0aec0ef05a202444418467026604f409f808510c6129c1d681bd025e13343d087bf0fe620040a1881304720bb428988f3044605742bb83ff0cf619d433482cb0c26197442b42238af226620aec13d0286021440980ef05a204fc43180911106119c1d684a7026606f409784cd11e61e8411c82ed0a26057409e813f025e215c32486190b3e2e1a0dec0ef05a20244441846704ae0eb409e813f010a218c25382390a1604cc176851d0a260bd4172851b0f421f843f981bd0b6a1a3447985e90c36170c33588570aaa1cda0dec3ad01de0b44048888308ce04f409f808510c6129c099851b0a021bbc08687a10fc2095c0a188130a3a0bd42ba88eb037a3a8c130852109a6234430f885703ca01c42e288bb013e23b411188e6837b04f4042857511d615dc1d680ef05a202444418467027e218c25381330a36140437787490ef21e843df82570286204c28c851d11e620c40de85a511761574473801106ba0c5c2a483c88aeb15dc1d680ef05a202444418467027a04fc0428863094e04cc28d85010dde1e843df825701e2050c409851905e2147417a81c70b2623cc41881bd0b4e169445d852511ce230c2ae801100260d740cd8e5d07ba05ac39982250412152459b455d8dde038228dc48101dd0ac609e831f07ba239c2918b64837b1484042813d11e603bc16880911106119c12b813f10c6129c0a18813047215dc269899910ae1efc3db8295034a3b2444487370b8a171c2ae855f11da235c47481bd0d45071e28e82f50b1a16d2048c3ad027a0214077813f038e0ac404884c9099a23bc300812e875b04f4042813f05da144c3488693025e23dc1d6866a856304f4042813f10c603bc168851905e2118422d846511da23bc4738601025e05f441882230a36189c31482630c0a177c46b88db10ae0a3c12782b10f61146e0be8831027a23cc0e3814310260bd417285210a72230c00c825301461b4c35f87190f7e05ec2d381590aee16040ec88d0844704f40a18813027e218c28e85130086013c2ba88e882fb147417a817c838f04f40a188130a3a0bd4201840111e6239c0bec5331d450246077813d027e021443184a70286204c16881330a3a0bd43d0874b0a021fcc38e8e6b1d1a1bbc04888f31d462b3c29988c311ce094c45d409181de04f409f808510c603c4253814310260b4411c851905e20bb428e85130b3a07bc04885c30cd618a442b85210e6e15742af88e90d4605f447681bd11ae093c11188bb008615d447341bd827a04fc4318295037a010c3a241bd85da147428982f5037a0ecc0a8830b0a7d05f609e8143102604fc43182ed05ea172c3d188d7008606f40a2815111860064129817c812304f40a18813027e218c176851313e623dc33585df0bc223b446b824f051a22ec56c4085810a144c176809102bb25e43344091838e050c09f80ef01da203404888a3080607bc09e8085025e1a440ae84cf05a208e409988570c9212945bf8b870b3e2dd428d888304ae119c3a687a10cae1f8430f451b828604fc406865114ce006c00c88970a7221e20e3c143027e03bc076880d0122228c20181ef027a0214097869102ba133c16882390a320bc409982ed0a2615dc33d87ff10020ef42d3852107fe19a442b84a50f42119c44181c70c510ffe176851312f1071e2e187fb1d922004099813f094a19743d0828f08c2222c2f1889c812304f409f8085025e1a440ae814301de03b440684cf05a208e428e82f5028216d475185770a42134c33d88570c921ff44008803094a2dfc749809111062b3c299864d10f102460a1813f101a04cc12b84670c3e1e8432b83f912da226c0f28591110902160ae8143027e03bc076880d099e08e428c82f1027a04cc28e82f5010a228c2da82610b1a134c442889b0122195442b81e500da0fe45468a9b0d2619f42de8a970c4a2a4c44186150c2e0ffa042c15d027e03bc07682d10472146428582f105ca071c042851b1106180c44780c9157e19f4316451b8aee050c09f80ed101a2214036840303de1a5c07b84cf05a204cc23386550f421d24280872b0f7e1c0408681c90b4e26e405085250192058400986ac810b03bc076815d0a160b9404241c782ba03bc076850b05ca071c042c68d0bd21884441865501de0b442338257028604fc076880d080607bc34b815d099e04cc176851305ea146c3a687a10a4a1f8443c861b0b8619ac42b8881051e021444546218a160b943468143027e03b4406840303de1a5c26782d105e204cc176851305ea180c300888f113e03241258ab308b62adc2cf8aaf0c4219ac55c8b4d10ad071e0a1813f01da20342018697099e0b4409985770b26226c0378655038e220c3018601111e227c064845b0e2d071e23381c68cab04fc1768513094a1284453889d0be3176433541c7828604fc406840303de1a5c28c81330a3a1e843a485010f7e1de408685a7079e02842908523062e00441ae889682bb050c09f80ef01da203407b82d1047204f416782b70236)) (q (ReplayFast.packedGroup 6 0x17144ef84b308c2198421c87f3009a013c3d089390dee100c2b489e6851b050442782570b3e092c2ba851911f1098e0a0884f0a32170c131824b04ae15d447c859e84c7050c41082631272079c0748141109e2b14099828d09f613dc23386d50b3e069455d82dc851b144c2e181431042098c49c8141109e2b1428c813d027e1ef44e8828d096212b437b89df061610d2146c14310420504427826312721ef44e8804d03ce170c074813d11e22b1428c81330daa1c1437d81a500321ba449280dd0e9e045c2cf869505b9098e2e180e9028620840a0884f027a23c456280850a320bc408385c50d2612cc0a482d703d607bc49289e70f2e15a42cf89d708ce0ff402782930f861bec08c86e901b9052608385c50966050c410813d11e202142a9850b0a3a05244f3856913ae0ff402782630d721dcc04f838d00d601b4037836112be27642c883f084c7050c4108085020e17140a489e70ad2275c07486fd021d0526259869301d2050c4108141109e04f44788ac5010a154c28c82f1026604fc3d484030b3e18a455d852112ea1efc3e083bd0d7e25b430a824b124a15d43a7860313a204bc23284d90f35041e0748143104202142b3856b13ce275c02784b1020e1bf414941078286208420181ef010a154c285851d0d721dcc1de86bb071a169403583c106c215dc1f889d881d32b1409e88f101d2050c4108141109e021416982d50522041c14682951272266c4f5856713ce098c00c8149124a170c3ee4263828620842018141109e02142a985190146168c35f846108ce1efc4ef859f0b52148413141499272266c0a188210282213c00c8013124a39740a8870b0292176c56e46558cc20ff402f438583de100c1c24651827e050c40788a1158a02140f381ef10fe159c30c464d8aca2a9a31bc4030f8a25d2316c3fd009e1d2c3b8838c8bcb2b1431080850b7a170c2a9813d027e05042e3812f112a04f409f8863056e133c0a1880d05a21464178814110ae2a9c25286590fd21fc43fb83bd0cf219ec2f485770c4e14844ba88a30a6a14cc2f288788c4302142de85c3158a154c28c82f1028604f409f814101e603e4405882d0b8e04bc31e84cd0556186c43a82890cb61fa43f887f7077a19e433d85e90aee189c290897510e214d429985e510b1186e0a0813f1129186609e813f116e03ac48645cb827a04fc562850b05ca1a24097851905e2189c41f8085028605042d585350a6600cc30b85cb003200744124617827a04fc43d80eb118917c62dd85f08c2b006412980a3020e25b22f8c51905e2189c0a188210282213c04285ab0a6a14cc49285e5806600642e5ca6714ca19bc52f45c78a160b942dd86888b3f2b142cf89e88b8b2b1409e813f10b5169e15586788b3f04f409f87de8aeb2b1409e813f134e236c076888e8abf084c357841a8a37184c34e44fd887a2832269c6490b7e252a226c56d0c8216521ffc5ab079219042b643c98b56165a1d6c3e506f509460f785a4847307bc20187ce8447119c538415d873e0de2042c085158903be0c981528123024431b86311225024622688f0810b14641788143027a04cc09f82ed0a26050411c80ef010a03e4079882d10160244438869703de100c28d815d0aee088c09783ff055619a433d88750ff61ffc3fb84a505123b241de87490cba169c23385c30a4218a4439422382ba15dc28d813f01de021407c8143027a03cc405809110e2100c34b813305da144c0be822313321efc1d687a0844703bc04280f901e605f40ae851b027e050c09e880b012221c4201869704721464178813305da144c29082230bd219f43348b7f10ea1294144855f0e961e643518ec91d2619742e1862910e6149412888590fba217a111c17d0a160b941118688875b129425088750be221aa130ce9d0f31088e09f8143027a202c201869702660bb428985bd0cd621d425282890e961554764865e82bb146c09f80ef010a03e40a1813d01e6202c0488871080607bc34b8141105a08e428c82f105da144c0ae866b10ea12941448223025e0aac130845b08ce21b443985fd0c49098609e8141027e20b428c81330e921d343fb824b04ae19e443088730bd22ab2111c50b05ca071e34681bd8b7e1a2a0bec13f027a0504416845b08ce21b4300887282bb146c09f80ef010a03e40a1813d01e6202c0488871080607bc34b8141105a08e409985c302ba21d425282890cba1fcc3d0846108b6119c435886d10e6178c300885f025e093c27e415d8b86146c09f80ef010a03e40a1813d01e6202c048887108061a5c0a0882d026605742f085e510e621ac12b846709421e64749861f0a4219da0aec13f02821764063409181de021407980f9027a04fc28e82f50b6a024426684cb025e1634434409181de021407c80f302ba024409e813f0a3a0bd42da84d310ea0a2425286930286202c0a0882d0472146417881330f4214043f986ef0cba170c0be8865003606f44398acf0c4a00cc533867d0c9106f609e8141027e20b412b80e082fb057409e813f0286202c0a0882d02fa26cc439885904ae0064070415d827a050409f882d08ca119c432817d10e50246042813d01de03e4079813f0a3a0bd42da84d310ea0a2434985770286202c0a0882d047204cc27a83f9080221a443281c70b2205f4097885d10e60aac0f2825715f1) (ReplayFast.packedGroup 6 0x43c45080850aa615dc2c88827017e1862021c13f027a017c4378143101e142c17280431162027c03688870b2606f44a5409f80be04fc02188b10b8a047c25588b3027a2b1425786f709e222841448693021e21bc1548141106a050c4078133146e224c301859f04ae1ac416e86b90e06028409380110036032c45588b5063e25ca021c13f00be171408f84ab116604f456284af0dee13c445082890d26043c43782a9028220d40a1880f026601bc51b88930c06167c12b86b10d721dfc050809f0022006c02188ab081a25cc1b08317079506962e2813d027e017c4508ac50a160b9431586310c9e04bc34485bb163d047e09f805f114217141448693021e04f443782a9028220d40a1880f158a04cc08f8631025e041c458806f09ae28dc11188930c06167a083c62b0a160b9409e813f158a171402f88a10c6204bc34485e90d1615dc08385fb15a9047e09f805f11420a24349810f027a21bc1548141106a2b1404285530a320bc4099865f0fd21fcc3fa87f712da092c12b824f1126167c4468603025e136433c87a10bd2118456d8624821f04fc02f88a1027a21bc1548141106a050c4078ac5010a154c28c813309fe13e41fe840307f21bdc30c88b10ad215942e28881020e197c3fa896d04a6092c12b887b1126167c29a8948820f2b14285813d027e0b94315863101d304bc2c6868a80bf2b140428553027a017c41f80eb020e043c07482cd04e20c0c2cf8467023e171456b87370fde1ba40708ac500be03ac09e8143103620fc083810f01d20b34042855304e2047c56b85c50e6e1fcc51d88fb0fe20ef415388d5054a237c0088019118a26dc290853712ea186208fcac500be20fc0758107021e03a4181859f08ce04f409f82ab025e0a9c46a82a511be050c40d8287010a154c28581330a3a047c30c8403034a1a8c2b588ff009e12c411f87bf0d7e1dd43d0809f071a0efc03583611206164c1f8423f828604f440d840305ea0b942d482510a4a15dc46281c982ca07620d2c403009a069c39187210d7e1edc05185a90022006429089b71189047e09e8143103604fc2b2856711fe01a40278a6c821f050c09e8ac500be03ac40d8085027e1a5c3498619122215942b388ff00d2013c51c4107828604f4562805f01d6206c28582e503ca07bc46a8619020e050c09e8ac500be03ac40d81ef0c32021409f81e70d4615a447f856715ae1714143855301221cdc3f981a5021d03a609e8ac500be03ac143883f026604fc176851301d213cc27b845b08c2119c2328907120a167c47d86010f2204bc4b6871b0c562ac42ef866681d304f4562805f01d620fc0428553027e03a41258257049e237c2cf88d90c0604bc08485c515ae192455887370fe61fa43fb811f09a2241c30285cb13c2186208fc143027a2b1402f80eb103604cc3d084030cf218642f485ca8213146417685130e7217842df866681d3050c09e8ac500be03ac40d8287107e02142a98519026604fc28e86b112da3a7c16e83bd0fea39ac3768a3b11f603a43eb8109023e1d3456b84b1095a1bdc07089050aca0044185861906be14841c2411f958a017c075813d118a23ec0a1881b050e02142a9851d05ea13c408f85a50c3214dc2db81c90b8a197c048858d0b1e208c48141c9828604f4562805f01d6206c042813f0ace1b54351411f80d604f4562805f01d6142c09f851d05ca15dc1e3890307e60c7c48384d1038e04ba084c13300be0a1c74f80e912da1fd435883bd0d72050c09e8ac501d6206c04285530a1604fc1728109013e13c4026804f0d461bdc2b585690b8a186432f82510c5602442bb868a81d3050c09e8ac500be03ac40d8287010a154c09f83fd08061bdc30c85690d460134466405f958a02141788143027a04cc09f851d05ea0b940a088f1109e20840748263051a0a4c2cf869508ce017c2de85c7025e0adc26c811f13ce0b6429085b70aee0f044ec892d12be16ec0f2806d0d6228dc39485750392056411f43c182662b1409e88f1028620840a0884f0526167c34a8467051a03a409f808500be16f42e3812f056e047c4f384d904c6154c1fc806f0212079c49c85670b8a12cc3d087f30cc10426358874d0d72042404f405f8282213c149859f08ce1a5414680e90286208409e88f1158a04cc09f82ed0a26017c4f387a9023e27ac15b866702931904097405f827a23c4562850b027e0b9402f82b7056604bc4af81078b1e071a02fc141109e0a4c2cf84670d2a0a3413180e9028620840428553026604fc28e82f505b214842db805f12da05243fa8939009a29dc03485650b8a12cc330405f8282213c149859f08ce1a5413180e90286208409e88f1158a02142a98133027e079c0f2893912be041c2b4858f0b8a275c09784b30cc20ff426c805e85b31a542a987b30c3e27ac3f1856712da079c49c4293851a098c0748143104205044278ac5010a154c28c82f102662aec1498a410c5214841c289e70f2e14cc492803300322982149cac515760a3413180e9028620840a0884f027a23c40428553026604fc2de85c7025e1a4414989e703de047c4b684f708c21fd44ef86610bbe27aa149c13d027e2b142de85c70be204ba146c26301d2050c4108141109e04f44788ac5010a154c099813f05b2092c12b824f0aea167c4cd8603025e136414685e10bc6))) (q (q (ReplayFast.packedGroup 6 0x10c07980ed027a23d430d8857052a129c04285530cc21fcc048813d028220e40a188130a320bc451d88e70a720262048c043158a017c076813d01e623d40a088390286204c09f88c3003202442de85c70c3604bc553893514cd0246562804300be03cc0a0813d01da20e40a18813003207ac47a80850aa61464178813f0c4a18a4036809b0146013402786a311d215ac42b85fb0bfe17f42df809108c62afa04dc13d0286204c17885190c5201b42908141107200640f582530da61afc37487bf0b5223cc299809f11cd01b6201840111e614cc473405f80862b1404285530a320bc40a1813f01361794314805f00da0b4440680db017e100c20088a30a66225a05fc143027e203443c801903d602fc05040db828604fc40688790032094c09e886305e2146431485210aa6045406e88a312ea1efc37680da81bb050c0a085330066292205fc143027e203443c801903d6094c17885190c52148436986bf0dd21efc2d488a30a66225c04fc46501c101b6178851900861794314852100da17a45628085028604f409f814101f2202c416809f10b2094c0f58019017e21c429985ab0066219452f84650802037438e817b020e3a94050410782b204f409f82f505ca01ac0e281df10b9037609f8143027a202c2008141105a1194285851d0d7e1d04050833b00d60c5c1e283f310d102fe09e8141027e2b1402180f9105a050c4058019010a154c4ba87b50f7e1fdc05f817d025e18f42d340bf8dda094c070405f958a010c04d82f10a3217943148521010a154c02f874f017e050c09e8133027e0b4440688631146225c07b84cf0d2e07bc201897508ca006c3df86bf0e821e84051833d094612840068e42817f0bc428c80430bca18a42908ac5010a154c0a1813d026604fc0a080fb01f2202c416887110ca1a5c0f7840312ea119400d87bf077a1afc3a080a3067a00340018759013e1e6c2518abc813f010c562813d027e1334264812f0c0221b204dc13d027e220c07c887280db010c28c82f10bca189202fc0430a320bc409f805f114a17943cb405f80862b1428c82f1027a04fc07c88730c421e5a021cac50a320bc40a1813f00be2284407804303d607bc43d861900da167c3cb8535013316ec313406d810a017c0218ac5027e22840a1880f03de186403681eb10f6079444382d7027a21bc0a0883505ca119c04c80df01921dac449409980be010c32885c5027e050c40781e710fe021456288a103de18642b488ad095e0ff416a82db027a21bc2a981330dce1ba476487990cbe135c08388b080df045408e876d01bd01b609f8143101e07ac43d81e5110e079c43f8141106a0bc428e82f50022006c04d8099115614dc0ce819b0b6e06c40e98a68808704f409f805f10de050441a88a1158a010c04f8115017e0b4c141888d0212167c23380dd010a04fc02f8043013e01ac09e886f0286203c036888700de22c40d288a1017e0a0c44681090b3e2b14142887f0ace1864097811f023a043c15485530dca1bac3fb83bd02ca16a42928616817f04f409f8ac500be010c04f806b10de050c407806d110e01bc45881a5025e1a4408f811d022a22841548141106a14641788133029206f42cf80bf0e8626ec3fb86e90cf2037c2f484610c4a177c45941bd88ce095c3a341a585ea0b942c981dc8293047c09f805f027a21bc0a1880f013e01b44438ac5023a01ac02188a101ea0aa40a088350266006400d801310f622ac72e81a50b3e1a5412b874313761fdc74981bd0292059609f82f505ca19e433d85ed0aee224c0b281de823f04fc02f813d158a010c45082ed0a26047a04fc043027e017c4508ac5027a0bb4289809f023f18ac33385c70c7604ba04fc13f00be2284562813d10de03d40a088350286203c04f8019002621ec72e870b023e0a14141887f029622340a88ad2823f050409f805f106a010c0a1880f013e006443d801b115606942cf82570d2a2284562813d10de03d40098e5d055204cc3a189bb0fee3a4c0de8641027e017c450813d10de0aa40a08835158a0bc409982e5025e16fc26c8a37023d06f60a0813f00be20d443d88ab034a167c12b84670f5a228409e886f05522b1417685130cce170c2e3861f025e136433d85790a5d06960a0813f0a3222543a7409f8086043c09f805f114204f443782a90286203c28c82f10266028435f809f034a167c31280bf0e7216f44468a4305060b720d2c13f0286017c407810f027a21bc0a0883505e20b9422a80c9023f0904449409f827e050c02f880f021e028436787f70d7e228409e886f0552050441a8ac50bd2027c2cf84550192032c08c8893116a19e4306812e813f010c09f805f114204f443782a9026602fc08f82dd0506027a08fc13f158a04f43488149148502fe0a0813f00be20d4127809f82122232021c10f027e017c4508ac5027a21bc07a82a90286203c2e2811f09e212bc25586f711660694021812f0c92027c0de80a10d9e02fc3fb83ee837b050409f88350286203c00d801311562a64093c30b16a502fe08f81a5027e017c45085c505121a4c09e886f0552050441a80850aa6146417881330da21afc76482dd0cb6095c2e186250b3d027e09e813f00be21bc0a1880f05ea0b94035806d110e077402f813f027a21bc0a1880f00de22c40368887158a010c097811f034a) (ReplayFast.packedGroup 6 0x3dc037801b0026225c04884a3094211fc44c8a99024e2272048c043158a04f409f886302862034168806f002603dc72e801b0032021403685bd0b8e04bc15b84cf0b86017c12b84670d2a154c0998091013a1f843f187a112da0ff42018899114615a42b28880813b1eb412b84670d2a04cc30f852f0af208e2048c13f02862034562804305a201bc00d8897003221e409e8863010a01b42de85c7025e0adc267805f08ce1a542a9813303de079c0f2809d114621f444287490f4214dc2b3873b0fe6215c3b480dc80df04f409f8ac5010a01b42de85c7025e010c43184cf028620342e1805f05a2095c23386950aa604cc037809f1146024416a81e710fa15a42b388990caa215a048c13f02660b440a1880d027a218c267809f11460adc08383fd0122193444c409f83de100c083406f958a11f4021406d80be2b1402182d104ae119c34a8085028604cc09f806d099e03b4406809f114607bc201806f10fa028408384a50946215c2b58898814304fc0218ac500da03b4037887d0286203404f88a30806133c02f82d108ce1a5404285530a3204cc28e80110036225c05088570ad6226425186370f3614843b9835f05fa0d941c540a180862b1403680ed027e0b440a1880d003221e4008806f10fa027c451840303de133c02f825708ce1a54042855305e204cc17a84a50c6e1404051852112da06741478151111501be0218ac508fa050c09f8043158a01b4076880d013e228c20181ef099e017c168825708ce1a5404285530266043c11c86370e9214043d088790a421cec08680a305ba0a2c03780dd0afa2212037c06f0141037609f8043158a03b40a1880d01ee017c168825705e20bd40088013033626dc72e81590aea1ccc0648207046d028e02f8ac500860b442338143027e01b4076880d013e228c2018695099e04cc280810d010a154c31b852104ae043c43c81ef02360acc15780a1110a15d400889b6813f050c09f8043158a01b4076880d099e017c168825708ce1a5404285530a1604f409982e5023a037c43c809f0a021e6c3d0810d0dde1dcc3f980e910fa079c05188990aca037442b88810c5618bc3a6812f05661a2c2c7888481d304740a1813f101a0b4412b84670aa60bc417a856710ae1da4445815101c2004400d819d0a6e225a051c143027e203428c851d03ce0144051838f0022006c17e88970a6e0d7a06ec11d0aa604fc2b485651102197c42b409f80862b1403680ed027e037c43c8143101a017c16882570d2a021409e83fd07f2100444c889b112e15a429b887d013e079c09782b701ba024206fc085158a010c076811d028604fc40684cf00be0b4412b84670d2a142c09e813305ca043c1fe83f91132226c2b2885701be18ac31780e881bf03b409f8143101a04cc16884cf023a043c1fe88990aca215c2b48881003207ac2a980910cbe045c3f786e901bd047609f84a50946215c2b28898821f00640f5810780de140408680a08123050c09f880d0aa604cc27c83fd113215a42b2888110ae25b43fa865e80db017c562804305a2095c2338085028604f409f881310c6129c04888c3003201b408383fd080623a447981098ad21a8c148804d0e0901b609e80911186017c0218ac5010a142c172806d0ca6071a036c2d1027a050c4098019027e218c253825708ce1a542a9813305da144c2ae87f50a02121403640bf8a4a25d2048c13d0286204c5628085027e147417a80911062079c0f286a311a215a447483fd020e02fc2c785b68123010c09e813f10c6129c0a1881300be2b14168825708ce1a5404285530266024409784cd0136239c06d80dd020e0ff420183f911d223cc47585690aca24b4351885711a20a4432f82b51cb1041e5628043027a04fc09780dd099a218c253805f05a2119c34a80850aa6146428582f102660bb428982e502821e843f9873710ae199c2df86b50482113c23140dd85da144c3158667154d036e09e8143102604cc290853701b5026e00d840104c10246021813d027e218c25381431026017c56282d104ae119c34a80850aa604cc048809b0a4202fc06dc63711e502fe28582e50b56071a04dc13d0286204c28c81330a3a0bd404d88f30b6e027c2bb86530b1e23ac3a4850111a21de4377855d00e20f3c45d8011062e0d74473409b8aa6142c09982e5047215dc0e34091827a2b1402182d100be02142a9850b05ca13d424184cb099223ac4778091013e23cc04d813d0286204c12b84670a3214742bb82b104a21efc3e08a3b0aba1c9c473409f8a3a0bd42c685b6812304f426488ef09ea154c28582e50a4202442d488f30b56026e303868c812304f4242813f10c6129c2a982ed0a261edc764806d8e6e215c320866680bf010c56280850aa614641788143027a04cc09f814100be03b425380f3102620e447a809101361d3c314879711ce148403688f308ca1a5c4ba87bf14761e8412584cd04aa15d204dc09100862b1402f80ed027a03cc47a84a7010a154c09f851d05ea170c2de85c70c3604bc42b84cd154e0a5433087e90fee026c16788310cf614d42bb85b68137170c02f8ac5008603cc076813d11ea186c42b8295094e02142a986610fe20ef43f487f7027e16f42e3812f154e1334048814310261464178809b059a19e42f486270a4214d403685a911e5026e2e1805f158a)) (q (ReplayFast.packedGroup 6 0x5ac12d819c87df15146bc43ed8a8a32e21e7c42919750a3e214828e87971e0c71686db078303d406b40b3814e02cc1e043c7885234721dfc42d077d0f06053840700590efe1a9830e877b10fc13643a586fa2a2216dc32f08520b6a084c489008204221cec43f091239421c7c32d1d2e01b2052c0a506061384046438b9b0a0e162a28d8686cb06fc7054357887e0c7211fc43f047d0cf621f86a713010cee720809a86070294705808d05f70b1409642f986f60ddc23d837d12810b763c3898084c71224131878b08310b6e1838ed505b310fc18d42d78082313a16ac13305de0f441bb42d386f60ddc26d84b685a30f6c09942b1869600c214cc1a518b9018614d829905620bac14d8299015e0182167c35705110b3662e854918c106f64ad831882f7003c0bd81bc859738a420d42b7865e0be215ac3a5014e0192159c76506350ac6033841100c104ce1c98132855f05ac4ff81668553062c0b442a78a8a152c64a42a587ae16b42cc41f583ea02ba151c14d0a221c2214ac70d0e6a0a32149c2130519043e087841c85231c2c399828d851a0532147c213001e106c2af87811c2238140a7856304290a360b68e4b04090a260c5803084ef09dc63142858c3a173213bc54d18b909c625a84bd06f109b6131878b0fc9098e020800284c308d40b08b59126d09561ee832684a7084c5dd425187ba093e1bd896506ed092e1e9839306ed08fe23d8e5084731d8c7198237863a0ed4516837a84473a5c18341ef837e057a0f5c00f083605f43c08e050429027e196809e83cf38443968e0e83cb1c3c20d41df86960c920e4c6db01a9071e10985f2837b0c243ac87550e1a1e9c2ac814e834b153c634417d86ca0d9c084417b801e156c2ab814f178a1e9c3844165887e0526139848b1c5904ce1ce82ee825f126400c41278426047e139848b1c69047617d837a823731a42a38c60821f11ec1be8378821b0df41948a9882131e1c20e406f88c201ba054c0a9020f25141f640f3867e251a078c96706ed03b623287bc81d30e5c13b40df806e248a06ec2c114f9036e23a874e817f11b447040a3898222fa050c4c50545027e214809d968a10f4504409b80120cdc1834091872e1a3a042c5ab0a7901b6196852680bf127c281849c80a3111418d404383e2075a00dc1b102a50066285813d027e0b940428553158a010c00c80f301f201b4097805f003613c427a84cb10d2014443a82890cbe1fc41de81c7027e050c09e880b0aee1634128887080a304f409f8ac500da04bc32082ed0a26014202fc2ed0a2618ac13680518b8e199a00dc13d027e2b14036812f00be010c00c80f3028203e441684670286202c34a80850aa6142c09982e501220b2c153885d0142006c43a865f0fe61e8420183f910e221a42c784d30d15006e042805f0d2a2b14021801901e603e409e8141027e20b42338091059601b409782a510c20a9c42e80a1013e1c9416781431016154c09982f505ca006c3cd83bd013a219c02886a30ace21c411c80bf0135014602881a6813b006c2a9813d027e159404e8870814304f409f82ed0a261294250887510d619042ec8666813b04fc0a1813d10160bd417280bf0b4a026e42c85770391024609e813f158a01b4097805f00860064079814101f220b4233814310161a5404285530a160b9404887c101361a8c14281e7013e13e425284a310ea219c2b28871013a169204fc7f50aa604f4099813f0a02197c00d8874813704fc0a1813d101604cc04d850107fa100c433856910e1026e09e813f013d024602f8ac500860064079813d028204fc07c882d04ae050c4058695010a04cc04d86a30122027e25284a310ea15ac4334091958a04fc09e8043003203e4099805f0d2a03cc0a1880b028220b412b809b0d4601b40978467010a154c28582e5012221d42b38871047202762bb86410d15026e14281e712d9024602f8ac500860064079813d028204fc07c882d04ae119c0a1880b0d2a02142a981330512197c4b687f303de079c3d088710d460ff42b4886680db017c5628043003203cc09e8141027e03e4416825708ce050c4058695010a154c099863d099a0aac0368875094a0a2432f87f30fea1e844b683fd0806079c43388710ad21a8a036c0190556010c266863d00be2b14079813d028204fc07c882d04ae050c4058695010a154c28c81330a3a01b425184a110ce21ac2b2856b10e21a8c0f78285070a25b429085231006219433d8679061615fc2f5835910d20c7c436406d810a2b14021801901e603e400d82ab099a18f402f813d028204fc41684670d2a04cc3a487f70cf217a42f5886d0a32142c227401b827e050c09e880b07fa100c433856510e1006602f869500862b140a1813d026604fc168846704ae01b42de801b01da129c40985c7025e133404d8043027a04fc562808500da16f400d80ed0b8e04bc26681431026129c02f82d108ce1a542a9813300321224316401980862b1400d80ed027a04fc042806d0b7a171c09784cd0286204c07884a70b86017c168825708ce1a542a988e90032042409e8143102604cc479840304c101be070842b1d1a1b9a00cc13d11d2239c0a1881308ce1a5428c851d0022006400988c31cba2a6406d809d06be1f641858e8d085623b200dc06d0b7a2b1402182d1028604f409f880d10c6) (ReplayFast.packedGroup 6 0x10a44d0857d0cae19541f4864d0005195e2a6854b1a151956688854f1a0d194e5dc854b176919461328e728c9f0e7c4d4464d99e20b5e01f82d68c7b10a467c46379a1e152c68646319a26153c68445f3885215f22bac4290ae90bce0b0816d00350ad617e85f280cf25ac0d882b502ba0e7c179806684fb10a4093412f85ca144c176827d025d18be2df8629071218b62a58cbe8c5332fc306c54f1965182e71d809a8bdb38640a54527995608c46a9443b840e08141398cbf045a355220cc2310bd90ece39a81c681070ecc123808308310ece04185491ac506d61d98a788107020c0da8527087608c422085450a920524147860b0b510b4e01e811505a61aaa305c2470b9736c42de8dac8b5336642d1c5bd1b29149e041817b0a8e133e65d85bd197d06d621d8083036a326c220828f19f106d62a285bd0a92020c0a2855305fa06d42a38d10836b06d4678443b8876020c26785bd02f636ca21dc0830b7e16ec0bd843a8a4336d42458273197604741f68c64899f151c6db44b19ce6031a21dc5471b69105e245827307db00f408a85a30d5504c61918327065210dc0988526870f1a4450a40e181c21bbc40143838f061e2c6fe873502c208f45dd433b801a12c2169c6df01ad020e2a285cb0a8a020a158c5bd0b7e35446a981058852167a041c2d30562183404183471a9d020e12c82fd0c1615fc08e862107da0ed41e884c90a8a0964041810380122f4a041c25917a6096419b84cf18c600f408a85a906762a44352808306fa0e0c1c384230de210ec20b80ff0206041414381fb14ea1f0a1f6ccb505fa14842bf83ec8c43263428e824e8c1b1834673461f8c022bfc17282f503b91836306860b8c022bfc0c282e505ea0bc45078169048207741ee860b064d183617e857f0a8a33da158c2d3056215243068cb28c2f082c08f460d8a92154c17e85451a9217cc6788d631b26037412c860d08522f3462e8d95001200f408a85bd0d563664379848b04e6040a306cbcd1b1e3174004803d0675164e22082cb1c1909664a2825888cf00f423342d38c2e0b4c2a28389848e32e2169c61702b215141698cf7068f0f74128832705ca0bd42858519141e075c22786070b350b4e3068617048e15140ac8547083236c458d822d0b7a16fc6d682431b5e10a422083890b26106c6158d9d0f060b4405a86db1bfa26bc1a38bd301aa058400e89aa848f0f74128832705a6142c28c82468c3336c430c8c628c2f185c2a48cb28c2f185c2a48cf08c3b11044c846178c2e186e2a485471b3118664d88a6f0f15185e30685490b7a358c2df822d1b2a10a46cb84410b3e106c6c787830f1602d436d8735179a29e4104800901ea000a1c4c00d071118566538a9f04a118362a285ca8c0b0b4c19345cb8562154c17e81b51a4d0ac62a48d2084f729bc2be40b58326055405a82b0821b0f742e58323021a0dda12cc9571d56060c13d816902aa07c415f82590501180e1f488088c032bfc0c2815512fa054a2ffc82f02c1009612c80248be706142f945fd87d2074c2cc45f382aa054c4a8816902ce09640f881b9057e27140d445f1847a05822f6cca1045a33a22f2c2731a59178e0b985c68bc32b0c670825119c5177e1168a068bb708b44f745cd8e1a1cd414944ff8a9213fa2e5c25107ba24241bd45c78d5a048a273c4e7011912ae25582088b8b15346d245ad889201f61f3832680c700040ae896b073e11ec1da841d0f061e1436586f100fa03fc04a810500c50b5638a816085a30b44249849105a916a601e8a9887f30fa40e989cd0b4e0fe404745a787d2074c4e6808f004e0c8a2d1c6f30205164e22085928b3f11041188593915e24da2c8ce330fa50b461bd82d106f10d2622383490649163e08a858d9d121072087c10f06110476507811c8aff0f74128851d128a26322bec78b0eb215d657183068ad7043c10a40dd92d2074c4aa83e901ba024a2b2c22d1c4d158e2a28d4e8abb2c6c08e8c628ab709cc6c643b381ee107a0dac3dd04a20ddc289851d036a0eca2acc4470649155e0d18942823b264c1ef8323023a0c9a29ac43f103d14ce3a48779079914b634b86950a59148e1da80928a2312141044501887e1f9227fc5451b2513ee06b80f9041113e619682d889ef1d7416c44f58852162a252c115094913ce495805089e300dc626438987123912270c0390005136616c8e4d1301135e609800d1a391346015878d0061133e1c48039153113262a28d9c898307f475144b39aba323c4aa8df4896300e472e44af838e387c23144ab82061bd439943938c2611141188932814b02941bd40b3872602cc1bb44a7878a071436644a5888a035a251c71502c5127e116849d82e238640a64403865e100a017c16d012a00ba173c44505cd01b619687650eb20c6443b806c893710f4117823902c10fbe1f78d76847308e438a423f876a08fa231c17308c50fe60ff83f8846f08b411b4485947e1cba241ce6514f111fe1398a2e88cf0454041423781ae1b7c36d87610f0608da232c183139906661bc832d0331118e116816088c3126c10a40838d961b6c041445b8eca1e2c11b40838106273c06b4455845e1be221cc43f1c9e0b6221ac3ed196d10ae6b384198a8a35a2206c32f065a2f3a0bdc429042605ea201ce97129910060048bbc87fb37fc5a243f982ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110421484f50c261e0c3c0878b067238142fb809b046a2f1c6a182a504b2315c68d800f14dd0a961f4896903a6169c191846b054a0d7a1c0c54d1ad10d1e2a78cbe856b018c65642578b5614fa0dac16d1cfd02e60d889e3073e02e2098c9e300360376105816d1c39022e22086e11c6606d2031c4cf001e0374045822d00c6110423381310562052416980410b52047431841318116133c031846701ba05640988cf919e216f41a38654826333e42de81038a9e33f2031c0dd02b2018c0458243045a133c00781030262365c1a3811d1b5e319c0ed8381097104c6020848912022cd40b88173086e2f5c0ef8da08207018c67d408b899e003c06e8103056a08bc64d808b026232e4659811d04ae311a098c1311965022e64d800f0912153c65f85bd1976084c04587331775133e0818063194634ac267852701ba05640318243020615fc690822d088205242be85bd1a5915fe1168159048e04741c081db1a4e12e4628457d888208b4020854d0fca0ac46948d270f06002408283391a462ef42fb85ab069628aa293c1030c6d133e0818cde88cf110421482cb14fd0ac622082310d562cd436f873101ae03e4706410d846211044e440dd8562018c086846701ba354c2938441099e05246a885bd1aa90376007806304f615f4118844102920b4c2bf8c6901ba36c42a6811d1b3115fe2f980dd0afe04742d1457f8b7a15346d6457d84f6003c6d985bd1b6e09cc245857d1b2e04741f68c668afb09ec6d985bd0abb153c6db4467821a0ac40818d150206018c2ae8d2b1a4e2b4c1188441029234b42de8d290852106c2a687831a42093c08e83b508ce31422aec24701ba34ac6908c51046211043f28115148d04360868ce6899f003c214865b14fd04360818cdf04f6043467b8cf90b7a1932086c27b19f216f432b800f02190f761fc82f38b5617f2158c2b11956040c1c48ca304f6152c26741318aee0f7430a837b06ee11ec1be8130856332ac0818ca304f632ec2de862884f7003c21485cd0af9095e01e86ad1c4d040e12b827b0afe0474031810302b208b412181db05620bcc2a583810972319c31884290c0912e608a81c5119d0e0648f812b07b60c9a179c22d1b5e110430281490852172a158ccf70a9618f2081c06304ae047413d857f0c2e040c2a5855d0462110417984b918aa0ac41698d4b001202d45e142f384f6110411882570afe0474031808305fa096430f862107020bcc082863105a60034004866b0b7a2f52318cc690be716f463242f398c20bcc5e8455d9aa636dc12c85f2820736bc6a7855d0462110412c810305a5185e67b854b0c6115fe03182fd068e39dc2bf4383845e389a13dc27b04ae04740318083197a326c6238cb7045e00f41c48e270e2a1c4c72e8731001a2eec10589e317f909ee12b811d193632ac62382590712152c65f85bd197610a45d4800904f50e0612c8e77179e317c179c00905a50ad60318cbc84af0ad41c1806305e608b46cb84410c0a10a467881490b51038612b80e085e7365c6788d49046211040a48e770b5204146c742b58706018c2a78083056a08b41c0863d0c2e36dc2de8db3085213d40848783001a37f41798c2e8c7b33ec67e86050bc316f431e43819b5211042f087e519e90ad62a6854f01060ad4318864f046211043f287810f16381439a82050416278c1c082591cee194c5e985cb1b3a10a404d43819aaa306c2de800d0702207c6a8465384b20374329800d00122e52329c2d30cd1193e6a98daf1b6e096406e85f38b7a2f5c6338db3001217ca318cce719f633f473b85bd19e6041467c42b58cb235346d482b51b3616f40828da68c5f32cc30cc54d19710e0e659861900c6153c64d8cbd197e08bc2de8cbb070613d230cccb30a9e32ac65f8c9b04b216f40208cbb09ea1e2c5d480090005185e24484410bc2107a302c4410836178611683828b1b125c00c4521830a054a25ccd550a96353a153c54b17b1019e4f18155030a309a031c62f0bc216fc2dd858d048e047430282a70a420004006800909720d24004800f001a16ec03180668a4317842c68247023a16fc29084290afa29bc634854b0c3114862f085bf0b7614842c645f394de17ca153c5bb0b7e18bc0418653054e04546d384290c9e36aa153c2a7192516362dd85bf0c5e178402f865d0cc20004006800f0012197c214858d179a366413989b10f161cd4104822d0c62185a2c6c54f09ea1e2c39a8d2d0b1a30c412c89e3041610ea330c65f085226842be8a6f0cc210a4084465f8cbe36d2330c6610cdf36642a58d928cbf153c6ca465d8b7e020c32cc7f91b55018e21480628c9f09cc32c44b98c9e19741398b9a80c716fc30283db07a2091c08e827f0cd60d2432f84b7093212e42b9856d03fa263c05a8c1318a20454031466b8c9e2e52033cc2d00ce34a2334c4e117f1163613f8bd904e61632330c3e918b9197e1bc801907360bba32ec64f171e2e645cd81150852196230bcd191ab6307430b89e28b1b10a424484f50b1a277c3c580b70e6a213c06482088cb71cd42be465989161632329c03d18c118de0418d248c63096469045e18c620024007800d0b7e020c32b8361048e18dc32983490cb2019c2f0854b19c91966606854b1821195e67e854f19e118c62dd85bf0c62091c32accf70c9b152c67e46318c62) (ReplayFast.packedGroup 6 0x10fc1e5841e81c3045c004806701c2056412d809b13021e0c6ff84f902320ad42df8e771a35046604d89810f0637fc27c811700ce03842df825b023226043c18dff00a20cac00480670c5610ea08bc09b022e038412d8263084e04246b142638136019c2df82dd078204666958e771b41045e1968ed709f10386233826307ea002404d89810f060ce46fe86db00ce18ac19e84d9065635b46a1843f046a29e452b85f90bee035408c81170b120382131c467084e026c4c087811c0a0c1c19787831bfa1e2c21f84e104c629bc5e68423067a0ed46a48c2506ca3172233c09b13021e2c21f806708ce098c0018427078211fe2df8d9688cf096c004809b13021e2c3c187351bfa019c31583f509b20cac21d8d53079a34aa21dc33d13021e0c19c86db087e164c118826f0bf217dc06a858509aa0386070867a884f09f404d425b813610fc007826304b609f46b143c193021e0c36d843f07810d961b28a5688470fd413e8dca84b7003c04d843f08360b743c186db04b60f062c982310781096e1fa809b001e10fc131827d1b2d026e293809b0852020c18480668137108c041825b07ea351c6c5844108361e0468f8e0501350dfe1bf85f68847019c041842308ce0c22211c08307ea362a12dc0831ac2096c00780670106108c16586051a3d096e041806704b6108e21483098b7a3622165c5bf1b15096e165804101063604165803d01060fd412d87150fa6362c62d8441046a17e452b87eb0b0e0df44c48d8684b7020c3ab8e3306120df412d43f58b7e019a165c0030f16390c1be80830212107423d83791b01096e084841b083a110423d83791bd1080e165841b0f061e2c6fe873504062eea033c06719fa019c675825b00ce326a12dc25b0012003c033808319de337c11387150e660f34673825917610f361168a94867717542b742038416080c2ff42cb887a0b2c70a423b82aa055c0c081a8839f08ec0e7816a813709645858bcb0c02026c6c142b59aae2f7c12c8d2e850b103c15a425b80ce33ac1428067193610fc12d85bb050a153c19d425b99f608c412d87830f160ce439a85f90c76082219dc06719f233c4214827c856b08042da42858106019c677425b8882107c31f86390bba082211fc43d083502961f2869880cf019c65f8067050a029400780091a5a09645ec40a5814a10fc03382b5050a029421f80671ade08fc6d8827d085236d42dd8db704620b4c6348955139a0f940e9825b04820b04049423f814a019c6b7827d085236d42dd8db70562078401c823e850b019c6b780a51aaa08b4142800f044e34b438a873302c208f421d4285814a10fc0338285056b09b46cc428580ce029421f8d6f045a0b4c6348b29165a0d8413e842708460a146d883e506f60ddc23d84b7127610e426383f50a650a1621f81e1050a08fe618815d047e25aa142c0390676214438a858902c509f621f87eb10ee0cf2113c7631c660b64180898083071d643c5856a82031b7c1e040a580ce020c6c6406780ce32b42a3854f00ce0ad4245843f127627541da878b09c2358c4c38c1e80cf151c2a58067014a15f415a848b194632dc65c810104b210a465d85a3087a107c3c18dff13da2ea2080c2731362047c3c0878b0416381439a8209044a055c0aa8183030206140b58cb503a2026c52781ac80cf029413982b50916133c21f841f0f161cd427082070416151c03385bb0c15019e15a848b0afa10e4197832b065a24ec1fa854b0a9e10fc20f878b09c21e043cf87850de20524113822504e6133c0338001060211fc0808119022a0f34259877b0efa39ac74987bb0509019e15a848b0afa029421c832f065a24ec1da854b0a9e09cc21f841f0f161cd4103820b09c205241128a6f096614d41be83771a42019c3fc40a58afa0ad4245800f04fa152c0528cbb0b7632f465c843d083e05243c5822514de255462340a58a96153c13e800f0afa09cc15a848b099e10fc49d843902922cd41da832d065e089401e8039096616ec6cb8c6717ae029461744b382b212cc0b48c65031625545f8457d8b9a0ad42be857f1955182e6958da913c630ba2e6c2b5091609cc71c857d0afe168e2dd8cbc8aff09cc24584cf142e16ec6a9457d856a15f42bf8cbb085226c408f878b0416328c0ab8547196e06c45fe84e1801a13822bfc57d04e6122c21f8a17083e354468a8783085237fc08f82d904160cb419781551a96064c5e1457d84e6122c13e8cbb142e354215ac2b50a4f020c6b042b581060ad4245857d0afe149c0418b0b1b12347c214860104b226c46c1860b179515f604182b50afa020c15a848b0aff020c65884cf0b76362a2bec0831b12351c6588429045a38ac4d8452784fa020c6c444cf8462287225cc5471b090ad61398d6084c336342a78d8084a336342a58d8683d71104130408b81163972041c2b500c609446b180831ace047462b81eb1ad233ac25c8a6f0f16152c6b785bf0b7a35b430e8d6a897300340078c1f0172346a057c1ff015d09460f58063070107ae03181eb1ac62bf4128435f88ee106a0f5c2b500c60d7c67580831ace153c6b785bf0b7a35b46b5844109ea1e0c6fe833903d6350c11a8a570bf206fc33683c883d7153c6b785bd1ad610a42df8d6d08822bf430081eb1a350d7e67580831ace0bf46b2854f1ade16fc2de8d6d1ad6)) (q (ReplayFast.packedGroup 6 0x125c097850b0a32163c22782550b1a190c00a834306220dc419040158a1614642c7844f141e163409f81430dae0b94178824102820154176851d05ea16dc0298e2f03ba06e40b5819b002a012c28c82f10c4e0b94285868d154a032442a8953138224842c0852516d9032628c82f10c4e0b94285868d027a032446788e511c616042f58b82819314641788627154a0504065860b0afe210c2928b7080a72a9409e814100a60ebc429404b954a04f40a0804b01910056172850b0b1e1a3417882450a32113c55280150abe160454b844110a900565398ac9002a2a3a029caa5027a050442980cf019a2102025caa5027a05042b0404789fe0f3a00bc03914d9005617a82e503b22a940a1813d027e04542ed881110ba013446340138b1a1854009858d002a005c00580050c0a292a00bc0150b1a29ac00386051489005653680150b1e00145298aa50a32142c17882e50482113c53284410462005a00ac58d028605041aa81930065004e0098a6d154a146428582f1028604f409f82e50282163c120844f002a005c0658767008e201a00bc143027e2244023881c802b2a940a1813d027e050406787b9008e06ea009c04b002616341898421154a242c52c843314a629842cf8052802704f40a080170026005441d404b8c7e18f40258aa50882163c53d404b8b1a146428e800500960c2c326835d128a04fc0a080c7126a0544552843f154a2ba431b8b328c9b16345528143028201542208053825e16fc532404b828604f409f80531016012c4334053828604f40298047102d18f6536863d0a32142c2c7844e8c7f2b4c0058a6c8c7b050c09e813f1032011c436463981d6224231bc22d01b9032646980c91089006655286ab0de6006207ec43f10a1006608a80fd00321872318c43f166918862208b348c3f0cbc741461d822a2a143544619940a2d1230bc00b1c0118560a1813f0dae14ca305c84b0196270200bc143027a050440a8017100918160a1814106aa00b22b5c56b15e5128e72e84a28bff10fc22d45e18d821a822eec6ad02bd176e2af8b1a8b9b003c0a645c586520aca2dcc7ed0e5d16d61cb83108b47001c0b885278a4e053215bc429056d164e7078007158d163e2df812e8b1b019c581458986860c4a2c2c0051cb904be285812e8567000c159457f9096211c2f5884c8afb184c45e456b845a2d0210bc1bf042d158606680cf106d14ce28582ed0a260b94299455f85e20bb417a82e5038a2b8229ac3bb063114ce13c858c8a4f3974385451185da0bd44a744a9865e2a6200cc47b04d60062247c27900310fee1c789f10e7e0bba1c7c42d08620bba1c6c4e3089d0a5e0aa829702ad0d660b481f302d50b5618a8358853f1d2c3ca848e8447122407f41e990920b520d3c1f9053d01160b9800f065a0e3c49485110632088c3ad84a91c2205341458e83008a0d9c1fd81e9071a1ddc39281a68a230e3c2b0892889f30ce46fe8dff087a08bc50d8b4488ab10f422a44e19a6e32a226dc441044f089c06b44d588a2113c2358322849b0a0c12644c5898a0442126c24d0e850146102872f1bfe0142267c3e713f1131e2d584bf8ae215b415084b3897e199a256c3351d05121625a846909b60bba233c399062111866bc81c51a8910ee24583ec884f07146b4410f8852043a211c22102a90be61f282f887fb00dc60943f5895a01ba1e7cd910a9217121e5c03718c90e761dd839c81bb055c06e8152854b17f44e682a5078308042dc427b84f636521b2c03d18b50c060b985ec856b15146304131807a315208bc34b0a8103ee116813081f30ed41b940f7887e08b407c811701f603dc28840f9845a10fc3558b3501f2176a07ac80903be0d2c0c584e30a8211b4227408b8882022c15887331c1a03d407d82278db61e0c20f40f594f203d4158410f8f161d64087418383260552070c273091600f42c7409b87be0c9a041c5ab0a75019e033809b1935019e033809b1959019e0418227087a0c0415a80e10fca1e0c6ff87db0136019c30c8cab188e27342de818503050386070809b19650c06041822701c2026c15a8203196610f43f2826d0f060c041fe42b58106089c21e80e1013632cc136800f1945038607085bd00cd0386041822701c2060e04d843d197632d4214832d141503860708183044e17a404d8e7719550386070809b1945060e041822701c2026c0338ca3040610a40c1428f8ec21d94398827d8d662d6a101c43d040506d66ff8dfd063206d40af426386f6191c2ca40e18136019c07081838b7a32ea070c083044e10f4070809b051e32da070c0670b7a026c1e78083044e10f4007809b03061184386837d1976084c2af814f0c960382113c09b00ce04162df8cbc81c3067c2b94083810632c404dc09b19d6098c007809b00ce03841fa82270e2a1ccc13e8cfb020a066213eccf319be0f3473b8ce684c70384195809b00ce098c13e842905690cae21f830706d60db449d430790a20da459a42b58b7a342213ec33d05ba0dac678426381c2026c03385e104f906662de8cf881c3026c0418cee8137026c07084291316019a08cc32d09f210e43ad847b1c0a066204dc0e107ea026c214811900ce096e2de8db2823310fc11881190602089c21c82d90e661d8470680f98dbe03e406b4119887e08c4158811701f603dc2428e0c822f) (ReplayFast.packedGroup 6 0x118462c449d842615b2160c007093904b6160812c8af3301c60f8273186115b60bc80070299106601e861c8577106415d41878a2a061a013c509004d12a600484a8851300f414444658ea2055a0fac34503e9021e0208086804b124c012410788ca041a17ac00f05e913961f4832288231e3c1d581b100360afc2b841f7836e07e4555413583ee059a046c093011a04d420880b081ab37fc06a831a826b04d473e40d59bfa1b6c06a801d02c1111e0d189da8157138c272859a805b02ac01641ff89c613942ca412f888e032a056c7890b4902ae065846f015a02ac0ff812e856f084c15b441188220c422b5c22f19a1109e2138c56857732641178ca084f30aec0eb82788ac3019c63e455f83fa16da0c1c03917f900d61aa8acb0306064c01a4415872e3a9c2da40e9872e232407480c4880b1d5c719857483e325c42cd818301de07c410e81b8818b0c54188840703b9009e3c783ab13c606c400d834f06a60b5401380c500d10e36283838c87cf064c1aa8016878f0f6c1e882fb83ba10140788314811f023417d808e830f0d4c3c980e5015a061c018438d87c225c21bbc17102e62f3a155c3c71a51093634882ab0e3e0932153c3910195088e24981dc82770f445314139854e2f4a09bc32d056504d62038415011903461ea837681030c941c68322804704e45518081026a008c58480d30db61e0c36f876100ce2c04044c2d90652287c4c04087826e04d4111408180462c2421f8aa28047019c5808139026a2a8c2af83450682293401186c50d8e39bc36f80d301a210dc112808115be08b457d4081827204ec09a832702d205ac1da81bf010e020454180890ca22012172c3e705c90d7e220835f14f107d60fa8a028abf019c580853f864a07d60fa8322804704e409d83290686008c588816d02ee05e456f801315a1102e3ac8574810f102c0434539887a24cc18e85ef0b9224f2299c2310a4b045428ec93701ae1b8c3ea4513979a14462a48bd08587074448c82c302d513ce10e80c880a308c402844db8c26111411884f288d308d412a43d78462136a141c3270ba6137425a89af0195091623a862481c3077c565868f101211a425e84e3048a032a027c2831b4e108465b804f1a9a144c6cd80bd19ea359c2cf8da90a22349412c8bd10b7e36ac4d880e11c6231841eb81cf035630a2288cda70a26366c2cf8da90426047c288451380ce35dc0d48d250a3a106c3c587351ace084c1028295044a001c1548bd0809f019c6bb8cb70a26366c027851d886e10fc51a8d84809f32dc027822d1acd013e0278da90b7e36ac6b38519829233d2027c5131b36019c6bb8cb7084208d4220804f08361e0c6fe833902c217dc2fc816d0c2219b40df85871b4a166c2a083b506860cf46c245139ace0a0c6d38cb70842167c2578da91a4a32dc116842119ea02f40aa816d02c21c5471989b10a2316fc6d5428380ce10cc6bb412585060492285c787083500661aa8019159514261d5845883af0b7c17581d689ff28d452e834303eb138c20241f3807a045421f8a2e810f021c0fa419783e6065c17081d6803f007c0af40c382aa00c4061831289e308bc554448f8cfa26fc4b885b116f91216132819a837b0cd40de89dc880b0c44189840503b911e6383853088a708bc2be444f8a9e36d2225c1730b990fee3b18757063221dc182401f80e2007a1ebc039000a1aaa1e7c67d0b2d0ebe1a28322858f0b1c344438f8ada28f42b843519c4a28041338a3114690afe100853712b10a861a88312853b0ba414e426988f209a431240db9a3e36140d18c22813314e404c80da853b0bac14e82a102ae065a009c16702d205540a982bf00250dc62d585948643232452a80cf0b690c2e1cc80ec85ef00e427842f5801200345c942f188920c9a177c27317b10bb60ee831285cb0f5c06542db89220de2168cd670426369a158ccdf052f301c0d18cf48513295c08a8e70850308b412ac1631cca035a127c43d0e5e1ccc6ff8e330c3106260c3818901910916202823b869a0c42115c469089507963fc86590a923662012c24b0922032a009c01300490776009838e83b3004c1fd41bb802612120d6c013052d06ae009823a8353004c30041518026093a0a1c01305a104ce00981328283004c543413f802606a209ec013035904be00989d281e7004c4cf40f1802603ca076c01301e1033e00982f68197004c17740c980260a0205bc00905b501563e987ad0c2601542bc8e810a5605b41948169064a089421b893680ab184c3e987ad0b0617d421b8225064a05a4194869e80a70e5c18a404f83ca295a026ca790a12295a00cc0b70511005e0a983110ad214fa00ac1ab0402054a009cac50a660064552858d027e050c36b8017002604f400a843f10a20ed40464015802a2c2a00cc58f0a32142c00a84530a66163409f81430dae005c029804d00322a9400982b11665006655281150b1a04fc0a186d70026111400c885105660b4c1da822b119204f40a18819028220f417682f501da06e4465404d954a014c08a858d027e050c29986d7002e163c28c850b002a114c009813d16be29ec00c843f05a620640278097009a23f453288cb0a2225142b54053954a163409f81430a661b5c00b858f002a004c5458a97088a012e001845a802f005c562401585da0b94247850b0a26))) (q (q (ReplayFast.packedGroup 6 0x19c21b8c591afa19dc65742db87be141418142899af231642f18d7482f70f1c52e40db8066036c00580070cf207d45ca40db80660474032824701b6397438a85bd03ee16fc1388b9d02f6315a138c2710b8e168c1098d6884e32f4c5eb8383178d088e5e48d790b8e31620fbcbd518ca171c6d640db806607dc08e824700ca05cc2df80da83ef0474032824703ee36741118d75012215146cd422380061d643558e310aea08562de8d9e83ef20241da80e103be16f408e80650d5638c472e8715048e16fc0ac81f708c235f462c8289195d07de21b899118ca36cc6d68e27046a32ea06dce5d0e2a058406d862718ad036e0b985e31cba36bc6b480d18e2a385a032c039007a2fe2019c0db000e002c007803318462f2c2de80650cf603061cc80a781a209c2032c8331ae100ce06d80071796036c0078215044635c41cc837905b6124c1a7830f0066029c0ee403387320c3c36b8065018207dc0194223864235c210ac69501b505ee10985a281b7036c6c18d6102e616fc2de8d8b09ce36220a7c989075a088c1a940db8b7e036c2de814f1b1208546b08d8502f635c42d88384842b0d9410a8d71019f0e642218379019e0c4210ac003021d053e2de815d073e124c32186190ae6067c6c48d61042626b40a7822f0e1a043c6eb40db8b7e1a2410a80db0d19088e1c882228d1b1a3c2de8d891ac2084c7004215842a361c2d583e504c508562de8d8707fe0df41cb8d711ac23624214868d04290ffe2d5838f07fd1a3639a8a6f04a63222344c6890d1e1a3434846958016308a349c3291bf11a460748d708d1f00e4611468d8006043c184468b80ce35c2344c5451b09178e01e85e28cf7374c6dc8dd5095e332a2e3c00702e2171a33cc00f0016308233bc23505a508563ac82148ceb05c470b4657837e245a23cc03b180d007667881030b7e007432b42c1887a2cd200ec64f058211e400e8cfa8cd733dc2a28cf4803b16f466f801d19d633e4679837f193500762de801919de33ac67c8bb1003a326a23cccfb0b7a337c32781f509fe14fc1948478893b184c0bc853088f333ac67c8bb119e6184c24e817908f10a4672e82908bfb084c0038a5b05210f0627285fd078227320c5c3b50652124208bc18b022d19a61d58314858333c416085bf02050b0667382c10cad198619486b68beb0c4c0418257085a2a72160ccfb19be0b042de8cf302e633e42738cea858333ec3278cdf19e219642de84ff05822b2c28484210bea08bc33082131392043421e8c9c8cc33414607843d001600ec28545f595960d542a68d01085a065612b819501050b061608bb71766094c117872f1bfa0ce42a685f4858313fc0b882c109ce34143308667887a18fa160cd0317620b0467546619a062edc6078171000e00ec3568e168583084c16045f5976a058c0b081bf02da0f24042866d0c2217d232ec4290cb705f4721836d128119662a48cf48ca70da473d46518e6a094a327c06719d90c761e4831d0d31193609e893102ad130e26181568c7f0eac50640298442399c35b8029098518f634283c88c6f10fc11689c8851f0d5435b4203851e080a2a0c43d066a249c50844c38866130c18a42038406127e5108b448393145c4ca8df8803b001c1098231088a29fc02882a30e5e00740e44269800e127a018c03104d21502248c08306e218443f3435389261244189834f86a60d3a31ace2102c1189e1178c668c3b12e46c6460b845a396c0b045a58842042218ec4e90c1501362208dff0db637f418e83b50099147e0d8851e881306741708e8487ab0dcc1e985a487a3102446442f187aa0bc21d7c311062a09640d4847106b90c7e1d78a0307b60f4418f81dd061d16ce50c88c90b65156e6b0855b19dd17860fc899687470e8c188457b8af61782224cac1019504be224812e869f0d3c06542a7872a0a9a07cc47b01f106ee029813b0376295230cc397018a25aa30bc3a1069e0c4214fc4a1053d18561a286b688cf1104233460b8c1225da1e0c5370781181631a89b50bc1180600488c112b917de6bf8e8719d917be19c87a50c26160c295866d0b3a16522f5c5eb001600145df45eb982a001c5cb45e182ee14ba2cccead037207f42cc4061819201840d5417f82fe060406445db82fe06040d5821f01910fe61fc834309c902263af87850111174e21e87da8b9b010401f8bf48a531e0c294899c8b6f26442b2c591126d131601f8e5c894700fc1dd8e82837b01140de44698a9e3092233c11508d10f8e21e845a85ff07142b2871105fd095608a843f01ad079e1dd861e80f3068c615405d80ba1f3203bc39f131101d60f3849c80e701cc12a80d712361b7c03b86aa80e701cc3b2831d00f201d425140738d66000c0398162814316f42198315018e179c05083ab09890dd608a835e84e338f4233844304e211c4178c3e3019503c6132832305e203c40658ea106e9149622085248b630e644c445a587c2032a095c4ed0255163e2f080208ab3001c5e342658682156212ec26504b91636370857e8b0f11043f2437f8c261104118837f14fd0c9e01c832689cf08bc2734581822a0f5a2bfc4410462035a162c129058a05aa2bec54d1af115b62b68a5b0e15139e70d8a24858308bc16043278346185a047c32709ce023a261c4c3018d0a162a082850a75048e0bb812288c3) (ReplayFast.packedGroup 6 0x1c007831702b2056c6b9816f0b7a16fc0be8115087e08b42288243050223740df812a82fb335c66c824f04a505be6c983c505fe32ca0adcdbb17ba331456585bf022a10841af8dca806305bc2518329077600f4001876f0eca39743998067091215342e9854906de0df40be85bf0842056a00fc02f0062019c00f8223046e001c5d08c7b01c231b2111c0670082088c0b88e5d0e2a0d9427f8c6b1c2e16fc64143658082397438a8c6d1c2e16fc644422380ce088c11bc4ff18b1088e5d0857518f5007e0178031046e001c00f84ff0445007e02080070d4a1b0c001876f14b61c540b880671ae21224084842106260c54194837d003e0dba11bc02f0062019c1b2838309fe08da1c1c365001614242d18489070616fc5f585811759168e2448ccb0b7e04541eb8dd68a132f6c6dc8c330a1215246e0436586ca13fc2d181df1791168e21b826c86cb35c41b281088aeb1694565403180ce00c463e84ff190900c6033803d006205c452d87150aea13fc6df8e170b7e37a22bacdbb0b7e385c6ee40318062154627f8d808063019c5f18dd11b760d2c2de85bf1bb63774018816d09cd149e3d589368a47334c2318de68a3b32cc0e38d9489f7111411a851c897b10f40a387e4893f12bc37c86611919126e0078c5881c303841c1c5bf0705123e280870f1c25119e284854919b9102e1dd893a870712240058acb084210742a48147187a14246f641478f161cd43c18dfd1c2e051c5dd42378b7a16fc003800f046e2f2424481df086e107c6bd8d7d0ca21e2a1b2c42115962f2a1a4c00f1ae50c362a48d768577010410984f50b46320c5658ba685630c346be415b861a378435285bd061a37946de8de3042628942d5852702b606d20b7c62b0046358c23f810b0fa61ccc38a803d087a0b04240816e844716fc2de803d0d5638c472e87330e2a0ac43f2843703be0aec11181711c2e35f427a8db2857735ac27a8d5e856300f472e8733049b358c6cb82531b2906666e18def0cea2fa20b7c22f0706385c70a8bbb0bf205bc1264137801a04da0bdc0050959029e0028097066a05dc019c9850d4100be01781990732029c01780cf033100be0178cdf005e301c0178033033205ec15882bb19d6326c0fb8cf285772b2c22c84bd085a0bc4153849306f50ac6005819901d200bc2df815919d60ac45d882bb02e217b20e2c22f0a710666017864e82f700bc019811d19dd0536116843f122d00ce0178c07029a00bc62780370016000c22d843d006505360178199038a33bc0a6800b000e2fec5c8817b0c2a302c2578c0e838b00bc6754199805e33b40178cef180e00bc627800f006e000c3c5840b033105366278cef180e2124123871519ee0e0c019c5bf19f500be0198365029a00bc651822d087e116c37186b30e6a035c0b184fb022606fc291893a806700cc0a6c349038a0d94017814d1945111e0338d1c84e321dc74141c586ca09c4067802f088e0ddc01784671826314468f8005038a045417f8bbd05020ed41a28aee88cf00bc6514447805e0ddc01783751cba1c54628838307ff16fc695427180ce09c21bbcd1f048e349a1bac039007a2fda1b2c02f1a350d4e19783fa806704740194349805e3142138c02f1a39043e2de82aa8067347c017c02f006609c41a4810f00ce0304657434981ee08b421f845b0d660c0e39a8161028e0812087c02f019e00cc6578c47001e29bc1f1810f197a16ec65d4271805e08e41cc844306f2124c062423980ce357a11bc00f1abd00be1388237005e00cc60f8303184e05cc24d8c2f01d230a411c830f8a8a30aa181c5bf185e0f8c24d822f0e6a05c45128b95051e30b216dca55119211ec1da8e52851308bc50342718066002c01c800307c616fc6b680f7197908e64c483e5091d08de11b8067184108de0198067001600e400183e30b7e334407b8dbc83ef10fc11c846283431d8c7198056829b10fc08a8236805f00bc0a6806518ae2fe462f800b02e6149c10985f2829b00cc017814d183e309c0b9849b0b7e30ba0a6c00b10921c540fb8e230e1605cc0a68249029606840f681c3038226942f180650006008c31583610b7e0f8c59285510d6107de032800b000616fc1f18da0839316fc6be40f980061e2c1cb85b5062a0ca42108e8301a303e420e4057893e08fa017c067005e019462c8c5717f2002c2df8e5d18ce1c54399822f1c2e28940b88c65051e2e72017c03300ce072401785bf00ca015c60f8b95185e05c452d80d080af00cc03381c9005e16fc032800b10921c2c38a87330b7a015c0fb82711ace111c5e34271844605c42238e171b51088e5eb825317a907de1cb83fe80af09c40fb402f8b7e019422c8acb06aa0df41cb8421005e30bc1ba8bfc805f002c42480030d521c2c3c586c9047e36a40d189a5005e015a0e4cd5f0cf2308442481438e6616fc2de8d7d04a635ea06dc00b17f100ce019811d0066036c0a181c90002003c1448247061e088a144c24702b20d2416d814108c231646be8467195d072601980db0286091c08e830303920a24187c399068210b418741c9860600cc1b28377023a091c1a98c5f173a0cdc2de8c6503920e162df8c6686a700f42de835286cb047412381f500ce0a22181c033023a036c0a18247019e0c0c0338c59007a088a1a9c003021e07da181c1df0692)) (q (ReplayFast.packedGroup 6 0x35ec2f78d7c81ef007c1f885a700c603dc1b343f180c615f200fc067003e357a1a5c5491acd007e031801f06960fc42df836687e335142448d7d04fa1e2c20f8441195d09f639a827c8697096400fc01f051e018c1b3801f8b7e007a07ac54d1a4d007e25580f503be20241a580810a2a138c1f8846d0106019c2a48d33003e3562255c0670b7a357c6578489095612f469a8d3118a6110429944bd9aea0dfc6be44ab990216046f2449f8a9a353a07bc0f71a89124601d8c20891f11a4618448d8c022aa214fc29f1b1d120e17f8d20871f0e3c497856e88ff15dc2a6866e88f300dc6034477806e306a233c0050705118e0188d9888130d64204816887470cfc1d144018802102a22eccd1001e32a220cc3ed0019102e5e480071a390f6651483d888072f7c0028c36801b2e540068bc887eb00241f6c00518410f665668d1687870454139848d09550e0e480823d0bbd0dae2d58350834f05540d38156843308640aa43678a9e35fa1b2c54d0a9e36c21afc5490a9e3502181c22f19510bfe2a78d2c85eb00fc62c42d389e6055a15dc54f1aa90ac611882d2853f153c6d1428f8a9e35ba053c037014d0a1e35b85f485030e5c25f426d8cf2135a133c04108f100a60148422849b0e5c2b9422980761732111c2f50bd500c60a280308133099c04c41c792d2166c055867d09a907060178d2082df05dc0f54147805e00c469041438b221f9207bc0311a3903861ec8a628117122421f8235091e1f942948438809b346c018c0f70382071c045843f006205cc0a1403181ee070404580e1006200bc00e804d02dd022e017801d0382071c07b80e100621224045862b02de12bc23187150a9a08a2045c4410116051c20f41c799d6071c0e080f704da00c20e3c1c101ee00c401781c7003a05cc126804100ce15346b085bf1b9e088c27283e914b60ca4129c7150f5a1812126c4411c261c3c3f241c781c235920e0c1c702e6070465642299c66107c21b830912d2172a0e3c0e1196903de129802f0c5603dc65984af0b51050e0a1846282df16fc6d041438c16194c38a40f781c200bc6c740e1828603dc070824d045200bc00e8489097a041428084390f160ca439a86b7038e070a0a1c0f701c20934114802f003a003c25e81c881ef038412682290656326c02080f709120b0408240e1805e00740188229049a050c27f80e10b7a05ba0a1c0670286001c2be8d710c062f220a1c067008239740a1427580ce32ba026c04d0f061402126c229006209346568ceb04db122406b88b9009a1e0a126c23909fe3582114c02f08fe08a4017823709fe17a46c0824f049908a613a802f04a609b4114823684eb00bc147823684db019c2a88d7284a700bc6b1423780ce35ca114cbcd196605c4116843f01aa1be439783290d6e14720e1c5bf1b6506661b58367080505f601c8c2481c3001c0708bca82df0104084826d1cba108421b87150e662b2c51a82cb0bd2094c0cc415b887a10fc6684031805e00c400e412b876e0f0c22e829e81ff0db41b58e5280e708b403940d78b7e35b2043c3a7019501ce21f80728063007c0178031010e03fc0ad816f097a035c0be812b08c505f62df8c4a82df056c07f8489081612f4082415b81fe01040ad817d04da10f406b415b89460ca41dd804100061dbc3b28067091204242e9836f08420df42df82b081ff03fc6388173188e16fc2478c7882571c54719850081ff0eec244840b1ca6056a06bc5bf1921021e06b8087000e003c017801f006204ac07f8c4708c612bc38a8e330fca11042df85bd192d03fe6438c7f03ea2e9206bc087005e007c01880d7000e003c020848902de05cc0e0822d022a118c25787150e261b8437a8e330e62294407f841d040a08341fa41c18b7e16f465e84e7197505be2448007001e32d408a83d70b7e2fbc6ef81f51bd5035e0438007001e035c0b981c1022a05bc0e185bf04472f840fa8dbc838716fc6e241c1998633040fa8baa81af00bc00f8031198e045406b844114f211dc3f24087805e007c018808718ae010462f817d82e62404623412b98da31ac0fa8b9e810f00bc00f8031010e131438a812b02e6118c70b81048257131439985bf196a022c0e385bd1bed021e00f802f0062010435486f1098a1eb438a862b0912021c656862108320fb414380d702e607b471181c3038208a413a873d0a5a1d0a06bc01f0b7e3732018c12b0062035c2b08c8b18de05cc624822d087e127a06bc17d001e35cc111822d022a10fc06b86df0e26388c6c7422399aa05cc2df8cd9028e385c5c4805682fb371c66285bf02e604540be412b8062003c003812b044632142b08c8b1746185462484af1919088e00780070446045411b85bf0b7a0a0423184af0e2a16346f9428197da07d46ec42378a4616fc38a858d1bd1088e66a85bf02e633642de84e719ad05f66e5816f8906384a095cdbf1b7607d45ee40319ac6317401e8e5d0e6616f428e401f805e007c018812b02fa05bc623822d0a021e0c3c58dfd060505be0b78489087a394c2a687e5076a1e0c6ff833906360ca463a84910a9231ca0bec12b00620104001878b09120b040b78109084216f42df82bb192d05be2df8c7882573174018c03102560eec003800b001e12242058e5302de16fc5d78467180505be2df8cd082b716fc664412b8062) (ReplayFast.packedGroup 6 0x10c423d83d482a3025c01940bb817607ea05fc40902d5016e05f8d61017e08e405f84ff02a207d468d8c571aca358c5e38ceb00b6262a0bcc40500a9016e0bc803f000e12240848e5d0ada2cd42e487ad00b502fe05f8d1f088e05446288d2119be328c244811507ae0ffa05fc0bf0d16316c12e8d81196233bc08a848907ae0b2a12ecc5b019e308c00585bf1b1633bc1588cb0817f018c12e8c5900c616f42df8d7b1afa09ec657840b06fe02fc6ba427b80c633b403185bf1afa0ac4657425d82b213fc0fa815104f60bc412e8c5c85e318ac2df80870b52363c6cb85fd06fe00f464f4151827605441ed82fa85631104158427b84f62f3214ac00b179a36546c780970d6e05e41f8427b82b209762df8074844f003c0058bfe83c3003c0058c3a828732bc6be83931ae9026e3168cb8811309746b4407983c2089a027c09b0b7e01e4044809b009e0d140a185bd023a09ec6b14089813616fc0448079009e0d140a1c0870701022604d85bf00f2026c027811d003e16f46cb8d731ac62f346ca800704260a543d784ff0a7e363c194849c80f301e4027834501e901e6027811d1a41013e04d804f00f235844aa82250b7e024c0e98d631ada33ac0448cac80f3026c02785bf0b7a2554112809300f2347c6c08d891b1633bc5128733196238cc2c34079813616fc2de8955044a024c0e9806705e2007403c8143197a36cc22f8500828710f40a187e50cda1e0c3c5859b1bfe1cd41da8357144a32ea03ccd7300f232ca178cd211a56337c65180898912050c4f2893a809f013c2158089049f0e046b1408980ce03a46af404f864a013c04480eb9b0e15346c0408980ce0224060cd790a9a35ca044c09b008e16fc317843f0c7e16f403c854d0656002c61540799b2e36541278a7e809f019c0278d7101d20e2a027c09b0b7e0c94033804f1afa10f413a845b0b7a1cd453f8d7a80b3019c1f7404f813616fc19280e9018219ac21a843f0112116c50686c90e6a0df402785451b5e30ac03c8e0d07f2002c01c80eb00b1013e0608c29001603046d4804f185210f418980390b890bbe21e850b14420aca0a1c43d028617e2138c49305e10936126855f1c5d05961878c28825b394c6be4113865e09c425440f197a215145e940e187561af204dc113068a062408e8112811b03841ef809b011a0c8c078846b1671044e096826106ea059409682a9003a25541128113029210fc306411392aa08940e98d99091232fc21f83bd03be38b4005800702260bbc36c857886eb04b40c441659a3e04b40b2801c825b024c033812d06cb35e40bec54b1afd04b6060809300ce04b40be826d184233b46b8848b007218c4657417d812604b4074854b044d04b60338d7f1b6203a40f0409383a625541f2809309da04b2020c04102f90aa61478d6284bb152c6b7418986ca19ba015c189005505961928d2d1a36255411281651945089e6d285471b61077e21f8226822f04f42b8408d87be07d40a0808c817f045c0ef85bd017e0aa2015c02b04ba032209ac1350402263a181c22d06050a0e0dd8a550506014a17bc37505ee30121fcc3e30dc615fa1eec231094901fe01b807e864b111c1928d2680ff001404b807f0d490c9619283598a9a3482192cd2701d20c92178c2f106f5028600280a0864b151469242f582ee1502170c78b00ad0a8e2a38d2484b734b42a58d26842b0cbc00483fa8207045427d40d98af62aa2050c3350565021e03a80310a9e36dc2a78031010e001c0b88e170e2a39740208102810f00c425e407580ea354c043807505ea153c2a680a11b6e096c1518c6681430fe46d7408780ea0d840408bd680eb0bd427f808700ea0aea043c075010e170c2e0408780ea0bd41b0808705320fe41b24087810e001c01f84c50f5a1ccc385807505ea0d840f2828d0416170406c853f0652028206cc54f08d90286219800702f214c42c7861101b2179c33280a080eb0d84237821500ea0bd427f8213010e15b46a5421580ea16f46a8419d8ac6353203ac2f509fe021c17a8075033a153410a82a3807e17f210acc5f07f236720cec21500eb021c0038361010205e41ee821300ea0a54151826b0f161ebc3e482251bf2173c0b4816b06b20ca4325819d064a0c8c1708437145a134a1eec36108de021c1ee82f487e30ca401943dd82f2001c1b0854d0b7a36b41fc8ac10a7e12ac19484c500661eb404b852f185a167426781d8810f0d8404083d907ba0bd42a68361010214445e18bd309fe0fc4560853f179e084c309832906820a543d787c90a5617442ce8421099e021c18a43dd87ba0bd225ec36101022f621eec4ff00160d840408511179e2e545d883ab07e2122418a821308421f1a17ac06305e90f662a78bd885eb0bd4018836685eb0bd415d83dd06c2020417a83d90b7a19746a843dd9a8a0bd603184bd0afa15241b38d7709aa0f7417a85fc89ab16f46bd44bd86c202045e444ab8be60a62237c041003911b66cf85bd1b450fc62a78bd50b7a2f621a2c3dd0781007e0fa8081003e019c67f408183ea0202016c345140600b4191408180c6007c676402d89c6020428a846f0a1a00b200fc1f5003d08f60f4823d140d071e0318d7281ef0fa40e3401f80ce35cc0fa80671abe007c07b83f107d213944b48329086e018c3f28783016a0d9c6ba85bd0b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x78600c8d8f1b2e36541bf8cb2828713f46cb4133984a1534615406f8b7e019402b800b003201ba093c3bb122902ce032800f005a02cc0a180cf005a015c03280b302660c5c00c800b01ca16ec30b85b5082a0e5c16a8421186230b40938c06826702cc032800f005a04cc0a1c143038605744b5847b076a24ec65741c39aee151c6bf41438016003c0f08c0904e607cc113413381660194067800b01ca0e5c09a40e59852151c61840b38b7e019402b802d038602cc007826d01ca05744b5847b076a394c49d845c81cb00942de824b01ca0b3c0a14025804a0de41bd83e10265050e16182af12de098c1da81431af502ce016805700ca070c007826d062e0fbc0ae896b092602cc1f941c380ae0064032800b019e01be2de8bfd185e309c1bf8c2c80cb019c0328c5900ce01bc0328d5e80df01bc032802d00ce070c72e870b0e660a4c6b980030eca174c6be85bb1af5083621f843d19b1070e01f8d72830f019c068c30d1ae501be016806500de019c72e870b0e660a4c001845b087e056c2dd8cce80df00f4327406580de019462b406f80ca00b403782c101a2000c13f80d781ae0aa2068c057003200b418b806f082a185c1cb85b505aa0ca4160842100063a0c3c580d080df019403781678696358a037c065005a033c15a8003051e16fc13f8d6c80cb00b4032806f06c200741de8c4680df019401684c50e1600fc001873305260eec3b28e4906c2128c19486b70386197a032c06f00ca042e0678c5c80cb01bc62e8c4f00ca00b472e823f0e161ccc1498c6481c70194627406f80de00b407182c11cba1ccc38583ab062a108419082dd05261af466b40e380de033c00e810b01c503e66cb85bb1b29038e3858733052636542de81e480df00b402b80e301f20b04001878b1cba1ccc385818704fe052c00e829305fa0044146820d00de33642dd8cd682970e5c18a842104b903e601680e3058203e4001827f1b2e16fc33740e3858a015c0168019056a39743858733051a083414982c305960a5c0a5816d02d2059c0e584d101c609042dd8cf885973974399870b0526000c17e801100de0b2c2dd827f19790b2e72e87330e160a4c65d42c580ae00b415a8e5d00061c2c39982c50cd60a34106829305fa00440378cb8858b1d941e2854506ae32da160c03d0642007215ac06508f10a461d584c70629012e21f804a851f35bc2a38d6684ff1d94170418b887a39240c58b4484f700dc61241099b6e151c6d440bf9862152c615405f988616fc622405780be156402f8ceb00be315c02f80bf00ae358c2de828e80af00f4016805f178e35ac02b827b1abd015e02f80bf005a358c02b85bf051d015e01e8a6f0eca1e2c02b876f1b960eec244810914660dba13dc32f0283390428b40bf80be00b4537803d07c635b42df8d6f091618c4656405f80be001c0a080bf1739050602f8007176102fe02f802d017e001c5e683bb179a12247298bd70b7e0f6205fc0070016003c20580cf1729017e02f8c4f00be00b405f8c5d05ae1aac7188c5d0a02311a05fc0bf00be00b40a0823f8b7a31a42a38c6105b616ec63341e7856a318a05fc02d00be2e7463280bf0283019c62c40bf842602fc6348273023e164c2108e3d00c902fe10980bf18c20c9c0678bf8817f0b6c1c2405f828200b405f801d00ce00f42de81e70a9e017c6bf41e79b32105c6594141805a02fc00e814114de1d643c5803d03ce13d428b832f1799079e6ca81e717a9050601680bf003a042c399870b0282042c399870b052600f402f8d9482830a4c6bd40bf828202fc3274141805a02fc0a0827b00ce170c0118a6f0f161d94582823f0b7635f213dc03d0bfa019c6bd4141817e034e0338bc8817f00b405f814101a610cc71e831506fa0e5c14b8943180d0506537876502821adc21983291c7a0c541be8397168a16ec6d48557185d0506537878b0eca0bf4011814104262c8411f8db30b7e36d420b8cba847f00f41608e49168a08fc23e8481076e0ccc7474141807a0a42069ccf90bfa033c23c40bf976202fc2e1803d05fa0a441068ba900df00f435586df022a18c403782dc817f042c399870b05262f52037c43f08fa01bc069407586c63a0a02fc3bb14de1dbc084848908420dbc1d284a2805b017c0168d1e80b70c740b5402d80be346c02f802d04f601d2016c02d00be0504223402d80be016c05f801f00ea3144016826d19be179466f843b194502fe02f8075017e091c13dc54f1a4102fe02f844700b6017c17b8bbd09fe02fc1128cdf0bca08243998e5d02a30014609407580be016c696405f80ea017c6b041358d7a170202fc07518b601d409a805b02a23604243805f0ab6007413f8cb1007e0f0c08a8225058a23c20a8c07500b6363209ac0750d16016c03a8d8d0a8e0c846c2407580b601d41548247011100b6016813b140604bc1ca831e80eb016c03a829900c6091c6318c5909fe091c09a827b056901d60a8807500b60a56031817d9afe153c6b9415180ea091c02d815100c605f20a8c0631af102ee01b8150810311042fc407589fe0b2c040805b02b20bc417d80bb00ea00fc2fe85bb0cbd02ee17d8d9108fe364c5608295184a0eac05d8314852b00dc2fe829485f70f645e642f18596016c30d42cb89fe016c123813500f209ee1cb80531c5e176425f425d883a) (ReplayFast.packedGroup 6 0xa7c247807b02e6002c117845503d2098414c801f0e7e25a417d80cb03fe167406c40658086023432f829f055212bc314404380ba03a4046804308661adc2dd858915960ca4032404380ba05640c48151031603f402185c107d61a141b84065855201ec130811505f5010e0a8818b01fa16ac032843301c22b2c02184e90792075c0cb80850baa06cc2b740438b561a6c34c8043032e04d2032c5ab0522170431e81d703660e3a02ec05d028a0194097405d811a01740f281931b0a068c6cd8d6703ee32da0d1c05d032636140468d6703462f441aa8acb0d6e108465b82d10c6d068e6b381a31b5216ec1688269196d068e0b88cb71c261acc13f4193832602340dd8547051e03946d1800b03460c04116806e83770c2c0f24193811a07940c9830b03760d5456586b7084207044c08547051e1e2c1d98db48383151c65f41bb83761adc2dd83290a8e0a3c5ec81151b6d06ee2a3828f01ca36d4109832719f9064e02e85471b1904560b8845480bb01740f240c5827a0754343859b0b2e0fac2b480c4813303a4130812d013204520bdc33502f6072c1da8252822b0f9c509818905f6123c2d580050b82193434d8687076a0f2408a81d501a905461d0823a81331adc21180990dfd04be0778d851b56359c65b822d087e1462085c10b06220c541a681dc8253001417740ef81de04a41cb86bd02a104a602e80ef82b213fc0f2818b142603bc00f812b025204ba020c04104ce33c2097c01f055211a417d80d508ce18a2077ca130316056400f812b01de04a60c48969158204bc2e040ef986235bc65f80d508ce2f6206ac22904f63172061c00504790236032848301d23492032c0ef0382186c03281930a8e154c0468d6f00f206ec1d68989025212da032c61b018613fc2a385531ade363403c806f17b208b421f806501aa1e0a0c9c5530235030e0c983550185072e01d85848383154c06b41bb9b6e080c6c641919ada2f1c6b582f51ac104ae7338423032207e424240ef80d6036c077812a836f06d4188831508620d3a0dac39507220d3c176412b8a8e15240118d8d165a35bc65f822d02561c5439983cc81df15242a9854701dd06966b182471ad103be6cc805d848e01e201ac45901de017401a40e3834a038a05dc0050175065e00c8196835b04b40d640a981520062043c145010d069601e847883230884261414b86c2007a096c1910431013e0278018813311d404c40db98a2036c0968d1f034a052c693802f06b1069612d814b829616f41238482829704b468f814b005e34840d2814b005e3474155801f177a002432d41a5829607042a68d27029600bc0da81a5005e304c691801f1a3616fc5de8d2b01be37f427841b58a92052c0178d251a52007c68d85bf0f1e2ef41b58d2b0652114c69141a58b1210c455083430b7e0a1c1a885af0761052e696854f0295062e1d384310629052e690814b048e096a0a8c24700a606ec1408a350b66007417584b28297347c096c0191a2a04b40a585bd05fd04d619d8084825b006468a8d1b02960eec09a85bf0259052e0e0812c826b34a40e28d2a825710fc3b186e11c660d5c16c8255083604ac20f412d825a111a089c009022504b624180d7072e283421f8ca282531a141c6411f970a021208ac6a50b563a0c19481b5010606fc2fd83c882170e441ca80fd83ba0a8406540db80323452059c0ff0c420da407e40958eca1f540c5407b8aba365a037ccbf0a8e32da02dc037185d015e6d485451b5d00b62648d9a803b38bc1e8824c8033007468d801d00323142015c4450b72383200cc01d088e00b400e80191a5a337c651827303e5006602d8019005a00742de802b0b7e03a402b83bb1a5634a469183931945015e69d8d391a7a32942cf8a2109b500ae00e802b009301bc690402b80b60064016801d064a16fc0678057058604a406d8ca319be0c9415781cb037e0c5c22881b7022a02cc36e8e6f00f6025401582e904820b9c60b8d370092232a06dc6a50db6328c66f80b387ba34aa037c5491a49016e00e806f090601bc02d801d064a0e64125844306f201fe0fd83e1134501be016805b019e007403783ab0b7e0c5427e84211a7a32a41dd833c80df007402d80cf1a4200b41dd80cf0b7e08fa032c41f083611ec21080b306f1016e02d801d02a200745de405b80de019401683bb007e0074192835f0a9e30645e0807f095a34fc0df805a80df00740328d21003a0ff400e83250d5638c403780d7854634b2059c2a106f60f841534065805a007402b806480df10540a5406585de0ffa02bc3fd003b0074032849b00ae0074016806f034a0d8416683ab0b7e13f4633406f803a036c0324057803a019408580da803b0194007801d1abe00b402b83bb003a0d84675891501ad015e00e80650016307c0678d62803b02cc0328057003a003c1b38348803b015c0598065005a007403781e50c7e10fc1a3406f8a9e002c618401d80ae02cc032800b005a309403781e50b760eac31f8d95062a10fc109842119b6047c00e406f80ca002c61281e5075604d202bc5bf005a0194059805700de003c1dd812d09120072037c06501660d2402bc0b300ae00b403785bd044e0eac3c78315065210840f085350ec238c42c5801c83c316fc0f04227805a02cc2de85bf044e0eec11fc5491b52245400e422780ae)) (q (ReplayFast.packedGroup 6 0x16ac0268699079e0ed40e28d7c809b04b40ea81cd008704f4169401d802a010c2df801c8087005462c8d7b1ae60eec0e28d7d0cfa03441e481bf029a32ba00dc01b007f00543454027802a00760ad845b0d661cd413e83cd19a1006e00a85bf00ce35f46bc8d7b045e09f429c83b907c635ca00ac0150036009a00ac0430036005401880db19be051c2df80f512d203dc21b81bf0fca1e0c6fe830302c5005600d8015008600c468f401b807e006c021801d048e0f1c029842a807f006c02185bd003a007c01f85bf1ad62f1c6b28d6d02de32b201fc4ff003b006c00a8d60803700fc021801d023a007c27f809902b201341d1801b03b1013601f801d09fe010c08e801f0082022c02683e9158203dc058808e809b04cc053854d1b3a01345e940a7979a01346c7408b807e007408e8041003e0264062401d808600fc00e81f5078e014c123830b01c6022c11780a680a704ec029839703ba124c1b940a782ca079c06180f081170074185803f011602641238daf014e024402b40a7985e319c6d08bd701be37f4091401d8086026401f808b003e029c1d181d902b2006e00d83a3003a08bc06e80470982133a00ec01d1b2d029e06a803f0086007c04580990b7a031411780a7045e09f43ea80c717aa150c5d440c789e205dc38a8e5d000a2ff40f58c2c814f317c5e780c3184d022e27f803e809b13c400286ac807f026401f80430b7a00546c5822f1b12360c13e87d5126e1104658403f809a03a40268015008600fc05380ea807f01341f38099002a362c6c08c5b179608bc01f80dd0362030c611404d8132010c00a804d0216140c02e8035019e362c62d8bcb1846038c11780c2809b0054014cd850a923602013c04d0085005600a802901d202640138d63018e35946b68cad011633aa063c043014e093a014c099008616f40138015062e00a4076839500ba042c0da811480bb1414138402982ce009e04c8029008600c4013831700ba199c270863e80bb0174021402780520c2c01480270cd20eac0d8812113c500a602185bd005103166178cbd08ce2f5a014c043006200a41928015013201740538d291a5608bc21e81a10fa624dc69140a78316054407e867f07d60dc202ec02f009300c40244029805203a40218099040633ec6178cbd00720e0c062800501b22f5a014c099018e009c0c5820319f61224014822d197900a667d831702b203740d7811108a2090c65e843f142e18e40ef40278132038200ec5491b510056021803101b6005418b801d004e00a4185816680530054021803101b600742df8317004e0c2c070401d803a315c04c8015019e00746b18ceb024e35b200ec0430062036c00a801d0b7e056418580e100370eac0d8801b12c215c4100819a803b010c00a80cf0062036c04c801d01c20eac28f401d8822031200ac0430052017401880db02b2007406c81db0b7e005200ec01d0086017401880db062e056409585bf0229007602180290062036c04c805d02b2029c06c81db002b03140db8493031e0e5c00e83730cc6191432084eb04860b2408b8015019103660db84930a0a141c28183e10cfe0f541cb81f0817b0e5c1ea40a7808600c406d8099017a010c01880db00ba0264073402980ba010c01880db01de16fc05380291aca35ac6758d6d18ae040c65640a7808600c406d80ef0b7e0364114805d02b204ac09780a718ee2e7c17a8c78814f029c2e9843d0ec238c43f28bb305ea340a053cc39014e2f82097cdcd08060bba08ac1911ac9036602e80430062036c6788dc718de03640148dc90b7e372c0818cc481df010c01880db01de026405e80430062036c1018cfb073a32f2077c0430062036c04c80c681cf080c5eb8c2f014e368206ccdc717ba30d40538c6e814705b405d408d97ba30d40948dca80bb0264051834d06520234021803101b600d409680d90b7a091402e81671ada315c5e38c1f19d602540028a6e80bb010c01880db017a031c29a87650d6603840c5808501fa05b40f7805c81c3031c2a482031b51036604c808d008600c406d824f018e15341018dae818f080c6cb40bd8406319a051c313017a028c02185bf050e02341278043014600c406d831102ae16fc0cf828706fa023401a82770266080c4a18bd68147010c01880db062610c421683110d6e023409683b1081e0264312853a813316fc021408d86420564021803101b6023408584930a0616f401a812d062e02640ab81550146272c2f089730c9213a41b9409982b2010c01880db011a0ca42de812d0b7e042c28286250926140c105821d01320b8c34181b912f2054c1358279057a05b429b8597018e1d843b287310d66057c1038426818f0c6c18c8437076a13ba062c057040610aa051c1a701ce031a046c5bd025a16fc08585050c4a124c01a85b506220234249850301321a0c4bc8279050a0f842cd4099819206340a981fd0a79023616f821d12a20a740d686490cfe0a12032c2650b5a112202ec69909d20f22021c05d01d2062402e804301de02640c582a9053e09843148203087e08b403d8a0d01ba15a405180651b32023430386850c12270c24a8633137902362ca82170b2d0196509848f0a9e00ec0bd82fb031e031409e8c690d0e0eec32b8596808701740748043011a017403281890b761af41d086b706520384219818b0552) (ReplayFast.packedGroup 6 0x10c02482cd03a627340c289190cfa365c3368003078200a44aa8225066a10f45a2891d0bf100fe00180470086012416683c1005227340e981e50a9200fc614800500a6061448c867d01fe36a2029c04f008500fe021804f0a92011c0218049059a0f0401489cd02da074c0f2800300d2061401f8919003a369c33e85411b51010e021812300863522024c06b0092014c6128019008e01a44fa8003002239d4030406983a22bfc161403f8436176c01f405d866a136a029c06b003201242a48c29008e0794001801100a603442df8da900ba00a400984ff158214fc0c08b81015e0b0c1a084cf02fe04fc0d580cb05360ea4034405d8776394c244865880a7000c004854903ca16f432e8da68093012432c8cf10093061c029803700060014035801903ca16fc6cb82ef0052004c024853e80a7059c001800503ca15242df8da9056232da024c3290145011619780750951010e0f2801b009100ce19780d5006601c42ee400b803600ba001c00b0006006c0188d1b0016000c018801b005e007c690400f865a05cc007806d07f61c3435987ad089619c40f681610a5a14bc12480450516078c15683f70159000e0338002806b12e408a40038016014c0058015038635fc1b28ced0916091c6b8801b1a3a32bc2ff893b076a25ac33c80eb0005003600a81c28017002c01a800d008601e4049801904b2010c00680a68087003401a805d048e02145e5800b008600642de80910b7e021c01280f517aa2f445eb8bcf087a184c5068391072a0a9c0ee812112f60c4c5138ae50aaa288a048c0d3010b002c02182590031017600580430032003412c80f0808700d40058093001a019c1f780ed072a01740db80f0801b002c02780350016010c123800d072e10541d7850f0a0e0f441e983d50b2a191c24c400d806a010c123800b0172041c5e5800b006a02e40218107012600345ca8bc9173a00dc0488bd5010a10340a04085848e02e4083818504ae021412f8475048a0d6c2fd83d306e1024601a800b0086024c05c8107173a2e5401b85bb17ae10f40018137012a2f3a021c00b04b204e42de800b006a096409c85bf0122061404f8043072e0c5414185b5082a1084194835d080e0dcc23d809d17ae2e7449f8bca813b2fcc04e8be68087002c0488185006a096409c85bf01722f4c005800d17ae2f545e48bcf02f2010a04fc00b0122061401a8259027216fc08e80e900850246009800a80872f5c5e78bcb17aa027c5e440358016010c01a404d8b7e0132021c091008602ac2a68bd3009e39d40b5816903a202f60bf813d13f9010e055809105f6013c112854d17a639d42de85bf13ea06a45ea8bd700262f3c0b680431c0e16745d48e810882149a055c0910a2500d601a800a8123096402740839cea04f40ab404d830a16f4042825f009900d602782591799002e0488bc3022207d46a3800b1aaa0aec2a38d4901d23532005c5bd1aa2002c6a485491a9a16fc6a180351a96354c21e8d4901061f9467340839aa61e0c19c811e806b2b2c1aa808308e60652005c14f18aa0c2c23b800b0b7e045a012c67f0719002e0058c1b004a0e641df400b8016036c01a81b70a06141433f8493017a0e32048cbc31a9e15342a28d491a9a019c6a28091072e0c446a383150652108426c8caa80fb036410d853f15820d044fa80cb00fa02ac0e8813d01f60322043c30b030a148404389510b320f840854087830a055400b808504be175c122401f80ce007c0188108803f153c04383610036120c007801f1b1a0cac65f40ff81fe10f4183408786c2014a00fc54f002a04b40438361003e049c1b0817d0b7604aa096c01b1a5904ae32e844e824f00c40078007002a2f92091c5491a9904864e58ab502ad047e49b82311955045e1778d52822b006c68f80311b1904460338d448213006c00a8d1c820710a417c40ef890e03ba07ec5bb0b7a0422058c30b016103ee10f815681ef33ec01c8c2e81eb271c115831281df122c67840bf8caa00e405f40eb984200e467640e79b2e15346d740e180ce0d9206ec3cb185902961f283ad014a0dc40df84df058e17ec08f40d9874e10bc18a40d58012187a063c22d0c69009e01b8026818b366c2a38da2818706946b040b5871232c200dc015003608e2058c0b90385029e5ec854717a102666da85471b4d006e04c801b002a019c6bf8365048e35c4657822d087e0524676409980ce006c029c01502f9006e033801a809b095c12280848037006c00a8d5e8037006c031804d002a014c00d804d0296005424885bf002a10646be86a5045e0a246fe85f080a716fc02981b101f615ac06e4053802a0c32026c01b00c6013400d8053023a00542df8caf045a16f4047cd7518b235ec6be852519d90136026801a80a70054029808f048e019c65780fb07dd023e0318053002a333407d80d080a70054026811d0b7e091c03380b500a6022e610803718b1014e0ac84611afa08bc0b1871508323972026c015038d00fe09f8152804f0014001401b8b7a005434580670b7e006c00a80231afa35ec5828d75004e08bc21e81c50e5e1e0c1028209126e106c20f820f04221f4c3ea84a1084a132c3b186b319da2d1470b826f066205d43a640279afa13e46ba401d9b1e15246cd401b8b7a00fc00d8067002a35ec00e804d01a216fc013404d802a))) (q (q (ReplayFast.packedGroup 6 0x16d415f80f280330054000800f009e062415480190b8201f414a4019852a005e29f83290312013c00080030026284c032816d0302123c1d380bb08ca0a640e7813c802b005400c82611966005c21c80ef1b31006600a8237000216fc00e80150006004400c83ab0082007c0468dbe803f00540208001001e16f4010804d005616fc6c08003003e0ca419a831319aa37c4210810c803b00540008d810046083400e863f008100ae2df80150042003c000820b13c601040158157010600642b48e07003900ae000800f004600840aa8157010606040d786811c0e07442b3859b0056192415c816a80570054000802113c6000c00884dd0976125c28684b50961008e00a8067018100560078015009e0004074864f0006008c00080e90b7e02e401680f701d600e40c18445065e307c4f6802b046204043b0402d800600440898caf0832012a011c00101d21a2a00ac001001e013c05c8003005a024c00a8cb11ac233bc6118d8d18b6001420b4015801e000402780b900460054000800301d2044c6764015801e00b40498001009e02e4011800301d2044c00a8caf0bee35fc21d8c58805b000402780b900460944000800301d2044c1b2402381c6024c05f40178042003c000800306520cbc19a817d053e061400b4021809e003a00fc5bf0c56000c106801f198a30d400284f6803f000c159800500be3104600805d187d0076000801907560084001401986220c541948421003216fc0a18d8080370c4418a84710002000c008804d003a0d7200cc26109b232ca00ac3ed0005003e0038d49000e00040748110800f001c00d8031001e007c154400f801e001c231801a801f00cc0038003003605c42a78d63018e08b4134863b02c2084c38980f90fa20202003c035005a00bc00d80310006001c0008015001e09446b88c5b075a0f944c4837d0736008c6c58235091a00646c140238b76040c6c4400f802a00d40168003003605c40078c590c1e319c2dd80b718c9003e00a8035003600c40018001001e0d941d6847b087e10e422d83350d6602946ba400f802a006c01880e1006a000c00d8171042a1c540b0822d004600c400085530aee02940078d64806b00bc011802d003600c400180010aa6026c6588c470aee00546578215001e1c540528cb4805b00b4019c01504e900b60168003002201ac00d8031000200cc4b5839f02ba092c03f4033802a00d41b08003003605c4003803d006e240406180030036001c0b8803d006e24046af8037006500f6035802f0006006c0b8800718463084197860f09ee02dc039803f0b7635aa019c003003605c40038032805b006c018802c806b000c017801b0062001c2bb8251094e1952017c01b0062091c016c01501c1006e00d8035064a15dc1bb80030022006c06d8001006a00bc192807707ca2324111898906fa00b401e822d1a3a0d4c2468715014a348a01ec01b1a3500d601a801b000600442418015021e100432d8d1c806b006c690402d8036328a014c2f3054900960128199000500960228002804304cc07381291b0100760008413080e113200cc00106e2137c24c400d87ea000a005c49f1a91000600e8025048e000400580351a8d002e000801900160034014400b8032000c000801d001635141858c1b0b7e00146a982ef0072339a00cc0030002009400e8009065e00644c4837d042a0c1438a87531bfe1b0c18d8021001616f40818d508043000400180290036035c0b881610042033403740198032000400e828f0016350a00cc003065e000400e80190052006c06b817108aa03f415b80988033000c1978009001616f46a88ce702620502000c0250002007404981a90031009e1058050804b000401281a9009d009600e803d00f100060128059000200941c58027003a04740164027804a00740008027007b002c0ce402d83ce0074001804f002614fc067816d065202ec0b24025803a0004013800b000615dc1238d47012600942de802d007a35c418580a91b12360c0058d47003216fc6c586130006316c1858c23012e39d407a86231052110405a403d848e36246c18009066e0502016c2470016351c0498c5b007a33ba013c01d00f2091c30e4001800203140138029002a000406281c3004e00a400d80d7000606f41da833500f2007410a8252805335542a38d4c804f000c19a801d00f2024c00c802701ca001408d803709ee01ba013c0670161000600e800b000616f4000802d1a9632d46cf8093016e317c6ba85bf06163684613802704fd0006000843f087a0412000c01d005200940018a110ec238c46ff85bd001600046558cbb0126311c4c880df195e0c2c5fe400180060cd400e85bd000213dc050800900860c2c6168c1f0b7e136c617404380060cd40234001803a000c19a843908f60eb426c84a10aee16f400081190086011e6af8d7b09b60722021c01d08f60de40018a110ec21f443ad879d066a16f4315802306160a9c06e85bf08ae00fc3098937046601742c1852b1ace13342d08386807f016c6334029800628443b087d10dbe0cd4315801d086a10ac21c847b0052000408c837b06f20fbc1da839902ca16fc01b803900ae08c429c85f900a200ac2bf85cb0ce60492014c003066a007427b80a10012059418583ee803b010c0278043008e012416689cd030a007401f81e5008e) (ReplayFast.packedGroup 4 0xd842df80091b0e039c009853f0882001401d84ff06521a9428d8d9c8013001c00085bf00220024220800f1b150026001800700220034000800b00121e0c20d841f08420db418a86a5075600140078c228017001c0278001009a00440078d8280130ce42df80110012362c4bf8d60801300040078007802200341b0800700020aec0058cab1a8e16f46a880091a8a16fc1b58d531a96339c6a18441091208c42b2841e8013003400180090cb90046006800300220024012401180060054002800d06c2000400c80130022123c509817c802700341b08001026610442be40118b7e00640008013009a000c00a8005062e00442de801b07562ff46168c1f184e01746174011803200540008003002232bc6af84191aea35f44f18335004d00660278012802b006400685bf002a03fc65e4019801a0d1c00ac32b0019004e0038d45000e003465582bb000216fc6a98445000602cc002863f1835003e29f8341067e013c0098181031602f4065868303a20b942cd400d801a003c00a80190b7a013c2df8cb31ac6365c6ca82310882004c0d4816d1b1e16dc49b8d730f9614fc3ce8692801b019c0078019002a013c0d480010506047402780b90116091c00685bf1afa35e426a8d751cba015200cc00f002a013c0008019048e022403183650026)) (q (ReplayFast.packedGroup 2 0x4006854f0a9a003c2e54005801a0d8426a817c80070004003804f002200341b085c3000635c40be80c10b7e01340148d7d1abe08c404740038b86000c003804f002200342a7854d06c200040048db104c2284c29f801706d6123c194807b053e001401d84410a361a92004c003000e013c008800d0a9a) (ReplayFast.packedGroup 1 0x19c0018007002200342a68001068e32bc658800f1971000e003804f002200342a7854d06c200040018005001236c4130807d089d00260088309000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30437 : (runProg 6 (evenMask 217) (s30437,get4 s30437 0) p30437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h41 h50 h51 h53 h57 h67 h73 h74 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have good : Claims4 f s30437 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1245 96),Z5768,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),(R Z6924 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3031⟩,⟨⟨(R Z325 u3 3),Z5100,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6120,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u41 Z2308 41),Z7134,(R u41 Z2308 41),(R u41 Z2308 41)⟩,Z3252⟩,⟨⟨(R Z643 u9 9),Z5284,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1727,(R (R Z6453 u21 21) u85 85),Z1727,Z1727⟩,⟨(R u48 Z2471 48),(R (R Z7440 u77 77) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3460⟩,⟨⟨Z1017,Z5575,Z1017,Z1017⟩,⟨Z1931,Z6692,Z1931,Z1931⟩,⟨Z2796,(R (R Z7652 u21 21) u85 85),Z2796,Z2796⟩,Z3697⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4854,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u74 Z1353 74),Z5856,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,(R (R Z6972 u21 21) u85 85),Z2136,Z2136⟩,Z3080⟩,⟨⟨Z378,Z5143,Z378,Z378⟩,⟨(R u96 Z1560 96),(R Z6244 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R (R Z7305 u75 75) u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3317⟩,⟨⟨Z741,Z5357,Z741,Z741⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6483 u21 21) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2628,(R (R Z7504 u21 21) u85 85),Z2628,Z2628⟩,Z3528⟩,⟨⟨Z1112,Z5645,Z1112,Z1112⟩,⟨Z1962,Z6739,Z1962,Z1962⟩,⟨Z2852,(R (R Z7676 u21 21) u85 85),Z2852,Z2852⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4933,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5943,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u41 Z2205 41),Z7013,(R u41 Z2205 41),(R u41 Z2205 41)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z498 74),Z5192,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1604 96),(R Z6292 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R (R Z7343 u75 75) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5510,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1846,(R Z6526 u89 89),Z1846,Z1846⟩,⟨(R (R Z2678 u114 114) u115 115),Z7560,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3613⟩,⟨⟨Z1154,Z5695,Z1154,Z1154⟩,⟨Z1993,Z6805,Z1993,Z1993⟩,⟨(R u121 (R (R Z2942 u89 89) u105 105) 121),(R Z7700 u89 89),(R u121 (R (R Z2942 u89 89) u105 105) 121),(R u121 (R (R Z2942 u89 89) u105 105) 121)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5061,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z6018,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3184⟩,⟨⟨(R Z591 u10 10),Z5254,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1644 96),(R (R Z6402 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z7403 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3428⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5538,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z6596,Z1871,Z1871⟩,⟨Z2750,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2750,Z2750⟩,Z3647⟩,⟨⟨(R Z1200 u85 85),Z5738,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2017,(R Z6837 u89 89),Z2017,Z2017⟩,⟨Z2985,Z7761,Z2985,Z2985⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5788,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R Z6936 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z3038 121)⟩,⟨⟨Z346,Z5114,Z346,Z346⟩,⟨(R u32 Z1523 32),(R Z6128 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u41 Z2313 41),Z7143,(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3260⟩,⟨⟨Z680,Z5299,Z680,Z680⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6457 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7465 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3493⟩,⟨⟨Z1023,Z5579,Z1023,Z1023⟩,⟨Z1943,Z6704,Z1943,Z1943⟩,⟨(R u53 Z2803 53),(R (R Z7657 u21 21) u85 85),(R u53 Z2803 53),(R u53 Z2803 53)⟩,Z3704⟩⟩,⟨⟨⟨Z187,Z4891,Z187,Z187⟩,⟨Z1368,Z5862,Z1368,Z1368⟩,⟨(R u41 Z2144 41),(R (R Z6977 u21 21) u85 85),(R u41 Z2144 41),(R u41 Z2144 41)⟩,Z3104⟩,⟨⟨Z400,Z5147,Z400,Z400⟩,⟨(R u32 Z1575 32),(R (R Z6252 u75 75) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R Z7318 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3321⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5372,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1818,(R (R Z6489 u21 21) u85 85),Z1818,Z1818⟩,⟨Z2648,(R (R Z7509 u21 21) u85 85),Z2648,Z2648⟩,Z3540⟩,⟨⟨Z1133,Z5661,Z1133,Z1133⟩,⟨Z1968,(R (R (R Z6767 u21 21) u75 75) u85 85),Z1968,Z1968⟩,⟨Z2866,(R (R Z7680 u21 21) u85 85),Z2866,Z2866⟩,Z3794⟩⟩,⟨⟨⟨Z259,Z4998,Z259,Z259⟩,⟨(R u32 Z1414 32),(R Z5966 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,(R Z7060 u75 75),Z2232,Z2232⟩,(R Z3155 u117 117)⟩,⟨⟨Z518,Z5211,Z518,Z518⟩,⟨Z1624,(R Z6334 u77 77),Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R (R Z7351 u75 75) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3375⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5520,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1853,Z6540,Z1853,Z1853⟩,⟨(R u53 (R u49 Z2687 49) 53),(R (R Z7570 u21 21) u85 85),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,Z3617⟩,⟨⟨Z1173,Z5701,Z1173,Z1173⟩,⟨Z1998,(R (R Z6819 u21 21) u85 85),Z1998,Z1998⟩,⟨Z2962,(R Z7709 u89 89),Z2962,Z2962⟩,Z3849⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5065,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1458 96),Z6030,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3208⟩,⟨⟨Z620,Z5259,Z620,Z620⟩,⟨(R u96 Z1648 96),Z6414,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R Z7421 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5543,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u53 Z1885 53),Z6624,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2776,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2776,Z2776⟩,Z3656⟩,⟨⟨(R u32 Z1216 32),Z5744,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2022,Z6853,Z2022,Z2022⟩,⟨Z2999,Z7774,Z2999,Z2999⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z141,Z4770,Z141,Z141⟩,⟨Z1314,Z5816,Z1314,Z1314⟩,⟨(R u112 Z2071 112),(R Z6945 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3052⟩,⟨⟨(R Z351 u67 67),Z5132,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1533 32),Z6156,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,Z7161,Z2329,Z2329⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z721 u77 77),Z5305,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6469 u21 21) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z7485 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3501⟩,⟨⟨Z1030,Z5583,Z1030,Z1030⟩,⟨Z1951,(R Z6716 u77 77),Z1951,Z1951⟩,⟨Z2823,(R (R Z7662 u21 21) u85 85),Z2823,Z2823⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4910,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1376,Z5867,Z1376,Z1376⟩,⟨(R u74 Z2180 74),(R (R Z6981 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3109⟩,⟨⟨Z405,Z5167,Z405,Z405⟩,⟨(R u32 Z1579 32),(R Z6272 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3327⟩,⟨⟨(R Z775 u75 75),Z5410,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1824,(R Z6496 u89 89),Z1824,Z1824⟩,⟨(R (R Z2652 u50 50) u51 51),Z7525,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3559⟩,⟨⟨Z1140,Z5680,Z1140,Z1140⟩,⟨Z1974,(R (R (R Z6781 u21 21) u77 77) u85 85),Z1974,Z1974⟩,⟨Z2876,(R (R Z7684 u21 21) u85 85),Z2876,Z2876⟩,Z3806⟩⟩,⟨⟨⟨Z263,Z5028,Z263,Z263⟩,⟨(R u32 Z1426 32),(R (R Z5984 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7083 u21 21) u85 85),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3165⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5224,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1631 32),(R (R Z6353 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),(R Z7360 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3393⟩,⟨⟨Z920,Z5525,Z920,Z920⟩,⟨Z1858,Z6564,Z1858,Z1858⟩,⟨(R u53 (R Z2705 u21 21) 53),(R (R Z7575 u21 21) u85 85),(R u53 (R Z2705 u21 21) 53),(R u53 (R Z2705 u21 21) 53)⟩,Z3632⟩,⟨⟨Z1192,Z5712,Z1192,Z1192⟩,⟨Z2004,(R (R Z6824 u21 21) u85 85),Z2004,Z2004⟩,⟨(R (R Z2970 u50 50) u57 57),Z7733,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3855⟩⟩,⟨⟨⟨Z310,Z5069,Z310,Z310⟩,⟨Z1482,Z6084,Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R Z7122 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3226⟩,⟨⟨Z627,Z5263,Z627,Z627⟩,⟨(R u96 Z1653 96),Z6440,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3445⟩,⟨⟨Z992,Z5559,Z992,Z992⟩,⟨Z1899,Z6666,Z1899,Z1899⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7643 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3672⟩,⟨⟨(R u96 Z1229 96),Z5749,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,Z6878,Z2027,Z2027⟩,⟨Z3018,Z7806,Z3018,Z3018⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z158,Z4778,Z158,Z158⟩,⟨(R u74 Z1347 74),Z5847,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z6958,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,Z3067⟩,⟨⟨Z359,Z5139,Z359,Z359⟩,⟨(R u96 Z1556 96),Z6164,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7294 u75 75) u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z737,Z5330,Z737,Z737⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6476 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z7493,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3510⟩,⟨⟨Z1037,Z5597,Z1037,Z1037⟩,⟨Z1957,Z6728,Z1957,Z1957⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7666 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4926,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1383,Z5879,Z1383,Z1383⟩,⟨(R u41 Z2201 41),(R Z6990 u89 89),(R u41 Z2201 41),(R u41 Z2201 41)⟩,(R u53 Z3119 53)⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5184,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1599 96),(R Z6282 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5459,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1839,(R Z6504 u89 89),Z1839,Z1839⟩,⟨Z2674,Z7540,Z2674,Z2674⟩,Z3566⟩,⟨⟨(R Z1145 u85 85),Z5690,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1989,(R Z6792 u77 77),Z1989,Z1989⟩,⟨Z2892,(R Z7688 u89 89),Z2892,Z2892⟩,Z3828⟩⟩,⟨⟨⟨Z272,Z5057,Z272,Z272⟩,⟨(R u96 Z1440 96),Z6006,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3179⟩,⟨⟨Z565,Z5242,Z565,Z565⟩,⟨(R u32 Z1638 32),Z6368,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),(R Z7375 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3399⟩,⟨⟨Z936,Z5530,Z936,Z936⟩,⟨Z1865,Z6584,Z1865,Z1865⟩,⟨(R u53 Z2743 53),Z7592,(R u53 Z2743 53),(R u53 Z2743 53)⟩,Z3641⟩,⟨⟨(R Z1196 u85 85),Z5727,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2010,(R (R Z6828 u21 21) u85 85),Z2010,Z2010⟩,⟨(R u121 Z2978 121),Z7742,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3859⟩⟩,⟨⟨⟨Z320,Z5077,Z320,Z320⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6092,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z7126 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3234⟩,⟨⟨Z634,Z5267,Z634,Z634⟩,⟨(R u96 Z1657 96),Z6448,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3452⟩,⟨⟨Z1005,Z5569,Z1005,Z1005⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6680,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u53 Z2789 53),(R (R Z7648 u21 21) u85 85),(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z3680⟩,⟨⟨(R u96 Z1238 96),Z5760,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3025 u51 51) u57 57),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3886,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1255,Z5771,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z6930 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3032⟩,⟨⟨(R Z326 u3 3),Z5103,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1520 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,Z7135,Z2310,Z2310⟩,Z3253⟩,⟨⟨(R Z644 u9 9),Z5287,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1734 u33 33),(R (R Z6454 u21 21) u85 85),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2472 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3465⟩,⟨⟨Z1018,Z5576,Z1018,Z1018⟩,⟨Z1936,Z6694,Z1936,Z1936⟩,⟨Z2797,(R (R Z7654 u21 21) u85 85),Z2797,Z2797⟩,Z3699⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4858,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R Z1355 u89 89),Z5857,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u41 Z2138 41),(R (R Z6973 u21 21) u85 85),(R u41 Z2138 41),(R u41 Z2138 41)⟩,Z3100⟩,⟨⟨Z379,Z5144,Z379,Z379⟩,⟨(R u96 Z1561 96),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3318⟩,⟨⟨Z743,Z5362,Z743,Z743⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6484 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2645,(R (R Z7506 u21 21) u85 85),Z2645,Z2645⟩,Z3533⟩,⟨⟨Z1114,Z5646,Z1114,Z1114⟩,⟨Z1963,Z6740,Z1963,Z1963⟩,⟨Z2862,(R (R Z7677 u21 21) u85 85),Z2862,Z2862⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4940,Z247,Z247⟩,⟨(R (R Z1410 u75 75) u89 89),Z5951,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2208,Z7014,Z2208,Z2208⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z501 74),Z5197,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1605 96),(R Z6294 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R (R Z7344 u75 75) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5514,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1847,(R Z6528 u89 89),Z1847,Z1847⟩,⟨(R Z2680 u114 114),(R (R (R Z7567 u21 21) u85 85) u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3614⟩,⟨⟨Z1165,Z5696,Z1165,Z1165⟩,⟨Z1995,(R (R Z6806 u21 21) u85 85),Z1995,Z1995⟩,⟨Z2946,(R Z7702 u89 89),Z2946,Z2946⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5062,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1452 96),Z6020,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3193⟩,⟨⟨(R u74 Z605 74),Z5255,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1645 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z7407 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3430⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5539,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u53 Z1874 53),Z6600,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2754,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2754,Z2754⟩,Z3649⟩,⟨⟨(R u32 Z1203 32),Z5741,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z6840,Z2018,Z2018⟩,⟨Z2988,Z7764,Z2988,Z2988⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4751,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,Z5801,Z1307,Z1307⟩,⟨(R u112 Z2065 112),(R Z6940 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u121 Z3041 121)⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5116,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),Z6134,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u41 Z2314 41),Z7146,(R u41 Z2314 41),(R u41 Z2314 41)⟩,Z3261⟩,⟨⟨(R Z694 u10 10),Z5302,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1749,(R (R Z6458 u21 21) u85 85),Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R Z7467 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3495⟩,⟨⟨Z1025,Z5580,Z1025,Z1025⟩,⟨Z1945,Z6710,Z1945,Z1945⟩,⟨Z2807,(R (R Z7658 u21 21) u85 85),Z2807,Z2807⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4900,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1370,Z5864,Z1370,Z1370⟩,⟨(R Z2162 u10 10),(R (R Z6978 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3105⟩,⟨⟨Z401,Z5152,Z401,Z401⟩,⟨(R u32 Z1576 32),(R Z6260 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3323⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5381,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1820,(R (R Z6490 u21 21) u85 85),Z1820,Z1820⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7510 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3542⟩,⟨⟨Z1134,Z5665,Z1134,Z1134⟩,⟨Z1969,(R (R Z6768 u75 75) u89 89),Z1969,Z1969⟩,⟨Z2867,(R (R Z7681 u21 21) u85 85),Z2867,Z2867⟩,Z3797⟩⟩,⟨⟨⟨Z260,Z4999,Z260,Z260⟩,⟨(R u32 Z1419 32),Z5974,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2236 u105 105),(R Z7066 u75 75),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3158⟩,⟨⟨Z519,Z5216,Z519,Z519⟩,⟨(R u32 Z1627 32),(R Z6340 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),(R Z7353 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3384⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5521,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1854,Z6548,Z1854,Z1854⟩,⟨(R u53 (R u49 Z2692 49) 53),(R (R Z7572 u21 21) u85 85),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3618⟩,⟨⟨Z1181,Z5704,Z1181,Z1181⟩,⟨Z1999,(R (R Z6820 u21 21) u85 85),Z1999,Z1999⟩,⟨Z2965,(R Z7710 u89 89),Z2965,Z2965⟩,Z3850⟩⟩,⟨⟨⟨Z300,Z5066,Z300,Z300⟩,⟨Z1466,Z6046,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z7118 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3210⟩,⟨⟨Z621,Z5260,Z621,Z621⟩,⟨(R u96 Z1649 96),Z6420,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5547,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u53 Z1887 53),Z6656,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2780,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2780,Z2780⟩,Z3658⟩,⟨⟨(R u32 Z1218 32),Z5745,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2023,Z6854,Z2023,Z2023⟩,⟨Z3005,Z7785,Z3005,Z3005⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z152,Z4773,Z152,Z152⟩,⟨Z1316,Z5820,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3054⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5133,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),Z6158,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,Z7163,Z2335,Z2335⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z724,Z5306,Z724,Z724⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6470 u21 21) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2480 112),(R Z7487 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3503⟩,⟨⟨Z1031,Z5584,Z1031,Z1031⟩,⟨Z1954,Z6717,Z1954,Z1954⟩,⟨Z2833,(R (R Z7663 u21 21) u85 85),Z2833,Z2833⟩,Z3733⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4915,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1379,Z5870,Z1379,Z1379⟩,⟨(R u74 Z2182 74),(R Z6983 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u53 Z3113 53)⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5173,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1580 32),(R Z6274 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3328⟩,⟨⟨Z777,Z5411,Z777,Z777⟩,⟨Z1827,(R Z6498 u89 89),Z1827,Z1827⟩,⟨Z2671,Z7526,Z2671,Z2671⟩,Z3560⟩,⟨⟨(R Z1142 u85 85),Z5683,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1976,(R (R Z6782 u77 77) u89 89),Z1976,Z1976⟩,⟨Z2888,(R (R Z7685 u21 21) u85 85),Z2888,Z2888⟩,Z3823⟩⟩,⟨⟨⟨Z265,Z5043,Z265,Z265⟩,⟨(R u32 Z1430 32),(R Z5986 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),Z7085,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3166⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5229,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1632 32),(R (R Z6354 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R Z7362 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3394⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5526,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1859,Z6566,Z1859,Z1859⟩,⟨Z2734,(R (R Z7576 u21 21) u85 85),Z2734,Z2734⟩,Z3633⟩,⟨⟨Z1193,Z5715,Z1193,Z1193⟩,⟨Z2006,(R (R Z6825 u21 21) u85 85),Z2006,Z2006⟩,⟨(R (R Z2971 u50 50) u57 57),Z7735,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3856⟩⟩,⟨⟨⟨Z314,Z5070,Z314,Z314⟩,⟨Z1485,Z6086,Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R Z7123 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3228⟩,⟨⟨Z628,Z5264,Z628,Z628⟩,⟨(R u96 Z1654 96),Z6442,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7428 u21 21) u77 77) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3446⟩,⟨⟨Z993,Z5564,Z993,Z993⟩,⟨(R (R Z1918 u97 97) u117 117),Z6668,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7644 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3675⟩,⟨⟨(R u96 Z1232 96),Z5750,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,Z6879,Z2028,Z2028⟩,⟨(R (R Z3020 u51 51) u57 57),Z7815,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨Z159,Z4779,Z159,Z159⟩,⟨Z1348,Z5849,Z1348,Z1348⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R Z6959 u21 21) u85 85),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,Z3075⟩,⟨⟨Z365,Z5140,Z365,Z365⟩,⟨(R u96 Z1557 96),Z6166,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2345 u77 77),(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z738,Z5336,Z738,Z738⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6478 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3512⟩,⟨⟨Z1040,Z5603,Z1040,Z1040⟩,⟨Z1958,Z6730,Z1958,Z1958⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7673 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4927,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1404,Z5883,Z1404,Z1404⟩,⟨(R u41 Z2202 41),Z7000,(R u41 Z2202 41),(R u41 Z2202 41)⟩,(R u53 Z3120 53)⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5185,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1600 96),(R Z6284 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5480,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,(R Z6512 u89 89),Z1843,Z1843⟩,⟨(R (R Z2675 u114 114) u115 115),Z7543,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3572⟩,⟨⟨(R Z1146 u85 85),Z5692,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1990,Z6793,Z1990,Z1990⟩,⟨(R u121 (R u113 Z2921 113) 121),(R Z7689 u89 89),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3829⟩⟩,⟨⟨⟨Z287,Z5058,Z287,Z287⟩,⟨(R u96 Z1444 96),Z6008,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3180⟩,⟨⟨(R Z586 u10 10),Z5247,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1640 32),Z6384,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2428 112),(R Z7376 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3424⟩,⟨⟨Z941,Z5534,Z941,Z941⟩,⟨Z1866,Z6588,Z1866,Z1866⟩,⟨(R u53 Z2744 53),Z7611,(R u53 Z2744 53),(R u53 Z2744 53)⟩,Z3642⟩,⟨⟨(R Z1197 u85 85),Z5728,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2014,(R Z6830 u89 89),Z2014,Z2014⟩,⟨(R u121 Z2979 121),Z7745,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3860⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5083,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6094,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2295,Z7128,Z2295,Z2295⟩,Z3235⟩,⟨⟨Z638,Z5272,Z638,Z638⟩,⟨(R u96 Z1658 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3454⟩,⟨⟨Z1014,Z5570,Z1014,Z1014⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6682,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u53 Z2790 53),(R (R Z7649 u21 21) u85 85),(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z3682⟩,⟨⟨(R u96 Z1241 96),Z5762,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R (R Z6917 u75 75) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 Z3026 121),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4734,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5778,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6932 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3035⟩,⟨⟨Z334,Z5104,Z334,Z334⟩,⟨(R u32 Z1521 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,Z7137,Z2311,Z2311⟩,Z3254⟩,⟨⟨Z671,Z5293,Z671,Z671⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6455 u21 21) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7458 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3488⟩,⟨⟨Z1019,Z5577,Z1019,Z1019⟩,⟨Z1937,Z6696,Z1937,Z1937⟩,⟨(R u53 Z2801 53),(R (R Z7655 u21 21) u85 85),(R u53 Z2801 53),(R u53 Z2801 53)⟩,Z3701⟩⟩,⟨⟨⟨Z185,Z4863,Z185,Z185⟩,⟨Z1360,Z5859,Z1360,Z1360⟩,⟨(R u41 Z2139 41),(R (R Z6974 u21 21) u85 85),(R u41 Z2139 41),(R u41 Z2139 41)⟩,Z3101⟩,⟨⟨Z380,Z5145,Z380,Z380⟩,⟨(R u32 Z1573 32),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R Z7312 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3319⟩,⟨⟨Z748,Z5368,Z748,Z748⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6487 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2646,(R (R Z7507 u21 21) u85 85),Z2646,Z2646⟩,Z3534⟩,⟨⟨(R Z1116 u21 21),Z5649,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1966,Z6742,Z1966,Z1966⟩,⟨Z2864,(R (R Z7678 u21 21) u85 85),Z2864,Z2864⟩,Z3764⟩⟩,⟨⟨⟨Z257,Z4973,Z257,Z257⟩,⟨(R Z1411 u75 75),Z5954,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2209,Z7015,Z2209,Z2209⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z504 74),Z5203,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1606 96),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),(R (R Z7345 u75 75) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3353⟩,⟨⟨Z883,Z5518,Z883,Z883⟩,⟨Z1848,(R Z6532 u89 89),Z1848,Z1848⟩,⟨(R u53 (R u49 Z2682 49) 53),(R (R Z7568 u21 21) u85 85),(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,Z3615⟩,⟨⟨Z1167,Z5697,Z1167,Z1167⟩,⟨Z1996,Z6808,Z1996,Z1996⟩,⟨Z2958,(R Z7703 u89 89),Z2958,Z2958⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5063,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1456 96),Z6022,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3202⟩,⟨⟨(R u74 Z606 74),Z5257,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1646 96),(R Z6408 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R Z7410 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3432⟩,⟨⟨Z967,Z5540,Z967,Z967⟩,⟨(R u53 Z1879 53),Z6606,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2774,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2774,Z2774⟩,Z3651⟩,⟨⟨(R u32 Z1209 32),Z5742,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,Z6847,Z2019,Z2019⟩,⟨Z2991,Z7766,Z2991,Z2991⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,Z5813,Z1309,Z1309⟩,⟨(R u112 Z2067 112),(R Z6942 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3044⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5122,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z6150,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z7149,Z2315,Z2315⟩,Z3262⟩,⟨⟨Z695,Z5303,Z695,Z695⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6460 u21 21) u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z7479 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3496⟩,⟨⟨Z1028,Z5581,Z1028,Z1028⟩,⟨Z1948,Z6712,Z1948,Z1948⟩,⟨Z2821,(R (R Z7659 u21 21) u85 85),Z2821,Z2821⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4904,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1374,Z5865,Z1374,Z1374⟩,⟨(R u74 Z2177 74),(R (R Z6979 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u53 Z3107 53)⟩,⟨⟨Z403,Z5160,Z403,Z403⟩,⟨(R u32 Z1577 32),(R Z6264 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3325⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5389,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1821,(R (R Z6491 u21 21) u85 85),Z1821,Z1821⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7511 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3553⟩,⟨⟨Z1138,Z5671,Z1138,Z1138⟩,⟨Z1971,(R Z6770 u75 75),Z1971,Z1971⟩,⟨Z2869,(R (R Z7682 u21 21) u85 85),Z2869,Z2869⟩,Z3799⟩⟩,⟨⟨⟨Z261,Z5001,Z261,Z261⟩,⟨(R u32 Z1424 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7068 u77 77),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3163⟩,⟨⟨Z522,Z5217,Z522,Z522⟩,⟨(R u32 Z1628 32),(R Z6348 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R Z7354 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3385⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5522,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1856,Z6552,Z1856,Z1856⟩,⟨(R u53 (R u49 Z2693 49) 53),(R (R Z7573 u21 21) u85 85),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z3619⟩,⟨⟨Z1184,Z5706,Z1184,Z1184⟩,⟨Z2001,(R (R Z6821 u21 21) u85 85),Z2001,Z2001⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7721 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3852⟩⟩,⟨⟨⟨Z308,Z5067,Z308,Z308⟩,⟨Z1476,(R (R Z6054 u21 21) u85 85),Z1476,Z1476⟩,⟨(R u112 Z2274 112),(R Z7119 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨Z622,Z5261,Z622,Z622⟩,⟨(R u96 Z1650 96),Z6428,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨Z989,Z5548,Z989,Z989⟩,⟨(R u53 Z1891 53),Z6658,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3660⟩,⟨⟨(R u32 Z1219 32),Z5746,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2024,Z6857,Z2024,Z2024⟩,⟨Z3006,Z7789,Z3006,Z3006⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z154,Z4774,Z154,Z154⟩,⟨(R Z1330 u10 10),Z5834,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2074 112),Z6949,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3055⟩,⟨⟨Z353,Z5137,Z353,Z353⟩,⟨(R u32 Z1535 32),Z6160,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2342 u105 105),Z7166,(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z735,Z5309,Z735,Z735⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6472 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3505⟩,⟨⟨Z1035,Z5585,Z1035,Z1035⟩,⟨Z1955,(R (R Z6719 u21 21) u85 85),Z1955,Z1955⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7664 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3735⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4916,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1380,Z5871,Z1380,Z1380⟩,⟨(R Z2183 u105 105),(R Z6984 u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R u53 Z3114 53)⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5178,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1581 32),(R Z6276 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3331⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5414,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,(R Z6500 u89 89),Z1828,Z1828⟩,⟨Z2672,Z7529,Z2672,Z2672⟩,Z3561⟩,⟨⟨(R Z1143 u85 85),Z5686,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1977,(R Z6789 u77 77),Z1977,Z1977⟩,⟨Z2890,(R (R Z7686 u21 21) u85 85),Z2890,Z2890⟩,Z3826⟩⟩,⟨⟨⟨Z267,Z5046,Z267,Z267⟩,⟨(R u32 Z1431 32),Z5992,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z7095 u21 21) u85 85),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3175⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5230,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1633 32),(R (R Z6356 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R Z7371 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3395⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5528,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1860,Z6568,Z1860,Z1860⟩,⟨(R u53 Z2736 53),(R (R Z7577 u21 21) u85 85),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3637⟩,⟨⟨Z1194,Z5716,Z1194,Z1194⟩,⟨Z2007,(R (R Z6826 u21 21) u85 85),Z2007,Z2007⟩,⟨(R u121 Z2973 121),Z7738,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3857⟩⟩,⟨⟨⟨Z315,Z5071,Z315,Z315⟩,⟨(R Z1488 u21 21),Z6087,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2285 112),(R Z7124 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3232⟩,⟨⟨Z632,Z5265,Z632,Z632⟩,⟨(R u96 Z1655 96),Z6444,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3447⟩,⟨⟨Z996,Z5565,Z996,Z996⟩,⟨(R (R Z1919 u69 69) u97 97),Z6670,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2786 u114 114),(R (R Z7646 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3677⟩,⟨⟨(R u96 Z1235 96),Z5751,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6886 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7837,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨Z161,Z4843,Z161,Z161⟩,⟨(R u74 Z1350 74),Z5851,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z6963,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,Z3077⟩,⟨⟨Z372,Z5141,Z372,Z372⟩,⟨(R u96 Z1558 96),Z6168,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7298 u75 75) u77 77),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z739,Z5337,Z739,Z739⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6480 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3514⟩,⟨⟨Z1041,Z5624,Z1041,Z1041⟩,⟨Z1959,(R (R Z6736 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2840,(R (R Z7674 u21 21) u85 85),Z2840,Z2840⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4931,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5934,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u41 Z2203 41),Z7007,(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3121⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5186,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1601 96),(R Z6288 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3339⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5505,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,(R Z6516 u89 89),Z1844,Z1844⟩,⟨(R (R Z2676 u114 114) u115 115),Z7544,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3589⟩,⟨⟨Z1147,Z5693,Z1147,Z1147⟩,⟨Z1991,(R (R Z6794 u21 21) u85 85),Z1991,Z1991⟩,⟨(R u121 (R u113 Z2924 113) 121),(R Z7695 u89 89),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3830⟩⟩,⟨⟨⟨Z289,Z5059,Z289,Z289⟩,⟨(R u96 Z1445 96),Z6012,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3181⟩,⟨⟨(R Z588 u10 10),Z5252,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1642 32),Z6390,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R Z7390 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3425⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5535,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1869,Z6592,Z1869,Z1869⟩,⟨Z2748,Z7620,Z2748,Z2748⟩,Z3644⟩,⟨⟨(R Z1198 u85 85),Z5731,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,(R Z6831 u89 89),Z2015,Z2015⟩,⟨(R u121 Z2982 121),Z7746,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3861⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5091,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1515 u77 77) u89 89),Z6100,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u41 Z2302 41),Z7129,(R u41 Z2302 41),(R u41 Z2302 41)⟩,Z3248⟩,⟨⟨(R Z639 u9 9),Z5279,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1712,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3455⟩,⟨⟨Z1015,Z5571,Z1015,Z1015⟩,⟨Z1924,Z6684,Z1924,Z1924⟩,⟨(R u53 Z2791 53),(R (R Z7650 u21 21) u85 85),(R u53 Z2791 53),(R u53 Z2791 53)⟩,Z3683⟩,⟨⟨(R u96 Z1242 96),Z5764,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u121 Z3028 121),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5785,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 Z3037 121)⟩,⟨⟨Z336,Z5110,Z336,Z336⟩,⟨(R u32 Z1522 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u41 Z2312 41),Z7139,(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3255⟩,⟨⟨Z679,Z5298,Z679,Z679⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6456 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7464 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3489⟩,⟨⟨Z1021,Z5578,Z1021,Z1021⟩,⟨Z1941,Z6698,Z1941,Z1941⟩,⟨(R u53 Z2802 53),(R (R Z7656 u21 21) u85 85),(R u53 Z2802 53),(R u53 Z2802 53)⟩,Z3703⟩⟩,⟨⟨⟨Z186,Z4875,Z186,Z186⟩,⟨Z1363,Z5860,Z1363,Z1363⟩,⟨(R u41 Z2141 41),(R (R Z6976 u21 21) u85 85),(R u41 Z2141 41),(R u41 Z2141 41)⟩,Z3103⟩,⟨⟨Z392,Z5146,Z392,Z392⟩,⟨(R u32 Z1574 32),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R Z7316 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3320⟩,⟨⟨Z749,Z5371,Z749,Z749⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6488 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2647,(R (R Z7508 u21 21) u85 85),Z2647,Z2647⟩,Z3536⟩,⟨⟨(R Z1119 u21 21),Z5658,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1967,Z6746,Z1967,Z1967⟩,⟨Z2865,(R (R Z7679 u21 21) u85 85),Z2865,Z2865⟩,Z3793⟩⟩,⟨⟨⟨Z258,Z4996,Z258,Z258⟩,⟨(R (R Z1412 u75 75) u89 89),Z5956,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2223,(R (R (R Z7056 u21 21) u75 75) u85 85),Z2223,Z2223⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5208,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1607 96),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,(R (R Z7347 u75 75) u89 89),Z2401,Z2401⟩,Z3355⟩,⟨⟨Z897,Z5519,Z897,Z897⟩,⟨Z1852,Z6536,Z1852,Z1852⟩,⟨(R u53 (R u49 Z2686 49) 53),(R (R Z7569 u21 21) u85 85),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,Z3616⟩,⟨⟨(R Z1172 u21 21),Z5700,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1997,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1997,Z1997⟩,⟨Z2959,(R Z7706 u89 89),Z2959,Z2959⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5064,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),Z6026,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3207⟩,⟨⟨(R Z616 u75 75),Z5258,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1647 96),Z6412,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5541,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u53 Z1881 53),Z6608,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2775,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2775,Z2775⟩,Z3653⟩,⟨⟨(R u32 Z1215 32),Z5743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z6852,Z2020,Z2020⟩,⟨(R Z2998 u114 114),Z7770,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1311,Z5815,Z1311,Z1311⟩,⟨(R u112 Z2070 112),(R Z6943 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3050 u115 115)⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5127,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),Z6154,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,Z7160,Z2319,Z2319⟩,Z3264⟩,⟨⟨(R Z697 u10 10),Z5304,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6464 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),(R Z7482 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3500⟩,⟨⟨Z1029,Z5582,Z1029,Z1029⟩,⟨Z1950,Z6713,Z1950,Z1950⟩,⟨Z2822,(R (R Z7661 u21 21) u85 85),Z2822,Z2822⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4909,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1375,Z5866,Z1375,Z1375⟩,⟨Z2179,(R (R Z6980 u21 21) u85 85),Z2179,Z2179⟩,Z3108⟩,⟨⟨Z404,Z5164,Z404,Z404⟩,⟨(R u32 Z1578 32),(R Z6270 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3326⟩,⟨⟨(R Z774 u77 77),Z5400,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1822,(R (R Z6492 u21 21) u85 85),Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7516 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3555⟩,⟨⟨Z1139,Z5679,Z1139,Z1139⟩,⟨Z1972,(R Z6777 u75 75),Z1972,Z1972⟩,⟨Z2872,(R (R Z7683 u21 21) u85 85),Z2872,Z2872⟩,Z3800⟩⟩,⟨⟨⟨Z262,Z5007,Z262,Z262⟩,⟨(R u32 Z1425 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R (R Z7070 u21 21) u77 77) u85 85),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3164⟩,⟨⟨Z531,Z5223,Z531,Z531⟩,⟨(R u32 Z1629 32),Z6352,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z7359 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3392⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5524,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1857,Z6560,Z1857,Z1857⟩,⟨(R u53 (R u49 Z2698 49) 53),(R (R Z7574 u21 21) u85 85),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z3620⟩,⟨⟨Z1191,Z5707,Z1191,Z1191⟩,⟨Z2002,(R (R Z6823 u21 21) u85 85),Z2002,Z2002⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7728 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3854⟩⟩,⟨⟨⟨Z309,Z5068,Z309,Z309⟩,⟨Z1478,(R (R Z6056 u21 21) u85 85),Z1478,Z1478⟩,⟨(R u112 Z2275 112),(R Z7120 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3222⟩,⟨⟨Z626,Z5262,Z626,Z626⟩,⟨(R u96 Z1651 96),Z6432,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2453,(R (R (R Z7425 u21 21) u77 77) u85 85),Z2453,Z2453⟩,Z3439⟩,⟨⟨Z990,Z5550,Z990,Z990⟩,⟨(R Z1893 u33 33),Z6664,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3670⟩,⟨⟨(R u32 Z1221 32),Z5748,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,Z6872,Z2025,Z2025⟩,⟨Z3009,Z7794,Z3009,Z3009⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨Z156,Z4775,Z156,Z156⟩,⟨(R Z1333 u10 10),Z5840,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u41 Z2084 41),Z6957,(R u41 Z2084 41),(R u41 Z2084 41)⟩,Z3056⟩,⟨⟨Z354,Z5138,Z354,Z354⟩,⟨(R u96 Z1547 96),Z6162,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2343 u77 77) u105 105),Z7170,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z736,Z5312,Z736,Z736⟩,⟨Z1765,(R (R Z6474 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z7491,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3506⟩,⟨⟨Z1036,Z5586,Z1036,Z1036⟩,⟨Z1956,Z6721,Z1956,Z1956⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7665 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4923,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,Z5872,Z1381,Z1381⟩,⟨Z2189,(R Z6986 u89 89),Z2189,Z2189⟩,Z3115⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5183,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1582 32),(R Z6278 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7338 u21 21) u75 75) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5453,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R Z6502 u89 89),Z1834,Z1834⟩,⟨Z2673,Z7537,Z2673,Z2673⟩,Z3564⟩,⟨⟨(R Z1144 u85 85),Z5689,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1984,(R Z6790 u77 77),Z1984,Z1984⟩,⟨Z2891,(R (R Z7687 u21 21) u85 85),Z2891,Z2891⟩,Z3827⟩⟩,⟨⟨⟨Z270,Z5053,Z270,Z270⟩,⟨(R u32 Z1432 32),Z5996,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2242,Z2242⟩,Z3176⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5236,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1636 32),Z6364,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R Z7374 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3397⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5529,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1864,Z6580,Z1864,Z1864⟩,⟨(R u53 Z2742 53),(R Z7582 u89 89),(R u53 Z2742 53),(R u53 Z2742 53)⟩,Z3639⟩,⟨⟨(R Z1195 u85 85),Z5720,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,(R (R Z6827 u21 21) u85 85),Z2009,Z2009⟩,⟨(R u121 Z2976 121),Z7739,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3858⟩⟩,⟨⟨⟨Z316,Z5072,Z316,Z316⟩,⟨(R Z1490 u21 21),Z6090,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2286 112),(R Z7125 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3233⟩,⟨⟨Z633,Z5266,Z633,Z633⟩,⟨(R u96 Z1656 96),Z6446,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z7430 u21 21) u77 77) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3451⟩,⟨⟨Z999,Z5568,Z999,Z999⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6672,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2787,(R (R Z7647 u21 21) u85 85),Z2787,Z2787⟩,Z3679⟩,⟨⟨(R u96 Z1236 96),Z5752,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6887,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7840,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4848,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1351,Z5855,Z1351,Z1351⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3078⟩,⟨⟨Z377,Z5142,Z377,Z377⟩,⟨(R u96 Z1559 96),(R Z6238 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z7299 u75 75) u77 77),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z740,Z5339,Z740,Z740⟩,⟨Z1796,(R (R Z6482 u21 21) u85 85),Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3515⟩,⟨⟨Z1095,Z5644,Z1095,Z1095⟩,⟨Z1960,(R Z6737 u89 89),Z1960,Z1960⟩,⟨Z2841,(R (R Z7675 u21 21) u85 85),Z2841,Z2841⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4932,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1408 u89 89),Z5942,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u41 Z2204 41),Z7010,(R u41 Z2204 41),(R u41 Z2204 41)⟩,(R u53 Z3125 53)⟩,⟨⟨(R u74 Z497 74),Z5189,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1603 96),(R Z6290 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3341⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5508,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1845,(R Z6524 u89 89),Z1845,Z1845⟩,⟨(R (R Z2677 u114 114) u115 115),Z7556,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3595⟩,⟨⟨Z1148,Z5694,Z1148,Z1148⟩,⟨Z1992,Z6796,Z1992,Z1992⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7697 u89 89),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3831⟩⟩,⟨⟨⟨Z293,Z5060,Z293,Z293⟩,⟨(R u96 Z1446 96),Z6014,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3182⟩,⟨⟨Z590,Z5253,Z590,Z590⟩,⟨(R u96 Z1643 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7399 u21 21) u77 77) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3427⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5537,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1870,Z6594,Z1870,Z1870⟩,⟨Z2749,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2749,Z2749⟩,Z3645⟩,⟨⟨Z1199,Z5733,Z1199,Z1199⟩,⟨Z2016,(R Z6833 u89 89),Z2016,Z2016⟩,⟨Z2984,Z7757,Z2984,Z2984⟩,Z3862⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5097,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6112 u77 77),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2305,Z7131,Z2305,Z2305⟩,Z3251⟩,⟨⟨(R Z640 u9 9),Z5280,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1723,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1723,Z1723⟩,⟨(R u48 Z2468 48),(R (R Z7434 u77 77) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3456⟩,⟨⟨Z1016,Z5574,Z1016,Z1016⟩,⟨Z1930,Z6686,Z1930,Z1930⟩,⟨Z2795,(R (R Z7651 u21 21) u85 85),Z2795,Z2795⟩,Z3684⟩,⟨⟨(R u96 Z1244 96),Z5767,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R Z6922 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z3029 121),Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30437 ok30437)
