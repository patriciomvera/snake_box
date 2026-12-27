import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s22029 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 8855419035764380090414) (lf 188431) (lf 188431)) (node (lf 12685107357) (lf 1126008769299300422) (lf 12685107357) (lf 12685107357)) (node (lf 17114587351) (lf 1071965570347876374) (lf 17114587351) (lf 17114587351)) (lf 3375445)) (node (node (lf 120409073885339) (lf 8855419053356566134862) (lf 120409073885339) (lf 120409073885339)) (node (lf 12101532535098593321030) (lf 127550328438796) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1957999) (lf 1071947978161569828) (lf 1957999) (lf 1957999)) (lf 8043618164838932889616)) (node (node (lf 15637749927) (lf 1157555955648282638) (lf 15637749927) (lf 15637749927)) (node (lf 5436416017) (lf 1125977980355772430) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 9224416963235979001894) (lf 69827109511255) (lf 69827109511255)) (lf 8043735265026314502172)) (node (node (lf 134153036562613) (lf 1157562553523453978) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711885015) (lf 127550328700948) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 8781695129655400267858) (lf 69826975227999) (lf 69826975227999)) (lf 7379517376979811090472))) (node (node (node (lf 42334217707533) (lf 9150485880549023481910) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325087) (lf 1157555961688080488) (lf 12819325087) (lf 12819325087)) (node (lf 2105565) (lf 1126035154961088534) (lf 2105565) (lf 2105565)) (lf 3457393)) (node (node (lf 990895282853224602) (lf 9372026973210245202010) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 119860593524939) (lf 108856349327372) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203773255855) (lf 127550328700964) (lf 140203773255855) (lf 140203773255855)) (lf 8043618169236979400728)) (node (node (lf 3020201997) (lf 141301337702420) (lf 3020201997) (lf 3020201997)) (node (lf 133605361377491) (lf 1125977980355887118) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117028513516011702) (lf 945864778902454322) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6641611579735509680158)) (node (node (lf 135252279746726) (lf 141301337702436) (lf 135252279746726) (lf 135252279746726)) (node (lf 104576584825608357357961242) (lf 84664811470870) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056893) (lf 9372026945722454507560))) (node (node (node (lf 927837191354318991) (lf 8043744288718243676218) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105535) (lf 747675606019325964) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 8781397861293667696666) (lf 66528037642281) (lf 66528037642281)) (lf 3506557)) (node (node (lf 270365) (lf 10804707340) (lf 270365) (lf 270365)) (node (lf 13960323274) (lf 78067741655054) (lf 13960323274) (lf 13960323274)) (node (lf 1153054011328954544) (lf 1126010965704917028) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 9150296715071022415900)) (node (node (lf 97318524477583) (lf 141300800765974) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206611) (lf 9076897040647423164430) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854496202495295672) (lf 1126030756914511922) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 8855256897381701435422)) (node (node (lf 16711622837) (lf 1157552658723962918) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 111055640756246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490065) (lf 7896044227642150830124))) (node (node (node (lf 47832447000599) (lf 8855419050058031251528) (lf 47832447000599) (lf 47832447000599)) (node (lf 1630279) (lf 2416099340) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 7748524308352129875994) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 6346391609265000529936)) (node (node (lf 3691372583) (lf 141302814277644) (lf 3691372583) (lf 3691372583)) (node (lf 131405532717255) (lf 1125977980355657742) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576213) (lf 909818389160558630) (lf 139104664576213) (lf 139104664576213)) (lf 6863008536317934354460)) (node (node (lf 16174686377) (lf 891797393312587802) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164807) (lf 108856349065236) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 1108016358136594500) (lf 2072701) (lf 2072701)) (lf 9298077834343338311710)) (node (node (lf 138001528610971) (lf 141300532297796) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832803997) (lf 1125991174495322134) (lf 14832803997) (lf 14832803997)) (lf 3359031) (lf 9150548925446248644652)))) (node (node (node (node (lf 581655) (lf 9372026949020989390894) (lf 581655) (lf 581655)) (node (lf 16980091037) (lf 1044946175029739594) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 1071967769371164694) (lf 778329) (lf 778329)) (lf 3539287)) (node (node (lf 119859250954395) (lf 9372062995410194464846) (lf 119859250954395) (lf 119859250954395)) (node (lf 14564270279) (lf 91264028819468) (lf 14564270279) (lf 14564270279)) (node (lf 69826438094895) (lf 4563812388) (lf 69826438094895) (lf 69826438094895)) (lf 6346382606463792283672)) (node (node (lf 376876) (lf 1157560353694859278) (lf 376876) (lf 376876)) (node (lf 16174948559) (lf 7748380186566983991310) (lf 16174948559) (lf 16174948559)) (node (lf 69277286588470) (lf 9076897053841562697766) (lf 69277286588470) (lf 69277286588470)) (lf 9150566931048665137180)) (node (node (lf 65424767508503) (lf 3355738145) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278219) (lf 909835981346619412) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711704186097745982) (lf 9224471046013926146158) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9297996775047603634216))) (node (node (node (lf 1171471) (lf 9150666024534118629430) (lf 1171471) (lf 1171471)) (node (lf 12819226783) (lf 1157562558757945448) (lf 12819226783) (lf 12819226783)) (node (lf 1777825) (lf 891797393312612378) (lf 1777825) (lf 1777825)) (lf 3375481)) (node (node (lf 34636696870935) (lf 9372063014101892137072) (lf 34636696870935) (lf 34636696870935)) (node (lf 1679437) (lf 135247849619468) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 137447141310500) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6346391615862070296604)) (node (node (lf 1540269) (lf 141297579147286) (lf 1540269) (lf 1540269)) (node (lf 133055538430163) (lf 1098956382189158414) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440393817) (lf 1107994367903711282) (lf 66528440393817) (lf 66528440393817)) (lf 9150368773764572102686)) (node (node (lf 8120639543) (lf 141303619682340) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 891797393312530454) (lf 121510733439131) (lf 121510733439131)) (lf 2105597) (lf 8855220876281263800364))) (node (node (node (lf 82209907429036952849072140) (lf 9150566947541339553850) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105533) (lf 945833992576417804) (lf 2105533) (lf 2105533)) (node (lf 65978214719528) (lf 84666959151130) (lf 65978214719528) (lf 65978214719528)) (lf 3408255)) (node (node (lf 1319069) (lf 10804822028) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 1107963581577723918) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 1099009158747635748) (lf 16846348531) (lf 16846348531)) (lf 6862963500321660567580)) (node (node (lf 131403384938639) (lf 141303216979990) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 111055640641556) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 909835981346619460) (lf 68727731871803) (lf 68727731871803)) (lf 7600896314765679738910)) (node (node (lf 4094124059) (lf 1125991177113255974) (lf 4094124059) (lf 4094124059)) (node (lf 8389369947) (lf 134148203511830) (lf 8389369947) (lf 8389369947)) (lf 3490073) (lf 7527172396562072010796))) (node (node (node (lf 84628054252200188107210772) (lf 8855365009061525962828) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5839118407) (lf 130849265860620) (lf 5839118407) (lf 5839118407)) (node (lf 16846282987) (lf 9224263834251578359834) (lf 16846282987) (lf 16846282987)) (lf 8043492064049366286352)) (node (node (lf 11678318759) (lf 141296773808142) (lf 11678318759) (lf 11678318759)) (node (lf 131406606491847) (lf 9002704740385986658318) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028021) (lf 1098969576328691750) (lf 139104933028021) (lf 139104933028021)) (lf 7822257242551085383708)) (node (node (lf 3892740147) (lf 909815645750247450) (lf 3892740147) (lf 3892740147)) (node (lf 1108007568621101266) (lf 137447141048340) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8389615677) (lf 8560235114981610897478) (lf 8389615677) (lf 8389615677)) (lf 8043735266125826129950)) (node (node (lf 1126004373065261210) (lf 141303216980036) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087639) (lf 115454224252950) (lf 6376087639) (lf 6376087639)) (lf 3375425) (lf 9150666019036560490540)))) (node (node (node (node (lf 1646737) (lf 8855355988668131672116) (lf 1646737) (lf 1646737)) (node (lf 8523341883) (lf 1157560357721391178) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 1071972167417741334) (lf 729121) (lf 729121)) (lf 3375457)) (node (node (lf 51129237069845) (lf 9298276022413756923988) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663051) (lf 1107976775717404684) (lf 1663051) (lf 1663051)) (node (lf 69276682272814) (lf 127550328553508) (lf 69276682272814) (lf 69276682272814)) (lf 6862900447727854010392)) (node (node (lf 3288703013) (lf 88521021014036) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 9076545759876487626766) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 111055641018418) (lf 140204444672215) (lf 140204444672215)) (lf 6862945487022662680606)) (node (node (lf 65425170161703) (lf 10805084196) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 1107994367903711252) (lf 52232909905947) (lf 52232909905947)) (lf 140204578824415) (lf 8855355982071061905448))) (node (node (node (lf 43432789811215) (lf 8043699252721969889338) (lf 43432789811215) (lf 43432789811215)) (node (lf 516145) (lf 1157562559160598638) (lf 516145) (lf 516145)) (node (lf 1925349) (lf 1071941381091786778) (lf 1925349) (lf 1925349)) (lf 3473785)) (node (node (lf 52231030431771) (lf 88521021857818) (lf 52231030431771) (lf 52231030431771)) (node (lf 6241755211) (lf 1107994367903711244) (lf 6241755211) (lf 6241755211)) (node (lf 7584211025) (lf 1098987168514752548) (lf 7584211025) (lf 7584211025)) (lf 6862900449926877265948)) (node (node (lf 3288719375) (lf 91270269943830) (lf 3288719375) (lf 3288719375)) (node (lf 51132995625029) (lf 9224263827654508593166) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 1071967769371164722) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7600869293167915466782)) (node (node (lf 3825541145) (lf 91262820859937) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855819) (lf 1071941381091704854) (lf 138003407855819) (lf 138003407855819)) (lf 3449251) (lf 7527082324569524437036))) (node (node (node (lf 936845490254913678) (lf 9298239979323086733370) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1450145) (lf 2416082956) (lf 1450145) (lf 1450145)) (node (lf 132506789388457) (lf 909811792090791962) (lf 132506789388457) (lf 132506789388457)) (lf 3539327)) (node (node (lf 28590255439909) (lf 17247535116) (lf 28590255439909) (lf 28590255439909)) (node (lf 61029271330891) (lf 747675606019391502) (lf 61029271330891) (lf 61029271330891)) (node (lf 2007157) (lf 909818389160411174) (lf 2007157) (lf 2007157)) (lf 9297933718055750565916)) (node (node (lf 3288719377) (lf 141304022384662) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 137447140933652) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277487677498) (lf 1107994367903711300) (lf 69277487677498) (lf 69277487677498)) (lf 8855274911780210950174)) (node (node (lf 8254906427) (lf 141300532297778) (lf 8254906427) (lf 8254906427)) (node (lf 6241820701) (lf 91264028819478) (lf 6241820701) (lf 6241820701)) (lf 3473693) (lf 9150503889449974857772))) (node (node (node (lf 1269787) (lf 8855401037858544992332) (lf 1269787) (lf 1269787)) (node (lf 14362935495) (lf 891797393312530444) (lf 14362935495) (lf 14362935495)) (node (lf 8389533773) (lf 9076870025646728658970) (lf 8389533773) (lf 8389533773)) (lf 9371657637358869921808)) (node (node (lf 31338833174565) (lf 747686058359308302) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 78069889269774) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 7748524314949199642662) (lf 139104664330421) (lf 139104664330421)) (lf 9150422815860589019164)) (node (node (lf 33538661834789) (lf 1157552657918656538) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401625) (lf 909818389160312852) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 9224317901636362715206) (lf 139105067245789) (lf 139105067245789)) (lf 9298140884738121613342)) (node (node (lf 4094124077) (lf 141304022384708) (lf 4094124077) (lf 4094124077)) (node (lf 8523604055) (lf 137447141163030) (lf 8523604055) (lf 8523604055)) (lf 3506497) (lf 9372080991117006307372)))) (node (node (node (node (lf 13490266257) (lf 9372026952319524274228) (lf 13490266257) (lf 13490266257)) (node (lf 4228243487) (lf 1157555960211685458) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 1126027458379579414) (lf 2105567) (lf 2105567)) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 9372026971011221946454) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6040420427) (lf 115454224252940) (lf 6040420427) (lf 6040420427)) (node (lf 140203907735727) (lf 137447141163044) (lf 140203907735727) (lf 140203907735727)) (lf 9297870665461944008728)) (node (node (lf 4094009357) (lf 17247387668) (lf 4094009357) (lf 4094009357)) (node (lf 6040485971) (lf 909805195020877838) (lf 6040485971) (lf 6040485971)) (node (lf 135805995245751) (lf 134148203774002) (lf 135805995245751) (lf 135805995245751)) (lf 8043555122140730982430)) (node (node (lf 135802505322663) (lf 108860308766756) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 1126010965704917012) (lf 50033349713947) (lf 50033349713947)) (lf 9445881521099197104318) (lf 8855419032465845207080))) (node (node (node (lf 113811198828687) (lf 8043708259921224646714) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564861) (lf 1157562559697469558) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 747682203894595610) (lf 16443580645) (lf 16443580645)) (lf 3391869)) (node (node (lf 999903581619609754) (lf 141303753916449) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 6241755205) (lf 1071972167417741324) (lf 6241755205) (lf 6241755205)) (node (lf 111225898279995991730552880) (lf 1044946171204288548) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7822131141761518780444)) (node (node (lf 7449468967) (lf 10805084182) (lf 7449468967) (lf 7449468967)) (node (lf 64327135043605) (lf 9076842997451894620174) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 1071972167417741362) (lf 136905641238713) (lf 136905641238713)) (lf 9150395795362336374814)) (node (node (lf 12416639145) (lf 141298384797734) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 91262015537174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3358983) (lf 9297969755648862617644))) (node (node (node (lf 46182978256917) (lf 8855355999663247949896) (lf 46182978256917) (lf 46182978256917)) (node (lf 46734412161093) (lf 108856348934156) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803241) (lf 1098962979258925082) (lf 136905372803241) (lf 136905372803241)) (lf 5829873768000938803216)) (node (node (lf 1368103) (lf 111061479538700) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 1044913185855029262) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329169461) (lf 1098969576328544294) (lf 68727329169461) (lf 68727329169461)) (lf 6862999529118679597084)) (node (node (lf 7583703057) (lf 88521021210650) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 945840589646282772) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372081034555501002938) (lf 1108000964973576260) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 8043681222930297585694)) (node (node (lf 67623924949019) (lf 141303216980018) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853197) (lf 1044926379994693654) (lf 14832853197) (lf 14832853197)) (lf 3490079) (lf 9371873825534146887724))) (node (node (node (lf 50031738740763) (lf 9298239989218691383372) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729796874311) (lf 3355738124) (lf 57729796874311) (lf 57729796874311)) (node (lf 8322416716) (lf 891803990382395428) (lf 8322416716) (lf 8322416716)) (lf 7822194185559232315408)) (node (node (lf 11879653543) (lf 1157533965415399438) (lf 11879653543) (lf 11879653543)) (node (lf 5436465225) (lf 1044913185855143950) (lf 5436465225) (lf 5436465225)) (node (lf 9150688575524852891828) (lf 9076707902657212792870) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7896125283639350624284)) (node (node (lf 64324987297813) (lf 1157559254988521498) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 108856349179924) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609204125884) (lf 9224471024023693590598) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 9372026940224896368670)) (node (node (lf 4094074909) (lf 1157552660871446598) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 130849266237462) (lf 8523603999) (lf 8523603999)) (lf 3457353) (lf 9371783754641110941742))))) (node (node (node (node (node (lf 319503) (lf 9298140893534214635566) (lf 319503) (lf 319503)) (node (lf 16980091067) (lf 1157562556476244038) (lf 16980091067) (lf 16980091067)) (node (lf 14967038111) (lf 1098987168514752534) (lf 14967038111) (lf 14967038111)) (lf 3391829)) (node (node (lf 102265185861787) (lf 9150666037728258162766) (lf 102265185861787) (lf 102265185861787)) (node (lf 128107132035271) (lf 130849265975308) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574799) (lf 1098969576328445988) (lf 69826572574799) (lf 69826572574799)) (lf 9298239956233342550032)) (node (node (lf 1044936280432255142) (lf 1098966829294845966) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7583965201) (lf 747675606824828942) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 9003083055948826001446) (lf 69827109511223) (lf 69827109511223)) (lf 8043744272225569259548)) (node (node (lf 1499191) (lf 91262015537185) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 130849266237460) (lf 14564384921) (lf 14564384921)) (node (lf 69826975227967) (lf 9076870056433054236754) (lf 69826975227967) (lf 69826975227967)) (lf 8855256902879259574312))) (node (node (node (lf 42334217805837) (lf 7822338321638029361206) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325179) (lf 1157559260223012968) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 747682203089272858) (lf 1810593) (lf 1810593)) (lf 3482023)) (node (node (lf 120958896832669) (lf 9298276025712291807322) (lf 120958896832669) (lf 120958896832669)) (node (lf 128656686547147) (lf 111055641018380) (lf 128656686547147) (lf 128656686547147)) (node (lf 1144046262788374734) (lf 130849266237476) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 9298077831044803428376)) (node (node (lf 12617908397) (lf 130852689133588) (lf 12617908397) (lf 12617908397)) (node (lf 1089990970954121427) (lf 891790796243107854) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1144050661371592886) (lf 1044943972181000242) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6862972508620426952734)) (node (node (lf 135252682399910) (lf 141302814277668) (lf 135252682399910) (lf 135252682399910)) (node (lf 104576584825608357357895706) (lf 747682203089190934) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056889) (lf 9298275998224501112872))) (node (node (node (lf 113261375897743) (lf 8855401027962940342330) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548473) (lf 78068681129996) (lf 1548473) (lf 1548473)) (node (lf 62129453998121) (lf 9002758790178584969242) (lf 62129453998121) (lf 62129453998121)) (lf 3539325)) (node (node (lf 270361) (lf 17247158284) (lf 270361) (lf 270361)) (node (lf 120960239378634) (lf 747675606019375118) (lf 120960239378634) (lf 120960239378634)) (node (lf 16577896691) (lf 1071972167417741348) (lf 16577896691) (lf 16577896691)) (lf 9297870667660967264284)) (node (node (lf 131403519221927) (lf 127554154201110) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854716114) (lf 84664140349460) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056315) (lf 1108019656671526962) (lf 2056315) (lf 2056315)) (lf 9297978755151535980574)) (node (node (lf 16711622825) (lf 1071947978161569825) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 115454224138262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833) (lf 8043618180232095678508))) (node (node (node (lf 5838725143) (lf 9298239987019668127816) (lf 5838725143) (lf 5838725143)) (node (lf 47834058006599) (lf 91262015422476) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992018976014504) (lf 8560181047596826542106) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 6641539514444890226704)) (node (node (lf 29689901285415) (lf 141303216979980) (lf 29689901285415) (lf 29689901285415)) (node (lf 113813078204559) (lf 693632410356760590) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 945847186716393510) (lf 139104664576181) (lf 139104664576181)) (lf 8043600157037493141532)) (node (node (lf 16174686353) (lf 891801247240732698) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 111055640756244) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389615733) (lf 1126030756914511940) (lf 8389615733) (lf 8389615733)) (lf 8043708244528061857822)) (node (node (lf 104466222637210) (lf 141300800766020) (lf 104466222637210) (lf 104466222637210)) (node (lf 16980353229) (lf 4563812374) (lf 16980353229) (lf 16980353229)) (lf 3359035) (lf 9298122878036193493036)))) (node (node (node (node (lf 581671) (lf 9372062977818008420398) (lf 581671) (lf 581671)) (node (lf 4228341815) (lf 1157552661139882058) (lf 4228341815) (lf 4228341815)) (node (lf 778321) (lf 1098989367538040854) (lf 778321) (lf 778321)) (lf 3359067)) (node (node (lf 119859250970779) (lf 9372081009808703979598) (lf 119859250970779) (lf 119859250970779)) (node (lf 15638012103) (lf 891803990382395404) (lf 15638012103) (lf 15638012103)) (node (lf 69276749652046) (lf 108856349179940) (lf 69276749652046) (lf 69276749652046)) (lf 6862891440528599253016)) (node (node (lf 475180) (lf 1125988427059118094) (lf 475180) (lf 475180)) (node (lf 14027432137) (lf 8560036925811680657422) (lf 14027432137) (lf 14027432137)) (node (lf 65978684325942) (lf 9224471006431507546150) (lf 65978684325942) (lf 65978684325942)) (lf 9298140883638609985564)) (node (node (lf 30239992635415) (lf 8657453092) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 945864778902454292) (lf 67626206978123) (lf 67626206978123)) (lf 115457138711701987074490430) (lf 9371783751342576058408))) (node (node (node (lf 2080514063) (lf 9372026953419035902006) (lf 2080514063) (lf 2080514063)) (node (lf 17114325167) (lf 1157559260625666158) (lf 17114325167) (lf 17114325167)) (node (lf 2105553) (lf 909811792090529818) (lf 2105553) (lf 2105553)) (lf 3408249)) (node (node (lf 52228882915351) (lf 9372081028500401651824) (lf 52228882915351) (lf 52228882915351)) (node (lf 5436448843) (lf 137447141310476) (lf 5436448843) (lf 5436448843)) (node (lf 1144045712696787118) (lf 909835981346619428) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 6420178592157042720796)) (node (node (lf 12617908397) (lf 10804822038) (lf 12617908397) (lf 12617908397)) (node (lf 133055538446547) (lf 1107963581578117134) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528440393785) (lf 1126008766681628722) (lf 66528440393785) (lf 66528440393785)) (lf 9297942726354516951070)) (node (node (lf 3825639465) (lf 141303753916452) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139083) (lf 909811792090447894) (lf 138003542139083) (lf 138003542139083)) (lf 2105593) (lf 9150368781461153497132))) (node (node (node (lf 10035389090458612408334) (lf 9298140900131284402234) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1515697) (lf 1125977980355592204) (lf 1515697) (lf 1515697)) (node (lf 61579698176040) (lf 891797393312727066) (lf 61579698176040) (lf 61579698176040)) (lf 3441023)) (node (node (lf 1319065) (lf 17247272972) (lf 1319065) (lf 1319065)) (node (lf 61028331806795) (lf 1125977980355641358) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 1126030756914511908) (lf 16577880275) (lf 16577880275)) (lf 7527046286976412385308)) (node (node (lf 1071961176731410598) (lf 134151224066070) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 65426915254355) (lf 115454224023572) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827243499579) (lf 945864778902454340) (lf 69827243499579) (lf 69827243499579)) (lf 7822257243650597011486)) (node (node (lf 67624059232283) (lf 1157562554328760358) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869853) (lf 135247849357334) (lf 6241869853) (lf 6241869853)) (lf 3522841) (lf 7896107278036934131756))) (node (node (node (lf 10330573028833030774806) (lf 9298086866831360507980) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 47284235075655) (lf 137447140933644) (lf 47284235075655) (lf 47284235075655)) (node (lf 16040943819) (lf 9003056027753991962650) (lf 16040943819) (lf 16040943819)) (lf 8855148803294062952464)) (node (node (lf 12215189671) (lf 725164211931660302) (lf 12215189671) (lf 12215189671)) (node (lf 122609439662223) (lf 9076491716680959082510) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 1107976775717650470) (lf 136905641074869) (lf 136905641074869)) (lf 7896044218846057807900)) (node (node (lf 3892756531) (lf 1157536165243994138) (lf 3892756531) (lf 3892756531)) (node (lf 1108007568621101254) (lf 91262820859924) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8389566557) (lf 8781596043866528170054) (lf 8389566557) (lf 8389566557)) (lf 8043744273325080887326)) (node (node (lf 137451571470490) (lf 141303619682372) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376087631) (lf 127550328553494) (lf 6376087631) (lf 6376087631)) (lf 3408193) (lf 9298239971626505338924)))) (node (node (node (node (lf 1384601) (lf 9298077846437966217268) (lf 1384601) (lf 1384601)) (node (lf 4228309039) (lf 1157562556744679498) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 1126015363751493654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408225)) (node (node (lf 33537051025421) (lf 8855419057754612645974) (lf 33537051025421) (lf 33537051025421)) (node (lf 50033081294923) (lf 4563812364) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735787) (lf 130849266090020) (lf 140203907735787) (lf 140203907735787)) (lf 8043492068447412797464)) (node (node (lf 401453) (lf 10804822036) (lf 401453) (lf 401453)) (node (lf 50033618231379) (lf 9224119712466432475150) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 115454224400434) (lf 140204444672183) (lf 140204444672183)) (lf 8043537107742221467678)) (node (node (lf 65424633159703) (lf 8657600548) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 1126008766681628692) (lf 52232909840411) (lf 52232909840411)) (lf 140204578824383) (lf 9298077839840896450600))) (node (node (node (lf 43433863553039) (lf 8855355991966666555450) (lf 43433863553039) (lf 43433863553039)) (node (lf 1056831) (lf 1157560360539963508) (lf 1056831) (lf 1056831)) (node (lf 1990885) (lf 1098962979258662938) (lf 1990885) (lf 1990885)) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 17247535137) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5167996941) (lf 1126008766681628684) (lf 5167996941) (lf 5167996941)) (node (lf 7584210993) (lf 1107994367903711268) (lf 7584210993) (lf 7584210993)) (lf 7379409283991684235292)) (node (node (lf 7449485359) (lf 91268122460182) (lf 7449485359) (lf 7449485359)) (node (lf 64327135158341) (lf 8781559984283183562766) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 1098989367538040882) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7822230222052832739358)) (node (node (lf 8120639529) (lf 141298384650278) (lf 8120639529) (lf 8120639529)) (node (lf 120410684874907) (lf 1098962979258581014) (lf 120410684874907) (lf 120410684874907)) (lf 3482023) (lf 7822230229749414133804))) (node (node (node (lf 29139004497941) (lf 9372026955618059157562) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105521) (lf 91262015406092) (lf 2105521) (lf 2105521)) (node (lf 136904835899593) (lf 945840589646626842) (lf 136904835899593) (lf 136904835899593)) (lf 5756068777307456864272)) (node (node (lf 2953117733) (lf 108856349040652) (lf 2953117733) (lf 2953117733)) (node (lf 61028197556239) (lf 78068681195534) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867093) (lf 945847186716246054) (lf 68727597867093) (lf 68727597867093)) (lf 6715398554930970476572)) (node (node (lf 3288702993) (lf 88521021095962) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003799) (lf 747682203089190932) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140459) (lf 945866977925742660) (lf 140204713140459) (lf 140204713140459)) (lf 9150422816960100646942)) (node (node (lf 67624193450011) (lf 141300800766002) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369933) (lf 891803990382395414) (lf 8389369933) (lf 8389369933)) (lf 3490077) (lf 9298077842039919706156))) (node (node (node (lf 32437673631771) (lf 9298122895628379537484) (lf 32437673631771) (lf 32437673631771)) (node (lf 14362984647) (lf 1044919782924828684) (lf 14362984647) (lf 14362984647)) (node (lf 8389533741) (lf 9224480007033692536858) (lf 8389533741) (lf 8389533741)) (lf 6641602564839673528336)) (node (node (lf 57727112241189) (lf 88520215904270) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 891790796242845710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298276040563618513108) (lf 9224263840848648126502) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 9297996768450533867548)) (node (node (lf 29140480991253) (lf 1071945232335880218) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 1107976775717404692) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 9076843028238220197958) (lf 139105067245757) (lf 139105067245757)) (lf 9371927861033094037534)) (node (node (lf 4094124061) (lf 1157536168196784198) (lf 4094124061) (lf 4094124061)) (node (lf 6376054815) (lf 108856349327382) (lf 6376054815) (lf 6376054815)) (lf 3522881) (lf 8043618181331607306286)))) (node (node (node (node (lf 109962438312080) (lf 8043618185729653817398) (lf 109962438312080) (lf 109962438312080)) (node (lf 8523341871) (lf 1157559258746617938) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 1126030756914511894) (lf 1826977) (lf 1826977)) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 9298276023513268551766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6040436811) (lf 134148203626508) (lf 6040436811) (lf 6040436811)) (node (lf 132507191861423) (lf 108856349327396) (lf 132507191861423) (lf 132507191861423)) (lf 6862963498122637312024)) (node (node (lf 499757) (lf 17247535124) (lf 499757) (lf 499757)) (node (lf 6040502355) (lf 1044913185855258638) (lf 6040502355) (lf 6040502355)) (node (lf 140204310192311) (lf 135247849619506) (lf 140204310192311) (lf 140204310192311)) (lf 9150359766565317345310)) (node (node (lf 104465954168998) (lf 141300532297764) (lf 104465954168998) (lf 104465954168998)) (node (lf 67626072694811) (lf 1108016358136594452) (lf 67626072694811) (lf 67626072694811)) (lf 9445881518900173848766) (lf 9298140890235679752232))) (node (node (node (lf 95668115996815) (lf 9298086856935755857978) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564857) (lf 78066667864076) (lf 1564857) (lf 1564857)) (node (lf 16376463589) (lf 747682205102555162) (lf 16376463589) (lf 16376463589)) (lf 3416479)) (node (node (lf 999903581619609742) (lf 137449759055994) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5167947789) (lf 1126015363751493644) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731804368) (lf 1071967769371164708) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 7895918118056491204636)) (node (node (lf 7449600047) (lf 108862456250390) (lf 7449600047) (lf 7449600047)) (node (lf 102762089264516544363790356) (lf 9224416950041839468558) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302812360920) (lf 1071984262045827122) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9297969747952281223198)) (node (node (lf 12416639129) (lf 1157536166049300518) (lf 12416639129) (lf 12416639129)) (node (lf 8191345281055680184474) (lf 3355738134) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3383707) (lf 8855256905078282829868))) (node (node (node (lf 2080579607) (lf 9298077857433082495048) (lf 2080579607) (lf 2080579607)) (node (lf 5100863557) (lf 111055640625164) (lf 5100863557) (lf 5100863557)) (node (lf 132506789159081) (lf 1107970178647883802) (lf 132506789159081) (lf 132506789159081)) (lf 6346382602065745772560)) (node (node (lf 30239724216359) (lf 141300800765964) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 1071934784021905422) (lf 131405666967751) (lf 131405666967751)) (node (lf 68177774944340) (lf 1107976775717503014) (lf 68177774944340) (lf 68177774944340)) (lf 7527082315773431414812)) (node (node (lf 11879702673) (lf 141297579343898) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415315) (lf 91262015537172) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372081034554964132026) (lf 1126015363751493700) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 7822338308443889827870)) (node (node (lf 8254873627) (lf 141303619682354) (lf 8254873627) (lf 8254873627)) (node (lf 16980353243) (lf 1071947978161569814) (lf 16980353243) (lf 16980353243)) (lf 3424553) (lf 9150539918246993887276))) (node (node (node (lf 49481915809819) (lf 9372026965513663807564) (lf 49481915809819) (lf 49481915809819)) (node (lf 57729796874309) (lf 4563697676) (lf 57729796874309) (lf 57729796874309)) (node (lf 8322416684) (lf 909818389160312868) (lf 8322416684) (lf 8322416684)) (lf 8043555114444149587984)) (node (node (lf 128104984289447) (lf 945844441963970574) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465169) (lf 1071934784022020110) (lf 5436465169) (lf 5436465169)) (node (lf 9298262528114529304756) (lf 8560235097389424853030) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 8043699236229295472668)) (node (node (lf 12617973941) (lf 1107974029354909722) (lf 12617973941) (lf 12617973941)) (node (lf 8120901657) (lf 111055640870932) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 8560235117180634153034) (lf 2089087) (lf 2089087)) (lf 9298275992726942973982)) (node (node (lf 8389107765) (lf 1157555959406379078) (lf 8389107765) (lf 8389107765)) (node (lf 14967070935) (lf 135247849619478) (lf 14967070935) (lf 14967070935)) (lf 3359055) (lf 9298077843139431333934))))) (node (node (node (node (node (lf 581647) (lf 9150666020136072118318) (lf 581647) (lf 581647)) (node (lf 12685058221) (lf 945866983227408458) (lf 12685058221) (lf 12685058221)) (node (lf 17114587343) (lf 1126008766681628694) (lf 17114587343) (lf 17114587343)) (lf 3424597)) (node (node (lf 119857371906203) (lf 9298239990318203011150) (lf 119857371906203) (lf 119857371906203)) (node (lf 14027399367) (lf 134148203511820) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 1107976775717404708) (lf 69826572574767) (lf 69826572574767)) (lf 9372026932528314974224)) (node (node (lf 3959808045) (lf 1157559254183215118) (lf 3959808045) (lf 3959808045)) (node (lf 14027448525) (lf 747675608032788494) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 9076870032243798425638) (lf 69826975031351) (lf 69826975031351)) (lf 8855401011470265925660)) (node (node (lf 65424767508531) (lf 91268122460196) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564368585) (lf 134148203773972) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634747966) (lf 9224444009022999085138) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 9150404808059149271080))) (node (node (node (lf 41784394776589) (lf 7896125297933001785398) (lf 41784394776589) (lf 41784394776589)) (node (lf 12819292319) (lf 1157560359734657128) (lf 12819292319) (lf 12819292319)) (node (lf 1777873) (lf 84665751076890) (lf 1777873) (lf 1777873)) (lf 3506545)) (node (node (lf 1302559) (lf 9372063002007264231514) (lf 1302559) (lf 1302559)) (node (lf 128657491853515) (lf 115454224400396) (lf 128657491853515) (lf 128657491853515)) (node (lf 1144046262788374702) (lf 134148203773988) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9372026936926361485336)) (node (node (lf 1441965) (lf 141303619682324) (lf 1441965) (lf 1441965)) (node (lf 119861130461395) (lf 945833992576860174) (lf 119861130461395) (lf 119861130461395)) (node (lf 2039929) (lf 1071965570347876402) (lf 2039929) (lf 2039929)) (lf 8043564129339985739806)) (node (node (lf 3825655861) (lf 141303216980004) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 84665750994966) (lf 121510733439179) (lf 121510733439179)) (lf 1056881) (lf 9372062974519473537064))) (node (node (node (lf 1187857) (lf 9298122885732774887482) (lf 1187857) (lf 1187857)) (node (lf 1548465) (lf 78069889089548) (lf 1548465) (lf 1548465)) (node (lf 66527500509225) (lf 9076545766473557393434) (lf 66527500509225) (lf 66527500509225)) (lf 3359103)) (node (node (lf 270353) (lf 88521021014028) (lf 270353) (lf 270353)) (node (lf 14765629642) (lf 891790796242714638) (lf 14765629642) (lf 14765629642)) (node (lf 16846332147) (lf 1126015363751493668) (lf 16846332147) (lf 16846332147)) (lf 9371657643955939688476)) (node (node (lf 105015105872015) (lf 141302814277654) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960776315090) (lf 2416099348) (lf 120960776315090) (lf 120960776315090)) (node (lf 69827377979483) (lf 1126034055449444402) (lf 69827377979483) (lf 69827377979483)) (lf 7379535385880762466334)) (node (node (lf 1531963) (lf 1157555957258895398) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 127550328438806) (lf 6241869909) (lf 6241869909)) (lf 3408153) (lf 8855274919476792344620))) (node (node (node (lf 47832447049751) (lf 9372026963314640552008) (lf 47832447049751) (lf 47832447049751)) (node (lf 5302198343) (lf 3355623436) (lf 5302198343) (lf 5302198343)) (node (lf 1117020815994978472) (lf 9002902905366661087258) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 6862900443329807499280)) (node (node (lf 100617059377319) (lf 141303753916428) (lf 100617059377319) (lf 100617059377319)) (node (lf 122609439694991) (lf 693632412504244238) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028069) (lf 1044926379994939430) (lf 139104933028069) (lf 139104933028069)) (lf 7527109337371195686940)) (node (node (lf 32439284441139) (lf 891797397272313882) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571270) (lf 130849265975316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084797) (lf 7748542346939895201862) (lf 68727732084797) (lf 68727732084797)) (lf 9150512888952648220702)) (node (node (lf 137451705696443) (lf 141301337702468) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832738461) (lf 108856349179926) (lf 14832738461) (lf 14832738461)) (lf 3391803) (lf 9371909854331165917228)))) (node (node (node (node (lf 1179981587828359182) (lf 8043618184630142189620) (lf 1179981587828359182) (lf 1179981587828359182)) (node (lf 4228341807) (lf 1157555959674814538) (lf 4228341807) (lf 4228341807)) (node (lf 761945) (lf 1107996566926999574) (lf 761945) (lf 761945)) (lf 3490139)) (node (node (lf 15944730714125) (lf 9298239993616737894484) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077641) (lf 909818389160312844) (lf 15638077641) (lf 15638077641)) (node (lf 69276749652014) (lf 111055640870948) (lf 69276749652014) (lf 69276749652014)) (lf 7526974227183351070744)) (node (node (lf 475182) (lf 1157562552718147598) (lf 475182) (lf 475182)) (node (lf 16174948553) (lf 8781397854696597929998) (lf 16174948553) (lf 16174948553)) (node (lf 69277219209270) (lf 9224480013630762303526) (lf 69277219209270) (lf 69277219209270)) (lf 9371927859933582409756)) (node (node (lf 65424633258023) (lf 17247387684) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978075) (lf 1071965570347876372) (lf 67626206978075) (lf 67626206978075)) (lf 140204578889967) (lf 7896107275837910876200))) (node (node (node (lf 5301739535) (lf 9372080996614564446262) (lf 5301739535) (lf 5301739535)) (node (lf 17114325151) (lf 1157560360137310318) (lf 17114325151) (lf 17114325151)) (node (lf 1712289) (lf 945840589646364698) (lf 1712289) (lf 1712289)) (lf 3424633)) (node (node (lf 34636696870927) (lf 88520216551438) (lf 34636696870927) (lf 34636696870927)) (node (lf 5167996997) (lf 909835981346619404) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 945864778902454308) (lf 1974385) (lf 1974385)) (lf 6641539521041959993372)) (node (node (lf 1433647) (lf 17247272982) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 7453376396575170412558) (lf 1744981) (lf 1744981)) (node (lf 66528440295513) (lf 945866977925742642) (lf 66528440295513) (lf 66528440295513)) (lf 9371729702649489375262)) (node (node (lf 3825639449) (lf 137449758998564) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 945840589646282774) (lf 122610245066955) (lf 122610245066955)) (lf 2105585) (lf 9297942734051098345516))) (node (node (node (lf 10035389090458612408332) (lf 9371927876426256826426) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1515681) (lf 1476558860) (lf 1515681) (lf 1515681)) (node (lf 65977744687144) (lf 1044919782925025306) (lf 65977744687144) (lf 65977744687144)) (lf 3473791)) (node (node (lf 1319057) (lf 10804936716) (lf 1319057) (lf 1319057)) (node (lf 61028197556295) (lf 693632409685639182) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 91264028917798) (lf 16846315731) (lf 16846315731)) (lf 8043555121041219354652)) (node (node (lf 1071961176731410574) (lf 141303753916438) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 65427317907539) (lf 130849265860628) (lf 65427317907539) (lf 65427317907539)) (node (lf 69277555056698) (lf 1044943972181000260) (lf 69277555056698) (lf 69277555056698)) (lf 7896044219945569435678)) (node (node (lf 4228341811) (lf 17247535154) (lf 4228341811) (lf 4228341811)) (node (lf 6241820749) (lf 137447141048342) (lf 6241820749) (lf 6241820749)) (lf 3391773) (lf 7600977387255553949740))) (node (node (node (lf 10330573028833030774804) (lf 7896161338824648720460) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 118211393167559) (lf 84664811470860) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 9076843004048964386842) (lf 16846250187) (lf 16846250187)) (lf 9150296708473952649232)) (node (node (lf 12215238823) (lf 1157509776159227918) (lf 12215238823) (lf 12215238823)) (node (lf 131405532684431) (lf 747675606019506190) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461525) (lf 1125991174495567910) (lf 139104664461525) (lf 139104664461525)) (lf 8043618171436002656284)) (node (node (lf 1482805) (lf 1157540563290570778) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 91264028819476) (lf 5973401685) (lf 5973401685)) (node (lf 8389566525) (lf 9002956972751445442630) (lf 8389566525) (lf 8389566525)) (lf 8855419026968287068190)) (node (node (lf 137451705688218) (lf 141303753916484) (lf 137451705688218) (lf 137451705688218)) (node (lf 8523604059) (lf 130849266090006) (lf 8523604059) (lf 8523604059)) (lf 3440961) (lf 9372026947921477763116)))) (node (node (node (node (lf 1646761) (lf 8855419039062914973748) (lf 1646761) (lf 1646761)) (node (lf 4228309023) (lf 1157552661676752978) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 1071984262045827094) (lf 1827037) (lf 1827037)) (lf 3440993)) (node (node (lf 51129237069837) (lf 9150666042126304673878) (lf 51129237069837) (lf 51129237069837)) (node (lf 49483258363979) (lf 108856349179916) (lf 49483258363979) (lf 49483258363979)) (node (lf 132507192090799) (lf 134148203626532) (lf 132507192090799) (lf 132507192090799)) (lf 8855148807692109463576)) (node (node (lf 3020201997) (lf 17247272980) (lf 3020201997) (lf 3020201997)) (node (lf 49483795300435) (lf 78069889384462) (lf 49483795300435) (lf 49483795300435)) (node (lf 136905775308983) (lf 127550328700978) (lf 136905775308983) (lf 136905775308983)) (lf 6862963501421172195358)) (node (node (lf 93696104730989123407855638) (lf 17247535140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626341195803) (lf 945866977925742612) (lf 67626341195803) (lf 67626341195803)) (lf 9445881521099734106334) (lf 8855401018067335692328))) (node (node (node (lf 5301985295) (lf 9150503897146556252218) (lf 5301985295) (lf 5301985295)) (node (lf 466993) (lf 1157562559563251828) (lf 466993) (lf 466993)) (node (lf 1990891) (lf 1107970178647621658) (lf 1990891) (lf 1990891)) (lf 3539321)) (node (node (lf 105014032031887) (lf 141300800765985) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436448837) (lf 945866977925742604) (lf 5436448837) (lf 5436448837)) (node (lf 7584161873) (lf 1126008766681628708) (lf 7584161873) (lf 7584161873)) (lf 7526983236581629083676)) (node (node (lf 4228243495) (lf 141298384551958) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 9076707889463073259534) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 1107996566926999602) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043591150937750011934)) (node (node (lf 8120639513) (lf 91264028819489) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855771) (lf 1107970178647539734) (lf 138003407855771) (lf 138003407855771)) (lf 3514795) (lf 8855247897879028072492))) (node (node (node (lf 46731190542357) (lf 9298276008120105762874) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105505) (lf 3355607052) (lf 2105505) (lf 2105505)) (node (lf 128108474212521) (lf 1044919782925172762) (lf 128108474212521) (lf 128108474212521)) (lf 6346364587667236257808)) (node (node (lf 3489988645) (lf 108860308766732) (lf 3489988645) (lf 3489988645)) (node (lf 100949364644900102929432590) (lf 78069889155086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867061) (lf 1044926379994791974) (lf 68727597867061) (lf 68727597867061)) (lf 6862972507520915324956)) (node (node (lf 3288670225) (lf 141297579229210) (lf 3288670225) (lf 3288670225)) (node (lf 65426780905495) (lf 84665750994964) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034555501134042) (lf 1107996566926999620) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9297996769550045495326)) (node (node (lf 3959840795) (lf 141301337702450) (lf 3959840795) (lf 3959840795)) (node (lf 8389369885) (lf 909818389160312854) (lf 8389369885) (lf 8389369885)) (lf 3522845) (lf 9371864818334892130348))) (node (node (node (lf 50029859676187) (lf 8855419052257054507084) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 1071941381091704844) (lf 1646665) (lf 1646665)) (node (lf 7583932461) (lf 91262820859940) (lf 7583932461) (lf 7583932461)) (lf 6862963493724590800912)) (node (node (lf 57727649128485) (lf 141296774037518) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125265038) (lf 909805195020763150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298276040563618513076) (lf 7748542329347709157414) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9371783744745506291740)) (node (node (lf 64324987412517) (lf 1157555956453589018) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 1125991174495322132) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975676) (lf 9076870049835984470086) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9150666011339979096094)) (node (node (lf 8389107771) (lf 945864784204152902) (lf 8389107771) (lf 8389107771)) (node (lf 8523604047) (lf 115454224400406) (lf 8523604047) (lf 8523604047)) (lf 3547567) (lf 8855274920576303972398)))) (node (node (node (node (lf 24740957921293) (lf 9371783759039157452854) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341855) (lf 1157560358258262098) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 1108019656671526934) (lf 1810649) (lf 1810649)) (lf 3539297)) (node (node (lf 103364831715482) (lf 9150666044325327929434) (lf 103364831715482) (lf 103364831715482)) (node (lf 120410416455883) (lf 135247849472012) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485231) (lf 111055641018404) (lf 140203773485231) (lf 140203773485231)) (lf 7527046284777389129752)) (node (node (lf 368653) (lf 111061479538708) (lf 368653) (lf 368653)) (node (lf 120410953392339) (lf 1071934784022134798) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822294) (lf 137447141310514) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9297933719155262193694)) (node (node (lf 1107989974287311014) (lf 111061479538724) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072629275) (lf 1126030756914511892) (lf 67626072629275) (lf 67626072629275)) (lf 2105473) (lf 9371927866530652176424))) (node (node (node (lf 113260302041231) (lf 8043735281518988918842) (lf 113260302041231) (lf 113260302041231)) (node (lf 1564849) (lf 693632409685573644) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 7305658335394219212826) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 1318945) (lf 88520215609356) (lf 1318945) (lf 1318945)) (node (lf 120960239378634) (lf 1108016358136594444) (lf 120960239378634) (lf 120960239378634)) (node (lf 1153054011731804336) (lf 1098989367538040868) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 8043492070646436053020)) (node (node (lf 7449468943) (lf 141300532297750) (lf 7449468943) (lf 7449468943)) (node (lf 102762974726248130400632852) (lf 9076870019049658892302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812229816) (lf 1099009158747635762) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6863008537417445982238)) (node (node (lf 16711622839) (lf 945847186716147745) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 4563697686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913) (lf 9371765739143089799212))) (node (node (node (lf 30238650343447) (lf 8855401035659521736776) (lf 30238650343447) (lf 30238650343447)) (node (lf 5637734469) (lf 134148203380748) (lf 5637734469) (lf 5637734469)) (node (lf 136904835670185) (lf 1125984577425801242) (lf 136904835670185) (lf 136904835670185)) (lf 6862891436130552741904)) (node (node (lf 3154452519) (lf 115459526115340) (lf 3154452519) (lf 3154452519)) (node (lf 114912858267791) (lf 1098956382188781582) (lf 114912858267791) (lf 114912858267791)) (node (lf 65978550091828) (lf 1125991174495420454) (lf 65978550091828) (lf 65978550091828)) (lf 8043591149838238384156)) (node (node (lf 16174686383) (lf 88521021358106) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 3355738132) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298289549712696230074) (lf 1071984262045827140) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 8043699237328807100446)) (node (node (lf 94905178124558541550665754) (lf 141303753916466) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832804045) (lf 1098969576328445974) (lf 14832804045) (lf 14832804045)) (lf 3522857) (lf 9298113870836938735660))) (node (node (node (lf 102815008792731) (lf 9298276018015710412876) (lf 102815008792731) (lf 102815008792731)) (node (lf 99135754527527676485877828) (lf 108856349065228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7516815404) (lf 945847186716147748) (lf 7516815404) (lf 7516815404)) (lf 8855211853688846254096)) (node (node (lf 12416524455) (lf 1157540562485264398) (lf 12416524455) (lf 12416524455)) (node (lf 5436448841) (lf 1098956382188896270) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040562678857908) (lf 9224317884044176670758) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 9298077833243826683932)) (node (node (lf 134153036562613) (lf 1157560354500165658) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384981) (lf 137447141163028) (lf 14564384981) (lf 14564384981)) (node (lf 69827243729007) (lf 9076843030437243453514) (lf 69827243729007) (lf 69827243729007)) (lf 9372080983420424912926)) (node (node (lf 8389107757) (lf 1157559257941311558) (lf 8389107757) (lf 8389107757)) (node (lf 14967070927) (lf 137447141310486) (lf 14967070927) (lf 14967070927)) (lf 3457359) (lf 9150512897748741242926))))) (node (node (node (node (node (lf 319511) (lf 9298239972726016966702) (lf 319511) (lf 319511)) (node (lf 16980091061) (lf 1157540566511796298) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 945866977925742614) (lf 17114587295) (lf 17114587295)) (lf 3424599)) (node (node (lf 981886983952629915) (lf 9372026966613175435342) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 128107668906183) (lf 91262820859916) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856700463) (lf 1125991174495322148) (lf 62129856700463) (lf 62129856700463)) (lf 5829873772398985314328)) (node (node (lf 3892690988) (lf 1107974028549603342) (lf 3892690988) (lf 3892690988)) (node (lf 14027448521) (lf 7305658328797149446158) (lf 14027448521) (lf 14027448521)) (node (lf 69277286588502) (lf 9224443984833743274022) (lf 69277286588502) (lf 69277286588502)) (lf 8855419025868775440412)) (node (node (lf 65424767508519) (lf 141298384551972) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 137447141310484) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 9076897093423981297774) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8043618178033072422952))) (node (node (node (lf 41784394874893) (lf 8855419040162426601526) (lf 41784394874893) (lf 41784394874893)) (node (lf 17114325175) (lf 1126027460996972648) (lf 17114325175) (lf 17114325175)) (node (lf 2105561) (lf 84666959036442) (lf 2105561) (lf 2105561)) (lf 3539313)) (node (node (lf 17044242358287) (lf 9298276037806919712880) (lf 17044242358287) (lf 17044242358287)) (node (lf 128657491869899) (lf 130849266237452) (lf 128657491869899) (lf 128657491869899)) (node (lf 1080995317913600174) (lf 135247849619492) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 6198817663272125448220)) (node (node (lf 12617908397) (lf 141304022384660) (lf 12617908397) (lf 12617908397)) (node (lf 133055269994707) (lf 1044913185855406094) (lf 133055269994707) (lf 133055269994707)) (node (lf 66528440393833) (lf 1098987168514752562) (lf 66528440393833) (lf 66528440393833)) (lf 8855220868584682405918)) (node (node (lf 3825655833) (lf 134148203511841) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 84666958954518) (lf 138003542139091) (lf 138003542139091)) (lf 2105599) (lf 7600842279266732589100))) (node (node (node (lf 10035389081661512728588) (lf 8855419042361449857082) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1548449) (lf 891790796242665484) (lf 1548449) (lf 1548449)) (node (lf 65978214719560) (lf 9224119719063502241818) (lf 65978214719560) (lf 65978214719560)) (lf 3383707)) (node (node (lf 1319071) (lf 2416189452) (lf 1319071) (lf 1319071)) (node (lf 14765654221) (lf 909805195020632078) (lf 14765654221) (lf 14765654221)) (node (lf 16443662547) (lf 1071984262045827108) (lf 16443662547) (lf 16443662547)) (lf 8043537106642709839900)) (node (node (lf 131404458746023) (lf 130852689133590) (lf 131404458746023) (lf 131404458746023)) (node (lf 134155184308437) (lf 91262015422484) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827377979451) (lf 1126035154961088562) (lf 69827377979451) (lf 69827377979451)) (lf 7527109338470707314718)) (node (node (lf 4094124083) (lf 1157560355305472038) (lf 4094124083) (lf 4094124083)) (node (lf 6241869901) (lf 130849265975318) (lf 6241869901) (lf 6241869901)) (lf 3424537) (lf 9297996777246626889772))) (node (node (node (lf 5838921751) (lf 9372062992111659581512) (lf 5838921751) (lf 5838921751)) (node (lf 5839069255) (lf 108856348950540) (lf 5839069255) (lf 5839069255)) (node (lf 1117024664621220008) (lf 9076689881661633511450) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7526983229984559317008)) (node (node (lf 100067236446375) (lf 88520215674894) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405532717199) (lf 8559982882616152113166) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028053) (lf 1071947978161815590) (lf 139104933028053) (lf 139104933028053)) (lf 7600896313666168111132)) (node (node (lf 3624304691) (lf 1157533966220705818) (lf 3624304691) (lf 3624304691)) (node (lf 999917878962176198) (lf 134148203511828) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8389615709) (lf 9002920943954426413126) (lf 8389615709) (lf 8389615709)) (lf 9298086841542593069086)) (node (node (lf 1126004373065261210) (lf 141302814277700) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353181) (lf 111055640870934) (lf 16980353181) (lf 16980353181)) (lf 3522875) (lf 9298140892434703007788)))) (node (node (node (node (lf 1384593) (lf 7822338320538517733428) (lf 1384593) (lf 1384593)) (node (lf 4228341791) (lf 1157559258209747018) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 1126010965704917014) (lf 1056857) (lf 1056857)) (lf 3539291)) (node (node (lf 33537051025429) (lf 9372026969911710318676) (lf 33537051025429) (lf 33537051025429)) (node (lf 1044953874766045382) (lf 945847186716147724) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61580100878382) (lf 115454224252964) (lf 61580100878382) (lf 61580100878382)) (lf 8043483061248158040088)) (node (node (lf 1417261) (lf 10804707348) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 9002758783581515202574) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538391) (lf 108856349327410) (lf 136905775538391) (lf 136905775538391)) (lf 9372026939125384740892)) (node (node (lf 65424633258007) (lf 4563697697) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232909905995) (lf 1098987168514752532) (lf 52232909905995) (lf 52232909905995)) (lf 140204578889919) (lf 9371846801737359360040))) (node (node (node (lf 25840603766799) (lf 8043681238323460374586) (lf 25840603766799) (lf 25840603766799)) (node (lf 516153) (lf 1126030759531855982) (lf 516153) (lf 516153)) (node (lf 9445732885817342951584) (lf 1044919782924910618) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251)) (node (node (lf 52228882915343) (lf 10805583892) (lf 52228882915343) (lf 52228882915343)) (node (lf 42336231399437) (lf 1044943972181000204) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 1071965570347876388) (lf 7584211049) (lf 7584211049)) (lf 6715326497336932417564)) (node (node (lf 3288719399) (lf 91262015512598) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369477) (lf 7748524301755060109326) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440295481) (lf 1044946171204288562) (lf 66528440295481) (lf 66528440295481)) (lf 6862999530218191224862)) (node (node (lf 8120639541) (lf 141304022384676) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356819) (lf 1044919782924828694) (lf 138003676356819) (lf 138003676356819)) (lf 3416479) (lf 9371729710346070769708))) (node (node (node (lf 14026940559) (lf 9150666026733141884986) (lf 14026940559) (lf 14026940559)) (node (lf 2105529) (lf 84664140333068) (lf 2105529) (lf 2105529)) (node (lf 132506789388489) (lf 891797393312874522) (lf 132506789388489) (lf 132506789388489)) (lf 3506559)) (node (node (lf 29140078370853) (lf 10805084172) (lf 29140078370853) (lf 29140078370853)) (node (lf 43435743043599) (lf 78067741671438) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126035163149394130) (lf 891803990382493734) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 8855211860285916020764)) (node (node (lf 3288719401) (lf 137449758998550) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003847) (lf 135247849242644) (lf 65426781003847) (lf 65426781003847)) (node (lf 68177976049722) (lf 1071965570347876420) (lf 68177976049722) (lf 68177976049722)) (lf 8043618172535514284062)) (node (node (lf 4228341787) (lf 108862456250418) (lf 4228341787) (lf 4228341787)) (node (lf 8389369941) (lf 91262820859926) (lf 8389369941) (lf 8389369941)) (lf 3440925) (lf 8855355984270085161004))) (node (node (node (lf 118759605141657) (lf 9298113888429124780108) (lf 118759605141657) (lf 118759605141657)) (node (lf 13826064583) (lf 84666958954508) (lf 13826064583) (lf 13826064583)) (node (lf 137454927306954) (lf 9003083049351756234778) (lf 137454927306954) (lf 137454927306954)) (lf 9297870661063897497616)) (node (node (lf 1384489) (lf 88520215789582) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 78068681310222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664461493) (lf 7453376409769309945894) (lf 139104664461493) (lf 139104664461493)) (lf 8855274910680699322396)) (node (node (lf 31339638579237) (lf 1044923634571608090) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901719) (lf 891803990382395412) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 9076743949046417866822) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9150566932148176764958)) (node (node (lf 4094124085) (lf 137449758998596) (lf 4094124085) (lf 4094124085)) (node (lf 6376087583) (lf 134148203626518) (lf 6376087583) (lf 6376087583)) (lf 3473729) (lf 9298276000423524368428)))) (node (node (node (node (lf 13490135185) (lf 9298239976024551850036) (lf 13490135185) (lf 13490135185)) (node (lf 8523341879) (lf 1071972167417741345) (lf 8523341879) (lf 8523341879)) (node (lf 1827025) (lf 1108013059601661974) (lf 1827025) (lf 1827025)) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 9298239994716249522262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5235114059) (lf 111055640870924) (lf 5235114059) (lf 5235114059)) (node (lf 140203907735759) (lf 135247849472036) (lf 140203907735759) (lf 140203907735759)) (lf 9150296712871999160344)) (node (node (lf 368677) (lf 10804936724) (lf 368677) (lf 368677)) (node (lf 5772050515) (lf 891790796242960398) (lf 5772050515) (lf 5772050515)) (node (lf 140204310421719) (lf 130849266237490) (lf 140204310421719) (lf 140204310421719)) (lf 7527046288075924013086)) (node (node (lf 135802102669479) (lf 108856349065249) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 1098989367538040852) (lf 67626072694859) (lf 67626072694859)) (lf 9445881521099733975230) (lf 9150548923247225389096))) (node (node (node (lf 113810124972175) (lf 9298077849736501100602) (lf 113810124972175) (lf 113810124972175)) (node (lf 96718788214909369626001440) (lf 1126035157578367094) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16242262244) (lf 1125984577425539098) (lf 16242262244) (lf 16242262244)) (lf 3375485)) (node (node (lf 122606218076303) (lf 141302814277665) (lf 122606218076303) (lf 122606218076303)) (node (lf 44535388872717) (lf 1107996566926999564) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161841) (lf 945866977925742628) (lf 7584161841) (lf 7584161841)) (lf 7600770212876601507868)) (node (node (lf 3154436111) (lf 17247387670) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158293) (lf 8560235084195285319694) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 1044950569250865202) (lf 136905775554793) (lf 136905775554793)) (lf 8855247890182446678046)) (node (node (lf 12416639157) (lf 91270270189606) (lf 12416639157) (lf 12416639157)) (node (lf 138003407790235) (lf 1125984577425457174) (lf 138003407790235) (lf 138003407790235)) (lf 3547567) (lf 9150395803058917769260))) (node (node (node (lf 46732801155093) (lf 9372062984415078187066) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445588753034933305504) (lf 4563566604) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803273) (lf 1071941381092048922) (lf 136905372803273) (lf 136905372803273)) (lf 7526956208386795044880)) (node (node (lf 3490021413) (lf 141300532297740) (lf 3490021413) (lf 3490021413)) (node (lf 114912858300615) (lf 909805195020648462) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 1071947978161668134) (lf 66528305913909) (lf 66528305913909)) (lf 8043564128240474112028)) (node (node (lf 7583703081) (lf 747686059164614682) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151126) (lf 891797393312530452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372081034555501134010) (lf 1126010965704917060) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9371783745845017919518)) (node (node (lf 8254873651) (lf 141302814277682) (lf 8254873651) (lf 8254873651)) (node (lf 14832853205) (lf 945847186716147734) (lf 14832853205) (lf 14832853205)) (lf 3359007) (lf 8855364991469339918380))) (node (node (node (lf 50031738724379) (lf 9150666036628746534988) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259987013) (lf 91262015537164) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389238829) (lf 91264028819492) (lf 8389238829) (lf 8389238829)) (lf 7527046280379342618640)) (node (node (lf 10920940896786848227366) (lf 78073983172622) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436465229) (lf 945833992576598030) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618382004) (lf 8560199068592405823526) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7822338307344378200092)) (node (node (lf 64324987412501) (lf 1098966830100152346) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 4563812372) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606779068) (lf 9076897071433748742214) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9298239963929923944478)) (node (node (lf 4094074925) (lf 1157540566243360838) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 127550328700950) (lf 6375989279) (lf 6375989279)) (lf 3375433) (lf 9297996778346138517550)))) (node (node (node (node (lf 42333143965709) (lf 8855337975369133785142) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325111) (lf 1157562557281550418) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 1126034055449444374) (lf 1810641) (lf 1810641)) (lf 3408241)) (node (node (lf 120957017759898) (lf 9298239996915272777818) (lf 120957017759898) (lf 120957017759898)) (node (lf 129206509478091) (lf 137447141163020) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411798191) (lf 115454224400420) (lf 131407411798191) (lf 131407411798191)) (lf 8855211858086892765208)) (node (node (lf 4094009381) (lf 141300800765972) (lf 4094009381) (lf 4094009381)) (node (lf 133605361361107) (lf 1107963581577969678) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144050661371822262) (lf 909835981346619442) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371720695450234617886)) (node (node (lf 135252682408119) (lf 141300800765988) (lf 135252682408119) (lf 135252682408119)) (node (lf 104576584825608357357961290) (lf 1126034055449444372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056895) (lf 9298239969427482083368))) (node (node (node (lf 113261375783055) (lf 8855392020763685584954) (lf 113261375783055) (lf 113261375783055)) (node (lf 1564833) (lf 78067741605900) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 7453232287984164061210) (lf 66528037642313) (lf 66528037642313)) (lf 3473789)) (node (node (lf 270367) (lf 141296773742604) (lf 270367) (lf 270367)) (node (lf 120960239378634) (lf 78066802130958) (lf 120960239378634) (lf 120960239378634)) (node (lf 1153054011731607728) (lf 1107996566926999588) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8855148809891132719132)) (node (node (lf 91277957943850287122137102) (lf 111061479538710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400518164) (lf 9224443971639603740686) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302006923448) (lf 1108016358136594482) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8043600158137004769310)) (node (node (lf 12416622761) (lf 1157540564095877158) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029609626) (lf 108856349065238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297) (lf 7527109346167288709164))) (node (node (node (lf 47830836387863) (lf 9150548940839411433544) (lf 47830836387863) (lf 47830836387863)) (node (lf 5637767237) (lf 137447140917260) (lf 5637767237) (lf 5637767237)) (node (lf 1117024664621449416) (lf 7453376403172240179226) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 8043483056850111528976)) (node (node (lf 3691323431) (lf 141301337702412) (lf 3691323431) (lf 3691323431)) (node (lf 122609439695047) (lf 1107963581577740302) (lf 122609439695047) (lf 122609439695047)) (node (lf 68177573347380) (lf 891803990382641190) (lf 68177573347380) (lf 68177573347380)) (lf 8855247889082935050268)) (node (node (lf 16174686381) (lf 141297579491354) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 4563697684) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372076526007534436538) (lf 1108013059601662020) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 8855355976573503766558)) (node (node (lf 138001394393243) (lf 141304022384690) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353237) (lf 1107976775717404694) (lf 16980353237) (lf 16980353237)) (lf 3359023) (lf 8855401020266358947884))) (node (node (node (lf 120407194837147) (lf 9372081008709192351820) (lf 120407194837147) (lf 120407194837147)) (node (lf 12101460473106039095364) (lf 115454224138252) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8322121772) (lf 1044926379994693668) (lf 8322121772) (lf 8322121772)) (lf 9297933711458680799248)) (node (node (lf 128105521160359) (lf 1157552657113350158) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583965257) (lf 1107963581577854990) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 8781695105466144456742) (lf 2023543) (lf 2023543)) (lf 8043708243428550230044)) (node (node (lf 134153036562613) (lf 1125988427864424474) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384969) (lf 111055641018388) (lf 14564384969) (lf 14564384969)) (node (lf 69827243663455) (lf 9076870052035007725642) (lf 69827243663455) (lf 69827243663455)) (lf 8855211866882985787432)) (node (node (lf 8389107741) (lf 1157560357452955718) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 909835981346619414) (lf 14967038159) (lf 14967038159)) (lf 3539279) (lf 9298086850338686091310))))))
set_option maxRecDepth 524288 in
private def p22029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ec2d685a910d2120c3e6847310d51ef60608055036201b2270c4e109da10da3d0c30b07b210ba25cc5a509711e2e2d481c109d214f2051c0c901450e0e0dd83828b7f104c2df80b28ef3168c1b984128e1f03040f98077012d1c360ba817916f10e0e1c1806e8deb13242ab405f84a60924701805e8d4b241447f852712111a162658d9c8b83186c2e0463d82b20c0c024463993f225141a88a148c5b131c6d4462b8986181621c84368ba7045c4d145cf8986385419684f28b9b186c2e945c5898610da12ac2550e1a1bd403c86c484ab09543ab8075109916ee4ba84af12e116c62d881db03aa277a2dac079130116c64c081d712b50ade00b85ab0b4e215c220878a84ab01dc039877283cf076c085409b938228940c689d6802f092421082550b4e16b400b80a30e1d005e00b842b08421fc401bc2c310f5005e2d485a70b5a22ac0ff83d50b5622a42138255049e005c0388037111e0adc1b980c1036a015404d4037802e16b42d3803711420ecc21384210689017e0938e22806f169c2d6842708320954120838700be102420583eb07de0fa44438779113202ec014803700720b8c342880906ce0dac0a884cb09fe0ca406085a70b5616b4454859d084e108412a824f009601bc1a385bd0d4a13442d881b50c5a14c202fc5a90b4e16b4455805f10a615240f3405f80be16be124824103c9079e00b8071052216a42d385ad115607fc1ea85ab1152167412782490746182c2dd86370ade134426a817f1031017e1c387ed0b52169c2d6842708320954127824108da155426484cd033e0da43de889900c20ada00bc7ed0b5a16a42d3841904aa093c12080b90ef2005c45080751c0a1a9402e87bd00be26042368df50aa9017e2d485a70b5a22ac124824100bd026e2e6809680bf150c2a481e6802f169c2d6842704aa093c15b87ed0b4e16b4120841904aa02e43bc805f0b5622a41bd8017070e16a445581ff07aa030404d888f09a6015404b85cf0b620c6c302833c802f169c2d6824108321fb412a80b90ef20924055807310a616bc4478e050d4a015400b854303d116be2d385ad04aa109c127809b056f01bc352409b8b4e16b412084190fda095405c87790b5222ac2d588a90b3a109c210837b036a017c44c831d06d20ef427f8543013613441a1409b83fe0f542b7862b0a61005e2d485a70b5a22ac0ff83d5018216ac454859d09a60dcc2b786390c7a19042d785b10b6a171430986050ba6104c19f809b056e21ec14e888705f60be434288650032005c3d086a5036601b23f6c8c30b4e16b4124825302561fb4090892c8fe3094c12481270fe1388e3f8887a9c43131c27945c78c5e171a70fc9a9124a05cc4ed45ed8bda08da0f3c1e710a53876127824902f5386e061806d009a38662e3862f0b79271609e89c48bc3191c2f045c98c361722708c5ad0b4e0524252409b83fe026a3c7c5ad0b4e1e3c21f8e108f1f16b42d3878f10c916fe2eb86108b6716cc2df45d78c8e175a70bc1830a1938562d585a709861474706c349062d1fc62d685a90b4e38343f888aa9c270e5c18d4e11888a1e82707c9ed055a28423c7c4410f1d1fc623a87f09c1b16b42d38e0c929b27744a689c69c1b11c423b87ec9c17093c120819e8b8716b42d5810108c116de2db85c29c1307140854e07876e25c243fc5ab0b52109c21084f509ee131c1a2487b8492094c2d385ad10f616a443f8473024e1f522e6c06d0b9a18ec2e246218b6618822fcc2530492048a27ec6230bf113de27e843309ed17762db85dc9c0b109c12a824f00dd380e2158421058d18ae3158e018c7618e26ffc33d0c0618aa2e5c5b70b9520b64eb81d7145120ae51a81d713b51ef62d385ad105616a44168253049211cc09387bc9bfb07940454dfb855e0a626fcc17901ad1b466fc81f503e21b426fcc6c903fa1bca6fbc4130b0e379c30844c18b5a0c3426048d1919e234412b4df58992067a6f9c5ad0981245648a891304ad17ae2f582369be312bc2474de99bd208da6f7c46f086d37b62db861c9bd716c4316433b878a0fa41b6831308260cec30986038c76180a30cc5b50c32104a6f4c5e91bcf191c3224995998a0e646604991932a264412b4de588ba1502464c8cb1192095a4d6c9ad135e095a6f1c4c9086d0816102817c9bc30f8c2bc4ddf83aa33326eec6470bc5376e23484368b17167c2c54dd98b420f5411b809b0bd6375e31d85cc9bab169425c82370c42188c2f74dd38b42169423d4dd18c8e17ea445c5ad0b52169c445848511091eb62d487ad0ff5373e164829a9b9316b42d58dc89b9b09dc4f64dcb898a13ca414c5ad0b56110c22288289b93110c22288949b8f11a46e2c5ad0b4e128a49bc193126d370e154825e9b830d2418d4dbf89ae0c626dec1d51b5536ee09c81089b730ccc12f4db78a020c6a6dac1e30aad36ce519833313d936c600589f29b5f28b416689fe9b5b066c28f494d831625326d5c18d02d536a62d58da78b52093c1248da582f613d26d1c17502d136860bb81689b330b3414d47ad8b5a16a46cc87ac9b3f0ab414c4d9d8b56169c1b0851c9b3707540b54d998b5a16a423a8477100d1eb63d684710f51365e04680269b2b042c6c9c117134936461b3851c927b001c005893c9b1f04e40864d8d85fe055c22184b89b1710ac213826d051d) (q (ReplayFast.packedGroup 6 0x18f62348e2d095618ee1c38dce8c5f0d3c1a98bd3069a0d2c1a481170212042c1068dd30bcf035c2a181ef136209cc164829b052e0e641c482ab03ba179c209461d82da035a30dc3990635185e286831b0af60e1c2af4035806a045c085816501ad00d608b8035021118560608dd88c270dd43de45f58b56379229ac5a30a6914ce2d185328133030404c40978182025a2c3c59f0b0d16262cf85888b0b167c2c24047818a011a298c5a30a610136062804c80930314024406d818601b2034c0c300d101ae061806a8adf16842b745e78bea179a2eac5f50ba9176630d85d88c0f18bc30345e58c761792006c6470019182e323860a8827187420946118c2e104a300c615082517c630984128bdf184420942378be208da2dcc5ef046d00362dc800c873f16841f6854507920e7a025c0c5009502ce05f80b28be711b44e245db818a18f22cdc3cb0e1d08162d48de0837f06fc10245999032222a028c0cd00a1027e064809e813b032404e40a18192028205dc0c7017502e606380b8897f16b425f44bd8b5a12f225dc5ad0975165e2d28d8c80df032c03745798b5215e22a0c5ab0a8116562d3859a8a7f16ac29f453d8b5614f229dc5ab0a7515de2d385988aeb169c2cb43838b4e165219fc5a90aed0bde2d48574838f032c1c141318c5e176a01ac16b038e07340b3816f02ea05cc01a816702da05ac0e28d03098a04c418b850d0a160c6c196857b0a4a0e1c27c84310abd04c61a98bda806b0714096811708d20f341a4834d069e0d2c1a982f7006a0e1c1c48e2d0af614242d1833f026217cc23e82970bef12b416484a68be70aac15689b50bd308dc2098ded0be50cfe2348b0f098a15742b0847f055a2c1201ac29b006a0cfa17bce2917a504d663f8c7d18ea320423482f7021a071409a831b070e17a4286850b0af6149c2af84c519050bde64082f70bd3063c5dc42f7825a05ac0e28105079a04d61a98bb881bb037409a8d2f1c46323209ac18d0bd21de40c68cbb196e32e46d581c50016000c00382f715ea04d418d45e98c0204dc096818d197632dc57a8dab038a041409a83cd8a1a0c6c2bd83871c5904d61a4834f1c5232aa06ec0dd026a34dc7118c8e826b04d41e685e3822e04221e6cc91192626244c58109021a044c08d85f70322061c11b85e90be6191c2fa85e30c3a07741cc831b06320a641a6834b079a0aac20945f7821a0714084800b0006001c17b85f6826b180409a464581b6034a300c1170c0104d609b8135025e32446498aef1c4e0c6c322819317751916649846913162624286850b0a5e149c32284c5192919162bd8387071e157c2c481c50c8a042c323811b1c6717a411b4e2786920d3c7148c8a8ef3038c08480cf02cd188e11b85f50be517f60798dab020a034a06ece251c4e03742fdc007178503760c68e251b56071406e800b0006001c2fb8bc705ef0e1c23482f70a1a142c2bd85270abe13145e445f7823a0c6c18c829905360d341a582ab05620ab423a82d50bfa17ec31186470c2e17dc13f8447118e1de206ecdab038a063471280dd1c63001c5e34e2f86a62f1a06ec109026e04b423480dd070e38b42bd850d069e0d4c17b4e2d88d2156c2b0847b095a129217bc34906260bdc579827104ea097457842f79c522efa06ec13706360a6414d834d069e0d2c17b82ad05920b542fd86470bee04b406e827f089638ae25684a69c530bb41394e279c4a001c5e24e25822e3746084860181ba034a19fc29906360a6c19f82f7069a0d3c16a8dd10c010cfe14c831b06320ac4156834b067d388e0798e15822e034a454c16b11520c6a702c397053537d64a880011219177e32385de93c30ab44f04dc9800a23d24fcc5ab0b4e147c0c189f89113060c4444db1870e0a6a6d4c90906aa23a26cec00f007527e60b5889906351bd62d485a70de927162d485a7076e13242aa49c186ce148a3c7c17501a11416282878e92eb10ac213828e8317062c4e5478d8a4e142a282c5050f1925c61d982a68f0316a42d383b10aa91416282878092bf14140b5495b89aa387a3cbc797145925361db85548f2b04dc4e2478d8b561e543c648a5822e042a3cbc9fb069e28623cac5ab0f2a37243cb485f82e6035a3c6c79510be11043c6479d8b56169c00b88a508821e7249bc5ad0b52005c44f8547108d18361c3831a873f0e7c2c3860d0c36193a2a7c5630a9d24d62be8550925b11c443d489d873a0a6a444c1c502d521861cd831a8f3316b42d58861113a11143cc418b93be062c4a848838f0a148a3fec8890ffa121444148a1822a042a3cac5ad0f29219e096810c90bb0b2409684a88f071e0c49a894d031e26ca414c5ad0b5616a445047a593f200244a247958f2a372442e478f8b56169c00b878f0f4a110c4334821940600244a8481f890a04323c2c18302d51e062d685ab0f0220a440f844110411e0e4a6818d126d1e062d685ab0f061e1421f8780920b1fd42a3880691ff151414d47a58b56169c3c787a4915715f42484797887e1e5a454c5050aa12286453879f088a218a44cc54b00bd223e0ed810c910f0ab44af47a78f52120c3d348658f7e1b2400f867490af04142a387fe906f11cc41b48539b6226ea426c27704b51f9e3e185470fcd20662448487002d20264ba81db14611fc601880330e491fb61ce82988f9b) (ReplayFast.packedGroup 6 0x50e4c1819105320e1c01a827b071232ec1648d8d01ba393418b833316c200145b284691b8a050c4898b6715821ef40a480ff01d12a9e0c7816a938711a4089419181ba00d41c48983032229ea4c2c0091779260e06e88c7855a0acc53d438f82da059a1c4c0dd071e0e247334645834a32221e9c1a517790e261a980dd1c950d361668296832304740c8434b861212fa0c4c109021604b40e280ed030614342bd8489090a062414d42cb8292077608080e883230a64084810b08fe0e1c09681c50ac203b470b852e83130e1c29781878ac211ea0a7c4af0895050e0a1811b81f603a2089c4c50c09039e0c78d3681bb391c01ac14f006a039c2a180dd1c6204e40c4861b05320a5c084810d070e044c08e811b038a156c2d284830a1a06340c8818703ba37744638e3283130d243878e64829f00d406e80e71c620f4c156898f13260d241a7834b069a326c13f89b51941039e01a81170212042c0e2814f053211fc1c385610a5e15ec3228035029e0a5c08b82c9021204e406e8349069e039c1398d4e829f045c01a81090272037415982ad154d00d606e8543006a32044c1898518ee0ab465d82d105960a645dc838906a60c5c19783330c0218646f58641029e12bc241850d0a0e062429a414f88fa11e408d856e806b037408b80350212053c0d442ff99be0b3472e414f855a0acc5444035822e00d44e18ce7087a0ab44528109041a035c069825b08fa07bc0d5814f05fe3752733c3490e1d399614b82cd17e7001c5df49b1895e123414c810d08f215ec1c381c50ac214ba2adc479091a15842acc57b0a5f156c21a855887a704e408484751362123a158c13d021109fe25783d30a5e044c08d82b104fd14be09d858309190f4e257810b021211ec23e820d02660f4c0fa827f855617a4308852f09fa09fc2234487859a09aa0d4c297090e11f206ec0dd0352001c5f980031cca399c734c28b04dd17662ec82369ccf0b241768cbb15e139960058bbe9bb306345dd4bf3822e042c08481c517e604b431e857b0c8b19142864bf386920d3c1a980e717e626d61458270835326d40d48dd91cc731e40048bb89bb311a408b8dd91cbb32ec5854dd9859237644d8c293063506a64da81a90bcb179413782c91cb9179613a81a518ed06a608b861b021604246e981c5025a18f42bd850d0a0e06a4106854301ae034c0f78165029e07744d885e49cc3118c22f81c31cbf0e0429e45e58bca17aa30fc5970ade380430f49b5869e0d2c1a689b501ce337a4dac34904e60b2472e811705360a5c073810b0212374c06b80d307120aac4da81ef041a053c0d585e89cbb32ec63b40dd890200d424082910622150c06e4e5b8016318a72cc3870531395e08b80d69cab0ab4726c297059238be13782750349332629384dc8f7b07843de4cc7855a36e2541c0ed01d202d40dcc1b9033d269e1568399053107860ef81e08f7b1314234855f0aba164c2b982568a4b05dc0b341e183c2095a1e6c3e70412028a13dc27b0a4a0f3230bc009178d14967238525023a2a0a292ce47021604240e2812d01da060c717850d0a1615ec29285271992131430b843119260c5c0b3832d02da13e230bc4c50abe328c1c38d9e879b391c663438f869e0d4c5df427b8f7a391c2348e4d134e0f34089811b1ca204b40a4810d0c2e060c10580eb01de3954297852d01d603bc08d81130636168c1c783891cae0ab472c844b04ee09ec4cb85e89cb310fc12d4e579936263c57885e9059e09e41354e558a0e11242bd84ad08ea394e32384a28c2f0714286850b0422149c18d838f0c2d394607680e9030614342bd84ab094a39261848e50879b39341e649a78f7a393472384691c92394c096810d023a29e40e2811b023a044c18b81cd06360e3c1c489a7066629ea4d3c31b070e11a430b8183030a03ac07789a70abe131454249a78af61284283826f0b4614b413a844b096a11d42f4825b131d185e2a1850d0a16185c2cf85890a5e131432889a70c45394e07680e9030614342bd84ab094a0b6c728c1611be539260858109038a04b47244e4d9c8e0d3c1a98e4d177d393e19a825e9c9b0d4c1a48e4704e60b2414b8e4b855a2ef2724c63d01da385e2bd8e16879b042c08481c5025a0f34540c18301d91ef672387bd023a2a023dece47021604240e2812d0c7a03b42bd81830a1a0d4c5e240e7855a1ef412f40d18306059407380ef01a1391e08b8cb89c8b03bc0694e438c36390614d8e3f8692222a6e7cdcf04dd38f60a480e89c7709d412d4e3985da09ba2fbc109052e11f409685f69c6f05cc0b34e35830638ae0768e27825a04226f6c183021a04b40764de584ea3786164826e8ae313142b8855c9bb3042423e812d1c55363619a83169a6f05d40b34cbb855a0a5a65cc0d3021203bc64ac12d01d1324630c864e990700245e74c7f84ea09ba585ccdf138b00245e8498b8ac212b423c49898a0e111c2bd84ad0945222e16482728f7b0c4c14c4779855a097a26dc11d056611fa09ac52709b611c42234035806a0c4409a470f84e6191e16482968c5f0acc14b45e780022c2a0d2c2ad04b500d601a8543022e18bc084810b1ba6084c2f3861b19aa26c406b8213034a07bc0ee8ddd1c6603d406945e7869e0d2c1a9834d17a60d242f3462f822e00d4084810b025a071431783cd19ad))) (q (ReplayFast.packedGroup 6 0x37a619983149bbf0abc14b49058b5a16a448248038b5224dc24288030fe53776215825300a1376670085f09ba718842e84d81865a0972401c4851005201659b89d281e303c422647fd900a16b42d585a70ff935764a080071375201e241880699f722640854ce78a4e1422401c5471005272e4e58a39031a277a490c33306722482672c9db03aa25e2661c0ed0b5a16ac129824f020632e6145845e993f28742be8a1e990328a42be8a248f4f16b42d387a69823045465c4b67870e0714297480b8a4e27fa402c8190b5a16ac2d388050906202a501ca0b13e609dc4f147af940627c413b8a288f4f1f643d387ae91af094c12782490482238446b827711a11f6640c85ad0b4e1f5c24287d896cb04540694b3783ae05aa594c4a10b2908d606286110c0216cc2e3804b046a01b2585c0ff01d52a060ae84be94ff12bc23e4a17899a0ed4194448b8af6122a4dec12d150126de20282ee928b09d41384943928a250c12b49938ade38042f5498f85a604f413fc27f021126260c180ea930700245f649138f0a03aa46fc11d021523763c280ec918f001c66b488b876a03723dec8df11ba095a387c4c509e21572322c3331c1918f608e810882bf057c25f463b8ada0f242f445e580123042167c2cf052d156e184826e87a737a42c442ff8732390a168c34904e50aae19c8778832704740124189862e03c613a834904e100d60788193006a13340c482ab052e0a6416683870bca326a155c189118d09fe14b8475091d064e0c9818901e204340e2827f052e0a64164838704de09cc2ad82750692120c28683d3031e191213fc109023a0ab453d4193832604b4076818301e20aac0788193025a03a40778189055a264c4c7827f0202328213fc2ad04c212bc0a7844904ea0ddc137827f0592160424542ab852e0b242448273069214320c9c035099a062407882ab052e0a64164838705a204340e2855b09060bfc06e83490a1a064c6ec42ff9c5e31da168c299070e04e42f28c76855703c40c482ad18ee04e40848475091e0b2416882ab1cd23282155c2ad131e264c13082fe806b062401a82ab0a5b32b4227c00917850aae0c4803505550bfe137827f04ea14b422342ab9caa327a0c4c0f1089e391c0c48117021206a4156813905fd062608b810903520ab41598139151206241a482ab04e5113e0788117021206a41568035027232e4671423b80122f5a078c44f01e208ec2668ca30bef0ab41d745e58652136e196877881e31794078823b099a113c26d85f70c7a0e1c31d83288c7b1334234843705320a6c15682c919360014578814901d2114425345f78bee18ee196877914f517de266846906520c9c1c383490532394415681491936001457845e581e208ec23484ff0bee044c2f245f781e208ec2668469086e10ec227863b09da17dc2ae80dd038a0d24086812d1ca118ee266846906520c9c1c383490532394415681490c3f2ef40008af08c371334194832706b2050a2fec55f0aaa080c2bc45f7870e0c74445829a8bcb0a2c080826f04e203a407583590936119c2c9c1bd0a79164616d828304dd113e72380f0847703c401a8e471986136c53f41a384ee06920d0c00917e904d60d1823b034103c6227800b089e04d40788bf28ae307546d044db88d2047415985f6889f04d40788e62875f0a641c38329065a097a1c4c18f1b3504d672a813501e20642155c63b01b909ee2668283050e050c06e832906be0d042174191800e2ef209bc00714c104d607885e4825f149c4c440f18a86045c07882ad053211fc23e825b04be035c06983c503f6136430f40f1806a04d4155813701e2002c6a740f1822e042c084820d025e03c40e28191076a09ea0c8c12d03210cee029806c8557338c0058d4a81e3045c1598027004a136c069829708fa03040ff82fb01e603c46ea427b94de075454941919c5a15ec06e834901c214320a1c3a7075e10ba09bcb0b026b064409a8035026e050c7128ce68287050c08b810b02120714096827b0c7a15ec2868193031a2f8a13dc1c506be0d64266846904f609bc16d82ed136e26e421783a70abe15742c983e70176021c6ef8c3a84f71334234826d094e113c21b4143822e0424145826f05da09ea09bc1370285061e2ae85790472165209bc191026a04dc137837f08d2371408b810b0212071409684a7095612b4260830d0b22094421782ab099a0e9c0c3855c85570dfc27f8368826f0bb416d83ff08d2045c0858109038a04b419d83590c7a15ec2868507055604dc0c98ad48557339429382aa8677045c19d8108832309c41458273022e04240c882c905360e1c08b810901ba0bb419dc03504f504d61a489b502690aae67489b7137210bc1d3857084f7338c09b8b24826b0d2409a870e8287339c7118d5c826b0d24139827105920a6c1c382750556045c6e98349006a050c6fc827b01ba360450b813484f7134413a846905da09ec266843b086d09ee08b8df90556042401a827b026e388c59b427b99f626f409ac33b0269050e08b810b038a042401a81430323345c67385fd1ab9050e164829b070e11a41768191026e2ca4262855d02862c920c8cce9098a1574671814389c20c8a06ec4cd065500d60c88035071232ec16682c91b1a03747178b60806b06441c4861b01ba00d413d83170666050c61889c31865) (q (ReplayFast.packedGroup 6 0x169c2158419006e030c0098469094a128c09682c905e2384424f8852802700dc009842b08320bbc06280c3087a280c3fe812d0b5a16ac2d484af114e26c423b8108818b00dc21e86f513d1030e190803784ea00dc06280c28cfb277c0b3895102da16ac2d4867d146a13dc27a832d09860c5c1a98a388cfb277c0ba89ae818b09d406285ad0b4e11a4252827106923714164812d0cfa127c0818a06818b03143bf827504de0b2465d89e8818b004c13a80c481b7045c3f440c5895e378406d8df1089204b407780e9027216ac2d3824f048203144e3477f84ea004c5068de1095e37c4224812d027203bc34fc0e9137519f62668ddb002609d433e80db006a283206dc4af1bc209c46f88449069204b4077850b01d2036c01a89ba8cfb13346ed86850cfa12bc516467d899a1a140098275089210dc0778469145a37846f8812d0272385a24fc5a90b4e04345b3829a838f063c28541038b52169c0868b67063503162648dac8187284c13782c9063e0a5a009c43f002610f4129824f020611142d68249024609e43bf408184a6093c1248241022e26b2009c013087e020406180e90492094c091801707da0ddc2d685a90b3a108400780a304f219f43f587a90d3e1b3c062830102a20f2410d81b503fe17a2061c43f088a092412981230026005c04083ed06ee00dc2d685a90b3a10ac21082c304f21fac3bf869f0f9e0f2407280c305fa18643dd864f042e140c2c34013838e004c0754279822e047446541c784ea09e40e3827084f309e42d38321099216a404083870aaa11a424f89f313f61ebc4f082968f5f0a4c40c89b0893f10ac20c83210b4e16a4040838704f213242aa846905de10fc21e8277140616b42d4825304920c5424f8293110a11dc09187d6893f16b424f8868864310f401b87ae84f300dc21e87af01020e1c21f80170b52169c29781c504f213141908dcd0a4e140c3c4c16b13b50c8640589fc84f316a404083870b4e15542348279087a00d4501431588561084161427988561064177843f002e02041f68377006e16b42d4859d117228444ff8a2d1b5e09e444283c9091e186410d864f0b0d020621f803704a6093c1248241062a11e423d831f023a020415688d0810310f413a85ad0b52227c50189e304b222341388349063a02045034315862a11dc382832113c51c1615681090536217440c89e8893f0b344f4431f94260ab44f84315853210ac21082bd006e284c21f8275087a16b42d585a910ea280c4f182710692020450384cd0d0a0c742798789142102062d585a9062a37a41968dcb141d00de2d685ab0b5210ac21084190a8600dc00b849f0a8a158c0408705057a21d41dc831f05323884507431f8b5a10ac21082bd083221d41dc80170b56169c196831f0f361474438850104be27b2382c5ad0b5610ac21082c310ed020624f8037002e151c2a185ad0b5602042d7884e8103127c01b80170a8a150c2108419049209040408071077e07a449b45698afa28aa040c037093e005c04083f50ad2005c47f89e28ad30ab4190c2bb11b5020624f85690e0a0ddc17e85670b3a17c40408dd706411c1645982ad116915a6443896a864310842a1841904ea00dc00b849f0a8a159c2b483210772158c21e85ab0b521c141568a03141e131c279879b04e11c1621084190772005c2d685ab0b52169c4f189eb0566131c27980990f36147438285011c1d0c862d6870701320aec15989e28103127c2b383770b3a0bf430c8563006e005c2a285430b5a109c2108419102a02041dc8e0f0a020da44494081893e00dc00b85450b5a0c840408e0f0a06382c4134321893e158c01b80170a8a151c2a185ad0b5616a449b8e0f0a02210c190879b09e620fc12c89ea902b18cc32780170a86108420c84ff0a6208bc0d7858b090220541dc84cb1bdd20562d6824f049205ec40a449f806e150c2d685a9084210641248241093e0ee444f88990d4b079442846838b5a16a420c80170b56229c2138e0f0a020da444b449f8b5216ac2d68037114e10f4448849f086e131c23c8e0f0a4e283c15689ea893f10d42d485ad006e150c24f85af10a1127e2d485ad006e10dc2a1846f087a09d42d588a7112210641208899113e11e423d82a9021e20d4138826f0f360bb424f84f3017637743d686a50eee00bc3414835887a20d2448c68508f220d650182b311ad00de448843f08e200dc2a38543049209040f285ab0856108415e8834806f10ac21080368a0f15f42834891912210fc2d585a908561084451847519f70af443e48a3895e11fc15689e919f621762d685a70212217414d4891887e150c13a843d0b5616a421584210492090450189e3057a09c46d8887d04b222443cd88a31132079442a4db18b5611cc23885f90fa124860eb810c923736c42aa47a384ea16ac2d48829088610fc3d1479d822a37e219bc92113ca0cdc48d479b8842106418e83b88f13149c50742b78f120adc44c879c8f1316b42d585a90f3622642a2885110aa11043c4479b8b5224dc72e84410f36151c3c34e5d8b5616a4451854710913946129824101d6052a725c42708320da2721c2e7000a23f237aca2104ee27ea2f9c24904821bd42f981e29c63149c2834781899a1e02717c5ad0b4e0b842514e2d833e03aa711c2a904b5385e07489c6937f03bc07980e9137d) (ReplayFast.packedGroup 6 0xfd43cf826f04ea278c15a828b14150ad62d685a90856014421082bd10f20ad415c85ab114e06cc21e80f50876360426885a90b5616b4453805f0b3a223427b837302da186420986330a62160c06b811f0c45128e22680510856108415e84a30e0b120c49644a380a2267c4f185ad0b56128c37aca0f0876119c13a825b08ee035c26c825c894701444f1842b08420af416485ad0b5610e450584a308ee18363c88877088a096a251c05113c6267c01b85ab0b52035c0b684f7065a31fc12e403780a200dc22687050492094c091805108561064177844d0842128c3ec859908ee0af43e644a384fe1132147ca0b141e278c2d685ab0b5210ac2138421114e20a4293828f14221a1450383430666223222ac5a70b5210cc2188555070e120c14a40818b5a16ac2d48253049221f40408876889b014450689e9055a10ac21082bd089a28842d685ab0b52269421d877904b60cb43d184f702da035c06a8473088a21da226c9e90b5a16ac233827500a20694506408188e6048c3e840518bf210c42518e2f010227a43d5860d0f2a28b4226845500a2169c213841906d21f9428186f48f57128c3ca844d08aa01442d5842708320da43f047978886034a3cac0810862128c717860d089a16ac21985a70a3e060c4f486f5862e183404085ab0b520cb41998a2b09ee05b40b389d888ab02042188e2f1b2511360408431094638bc6c98431094638bc04083490866169c2d5851d145a1134280805e889b10c42518e2f04a609041a480810b5609cc171814d120209c413a87ab0f2a03a40778455089a2882251c4a3086216b42d3808113f6129409686f4894718340408433086216b42d585a7094612943cb851d0be60d244ec89f914611e5e04084310b5a169c25184a500a21f14306842708320d943cb8d930fbe11c43de843913d236e451547bd8b561f842d687df144225d421f87ca8947183402884330f82389c251834f0b69128e3e28e2708e616b420c842700a210cc21887c106ca11dc43880170b52169c3de84a305ce0a742aa8893000a151448647c58102014421885ad0b4e09e43e487c509491f262d4824904821f242f989d903ca28c40eb87c68f9316a4213841906ca1e5c3f147c584f2389a3e0c5ab0b4e109c20c8d908f7b02046c9460d80a210c40408a191c5e27dc2d385ad1c86128a040c279010116d608b89aa891f017c2d685a9100e1ffa040c05f00a216d42188081142a12bc23e82a913420a8c164848f01a604b44df408180a202042da8253049e0924120843913ca286c2b1847f05761ef22dac5b50c1a02043e0854508fd1f0621985a70b56370428e460d8866169c2d585b50a3a0d2421882a90b77183415245b5810216d402f857d13da0aec47245b58f5202921cfc16d065a13da052ca7f144a11fc21c8563146502062d385a9086610c4052855500a20a941548081073e10e453f8a28873f27c450f8db9146902960288433086216a42d384210832092412080a51b6a0ef2052c39f070e01440528a1f14720c6c1a98950873f0e1c02884330b56169c28e8349073e0c6c50f439f886217ca052c433086216a42d3894c80a31ff402880a5073e207c02f439f88621f5a052c5bb014a1f2421887810492090440c81e9073e0a742da87c10f8a076c494800912cd1f16052881908621e0441087c188621e04120824903d2005c02884810f92094c34282e3029a1f0409e89051be916d62d685a904a60924428883308ee048c3e2439f814a206400b821d073e10c43c082410492029440c81e9002e014424087c90b5a094c34282e3029a1f0409e89050fea16d4400439f88660cac2188781048209240f483110522109c20c836b09fe16c400b85ad0b5221441cf88468b7710c420c82411012017c2dd87eb08621e043fe85ad0b521ddc124824103d226042a387508b772024028848108621e042d48253049220543fe89810b7610e44bc812312aa158c08b871c903310c43c0824904820ecc6fe48158862106412087eb8fd602e238fc1230e3d202621887810b4e1064124824100e202e40f488090b621d5a404c4310f020904124807103d2106405c80510b5a16a440488150eee1d442a38820902b12144478820901310c43c08241049201c40f484190172014424087c904a61a14171814d0f8204f439181db1be91ff621887eb9c06202a3e0c90d12121ea62be805e80a310c4701880b0f02092412087a903d216c41298249085600a40288421014200041298249024e230c08e88648f5310c4701880b0f921e04213841904a6092412081e9024e1ea43f582e705c223b447c890d117e0dac0ed8da9023a1f023f5c8091b291ea62d585a70866147c0c184310f02380c40585b10d0a1f243f587fd0f51202e1d982a48ffb0b9c0b588f48fd7252417388e880c31d3439e80610d211f5e3c085b08f9310c421584210f5f0b1c15147a9801227ea3bfc475106d1c1616688190deb178c4cd469f85220bc421e84d10875127e516868514310c862b685e885e300dc009842b08420af4213843d051e0bc4190846f8b52169c38283870216071444c852f063d0c862d685a906410bc6129824905e2048c3e4432188ea11dc43142f18b5a16a442c847310b5031609681390d3d030e5068a1308de15f42b184371422130c507403793e600244a040138b5a)))) (q (q (ReplayFast.packedGroup 6 0xbc434283a10f060904127819f0622004c03e89df089b249c2928a3480fb030c17880370b5a16ac12982411bb601f40a58cc308c2113401a8a24889b16b41248253024612bc13c87ba87430e84225c0370c590e861788241049e1a140cf842708420d1c194838707410ee619c825e87430bc407580c3002a373a1b9c6fb0eba01cc418417b8c8e371a03fc6a90e3201dc38a407d81860bc401a849e80df1c5c33b8031052d016603e807f084e093c037842b08420af402c85a903fa1a8c01b85a904a6093c124824102f6245470e887f102624640ba892482f716a4127824900a605ec40941fd8e0a030a03fc059018616a42158421057a1c1437e405980fe07f40ff805900fa0c54009825304920dcc18f812b0d950dce01b85ab0b52093c12483a080ff106412080b900be00dc2d585a9049e09241b9831500b201f403f83a1898a369203fc4d100fe01c4009842708420c7c4f886fb07da0f242b786370c160e841888927068a0cd437b407f80260bc401b85ab0b52108420c83b90d0a131c51c831f09e614043cd86f880fb108412480a280b3106412080b90b52169c02c844b00fa01fc297444b862a256c2d6824f0492060436f84710db501660098a3509aa134c0098059124d0dde26a880e86e7106412080b90856108416183d500e2004c129824f049204ac1b9856f0c82173404c817b06ed0e2e09080d686ef00dc43f80c3056626a40908e1f0f610dce2d6824f0492134426a818106e61ed423b881086e711c423987b086df02642ed85b30ba10bf62578a1885e700dc2d685ab1971004e2d585ad006e004c22f828b05e10ade01b85ab0b52173a009c42b08420af417982fd113200dc00985430b52042c15b80ef089616bc3bf42b785e60bf41c385430b5e0ada17ec0c30e0a0a6406142f385e6030c6cf89e685e7226446f88e085e324f401b82f10f4a0ad406180370b5a16ac22f8275034a26e215ac0370b850a56230828f81de3852061c9e301860a3c50740c3852a283415a8a0b095e005c01b80130b5616a412e832d09e60bcc26280c285e716a42d585ad0856108415e8879006e0cb427984c709861a0a147c295141a0ad450584af006e004c268825d029e111c26980ef051d0ad64f1899f006e16b42d5845f04ea118407785a901a6035412d825d02da11d423b832d09ee229c26b8a0e852b16b42d38295094a11a45098d5d01da060c4024295825a042408b899e850300dc13ec4c91bb5029608b8e2a80a3212c039870a806f014405280370b4e10c42d685a9086609f42ab8a13094a04b449089d284fb169c21881c50b5a00dc0d9c8670949029638280a4817f1ee423a8816814b169c21885ad1ca600de0528015006d029602880bf014a267a05fc0510856108405f8439057a06cc1248253024616ac2d48a2b134a27a415681170fa609f43e841b385020ab41248253024610ac0288421057a09e40d942818492094c091842b00a2108415e824f0482264408b81b3049e092412982411322045c028846e84fb134c12f41b390f616b408fc7cf018b120c14b40bf818a269405f89e8818b047c25780c4823f268c05f89e6818b094c127842b00a2108415e85f9049209042c180c4817f02fc2d585a909b613dc0b6803701de0352062c5ad04f21f3a05fc0a51352268c34f826f0592094c127824904820a5c15988c8814b045c7228037818a113402f8485056a09fc062803708ea11342578051133e282c21c8a0f1bf2247a01bc44d018a12bc02885ad0b5600dc50584671c76278a01bc44d06e6017c0628485095e12cc15a803700a210cc2d585a90b4e1674215841904fa183443587fb0f2621f4179826d007206cc28e88730ec214041b783f1017e08744d585330c5218d46f386230b0e047c052427d86e601442d585a90856108467d85ad0b56119c1b980510b5210ac210827d057a216a13ec44d018a12bc45b805f09620ad401b82610b3a0ddc14084fd08aa28a414a857f07161842062c373056a00dc1308051086616b42d585a90b4e10ac21088a7110a1e7c0d980c509fe1474136846710c620a41bb8a0b0a6618c427e827d057a21e213ec2fd055a09f2062c42b00a216a42d68373056a22142d588a700be00dc21086f508720af443c8e0f0a02225c0628d8b055a20a44f346f58b5a16a430688790b5216ac2d688a700be014421d8e0f08ce140413688968c1b014418a4373806e16b42d5860d06e610ea306c60d056a1bd423882968c1b183437a82b50f21183600b84390dea10ac0288421057a0ad401b844d0b5a16ac3ca8c810c1a01442be85451c1e0a523cac017087210ac0288421057a16b420c868507721e544f38a29055a151443a47958842014420c8685077210cc2d385ab0a3a005c21582bd0b5a1e542a2860d93e20c7c30647958b5a220413687988deb1bd4062c439089a014450582b5018a37c237ac051133e278c2d685ab0de91e462d385a9086610c448d44a385661f3a15ac44d00a216b42d4842b08420af415a887b0946120c43c42b5856a1c16129824f049209042c1c2ad05662342251c44d0856014421082bd0e0a0b2401b8253049e0924120826f04ea128c12d8990894710ac0288421057a16b412982490246045c3e743738516119a15ccdeb0c010ad622682c9006e01442d685a9116a267c251805f0906) (q (ReplayFast.packedGroup 6 0x30e02c8dc700260b9c08180c311e9040e009805908da38bc061800513a1030e00980590b52169c23685ad094a04b403e85f3021a071429783b71c5e0754081897d069e259a03ec059002611b43c085ad0b52169c4ea807d094a04b408681c503aa14bc1db896c80fb004c02c846d0f0201f44fb8419084e17cc1b2805f098a286c50e80c3142a149c2d685ab049e090450c82fd0892111c44a80ef04ea098c2828df1192a067203ec01300b211b43c0805f098a286c2f98a1d01862854293807d14320bf4223827504de37841718df1027a23f2061c5ab0b5a00dc23080ef00260164236878100be131450d89d5134202fe08b878e80bf004c02c846d0b52169c12482410aaa155c1db81e280b302fc02c81d70026030c21a805f1b8a0b9c7178dc913a102fe06184350b5a169c0d9805f80be0a0406181070986016405f856313b615142a385ab0b4e0c6c1a48882817f02fc1a482b700b2226418d8280817f004c06182b703fa10d405f882d095e11e423d82a905460b240828df0817f041c2d385ab0a460904127819b0b5616b401b8461020e169c29180c309860adc4158059113207f4124824103ca0a0400985a904a6093c072812302fa062c401829d0f5a02fc2428dbf114d0ade0fe82490482030c08381e505020c4400980370b5a16ac2d4825310a2121424184af0fee20ec0a5814d05c60adc28c80e5108a118431c42b78b56169c2138419138107f612482410186041c0f284c3050201642d585a9145627642b181d710aa16ac2d3816b0306148c0b4834909ae0c5a083c107145a07f428182f100b205ac15b41fd85e216ac2d48249048207940fe885485e301640838a2d050222642a38db705020c442d585a91c96226c178894883fb041c14080590a8a07f2083c0590afa0adc0eb8107025a04e446e89c6820f01642be85b500b20adc0eb8106856b11cc24281068503030c02c805f0502131c26582b50ad228ca15ac05f01860a042658059056e075c2b182b4856f0adc4ec42b584920904061828103ca017c26580590b52094c09187c7022e16d42be89a48503017c02c80c30b5a16a412982490482286414084c3143607944ea856303ae214424282fd0fee285415a814a817f16b42d480bf10250ade2be89dc8503327c50c426b80a21dc20feca2d115227620bdc0750de503163fb87f90a8a1fca061c037086e0314009846b00b2030c2b18a2b13b216ac01b85a909ea05b40bd805881870314009846b00b227640eb82490482079406185a904a6048c3e340c3818600dc21b40c5806e10dc02c80c503fa151402f41fd80b2031444c84810026094c12081fd04d6052c0c5829f0f5a043c083426b83fa0164062889904d601640628899006e16b42d585a90b4e0924120851f030607943fb885101ca12bc230816b13ad09ae02c805f0afa16d408341fd80b2017c06288990b5a16a41248241090a1a920c5c599091d031602c80c500be15f4124824103ca16ac2d3854f03ae16c44ee851d0a3e0d240c584af090a120c4eb80370b5a16ac22f827508c203bc02c824903ae060c1a485a904a6038c13589b313a20394136812310ae1e9a0c5c059002624dc1d989d51bd227320bdc1d702d1047e14f8436818b00dc2d585a9018a047c27a816d00b205ec0eb87a913b905ee02c893502d2277208fc059146620ac49a40c58b56169c28f8183018a20ac3c440c58b5600dc6d340c3802611ac6c9407d802611ac7174059904201641798a2880b301f4009805908d628c42578017086a00dc2d585a913be030c51c85270a0628d41c784f480fb004c02c846b146212bc03e40c393be016421a85ab0b4e1a1428f8a1f03060adc226405984a6093c124824113be01643428a1f056e28d406189df0d0a287c0098e2f0b56169c129824102ce060c291818b069203b418d814d070e0b8c15340c382ea26b202cc9df002638bc51884af002e28e402c80c30a02140c2258a1f0b5616a418b839f02cd030e02c80131c5e28c4257803704a6090421b84c7088e287c13a826f0cfa0b8c0c189cb029a03b202cca39049209040f280131c5e28c425780370b5a16ac51a8527109e10dc2d884cf12e20b2402c407d888e09d41378de100b30b8c6f8813d1219004e009805912a20c541298249025607f403e811d0b5a1f3c02f80c500be030c2d6811f006a05ec51640c580b2030c14080c5129101f60fe805f018616b413c811f006a238c14088e480b316b42d585a904a6092402c807d06a6229c23a81270fdd0d4e03e80590b5a16ac129824908e211dc09387e8866f0fe410e8df6863f08742c442f194320d4c5164081890632ea03ec42b08420af4040805980be004c215842708421064127824100fa016415e8337098613141b4819f14720c7c1784337806e16ac2d4842708420d14279405980b2030c382807d074213242d385ab0a3a0d2419b8a1b13d6363449243378842109c1a1842b057a16a4127824902fe0cdc1bb886e8743004c2d4842b084e10841278249146a287c15e834313e20c7c199886f09aa05fc40740598482093c0cf807d00b2017c061842b08420af43828421084e0d0c20c836905e228746d9875b10da019441142f18a02140c412407d80260bc401b85ad0b561a1403e84cd098e28e451a85271452117c13a89f1063e096a03ec0370c5a) (ReplayFast.packedGroup 6 0x106c11f857509fe15dc06680c908f2072c24f82b900ea197418182fb0dde125c373449f84660dec0da8423048e150c19f817b0b420e541c680cd017a03242168251018a186421e86331be614c42b285e908b201d432e81590ddd116606680c70cca05643a841cb8846091c2a1833f02f608cc20d823f0aee15d427f8459039511e606380c90ea601d4378417b818e03240bd4459819a032415c80750432197436a830309321bba15cc0cd018e199418182fb0ea2125c3a44233818e0324065868b00ea1a420e5c22f04660e541c680bd06f6186431982b88167150c20d823f008e15d427f8423048e0cfc06680c7017a10b412880cb016637cc24f81cb0e9e1a0442586a11092211c2d081ff036a0dec0ac84590b6e172c31180ad0152074e2ed808d00d1072e06680c7017a072c0e9823500e61dbc3b8866908f21db224fc0cd017a032406586ed0e161c2432f868f0e0e072c0e984798b4206d41bd81590c46116631a82b98ac614c2059c543083608fc023857509fe15dc2118247067e031c064843d016607640e581d30572116438480730edd116611a84ff019a02f406485a3036a0dec29986290c6218d42f086210c461164062847900e60fdc1f980ab0cbe1bfc381819502a2128428d86d288f3120406680c70cd20e3c0a8876d09321c9222cc481019a031c1b680730cd20e3c17d876d092e1d8a1b6c481019a032432f838f05f61c1c24b86fe8573108c1238543067e031c064826b0ace1c2a135c07307aa1dc211ac0c70192032c34980730d1d03162d181b506f60ae429940b38902033406380bd0192032c3a7868110961bb435088490b420f540da837b0a6618c43198621071e211c24b883907ee0bec30c40478846091c2a1833f019a031c05e80c9085a094406582550b3e09ac23c874f0d02212c37686a107f20f54059836d02a605640aa81510fce211c3c380c502be37cc22c845b09362124417883906f60c040188611046a16cc046804686db03243768423048e150c19f884b07aa07fc063874f07f2087406586a1019a1a042cf80bd085a09441b686230ca218d42c584ff093e211c6f9843d094e212422b882f06020de42f444a78846091c2a1833f1096032c350837b0ac614d224fc0bd0c46189c06586a1019a1a04214824d06060e3c2f4843d06f614fc424436d818e1d3c1fc821d01961a8406686810b3e10a412680bd0362069c0da81ad0f0e206c424880d091e211c181849f0a7e111c27f8515107a162c420836d1921127e21e845d097220bc31283790c31123e216825108b237ca059c423048e150c19f80c70192095413584790dda212c0ff874f07f2087406686810b3e10b41288481097e211c2428159060602cc06240e58c2216cc02540b381961a840668681018e1d3c05e8251047e052c0a680290166206c0728787036211ee02585b30b7102ce02e81a70bb202ca135c0c70192152c2a3826a88f3031c064854502f705ec3aa4475848e0944091446f92d20acc4624455862a0162226ce0d04e5112e2ba89c30b29112620180b8888f07042758540860f09c41838272885f0a9418282a68857101c2ba442792e20ecc21a832a849311b42fe40dd860a133406884cd01ba09241944319866a0c62210c0cd018e1066171803c882305cc0b443d98a6e13d21d0c5c70bd90e7e0ff856e848b10e429b846483770b2401e412981fa06ec00d4125824a0914094438f82b20c0c25c4377836a0dec0358e1900950d96017821901650d4e0da8530862b0e141be8270861b0b8c15142fd84e6129c254846903c10bce260855b1be50bc618484ba837706ec07542c58a5e157c2628578858309bc139805f87f6017a15bc2af04b50a766ec856e852b0e5c18c428187ca028a13dc37d06d509e62b1854c84c705240764257858a107c1604253880a2ca2110c3b101b9017e1bf805e8177088405d424f861a12ea124c37d04830ffc02c4207894a12ac72480e883fb0ec415241ed8a2a164a0f5c3810a7d078e206840f0822151c10889928387070c2fa41af835e135429841e18802089c28d85748367125425f418b9be612fc0a1c33f020f11a4081c1130af1036e2718207086e11a419f40d187b20f7419440c381fe065c0754013802609ea05fc0130c35026e009814280fb004c0f0405f80261e8202cc013085d00de0098256802f07ac11c81ec802716ac2d6803700b2017c262809b1352045c00980bf1445004e02c805f098a030c04d8a2b002611b453f82a9054a01f4009805908da17cc02f84c50186026c51584af002e276c5198387076e0c6c672895e8137030c2d685ab04a6092409181070136149c06889a5095e09e43f440d181a2041c04d8527049e016402f84c5049205f412981230b56045c0ba87b681a3041c04d85270492094c09180c30b5a16ac4ec898d095e036a04dc0370b5a16ac04d898d052a275a05fce4508c1026e0098059006e16b42d585a90b4e026c23080ef017e03440b581c503aa14bc1db895481a316ac2d6803708c203bc05f8107031a170c4c3409b8026016423685f30186268c08185d31b4602fc0c1809b01de39440684107849e016402f84c5049205f41298123002611b42f980c3006e16b42d58a2d13ba16d44d5878f02ea03bc3da8461095e2892081c01300b216a42d389d702d607140ea8e070a5d))) (q (ReplayFast.packedGroup 6 0x211a129c0c70e9e032410e821504aa073c40d42358192018437680c70e9e091c21181f903fe20341b68050845f032c35080c90dda033434080c70e9e10a405e82370bd61724700820f105e070c0a9883d07a20dd402a85e9015601a2107c5c90b820de40f8415389a2139c02883d50add04fe066868102aa05643c3848f108d018602380cd018e02f4064823500c201cc0f98669027e1024207840d06ea0dc41bc837b0ed21dac3ac876f02a606cc12a822f04a6188c0aa81590e26083c3b642538852031c0d881ad0e261cd427581c2845f10a412680c70ca2190c2c384ff0a7a1344273833a836710a420d824d047e14440afc53f089614f20a9c0c70192082c108873f039e095209fc0c700c201cc066866903e608d4023824d017a0324123813f0e2605540d881b304aa08bc3b685a50606054c105873f039e1dbc220815f1c36013402985bd0e6a37ac29a84d10301057e06380c9048e094400e825282a706c40aa823702be17040a9422f819a031c33480bd085a094425f849705aa1d8c020872505f61fc410688ad08f506ce11a81b1019a031c039866902aa07cc05e842d04a2167c108815f0c4608dc04686510b82013420583030b121db424084be827f031c0308073019a19a411a8047017a03241238423027e06cc11781a7036a06b439f876f0e6a123c3b68303039e09541ab84ff0a2a1dac1f885870c9e1864135836d89d215e21abc0c7019201cc0e78255019a19a418181f30852093405e878b0a7e164c13587710a5e10f42688a370ade18fc32086210c3216041c741cf8852106c126823f0a2614fc22585928367073c0d9419d849a08fc0ce42d5885a094424c84be83670184039813f019a031c3348047017a0324123842d0846094416a815102b21c943b681b3097e083c240849b09321d643b18255058a0c041fa833f0b1209ac648433b8ade1dc216ac06100e6031c19d8735046a033433480bd027e07cc2f685c7046e17040f88759041e1db4123842305aa15e4278806d0ed10cee05e806100e604fc0f985ed0b8e0cec11a406d80aa01b216ac06100e6031c064824704a21dc415cc47304a7048c03f420f885a094422d8df283e30c040e5c06d02a70234026413f818e16942d1876d091e1dba030c235019a031c05e80c9048e108c35e865f041e01843858579027e13a427386dd0e0207bc0d6805706ea22bc0af86c7091e1c1c0ac815282bf05540a9c3a100d904fe211824701920184385833f0af2131406386bd041e08d421682510e1206d41bd81531be61c1c0af8553027e07bc36e84ef086d04fe06480cd0cbe0c0c0ac837b036a168c26880bd0c4638cc11b86350bae177c2e08353027e0324066865f018e1af4057804a827f106c11f84ff0b2a120406480cd0cbe056406386bd027e1b5c0848253023a1bfc01885da827f0d940178007027d057e06480cd0cbe094421680610e1608d438481b506f6054c6f9870702b2168c21182470af2134406386bd041e011c05e825507f2072431186510c6a1624257853482a7032438485a30846091c19f857909a2031c35e820f019a197c05e842d04a210f44e18535097e18d438381590c4607c409186cc8167106c11f85530c56112a030c0c701921af410780cd0cbe08d4216856103ea018438481b506f602cc29781cb087a0ae40a9815102b21b3436b87070932057a15cc5610a5e0dec0da85a10192033432f80c70d7a106c05e823f0c4638cc31a85ff0c4e177c29984ff0b2a12041b68dd50e0e125c24c86ff0dae0fdc01882d5001604fa0e5c0c904a210b46f98707018e11c41b98195885a108c16340b38b420324066865f018e1af4023841b017a10b4128823f016615d412a83f9032a10f46f9870702b212bc1e94195818e032435e83f90b42033432f80bd032a1c1c0ac83030c4617a431a856b0a69065606380c90d7a0fe42d080cd0cbe02f42168251097e12042c4864b0c9e19446f586230a6a05442b586d70c32126c17d86fe8167168406480cd0cbe011c06380bd085a13fc059843d0a6618a431a8de70c46054c0a881590d9a1b5c383815f093212042c28254816713fc02385a10192033432f80bd085a09446f98a270e0e056422084730c461b1c36686350a6206bc26881bf0db901860fa85a10ac2031c06486bd041e033432f8235008e10a412680bd085a0944030852f04aa02cc6f9853f0a82289c38384ff09a212bc0ac85850c92194470086230ade06b41e786dd09d61c02059c0c901661c1c23984750d9902ce06680cb00cb123c22b801a80c31584214841b049a08fc03085950aea14f423484c50ab901860fa85a1018e032435e820f019a197c11a8047017a10b412884ff0a261b8c02e81a7129e163425f870702b2075471985e10329011e20d823f0a86011c2ba80b30a26144403081db018e032c21182470a860cfc06680bd019210b4128874f0d02212c37686a11082206c2d083d503fe01941b883f3034e08542b1894b0a6e37cc4238159060617a2030c543083608fc2ba84ff0aee108c123833f018e02f4065838d07360e540e5823302f6168424f8075057201843a683710c02181c1ab449f818e032435886e10dd601740d3837106ae18242e5806a8397031c064849e8167011c21182470a860cfc06380c90166072c24fc07900ee152436141cb8a86) (q (ReplayFast.packedGroup 6 0xc423c837b018e032401786b1079602f403684130b6e033433280b10e92039416a872302a200cc048804881cb031c017809500a208cc018847906f6032435883cb017a01b4057c413036a03340578664816302540288233006211e41bd80c7019200bc35883cb017a01b420981b5019a199402680af88b202ae2e585b7039501b6028803108f2031c064802f0d620f2c1198247084609441f4839307220fac3a68749009a1d4403680ab015e02b419f82b902f502b62c680ac815f031c13682e10e8a10fc50440ad8852106c1b540ab86f6031c06486b10836091c211823f0b2a15dc27f8517015211b42ae84370af213bc26884ed0e5e0d4c3a580531bfd02a620d842d05de0d84502406d805e031c02883eb0e92013422c83e90e9a08cc018847906f606d4066866501921ac420d8247085a108c11f843d00da16542bb84ff0a2e14cc319820f0e8a09b44db846d0c5615e42ae406d805e031c3a880510192023c0bd847308ea01fa026c42d04a2125c25f4031812a031c0178051019201b4026803107d20fb43a681b304a90256063802f008e0324123842d084609442d2859f0b4222ec3a882550eaa37cc0598578809b031c01780c90d6201441198429049a0dd41b883790e961d343a281b304aa01a422c8091009a14fc2a084470a2a139c397873d02f607ec02981ad042e1852026c06908b2031c3a8806d019a1994128823f087a117438881b1009a16f42e081310c4a03dc25c80d9090212140a587228123031c066866501921ac4032c42d0846007c0324069885a0944034406d818e0334332842d04a20c0c18087510e8a01a622b8df28063014406380c9005e1ac41e580cd0cca08cc05e842d04a2186420986410b6e172c01887511be6123c22b87110e8a05540d881f08063014406380c9005e1ac41e58233008e091c2168423006213442bc817b08e2019616387468063031c06486b1048e108c1cf87550af2139c274874b0e5e06b4036402f80a208cc06680c7017a0324123842300ea0fbc32e802f04aa167c01886ef0606019419f8579058a1344236806908f2139c27486e90db20f141ba80570be224743018399067901a6211824700ca0cfc01782c508da03240288075085a01a4064805100ea00c437783ef018e00bc12a859f019a1974181823306f6011c05e86190c9e207c0484069878e0af437240658192014403a80310dde05ec23984750d910186123842308d20b12018c0c7019200bc12a859f00c20334028807507de08cc023842d04a2032c25f8df3090210f4047858902f6192c3278651079237ac018806508f100c606680c90cba02f40da837b0a6a18642b682fb0c461b9c0a8849b0da900be03080cd0192014403a865d07de011c214824d018e02f4216825100621bbc25f8df305aa125c249808f0daa1b9c020809502f6054401782fb121616842c689c3120e14f448184790a5214ac19040318192014403a8233008e10a420d824d047e00c403480a908f2073c370805d129e16340af40a9819a032403a865d0daa0c0c2d283ef046602f41bd80a90bde175c02d836481530324123842307921bcc055833e80d3014403a80c900c2106c11f80688063018402880750836032411f803100d316542bb84ff00d211e405483c90de602ae2a9809481530144119837b036a033406480750cba0c0c0ac85a500c20fbc05e8247084609442f486190c6614c4268857902461b42034c41b047e165406680c900ea197418181590b4a0fbc119824d017a091c2118251039e06cc37086eb00ba069c1b88947095e250c29b8579129618ec0bd4031819a032403a865d060616941f78233017a127425086e7006202540348479039e06cc37086eb00ba0dc42df406986f601a204ac0c9048e108c1e483c50de61ba4049c4e10af101a606680c90cba0c0c0ac85a5017a0392030c0cd0192014403a865d0466031c118821d015a02a410c821504aa1b5437082d5039e1bbc23c830306ed014606380c900c21d3c034884700a2087410c825505aa1fca028c0c900c21bb4063874f085a09440348847097e37cc047805103fe0f5424080cb0d4204ac424837b036a040c0668681008e02f4049825507f2162432786510c32188c17d81511072126c3f94093885a094425f80cd0d02031c3a780bd05aa125c3f9883902a20fdc17d85e881230fe418f408f848e108c0a1406981960184350812b10920dec0da810301921bb40668681018e1d3c05e815906060244034808f0126386a048c0cb0d42033434080c70e9e02b4054837680d302ac18181590bd208dc04880950b8217242ed80a700d102ae0ac80b1015e02ac11b85c10b92074a095c10300c2032c35080c90dda033434080c70e9e011c214824d017a091c2118235025606c40d381ad0f0e206c406848f039e211c12a830307f204fc2bc853d0386014427f882f07aa0de419b413f81961a8406486ed018e1d3c05e84d109d613a441e805107a20dd414e410380c2031c3a780470192091c216842304a216942cf85a11176211c12a80510aa6040c6f9412b80c2094c11a813f01961a8406486ed019a1a04063874f008e10a412680bd048e108c12882370bd617241078e01105e08bc3c38613107a054c2bc854100a2115c423847302561f0a117c06104a608d409f80cd0d02011c247822f0606) (ReplayFast.packedGroup 6 0xc6017801b018e03240438247085a108c12880310082018416284bf08da01443b6404185920334063842d04a2015c25f8df305aa010447580690cde00cc3954069848e108c083405785920334063866b00ae1c9c023c041008d015e2118247018e1ddc2bc80cb0d2a15ec096848d12e60126024873700a62442018c01b018e0324043841b085a108c128823f0ac214bc01884bf0b2a1db4264855d08da01464b4829305861d7a018c5610a5e0b2400d80c70192021c214824d019a1634234897b0aba13144ac853d006223ac02082d50292255c0ce818d0e8100c606380c9010e006c4bb824d018e091c018804b05aa1ca426a817f0e41012e12680c7048e1dd426a817f0e6d00c612680cd018e091c019866d09aa05fc331402f8036031c0648087019a10b412886b10d7a196401786bf097e37cc04786c30a9225fc29782d5092e012a017c0c701921af435880870036106c2168423047e00bc01886c30a9211c44bf86b50a5e1654264855d08da0b0a026c12d007500c606380c9010e006c0178973095e25bc1238423067e15e405986c5058a1214241846d04fe25a2017c0c9018e006c043802f00621b0a025c6ab00821adc023c03311d500c62118247067e11a42bc80c9018e032c343804909c21ab435c8057122100be25680c701921af43588087003610a412685610a9211cc4bf86a90a5e1634234855d12f610cc262853d12ee1b0426a85270d5a25bc0df8460803710a412680cd018e02f406482470846032c0238051005e01e403b86870cb2006c35f85a502b20c0c018804d0902012c12a806104220cfc2c486c30c9219346f383c903ea380431085ef0ade12e41bd84d1087a1504360404b809a120401880c900a200bc03c80cd018e01dc32c801b0d7e0c0c2d280bd048e108c034804b071e189430c83c9078a1b0c35c833f0af2154c270404b80a200bc03c807700d2013401880c9019a031c32c801b0d7e0c0c2d280470852093405e8247084610f402584ff0b1a0cfc36183c903ea11cc2f8860100fe38046f5856f09a215043608441035e1a9c0df86ac809710f403480c9019a031c32c83030b4a032c3438429083609341238423047e15d429f84690d8206d4035804b07920f1436180930d71012e03480c9019a031c32c830302b2169405e86110b660004025406b8192031c0658687017a10b4211806b0b8e18041e382c70d69013601880c900a200bc03c80cd018e01dc32c801b0d7e0c0c0ac85a501961a1c0238429049a091c2168423009a15e436183c903ea01b412a852f042228bc2388483095e1ad435b8a2701220dc41bc837b0d761acc360853d08a6143c08f82bc8123031c06580c90d0e10a405e85ef0bd2379c0d381b50b0e1abc36084ff0b2501b60648051005e01e406380770846091c2bc86c300361afc20d842d047e16542bb84c90aba11b423882c30d6901a606480c701961a1c1b8837b0d7606cc360404d80620324028802f00f2033406380770cb2006c35f830302b216940658687008e02f4268804d0d860f240fa856f0c8218641ba837106f61ae435d86c109d606cc3568255035a078a026c031019201440178079019a031c03b865900361afc18181590b4a032c34380bd048e108c19f84c5009a13a427884ef0d821ae421b81b506f60f142a9861904aa08440e48236809b108c123833f00620324028802f00f2033406380770cb2006c35f81590b4a032c3438047017a10b4128823f0d5a07bc0d6804d04aa0b14108846d046e188c2e086510b121214355814d0052176c16181270d6a008403f404d8192031c3568423048e0cfc26280cd0cb20c0c0658687083602f411f85950aa613fc21b84e109ca1ae436083c500ae031425789228063014401780790192031c03b80cb0d0e106c1238423047e0fa41f6839307220fac35d82550d6e00c42ca85770a36145c05486af08da10dc2ae857909da13bc35c86ad00ae059448b403181920144017807700f2031c1238423006207d40f786c30d5a15e4024c4ef01b500c6017805100f201dc06380c907da09541f586b709421aac106848101961a1c1f486bb03661b040da80cd0cb2006c35f830302b2011c05e8dd5087e1acc13680ad03c22804076800b1391006e028802f00ee01e406380c9085a094425f801b07da0fac12a84970d6d006e028802f00f201dc0248031018e03242168251097e37cc04786c303ea0f242d080cd0196011c05e86190c8215bc02680690d82123c00d406989a2031c06484290846134c1a386b8809b134406380c9085a094425f8df3011e1b0c126824700d21b0426a81810d59012606380cb01921a1c1bc837b0d6601a43604031805e031c028807900ee03242168251097e37cc04786c303ea168424080cd0cb2032c3438047017a102c17d83010d6e1acc026849b00d2095435586c1042205440da83d2805f014402380cd018e02f40648247085a108c1288233005e1ac43328095006211e40da804908160c0c17d87510e9212fc026849b0316120412a872302f6086c0a881ff07a501260288233006211e41bd81b5012a031c064802f0d620f2c0668665008e02f42168251009209541f686190826193c03684bf0902162411880aa80db0144119803108f20dec05e80c7019200bc35883cb012a012412a83ed015d012604a80510466))))) (q (q (q (ReplayFast.packedGroup 6 0xb565e1800115ed0b160038d0480d311ac034428786c20a1a117c22f17750b0e5e5800719090b060c78b36857b05dc65842b980062f52152c13d111d0a8e0ea813f021a363c09e8aec852707540b580e102190a260018ace850f09ac139409d8402027213fc13f15c509b605e843a829f37940a7426b859232ea133c2af1c99095621c80bc84a70bac16e805884830d8c1758272847b0abc12f423587b60eea119c36305d209ca118c3b7054908be0038c7484570b246f840bd817a26d2114c00719a1089617681491c7a00fc00c826e843f331c632421d866602a20a5c35d0295086e0ac8316835b00045764099884202620c4c335031206b210cc00718f5085e15d812114fd026618682e30131085608b82119c6a38da107cc2f087230ca106c26504b5082e0048bd4840b002460341ff80122eea0fecda11791073e0ea81ce81630ce405841fb8b1a157a0fac2bb04b5062e08a82bb031507ce19a81f184ba099c18b41ef83aa237a0f6c2bb04bd078e0b98a5c81ef165c07b85dd0c4d078615d884c83a7001456641d180122eb20e7c1011225072e0008bf483930edc15341c382e603520dfcc5d03aa34720dccb8508722e020dac1d50215020619980808317062c12d4061866a018418c41b381fa03a20d8c11710bd06be0048bc0835b0cd412e41a782f2395a0cec2050ab9062e3cb847c830308a405c417d86c226d205ece69020203a4075804d017905ee1648e6882bf0df41a3415983aa019c0b5415583aa054e08b81518f0a38aa0a6c1d51149050e11e824b01f638b203cc22b0a3d01de07681b901d101d62198142809301d402486ad00ee1cd2024c079009101d636c880d00ea1cba0a5c28904e1050e1ac8315064d04fe0ea81319bda05aa095c1d51b45047e156834c820f0ab43f64103854e10bc12040e5883e10941a340dd80122b4a06dc10101d502f613680bd04da119c184849b097d03161ac828704e102f60ae8466810305d404040b382ea02ba058c0d504ba111426e40af81aa03bc4c48166815b0a1413740ab87ae0f7415240a99c1a021a04cc2c1054d02561d8805501ba0a9a049c3d700b1024613a825c811f001c5674087928a0972040c25f09be11dc06b407f83ae2292039c1d71b4501b60ba8e5680d70024568406985c2017e13782730546017c153406580122b3a030c25f070e0aa41524057843e067a02ac46d03f9014e112844880a308b4215404d870207b2025c3c3082a0f02024c0730db9011e0048962805f132c1b0832a805715f4286401b8056006c06380c9010e0334123842d084609444628127023a00bc161846f0ced00be06380c9010e006c0158251048e049c462811d019a19d433d80470a86196c0f983cb005e0fbc0658655049a0a4423683a30c1e175404b805300aa19cc33c870f02fd011e066824708460cfc4bf85490cfd00ae06380c9010e006c02580c70192021c00d802f0056011c084402b805623aa023c0cd018e0132020c4390a6e117a018c4390a6e1182017c01b018e0324043802f00620104023804900a2023c02584290b1a093429f896f019a031c12382510246198438d843f118a007c12d895c80a3108c123857912e612bc059896e8097045c4a94049805e012402380410062006c20d823f00961654264855d08da014402b8471018e091c216842304a20b0c093871680af031c1238251024e1c72028c1f3019a031c128823f08e6041408e87710cde1cac1e5836f00520532025c02f009207cc023857b008200c406380c9010e006c4588429049a02f406584810b1a11a44bd855d099a131429e8977009625bc29384b7096a1dbc34b83cb0a1238c410581a707d20dc42f4404b92ee07cc06680c7019610f4028804b0ede1a5c39c866d0796014c1c78dd3012d0146126824702f9012e06680c70196012c3b8866f0d321cec1c780530c4a17342cd404b8852031c21184d509a60d0c3994049818e0334332802f0036032404380651189011e02080310036031c0648087048e108c03082c508da011c0248756808f031c0648087003600c40208061048e108c162846d005e0334128823f03e6011c1e580490ce2012c0a6802906de007438f404b818e091c128872d020a1c7a024c97312d202044ae404792e625a40638773090a120c13f4041818e0324043801b12fe01040188473048e0944023854902461c62023c0c7008200c4239824704a2048c38a4041818e0324043801b12fe108c123833f006200bc45887710eaa0f2c2a581f30efa01040e880c7019a19bc0ac80bd046e173404c801d003e11fa020c0cb018e1a640d381b50e86073c3bd40318036031c0648087019a091c216842304a200c419f897f008212fc02487710eaa19bc2a5877d05aa125c02b80470e550126128842d018e108c1238031067e006c064808712fe01046f984bf083608fc2b1897700961d3c2a280490ead012e20d80c7047e15242a38773009315d4249862a80831d443b685490eed00c60208031005e006c06380c9010e091c21180cb00a2012c02b86950eee01242bc4057818e10b41288df3092e023c3b3404b88d2163406380c9010e10a412682470ac21574262853d12ee012c24b876509aa05fc3984051808200c400d80c70192021c2458972808300c400d80c70192021c1238423058a11b44b4846f052d) (q (ReplayFast.packedGroup 6 0x1060fa898b008106660cc819700450b6e0f1817702ea294216bc2b314fd0afe09e8920856b132c19542a394c60836157820d052d03de22180f683030ecc40582a1086a0b7c16b8329065607ec1be83e1006d00f601e8181007d0a0658d800117d5078e54281e3153509ae20b842506cd094e0bc8cc884970eb420b8415054505861258e5f0862040c0b0846484a30ecc19240f985d203e2113c3dd006d051e0a38207044e03b2126c4cd1bb505fe0cf823902fd074e00481d2848f0d8411fc32b064e09cc18383fd07ae0c5401b423788ca0c64230420181160214100828083f7021405d8088810710cc1d98083065507a6606836117fd020e21984310766020c19440218866008419541e587620ca20b1c58d08d212920adc16302b5065608b811d14d9049e1ee830b006d043e08b811d14f9040e2188e6081fb340c0ba8cd681f30b6c01b40cd823a2942065c17914a903265be8175173d025e11b85cd012d031e0e2855c817f021410081e4814303e407e802281370f9c10480a0812b132423481fa812711b404c401b80360e6a041c01b020501f600d833680f7006c17a405f8036017a037c01b04a501a600d809480b7006c03440138036004a02cc01b017d011e00d809a8077006c03e403780360162011c01b006d008600d827307fa0c1c19380750125007e00d83d7068a0d8418382f304e5007626683228037065400d806f019a032c23a803b119e016c00e8021003e008c32a4021819a0324065801d0d120084329403b8036020c467401b80de000400d807b046201bc01d88eb0842011a01dc06f003601ec02a80c711f6108401d40c780f601bc0ac80c7084223ca063c06f02b2031c1a889ce818f01ec00d846d0b75020e0638082803b0324065868d019a032c34e801d0cad031e06680c70192043c35a801d0ccd043e06680c70192008c010865880f7043c066847500de032c46c899d022a020c02d807a821f033408780c704d600f2087c06f0002001c4788e4711dd01ee03d86548107033406380c90e2e1aa400f866080f703240658689003e1a7202ec115036900ee00489f48037091c11f81e5018e03240418247047e079402e88cd049a231400d810d025a0e1c03780cd018e01ec01d88bc80bb07a4123823f03ca01bc02e800111e6108400489ce80bb093402e812712b90176126825113de043c02e4251849a049e1238251024e0aec08e87be80bb01bc06380cb023a05ac38a805d0d3509360ea81d712fd01be460806f057624e2037c24d00de24fc460811d048e0944093846d08460cfc2358947047e106c2bb894f085a0dec0ca87cf0fa61f542a382b4849b01bc49f842d08460afc473824d128e001449d82e10f5d093615f88e7027a0afc47388c1049a24ac016812100490936128824d048e08fc1c08df112850e0615f88e7000a24ec1e4894b08720f1c21b85c5098e0e0215fc8c1019a031c01d812d125606ee08a810880df06ec1e7829108ea0334063842d0846239c15f806e8377033406381bb052d0f3e08e88c0879324e41e4825f12720aec46043c992720ce448743bf85a604f445541e98836091c211823f03d20efc00d43c78006000449843c581f2050407443c383b6075c612439b86fa0f7c02c434b88d20d2a1ccc399072e31a20adc15b09510e561f38578867b0d0419e436986d20e541cc839b1aad0e566ad839d1aa50da662e8c53072e31421abc357186e30b41cb8c2a86af26541ce839b196d0bd622a82f4820702ac08143098612126c540433d898e0ca2081c37d02050cde1eb837d07f6016218bc1b7037a13d2179c3fd00b10b1e21783e5058d08d621c8356812b11b404a421b88720c5a0fac43907290566004815903e9086611a855683d707ac71e816105e507d609f89a7029a08620acc15903ea086c000831100e20cdc0aa838915fd0cde04c82e306ca11b4137837f067a0da420a83fb05470b1c15041f582b2086c0008071066e05541518afb05c209bc51f827503e90cde1718241074609bc05c80110831086e19b821b066a2d8219bc15502b30564003814d071232120acc14d0786001c0ac8431013206b20acc0070786053419b83c50002056458943c586ca0d244308c86878705340038c7887830a2c232438184aa39a44da828b02020ffc232838106d1044e236811286af39a41458356877b001c0d643bb990e000c580431789860f6212cc2cd062e121c12c8296846311b411841c988da07221d1c199028a03b21d0c2bb15150e7e0c7802a821f043c0f34395898614dc279439382da02ba1c8cb1700022f921c7caf3071b00045df437b88d612fa1bcc00917cd0dde0048c66845b10041c140a7845a165203dc0a700f505660ac886086eb075c2084373827e2f521b8c3971c82384a1b7c1d7026108a61148be685a30b8c168436d83b624d21b2c2e304e50d8e0008b1086bb2c4c0008be086af14dc020846502c20d2a1a9ca8108c10d360008bc6868f11b41534343961a00045ed433d883e105c18583bd05410c86261832086770cd4226431b85c609bc139827506920c6c1c38e2305410cde2368de2864314dc27c431f8a6e147218cc283097d0c3659b8bb686073954697430185da39a217ec2e31cd10bee111859483d70bb40a482fd04c5070627d84f3038207aa177cbc3000e31f2175c007180d) (ReplayFast.packedGroup 6 0x14f42c98b0a844702f4111422783ae2282111c26b0192000459c82c11675032672a8bf6815f02bc0b980c883eb07a40fa821f136a0d241b0822300022c4c1cf8b1084472f8456883bf17bd07d60f481f5043f179c5ec41f5936a0d0c1af83590b2200dc1d4833d06ba075c0fa800105e507d65618b0f0f3a29020f8c3a9067907a618a80bd050107865438ccd07ce39a20e9c1d31c4a001c5308bbd00f22d120edc0071781074e71285fa837f00d45c8410386be0a0a020c3011cd20a2c0204059800e2fd2009c0f9002601ba020c2dd099a01bc1b08059074e0cf41ef819d0082040a0cec55503ea15720cbce2903d2301a0c3c00717cd035606a816681bf05cc0e180df02cd035606f80d482c300d468d415d957e2b6456f825315b904160038bfe815b0d7c05640fb9c4a002c5f94095812a092205cc00b01723894236809917e502e67128007051102562ca82390446067200ec22706d60072017c1e5044213341d8846d005e0d7c0c383df0aba0f1c2aa4079866a08f2031c3511c25012e5da8baf0f1a2eca020c161069500c60e983f1020a074c182815d06220104018804b06d2317400b81bf07362e9c1d182410172018c3a74031808204140e98c49060a309c0ae8311022e00c413e8e09012900c662b81171c56060c0cb81671a6e05b462c803118aa0b5c5374031899200c429b843901f60e1403c41d383c2076c082815d00820c140e981f10012068c5d741f185960c640e8837718dd07861ea81db820a0c140f083d703b5018e0318e1283c307840828041060a395462582ad022e25844b285431c56060c3bc825b19760a6469b8167065e0cc41f582f902e20a7423f41e1820a0c441828c2903c20d5c6cf41e1820a057418282ad0ef20ccc61981e104fa30c411a8c2f032a29fa0aec10502ba0f7418281f1043e31cc1828397053609a4709421f869e0a1a0f8c041060a00d40d18c6d023e07c208dc141023507c663881011c7a0f6a0e8c2cd04b207c4189829a82bb0414182815d189e07440edc3991b3d074617a8c6682bb041418283d718b600d41b88c5c817b04040ee80bd051639a421c830908c504160828c5303a20c12082c10502ba04140ed830482bb2e9c135815c83b7132c2fb416388a2058a082c305020a314c0e8ce5503a1041608282db059e0c12082c3d9020a309c0ed8c5c820b0c141ec821f07860f5c08281a3063d04166268c63020a131c635817507d90f0e61b8c2507862a9c5d043d9843e0c141ec8c5b18da0ab4167884d18cd0fc662783dd80122e9a10fc21f1c8e01021e0c10107810f6e0028aea851f0a3c71e42cf9caa316a10fc041060a309c61a821f186e0f6c1ee8c2907e230c415682cf05962b8a1f8c2cd043222aa1eec0bd00810f6e616832306090f3e0c1802a8647131c2fb4283806e0a0c037421f87b230d2020c3050082087c72a8c3a863f31a403f8c4a850f00245db415d8012313a082c3af034629ca020c323060a01041eb8e5b03460f6a020c15d050e0c141eb804102090c6608b8316850f0f3c1ee830502ba0a1c19142478992091a18bc4db0631066e21c8de30a6e13241b0831f0a42163c2a9831703350fbe1668e0487db0e2c53941db83b622921a7c34f1c250fa626383ae83a3074463043e78592377a170c2af10990576170815d1846311c03f8c3882bb38940ae43af855e0eba1eec00b07b7001c5d4406f80de09c210fcc3d00122e8a082c00b043d038e08280e285c30b841ecc03506090f5e72a830482bb001c5d040798332008c03c80ec806303a426180310a6e10e4302815d092a08da1b3c0e901d604b40c188ab1c7e00aa037c06f04dd0c161828e4718550c161b38c3e841f03a4540803083c3134410783051852309c0f08a6c87ab00245d040f9874e0cf2056c03701f202b2182c3d5060a2b8a169c2d319750f56613843101323954615430580022e82113c305044d0f4e642817316e50f461668dde817f02fc045406f86b201ba1c1c40507050f3e0038bac86cf001c5d542d9824e09ba142c285006d060616c8366808f0ecc0c082a0803b011c00e418185c60602185c03d061609ba0c3c5fd03ea061a1e4c1c50ab10f1e02d83c681e703cc0e143c786c207d21d6ce59005d0e6e5d3800115c906fe0df81db83b6075c62443958216047408b8a7a8633187418c4385898a15cc27a40ab81560e1401b42538672094a1c0c00114cd0dfe1e6808886f70d840104377866607c2050c0a101d10d9e1728036868b2fcc63c433f867e0d143ed84d90fdd0d1626b84d50fb90cfe3dc87b709a61eca18ac31516050cde0008be6864f059c178c183029f03b4075812d01de053c6f8420984120e52127c24f05e209ba191c007174d08ce1198ccc8643047416b4233800e2f8a10cc12d03b902562198431012906de0038c76812b08cc2c6821901290106156877904b60cb413a804081e3149c078878c82ff06dc0bf431f89860c7a0f2c4cd03c90c6621c832084d7132c1234127870a049a053c407014d01f6135807c862b00045e7430f822a36ea185c37f061e00da17dc18d031e2f6a15ec2bd1a4e1c3464542db86ee2ed20f1c00b14c5032e16d81e3019629e2066c11701990bd601a8c5e85e7368c5ee42bd857a05cc0ba8b8e857b0af45b042e98016320a170cc45000e2ed20fac40105f5))) (q (ReplayFast.packedGroup 6 0xab453f40118022031400c80c100bb09541e040198022006c21c83c103ba036c29c806e8023006c00882e301320d9403a843506be0c2c1d280d10541004600d81eb002200646988e551a2d006600d81eb0022006402e8d7f1ac2017c6c380ab06722e6a055c23d15790176008801b03d601746048bf904ce29a2048c21516990176008801900be006c0f5805d031e2cdc073405d803607ac038805c80df05140cf4019827e00c2008c0110032011c03782531775011e17e801a805f307c2928b508057067c05a808a8033004401780190056011c5d280751caa2f9a023c011005e006400d806f06ca01d41a48baf05e2011a037c01900620044017805f06de055a015c17917c50046017801100de02440158075018d00ae037802f0022024403a80f101ca0d9c00a827104de0d2416481e90055024668e8d1b19120d9c0778b65152501ee0fa801a80df004403a80bd00dd01d600d8099086a0a0a037c06f00ea02b472a8cbf042e2ada03ac1271abd01be017818f00de2cdc72a8b9903623302037c02f031e004459b8ca9015e017e263803d83e201d411f40118032006c01882e306ca09bc1af8011007900be240801900de032c02f802f1a6a395468d406f805e133400d80c5028603fc018405f890201ec240802f02060c0c00d8a17065a1204017805f012201ba02fca17076a03e41f080ab0112071402f410382c2344207fc88b076a285c009810301820f841ef8089033a00ec21880ff046d032e00c80cb142e0ed4445807507c202240e2813080eb0d7c1ac80750035049e6aa8ca70902093c257811704ae04942518aa88197120403dc02f0061017655381c5005e006c018888b076a285c044835906be0f8403a40198032017409f805383362f9a024c4cd00f6006a00cc07100360b8c04c809306ca09bc2188435002e0d7c185803d074a01141508e6900320aa409383e307ca03ac0e0817f00a601240c980ca80bb01740ae813f1a6a346c6a3839d1bf62a720aec05d071203c40e78249193103c60f28c8c81cb099c54f40ad9caa35f202ec05d015a04fc063ce551a6902b600d84cd047e01041c485f7152e34bc10b8c8c81573954699408f831e2a9c1e4850c80bb023c6538d1b00ba2aa2047c389006a344203dc23f06be0d6407c8075850a01ba023cbb700562ed201bcc0b0a4a2d2200dc08f006e016c00d80471631017e43380f0808f016c19b401b811e00dc02d801b04d62cd456b818f00b6023c57a808f03f5006e01b805b011e00045e080370002006c047805b0571006e1b780370002011c047805b181e1334234824d11160ed450b807506be017c60580e51b46006c063405f815a222a023c001006e016c01881d5011e016c2088b48806f09ac023803715de2b4c58e808f163201a45908b1f000e2c0c1b380ef16ca290a01bc04700022fb402f803700be0004023807b054a2e9203dc06917e1017e0008047011e2f9a023c07b008e2b6c135807b008e023c5998069167a063c59b8b3e808f01ec1a6800300f60004055815d02ea2f6a01bc3b3008e0a0c21a805f085e0b7c01b4175848e29a20aec069183502ae0478c0880f701ec0558acf04d62bfc0c7808f15ea01a459b8b00815701ec055817504a209ac56f818d035a00ac1a4826b047e2b5426389b502b909465688215157d06b60348ae082eb023c56b40ab800e0a1c03d826b01562c441358215159102ae0c781ad0056059c0b5834902ea07641388273047e0c1c16f8435098e02ac1288ae8835b01a40d68b12850f01ec135808f166a063c0fdc16702e62b1a03dc07b000207ec15f8069179907ee000808f178101ee001800100f607ec15f806917c107ee15f807b00d200046088a6a80f700040478bd5011e08d201bc1fb07ca01ec01b835906490a0e0418047076608fc21b832906be0a7c16c4281800631d2134cc1114850966000825398222992124cc11153d091e08a8e2b0483060c59b422182e62dc20f2cc11152d00be1d8846d099a10dc1bd822103ca0674270802e846b08545a440c983ae363a047c0c91c4a023c00180c882fb12242a840f181da03a40c180ef01e103f60ba8cc8819309ac07e817d019208d472a8035165508d61208235004309340108075015b03e40564235848e08d401a8b1e848f08d412380b3006a2bfa123c035168108d611a8241800239544c78bf8846b10ec126417d81fa05f411a8e55162908d61b78b01035b3044525417d82fa00040cdce5517c505f607e8e55000205e61b78bfc82af307c0598bcc81cf36240738cca81fb09ac07e8e5517a103f61b18315031e00040b38aed02e62b0a064c0bd062a10f406480fd17a20ab41d6803517bd03f60d6843d0192055c07e819b02f103f607e817d06c5055e21e80c9048e055a0bcc03506c503f60c7816702ea03f467482d3161d055e1b1843d0192270c0c780011a6e2c3a017c05b005d02c60bc80b081ef055c07b40c1846a14ea03ec31d00f9025e06080968473063c0b3817316e9087e49a8bde82f70e740bd829a83eb131c0f8823f02070d6408141e9937a22aa0e7c39d06d903260f4829103ea00c410f81cf0192000411c421f852207d4018821f1cd20b24120889d17c10906000889d162507d60fa8241017a2be40008bc484832bb4111c001177107d60f4822303e908e61b78b3a846b) (q (ReplayFast.packedGroup 6 0x13fc03d8435098e202c1548009168a0ee45e4407b87660ca4195837d06d60ffc125407980d200ba03ac1811b860a82033c13f186d016602c844e80bf001c53b4059930a00240f98b44809f036c0de81dd020204a4233804f1501014e0e4803900a308c41db8200809701f41b58403010901260028064808f0474158404383fa2d12020c00b190d00be0048bcc805b0f34053852e803f045400f40278026005c0c38013002e3234668801303ca005e00b801103a5005e00b8013004e39540098c8918222a4a013cccd150e01e45b540178026004468980130022099c54c4013802e009c0ed8012804f3894009c017004e004c016802f031200f66088a5a802731ec54681150026035a016c02d193900be551811504222dfa016c18916c5009e00b80111aa633d400b8011196e02f46bd801103162ad200fce351a6d005e00f801704ce389409b4017802e007e00f8027005a1de419a826714a500b6008802e804f007c0134021822a0ac200fce55004200f4020801f06de32a200fcb5f005a32840a5827d0992010c6518af1029e0c9c1e28131033205b40bb81c5194a15cc1c284fb0a26007c297404384fa263c651404198220102016c9b501b6145402e402180423954013ca8918ee048442f8b6c8043008472a822504aa009c53d8ca10642328a013c22504da134408b8e2b030638dc52b8b8305ae06e2010ce550042187c72a8255022e010415980a503060094013862f0532059c0b58e37079607e4016816f039a2d9447b8b2701ea025a020c1170422295a01ec041182200f2020cca706de00d4654403d955200d41b78aaa805f099c5474021805e0084114802101e200be149803d005e05640108372807b008409f8ce0805f00840088d2d002204fc67a801105d5008617f802f007a38e413a80210022344c15b8011153100f617f8021002234e46478021002200f408a8a98807b00440698dbb021203bc64a8cd280430bfc09f8e550022008201bc28115dd00be72a82ff0022072c592402180b2338a008c26b0021006e6ef8a60802f38940c84013844231ea008c013002e00445e78e251775005e0038021008e004c00881e119a1004e010801b0602004c00b80411c4a2f2a00bc013004206340208037002e01ec59b802e802f00840098041006e00f40088135002e02bc0c68dbd176e075c2be881c806f011c0c6804300f600d401b4043808e00d46de83048083001c009c0210022004c020807b00e90106622804719f201040bd8d0c8083006c2668041047d004e010801100262f6c0218be10092075c03d8bdd1b462ee2024c04717aa010c5f081cf1745010e0238bd5099a17dc5e8401380420044060801b0026010444540138036004c02f403d845a0e0c13940218092008401e805b00a500f601080490022001c02d8cd11caa3332010c049003638e41768021007a012c03380871842075c086812d008600fc028815b098212a2043c18d003638a41a48e390a1609d459b816717fa307c26b825c80cf001c025c021007a006c0248e290692016c0088067009601d66848b7315221e74642404b831e142c59b8d010a4e342a01ec4c7007a0044024802100b6012c00d831104c2001c03a819717f630840838bb480eb06346de830c8097131c01e805b0096019e5e88e5517a9012e02d80ad188a33ac6868cf9073a37ec54840218036012471c827500220084033804b142e031c19681c5000e09746d58bfa8097019c00d8e290692001c0258bb5183a15c45a7404b831a36ac0ea804a80cf006c2348e29069238e413a82ed00ea019c06381c5154e031203acbdf17b204bc5ee40678036019c0558c4480cf016c714834900ce00d467b4067831e05ac3c681d518850086010804880bf063c1c48167188605dc5a940498022012402f8bed179e29941878bba80bf012402f8011118d017e00380750022012466d8ccd19aa017c66c8527010e33742be850700ce339a03ac0070022012400d8c3919b6333466a807519b2149c0438cdd039e141c1688cd0810f032c66882ab16d501d60248011199a01d41918cd080930044024808717b630545a680f3178d02be6de8bb0810f0124057808717f6305c02f8c1d169e02c45e54087815e0124043805f027206346c78921038a00bc063c88b076a285c04483e102bd021e057804900222f445ec805f17ba149c0638be103ae087c283838706920c941968086818f285c19680fd177102be0248011015e2ed41498bde815f0044057818d018e36f45d985251685031e03a8dbd006102be00d802904c22e8c497893303aa04340b581b5027604cc0c2816903ee023e0068e328093004402480af011e0b1417d80071a0633fc2938b371a0e222c1a481c6815f017c047c2c505f6001c6cd8c408093004402480af000e023c06380c599d6285c065832d19f2097c1578a90811f031444583b50692063c0b581c50112082404740af809200440688007015e34246868c4503b2368c64240d1800e03446848c450ae22dca068c0cb071200c2065c01b05c60ec41a340498022017c02440c79a1a075c1e98168818b001c060c18f166e08e46434049809202bc03a80071a1a311467c81d912420e740be829a815f001c056c18f07122cdc62340ab83de2a4203ac4c700360b8c04c836508620d7c18583a506820a841f181c08033) (ReplayFast.packedGroup 6 0xe200ec037003200741318e3d030603bc02780519c2a3232027cd37009d007601b8019002a004401e801d0073045c6fc8b7a803b06c403f8b988033134400a8011001e007400a8011001e014400c81171c2a035c6fc80ef02da00e45aa811703ce2df201cc01509a200441d980e901d605140a0819f017e090c0de80b700720bdc091842704f60cfa028c00f002a0044059801b195e32d4659857d03ae09e201bc03700a234cc65e81b1172d0076266846d07620154153842f05ca007420e809480a30054008800f00a201a402c8d7900fe349a02cc01500d2003c008805100b2351469e8d431c2a03bc5f780eb06aa0f3a02cc015042a01a403f8b9e80a3006c658403d803632aa01bc059007a00dc02881e4807b00dc02882150079016601b8051002a0044655801b029211a44e1805880a301a400a40379c8e00dc007826303063234027cb37198100de72380368077085403f8b86806f00540088086802b00540318093004d005600a828f006d005600a852c806f005401d804f002a02440288085002a014401d8091006e35ac6a58d65022e0ab418c8a7f1ad1014601d8015012201440378aa5023e2ae2037c5e507a20682028c1b11729013e69c8d211a5a0b343178a98806f005401d8063006e359401a8d6e806f081403180351b06047c6ac4015802a00ec03180371c7a03bc0278e151915013e03c8e3d08d2052401180351a3606941328cba808f00d464b4037802a00ec0788047006e349c6638d0e806f00dc68b8cc71a79011e00a801900c600ec07880471a4a00d469481171a1e0ab418c8a7f1a45011e00a801900c600ec07880371a2e00d40d181171a7e0c5c69d40378012047c5f140198036322a00ac0510076018c00a81491c7a11a400c80238b1a011c10340199c7a03bc00c8037038606fa00cccab03862e2200ac0510076018c00c8023002a045c15e80d68047013c00a802300de045c0d882ad18222abc53f8b8c80df353c6a683211541008e1d1811b0186008c2b98074809f32ac6088aac803300ec0288019009e018c03d8035198e35da027ccab1ace02046a4401980a2018c01d8077006e013c03d80351aea35cc08b8018809f10e406d81dd009e01ba03dc0351aa101de65581b1171101d61c9821a80a3391c028402d811200b4045407182922a0a028c01b00c6014402ec14908d2081c2c68059828e01da028c2cb0035011e23481631bc500ee0078047012201d400780470122018c01d807a808f0264031804700a2014e6088a9480a3043c01d8153042207545ab4047824a014c0288099078a018c007804703e6304452a4047822e01c42368d1716ee2a4c0d3808d1a32044c2628d15097a12bc367809b013a011c04f405380a2055404c40518132015c0318059013100ee1e2846d076e014402980a5016a06cc05084c9007601742ae40a580a2014c5414059842a033406980ef01d204b402980588133003c00d800f0029025e0d88b928123006c65640578012094a015c0ed0366015c01540878036005203cc3791a3d018e7238063044a0134665836f1925018e031808700f2018c048809717260dbc5bc4097812e03b4075812d01de026405281bb014d0296076812d03762aca04cc1c31a3d025e0c1809701320294053c295066a2a82052c397166e37ec68740999c6e34aa04bce371a3d024665a8015191609041314087995a35c45c583751a41018e043828f00c5021e03180870012304c5f483751695021e03c8063010e002404b83ef01222fb204bcc1b03a22ff2043c379001208d2031c01b04c6060c0318cc5166e323a031c079005e323464c8063177500be00d826303062cdc0174085816635b203ecd41042a2e7203cc00f00f2391c00a407b842a05545ac4079801e391c00d4015802a32ba007c2e70292003a03acc111531019e0808245051a083a027c0db0202077402781bd051a0d4a02fcbfd166e2f8a02ec20306fd003e01f800f01d1016631e8a4e809b120400a404787561572021c195056100de01a8cb2802b00dc008801b002a2d8464d80691956010c6148011055a29f40878d96808700440348cab142e0cb411e8a7c806f010c01380150172011c63b8c7d006e07b453b4047804e11b404c82d5004e011c5ae8c89066a07b453c4047809211b404c804d03122b040238a50809b11b404c8af1194204f409f8c2704560722024c05d136a044c02680da8087006c020cb61195a326c19a81ed14f9005e10e8afc802b005400d8011191632d4008836f0689005600d80150522005c5b08cb5195a0a5419a8c9a806f2d6c19a8c76802b005402080370776075c15f8d8f15d9010600d80410086323c5ae81891911010e1b780588083322c65a82bf15e5005600a8041008608bc02c81d705de012446f805e80b33314654818916d101260c48b448083006c6458cb5019231e200ac015196e2d8c64e8335003602a465540158036012402082e304e60d2402c81d705c609bc00a891280b3323c5ae8d8d1911010600d8041009332d46628ca916d20b8c19d404186de322a00dc6170082261400482cd0035010e0db8bbc808306bc0248059008607fc020800900160dbc5dc404180d2019c0204043930a01640ff80790766075c03d807d09960ad4194835b065a01d4004804280eb0ecc0f8807480fb0dbc161407b84c2)))) (q (q (ReplayFast.packedGroup 5 0xc56780010779000e0018001044500165e18011177d0006002801300ca0002009c0050026001410a8c111475004e06e8000801f11ac21b4005800a0006000838f004e000400e8001001e0134013805b06de332a000c0130722004c007800106de2cc200fc12105760092000c00f00260dbc0008c048027004c134825900270dbc009800f042a2b2a009c013001e007c010836f0022016c6c28189173900861b7805b1ac5007e15f80110076007c0108aba803f06246088a5e801f003c7238c8b004e007602d8019809a324a00bc05b004d003e0078017071d003e0078017003200745978b2d029a00c450b832d164608f4523401d965a2c8c1568e4f1589006600b8c110701003e00b800f15e63044523400f802e0e3400b811702aa05440e2800f182229c200bc013003a004400b8af71822292200bc05b003a006457d801702262be413f814f1112003a00bc01715e1006602d801d0092008c00c801f027e2b9c10b8a3c80473044522401d8026007402d804d0699007602d8019003a007e0aa8c1114e9007609f804280330edc0e48231001e0b7c05d8200801f11b41db8231058e0222006c00f001a015a007c1ff001b0024006800f0032006c00a801900d208545a68b49059a18bc5264019829238f42348022801f007400c814903ba098c0c1800f0012303c5358c1905c2017a00cc019003b01fc0174019801a00bc0048a6b17fa0aec00f8c1f04b6019c13b8c18801b006400a8011001a00a400e8d28805300340158019005238f4077804716ca00d454e40298032003401580351a7e346c1e88a9c803b00d4015400d80320a4400e8037002a00ac00c8291005200b4018800d002200a406c81d5021a05ac1098169021622840b8811111aa234c558818f030a023a006c01101b232cc4cc8997195e29f40ea8389021a05ac0da800d027604cc0c281191c6500de00c80390056006400a802d052200c40a6801a805b00444458a17076a00b41be836b0096077c20a80a28057006401b8015002200ac54a801119160e2c68783e9057900ae0158037003200245f18beb05c22992015c037002a00440158c8b0022014a015c2cb00320a44027802b00620864447402b809e00dc00c8983059a36641c3802b025a12442a5810c809f00dc00c8d41153e0f4468e4037803200dc01cc291003900de00a8037002200e403f8096807300dc03f8037003201f408f803a806f006414880150022021c00ec2630306007471e814900e2367200ecd9b0061006601b8019007238f40778051003a005401c803704c6060c00c813f02d600c40e283b500e2022a01cc015006e0064008803d00da) (q (ReplayFast.packedGroup 4 0x1e0028c111cae05cc0088a58800b0044005800518f200140058011151604540088036800b001c002400b80120016008802900162ffc1888019098e003c0418005029a2ea2007c01b002200a40058c01001e2ffa00cc029001600446018bff06220064041800502562ea200cc01b0022002c6008311049a3014039800480170034014800b177200641138a62803700a4008801b17fe0c440028039006601a45338247180900e600d8311000a00441878a668033008c034801880371204006801b007205cc1c581e280732d1c1878a4c8053011c188802900220c4406c80391822299a014c0291c4a0012023c00d0012002c1518bd08087004401a4019803233cc0088cfd19da010c19a8b74808733cc00880a919f900ee0098c7880732ee40068004806700a45e74025859200940848045006604b401f802a806f035c5b78173199d00d600b8cce8063006c63c402f83ae2e4a015cb05158600ac584802f03122c1a017c02b161207cc561402b802200aa011c027004500b67128bf280532f4c5dc802700fe2f8402d8bdb00222f5c5e88029022626d43228bdc805701ac583402994c6085c5ec4023841633ba00cc00917c1005e71280170031008601380fa802f005c07d401d8016001c0024015802631f2006c00d0001004e00a80008007) (ReplayFast.packedGroup 3 0x18f4096803f008a007a004c00b001a27140f98009168d0036002823a801700140098011005a003408a8cdf00160abc0128296802300140098a8b1c4a29f2006c0050075002e0078035000a003c0068cf10016337a007c00500250036002810501720104006807f1565003608a810b01be00ba005c00500262dbc19a83a104bd0016002800b001a00440028a951822322a005c00b00850006000802a8017003400282e8800f008c63b820d14ed00160058005000e004453e4005800e004464d8005001e086431e400f801e0064002805d0001006600784cd000e004403483af0079003e007836f0009003e00380111969))) (q (ReplayFast.packedGroup 2 0x2a001c0050026000c00a831b006211ac0308b5a8013007400b800d0012327405c8ca903ae0e52006c0fb00060c6c013400985220082000c001046606c45b64001800200240d88a5280132a1c000c11d00020aec06b825b08fa034c0d580f680030aec08e80090002008c0d485e28003045c158800105c6) (q (ReplayFast.packedGroup 1 0x1c06a8009019e038c0b540098006000400280d501c205940864007800237440014005802e0006007800100070014004801318ee000c01180071caa) (ReplayFast.packedGroup 0 0x180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22029 : (runProg 6 (evenMask 217) (s22029,get4 s22029 0) p22029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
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
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s22029 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5577,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1548 96),Z6598,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2433 112),(R Z7366 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3707⟩,⟨⟨Z654,Z5828,Z654,Z654⟩,⟨(R Z1843 u4 4),(R (R Z6953 u70 70) u82 82),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2787,(R Z7497 u82 82),Z2787,Z2787⟩,Z4854⟩,⟨⟨(R u68 Z1025 68),Z6156,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u48 Z2048 48),(R Z7094 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,Z7622,Z3005,Z3005⟩,Z5173⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z6348,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2274 112),(R (R Z7251 u74 74) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,Z7819,Z3228,Z3228⟩,Z5353⟩⟩,⟨⟨⟨Z263,Z5669,Z263,Z263⟩,⟨(R u96 Z1601 96),Z6660,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2479 112),(R Z7397 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3829⟩,⟨⟨(R Z721 u70 70),Z5865,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6992 u70 70) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2833,(R (R Z7525 u82 82) u98 98),Z2833,Z2833⟩,Z5007⟩,⟨⟨(R u54 Z1114 54),(R Z6208 u74 74),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2121,(R Z7127 u89 89),Z2121,Z2121⟩,⟨(R Z3049 u115 115),(R Z7698 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5222⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R Z6376 u82 82),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2318,(R (R Z7293 u75 75) u82 82),Z2318,Z2318⟩,(R u48 (R u32 Z3280 32) 48),Z5414⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5738,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1647 96),(R Z6888 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,Z7419,Z2646,Z2646⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6038 u70 70) u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R Z7039 u74 74) u82 82),(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,⟨(R Z2892 u118 118),(R Z7545 u82 82),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5070⟩,⟨⟨Z1180,(R Z6264 u75 75),Z1180,Z1180⟩,⟨Z2168,Z7170,Z2168,Z2168⟩,⟨Z3104,(R Z7729 u89 89),Z3104,Z3104⟩,Z5254⟩,⟨⟨(R u96 Z1452 96),Z6428,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2346,(R (R Z7312 u75 75) u82 82),Z2346,Z2346⟩,Z3397,Z5458⟩⟩,⟨⟨⟨Z522,Z5779,Z522,Z522⟩,⟨Z1765,(R (R (R Z6918 u70 70) u75 75) u82 82),Z1765,Z1765⟩,⟨(R Z2676 u115 115),Z7454,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4769⟩,⟨⟨(R u3 Z953 3),(R Z6080 u70 70),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z2015,(R Z7067 u75 75),Z2015,Z2015⟩,⟨Z2978,(R Z7589 u98 98),Z2978,Z2978⟩,Z5127⟩,⟨⟨(R u96 Z1245 96),Z6313,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2229,(R (R Z7206 u74 74) u82 82),Z2229,Z2229⟩,⟨Z3158,(R Z7764 u98 98),Z3158,Z3158⟩,Z5283⟩,⟨⟨Z1508,(R Z6536 u98 98),Z1508,Z1508⟩,⟨(R u112 Z2387 112),(R Z7331 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3572,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5583,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1561 96),Z6606,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),(R Z7373 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3724⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5836,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u68 Z1853 68),(R (R Z6961 u70 70) u98 98),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2807,(R (R (R Z7512 u82 82) u89 89) u98 98),Z2807,Z2807⟩,Z4906⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6164,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u112 Z2064 112),Z7100,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7630,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5184⟩,⟨⟨Z1370,(R (R Z6357 u82 82) u89 89),Z1370,Z1370⟩,⟨Z2300,(R Z7257 u74 74),Z2300,Z2300⟩,⟨Z3235,Z7850,Z3235,Z3235⟩,Z5371⟩⟩,⟨⟨⟨Z300,Z5702,Z300,Z300⟩,⟨(R u96 Z1606 96),Z6672,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2483 112),(R Z7402 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3858⟩,⟨⟨Z736,Z5870,Z736,Z736⟩,⟨Z1924,(R (R Z6999 u70 70) u98 98),Z1924,Z1924⟩,⟨(R Z2838 u115 115),(R (R Z7530 u82 82) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5058⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R Z6236 u75 75),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7134 u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3055,(R Z7703 u89 89),Z3055,Z3055⟩,Z5232⟩,⟨⟨(R u32 Z1420 32),(R Z6392 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2328,(R Z7298 u75 75),Z2328,Z2328⟩,(R u112 (R u96 Z3306 96) 112),Z5427⟩⟩,⟨⟨⟨Z377,Z5744,Z377,Z377⟩,⟨(R u96 Z1651 96),(R Z6894 u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7434 u89 89) u98 98),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3882⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6046 u70 70) u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1977,(R Z7051 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2930 113),(R Z7561 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5091⟩,⟨⟨Z1193,(R Z6280 u75 75),Z1193,Z1193⟩,⟨Z2189,(R (R Z7180 u74 74) u75 75),Z2189,Z2189⟩,⟨Z3115,(R Z7733 u98 98),Z3115,Z3115⟩,Z5260⟩,⟨⟨(R u21 Z1474 21),Z6446,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2351 48),(R (R Z7317 u75 75) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3437,Z5464⟩⟩,⟨⟨⟨Z588,Z5792,Z588,Z588⟩,⟨(R u3 Z1783 3),(R (R Z6928 u70 70) u75 75),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2718 113),Z7460,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4779⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6108 u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2020,Z7079,Z2020,Z2020⟩,⟨Z2985,(R Z7594 u98 98),Z2985,Z2985⟩,Z5141⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6318,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2238 u75 75),(R (R Z7214 u74 74) u82 82),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u54 Z3167 54),Z7776,(R u54 Z3167 54),(R u54 Z3167 54)⟩,Z5293⟩,⟨⟨(R Z1516 u85 85),(R Z6556 u98 98),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2402 48),(R (R Z7346 u75 75) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3614,Z5503⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),Z5621,(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,⟨(R u32 Z1576 32),Z6624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),(R Z7379 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3758⟩,⟨⟨Z678,Z5850,Z678,Z678⟩,⟨Z1871,(R Z6969 u70 70),Z1871,Z1871⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7516 u82 82) u89 89),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4926⟩,⟨⟨(R u21 Z1096 21),(R Z6174 u74 74),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2083,Z7105,Z2083,Z2083⟩,⟨Z3031,(R (R Z7689 u89 89) u98 98),Z3031,Z3031⟩,Z5197⟩,⟨⟨Z1378,(R (R Z6362 u82 82) u98 98),Z1378,Z1378⟩,⟨Z2308,(R Z7263 u74 74),Z2308,Z2308⟩,Z3251,Z5386⟩⟩,⟨⟨⟨Z309,Z5720,Z309,Z309⟩,⟨(R u32 Z1629 32),Z6700,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2507 113),(R Z7407 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3862⟩,⟨⟨Z740,Z5895,Z740,Z740⟩,⟨(R u54 Z1932 54),(R Z7007 u70 70),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2843 54),(R Z7536 u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z5062⟩,⟨⟨(R u21 Z1151 21),(R Z6242 u75 75),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2141,Z7144,Z2141,Z2141⟩,⟨Z3075,(R Z7708 u89 89),Z3075,Z3075⟩,Z5239⟩,⟨⟨(R u32 Z1430 32),(R Z6405 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2338,(R Z7303 u75 75),Z2338,Z2338⟩,Z3333,Z5434⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5748,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1655 96),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2667,(R Z7445 u98 98),Z2667,Z2667⟩,Z3886⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R (R Z6064 u70 70) u98 98),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1991,(R Z7055 u75 75),Z1991,Z1991⟩,⟨Z2946,(R Z7580 u89 89),Z2946,Z2946⟩,Z5100⟩,⟨⟨(R u32 Z1209 32),(R Z6292 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2204,(R (R Z7187 u74 74) u75 75),Z2204,Z2204⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7739 u98 98),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5264⟩,⟨⟨(R u21 Z1481 21),(R Z6500 u89 89),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2361 48),(R (R Z7322 u75 75) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3455,Z5478⟩⟩,⟨⟨⟨Z618,Z5803,Z618,Z618⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6937 u70 70),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u54 Z2748 54),Z7484,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4783⟩,⟨⟨Z991,Z6118,Z991,Z991⟩,⟨Z2025,(R (R Z7085 u82 82) u98 98),Z2025,Z2025⟩,⟨Z2991,Z7598,Z2991,Z2991⟩,Z5145⟩,⟨⟨Z1312,Z6328,Z1312,Z1312⟩,⟨(R u48 Z2249 48),(R Z7219 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3190,Z7781,Z3190,Z3190⟩,Z5305⟩,⟨⟨(R u32 Z1521 32),(R Z6568 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2407 48),(R (R Z7352 u75 75) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5649,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1580 32),Z6640,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),(R Z7387 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3762⟩,⟨⟨Z695,Z5859,Z695,Z695⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6985 u70 70) u89 89),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2822,(R (R Z7521 u82 82) u89 89),Z2822,Z2822⟩,Z4935⟩,⟨⟨(R u21 Z1103 21),(R (R Z6192 u74 74) u89 89),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7120 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3041,(R (R Z7694 u89 89) u98 98),Z3041,Z3041⟩,Z5217⟩,⟨⟨Z1404,(R Z6367 u82 82),Z1404,Z1404⟩,⟨Z2313,(R Z7271 u74 74),Z2313,Z2313⟩,Z3261,Z5408⟩⟩,⟨⟨⟨Z346,Z5727,Z346,Z346⟩,⟨(R u96 Z1643 96),Z6712,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2550 113),(R Z7412 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3874⟩,⟨⟨(R Z773 u75 75),Z5946,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u54 Z1941 54),(R Z7018 u70 70),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2865,(R Z7540 u82 82),Z2865,Z2865⟩,Z5066⟩,⟨⟨(R u21 Z1161 21),(R (R Z6254 u75 75) u98 98),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2156,Z7161,Z2156,Z2156⟩,⟨Z3093,(R Z7714 u89 89),Z3093,Z3093⟩,Z5244⟩,⟨⟨(R u96 Z1444 96),(R Z6412 u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2342,(R (R Z7307 u75 75) u82 82),Z2342,Z2342⟩,Z3340,Z5441⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5757,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1723,(R (R Z6908 u70 70) u74 74),Z1723,Z1723⟩,⟨Z2672,(R Z7450 u98 98),Z2672,Z2672⟩,Z4751⟩,⟨⟨Z936,(R Z6070 u70 70),Z936,Z936⟩,⟨Z2007,(R Z7062 u75 75),Z2007,Z2007⟩,⟨Z2965,(R Z7585 u89 89),Z2965,Z2965⟩,Z5116⟩,⟨⟨(R u32 Z1221 32),(R Z6306 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,(R Z7195 u74 74),Z2217,Z2217⟩,⟨Z3154,(R Z7752 u98 98),Z3154,Z3154⟩,Z5272⟩,⟨⟨Z1485,(R Z6520 u89 89),Z1485,Z1485⟩,⟨(R u112 Z2376 112),(R Z7326 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3465,Z5487⟩⟩,⟨⟨⟨Z634,Z5812,Z634,Z634⟩,⟨Z1824,(R (R (R Z6948 u70 70) u82 82) u89 89),Z1824,Z1824⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7492 u82 82),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4806⟩,⟨⟨(R u68 Z1021 68),Z6136,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u48 Z2035 48),(R Z7089 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2996,Z7610,Z2996,Z2996⟩,Z5159⟩,⟨⟨Z1327,Z6340,Z1327,Z1327⟩,⟨(R u48 Z2260 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3210 u118 118),Z7795,(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5309⟩,⟨⟨(R u32 Z1531 32),Z6580,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2411 48),(R (R Z7358 u75 75) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3656,Z5541⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5579,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1549 96),Z6600,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2434 112),(R Z7367 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3708⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5832,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1850,(R (R Z6955 u70 70) u82 82),Z1850,Z1850⟩,⟨Z2795,(R Z7498 u82 82),Z2795,Z2795⟩,Z4899⟩,⟨⟨(R Z1037 u82 82),Z6158,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u48 Z2050 48),(R Z7096 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,Z7627,Z3006,Z3006⟩,Z5178⟩,⟨⟨Z1360,(R Z6349 u82 82),Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R (R Z7253 u74 74) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3229,Z7828,Z3229,Z3229⟩,Z5359⟩⟩,⟨⟨⟨Z267,Z5673,Z267,Z267⟩,⟨(R u96 Z1602 96),Z6664,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2480 112),(R Z7398 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3830⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5866,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6993 u70 70) u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2834 u115 115),(R (R Z7527 u82 82) u98 98),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z5027⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6218 u74 74),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z2130 u97 97),(R Z7128 u98 98),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3050 u115 115),(R Z7699 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5224⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R Z6380 u82 82),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2319,(R Z7294 u75 75),Z2319,Z2319⟩,(R u48 (R u32 Z3283 32) 48),Z5415⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5739,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R (R Z6890 u70 70) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2647,Z7420,Z2647,Z2647⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6040 u70 70) u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z7040 u74 74),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R u113 Z2921 113),(R Z7548 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5071⟩,⟨⟨Z1181,(R Z6270 u75 75),Z1181,Z1181⟩,⟨(R Z2183 u98 98),(R (R Z7173 u74 74) u75 75),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3105,(R Z7730 u89 89),Z3105,Z3105⟩,Z5256⟩,⟨⟨(R u96 Z1457 96),Z6433,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2347,(R (R Z7313 u75 75) u82 82),Z2347,Z2347⟩,Z3399,Z5459⟩⟩,⟨⟨⟨(R u3 Z530 3),Z5784,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1770,(R (R Z6919 u70 70) u75 75),Z1770,Z1770⟩,⟨(R Z2677 u115 115),Z7455,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z4771⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6088 u70 70),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z2016,(R Z7068 u82 82),Z2016,Z2016⟩,⟨Z2979,(R Z7590 u98 98),Z2979,Z2979⟩,Z5133⟩,⟨⟨(R u96 Z1247 96),Z6314,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2232,(R (R Z7207 u74 74) u82 82),Z2232,Z2232⟩,⟨(R u54 Z3163 54),(R Z7765 u98 98),(R u54 Z3163 54),(R u54 Z3163 54)⟩,Z5287⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z6540 u98 98),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2388 112),(R (R (R Z7343 u75 75) u89 89) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3589,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5585,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1573 32),Z6608,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2458 48),(R Z7374 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3733⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5837,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u68 Z1854 68),(R Z6962 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7513 u82 82) u89 89),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4910⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6166,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u112 Z2067 112),Z7101,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7631,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5185⟩,⟨⟨Z1374,(R (R Z6359 u82 82) u89 89),Z1374,Z1374⟩,⟨Z2303,(R Z7258 u74 74),Z2303,Z2303⟩,Z3236,Z5372⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5704,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1607 96),Z6692,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2484 112),(R Z7403 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859⟩,⟨⟨Z737,Z5871,Z737,Z737⟩,⟨(R u54 Z1927 54),(R (R Z7000 u70 70) u98 98),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2839 u115 115),(R Z7531 u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z5059⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R Z6238 u75 75) u82 82),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7135 u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3056,(R Z7704 u89 89),Z3056,Z3056⟩,Z5233⟩,⟨⟨(R u32 Z1424 32),(R Z6396 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2329,(R Z7299 u75 75),Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112),Z5428⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5745,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1652 96),(R Z6900 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7435 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3883⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6048 u70 70) u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1980,(R Z7052 u74 74),Z1980,Z1980⟩,⟨(R u113 Z2933 113),(R Z7563 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5093⟩,⟨⟨(R Z1196 u85 85),(R Z6282 u75 75),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2192,(R (R Z7181 u74 74) u75 75),Z2192,Z2192⟩,⟨Z3121,(R Z7734 u98 98),Z3121,Z3121⟩,Z5261⟩,⟨⟨Z1476,Z6448,Z1476,Z1476⟩,⟨(R u48 Z2352 48),(R (R Z7318 u75 75) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3439,Z5467⟩⟩,⟨⟨⟨(R Z590 u4 4),Z5794,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6931 u70 70) u75 75),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2719 113),Z7476,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4780⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6110,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2021,Z7080,Z2021,Z2021⟩,⟨Z2988,(R Z7595 u98 98),Z2988,Z2988⟩,Z5142⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6320,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2240 u75 75),(R (R Z7216 u74 74) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u54 Z3175 54),Z7778,(R u54 Z3175 54),(R u54 Z3175 54)⟩,Z5298⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R Z6560 u98 98),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2403 48),(R (R Z7347 u75 75) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3615,Z5504⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z5623,(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨(R u32 Z1577 32),Z6628,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7382 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3759⟩,⟨⟨Z679,Z5853,Z679,Z679⟩,⟨Z1873,(R (R (R Z6982 u70 70) u89 89) u98 98),Z1873,Z1873⟩,⟨Z2815,(R (R Z7518 u82 82) u89 89),Z2815,Z2815⟩,Z4932⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R (R Z6178 u74 74) u82 82),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2084,Z7106,Z2084,Z2084⟩,⟨Z3032,(R (R Z7690 u89 89) u98 98),Z3032,Z3032⟩,Z5203⟩,⟨⟨Z1380,(R (R Z6363 u82 82) u98 98),Z1380,Z1380⟩,⟨Z2310,(R Z7264 u74 74),Z2310,Z2310⟩,Z3252,Z5388⟩⟩,⟨⟨⟨Z310,Z5721,Z310,Z310⟩,⟨(R u32 Z1631 32),Z6704,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2508 113),(R Z7408 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3863⟩,⟨⟨Z749,(R Z5914 u98 98),Z749,Z749⟩,⟨(R u54 Z1934 54),(R Z7008 u70 70),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2844 54),(R Z7537 u82 82),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z5063⟩,⟨⟨(R u21 Z1152 21),(R Z6243 u75 75),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2144,Z7148,Z2144,Z2144⟩,⟨Z3077,(R Z7709 u89 89),Z3077,Z3077⟩,Z5240⟩,⟨⟨(R u32 Z1431 32),(R Z6408 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2339,(R Z7304 u75 75),Z2339,Z2339⟩,Z3335,Z5436⟩⟩,⟨⟨⟨Z471,Z5749,Z471,Z471⟩,⟨(R u96 Z1656 96),(R (R Z6904 u70 70) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2668,(R Z7446 u98 98),Z2668,Z2668⟩,Z4733⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6065 u70 70),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1993,(R (R Z7057 u75 75) u89 89),Z1993,Z1993⟩,⟨Z2958,(R Z7581 u89 89),Z2958,Z2958⟩,Z5103⟩,⟨⟨(R u32 Z1215 32),(R Z6294 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2205,(R Z7189 u74 74),Z2205,Z2205⟩,⟨Z3133,(R Z7741 u98 98),Z3133,Z3133⟩,Z5265⟩,⟨⟨Z1482,(R Z6504 u89 89),Z1482,Z1482⟩,⟨(R u48 Z2362 48),(R Z7323 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3456,Z5479⟩⟩,⟨⟨⟨Z621,Z5805,Z621,Z621⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6940 u70 70),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u54 Z2749 54),Z7488,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4800⟩,⟨⟨Z993,(R Z6126 u89 89),Z993,Z993⟩,⟨Z2027,(R Z7086 u82 82),Z2027,Z2027⟩,⟨Z2993,Z7604,Z2993,Z2993⟩,Z5146⟩,⟨⟨Z1315,Z6334,Z1315,Z1315⟩,⟨(R u48 Z2254 48),(R Z7225 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,Z7785,Z3191,Z3191⟩,Z5306⟩,⟨⟨(R u32 Z1522 32),Z6572,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2408 48),(R (R Z7353 u75 75) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3619,Z5537⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5658,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1581 32),Z6644,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),(R Z7394 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3763⟩,⟨⟨Z697,Z5860,Z697,Z697⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6989 u70 70) u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2823,(R (R Z7522 u82 82) u98 98),Z2823,Z2823⟩,Z4955⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R (R Z6196 u74 74) u98 98),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7122 u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3044,(R (R Z7695 u89 89) u98 98),Z3044,Z3044⟩,Z5219⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z6368 u82 82),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2314,(R Z7288 u74 74),Z2314,Z2314⟩,Z3262,Z5410⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5730,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1644 96),(R (R Z6884 u70 70) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u118 118),(R Z7413 u98 98),(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z2574 u82 82) u98 98) u118 118)⟩,Z3875⟩,⟨⟨(R Z775 u75 75),Z5951,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u54 Z1943 54),(R Z7021 u70 70),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2887 u118 118),(R Z7542 u82 82),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z5067⟩,⟨⟨(R u21 Z1163 21),(R Z6258 u75 75),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2158,Z7162,Z2158,Z2158⟩,⟨Z3099,(R Z7719 u89 89),Z3099,Z3099⟩,Z5245⟩,⟨⟨(R u96 Z1445 96),Z6420,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2343,(R (R (R Z7309 u75 75) u82 82) u89 89),Z2343,Z2343⟩,Z3341,Z5450⟩⟩,⟨⟨⟨(R u3 Z517 3),Z5759,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6909 u70 70) u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2673,(R Z7451 u98 98),Z2673,Z2673⟩,Z4753⟩,⟨⟨Z941,(R Z6072 u70 70),Z941,Z941⟩,⟨Z2009,(R Z7064 u75 75),Z2009,Z2009⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7586 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5118⟩,⟨⟨(R u96 Z1235 96),(R Z6308 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2218,(R (R Z7202 u74 74) u82 82),Z2218,Z2218⟩,⟨Z3155,(R Z7753 u98 98),Z3155,Z3155⟩,Z5278⟩,⟨⟨(R u21 Z1486 21),(R Z6524 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2377 112),(R Z7328 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3510,Z5491⟩⟩,⟨⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5813,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1830,(R (R (R Z6949 u70 70) u82 82) u98 98),Z1830,Z1830⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7493 u82 82),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4808⟩,⟨⟨Z1022,Z6142,Z1022,Z1022⟩,⟨(R u48 Z2039 48),(R Z7091 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2997,Z7612,Z2997,Z2997⟩,Z5160⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6342,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,Z7797,Z3211,Z3211⟩,Z5310⟩,⟨⟨(R u32 Z1532 32),Z6588,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2428 112),(R (R Z7360 u75 75) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3680,Z5557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5581,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1556 96),Z6602,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2435 112),(R Z7369 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3710⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5833,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u68 Z1851 68),(R (R Z6956 u70 70) u82 82),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2796,(R Z7499 u82 82),Z2796,Z2796⟩,Z4900⟩,⟨⟨(R u21 Z1044 21),Z6160,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2058 112),(R Z7097 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z7628,Z3018,Z3018⟩,Z5179⟩,⟨⟨Z1364,(R Z6351 u82 82),Z1364,Z1364⟩,⟨(R u112 Z2279 112),(R (R Z7254 u74 74) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3233,Z7829,Z3233,Z3233⟩,Z5360⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5674,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1604 96),Z6668,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2481 112),(R (R Z7400 u82 82) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3831⟩,⟨⟨Z724,Z5867,Z724,Z724⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6994 u70 70) u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2835 u115 115),(R (R Z7528 u82 82) u98 98),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z5053⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R Z6224 u74 74),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7130 u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3052,(R Z7701 u89 89),Z3052,Z3052⟩,Z5230⟩,⟨⟨(R u32 Z1414 32),(R Z6388 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2326,(R (R Z7296 u75 75) u89 89),Z2326,Z2326⟩,(R u48 (R u32 Z3284 32) 48),Z5416⟩⟩,⟨⟨⟨Z353,Z5741,Z353,Z353⟩,⟨(R u96 Z1649 96),(R (R Z6891 u70 70) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2648,Z7421,Z2648,Z2648⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6042 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z7044 u74 74),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2924 113),(R Z7551 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5072⟩,⟨⟨Z1191,(R Z6272 u75 75),Z1191,Z1191⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R (R Z7174 u74 74) u75 75) u82 82),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3108,(R Z7731 u89 89),Z3108,Z3108⟩,Z5258⟩,⟨⟨Z1466,Z6436,Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R (R Z7314 u75 75) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433,Z5460⟩⟩,⟨⟨⟨Z531,Z5785,Z531,Z531⟩,⟨(R u3 Z1772 3),(R (R (R Z6921 u70 70) u75 75) u89 89),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z2678 u115 115),Z7458,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4773⟩,⟨⟨Z967,(R Z6096 u70 70),Z967,Z967⟩,⟨Z2018,(R Z7072 u98 98),Z2018,Z2018⟩,⟨Z2983,(R Z7591 u98 98),Z2983,Z2983⟩,Z5139⟩,⟨⟨Z1255,Z6315,Z1255,Z1255⟩,⟨Z2236,(R (R Z7211 u74 74) u82 82),Z2236,Z2236⟩,⟨Z3165,Z7769,Z3165,Z3165⟩,Z5289⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6544 u98 98),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2389 112),(R (R Z7344 u75 75) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3591,Z5498⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u4 4),Z5603,(R (R u3 Z113 3) u4 4),(R (R u3 Z113 3) u4 4)⟩,⟨(R u32 Z1574 32),Z6616,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2461 48),(R Z7375 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3739⟩,⟨⟨Z676,Z5848,Z676,Z676⟩,⟨(R u68 Z1863 68),(R Z6963 u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7514 u82 82) u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4912⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6168,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u112 Z2073 112),Z7103,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7632,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5186⟩,⟨⟨Z1375,(R (R Z6360 u82 82) u89 89),Z1375,Z1375⟩,⟨Z2305,(R Z7261 u74 74),Z2305,Z2305⟩,Z3248,Z5376⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5707,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u96 Z1608 96),Z6696,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2485 112),(R Z7404 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860⟩,⟨⟨Z738,Z5883,Z738,Z738⟩,⟨(R u54 Z1930 54),(R Z7001 u70 70),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2840,(R Z7532 u82 82),Z2840,Z2840⟩,Z5060⟩,⟨⟨Z1148,(R (R Z6240 u75 75) u82 82),Z1148,Z1148⟩,⟨Z2136,Z7137,Z2136,Z2136⟩,⟨Z3060,(R Z7705 u89 89),Z3060,Z3060⟩,Z5234⟩,⟨⟨(R u32 Z1425 32),(R Z6398 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,(R Z7300 u75 75),Z2332,Z2332⟩,(R u112 (R u96 Z3310 96) 112),Z5429⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5746,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1653 96),(R (R (R Z6901 u70 70) u74 74) u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7438 u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3884⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6058 u70 70) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1989,(R Z7053 u75 75),Z1989,Z1989⟩,⟨(R u113 Z2936 113),(R (R Z7578 u89 89) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5097⟩,⟨⟨(R Z1198 u85 85),(R Z6288 u75 75),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2201,(R (R Z7184 u74 74) u75 75),Z2201,Z2201⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7735 u98 98),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5262⟩,⟨⟨(R u21 Z1477 21),(R (R Z6496 u89 89) u98 98),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2359 48),(R (R Z7319 u75 75) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3452,Z5473⟩⟩,⟨⟨⟨(R Z591 u4 4),Z5796,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1796,(R (R Z6932 u70 70) u82 82),Z1796,Z1796⟩,⟨(R u113 Z2724 113),Z7477,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4781⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6112,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2022,(R Z7082 u82 82),Z2022,Z2022⟩,⟨Z2989,(R Z7596 u98 98),Z2989,Z2989⟩,Z5143⟩,⟨⟨Z1307,Z6324,Z1307,Z1307⟩,⟨(R u48 Z2243 48),(R (R Z7217 u74 74) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u54 Z3176 54),Z7779,(R u54 Z3176 54),(R u54 Z3176 54)⟩,Z5303⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R Z6564 u98 98),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z7349 u75 75) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3616,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z5643,(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u32 Z1578 32),Z6632,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),(R Z7384 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3760⟩,⟨⟨Z680,Z5857,Z680,Z680⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6983 u70 70) u89 89),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2817,(R (R Z7519 u82 82) u89 89),Z2817,Z2817⟩,Z4933⟩,⟨⟨(R u21 Z1101 21),(R (R Z6180 u74 74) u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z7118 u89 89) u98 98),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3035,(R (R Z7691 u89 89) u98 98),Z3035,Z3035⟩,Z5211⟩,⟨⟨Z1383,(R (R Z6364 u82 82) u98 98),Z1383,Z1383⟩,⟨Z2311,(R Z7265 u74 74),Z2311,Z2311⟩,Z3258,Z5404⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5722,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u32 Z1636 32),Z6708,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2515 113),(R Z7409 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3864⟩,⟨⟨Z764,Z5922,Z764,Z764⟩,⟨(R u54 Z1936 54),(R Z7009 u70 70),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2852 54),(R Z7538 u82 82),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z5064⟩,⟨⟨(R u21 Z1159 21),(R Z6244 u75 75),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2145,Z7150,Z2145,Z2145⟩,⟨Z3078,(R Z7710 u89 89),Z3078,Z3078⟩,Z5242⟩,⟨⟨(R u32 Z1432 32),(R Z6409 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2340,(R Z7305 u75 75),Z2340,Z2340⟩,Z3337,Z5439⟩⟩,⟨⟨⟨Z472,Z5750,Z472,Z472⟩,⟨(R u96 Z1657 96),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2670,(R Z7447 u98 98),Z2670,Z2670⟩,Z4736⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6067 u70 70),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2002,(R (R Z7058 u75 75) u98 98),Z2002,Z2002⟩,⟨Z2959,(R Z7582 u89 89),Z2959,Z2959⟩,Z5104⟩,⟨⟨(R u32 Z1218 32),(R Z6296 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2209,(R (R Z7191 u74 74) u89 89),Z2209,Z2209⟩,⟨Z3152,(R Z7746 u98 98),Z3152,Z3152⟩,Z5266⟩,⟨⟨(R u21 Z1483 21),(R Z6508 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2364 48),(R Z7324 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3458,Z5480⟩⟩,⟨⟨⟨Z622,Z5807,Z622,Z622⟩,⟨Z1818,(R Z6942 u70 70),Z1818,Z1818⟩,⟨(R u54 Z2750 54),(R (R Z7490 u82 82) u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4802⟩,⟨⟨Z1002,(R Z6128 u89 89),Z1002,Z1002⟩,⟨Z2028,(R Z7087 u82 82),Z2028,Z2028⟩,⟨Z2994,Z7605,Z2994,Z2994⟩,Z5147⟩,⟨⟨Z1316,Z6336,Z1316,Z1316⟩,⟨(R u48 Z2255 48),(R Z7226 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3206 u118 118),Z7792,(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z5307⟩,⟨⟨(R u32 Z1523 32),Z6574,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2409 48),(R (R Z7355 u75 75) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620,Z5538⟩⟩⟩,⟨⟨⟨⟨Z261,Z5662,Z261,Z261⟩,⟨(R u32 Z1582 32),Z6648,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),(R Z7395 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3764⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5863,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1899,(R (R Z6990 u70 70) u89 89),Z1899,Z1899⟩,⟨Z2828,(R (R Z7523 u82 82) u98 98),Z2828,Z2828⟩,Z4957⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z6202 u74 74),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2110,(R Z7124 u89 89),Z2110,Z2110⟩,⟨(R Z3046 u115 115),(R (R Z7696 u89 89) u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5220⟩,⟨⟨(R Z1408 u89 89),(R Z6370 u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2315,(R Z7289 u74 74),Z2315,Z2315⟩,Z3264,Z5411⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5733,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1645 96),(R Z6886 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2628,Z7414,Z2628,Z2628⟩,Z3876⟩,⟨⟨Z777,(R Z6030 u70 70),Z777,Z777⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z7032 u70 70),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2888 u118 118),(R Z7543 u82 82),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z5068⟩,⟨⟨(R u21 Z1164 21),(R Z6260 u75 75),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2159,Z7168,Z2159,Z2159⟩,⟨Z3101,(R Z7727 u89 89),Z3101,Z3101⟩,Z5247⟩,⟨⟨(R u96 Z1446 96),Z6421,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2344,(R (R (R Z7310 u75 75) u82 82) u98 98),Z2344,Z2344⟩,Z3394,Z5453⟩⟩,⟨⟨⟨Z518,Z5775,Z518,Z518⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6914 u70 70) u74 74),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2674,(R Z7452 u98 98),Z2674,Z2674⟩,Z4757⟩,⟨⟨(R u3 Z942 3),(R Z6074 u70 70),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2010,(R Z7065 u75 75),Z2010,Z2010⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7587 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5122⟩,⟨⟨(R u96 Z1236 96),(R Z6310 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2223,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2223,Z2223⟩,⟨Z3156,(R Z7755 u98 98),Z3156,Z3156⟩,Z5280⟩,⟨⟨Z1489,(R Z6528 u89 89),Z1489,Z1489⟩,⟨(R u112 Z2385 112),(R Z7329 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3515,Z5492⟩⟩,⟨⟨⟨Z647,Z5814,Z647,Z647⟩,⟨Z1839,(R (R Z6950 u70 70) u82 82),Z1839,Z1839⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7494 u82 82),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4809⟩,⟨⟨(R u68 Z1023 68),Z6144,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u48 Z2041 48),(R Z7092 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2998,Z7617,Z2998,Z2998⟩,Z5163⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6344,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3222,Z7806,Z3222,Z3222⟩,Z5312⟩,⟨⟨(R u32 Z1534 32),Z6592,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2429 112),(R (R Z7361 u75 75) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3684,Z5563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5582,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1558 96),Z6604,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2437 112),(R Z7370 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3719⟩,⟨⟨(R Z668 u69 69),Z5834,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1852,(R (R Z6960 u70 70) u89 89),Z1852,Z1852⟩,⟨Z2797,(R Z7500 u82 82),Z2797,Z2797⟩,Z4904⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z6162,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u112 Z2061 112),Z7098,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7629,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5183⟩,⟨⟨Z1369,(R Z6352 u82 82),Z1369,Z1369⟩,⟨Z2295,(R (R Z7256 u74 74) u98 98),Z2295,Z2295⟩,⟨Z3234,Z7849,Z3234,Z3234⟩,Z5368⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5698,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1605 96),Z6670,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2482 112),(R (R Z7401 u82 82) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3832⟩,⟨⟨Z735,Z5869,Z735,Z735⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6997 u70 70) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2836 u115 115),(R (R Z7529 u82 82) u98 98),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z5057⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z6232 u74 74),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7131 u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3054,(R Z7702 u89 89),Z3054,Z3054⟩,Z5231⟩,⟨⟨(R u32 Z1419 32),(R Z6389 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2327,(R (R Z7297 u75 75) u98 98),Z2327,Z2327⟩,(R u112 (R u96 Z3300 96) 112),Z5423⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5743,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1650 96),(R Z6892 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7422,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3881⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6045 u70 70) u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R Z7045 u74 74),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2927 113),(R Z7553 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5083⟩,⟨⟨Z1192,(R Z6278 u75 75),Z1192,Z1192⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7175 u74 74) u75 75),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3109,(R Z7732 u89 89),Z3109,Z3109⟩,Z5259⟩,⟨⟨(R u21 Z1471 21),Z6444,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2350 48),(R (R Z7316 u75 75) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434,Z5462⟩⟩,⟨⟨⟨(R u3 Z532 3),Z5787,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u3 Z1774 3),(R (R Z6923 u70 70) u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2679 u115 115),Z7459,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4775⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6106 u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2019,Z7076,Z2019,Z2019⟩,⟨Z2984,(R Z7593 u98 98),Z2984,Z2984⟩,Z5140⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6316,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2237 u75 75),(R (R Z7212 u74 74) u82 82),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u54 Z3166 54),Z7773,(R u54 Z3166 54),(R u54 Z3166 54)⟩,Z5290⟩,⟨⟨(R Z1515 u89 89),(R Z6548 u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2390 112),(R (R Z7345 u75 75) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3596,Z5501⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z179 66) 68),Z5618,(R u68 (R u66 Z179 66) 68),(R u68 (R u66 Z179 66) 68)⟩,⟨(R u32 Z1575 32),Z6620,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),(R Z7376 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3741⟩,⟨⟨Z677,Z5849,Z677,Z677⟩,⟨(R Z1865 u98 98),(R Z6964 u70 70),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7515 u82 82) u89 89),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4916⟩,⟨⟨Z1095,(R (R Z6170 u74 74) u75 75),Z1095,Z1095⟩,⟨(R u112 Z2074 112),Z7104,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3028,(R (R Z7688 u89 89) u98 98),Z3028,Z3028⟩,Z5189⟩,⟨⟨Z1376,(R (R Z6361 u82 82) u98 98),Z1376,Z1376⟩,⟨Z2306,(R Z7262 u74 74),Z2306,Z2306⟩,Z3250,Z5381⟩⟩,⟨⟨⟨Z308,Z5712,Z308,Z308⟩,⟨(R u32 Z1628 32),Z6698,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2487 112),(R Z7405 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩,⟨⟨Z739,(R Z5887 u74 74),Z739,Z739⟩,⟨Z1931,(R Z7003 u70 70),Z1931,Z1931⟩,⟨(R u54 Z2841 54),(R Z7535 u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5061⟩,⟨⟨(R u21 Z1149 21),(R Z6241 u75 75),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2138,Z7138,Z2138,Z2138⟩,⟨Z3061,(R Z7706 u89 89),Z3061,Z3061⟩,Z5236⟩,⟨⟨(R u32 Z1426 32),(R Z6400 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2333,(R Z7301 u75 75),Z2333,Z2333⟩,Z3331,Z5430⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5747,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1654 96),(R (R Z6902 u70 70) u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2666,(R Z7444 u98 98),Z2666,Z2666⟩,Z3885⟩,⟨⟨Z894,(R (R Z6062 u70 70) u98 98),Z894,Z894⟩,⟨Z1990,(R (R Z7054 u75 75) u82 82),Z1990,Z1990⟩,⟨(R Z2942 u89 89),(R Z7579 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z5098⟩,⟨⟨(R u32 Z1206 32),(R Z6290 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2203,(R (R Z7186 u74 74) u75 75),Z2203,Z2203⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7737 u98 98),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5263⟩,⟨⟨(R u21 Z1480 21),(R Z6498 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2360 48),(R (R Z7321 u75 75) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3454,Z5477⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),Z5800,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6936 u70 70) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2731 u85 85) u118 118),Z7483,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4782⟩,⟨⟨Z989,(R Z6114 u82 82),Z989,Z989⟩,⟨Z2024,(R (R Z7084 u82 82) u89 89),Z2024,Z2024⟩,⟨Z2990,Z7597,Z2990,Z2990⟩,Z5144⟩,⟨⟨Z1309,Z6326,Z1309,Z1309⟩,⟨(R u48 Z2248 48),(R Z7218 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z7780,Z3181,Z3181⟩,Z5304⟩,⟨⟨(R u32 Z1520 32),(R Z6566 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2405 48),(R (R Z7350 u75 75) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3617,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5648,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1579 32),Z6637,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2474 112),(R Z7386 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3761⟩,⟨⟨Z694,Z5858,Z694,Z694⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6984 u70 70) u89 89),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2821,(R (R Z7520 u82 82) u89 89),Z2821,Z2821⟩,Z4934⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R (R Z6190 u74 74) u89 89),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7119 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3037,(R (R Z7693 u89 89) u98 98),Z3037,Z3037⟩,Z5213⟩,⟨⟨Z1395,(R Z6365 u82 82),Z1395,Z1395⟩,⟨Z2312,(R Z7269 u74 74),Z2312,Z2312⟩,Z3260,Z5405⟩⟩,⟨⟨⟨Z335,Z5723,Z335,Z335⟩,⟨(R u32 Z1642 32),Z6710,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7410 u82 82),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3873⟩,⟨⟨Z765,Z5930,Z765,Z765⟩,⟨Z1937,(R Z7014 u70 70),Z1937,Z1937⟩,⟨(R u54 Z2853 54),(R Z7539 u82 82),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z5065⟩,⟨⟨(R u21 Z1160 21),(R (R Z6252 u75 75) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2146,Z7152,Z2146,Z2146⟩,⟨Z3080,(R Z7712 u89 89),Z3080,Z3080⟩,Z5243⟩,⟨⟨(R u96 Z1440 96),(R Z6410 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2341,(R Z7306 u75 75),Z2341,Z2341⟩,Z3339,Z5440⟩⟩,⟨⟨⟨Z475,Z5751,Z475,Z475⟩,⟨(R u96 Z1658 96),(R (R (R Z6907 u70 70) u74 74) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2671,(R Z7449 u98 98),Z2671,Z2671⟩,Z4742⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6068 u70 70),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2004,(R Z7060 u75 75),Z2004,Z2004⟩,⟨Z2962,(R Z7584 u89 89),Z2962,Z2962⟩,Z5110⟩,⟨⟨(R u32 Z1219 32),Z6298,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2212,(R Z7193 u74 74),Z2212,Z2212⟩,⟨Z3153,(R Z7747 u98 98),Z3153,Z3153⟩,Z5267⟩,⟨⟨(R u21 Z1484 21),(R Z6512 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2375 112),(R Z7325 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3460,Z5484⟩⟩,⟨⟨⟨Z628,Z5811,Z628,Z628⟩,⟨Z1821,(R (R Z6946 u70 70) u82 82),Z1821,Z1821⟩,⟨(R u54 Z2754 54),(R (R Z7491 u82 82) u98 98),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4804⟩,⟨⟨(R Z1014 u4 4),(R Z6131 u98 98),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u48 Z2032 48),(R Z7088 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2995,Z7606,Z2995,Z2995⟩,Z5158⟩,⟨⟨Z1317,Z6338,Z1317,Z1317⟩,⟨(R u48 Z2259 48),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3208 u118 118),Z7794,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5308⟩,⟨⟨(R u32 Z1530 32),Z6576,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2410 48),(R (R Z7356 u75 75) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3652,Z5540⟩⟩⟩,⟨⟨⟨⟨Z262,Z5668,Z262,Z262⟩,⟨(R u96 Z1599 96),Z6652,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z7396 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3827⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5864,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1900,(R (R Z6991 u70 70) u89 89),Z1900,Z1900⟩,⟨Z2829,(R (R Z7524 u82 82) u98 98),Z2829,Z2829⟩,Z4962⟩,⟨⟨(R u54 Z1113 54),(R Z6204 u74 74),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2115,(R Z7126 u89 89),Z2115,Z2115⟩,⟨(R Z3047 u115 115),(R Z7697 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5221⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6372 u82 82),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2316,(R Z7291 u74 74),Z2316,Z2316⟩,(R u48 (R u32 Z3274 32) 48),Z5413⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5734,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),(R (R Z6887 u70 70) u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,Z7415,Z2645,Z2645⟩,Z3877⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6032 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z7037 u74 74) u75 75),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R Z2890 u118 118),(R Z7544 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5069⟩,⟨⟨Z1173,(R Z6262 u75 75),Z1173,Z1173⟩,⟨Z2162,Z7169,Z2162,Z2162⟩,⟨Z3103,(R Z7728 u89 89),Z3103,Z3103⟩,Z5253⟩,⟨⟨(R u96 Z1450 96),Z6424,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2345,(R (R Z7311 u75 75) u82 82),Z2345,Z2345⟩,Z3395,Z5455⟩⟩,⟨⟨⟨Z519,Z5776,Z519,Z519⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6916 u70 70) u74 74),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2675 u115 115),Z7453,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4763⟩,⟨⟨(R u3 Z944 3),(R Z6076 u70 70),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z2014,(R Z7066 u75 75),Z2014,Z2014⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7588 u98 98),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5123⟩,⟨⟨(R u96 Z1242 96),(R Z6312 u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2226,(R (R (R Z7205 u74 74) u82 82) u98 98),Z2226,Z2226⟩,⟨Z3157,(R Z7757 u98 98),Z3157,Z3157⟩,Z5281⟩,⟨⟨Z1502,(R Z6532 u89 89),Z1502,Z1502⟩,⟨(R u112 Z2386 112),(R Z7330 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3536,Z5495⟩⟩,⟨⟨⟨Z648,Z5816,Z648,Z648⟩,⟨(R Z1840 u4 4),(R (R Z6952 u70 70) u82 82),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7495 u82 82),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4811⟩,⟨⟨Z1024,Z6148,Z1024,Z1024⟩,⟨(R u48 Z2047 48),(R Z7093 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z7619,Z2999,Z2999⟩,Z5167⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z6346,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7249 u74 74) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3225,Z7813,Z3225,Z3225⟩,Z5323⟩,⟨⟨(R u32 Z1535 32),Z6596,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),(R Z7362 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3688,Z5564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22029 ok22029)
