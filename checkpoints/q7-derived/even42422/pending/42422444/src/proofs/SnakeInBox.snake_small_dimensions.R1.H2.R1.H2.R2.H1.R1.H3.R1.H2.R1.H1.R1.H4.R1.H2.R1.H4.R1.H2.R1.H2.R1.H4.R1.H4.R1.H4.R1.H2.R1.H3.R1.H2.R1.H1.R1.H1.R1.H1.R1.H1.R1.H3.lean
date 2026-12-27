import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s12140 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819292335) (lf 140204578824383) (lf 76970377641996)) (node (lf 3422724115) (lf 5436448841) (lf 3424597) (lf 82470351962134)) (node (lf 270361) (lf 1810525) (lf 100066832859176) (lf 134148204068914)) (node (lf 64324987412517) (lf 139654084813006) (lf 6641539521041959993372) (lf 64324987412517))) (node (node (lf 2617319431) (lf 1515697) (lf 3293443) (lf 78070291922958)) (node (lf 100615985504407) (lf 1522266157712302098) (lf 3252619) (lf 4563812388)) (node (lf 57727112241189) (lf 16980353229) (lf 138550008840236) (lf 135247849914436)) (node (lf 135252682408119) (lf 138554908508340) (lf 1098959680723755028) (lf 135252682408119))) (node (node (lf 109962438246537) (lf 57729259987013) (lf 3490077) (lf 81368424169492)) (node (lf 119309428007049) (lf 52232641470535) (lf 92368640737296) (lf 135247849635876)) (node (lf 15906218125) (lf 17114587295) (lf 113261912113206) (lf 15906218125)) (node (lf 16711622825) (lf 1153058410315284664) (lf 639585918440816648) (lf 16711622825))) (node (node (lf 1171471) (lf 129757137731789) (lf 3260743) (lf 82468338434070)) (node (lf 10537312397) (lf 14564384981) (lf 86871887822876) (lf 135247849619494)) (node (lf 7583703057) (lf 958533) (lf 138552290541646) (lf 7583703057)) (node (lf 12685107373) (lf 139105067245789) (lf 1071931485487153160) (lf 12685107373)))) (node (node (node (lf 155659) (lf 17114325167) (lf 9445881518900173848766) (lf 1125976880844144652)) (node (lf 5570453523) (lf 7583965201) (lf 3440993) (lf 1107967979624644630)) (node (lf 1319065) (lf 6241820749) (lf 116559507521576) (lf 137447141326916)) (node (lf 103366442524820) (lf 111225898279995991998988336) (lf 7822320292945868685340) (lf 103366442524820))) (node (node (lf 2617434119) (lf 46734412161093) (lf 3482023) (lf 78070292185102)) (node (lf 117658348617879) (lf 46734814781461) (lf 3219847) (lf 137447141163044)) (node (lf 101166882300040) (lf 6376087639) (lf 116559910174766) (lf 5503533126)) (node (lf 3825655861) (lf 140204444672183) (lf 10805379108) (lf 3825655861))) (node (node (lf 5033287691) (lf 14497218761) (lf 3326247) (lf 81370840186900)) (node (lf 7969822190145161560200) (lf 65426780905495) (lf 113259361976336) (lf 6979993636)) (node (lf 1433647) (lf 1827025) (lf 131953878499386) (lf 1433647)) (node (lf 16845873339) (lf 1702428837122097210) (lf 666607516205088776) (lf 16845873339))) (node (node (lf 113260302041231) (lf 43435743043599) (lf 3244363) (lf 1098960780235407382)) (node (lf 14832607389) (lf 14564368585) (lf 109961632350236) (lf 4698177586)) (node (lf 16174686383) (lf 1941613) (lf 138552827412566) (lf 16174686383)) (node (lf 12685058205) (lf 9445872513900345000124) (lf 1098953083654127624) (lf 12685058205)))) (node (node (node (lf 2483101701) (lf 96718788214909369626001440) (lf 2105599) (lf 76972793823244)) (node (lf 46732801155093) (lf 14027448465) (lf 3539297) (lf 1107967979624923158)) (node (lf 2751766533) (lf 8389369885) (lf 138549740404776) (lf 135247849668676)) (node (lf 1499191) (lf 1153054011731607728) (lf 8043699242826365239336) (lf 1499191))) (node (node (lf 22541666230281) (lf 5167947781) (lf 3211535) (lf 78070829072398)) (node (lf 1253401) (lf 102762974726248130400518164) (lf 3416479) (lf 6979878948)) (node (lf 12550791341) (lf 14967070935) (lf 138550143057966) (lf 1126035154961088582)) (node (lf 12416639157) (lf 136356019486902) (lf 4698177569) (lf 12416639157))) (node (node (lf 42334217707533) (lf 1486237360290627659) (lf 3309875) (lf 81370840334356)) (node (lf 14698373279) (lf 122060287959190) (lf 138548129792016) (lf 134148204068900)) (node (lf 12819226767) (lf 9445732885817342951584) (lf 117661166649416) (lf 12819226767)) (node (lf 2056379) (lf 139654890217690) (lf 74770146426888) (lf 2056379))) (node (node (lf 82209907429036952849055752) (lf 131406606491791) (lf 3391821) (lf 82468070113302)) (node (lf 12819095703) (lf 14564270233) (lf 119857237147676) (lf 130849266237490)) (node (lf 11879653521) (lf 138554573168812) (lf 7895963147455695224848) (lf 11879653521)) (node (lf 4228341807) (lf 69827243729007) (lf 1071931485487398920) (lf 4228341807)))) (node (node (node (lf 4630618117) (lf 2105535) (lf 3195139) (lf 675618012786769934)) (node (lf 116560313385109) (lf 14027399313) (lf 3457393) (lf 6979633188)) (node (lf 1324087979945549830) (lf 14832853149) (lf 112161729380396) (lf 137447141425220)) (node (lf 65424633159703) (lf 139104933028021) (lf 76970377617420) (lf 65424633159703))) (node (node (lf 79791760605869319544422404) (lf 1468216364308684806) (lf 3408153) (lf 81369363677204)) (node (lf 101715094462601) (lf 120960776315028) (lf 3383707) (lf 135247849619492)) (node (lf 11879686285) (lf 17114587351) (lf 116560312827956) (lf 11879686285)) (node (lf 12416622761) (lf 136905775554745) (lf 134148203773985) (lf 12416622761))) (node (node (lf 94568470151309) (lf 42336231399437) (lf 3547567) (lf 82465922514966)) (node (lf 14631256222) (lf 5973401685) (lf 98966247473176) (lf 1108015258624950308)) (node (lf 1071961176731410574) (lf 860197) (lf 139651399532616) (lf 1071961176731410574)) (node (lf 4094009373) (lf 114852675792889672658419804) (lf 1098953083654012936) (lf 4094009373))) (node (node (lf 114908697043081) (lf 130856783569038) (lf 3277139) (lf 1107967979624480790)) (node (lf 8191210140627843072142) (lf 67626072694859) (lf 116558836432926) (lf 6979895346)) (node (lf 1378133375302656018) (lf 62129856700463) (lf 7822176175558769311768) (lf 1378133375302656018)) (node (lf 12819325111) (lf 140204578889967) (lf 666609713080860684) (lf 12819325111))))) (node (node (node (node (lf 155653) (lf 12819292319) (lf 140204310388959) (lf 76970780295180)) (node (lf 5570207763) (lf 5436448785) (lf 3318163) (lf 1107967979624628246)) (node (lf 270353) (lf 6241869909) (lf 109962437656616) (lf 1126035154961088562)) (node (lf 64324987412501) (lf 139654084812974) (lf 7379409283991684235292) (lf 64324987412501))) (node (node (lf 4764803079) (lf 2105529) (lf 3318163) (lf 78072305188878)) (node (lf 118209782161559) (lf 1522266157846519826) (lf 3277175) (lf 5503336484)) (node (lf 57727112241161) (lf 14832738461) (lf 139649520484396) (lf 137447141605444)) (node (lf 1107989974287310998) (lf 2023543) (lf 4563697697) (lf 1107989974287310998))) (node (node (lf 109962438312073) (lf 40136939708425) (lf 3211559) (lf 81369363693588)) (node (lf 6789122479188201341064) (lf 65426781003847) (lf 95667175669776) (lf 137447141326884)) (node (lf 130304007577741) (lf 106390194915959185433296928) (lf 117659958689846) (lf 130304007577741)) (node (lf 16711622809) (lf 1153058410315055288) (lf 639585920856735752) (lf 16711622809))) (node (node (lf 81605370723245044522893318) (lf 120960239378572) (lf 3293511) (lf 82468875304982)) (node (lf 14832345237) (lf 14564384969) (lf 92369446043676) (lf 134148203888678)) (node (lf 11879702701) (lf 958501) (lf 131955623329876) (lf 11879702701)) (node (lf 12685107357) (lf 139105067180253) (lf 74771354501128) (lf 12685107357)))) (node (node (node (lf 1161938600137375748) (lf 17114325151) (lf 1056895) (lf 76970377756684)) (node (lf 1220629) (lf 14027448525) (lf 3473761) (lf 1107967979624677398)) (node (lf 1319057) (lf 8389369941) (lf 117659019165736) (lf 5503533124)) (node (lf 134153036562613) (lf 111225898279994892218925104) (lf 7895981175048344272936) (lf 134153036562613))) (node (node (lf 4764917767) (lf 5167980613) (lf 3514795) (lf 78072305451022)) (node (lf 117659959230615) (lf 64327135158293) (lf 3244411) (lf 4698177572)) (node (lf 12349472937) (lf 6376054863) (lf 117659421818926) (lf 135247849668678)) (node (lf 3825655849) (lf 136905775308983) (lf 17247830052) (lf 3825655849))) (node (node (lf 1155085) (lf 13960290440) (lf 3522857) (lf 81368558632980)) (node (lf 12550660253) (lf 135804250415255) (lf 116557896908816) (lf 134148203888676)) (node (lf 61026049777679) (lf 1810649) (lf 112163608428616) (lf 61026049777679)) (node (lf 16845873339) (lf 140204713140411) (lf 9002677715489687502856) (lf 16845873339))) (node (node (lf 113261375783055) (lf 61028197556239) (lf 3260747) (lf 1107967979624366102)) (node (lf 8117414157133615890572) (lf 16711885013) (lf 113260167282716) (lf 4966613042)) (node (lf 11879686313) (lf 139104396091597) (lf 131956025983066) (lf 11879686313)) (node (lf 16980091061) (lf 9445872513899808129212) (lf 74771757301768) (lf 16980091061)))) (node (node (node (lf 4630585349) (lf 1564861) (lf 2105597) (lf 1062926485121695756)) (node (lf 46732801187861) (lf 14027432137) (lf 3244399) (lf 9224480004834669281302)) (node (lf 3557072901) (lf 14832853205) (lf 139649252048936) (lf 137447141359684)) (node (lf 30239992635415) (lf 1153054011597390000) (lf 8043735271623384268840) (lf 30239992635415))) (node (node (lf 40133852274697) (lf 5704818693) (lf 3440913) (lf 1062927584633618446)) (node (lf 84628054252200188107194376) (lf 134704738771093) (lf 3441021) (lf 129749620391972)) (node (lf 1425580) (lf 14967070927) (lf 100067638165556) (lf 129749620686930)) (node (lf 12416639145) (lf 1144050661371592886) (lf 5503483937) (lf 12416639145))) (node (node (lf 42334217805837) (lf 1486230763086635018) (lf 3326259) (lf 1098959680724041748)) (node (lf 12483543196) (lf 135254427492502) (lf 85772107743256) (lf 135247849914404)) (node (lf 16040583343) (lf 893033) (lf 119860189937736) (lf 16040583343)) (node (lf 1548349) (lf 139654890217658) (lf 74771354386440) (lf 1548349))) (node (node (lf 79724190736521) (lf 130856783577295) (lf 3457357) (lf 82468338548758)) (node (lf 12819095695) (lf 16711884953) (lf 138548935098396) (lf 135247849619506)) (node (lf 16174686377) (lf 131957301805228) (lf 7379400274593406222360) (lf 16174686377)) (node (lf 8523341879) (lf 115457138711704186634747998) (lf 1125974681821200392) (lf 8523341879)))) (node (node (node (lf 2483200005) (lf 1548473) (lf 3219847) (lf 675618014128947214)) (node (lf 116560313417877) (lf 16174948497) (lf 3482023) (lf 129749620146212)) (node (lf 1324087980348203014) (lf 14832804045) (lf 116559775957036) (lf 129749620686916)) (node (lf 135802102669463) (lf 138555110105300) (lf 76974471544844) (lf 135802102669463))) (node (node (lf 110511187435657) (lf 1468220762355195910) (lf 3424537) (lf 1071938082556903444)) (node (lf 119307280507017) (lf 134154915848340) (lf 3506559) (lf 137447141310500)) (node (lf 15906250925) (lf 14967038111) (lf 117659824472116) (lf 15906250925)) (node (lf 12416622745) (lf 136905775325369) (lf 134148203888673) (lf 12416622745))) (node (node (lf 112160656195725) (lf 100344827939109294114897932) (lf 3342661) (lf 82466727821334)) (node (lf 10478164998020239958036) (lf 5973401673) (lf 109961363914776) (lf 5503483942)) (node (lf 1450033) (lf 958573) (lf 116561923440716) (lf 1450033)) (node (lf 8389107757) (lf 114852675792889672658288700) (lf 1125974681820889096) (lf 8389107757))) (node (node (lf 7674638256168252850316) (lf 1712209) (lf 3293523) (lf 1125982378402398230)) (node (lf 1318945) (lf 16846135515) (lf 94569274638376) (lf 135247849635890)) (node (lf 1378133375436873746) (lf 1648386740299874350) (lf 7895963151853741735960) (lf 1378133375436873746)) (node (lf 12819325103) (lf 140204578889951) (lf 666609715228344332) (lf 12819325103))))) (node (node (node (node (lf 90119) (lf 17114325175) (lf 140204310257855) (lf 76971317166092)) (node (lf 3422740499) (lf 7583965257) (lf 3375457) (lf 1125982378402545686)) (node (lf 1319071) (lf 6241869901) (lf 112161460944936) (lf 6979895364)) (node (lf 64324987297813) (lf 131957436039342) (lf 7526983236581629083676) (lf 64324987297813))) (node (node (lf 2617368583) (lf 2105521) (lf 3326211) (lf 78069889384462)) (node (lf 118209782210711) (lf 1744981) (lf 3342711) (lf 6979731492)) (node (lf 57727112224777) (lf 16980353181) (lf 109962840309806) (lf 1099008059235991620)) (node (lf 135252279746710) (lf 1684415537855774774) (lf 10805084196) (lf 135252279746710))) (node (node (lf 1006739467) (lf 57729259986953) (lf 3260711) (lf 1098959680723795988)) (node (lf 7969822190145161576596) (lf 47834326425623) (lf 109960827043856) (lf 6979928100)) (node (lf 130304812884109) (lf 1827037) (lf 119858981978166) (lf 130304812884109)) (node (lf 1531963) (lf 1153058410180837560) (lf 666607514057605128) (lf 1531963))) (node (node (lf 96217938927759) (lf 1695823) (lf 3342663) (lf 82470351699990)) (node (lf 12684861581) (lf 16711885015) (lf 94568469331996) (lf 135247849734182)) (node (lf 11879702697) (lf 565285) (lf 138552693194836) (lf 11879702697)) (node (lf 16980091067) (lf 139104664527069) (lf 74771488718856) (lf 16980091067)))) (node (node (node (lf 872488965) (lf 9371806279240076607646) (lf 1056893) (lf 76970780557324)) (node (lf 29139004497941) (lf 14027448521) (lf 3490145) (lf 82470352076822)) (node (lf 29140078370853) (lf 6241820701) (lf 119858042454056) (lf 6979928132)) (node (lf 134152768102548) (lf 132507192107185) (lf 7896017203845363302440) (lf 134152768102548))) (node (node (lf 4765048839) (lf 5704851525) (lf 3547567) (lf 1107963581578117134)) (node (lf 963870386419859607) (lf 64327135043605) (lf 3277179) (lf 4966613028)) (node (lf 11812544648) (lf 8523604055) (lf 119858445107246) (lf 6979993670)) (node (lf 3825639465) (lf 139654621749462) (lf 6979633185) (lf 3825639465))) (node (node (lf 24740957921293) (lf 14497161352) (lf 3195187) (lf 81368827068436)) (node (lf 14698143901) (lf 135804653068439) (lf 117657408552976) (lf 129749620686884)) (node (lf 11879702671) (lf 1810641) (lf 113263120072776) (lf 11879702671)) (node (lf 1564859) (lf 139105067032763) (lf 675614713312362504) (lf 1564859))) (node (node (lf 113261375897743) (lf 61028197523471) (lf 3293515) (lf 82468875321366)) (node (lf 1302559) (lf 14564368537) (lf 116558702215196) (lf 5503483954)) (node (lf 11879686289) (lf 139104396091565) (lf 138554572243056) (lf 11879686289)) (node (lf 12684992669) (lf 9445872510601273245884) (lf 74772294172680) (lf 12684992669)))) (node (node (node (lf 1409392645) (lf 1564857) (lf 2105593) (lf 1071933684510654476)) (node (lf 98966516727957) (lf 16174948557) (lf 3285391) (lf 4563714084)) (node (lf 30239724216359) (lf 14832853197) (lf 98967589650476) (lf 6979993668)) (node (lf 65424633258023) (lf 2007157) (lf 74769341095944) (lf 65424633258023))) (node (node (lf 40134926016521) (lf 11953868503918762827780) (lf 3457297) (lf 81367216193556)) (node (lf 84122774184073) (lf 134705007206549) (lf 3506557) (lf 130849266237476)) (node (lf 1523884) (lf 17114587355) (lf 109963242962996) (lf 135247849914450)) (node (lf 12416639129) (lf 139654554370230) (lf 10805379140) (lf 12416639129))) (node (node (lf 95118293082253) (lf 1486237360156401674) (lf 3350935) (lf 1125981278890917908)) (node (lf 14631026844) (lf 135254830145686) (lf 86871619387416) (lf 137447141605412)) (node (lf 16040452239) (lf 958569) (lf 131954818023496) (lf 16040452239)) (node (lf 8389107771) (lf 138555311210682) (lf 74771488604168) (lf 8389107771))) (node (node (lf 97316511015053) (lf 122059751022734) (lf 3195219) (lf 82468875419670)) (node (lf 14966579343) (lf 1794139) (lf 98966650126366) (lf 137447141310514)) (node (lf 16174686353) (lf 138554371571884) (lf 7527028270378879615000) (lf 16174686353)) (node (lf 8523341871) (lf 115457138711704186634616894) (lf 1071931485487693832) (lf 8523341871)))) (node (node (node (lf 4630683653) (lf 1548465) (lf 3227907) (lf 9076473702282449567758)) (node (lf 47830836387863) (lf 50033618231379) (lf 3506545) (lf 130849265991716)) (node (lf 1384489) (lf 16980353237) (lf 117659287601196) (lf 130849266532420)) (node (lf 135802505322647) (lf 138555110105268) (lf 81368424128532) (lf 135802505322647))) (node (node (lf 92369178460297) (lf 1468220762757849094) (lf 3391773) (lf 1098959680723779604)) (node (lf 119309428007063) (lf 134155184283796) (lf 83572547584016) (lf 5503500324)) (node (lf 12684992653) (lf 17114587343) (lf 119858847760436) (lf 12684992653)) (node (lf 16711622837) (lf 136905641107641) (lf 5460866824533992112136) (lf 16711622837))) (node (node (lf 112161729937549) (lf 130306155323533) (lf 3211591) (lf 82467935780886)) (node (lf 10478164998020239958028) (lf 5973385289) (lf 116558433779736) (lf 6979878950)) (node (lf 3288702993) (lf 892997) (lf 119860458373196) (lf 3288702993)) (node (lf 8389107741) (lf 114852675792886373586534460) (lf 74771354402824) (lf 8389107741))) (node (node (lf 7674638256168252850312) (lf 5436465225) (lf 3342675) (lf 82468070260758)) (node (lf 270367) (lf 16846151899) (lf 95668786282536) (lf 135247849668658)) (node (lf 1482805) (lf 140203907735759) (lf 9371702677753190219800) (lf 1482805)) (node (lf 12819325087) (lf 140204578889919) (lf 675616912335618060) (lf 12819325087))))) (node (node (node (node (lf 155655) (lf 12819226783) (lf 9445881521099197104318) (lf 76972793561100)) (node (lf 5570224147) (lf 5436416017) (lf 3408225) (lf 82468338712598)) (node (lf 1319069) (lf 8389369947) (lf 113260972589096) (lf 135247849635908)) (node (lf 134702591025301) (lf 139654017433774) (lf 7822131141761518780444) (lf 134702591025301))) (node (node (lf 4764852231) (lf 9445588753034933305504) (lf 3350935) (lf 1107963581577969678)) (node (lf 100066162573463) (lf 64327135158341) (lf 3449251) (lf 135247849472036)) (node (lf 89464347826477860678582280) (lf 1826911) (lf 113261375242286) (lf 1126035154961088580)) (node (lf 135252682399894) (lf 140204444672215) (lf 17247535140) (lf 135252682399894))) (node (node (lf 5033271307) (lf 57729259970569) (lf 3309863) (lf 81368424267796)) (node (lf 7969822190145161576584) (lf 65426781003799) (lf 112159850332176) (lf 135247849668644)) (node (lf 1062952877965025420) (lf 1827033) (lf 131953610063926) (lf 1062952877965025420)) (node (lf 1548475) (lf 2056315) (lf 666607514997129224) (lf 1548475))) (node (node (lf 95668115996815) (lf 61028197556295) (lf 3195211) (lf 1062931982679572502)) (node (lf 14832345229) (lf 14564384921) (lf 98966515908636) (lf 130849266532390)) (node (lf 11879702673) (lf 62129453998121) (lf 131955757547606) (lf 11879702673)) (node (lf 12685058221) (lf 139104664527037) (lf 74773770420232) (lf 12685058221)))) (node (node (node (lf 1409359877) (lf 1056825) (lf 1056881) (lf 76971317428236)) (node (lf 46731190542357) (lf 16174948559) (lf 3514795) (lf 1107967979624742934)) (node (lf 3557105701) (lf 6241755165) (lf 131952670539816) (lf 130849266286660)) (node (lf 134153036538004) (lf 1153054011731837136) (lf 7822338313941447966760) (lf 134153036538004))) (node (node (lf 1122313) (lf 4899512325) (lf 3326217) (lf 1125977980356034574)) (node (lf 117659959279767) (lf 102762974726248130400632852) (lf 3391869) (lf 5503483940)) (node (lf 12349415560) (lf 8523603999) (lf 131953073193006) (lf 135247849914438)) (node (lf 3825639449) (lf 139654621749430) (lf 4563812385) (lf 3825639449))) (node (node (lf 42333143965709) (lf 50033081278475) (lf 3277107) (lf 81369363939348)) (node (lf 14698373277) (lf 135254830153943) (lf 131951059927056) (lf 130849266532388)) (node (lf 16040468655) (lf 1777873) (lf 116561655005256) (lf 16040468655)) (node (lf 16845889723) (lf 140204578660539) (lf 675614717875765256) (lf 16845889723))) (node (node (lf 82209907429036952849072140) (lf 131405666967695) (lf 3342667) (lf 82467935895574)) (node (lf 10671546511) (lf 16711885001) (lf 117658213859356) (lf 6979878962)) (node (lf 16174686381) (lf 138554573168844) (lf 5829873768000938803216) (lf 16174686381)) (node (lf 16980091037) (lf 2089087) (lf 74773770567688) (lf 16980091037)))) (node (node (node (lf 2483134469) (lf 1564849) (lf 2105585) (lf 1125976880844406796)) (node (lf 116558702772373) (lf 14027432081) (lf 3408241) (lf 4966367268)) (node (lf 1324083581899038726) (lf 16980353243) (lf 109962706092076) (lf 135247849734212)) (node (lf 65424633258007) (lf 139104933028053) (lf 74773770280968) (lf 65424633258007))) (node (node (lf 40134926082057) (lf 47834058006599) (lf 3490065) (lf 81368424153108)) (node (lf 101715094462613) (lf 134155184308437) (lf 3359103) (lf 134148203773988)) (node (lf 1523886) (lf 14967038159) (lf 112162266251316) (lf 1523886)) (node (lf 16711622839) (lf 136905775554777) (lf 17247830084) (lf 16711622839))) (node (node (lf 112710479126669) (lf 1486237360290619402) (lf 3522881) (lf 1098959680724336660)) (node (lf 14631256220) (lf 1777753) (lf 92369177608216) (lf 1099008059235991588)) (node (lf 131404458745999) (lf 860229) (lf 138551887888456) (lf 131404458745999)) (node (lf 4094074925) (lf 2072701) (lf 74773770305544) (lf 4094074925))) (node (node (lf 97316510998665) (lf 130855844044942) (lf 3227987) (lf 82470351814678)) (node (lf 122606218043535) (lf 52232909905995) (lf 109961766567966) (lf 5503500338)) (node (lf 1378131176279400466) (lf 1957999) (lf 7600815246673852039192) (lf 1378131176279400466)) (node (lf 8523341855) (lf 115457138711701987074490430) (lf 639588117464072204) (lf 8523341855)))) (node (node (node (lf 4630814725) (lf 2105533) (lf 3260675) (lf 78069889269774)) (node (lf 47832447000599) (lf 1522263958689046546) (lf 3539313) (lf 134148203528228)) (node (lf 22542605918217) (lf 14832803997) (lf 119858310889516) (lf 134148204068932)) (node (lf 104465954168982) (lf 136355885252788) (lf 81369363652628) (lf 104465954168982))) (node (node (lf 109961364504713) (lf 1646665) (lf 3473693) (lf 1125981278890655764)) (node (lf 119307280490633) (lf 1761367) (lf 86871082516496) (lf 6979895332)) (node (lf 15906349229) (lf 14966972575) (lf 139650057355316) (lf 15906349229)) (node (lf 12416524441) (lf 1153058410315284696) (lf 630578719186059272) (lf 12416524441))) (node (node (lf 112161730035853) (lf 130306960629901) (lf 3227975) (lf 82468069998614)) (node (lf 85837127663781805736230924) (lf 5973385241) (lf 138548666662936) (lf 134148203773990)) (node (lf 7583703081) (lf 892965) (lf 131955220676686) (lf 7583703081)) (node (lf 12685107381) (lf 139105067245805) (lf 74771488620552) (lf 12685107381))) (node (node (lf 7674638256168252833928) (lf 5436465169) (lf 3391829) (lf 82468875567126)) (node (lf 270365) (lf 137453853442267) (lf 98967321215016) (lf 135247849734194)) (node (lf 29140480991253) (lf 132507191861423) (lf 7822320290746845429784) (lf 29140480991253)) (node (lf 17114325179) (lf 140204578824415) (lf 675616914483101708) (lf 17114325179))))))
set_option maxRecDepth 524288 in
private def p12140 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ede17682b68297055409b406384d6052c03147b583ce06223d9c3df07a91ec60a8814d031d1ebe1cd81bd074112ae04182f905430a8425583c88e930b140c987488f5b07741ed47ab81de1d04069831901d51ea6021803d05c60a64113417182e20594035437d86fa0a3c13942d587360e7c0f581b9031d0b4e16a834705a51e9e1a5834d04911e9617182ce8f470d241a382488f430d0407c479f858a0a7a3cec31707d51e6e148807e8f330fac1d0438187020e1c3cbc16907251e560da819e88d30be423446f98df2090c377479385f20a8a3c8c33d080d1d9e17c87668f1f04dc0f081328f1709ac12b41c9839204d2218c1370f1604ca052c203014a0cec07c406384ae10c4031478d867e0d041c3478b82d607840c7437f86420fa213bc37f051e0e3c139827702ea0cfc033437f851e0dfc0b4838e8f130fe41d647878326021421081188f0b01fc0b381328f0707041e2478185e6070c064476185e60f123afc13303f604d23acc05f00b605b403e435b8136025c0dd80c6843308641ad41078432041a0e5c2190395115610c845486a308643b0422784320d420c7c219044d06360c7821b03190fd609d8132865f009c11c41f7865e07dc1fa473f80e600fa21fc1d1026910a6214843e8b5707143af45a781c2017a21ac0e1013510ce0198432844b09a4013873f0eb1076607f81d900a610d2111c1950715086610c85aa843f07442514219844a088c10f821906ae0d642d3477f828204ca3bec4af08251dee0e88136885f10bc2324779836e0f0a3bbc06d00d21dd60b3807e8ee702243b943ed872608741f6435b83ce058c113435386ba0d6c1a9871e8ee706540bb4645854e19123b8c0810c9d1dbe05382e7059d12c616184b0883f05d403541a7889e107a007c1a70026003c31b41a78ba600742e241a5834e08540d2476d8332065430c407580ea0162234c25708d20a823afc44f02f5041e06a810701ce0d422dbc3530d611216242823c896300b411d44a7816a010a24ec245047511be211845102ed094e2378252893703bc03341cb8396073c113449185e60262247c32503de03aa245c02b047512061a9848089130b0c163865e890f0224350448584ca0e941f7838689030d7c1ae86b088ef0f841ea447381c2035a238c3890897112c20b445781fe12121eec0ff07b910de16f843681b703fc06d425b8612096a22ac1b908ed037607f80dc87e7102c1f94071820601c2037c10300dd02ce08080b287b710341ed43d9881a0f621c4c40f0711002e22a800a88a71154229442f88aa10ba220c49b08e510962538480883312c4238434389220d0a20bc48b0685105624483428827121c1a1400b884a002a142c4190015057e142815e8823104424e43918826123a085c10b0881041620785b680ff042c03f407d821601f203dc10b00f503e608280f8871f105c1c84109882e0e3a064c1090191031608480c487db104c1f643c5882a0f12204c41108110f0e20a83c2878310541e043bf882a0efa203c411080d0fae20983ea87d3104c1f4424d82160932108c21106861d7c22b44598422116422b476b81de01a23b4c07300b91d0607780d8800f0a9417a82a0800b0b0c17c8741000a001c3b3c25708d20a8a3a0c2c305f21d0400487548e9f0d5c1ac83530d651d0616182f90e8109e6044874e84ef09e41a48276887700b421d476581120a7a256c0270e81128e0a08134883f107c00544a18246046224ac4950945117e24a84ac86f70dec22f4493883a095a241c11b0843002c2108446871700b41c5437b8942124c1bd441b8292106a23dc48308f60a8a254c0ef015d1176005845d0952106225ac0ef00d90e2e3ad811a82bf103c0af83670715127619a8408849b0a6c0ba807c8497092c1a7824c891f07bc1f54441853201ea075c10701d5096e114828104b5037e07f81d9009a037a21dc449023110de047830d087510ae24e848f086d0f76188842b087a0f7206dc31103ba036a21ec4b5091e110221dc101087910ce08080b300e210ec25384328973038404b443589720372215c1dd01bd10a6214843481b70f7425a842b0882036a259c4b3090110f6059843d01bd1d8e222844f02ed126605a80aa887b10f42588438889710a424c442d885a112a2dbc16105120e2a257c4b1095d16ae2d583650b6d12ce25384b28eb30124129474981121d2223cc2a3001611e424a841e889311243ac823a896f0be415044858972037a1fac343090a0fd21fbc34307ee121625b84848ec3041c0f181f9044d0e4e20b83928ebf10b424844b9868610f4258848688ff12c423f448d885612341a144b7897212da2d3c5a70b4a089a23bc1e702d6089a061c1090185031e08480c6886310c4254846688d311a423b475d87f20ed21fbc40b07ed12ae23b84a10955118e24184628847002c210c42308411cfe39f8238884f109c224475b889208f43acc42708c9106e20d811a8eaf118c24184468eab0a8c3a9c23d08eb1174254847488d312842344751832a05ea3a7c19505861d223a6c48308f51d2e01681188e930a8c0bd874788f6120c2284745804a052c08d44438232106e221841b089a05ea227c495089d10760058469094210723a1c07300d511b6241846c8e83095c11e873f88ce1cf6254845c8e7712a4221473984ce08f239bc02d0235) (ReplayFast.packedGroup 6 0x52a038c0df009a01c20afc3f90705049e0af803506ce049a094c1bf0251037618881dd01b9134e010811f032a134a207c33505fd0236207840d0ad9013e027808d0b790cfe19f8337015107f62d6877a818f070c17980c681f307f407c41ed8ed207b402d443381220a1c0d784328b3f077c0fd818e8b3b1b9c092869c8b0f03bc05345858ce20b0c33a45838242177412085de8b0317542eb85d28aff0bf41ea44f989f2178c2f282410bcd13e637c8245048e1ba2270c6dd06b21a5226ac33b014e0b4a269c08102fe1f32248c66b08bb0d6434842ad8b061abc36582ad0c71061622e817f030a1c0222ec6570302192221ec1e101ad10961b2861282f302240bc44158e9e1b32194c7ed0d2904be21e812e85db0ca414e82d9084a1052155c0a9015e0bb4155445581de02a2216c1c70859112605a80a8830711242e885d903061712224c4490bd206142e34449830205fc2e542e185c20b3a0a7c089009209a43b340ff81fe053a218c0ff1021097607f825c828703fc0a142d581fe0b52210c0ff0f51106e07f87b0874303fc218421981fe08620e5c0ff03950e4607f8454844f03fc113418f81fe063a1bac0f50eed0cbe0248269004e1174197431f81de12a405482ab836a03220f7c08d0afd069e39b802d0891045e0168421022d042e0d3817881ff03fc2d283590b6903fe1b283570b5103f6042841a81f70bac24840a186e20dd4191829504c501560fc819e807703fc080803b09a607bc07e803b01f6032c050805502690286101813702ce01940858043036602820f7c03b0202040c25e40fd820200ec07e84d4828f07b40a3403b807603ae10081f9026d028609b813502ce07b40c7403b807602d43ca403b836a00ec10180a1033d00ee0da80ff01fa00ec32180eb09c101ee14d807a81d70c7c075807700aa0d4409a40eb81d6078c216403b81fa13e401d81e983d216cc2cf82ad0b7507a60f4859d055616e20f4c2a70552168201dc0ff01fa138401d81e903de0e8201dc6450db60e4401d80eb064a0e8201dc0ff01fa00ec2c385850b0208a42ce85a302fe16ba1c8c0ff01fa13840da86450dbe0d441c846df827201dc02e43918db6128c08180fd07420e4421f8147097d1b6e0da81888c8b03fc08180fd0c8a138402b84be8c8b03fc07e8643052e098c19184e08c87040c07e84be8877080c3fa4153858610ea0a7c153029d10b621680d28c83190c36d86df05561902321c6e30c8a190a371c2ad05521b8a0a3c16d00aa051a409c29b071d01ee0ba807a902308040b4818e84ab011c12c8254877b0ef417980ab0152080c0d0480f85e6070c1e1480d85ca202e19c83a7059d201e0b18806895b012425640b3861a02ca082c10302090f7620783dc80c7012403141f7881607da0b0c40d02c1005600c8014901301cc020480781b2081c0ac480581c2034a401c3570c0d053e0a7818e87a30f7c1e8472f86ae1cba20dc029083520061ef83748fff0d943fec3570cc91fee012861a88eb0f7c1b8423b88ea08ea22fc36508bd1e7e17083b088bf0d5c35f43c985f2099c3cf417d889e117c0bc817d079104fe09f81c702691fe61b287f786ae1a923e4c7c902691fd60d981a08fe7082c20447e586ae1f92369c36506ae1b4a3f8c3570da91fbe1b287ed86ae1a623f5c3df0741128601084a08da30d5c368462386ae188a3f4c3650fcf0d5c36247e586ba1b323f1c35d06ae0d9436647e186ca1f7e1ab86c88fbb0c7c15c46e58326065c372417d87ae05f41d044838052064c241441b832611ba12fc77f0836128a12ec25d04bd1f6e039805a8f9304cc20dc1c50835046e22384510f92046a1f8c3f102351f660cb83a4895b09a425647d7849e0a8a3eac1550efd109621282ae8fa7005430047d1838a052a24fc019093d1f3e1718042802b005c00a8636893f00742fc42bd85e211d415e442d83da04d2093c127085a127a3e6c76302311f2e17482ed0e7d1f261f8817a8f8f01cc01e47c580e601623a9c753053d10ee0ca843a8baf09042eb47c3837204aa158c2b100810d361a2834d04e5030e061803c8f83004400d85c885e30b1424540c38186031417880408f7f0b8415c47b9868a0d2c16847ad827204d212fc25f044d1d661a6831b0eb110e612084388b8707a40f385c3043a07a40f3807d00b11e86043879f858a00ac3aa4787869e1e1613087588ec308241d745c380be0a5c02c447f87f20f42238c20701f1112e0b3807c828705140a1818e8873090c2e142bd810e1e7a15dc2bd06960aea1f8c1c5029204da0e4c13d03910b7e09c814f026502ce16f80b2820b103c08243dd82060fc2187c0290f0d07de07e81f683b30c3c0ec434384fa0d0a0b0c1dd07b901be0b0806e86fb1ee43c240db881a036a097c3110f5904b609782210259045e0168116867b0cf41be442b84161e82214c1c30ec10e461928390856306fc0624289842e08840cf406f851201bc21584288167023c05982b108fe10e2183c30707b10416144844b020910a60b0838887e305841448470874b0fc41d24071885201c23dec2c3044516b60b1814688ef0c5423b45838ade18f415486b68adf0a9c1558636807703fc08180fd0ade00ec2c1459786620b422cac5ad0b2e04842ca45ad823e04942d6434385b60cac1a147bb808601f23dcc16d00fd)) (q (ReplayFast.packedGroup 6 0x1b403481670b3d015e14a831504c60cf41e7806900ae034a064c3d10f660cf40ef81ff00da01a40b3818e812f0b4c1728597074e0f4203dc0c907be0e6c3f581bd02120f7c1cd880106e20a54050807b012d04261ef83e706e10286177824880f70104021807b05e6097204bc80107be0dc414a839b0fd606f4063824d012e0c5413185c3009e062204bc3df07361fac0de87b303be062404b80e10141032640083df06e20a541cd87eb037a0d1c06483b5078501360268160820319bc1ab867681f703ec16282c70e5e1c1a07dc49105861224067c3650cf903261a383fa81670afc40083df06e20a541cd8335044e0edc1de809301360b2404fc73506ae1c5a04dc6bd06b21cb203fc07f07a1024e33183590d1902461c681ca80ff0c5417e822680a7096c2f781210bb90146011800d0845013e0708058806f065408c403385861d52018c211025e014c17782f305d60b942b9836b06da010c01881750f7601fc02f80cf0196115401985350a2e140c2a784db0aa2154c27b810d013a0a74331403380a60bcc177804305d60dac097836d031615cc029803102ea04bc07d836d05e60bbc021803305d60b9401b84f908821374027817f0b1e1942027c63704b6024426b4037878206dc01b82ad04b6142201bc4f9013e06140c1817f073100ce1a581e5076e0eec0e583e88063014c17982ef008604bc07d82eb069615cc1b5836d00ba06b4247804f006200dc01983b700a20da41f64037808602cc27c8037072a13fc28282ad02fe0602019c1b707820e5401b84ff0982135c27181af0065014617782eb05e603ec02e848f0062013c0d6804305ca0b5c1a581e5076e0eec1f481e907960ed40fc818f006e056c27f850500a213ea029c57303ca0dac097836d049208441cb8053068a024c1f583e9072a0424020805d0192026c04c848f009e00c405981010ef102ce01b84ff0982140426b84e3035200ce01980b28203014c1a2857303ca024c1f483b9025e0e5c084824906da0fac1088041013602641b5805d091e013c01882dd01920da41d483ab03f20cb40ad838d04ee00dc27f850509f60404028c4c100a208da01bc247006e160c2f74037806a00dc25e409b8386026c40740c980820d140f283e907d60e5c0eb83b9035a026e06380c9059a026c06580af06a210c41fa41ad80ba01040d641d780ba01041cb880f035b0264247803103170ffc2b882468063026402085350a2e140c26281ef0062136a084c053068a15cc0f2809307d6084412481751026042440781dd0f761f5403f410982ea204c02983450ae6079404983e90772100c19681f903f60ed419b83868127014c1938397042209242b9836b025e0db41e383fb079a024c1ef8797072604241c0878d02b608840ba8377066e0f0c02083a3031606b426e854e835b01040fb81d90a2e152c2818525098a15642a881d7035a040c14182d903e9076616e81f303b20a0414384c683ef0c24181855c83e7144c209852283b3102c1f981f7097612fc081848c831714d429c85370a7e13d416e8281061207da049c573079a014c1fd8327072e0844124836b025e0db41df8429078a0e8c0ee8099044206dc1c78377031614d429c85370a7e14cc0f482dd05020c24049418b8866137418281e905ba14140c585130a020a04049c1f307ed014e113805307c20f8c1e282210725014e1b6836b044e0c9402f8397025e026c18b8211049207641f285030a12141427d83ff09c6024c02985fa83b3017c29a85390a6e1454273853d05ba0a0411480530b36183430782f703b10f961cb812f044e0c9404d831704920dac1b683e50a36145c28c851f09ca024c326864f05f219521f2c36d06d6089c192805f072e04bc04d8573038a0f5c08683e50ab613b402985f90c121814255860287cb089c192812f06da04341cb809b055a0f943cb81328ae70db409a4397872e0c7415b436b86420daa1b6c16f06da0e4a2b8c3ff0a32043429c82290a6d146628d82290a310ffe28482290a090fee1fd83ff078608841c744dd8a36104c284444185e604bc26c82ef0a6a0b9402184ff006e160404f82e5077a069204fc4d909fe00dc29d80ab0a66027c2c185ce8867153c1828502809f010c276854f09ba156c29c8509099600dc02744198b26091a1fbc40b07ed04be0f5812e86d70dac1304413821a091a1f3c17302550cb61c983e7031d091e12d8581048e090c35f425b8ba61ac4091869483df04342e281ef0b1202442b941ef812607ba028c05106120a04219825b0afa1064205832d082508de2c5857b0b1a16742b84101820215dc2bc85750af608a411b85b0842305cc0e0812a83eb102c0fa832d0421105e18482dd082e110412d459d80a210ca2c9c5930b3a17822c9c11f024217d22c8c6d10d6d15be1ac8184830308a432386530c9e06042b7458f8b920e66122864a860b0ab40c281210c81062e0c583050612164a0c5c5910606163a097c1bd0732062a06ec12f01b9122e1a4834f05a10f2604383c882bb0904245407182ba01c22d0c0ef096702d4053429f85860a7a217c1f90406034a04ac0e1012901f6126807d06e70a5c1b943db80921e2a157c3db09660aba1c1c1650442085c1d0431185d61e7a01cc42f00710a6605a81dd808600f414c824881f3035407c80d6837f055425a40df83a2) (ReplayFast.packedGroup 6 0x7961b18365040904861a9812106c20d9436b41d786b21a820eac7ef09c10616116818482a3007c24f411786c21ac2059c3490f09022e1ab86aa807302ec0934007800e06ba01ac2c5032600a4133873902a21184087808a800f00e400383590022006c00f80170ca217bc070820b03ae0d8c0ea871f04ea00d201cc1e50112001c0ed8365035a0d6405980390d0209dc02981d50ef6087c0a48611008e045a01cc089005a0d640c981d504be1dec3088149007102ce0f281ad06b20d94003865102fe09ec15281d101661a0412d80ef0e820954155427b86c6075401a871e84ef09ec1c1827684f702d414c84a705c6115213bc12b0366168213ac2b304b909ae02780c28073011c01c426384ce1ef212dc77b03a21d04127825585f61efa127c0ef08aa10b405c841a81fb0c3c08780fc841703843ed41d785fa03d406a408b889e022a022c049008a1832003c007003e082c0eb8006829b1d2c0a68447049e11ea003c00703a509360e8824d0ef5001e00383650417087c0ea41db86b2082a003c1db03ca001c012c089035d001e0228025001611f41af81d106b20d8c1b2871b0e3e00d43d980070e290936239880505fa11c2123c4350f6e0252120c1d10ef6201c21f423787be07443bd857f07a610241ef803a841f109c229820e83070a1439d8195030600da0afc19504bd00c63ae878903221cdc0a4815f070e0a3c0188275066611fa114c02d0322066c0ce87c9043304e40c740ed81da02ba108c281082d083e0ca83f10ea1082e1b2870c840b0d6438f41ff8d920d5c35741f78112021c32d41f583260b141c541bd86b206f20f9c49f0fa507c63f285b70d6507be1ab86ce83db188c30f41d386ca074a0f2c35903c907a61ac868083cf007c3e0410d86b204320f2c3650ddd076e1b281da83bf0d6439041db86b21842047c08f026507661b281d483af0d6400b41d586b20d7c38d41d386b218aa0e7c3590e39005e00f80170c2106f61af8632835f0d641b28714835b0d941ac870483570d9438341a982aa04ca0d1c047002e124a0cbc04904d6062e17c8492830b08cc197400584ce00120c1c10f08dd060620e825482eb1f5c11e400d801a002a059c2c5032602ca0b7c73904ce0dea0b4c2b1007d05860ca81930d150296052842b0759057607a806882b717bc1ac85d282a3064c0a6c02d0eb61d2a097c2970895049e1498248824b10ac048411986b217ba029c05304b6046409286dc82471a041ac865c82431c6c1aa87248233047c12d411580e607b2086c35f0e6504260a681510432167c09a4105832609040d3815d029211842d581368207052425a40fb857e12a206ec2690009036e09e8134819b0b8c16840cb8d720d7436c40c985ce1cfa04bc193012d02ce3b28747011500e604284828047008c01c40a986920dd2031c02500c5022e0448176803b022c00e40a187620ce41d74039848a048c01c849c812f065c3704091876a0ebc3dc848b06760b94113408f82ce1d7c0ac401d803600743e9408d866e09ca03fc29b06e501360348271009901f635383650de501ee37d82c50dfd01c60ca81990b09015e34781950ce901561b28716809b09bc113403b841207ec1e940358fd600d40f383df073606f401d836f009a01543bd8209043101561ef83d307a2073c18a814304c501361ef839b0fd606f401a81e700760e5402681d107a501361b78293052e0a2c1a7827b011a079c0de8369101a01341c88219031e01041c2815b07860ea402a80710f6a022c02b85410a4e141c264855f035604540934057878e015c1e7807f00f614ac294852d00fa130a03fc563099e159c2b5807d8616040c176407b86f20e2420c84970a1a12bc18340718aa2153c2a68525098a155419582d900e1015e02b850b0a1e142427e84c105b60cac038c30b06f20f7202bc2470832165402b852b0a52130c29782db06560c2c1b3810480af0de42a485470ac6159c0ea81f103560c2c22c834280ab155c2b685610a6214441bc8418809b06f41fe83c280770f7c0b781cb031e0f4c20083fd071e0d3c1e1403587be0e6c3f581bd06d20e541e3880106e20a5403d805500ae01fc19e8341041600d41ea847704c6089c02582d705e60bbc1db8455019a02ac2088059071a01f40c7802f0076074c02680dd0aae15942b0856909be10dc186832b04fa023c1078456809b13b427984ef09d213ac206830b07b20cac13e877c806b0154400807f04160d041ef8371067a015c1cd829500f61fac0de8369072a0f1c0ef83cf031e0e340b9817501421fcc02083b70752089c05580cb06021e04045804d006a13c427684e509e613a414e82dd03b60aba01ac0db0aae1584290851109a209fc01a8070809b14742b484cd009a13ba03fc3df00fd015e02a83df00ae01fe1e980d107a1015e02a83df06e20e6c3f581bd067a10ac02b81cb02d2107a02bc05507be0e6c4008371052a01ec1ca83c707aa11dc06682630096015c2b480dd09dd015e02a83df073620041b8829508ee0f541a08227076e03ec059405587be0e6c4008371052a01ec3f581bd00fe015c02a83d3040a0ea40d1407f852a02bc05482f300fe0ea43bc407b85ca01ec40583d080f70c54198822680af1fac1ef839b037a20041b88057012e01ea02bc29507be032402b83d302120ccc04882728213))) (q (q (ReplayFast.packedGroup 6 0x187434980150112062a030c07b0cf100661128073000e0064079806702ae018a00cc22500e600640df806a803308940398019069e0a34145820b02d10066112800700c2050c037821d022a0064130406f844a001c030818f02d6030c3e38809017e082a030c07300c2012c3b487c5009e0c8c07280c300c60534082818f02e205cc0ae826f044e09843e5836908ea0ab4265806f0ac502460ac80ad004e01cc3a1806701e6067c048877b033e01cc09d80b0815b056400380ad00e61d0c03380f3033e04ec04880b184321e4416f818e815b001c0568289033e10bc0fc820301ce038406c82ff068e031409581dc815b001c0ac8125015a034c058818e82770644073813a81a7039406980d503c2017c18a819185fe103c19883b4815b04940038159039a02b20acc1bf045203fc0c88135011e0564135419182c604c40c78201040e08240c841bf883604f40df8134832306441da80d905ca165a10cc0e5087a1f1209bc1370f1e04cc0fc821884630504090422f836a06cc3e3422d8402080c033422b8872170412182450c5506060238180844b001c013415983f605940ac421b8ef61aa2109c2e9057107a60f4816d093507a625a879b0935041e00286c2809b01cc077876b02ba013413781e9020d084611d8792841b001c0ffc00501be009a0f9c3c708be07ca071c1550352052c24d878f039a05b40c7819b01c507ce35580070e1102fe05f812683e30504047804e83db0b0410841e3827e1eaa096c12d0496140a0e5c1e902ba0bfa0dfc1e30f8901b620d806c832308043b0415d80e609c40ae417d84ca06fa0a6c07302ae03cc033414981121dc2014c0290326110a056c20d01b2034c20280ac8237064c08d411780da019c148837c81c702dc2c340a98e8203bc0e580e305fe0cc422480a88223011410940f1808a18a2006c021001903a60788804819700b401487fa80a3011c0284019843603a200bc01700310026004814c816702241074027804e07b2018c3450165009e04581ff0652045c00e811100620954044804904d2009c065803309261ae4118822f0449032e17a81d10ef61ecc0a487bd019500c608b801d0222001408b83f900620bd41e881f080630fe4024826904ae12b423382bf0e7600c2088c255011205f40888023809209a4011417d8112012413480270d761ac40a782f9031611a43a782bf058a095c152865d08ce11ac236817d0e7a046c0e282770322128c24c81f28453071c06d418b804e062a111c6ed0106191a109c0470bed07f6044871483170124134818a83eb17cc12187128033006435841ef820a18ea0e7c35f0849072e07780d281d30bec0e580e8833b06b40454185820a1ad20b7c0050d7903d607a82fe81db0d34076413b862a016a054c3330151030e03980c2820b0ddc03140ed86660bfa056c31905fd018e002808a807709d425a40198032181a015c2c90fb1002e0a081d8800b00140f7803a800b00ec3ef803b0fee0014136803b0c460d5c005822f04620894362400b86ae022401386c500920cbc005822b04a5008e0c28468800b00143ef803a800b00ec3fb803b0112001401582c500461dec0a4806304ce05bc3d081f506c20d741f782f50d3e0f4434d40638d2e04143624023807600141ab86c507921b52002c03b000a008c3fe803b015a018c1338089039d02c609c8132804700ec031803b000a1ff401d80ad06ae03bc216826701121a643f180ed0952029c15f80b10ea61d54154823305f218fc259802281db06440cd819d0f9204ec0c740ad8fce00ea002c03b000a02b4016835d0d360d8411b869e815b02b4133877b01da0524131866a81db022407781d10ef610b43a0841b05ea0bf43aa8281057e06d422a40ad81121b1c34b820f08ca11f4258822d053d001601d87f106ae1b4c00286c480c700b43f740238bb6008c36a403b8d6a1a8401d86af0d5a099c1e486bb0ef605240fa86948077088c357827f0cba1ab413380ad0c3e018c35d861f004e16dc359821f0075018e35782f9029e0f6c15f84670e761a5403180ed0e8902b635682670d2a00b405681cf83a21dec0778741085a0bd420d80fb8eaa066c07d40ad8d2a00b435682670d760be43aa82bf0d621a5401680ef095206440fe8449015a073c35641fd805a174c13b87570941073e0e78003092502b62168228807710fc3bd824102c60bd40ac875504260824103819d00760afc0fe83b3015a0f7c214428786960d1c17f40ed832203b213ec0bb05961152136c26704da1882111c28704fa1ae435682670ef60524111869484c719641318660850f1abc35c86bb000a1ab2142c26703150a0e17c86d483ef07dc35180850cc50a06077876f0951020604086a3010618d213fc4870d5d09f635782c30d7109ee16183a48103020404486388117022c35f427786ae08e412285d284eb1dd43b5411986ca046212fc0010305060600c818084b705fc3b941e9862a0c643ed41e78dca015c33641df8e2a0d6435740eb88aa12a40da80eb034103a607480d682471ffc09141cf8c02011c356415183be1ae2089c365039d04463f886ba803f0d940f4401d8fce1ab200ac683003e19aa007c1e7001d000e00a801d02a217ea000c0030002065408881130ec600da0ecc48103b2105212ac7f903af075c37741e583ca045e2c88355022d) (ReplayFast.packedGroup 6 0xc601380310bf900861b2804d004e0014010808101c607da010c1d5000a009c01082430fce07fc02682a7055200bc1ab804f00aa18f4071866880ab001401380410cc9013e0ea8005004e055416282f10422118c08d821a809b1b4c12181d5004212c4232835706ca02cc352404383d207da01ac047050900c60aa804c8047008c08980628047018c0d6801500c601540ea8365000e0d640118001009e1c8a011c1d500c601540218365004600d41af817f000e006c0418359005a015c0e2803102220a14391403183aa010c00d802d04ce020c0038031008e068c14282f50e821a12018c1d5000e073c0f1803080af099c0858179008e1134228859b0b32185c39e846d0e9a0be439c823904a207b425b404f83aa010c0418267005a0be43aa82bf0036065c011803506b2048c027862a8047075401680070086020c00d86eb0dea008c133819705f218940d187550c160afc000804e80ab06bc031404f81de0c7c22a842d069e0d1c05e827300d901360778116808707bc1b280430ca1000e000800280870d640f7404181de052c0aa81a9085a073408b877f093612d416f814704e2063c06a879d05fe0c4c3d7403f801602a201ec20d03e500e6016825e8063008c30780350bfd008e33786f10dda1bac1e486f4803b0214044867e802b076c00e400b81c2010c00584b9012a0054126877b0392087c0e8841b08e620140c382fb00ca0adc02d834f04c1005600584b9002a0c6c15a82310b4d005600584b9004600540e681c7012a0384018804f0b4e00fc03a8261031e1dfc0c38065056e0a1c06a4031801612e40118015039a071c04a8139028201040c740238002002c25c804301c21d640118141006200e2011c00b012a038400084b90eb2010c01e82b7030e169c01f802303e20982005c001001500562398805062603d2005c00b0086031c00a80e1009e169c21f803f009a09843bf84a3027e07ec0978167038a063c03281a9025206ec06a8435048e064417a82a5073a0f5c091805706ca014c02a850080af05bc0fb82a1020d015604b8254809b0d2c18d835a80870134021800101c212e404a8055027204f40a0818f0362061c2c387590f0e0ada02ac0950972000402785a7007e0c6c130877f025e04240d88586809b010c07080b7009a071c0c7813905be013c03a808e809b02dc02180db0f5a063a021c1cd01d101060c38120807f013c14b85a6807b0d2c1a3803985fe03e2011c133026a071c07f401581c210bc0cf81b503620252000c1d5002a000401c802300e6126c3b580ed0e8204c4127876905160232011c023002a000413e804c8073001c0118015000209f40268062804700540398001004602e405d803901de01a40578337059d008e03987c70e7e008c3d280ab007e00e611681a0804703dc19f8068803305241114015802a000400c8039007a010405c802280831f3c0ee403d8072000402080b90156077402181b703620ba401e40418002005400c80550156008e05d880f0082008a02ac1a1040204da020c2bb0fba0ae418d831d00be1ed41ce4023807a0624011818c807b0e7c0f24039800200f401c803f817206cc055403d8002005401c8215044202e40d981c109aa0b8402b40398256085c0b283a0803302d400c8039007a13543d181b3007e01dc095403d8f4a0b8401f809900ee1f0a01cc4990876112200cc0b50532010c17484b8802b076400a81410ebd005600a80190265008e1cf81eb073500660f28039000200f40c7819b0172008c1d882cb0032077201ec14503b100e61128001043a088403b803900aa050c0b5803d008202d43d3818904261e6202ac015026500e603b821d002a0894000803902d605cc02e805906460dfc1b8826106920d3c14582930f060e1401f8407075e028c1d6403980ee0104000803d01760154110814302410056000801500ee058c0b2803d008200e402e4015802a08a40c74055824e017200cc22103720b5404a839d063a1efa00ac0010046066c1d882cb044a02e405380a1003203440c884a3062e0c4c00a4019800202e400c803f024e002c02e401980f2089c07380d70262017c12e831b064200563d781208003000400a8019004e007c00080150046088410a8055076202843dc82d101820c44210805785aa079202ac001002a008c00c8027036206d40d98043014a015c17482e3073e02642b7805480af00040da81b3007a01e4124804280ab14ec27a809d09b1008e0e081c30776077200cc019045e0ec405082d1019a032200cc1c103861f1a00ac2d3034a006400a8019034a024c1698054803312440d282d3013e018437d86c10326008c2a1400181220b4c0d280190002015c248809f00c21bec398872b03260be42a281cb037e03b43a14061858a150c0c9807c80af02440d282d3002a024c02ac055019e197a02ac2c30a86065408040158332150c16482c7013500060488019034a0b4c01380150a860d64000806100aa0b2416386f680ab186433980670ce9000606580230002015434680890586060c34380490c35015600082c9058e021439486310092060a011c45d00aa0b140d54015802a008c0ca81610326079c344861d029e1a4a011c02303321db402b867300cf19c406e867a80471bfc33c86fb0e061bcc31386fd010e008a00ac07100c205840c981e70d12)) (q (ReplayFast.packedGroup 5 0x1944000801b0c22076c17c818b034605f40e9400b83aa00b412a8089000a001c00682c502360d643a687230f261c32001c0110016095404481d5000a001c006800306b21c8c308801703b6062c02381d301fa038c00f401180160754016825501120014003800d06b2044c3918611002e004a004c19d00120754006802d04aa0224002800706b2046408987230022008c0058611002700d400a400983aa0034029819d04aa02240028007002600441ac870d0e46062c096822b0082052c34081c5005100160ea80270006003435786a10112061406f81a9029605540ce86ad0d7607140e381cd005a0be43a4865d093612d40b6826501f6063a001c00d03aa000c01386af0d721a84356803d0d760be40ce80050fa209e2001c2550062000c01081d5032a001c006819d005a002401b8445089e00943a881c5007e0694169854305860b2433f400980120754005819d032a003408e8019003a03ac05a84a7057e1e9411f833f0206069a00cc1d5032a00b41ac800d04be043c0bb80190c1e011c385401983aa00b400682c300321c32004c1d500160674016800d0012047c2f685bf0bd60224023825e80130754005819d005a06540038037088e1114231844f001203ac01f82bf038a08f40bd8265011212d43b5803b021a04c403f400983aa00b401b8445089e111c003800d003a097c3a881c5029600242f8870f00a21852004c1d5005a00dc2228495032a00ac161815304f600240fa402b801a1c64015867e80430674010803100060754016800d00160094078825e80430754018800d00060674005802d02220d640fe825e80331134228873d0e9a05d2001c1d50006003c00c802d0339003e00681de8007000c0074019801a008401781d703aa065400680190046083c0aa8465094a06741618484805f00340a84021804e00bc010803186b200c2010c19d03aa0894013800d003200cc010862f05f218a2010c00d0032075401c8049008a0004010403383aa089400686250dea062c3754031801a1c82017c1d5044a003400c819d005e1c44316818b0e4d00be0ea8027001a00641618033054611e423e8453005e1bac12d864c805f0754013800d04d20444312815f0379008600681d50dd6193426985ea8027056c006c00d06ca018c3fc83650fd21f7c0ea803d004e052c0e2819d0112004c2ed836105f217643a480410b99004e0ea819d005a0004401835705060602006c36501161f84121802f03aa008415e8365004e00140aa81a906ae00c4025804d0086090c009800d08b608d412c86c4809b012c013804703d21982018c35d000a009c0aa80df00621dfc09080410ccd) (ReplayFast.packedGroup 1 0x1e00141b18001001a08140024001833a00240018023000a0d64005800303aa00b412a8089000a001c00687230d02))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12140 : (runProg 6 (evenMask 217) (s12140,get4 s12140 0) p12140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h50 h66 h67 h69 h73 h77 h82 h83 h85 h89 h98 h115 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have good : Claims4 f s12140 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1603 96),Z3252,(R (R Z6949 u82 82) u98 98)⟩,⟨(R u1 Z414 1),(R u48 Z2041 48),Z3710,(R (R Z7356 u98 98) u116 116)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2348,(R u97 Z4268 97),(R (R Z7720 u89 89) u116 116)⟩,⟨Z1316,(R (R Z2834 u115 115) u117 117),Z5060,Z1316⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1652 96),Z3325,(R (R Z7087 u82 82) u101 101)⟩,⟨Z544,(R (R Z2108 u33 33) u57 57),Z3854,(R (R (R Z7512 u82 82) u89 89) u98 98)⟩,⟨Z993,(R u112 Z2388 112),(R u97 Z4364 97),(R (R Z7757 u98 98) u116 116)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z2997 u114 114) u121 121),Z6221,(R (R Z1408 u83 83) u89 89)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1821,Z3456,(R (R Z7217 u83 83) u98 98)⟩,⟨Z611,Z2200,(R u97 Z3988 97),(R (R Z7537 u82 82) u99 99)⟩,⟨(R u85 Z1131 85),(R u112 Z2437 112),(R u97 Z4484 97),(R u85 Z1131 85)⟩,⟨(R u96 Z1457 96),(R Z3100 u116 116),(R Z6738 u98 98),(R u96 Z1457 96)⟩⟩,⟨⟨Z300,(R (R Z1971 u98 98) u101 101),Z3647,(R (R Z7312 u82 82) u101 101)⟩,⟨(R u77 Z702 77),(R u112 Z2269 112),(R u97 Z4124 97),(R (R Z7595 u83 83) u98 98)⟩,⟨(R u32 Z1221 32),(R u50 (R u49 Z2530 49) 50),(R u97 Z4644 97),(R u32 Z1221 32)⟩,⟨(R u96 Z1547 96),Z3190,(R Z6814 u83 83),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u96 Z1607 96),Z3262,(R Z6958 u82 82)⟩,⟨(R u1 Z426 1),(R u48 Z2050 48),Z3760,(R Z7368 u99 99)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2359 48),(R u97 Z4288 97),(R (R Z7740 u98 98) u99 99)⟩,⟨(R (R Z1354 u82 82) u89 89),Z2864,Z5150,(R (R Z1354 u82 82) u89 89)⟩⟩,⟨⟨(R u1 Z102 1),Z1723,Z3335,(R (R Z7129 u98 98) u101 101)⟩,⟨(R (R Z560 u67 67) u73 73),Z2145,Z3868,(R (R Z7521 u82 82) u89 89)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u48 Z2402 48),(R u97 Z4396 97),(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨(R u32 Z1414 32),Z3032,(R (R Z6378 u82 82) u116 116),(R u32 Z1414 32)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1865 u98 98) u99 99) u116 116),Z3506,(R (R Z7242 u89 89) u116 116)⟩,⟨Z617,Z2209,(R u97 Z4020 97),(R (R (R Z7546 u82 82) u105 105) u116 116)⟩,⟨Z1148,(R u112 Z2474 112),(R u97 Z4540 97),Z1148⟩,⟨(R u85 Z1501 85),(R (R Z3130 u53 53) u57 57),(R Z6754 u98 98),(R u85 Z1501 85)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1990,Z3665,(R Z7317 u82 82)⟩,⟨(R u77 Z707 77),(R u112 Z2279 112),(R u97 Z4152 97),(R (R (R Z7688 u89 89) u98 98) u99 99)⟩,⟨(R u96 Z1236 96),Z2734,(R u97 Z4688 97),(R u96 Z1236 96)⟩,⟨(R u96 Z1557 96),Z3207,(R Z6836 u89 89),(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1642 32),(R u112 (R u96 Z3300 96) 112),(R (R Z6995 u98 98) u116 116)⟩,⟨Z475,(R u112 Z2065 112),Z3764,(R Z7386 u116 116)⟩,⟨(R u50 Z899 50),(R u48 Z2364 48),(R u97 Z4308 97),(R (R Z7746 u98 98) u101 101)⟩,⟨Z1360,(R Z2891 u116 116),Z5385,Z1360⟩⟩,⟨⟨Z158,(R u50 Z1731 50),Z3384,(R (R Z7138 u99 99) u105 105)⟩,⟨Z565,Z2162,Z3875,(R (R (R Z7525 u82 82) u98 98) u116 116)⟩,⟨(R u85 Z1070 85),(R u112 Z2428 112),(R u97 Z4416 97),(R Z7796 u99 99)⟩,⟨(R u96 Z1440 96),(R (R Z3049 u115 115) u121 121),(R (R Z6533 u98 98) u99 99),(R u96 Z1440 96)⟩⟩,⟨⟨Z263,(R (R Z1892 u33 33) u53 53),Z3560,(R (R Z7251 u98 98) u116 116)⟩,⟨(R u77 Z660 77),(R (R Z2237 u99 99) u105 105),(R u97 Z4044 97),(R (R Z7554 u82 82) u116 116)⟩,⟨(R u85 Z1188 85),(R u112 Z2487 112),(R u97 Z4568 97),(R u85 Z1188 85)⟩,⟨(R u85 (R u77 Z1512 77) 85),(R (R Z3152 u117 117) u121 121),(R (R Z6795 u82 82) u89 89),(R u85 (R u77 Z1512 77) 85)⟩⟩,⟨⟨Z379,Z2023,Z3672,(R (R Z7344 u89 89) u99 99)⟩,⟨(R u77 Z762 77),(R u112 Z2286 112),(R u97 Z4172 97),(R (R Z7693 u89 89) u98 98)⟩,⟨(R u96 Z1244 96),(R (R Z2782 u114 114) u117 117),Z4793,(R u96 Z1244 96)⟩,⟨(R u32 Z1574 32),Z3222,(R Z6844 u98 98),(R u32 Z1574 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1647 96),Z3319,(R Z7057 u89 89)⟩,⟨(R (R Z509 u66 66) u73 73),(R u112 Z2074 112),Z3829,(R (R (R Z7495 u82 82) u83 83) u116 116)⟩,⟨(R (R Z960 u17 17) u51 51),(R u112 Z2378 112),(R u97 Z4336 97),(R (R Z7753 u98 98) u105 105)⟩,⟨Z1380,Z2985,(R Z6061 u98 98),Z1380⟩⟩,⟨⟨Z165,(R (R Z1788 u33 33) u51 51),Z3433,(R (R Z7208 u82 82) u105 105)⟩,⟨Z599,(R (R Z2184 u98 98) u105 105),Z3881,(R (R Z7529 u82 82) u98 98)⟩,⟨(R u85 Z1124 85),(R u112 Z2433 112),(R u97 Z4444 97),(R u85 Z1124 85)⟩,⟨(R u96 Z1450 96),Z3082,(R Z6557 u98 98),(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1931,Z3620,(R (R Z7307 u82 82) u83 83)⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u48 Z2243 48),(R u97 Z4072 97),(R Z7559 u82 82)⟩,⟨(R Z1199 u83 83),(R u50 (R u49 Z2526 49) 50),(R u97 Z4588 97),(R Z1199 u83 83)⟩,⟨(R u32 Z1533 32),Z3179,(R Z6803 u82 82),(R u32 Z1533 32)⟩⟩,⟨⟨Z392,(R (R Z2029 u99 99) u101 101),Z3703,(R Z7351 u89 89)⟩,⟨Z775,Z2312,(R u97 Z4228 97),(R (R (R Z7699 u89 89) u99 99) u116 116)⟩,⟨(R (R Z1279 u17 17) u57 57),Z2797,Z4945,(R (R Z1279 u17 17) u57 57)⟩,⟨(R u96 Z1599 96),Z3248,(R Z6903 u82 82),(R u96 Z1599 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1604 96),Z3254,(R (R Z6951 u82 82) u101 101)⟩,⟨(R u1 Z415 1),(R u48 Z2045 48),Z3756,(R Z7360 u98 98)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2349 48),(R u97 Z4276 97),(R Z7732 u89 89)⟩,⟨Z1317,(R (R Z2835 u115 115) u117 117),Z5063,Z1317⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1654 96),Z3326,(R (R Z7089 u82 82) u116 116)⟩,⟨Z548,(R (R Z2109 u33 33) u57 57),Z3855,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩,⟨Z999,(R u112 Z2389 112),(R u97 Z4368 97),(R (R Z7758 u98 98) u116 116)⟩,⟨(R Z1409 u89 89),Z2999,(R (R Z6361 u82 82) u98 98),(R Z1409 u89 89)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1822,Z3500,(R (R Z7220 u83 83) u105 105)⟩,⟨Z612,Z2203,(R u97 Z3996 97),(R (R Z7538 u82 82) u99 99)⟩,⟨Z1137,(R u48 Z2471 48),(R u97 Z4492 97),Z1137⟩,⟨(R u96 Z1458 96),(R Z3103 u116 116),(R Z6742 u116 116),(R u96 Z1458 96)⟩⟩,⟨⟨Z326,(R (R Z1972 u98 98) u101 101),Z3649,(R (R Z7313 u82 82) u105 105)⟩,⟨(R u77 Z704 77),(R u112 Z2273 112),(R u97 Z4128 97),(R (R Z7615 u83 83) u105 105)⟩,⟨(R u96 Z1229 96),(R u50 (R u49 Z2531 49) 50),(R u97 Z4660 97),(R u96 Z1229 96)⟩,⟨(R u96 Z1548 96),Z3192,(R (R Z6829 u89 89) u98 98),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u96 Z1608 96),(R u48 (R u32 Z3274 32) 48),(R (R Z6982 u89 89) u98 98)⟩,⟨Z459,(R u112 Z2058 112),Z3761,(R Z7375 u101 101)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2360 48),(R u97 Z4292 97),(R (R (R Z7741 u98 98) u101 101) u105 105)⟩,⟨(R (R Z1355 u82 82) u89 89),Z2866,Z5321,(R (R Z1355 u82 82) u89 89)⟩⟩,⟨⟨(R u1 Z103 1),(R u50 Z1724 50),Z3337,(R (R Z7131 u98 98) u116 116)⟩,⟨(R (R Z562 u67 67) u73 73),Z2146,Z3869,(R (R (R Z7522 u82 82) u98 98) u99 99)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R u48 Z2406 48),(R u97 Z4400 97),(R (R Z7774 u99 99) u101 101)⟩,⟨(R u32 Z1418 32),Z3035,(R (R Z6380 u82 82) u116 116),(R u32 Z1418 32)⟩⟩,⟨⟨Z247,(R (R (R Z1867 u98 98) u99 99) u116 116),Z3515,(R (R Z7248 u98 98) u99 99)⟩,⟨(R u77 Z647 77),Z2225,(R u97 Z4024 97),(R (R Z7549 u82 82) u105 105)⟩,⟨Z1167,(R u112 Z2477 112),(R u97 Z4556 97),Z1167⟩,⟨(R u77 Z1502 77),Z3135,Z6761,(R u77 Z1502 77)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1993,Z3666,(R Z7318 u82 82)⟩,⟨Z723,(R u112 Z2280 112),(R u97 Z4160 97),(R (R (R Z7689 u89 89) u98 98) u101 101)⟩,⟨(R u96 Z1238 96),Z2774,(R u97 Z4696 97),(R u96 Z1238 96)⟩,⟨(R u96 Z1558 96),Z3208,(R (R Z6840 u98 98) u101 101),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1643 96),(R u112 (R u96 Z3306 96) 112),(R Z6996 u98 98)⟩,⟨Z478,(R u112 Z2067 112),Z3821,Z7397⟩,⟨(R u50 Z903 50),(R u112 Z2375 112),(R u97 Z4312 97),(R (R Z7747 u98 98) u101 101)⟩,⟨Z1374,(R Z2892 u116 116),Z5398,Z1374⟩⟩,⟨⟨Z159,(R u50 Z1732 50),Z3394,(R Z7158 u116 116)⟩,⟨Z591,Z2178,Z3876,(R (R Z7526 u82 82) u98 98)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2429 112),(R u97 Z4424 97),(R (R Z7818 u105 105) u116 116)⟩,⟨(R u96 Z1444 96),(R Z3050 u115 115),(R (R Z6541 u98 98) u105 105),(R u96 Z1444 96)⟩⟩,⟨⟨Z267,(R (R Z1894 u33 33) u53 53),Z3561,(R Z7254 u98 98)⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z2239 u99 99) u105 105),(R u97 Z4052 97),(R (R Z7555 u82 82) u116 116)⟩,⟨(R u85 Z1189 85),(R u50 (R u49 Z2523 49) 50),(R u97 Z4572 97),(R u85 Z1189 85)⟩,⟨Z1519,(R (R Z3153 u117 117) u121 121),(R (R Z6796 u82 82) u98 98),Z1519⟩⟩,⟨⟨Z380,(R (R Z2024 u99 99) u101 101),Z3675,(R (R Z7345 u89 89) u101 101)⟩,⟨(R u77 Z764 77),(R u112 Z2287 112),(R u97 Z4184 97),(R (R Z7695 u89 89) u98 98)⟩,⟨(R u96 Z1245 96),(R (R Z2783 u114 114) u117 117),Z4911,(R u96 Z1245 96)⟩,⟨(R u32 Z1579 32),Z3232,(R Z6862 u101 101),(R u32 Z1579 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1648 96),Z3320,(R Z7059 u99 99)⟩,⟨(R (R Z510 u66 66) u73 73),(R u112 Z2076 112),Z3830,(R (R Z7496 u82 82) u83 83)⟩,⟨(R (R Z962 u17 17) u51 51),(R u112 Z2385 112),(R u97 Z4344 97),(R (R Z7754 u98 98) u116 116)⟩,⟨Z1396,(R (R Z2993 u114 114) u121 121),(R Z6063 u98 98),Z1396⟩⟩,⟨⟨Z185,(R (R Z1789 u33 33) u51 51),Z3434,(R Z7211 u82 82)⟩,⟨Z600,(R (R Z2186 u98 98) u105 105),Z3885,(R (R Z7530 u82 82) u98 98)⟩,⟨(R u85 Z1125 85),(R u112 Z2434 112),(R u97 Z4448 97),(R u85 Z1125 85)⟩,⟨(R u96 Z1451 96),Z3088,(R Z6641 u105 105),(R u96 Z1451 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1950,Z3641,(R (R Z7309 u82 82) u89 89)⟩,⟨(R Z694 u13 13),(R u48 Z2247 48),(R u97 Z4084 97),(R (R (R Z7590 u83 83) u98 98) u105 105)⟩,⟨Z1201,(R u50 (R u49 Z2527 49) 50),(R u97 Z4596 97),Z1201⟩,⟨(R u32 Z1534 32),Z3181,(R Z6805 u82 82),(R u32 Z1534 32)⟩⟩,⟨⟨Z403,Z2030,Z3704,(R Z7352 u89 89)⟩,⟨Z777,(R u77 Z2331 77),(R u97 Z4256 97),(R (R Z7703 u89 89) u99 99)⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z2813 u51 51) u53 53),Z4946,(R (R Z1280 u17 17) u57 57)⟩,⟨(R u96 Z1600 96),Z3249,(R Z6907 u98 98),(R u96 Z1600 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1605 96),Z3256,(R (R Z6952 u82 82) u105 105)⟩,⟨(R u1 Z420 1),(R u48 Z2047 48),Z3758,(R Z7361 u98 98)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2350 48),(R u97 Z4280 97),(R (R (R Z7735 u98 98) u99 99) u116 116)⟩,⟨Z1327,(R (R Z2836 u115 115) u117 117),Z5064,Z1327⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1656 96),Z3327,(R (R Z7118 u89 89) u98 98)⟩,⟨Z557,Z2136,Z3857,(R (R (R Z7516 u82 82) u89 89) u116 116)⟩,⟨Z1005,(R u112 Z2390 112),(R u97 Z4384 97),(R Z7760 u98 98)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z6362 u82 82) u98 98),(R (R Z1410 u83 83) u89 89)⟩⟩,⟨⟨(R u1 Z195 1),Z1828,Z3503,(R Z7224 u83 83)⟩,⟨Z614,Z2204,(R u97 Z4012 97),(R (R (R Z7540 u82 82) u101 101) u116 116)⟩,⟨Z1141,(R u112 Z2472 112),(R u97 Z4496 97),Z1141⟩,⟨Z1466,(R Z3104 u116 116),(R Z6750 u82 82),Z1466⟩⟩,⟨⟨Z334,Z1977,Z3651,(R (R Z7314 u82 82) u116 116)⟩,⟨(R u77 Z705 77),(R u112 Z2274 112),(R u97 Z4132 97),(R (R Z7616 u83 83) u105 105)⟩,⟨(R u96 Z1232 96),(R u50 (R u49 Z2532 49) 50),(R u97 Z4668 97),(R u96 Z1232 96)⟩,⟨(R u96 Z1549 96),Z3201,(R (R Z6830 u89 89) u99 99),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1624,(R u48 (R u32 Z3280 32) 48),(R (R Z6993 u98 98) u101 101)⟩,⟨Z471,(R u112 Z2061 112),Z3762,(R (R Z7377 u105 105) u116 116)⟩,⟨Z894,(R u48 Z2361 48),(R u97 Z4296 97),(R (R (R Z7742 u98 98) u101 101) u116 116)⟩,⟨(R (R Z1357 u82 82) u89 89),Z2870,Z5346,(R (R Z1357 u82 82) u89 89)⟩⟩,⟨⟨(R u1 Z104 1),(R u50 Z1726 50),Z3339,(R Z7135 u98 98)⟩,⟨(R Z563 u67 67),Z2156,Z3870,(R (R (R Z7523 u82 82) u98 98) u101 101)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u48 Z2407 48),(R u97 Z4404 97),(R (R (R Z7776 u99 99) u105 105) u116 116)⟩,⟨(R u32 Z1424 32),(R (R Z3046 u115 115) u121 121),(R (R Z6425 u83 83) u116 116),(R u32 Z1424 32)⟩⟩,⟨⟨Z261,(R (R (R Z1868 u98 98) u99 99) u116 116),Z3555,(R (R Z7249 u98 98) u101 101)⟩,⟨(R u77 Z648 77),Z2234,(R u97 Z4028 97),(R (R Z7552 u82 82) u116 116)⟩,⟨(R u85 Z1177 85),(R u112 Z2478 112),(R u97 Z4560 97),(R u85 Z1177 85)⟩,⟨(R u85 (R u77 Z1506 77) 85),Z3141,(R Z6765 u82 82),(R u85 (R u77 Z1506 77) 85)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1996,Z3668,(R (R Z7325 u83 83) u105 105)⟩,⟨Z724,(R u112 Z2281 112),(R u97 Z4164 97),(R (R (R Z7690 u89 89) u98 98) u105 105)⟩,⟨(R u96 Z1241 96),Z2775,(R u97 Z4716 97),(R u96 Z1241 96)⟩,⟨(R u96 Z1559 96),Z3210,(R (R Z6841 u98 98) u105 105),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u96 Z1644 96),(R u112 (R u96 Z3309 96) 112),(R Z6997 u98 98)⟩,⟨(R (R Z506 u66 66) u73 73),(R u112 Z2070 112),Z3823,(R (R (R Z7491 u82 82) u83 83) u98 98)⟩,⟨Z941,(R u112 Z2376 112),(R u97 Z4320 97),(R (R (R Z7748 u98 98) u105 105) u116 116)⟩,⟨Z1375,Z2946,(R Z5977 u83 83),Z1375⟩⟩,⟨⟨Z160,(R Z1734 u33 33),Z3395,(R (R Z7204 u82 82) u89 89)⟩,⟨Z593,Z2181,Z3878,(R (R Z7527 u82 82) u98 98)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2430 112),(R u97 Z4432 97),(R (R Z7821 u105 105) u116 116)⟩,⟨(R u96 Z1445 96),(R (R Z3051 u115 115) u121 121),(R (R Z6546 u98 98) u116 116),(R u96 Z1445 96)⟩⟩,⟨⟨Z287,(R (R Z1896 u33 33) u53 53),Z3613,(R Z7256 u98 98)⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z2241 u99 99) u105 105),(R u97 Z4056 97),(R (R Z7556 u82 82) u116 116)⟩,⟨(R u85 Z1190 85),(R u50 (R u49 Z2524 49) 50),(R u97 Z4576 97),(R u85 Z1190 85)⟩,⟨(R u32 Z1523 32),(R (R Z3156 u117 117) u121 121),(R (R Z6797 u82 82) u99 99),(R u32 Z1523 32)⟩⟩,⟨⟨Z382,(R (R Z2025 u99 99) u101 101),Z3699,(R (R Z7346 u89 89) u105 105)⟩,⟨(R u77 Z765 77),Z2295,(R u97 Z4204 97),(R (R Z7696 u89 89) u98 98)⟩,⟨(R u96 Z1247 96),(R (R Z2785 u114 114) u117 117),Z4943,(R u96 Z1247 96)⟩,⟨(R u32 Z1581 32),Z3234,(R Z6870 u116 116),(R u32 Z1581 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1649 96),Z3321,Z7066⟩,⟨Z519,Z2084,Z3831,(R (R Z7497 u82 82) u83 83)⟩,⟨Z989,(R u112 Z2386 112),(R u97 Z4348 97),(R (R Z7755 u98 98) u116 116)⟩,⟨Z1405,(R (R Z2994 u114 114) u121 121),(R Z6193 u98 98),Z1405⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1791 u33 33) u51 51),Z3452,(R Z7212 u82 82)⟩,⟨Z601,(R (R Z2187 u98 98) u105 105),(R u97 Z3976 97),(R (R (R Z7532 u82 82) u99 99) u105 105)⟩,⟨(R u85 Z1129 85),(R u112 Z2435 112),(R u97 Z4452 97),(R u85 Z1129 85)⟩,⟨(R u96 Z1452 96),Z3094,Z6714,(R u96 Z1452 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1966,Z3644,(R (R Z7310 u82 82) u98 98)⟩,⟨(R Z695 u13 13),(R u48 Z2253 48),(R u97 Z4096 97),(R (R (R Z7591 u83 83) u98 98) u116 116)⟩,⟨(R u32 Z1215 32),(R u50 (R u49 Z2528 49) 50),(R u97 Z4604 97),(R u32 Z1215 32)⟩,⟨(R u32 Z1535 32),Z3184,(R (R Z6808 u83 83) u98 98),(R u32 Z1535 32)⟩⟩,⟨⟨Z404,(R u48 Z2035 48),Z3706,(R (R Z7353 u98 98) u99 99)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u77 Z2337 77),(R u97 Z4260 97),(R (R Z7710 u89 89) u101 101)⟩,⟨Z1307,Z2821,Z4951,Z1307⟩,⟨(R u96 Z1601 96),Z3250,(R Z6918 u82 82),(R u96 Z1601 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1606 96),Z3261,(R (R Z6953 u82 82) u116 116)⟩,⟨(R u1 Z421 1),(R u48 Z2048 48),Z3759,(R (R Z7362 u99 99) u101 101)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2351 48),(R u97 Z4284 97),(R (R Z7739 u98 98) u99 99)⟩,⟨Z1349,(R (R Z2839 u115 115) u117 117),Z5066,Z1349⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1658 96),Z3328,(R Z7126 u89 89)⟩,⟨(R (R Z559 u67 67) u73 73),Z2144,Z3861,(R (R Z7520 u82 82) u89 89)⟩,⟨Z1014,Z2401,(R u97 Z4392 97),(R Z7768 u98 98)⟩,⟨(R (R Z1412 u83 83) u89 89),Z3031,(R (R Z6364 u82 82) u98 98),(R (R Z1412 u83 83) u89 89)⟩⟩,⟨⟨(R u1 Z201 1),Z1834,Z3505,(R (R Z7238 u89 89) u98 98)⟩,⟨Z616,Z2205,(R u97 Z4016 97),(R (R Z7544 u82 82) u101 101)⟩,⟨(R Z1147 u82 82),(R u112 Z2473 112),(R u97 Z4500 97),(R Z1147 u82 82)⟩,⟨(R u85 (R u77 Z1500 77) 85),Z3105,(R Z6753 u89 89),(R u85 (R u77 Z1500 77) 85)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1989,Z3663,(R Z7315 u82 82)⟩,⟨(R u77 Z706 77),(R u112 Z2275 112),(R u97 Z4140 97),(R (R Z7619 u83 83) u116 116)⟩,⟨(R u96 Z1235 96),Z2647,(R u97 Z4680 97),(R u96 Z1235 96)⟩,⟨(R u96 Z1556 96),Z3202,(R (R Z6833 u89 89) u116 116),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1638 32),(R u48 (R u32 Z3284 32) 48),(R (R Z6994 u98 98) u105 105)⟩,⟨Z472,(R u112 Z2064 112),Z3763,(R Z7381 u105 105)⟩,⟨(R u50 Z898 50),(R u48 Z2363 48),(R u97 Z4300 97),(R (R Z7744 u98 98) u101 101)⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z2887 u116 116),Z5383,(R (R Z1358 u82 82) u89 89)⟩⟩,⟨⟨Z141,(R u50 Z1728 50),Z3359,(R Z7136 u98 98)⟩,⟨(R (R Z564 u67 67) u73 73),Z2159,Z3874,(R (R (R Z7524 u82 82) u98 98) u105 105)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R u48 Z2411 48),(R u97 Z4408 97),(R (R Z7785 u99 99) u116 116)⟩,⟨(R u32 Z1425 32),(R (R Z3047 u115 115) u121 121),(R (R Z6493 u89 89) u98 98),(R u32 Z1425 32)⟩⟩,⟨⟨Z262,Z1886,Z3559,(R (R Z7250 u98 98) u105 105)⟩,⟨(R u77 Z654 77),(R (R Z2236 u99 99) u105 105),(R u97 Z4036 97),(R (R Z7553 u82 82) u116 116)⟩,⟨(R u85 Z1178 85),(R u112 Z2481 112),(R u97 Z4564 97),(R u85 Z1178 85)⟩,⟨(R u77 Z1508 77),Z3147,(R Z6773 u116 116),(R u77 Z1508 77)⟩⟩,⟨⟨Z377,Z2013,Z3670,(R (R Z7343 u89 89) u98 98)⟩,⟨(R u77 Z761 77),(R u112 Z2285 112),(R u97 Z4168 97),(R (R (R Z7691 u89 89) u98 98) u116 116)⟩,⟨(R u96 Z1242 96),(R (R Z2781 u114 114) u117 117),Z4751,(R u96 Z1242 96)⟩,⟨(R u96 Z1561 96),Z3211,(R (R Z6842 u98 98) u116 116),(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1645 96),(R u112 (R u96 Z3310 96) 112),(R Z7000 u98 98)⟩,⟨(R (R Z507 u66 66) u73 73),(R u112 Z2071 112),Z3827,(R (R (R Z7493 u82 82) u83 83) u101 101)⟩,⟨(R (R Z959 u17 17) u51 51),(R u112 Z2377 112),(R u97 Z4332 97),(R (R Z7752 u98 98) u105 105)⟩,⟨Z1376,Z2984,(R Z6005 u116 116),Z1376⟩⟩,⟨⟨Z161,Z1770,Z3397,(R (R Z7205 u82 82) u98 98)⟩,⟨Z594,(R (R Z2183 u98 98) u105 105),Z3880,(R (R Z7528 u82 82) u98 98)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2432 112),(R u97 Z4436 97),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1446 96),Z3081,(R (R Z6548 u98 98) u116 116),(R u96 Z1446 96)⟩⟩,⟨⟨Z288,(R (R Z1897 u33 33) u53 53),Z3619,(R Z7280 u116 116)⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z2242,(R u97 Z4060 97),(R Z7558 u82 82)⟩,⟨Z1194,(R u50 (R u49 Z2525 49) 50),(R u97 Z4584 97),Z1194⟩,⟨(R u32 Z1530 32),Z3158,(R (R Z6800 u82 82) u116 116),(R u32 Z1530 32)⟩⟩,⟨⟨Z391,(R (R Z2026 u99 99) u101 101),Z3701,(R (R Z7347 u89 89) u116 116)⟩,⟨Z768,Z2306,(R u97 Z4216 97),(R (R (R Z7698 u89 89) u99 99) u105 105)⟩,⟨(R (R Z1278 u17 17) u57 57),Z2787,Z4944,(R (R Z1278 u17 17) u57 57)⟩,⟨(R u32 Z1582 32),Z3236,(R Z6891 u98 98),(R u32 Z1582 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1651 96),Z3323,(R (R Z7085 u82 82) u98 98)⟩,⟨Z522,(R (R Z2107 u33 33) u57 57),Z3832,(R (R Z7498 u82 82) u83 83)⟩,⟨Z992,(R u112 Z2387 112),(R u97 Z4352 97),(R (R Z7756 u98 98) u116 116)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z2996 u114 114) u121 121),(R Z6205 u105 105),(R (R Z1407 u83 83) u89 89)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1818,Z3455,(R Z7214 u82 82)⟩,⟨Z606,Z2189,(R u97 Z3984 97),(R (R (R Z7533 u82 82) u99 99) u116 116)⟩,⟨(R u85 Z1130 85),(R u112 Z2436 112),(R u97 Z4468 97),(R u85 Z1130 85)⟩,⟨(R u96 Z1456 96),(R Z3099 u116 116),(R Z6721 u98 98),(R u96 Z1456 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1970,Z3645,(R (R Z7311 u82 82) u99 99)⟩,⟨Z697,(R u48 Z2255 48),(R u97 Z4116 97),(R (R Z7594 u83 83) u98 98)⟩,⟨(R u32 Z1219 32),(R u50 (R u49 Z2529 49) 50),(R u97 Z4636 97),(R u32 Z1219 32)⟩,⟨(R u96 Z1546 96),Z3189,(R (R Z6809 u83 83) u99 99),(R u96 Z1546 96)⟩⟩,⟨⟨Z405,(R u48 Z2039 48),Z3708,(R (R Z7355 u98 98) u105 105)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2342 u101 101) u105 105),(R u97 Z4264 97),(R (R Z7716 u89 89) u105 105)⟩,⟨Z1315,Z2823,Z5014,Z1315⟩,⟨(R u96 Z1602 96),Z3251,(R Z6922 u98 98),(R u96 Z1602 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12140 ok12140)
